import ErdosTrackA.OddSquareObstruction
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Mordell / Yamamoto / Elsholtz–Tao Polynomial Obstruction

This file formalizes the polynomial obstruction theorems of Mordell (1967/1969),
Yamamoto (1965), Schinzel (1956/2000), and Elsholtz–Tao (2013, arXiv:1107.1010, Section 1):

If `r mod M` is a primitive residue class (`0 < M`, `Nat.Coprime r.natAbs M`) and `r` is a
quadratic residue modulo `M` (`IsSquare (r : ZMod M)`), then:
1. Every polynomial solution `(P₁, P₂, P₃) ∈ ℚ[X]³` on `r mod M` must be of Type I or Type II
   (`solvesOnClass_typeI_or_typeII`).
2. There is NO Type I polynomial solution (`no_typeI_poly_of_isSquare`), NO Type II polynomial
   solution (`no_typeII_poly_of_isSquare`), and hence NO polynomial solution whatsoever
   (`not_solvableByPolynomials_of_isSquare`).
3. Equivalently, there are NO polynomials `x, y, z ∈ ℤ[t]`, positive for all large `t`,
   solving `4 / (M * t + r) = 1 / x(t) + 1 / y(t) + 1 / z(t)` identically
   (`no_typeI_polyZ_of_isSquare`, `no_typeII_polyZ_of_isSquare`, `no_paramPolyZ_of_isSquare`).
4. As an immediate corollary, none of the 6 stubborn residue classes
   `r ∈ {1, 121, 169, 289, 361, 529}` modulo `840` is solvable by polynomials
   (`no_poly_mod840_of_mem`, `no_paramPolyZ_mod840_of_mem`).
-/

namespace ErdosTrackA

open Polynomial

/-! ### 1. Clearing Denominators and Polynomial Identities on Residue Classes -/

private noncomputable def denProd (P : Polynomial ℚ) : ℕ :=
  ∏ i ∈ P.support, (P.coeff i).den

private lemma denProd_pos (P : Polynomial ℚ) : 0 < denProd P := by
  unfold denProd
  exact Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (Rat.den_nz _)

private lemma coeff_den_dvd_denProd (P : Polynomial ℚ) (i : ℕ) :
    (P.coeff i).den ∣ denProd P := by
  by_cases hi : i ∈ P.support
  · exact Finset.dvd_prod_of_mem _ hi
  · rw [Polynomial.notMem_support_iff] at hi
    rw [hi, Rat.den_zero]
    exact one_dvd _

private lemma coeff_finset_sum {R : Type*} [Semiring R] (s : Finset ℕ)
    (f : ℕ → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h _ => simp [Finset.sum_insert h]

private noncomputable def clearDenom (P : Polynomial ℚ) (D : ℕ) : Polynomial ℤ :=
  ∑ i ∈ P.support, Polynomial.monomial i (((D / (P.coeff i).den : ℕ) : ℤ) * (P.coeff i).num)

private lemma clearDenom_map_eq (P : Polynomial ℚ) {D : ℕ}
    (hD : ∀ i, (P.coeff i).den ∣ D) :
    (clearDenom P D).map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P := by
  ext i
  rw [Polynomial.coeff_map, clearDenom, coeff_finset_sum]
  have hsum : (∑ x ∈ P.support,
      (Polynomial.monomial x (((D / (P.coeff x).den : ℕ) : ℤ) * (P.coeff x).num)).coeff i) =
      if i ∈ P.support then ((D / (P.coeff i).den : ℕ) : ℤ) * (P.coeff i).num else 0 := by
    simp_rw [Polynomial.coeff_monomial_apply]
    exact Finset.sum_ite_eq' P.support i
      (fun x => ((D / (P.coeff x).den : ℕ) : ℤ) * (P.coeff x).num)
  simp only [eq_intCast]
  rw [hsum, Polynomial.coeff_C_mul]
  by_cases hi : P.coeff i = 0
  · have hns : i ∉ P.support := by simpa [Polynomial.mem_support_iff] using hi
    simp [hns, hi]
  · have hs : i ∈ P.support := Polynomial.mem_support_iff.mpr hi
    simp only [hs, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
    have hd_nz : ((P.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
    rw [Nat.cast_div (hD i) hd_nz, div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]

/-- Helper: infinitely many natural numbers `n ≥ N₀` lie in `r [ZMOD M]`. -/
private lemma infinite_nat_in_class {M : ℕ} (hM : 0 < M) (r : ℤ) (N₀ : ℕ) :
    Set.Infinite { q : ℚ | ∃ n : ℕ, N₀ ≤ n ∧ (n : ℤ) ≡ r [ZMOD M] ∧ q = (n : ℚ) } := by
  let f : ℕ → ℚ := fun k => ((r.natMod M + (N₀ + k) * M : ℕ) : ℚ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have hab' : r.natMod M + (N₀ + a) * M = r.natMod M + (N₀ + b) * M := by exact_mod_cast hab
    have : (N₀ + a) * M = (N₀ + b) * M := Nat.add_left_cancel hab'
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hM this)
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨r.natMod M + (N₀ + k) * M, ?_, ?_, rfl⟩
  · have : N₀ ≤ (N₀ + k) * M := by nlinarith
    omega
  · have hmod1 : ((r.natMod M : ℕ) : ℤ) ≡ r [ZMOD M] := by
      rw [Int.ModEq, Int.natMod]
      have hr0 : (0 : ℤ) ≤ r % (M : ℤ) := Int.emod_nonneg r (by exact_mod_cast hM.ne')
      rw [Int.toNat_of_nonneg hr0, Int.emod_emod]
    have hmod2 : (((N₀ + k) * M : ℕ) : ℤ) ≡ 0 [ZMOD M] := by
      rw [Int.ModEq, Int.zero_emod]
      push_cast
      exact Int.mul_emod_left _ _
    simpa using hmod1.add hmod2

/-- Any triple `(P₁, P₂, P₃) ∈ ℚ[X]³` solving `r mod M` satisfies the polynomial identity
`4 * P₁ * P₂ * P₃ = X * (P₂ * P₃ + P₁ * P₃ + P₁ * P₂)` identically in `ℚ[X]`, and all
three polynomials are nonzero. -/
theorem poly_identity_of_solvesOnClass {M : ℕ} {r : ℤ} {P₁ P₂ P₃ : Polynomial ℚ}
    (hM : 0 < M) (h : SolvesOnClass M r P₁ P₂ P₃) :
    4 * P₁ * P₂ * P₃ = Polynomial.X * (P₂ * P₃ + P₁ * P₃ + P₁ * P₂) ∧
      P₁ ≠ 0 ∧ P₂ ≠ 0 ∧ P₃ ≠ 0 := by
  rcases h with ⟨N₀, hN₀, hsol⟩
  have hid : 4 * P₁ * P₂ * P₃ = Polynomial.X * (P₂ * P₃ + P₁ * P₃ + P₁ * P₂) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (infinite_nat_in_class hM r N₀).mono ?_
    rintro _ ⟨n, hn, hmod, rfl⟩
    obtain ⟨x, y, z, hx, hy, hz, hp1, hp2, hp3, heq⟩ := hsol n hn hmod
    have hn_pos : 0 < n := lt_of_lt_of_le hN₀ hn
    have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hcleared : (4 : ℚ) * x * y * z = n * (y * z + x * z + x * y) := by
      field_simp [hx', hy', hz', hn'] at heq
      linarith
    have hlhs : (4 * P₁ * P₂ * P₃).eval (n : ℚ) = (4 : ℚ) * x * y * z := by
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
      rw [hp1, hp2, hp3]
    have hrhs : (Polynomial.X * (P₂ * P₃ + P₁ * P₃ + P₁ * P₂)).eval (n : ℚ) =
        (n : ℚ) * (y * z + x * z + x * y) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X]
      rw [hp1, hp2, hp3]
    change (4 * P₁ * P₂ * P₃).eval (n : ℚ) =
      (Polynomial.X * (P₂ * P₃ + P₁ * P₃ + P₁ * P₂)).eval (n : ℚ)
    rw [hlhs, hrhs, hcleared]
  have h1 : P₁ ≠ 0 := by
    intro h0
    obtain ⟨_, ⟨n, hn, hmod, _⟩⟩ := (infinite_nat_in_class hM r N₀).nonempty
    obtain ⟨x, _, _, hx, _, _, hp1, _⟩ := hsol n hn hmod
    rw [h0, Polynomial.eval_zero] at hp1
    have : (0 : ℚ) < x := Nat.cast_pos.mpr hx
    linarith
  have h2 : P₂ ≠ 0 := by
    intro h0
    obtain ⟨_, ⟨n, hn, hmod, _⟩⟩ := (infinite_nat_in_class hM r N₀).nonempty
    obtain ⟨_, y, _, _, hy, _, _, hp2, _⟩ := hsol n hn hmod
    rw [h0, Polynomial.eval_zero] at hp2
    have : (0 : ℚ) < y := Nat.cast_pos.mpr hy
    linarith
  have h3 : P₃ ≠ 0 := by
    intro h0
    obtain ⟨_, ⟨n, hn, hmod, _⟩⟩ := (infinite_nat_in_class hM r N₀).nonempty
    obtain ⟨_, _, z, _, _, hz, _, _, hp3, _⟩ := hsol n hn hmod
    rw [h0, Polynomial.eval_zero] at hp3
    have : (0 : ℚ) < z := Nat.cast_pos.mpr hz
    linarith
  exact ⟨hid, h1, h2, h3⟩

/-- Helper: if `c * n = x` and `c * M = y` in `ℚ` with `x, y : ℤ` and `gcd(M, n) = 1`,
then `c` is an integer. -/
private lemma exists_int_of_mul_nat_coprime {M n : ℕ} {c : ℚ}
    (hcop : Nat.Coprime M n) {x y : ℤ}
    (hxn : c * (n : ℚ) = (x : ℚ)) (hyM : c * (M : ℚ) = (y : ℚ)) :
    ∃ z : ℤ, c = (z : ℚ) := by
  have hgcd : Int.gcd (M : ℤ) (n : ℤ) = 1 := by simpa using hcop
  have hbez := Int.gcd_eq_gcd_ab (M : ℤ) (n : ℤ)
  have hbez1 : (M : ℤ) * Int.gcdA (M : ℤ) (n : ℤ) + (n : ℤ) * Int.gcdB (M : ℤ) (n : ℤ) = 1 := by
    linarith [show ((Int.gcd (M : ℤ) (n : ℤ) : ℕ) : ℤ) = 1 by rw [hgcd]; rfl]
  let u := Int.gcdA (M : ℤ) (n : ℤ)
  let v := Int.gcdB (M : ℤ) (n : ℤ)
  refine ⟨u * y + v * x, ?_⟩
  have hq : (u : ℚ) * (M : ℚ) + (v : ℚ) * (n : ℚ) = 1 := by
    have : u * (M : ℤ) + v * (n : ℤ) = 1 := by linarith [hbez1]
    exact_mod_cast this
  calc c = c * ((u : ℚ) * (M : ℚ) + (v : ℚ) * (n : ℚ)) := by rw [hq, mul_one]
    _ = (u : ℚ) * (c * (M : ℚ)) + (v : ℚ) * (c * (n : ℚ)) := by ring
    _ = ((u * y + v * x : ℤ) : ℚ) := by rw [hyM, hxn]; push_cast; ring

/-- Helper: if `Q₁, Q₂, Q₃ ∈ ℚ[X]` are nonzero, satisfy `4*Q₁*Q₂*Q₃ = Q₂*Q₃ + Q₁*Q₃ + Q₁*Q₂`,
and any constant `Q_i = C c` has `c ≥ 1`, then contradiction. -/
private lemma four_mul_eq_const_ge_one_absurd {Q₁ Q₂ Q₃ : Polynomial ℚ}
    (hq1 : Q₁ ≠ 0) (hq2 : Q₂ ≠ 0) (hq3 : Q₃ ≠ 0)
    (heq : 4 * Q₁ * Q₂ * Q₃ = Q₂ * Q₃ + Q₁ * Q₃ + Q₁ * Q₂)
    (hc1 : ∀ c : ℚ, Q₁ = Polynomial.C c → (1 : ℚ) ≤ c)
    (hc2 : ∀ c : ℚ, Q₂ = Polynomial.C c → (1 : ℚ) ≤ c)
    (hc3 : ∀ c : ℚ, Q₃ = Polynomial.C c → (1 : ℚ) ≤ c) :
    False := by
  have single_pos_absurd : ∀ {A B C : Polynomial ℚ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
      4 * A * B * C = B * C + A * C + A * B → B.natDegree = 0 → C.natDegree = 0 →
      A.natDegree = 0 := by
    intro A B C hA hB hC hrel hBd hCd
    obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.mp hBd
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hCd
    have hb : b ≠ 0 := by simpa using hB
    have hc : c ≠ 0 := by simpa using hC
    have hrel' : Polynomial.C (4 * b * c - b - c) * A = Polynomial.C (b * c) := by
      have hCeq : Polynomial.C (4 * b * c - b - c) =
          (4 : Polynomial ℚ) * Polynomial.C b * Polynomial.C c - Polynomial.C b - Polynomial.C c := by
        simp only [map_sub, map_mul, Polynomial.C_ofNat]
      rw [hCeq]
      have hbc : Polynomial.C (b * c) = Polynomial.C b * Polynomial.C c := map_mul Polynomial.C b c
      rw [hbc]
      linear_combination hrel
    by_cases hcoef : 4 * b * c - b - c = 0
    · rw [hcoef, map_zero, zero_mul] at hrel'
      have hev : (Polynomial.C (b * c)).eval 0 = 0 := by rw [← hrel', Polynomial.eval_zero]
      rw [Polynomial.eval_C] at hev
      exact absurd hev (mul_ne_zero hb hc)
    · have h0 : (Polynomial.C (4 * b * c - b - c) * A).natDegree = A.natDegree := by
        rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hcoef) hA,
          Polynomial.natDegree_C, zero_add]
      rw [hrel', Polynomial.natDegree_C] at h0
      exact h0.symm
  have one_const_two_pos_absurd : ∀ {A B C : Polynomial ℚ}, A ≠ 0 → B ≠ 0 → C ≠ 0 →
      4 * A * B * C = B * C + A * C + A * B →
      (∀ c, A = Polynomial.C c → (1 : ℚ) ≤ c) →
      A.natDegree = 0 → 0 < B.natDegree → 0 < C.natDegree → False := by
    intro A B C _hA hB hC hrel hcA hAd hBd hCd
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hAd
    have ha1 : (1 : ℚ) ≤ a := hcA a rfl
    have h4a1 : 4 * a - 1 ≠ 0 := by linarith
    have hrel' : Polynomial.C (4 * a - 1) * (B * C) = Polynomial.C a * (B + C) := by
      have hCeq : Polynomial.C (4 * a - 1) = (4 : Polynomial ℚ) * Polynomial.C a - 1 := by
        simp only [map_sub, map_mul, map_one, Polynomial.C_ofNat]
      rw [hCeq]
      linear_combination hrel
    have hdl : (Polynomial.C (4 * a - 1) * (B * C)).natDegree = B.natDegree + C.natDegree := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr h4a1) (mul_ne_zero hB hC),
        Polynomial.natDegree_C, zero_add, Polynomial.natDegree_mul hB hC]
    have hdr : (Polynomial.C a * (B + C)).natDegree ≤ max B.natDegree C.natDegree :=
      le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_add_le B C)
    rw [hrel'] at hdl
    have hle := hdl.symm ▸ hdr
    rcases le_max_iff.mp hle with h | h <;> omega
  by_cases hd1 : Q₁.natDegree = 0
  · by_cases hd2 : Q₂.natDegree = 0
    · have hd3 : Q₃.natDegree = 0 := single_pos_absurd hq3 hq1 hq2 (by linear_combination heq) hd1 hd2
      obtain ⟨c₁, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd1
      obtain ⟨c₂, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd2
      obtain ⟨c₃, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd3
      have h1 := hc1 c₁ rfl
      have h2 := hc2 c₂ rfl
      have h3 := hc3 c₃ rfl
      have hceq : 4 * c₁ * c₂ * c₃ = c₂ * c₃ + c₁ * c₃ + c₁ * c₂ := by
        have := congr_arg (Polynomial.eval (0 : ℚ)) heq
        simpa using this
      have hc10 : 0 ≤ c₁ := by linarith
      have hc20 : 0 ≤ c₂ := by linarith
      have hc30 : 0 ≤ c₃ := by linarith
      have hc23 : 0 ≤ c₂ * c₃ := mul_nonneg hc20 hc30
      have hc13 : 0 ≤ c₁ * c₃ := mul_nonneg hc10 hc30
      have hc12 : 0 ≤ c₁ * c₂ := mul_nonneg hc10 hc20
      have hb1 : c₂ * c₃ ≤ c₁ * c₂ * c₃ := by
        simpa [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right h1 hc23
      have hb2 : c₁ * c₃ ≤ c₁ * c₂ * c₃ := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc10) hc30
        simpa [mul_one, mul_assoc] using h
      have hb3 : c₁ * c₂ ≤ c₁ * c₂ * c₃ := by
        simpa [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left h3 hc12
      have hpos : 0 < c₁ * c₂ * c₃ := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
    · by_cases hd3 : Q₃.natDegree = 0
      · have hd1' : Q₁.natDegree = 0 := hd1
        have := single_pos_absurd hq2 hq1 hq3 (by linear_combination heq) hd1' hd3
        exact hd2 this
      · exact one_const_two_pos_absurd hq1 hq2 hq3 heq hc1 hd1
          (Nat.pos_of_ne_zero hd2) (Nat.pos_of_ne_zero hd3)
  · by_cases hd2 : Q₂.natDegree = 0
    · by_cases hd3 : Q₃.natDegree = 0
      · exact hd1 (single_pos_absurd hq1 hq2 hq3 heq hd2 hd3)
      · exact one_const_two_pos_absurd hq2 hq1 hq3 (by linear_combination heq) hc2 hd2
          (Nat.pos_of_ne_zero hd1) (Nat.pos_of_ne_zero hd3)
    · by_cases hd3 : Q₃.natDegree = 0
      · exact one_const_two_pos_absurd hq3 hq1 hq2 (by linear_combination heq) hc3 hd3
          (Nat.pos_of_ne_zero hd1) (Nat.pos_of_ne_zero hd2)
      · have hdeg_lhs : (4 * Q₁ * Q₂ * Q₃).natDegree = Q₁.natDegree + Q₂.natDegree + Q₃.natDegree := by
          have h4q1 : (4 * Q₁ : Polynomial ℚ) ≠ 0 := mul_ne_zero (by norm_num) hq1
          have h4q12 : (4 * Q₁ * Q₂ : Polynomial ℚ) ≠ 0 := mul_ne_zero h4q1 hq2
          rw [Polynomial.natDegree_mul h4q12 hq3, Polynomial.natDegree_mul h4q1 hq2,
            Polynomial.natDegree_mul (by norm_num) hq1, Polynomial.natDegree_ofNat, zero_add]
        have hdeg_rhs : (Q₂ * Q₃ + Q₁ * Q₃ + Q₁ * Q₂).natDegree ≤
            max (Q₂.natDegree + Q₃.natDegree) (max (Q₁.natDegree + Q₃.natDegree) (Q₁.natDegree + Q₂.natDegree)) := by
          calc (Q₂ * Q₃ + Q₁ * Q₃ + Q₁ * Q₂).natDegree
              ≤ max (Q₂ * Q₃ + Q₁ * Q₃).natDegree (Q₁ * Q₂).natDegree := Polynomial.natDegree_add_le _ _
            _ ≤ max (max (Q₂ * Q₃).natDegree (Q₁ * Q₃).natDegree) (Q₁ * Q₂).natDegree :=
                max_le_max_right _ (Polynomial.natDegree_add_le _ _)
            _ = max (Q₂.natDegree + Q₃.natDegree) (max (Q₁.natDegree + Q₃.natDegree) (Q₁.natDegree + Q₂.natDegree)) := by
                rw [Polynomial.natDegree_mul hq2 hq3, Polynomial.natDegree_mul hq1 hq3,
                  Polynomial.natDegree_mul hq1 hq2, max_assoc]
        have hdeg_le := heq ▸ hdeg_rhs
        rw [hdeg_lhs] at hdeg_le
        rcases le_max_iff.mp hdeg_le with h | h
        · omega
        · rcases le_max_iff.mp h with h | h <;> omega

/-- **Elsholtz–Tao Classification of Polynomial Solutions**:
Every polynomial triple `(P₁, P₂, P₃)` solving a primitive residue class `r mod M`
must be either Type I (`IsTypeIPoly`) or Type II (`IsTypeIIPoly`).
(Proved purely algebraically without needing Dirichlet's theorem.) -/
theorem solvesOnClass_typeI_or_typeII {M : ℕ} {r : ℤ} {P₁ P₂ P₃ : Polynomial ℚ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (h : SolvesOnClass M r P₁ P₂ P₃) :
    IsTypeIPoly M r P₁ P₂ P₃ ∨ IsTypeIIPoly M r P₁ P₂ P₃ := by
  obtain ⟨hid, hP1, hP2, hP3⟩ := poly_identity_of_solvesOnClass hM h
  have heval0 : P₁.eval 0 = 0 ∨ P₂.eval 0 = 0 ∨ P₃.eval 0 = 0 := by
    have h0 := congr_arg (Polynomial.eval 0) hid
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, zero_mul,
      mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h0
    tauto
  have hnot_all_zero : ¬ (P₁.eval 0 = 0 ∧ P₂.eval 0 = 0 ∧ P₃.eval 0 = 0) := by
    rintro ⟨hz1, hz2, hz3⟩
    obtain ⟨Q₁, hq1_eq⟩ := Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hz1)
    obtain ⟨Q₂, hq2_eq⟩ := Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hz2)
    obtain ⟨Q₃, hq3_eq⟩ := Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hz3)
    have hq1 : Q₁ ≠ 0 := right_ne_zero_of_mul (hq1_eq ▸ hP1)
    have hq2 : Q₂ ≠ 0 := right_ne_zero_of_mul (hq2_eq ▸ hP2)
    have hq3 : Q₃ ≠ 0 := right_ne_zero_of_mul (hq3_eq ▸ hP3)
    have hx3 : (Polynomial.X : Polynomial ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 Polynomial.X_ne_zero
    have hQeq : 4 * Q₁ * Q₂ * Q₃ = Q₂ * Q₃ + Q₁ * Q₃ + Q₁ * Q₂ := by
      apply mul_left_cancel₀ hx3
      rw [hq1_eq, hq2_eq, hq3_eq] at hid
      linear_combination hid
    rcases h with ⟨N₀, hN₀, hsol⟩
    let n₁ := r.natMod M + N₀ * M
    let n₂ := n₁ + M
    have hn₁ : N₀ ≤ n₁ := by
      have hmul : N₀ ≤ N₀ * M := by nlinarith
      omega
    have hn₂ : N₀ ≤ n₂ := by omega
    have hm1 : (n₁ : ℤ) ≡ r [ZMOD M] := by
      have hmod1 : ((r.natMod M : ℕ) : ℤ) ≡ r [ZMOD M] := by
        rw [Int.ModEq, Int.natMod]
        have hr0 : (0 : ℤ) ≤ r % (M : ℤ) := Int.emod_nonneg r (by exact_mod_cast hM.ne')
        rw [Int.toNat_of_nonneg hr0, Int.emod_emod]
      have hmod2 : ((N₀ * M : ℕ) : ℤ) ≡ 0 [ZMOD M] := by
        rw [Int.ModEq, Int.zero_emod]; push_cast; exact Int.mul_emod_left _ _
      simpa [n₁] using hmod1.add hmod2
    have hm2 : (n₂ : ℤ) ≡ r [ZMOD M] := by
      have hmodM : (M : ℤ) ≡ 0 [ZMOD M] := by rw [Int.ModEq, Int.zero_emod, Int.emod_self]
      simpa [n₂] using hm1.add hmodM
    obtain ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, hp1a, hp2a, hp3a, _⟩ := hsol n₁ hn₁ hm1
    obtain ⟨x₂, y₂, z₂, _, _, _, hp1b, hp2b, hp3b, _⟩ := hsol n₂ hn₂ hm2
    have hcop_Mn1 : Nat.Coprime M n₁ := by
      have hm1' : (n₁ : ℤ) % (M : ℤ) = r % (M : ℤ) := hm1
      have hg1 : Int.gcd (M : ℤ) (n₁ : ℤ) = Int.gcd (M : ℤ) r := by
        rw [Int.gcd_comm, ← Int.gcd_emod (n₁ : ℤ) (M : ℤ), hm1', Int.gcd_emod, Int.gcd_comm]
      have hgm : Int.gcd (M : ℤ) r = Nat.gcd M r.natAbs := rfl
      rw [hgm, Nat.gcd_comm, hcop] at hg1
      exact_mod_cast hg1
    have int_ge_one : ∀ {c : ℚ} {a b : ℕ}, 0 < a →
        c * (n₁ : ℚ) = (a : ℚ) → c * (n₂ : ℚ) = (b : ℚ) → (1 : ℚ) ≤ c := by
      intro c a b ha hca hcb
      have hcM : c * (M : ℚ) = ((b : ℤ) - (a : ℤ) : ℤ) := by
        have : (n₂ : ℚ) = (n₁ : ℚ) + (M : ℚ) := by simp [n₂]
        rw [this, mul_add] at hcb
        push_cast
        linarith
      obtain ⟨k, rfl⟩ := exists_int_of_mul_nat_coprime hcop_Mn1
        (x := (a : ℤ)) (y := (b : ℤ) - (a : ℤ)) hca hcM
      have hn1_pos : 0 < n₁ := lt_of_lt_of_le hN₀ hn₁
      have hk_pos : 0 < k := by
        have hq : (0 : ℚ) < (k : ℚ) * (n₁ : ℚ) := by
          rw [hca]; exact Nat.cast_pos.mpr ha
        have hn1q : (0 : ℚ) < (n₁ : ℚ) := Nat.cast_pos.mpr hn1_pos
        have hkq : (0 : ℚ) < (k : ℚ) := pos_of_mul_pos_left hq hn1q.le
        exact_mod_cast hkq
      have hk1 : (1 : ℤ) ≤ k := hk_pos
      exact_mod_cast hk1
    have hconst1 : ∀ c : ℚ, Q₁ = Polynomial.C c → (1 : ℚ) ≤ c := by
      rintro c rfl
      rw [hq1_eq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, mul_comm] at hp1a hp1b
      exact int_ge_one hx₁ hp1a hp1b
    have hconst2 : ∀ c : ℚ, Q₂ = Polynomial.C c → (1 : ℚ) ≤ c := by
      rintro c rfl
      rw [hq2_eq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, mul_comm] at hp2a hp2b
      exact int_ge_one hy₁ hp2a hp2b
    have hconst3 : ∀ c : ℚ, Q₃ = Polynomial.C c → (1 : ℚ) ≤ c := by
      rintro c rfl
      rw [hq3_eq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, mul_comm] at hp3a hp3b
      exact int_ge_one hz₁ hp3a hp3b
    exact four_mul_eq_const_ge_one_absurd hq1 hq2 hq3 hQeq hconst1 hconst2 hconst3
  by_cases hz1 : P₁.eval 0 = 0
  · by_cases hz2 : P₂.eval 0 = 0
    · by_cases hz3 : P₃.eval 0 = 0
      · exact absurd ⟨hz1, hz2, hz3⟩ hnot_all_zero
      · exact Or.inr ⟨h, Or.inr (Or.inr ⟨hz3, hz1, hz2⟩)⟩
    · by_cases hz3 : P₃.eval 0 = 0
      · exact Or.inr ⟨h, Or.inr (Or.inl ⟨hz2, hz1, hz3⟩)⟩
      · exact Or.inl ⟨h, Or.inl ⟨hz1, hz2, hz3⟩⟩
  · by_cases hz2 : P₂.eval 0 = 0
    · by_cases hz3 : P₃.eval 0 = 0
      · exact Or.inr ⟨h, Or.inl ⟨hz1, hz2, hz3⟩⟩
      · exact Or.inl ⟨h, Or.inr (Or.inl ⟨hz2, hz1, hz3⟩)⟩
    · have hz3 : P₃.eval 0 = 0 := by
        rcases heval0 with h' | h' | h'
        · exact absurd h' hz1
        · exact absurd h' hz2
        · exact h'
      exact Or.inl ⟨h, Or.inr (Or.inr ⟨hz3, hz1, hz2⟩)⟩

/-! ### 2. Constructing Arbitrarily Large Odd Squares in a Primitive QR Class -/

/-- For any primitive quadratic residue `r mod M` (`0 < M`, `Nat.Coprime r.natAbs M`,
`IsSquare (r : ZMod M)`), any positive `K`, and any bound `N₀`, there exists an odd `m`
such that `N₀ ≤ m^2`, `Nat.Coprime (m^2) K`, and `(m^2 : ℤ) ≡ r [ZMOD M]`. -/
theorem exists_odd_sq_modEq_coprime {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M))
    {K : ℕ} (_hK : 0 < K) (N₀ : ℕ) :
    ∃ m : ℕ, Odd m ∧ N₀ ≤ m ^ 2 ∧ Nat.Coprime (m ^ 2) K ∧ (m ^ 2 : ℤ) ≡ r [ZMOD M] := by
  have : NeZero M := ⟨hM.ne'⟩
  rcases hsq with ⟨s₀, hs₀⟩
  obtain ⟨s, hs⟩ := ZMod.intCast_surjective s₀
  let sNat := s.natMod M
  have hsNat_mod : (sNat : ℤ) ≡ s [ZMOD M] := by
    rw [Int.ModEq]
    dsimp only [sNat, Int.natMod]
    have hs0 : (0 : ℤ) ≤ s % (M : ℤ) := Int.emod_nonneg s (by exact_mod_cast hM.ne')
    rw [Int.toNat_of_nonneg hs0, Int.emod_emod]
  have hsNat_sq : (sNat ^ 2 : ℤ) ≡ r [ZMOD M] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    have hsm : (sNat : ZMod M) = s₀ := by
      have : ((sNat : ℤ) : ZMod M) = (s : ZMod M) := by
        rw [ZMod.intCast_eq_intCast_iff]; exact hsNat_mod
      simpa [hs] using this
    calc ((sNat ^ 2 : ℤ) : ZMod M)
        = (sNat : ZMod M) * (sNat : ZMod M) := by push_cast; ring
      _ = s₀ * s₀ := by rw [hsm]
      _ = (r : ZMod M) := hs₀.symm
  have hcop_sM : Nat.Coprime sNat M := by
    refine Nat.coprime_of_dvd fun p hp hps hpM => ?_
    have hpdvd_r : (p : ℤ) ∣ r := by
      have hp1 : (p : ℤ) ∣ (sNat : ℤ) ^ 2 :=
        dvd_pow (Int.natCast_dvd_natCast.mpr hps) (by decide)
      have hp2 : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hpM
      have hm_dvd : (M : ℤ) ∣ (sNat : ℤ) ^ 2 - r := Int.modEq_iff_dvd.mp hsNat_sq.symm
      have hp3 : (p : ℤ) ∣ (sNat : ℤ) ^ 2 - r := dvd_trans hp2 hm_dvd
      have := dvd_sub hp1 hp3
      simpa using this
    have hp_rabs : p ∣ r.natAbs := Int.natCast_dvd.mp hpdvd_r
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_rabs hpM)
  let K' := ∏ p ∈ (2 * K).primeFactors.filter (fun p => ¬ p ∣ M), p
  have hK'_pos : 0 < K' := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hcop_MK' : Nat.Coprime M K' := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hp_prime := Nat.prime_of_mem_primeFactors hmem.1
    exact (hp_prime.coprime_iff_not_dvd.mpr hmem.2).symm
  obtain ⟨m₀, hm₀M, hm₀K'⟩ := Nat.chineseRemainder hcop_MK' sNat 1
  let m := m₀ + (N₀ + 1) * (M * K')
  have hm_ge : N₀ ≤ m ^ 2 := by
    have hm_ge_N0 : N₀ ≤ m := by
      have : 1 ≤ M * K' := Nat.mul_pos hM hK'_pos
      have : N₀ + 1 ≤ (N₀ + 1) * (M * K') := Nat.le_mul_of_pos_right _ this
      omega
    exact le_trans hm_ge_N0 (Nat.le_self_pow (by decide) m)
  have hm_M : m ≡ m₀ [MOD M] := by
    rw [Nat.ModEq]
    have : m = m₀ + M * ((N₀ + 1) * K') := by ring
    rw [this, Nat.add_mul_mod_self_left]
  have hm_K' : m ≡ m₀ [MOD K'] := by
    rw [Nat.ModEq]
    have : m = m₀ + K' * ((N₀ + 1) * M) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  have hcop_m_2K : Nat.Coprime m (2 * K) := by
    refine Nat.coprime_of_dvd fun p hp hpm hp2K => ?_
    have hmem : p ∈ (2 * K).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp2K, by positivity⟩
    by_cases hpM : p ∣ M
    · have hm_mod_p : m % p = sNat % p := (hm_M.trans hm₀M).of_dvd hpM
      have hps : p ∣ sNat := Nat.dvd_of_mod_eq_zero (by rw [← hm_mod_p]; exact Nat.mod_eq_zero_of_dvd hpm)
      exact hp.not_dvd_one (hcop_sM ▸ Nat.dvd_gcd hps hpM)
    · have hp_mem : p ∈ (2 * K).primeFactors.filter (fun p => ¬ p ∣ M) :=
        Finset.mem_filter.mpr ⟨hmem, hpM⟩
      have hpK' : p ∣ K' := Finset.dvd_prod_of_mem _ hp_mem
      have hm_mod_p : m % p = 1 % p := (hm_K'.trans hm₀K').of_dvd hpK'
      have hp1 : p ∣ 1 := Nat.dvd_of_mod_eq_zero (by rw [← hm_mod_p]; exact Nat.mod_eq_zero_of_dvd hpm)
      exact hp.not_dvd_one hp1
  have hm_odd : Odd m := by
    have hcop_m2 : Nat.Coprime m 2 := hcop_m_2K.coprime_dvd_right (dvd_mul_right 2 K)
    have hm_ndvd2 : ¬ 2 ∣ m := fun h2 => absurd (Nat.dvd_gcd h2 (dvd_refl 2)) (by rw [hcop_m2]; decide)
    exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hm_ndvd2)
  have hcop_m2K' : Nat.Coprime (m ^ 2) K :=
    (hcop_m_2K.coprime_dvd_right (dvd_mul_left K 2)).pow_left 2
  have hm2_mod : (m ^ 2 : ℤ) ≡ r [ZMOD M] := by
    have hm_z : (m : ℤ) ≡ (sNat : ℤ) [ZMOD M] := Int.natCast_modEq_iff.mpr (hm_M.trans hm₀M)
    exact (hm_z.pow 2).trans hsNat_sq
  exact ⟨m, hm_odd, hm_ge, hcop_m2K', hm2_mod⟩

/-! ### 3. Mordell / Yamamoto / Elsholtz–Tao Polynomial Obstruction (`ℚ[X]`) -/

private lemma solvesOnClass_perm12 {M : ℕ} {r : ℤ} {P₁ P₂ P₃ : Polynomial ℚ}
    (h : SolvesOnClass M r P₁ P₂ P₃) : SolvesOnClass M r P₂ P₁ P₃ := by
  rcases h with ⟨N₀, hN₀, hsol⟩
  refine ⟨N₀, hN₀, fun n hn hmod => ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, hp1, hp2, hp3, heq⟩ := hsol n hn hmod
  exact ⟨y, x, z, hy, hx, hz, hp2, hp1, hp3, by linear_combination heq⟩

private lemma solvesOnClass_perm13 {M : ℕ} {r : ℤ} {P₁ P₂ P₃ : Polynomial ℚ}
    (h : SolvesOnClass M r P₁ P₂ P₃) : SolvesOnClass M r P₃ P₂ P₁ := by
  rcases h with ⟨N₀, hN₀, hsol⟩
  refine ⟨N₀, hN₀, fun n hn hmod => ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, hp1, hp2, hp3, heq⟩ := hsol n hn hmod
  exact ⟨z, y, x, hz, hy, hx, hp3, hp2, hp1, by linear_combination heq⟩

/-- Helper: extract `n ∣ v` when `P.eval 0 = 0`, `F.map = C D * P`, `P.eval n = v`, `gcd(n, D) = 1`. -/
private lemma dvd_of_eval_zero {P : Polynomial ℚ} {D n v : ℕ}
    (hcop : Nat.Coprime n D)
    (hmap : (clearDenom P D).map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P)
    (hz : P.eval 0 = 0) (heval : P.eval (n : ℚ) = (v : ℚ)) :
    n ∣ v := by
  let F := clearDenom P D
  have hF0 : F.eval 0 = 0 := by
    have hq : ((F.eval 0 : ℤ) : ℚ) = 0 := by
      have : (F.map (Int.castRingHom ℚ)).eval 0 = (D : ℚ) * P.eval 0 := by
        rw [hmap, Polynomial.eval_mul, Polynomial.eval_C]
      simpa [F, hz] using this
    exact_mod_cast hq
  obtain ⟨G, hG⟩ := Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hF0)
  have hFeval : ((F.eval (n : ℤ) : ℤ) : ℚ) = ((D * v : ℕ) : ℚ) := by
    have : (F.map (Int.castRingHom ℚ)).eval (n : ℚ) = (D : ℚ) * P.eval (n : ℚ) := by
      rw [hmap, Polynomial.eval_mul, Polynomial.eval_C]
    rw [heval] at this
    simpa [F] using this
  have hFz : F.eval (n : ℤ) = (D : ℤ) * (v : ℤ) := by
    have hnat : F.eval (n : ℤ) = ((D * v : ℕ) : ℤ) := by exact_mod_cast hFeval
    simpa [Int.natCast_mul] using hnat
  have hmul : (D : ℤ) * (v : ℤ) = (n : ℤ) * G.eval (n : ℤ) := by
    rw [← hFz, hG, Polynomial.eval_mul, Polynomial.eval_X]
  have hdvd : n ∣ D * v := ⟨(G.eval (n : ℤ)).natAbs, by
    have hnat : ((D : ℤ) * (v : ℤ)).natAbs = ((n : ℤ) * G.eval (n : ℤ)).natAbs := congr_arg Int.natAbs hmul
    simpa [Int.natAbs_mul] using hnat⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Helper: extract `Nat.Coprime n v` when `P.eval 0 ≠ 0`, `F.map = C D * P`, `P.eval n = v`,
and `gcd(n, (F.eval 0).natAbs) = 1`. -/
private lemma coprime_of_eval_ne_zero {P : Polynomial ℚ} {D n v : ℕ}
    (hcop : Nat.Coprime n ((clearDenom P D).eval 0).natAbs)
    (hmap : (clearDenom P D).map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P)
    (heval : P.eval (n : ℚ) = (v : ℚ)) :
    Nat.Coprime n v := by
  let F := clearDenom P D
  let c := F.eval 0
  have hsub0 : (F - Polynomial.C c).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [c]
  obtain ⟨H, hH⟩ := Polynomial.X_dvd_iff.mpr hsub0
  have hF_eq : F = Polynomial.X * H + Polynomial.C c := by linear_combination hH
  have hFeval : ((F.eval (n : ℤ) : ℤ) : ℚ) = ((D * v : ℕ) : ℚ) := by
    have : (F.map (Int.castRingHom ℚ)).eval (n : ℚ) = (D : ℚ) * P.eval (n : ℚ) := by
      rw [hmap, Polynomial.eval_mul, Polynomial.eval_C]
    rw [heval] at this
    simpa [F] using this
  have hFz : (D : ℤ) * (v : ℤ) = (n : ℤ) * H.eval (n : ℤ) + c := by
    have hnat : F.eval (n : ℤ) = ((D * v : ℕ) : ℤ) := by exact_mod_cast hFeval
    rw [hF_eq] at hnat
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hnat
    push_cast at hnat
    linarith
  change Nat.gcd n v = 1
  apply Nat.dvd_one.mp
  have hgn : Nat.gcd n v ∣ n := Nat.gcd_dvd_left n v
  have hgv : Nat.gcd n v ∣ v := Nat.gcd_dvd_right n v
  have hgc : ((Nat.gcd n v : ℕ) : ℤ) ∣ c := by
    have h1 : ((Nat.gcd n v : ℕ) : ℤ) ∣ (D : ℤ) * (v : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hgv) (dvd_mul_left _ _)
    have h2 : ((Nat.gcd n v : ℕ) : ℤ) ∣ (n : ℤ) * H.eval (n : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hgn) (dvd_mul_right _ _)
    have hc_eq : c = (D : ℤ) * (v : ℤ) - (n : ℤ) * H.eval (n : ℤ) := by omega
    rw [hc_eq]
    exact dvd_sub h1 h2
  have hgc_nat : Nat.gcd n v ∣ c.natAbs := Int.natCast_dvd.mp hgc
  exact hcop ▸ Nat.dvd_gcd hgn hgc_nat

private lemma solvesOnClass_typeI_absurd {M : ℕ} {r : ℤ} {P₁ P₂ P₃ : Polynomial ℚ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M))
    (h : SolvesOnClass M r P₁ P₂ P₃)
    (hz1 : P₁.eval 0 = 0) (hz2 : P₂.eval 0 ≠ 0) (hz3 : P₃.eval 0 ≠ 0) : False := by
  let D := denProd P₁ * denProd P₂ * denProd P₃
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (denProd_pos P₁) (denProd_pos P₂)) (denProd_pos P₃)
  have hD1 : ∀ i, (P₁.coeff i).den ∣ D := fun i =>
    dvd_trans (coeff_den_dvd_denProd P₁ i) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hD2 : ∀ i, (P₂.coeff i).den ∣ D := fun i =>
    dvd_trans (coeff_den_dvd_denProd P₂ i) (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  have hD3 : ∀ i, (P₃.coeff i).den ∣ D := fun i =>
    dvd_trans (coeff_den_dvd_denProd P₃ i) (dvd_mul_left _ _)
  have hmap1 := clearDenom_map_eq P₁ hD1
  have hmap2 := clearDenom_map_eq P₂ hD2
  have hmap3 := clearDenom_map_eq P₃ hD3
  let c₂ := (clearDenom P₂ D).eval 0
  let c₃ := (clearDenom P₃ D).eval 0
  have hc2_nz : c₂ ≠ 0 := by
    intro h0
    have hq : ((c₂ : ℤ) : ℚ) = (D : ℚ) * P₂.eval 0 := by
      have : ((clearDenom P₂ D).map (Int.castRingHom ℚ)).eval 0 = (D : ℚ) * P₂.eval 0 := by
        rw [hmap2, Polynomial.eval_mul, Polynomial.eval_C]
      simpa [c₂] using this
    rw [h0, Int.cast_zero] at hq
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') hz2) hq.symm
  have hc3_nz : c₃ ≠ 0 := by
    intro h0
    have hq : ((c₃ : ℤ) : ℚ) = (D : ℚ) * P₃.eval 0 := by
      have : ((clearDenom P₃ D).map (Int.castRingHom ℚ)).eval 0 = (D : ℚ) * P₃.eval 0 := by
        rw [hmap3, Polynomial.eval_mul, Polynomial.eval_C]
      simpa [c₃] using this
    rw [h0, Int.cast_zero] at hq
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') hz3) hq.symm
  let K := D * c₂.natAbs * c₃.natAbs
  have hK_pos : 0 < K :=
    Nat.mul_pos (Nat.mul_pos hD_pos (Int.natAbs_pos.mpr hc2_nz)) (Int.natAbs_pos.mpr hc3_nz)
  rcases h with ⟨N₀, _, hsol⟩
  obtain ⟨m, hm_odd, hm_ge, hcop_K, hm_mod⟩ :=
    exists_odd_sq_modEq_coprime hM hcop hsq hK_pos N₀
  obtain ⟨x, y, z, hx, hy, hz, hp1, hp2, hp3, heq⟩ := hsol (m ^ 2) hm_ge hm_mod
  have hcop_D : Nat.Coprime (m ^ 2) D :=
    hcop_K.coprime_dvd_right (dvd_trans (dvd_mul_right D c₂.natAbs) (dvd_mul_right _ c₃.natAbs))
  have hcop_c2 : Nat.Coprime (m ^ 2) c₂.natAbs :=
    hcop_K.coprime_dvd_right (dvd_trans (dvd_mul_left c₂.natAbs D) (dvd_mul_right _ c₃.natAbs))
  have hcop_c3 : Nat.Coprime (m ^ 2) c₃.natAbs :=
    hcop_K.coprime_dvd_right (dvd_mul_left c₃.natAbs _)
  have hdvd_x : m ^ 2 ∣ x := dvd_of_eval_zero hcop_D hmap1 hz1 hp1
  have hcop_y : Nat.Coprime (m ^ 2) y := coprime_of_eval_ne_zero hcop_c2 hmap2 hp2
  have hcop_z : Nat.Coprime (m ^ 2) z := coprime_of_eval_ne_zero hcop_c3 hmap3 hp3
  have heq_nat : 4 * x * y * z = m ^ 2 * (y * z + x * z + x * y) := by
    have hm_pos : 0 < m := hm_odd.pos
    have hm2_pos : 0 < m ^ 2 := by positivity
    have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
    have hn' : ((m ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm2_pos.ne'
    have hq : (4 : ℚ) * x * y * z = ((m ^ 2 : ℕ) : ℚ) * (y * z + x * z + x * y) := by
      field_simp [hx', hy', hz', hn'] at heq
      linarith
    exact_mod_cast hq
  exact no_typeI_of_odd_square hm_odd ⟨x, y, z, hx, hy, hz, heq_nat, hdvd_x, hcop_y, hcop_z⟩

private lemma solvesOnClass_typeII_absurd {M : ℕ} {r : ℤ} {P₁ P₂ P₃ : Polynomial ℚ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M))
    (h : SolvesOnClass M r P₁ P₂ P₃)
    (hz1 : P₁.eval 0 ≠ 0) (hz2 : P₂.eval 0 = 0) (hz3 : P₃.eval 0 = 0) : False := by
  let D := denProd P₁ * denProd P₂ * denProd P₃
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (denProd_pos P₁) (denProd_pos P₂)) (denProd_pos P₃)
  have hD1 : ∀ i, (P₁.coeff i).den ∣ D := fun i =>
    dvd_trans (coeff_den_dvd_denProd P₁ i) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hD2 : ∀ i, (P₂.coeff i).den ∣ D := fun i =>
    dvd_trans (coeff_den_dvd_denProd P₂ i) (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  have hD3 : ∀ i, (P₃.coeff i).den ∣ D := fun i =>
    dvd_trans (coeff_den_dvd_denProd P₃ i) (dvd_mul_left _ _)
  have hmap1 := clearDenom_map_eq P₁ hD1
  have hmap2 := clearDenom_map_eq P₂ hD2
  have hmap3 := clearDenom_map_eq P₃ hD3
  let c₁ := (clearDenom P₁ D).eval 0
  have hc1_nz : c₁ ≠ 0 := by
    intro h0
    have hq : ((c₁ : ℤ) : ℚ) = (D : ℚ) * P₁.eval 0 := by
      have : ((clearDenom P₁ D).map (Int.castRingHom ℚ)).eval 0 = (D : ℚ) * P₁.eval 0 := by
        rw [hmap1, Polynomial.eval_mul, Polynomial.eval_C]
      simpa [c₁] using this
    rw [h0, Int.cast_zero] at hq
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') hz1) hq.symm
  let K := D * c₁.natAbs
  have hK_pos : 0 < K := Nat.mul_pos hD_pos (Int.natAbs_pos.mpr hc1_nz)
  rcases h with ⟨N₀, _, hsol⟩
  obtain ⟨m, hm_odd, hm_ge, hcop_K, hm_mod⟩ :=
    exists_odd_sq_modEq_coprime hM hcop hsq hK_pos N₀
  obtain ⟨x, y, z, hx, hy, hz, hp1, hp2, hp3, heq⟩ := hsol (m ^ 2) hm_ge hm_mod
  have hcop_D : Nat.Coprime (m ^ 2) D := hcop_K.coprime_dvd_right (dvd_mul_right D c₁.natAbs)
  have hcop_c1 : Nat.Coprime (m ^ 2) c₁.natAbs := hcop_K.coprime_dvd_right (dvd_mul_left c₁.natAbs D)
  have hcop_x : Nat.Coprime (m ^ 2) x := coprime_of_eval_ne_zero hcop_c1 hmap1 hp1
  have hdvd_y : m ^ 2 ∣ y := dvd_of_eval_zero hcop_D hmap2 hz2 hp2
  have hdvd_z : m ^ 2 ∣ z := dvd_of_eval_zero hcop_D hmap3 hz3 hp3
  have heq_nat : 4 * x * y * z = m ^ 2 * (y * z + x * z + x * y) := by
    have hm_pos : 0 < m := hm_odd.pos
    have hm2_pos : 0 < m ^ 2 := by positivity
    have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
    have hn' : ((m ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm2_pos.ne'
    have hq : (4 : ℚ) * x * y * z = ((m ^ 2 : ℕ) : ℚ) * (y * z + x * z + x * y) := by
      field_simp [hx', hy', hz', hn'] at heq
      linarith
    exact_mod_cast hq
  exact no_typeII_of_odd_square hm_odd ⟨x, y, z, hx, hy, hz, heq_nat, hcop_x, hdvd_y, hdvd_z⟩

/-- **Mordell / Yamamoto / Elsholtz–Tao Type I Polynomial Obstruction**:
If `r mod M` is a primitive quadratic residue (`0 < M`, `Nat.Coprime r.natAbs M`,
`IsSquare (r : ZMod M)`), then there is NO Type I polynomial solution for `r mod M`. -/
theorem no_typeI_poly_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ TypeISolvableByPoly M r := by
  rintro ⟨P₁, P₂, P₃, hsol, hcases⟩
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
  · exact solvesOnClass_typeI_absurd hM hcop hsq hsol h1 h2 h3
  · exact solvesOnClass_typeI_absurd hM hcop hsq (solvesOnClass_perm12 hsol) h2 h1 h3
  · exact solvesOnClass_typeI_absurd hM hcop hsq (solvesOnClass_perm13 hsol) h3 h2 h1

/-- **Mordell / Yamamoto / Elsholtz–Tao Type II Polynomial Obstruction**:
If `r mod M` is a primitive quadratic residue (`0 < M`, `Nat.Coprime r.natAbs M`,
`IsSquare (r : ZMod M)`), then there is NO Type II polynomial solution for `r mod M`. -/
theorem no_typeII_poly_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ TypeIISolvableByPoly M r := by
  rintro ⟨P₁, P₂, P₃, hsol, hcases⟩
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
  · exact solvesOnClass_typeII_absurd hM hcop hsq hsol h1 h2 h3
  · exact solvesOnClass_typeII_absurd hM hcop hsq (solvesOnClass_perm12 hsol) h2 h1 h3
  · exact solvesOnClass_typeII_absurd hM hcop hsq (solvesOnClass_perm13 hsol) h3 h2 h1

/-- **Mordell / Yamamoto / Elsholtz–Tao General Polynomial Obstruction**:
If `r mod M` is a primitive quadratic residue (`0 < M`, `Nat.Coprime r.natAbs M`,
`IsSquare (r : ZMod M)`), then the residue class `r mod M` is NOT solvable by polynomials
(neither Type I nor Type II, nor any triple `P₁, P₂, P₃ ∈ ℚ[X]`). -/
theorem not_solvableByPolynomials_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ SolvableByPolynomials M r := by
  rintro ⟨P₁, P₂, P₃, hsol⟩
  rcases solvesOnClass_typeI_or_typeII hM hcop hsol with hI | hII
  · exact no_typeI_poly_of_isSquare hM hcop hsq ⟨P₁, P₂, P₃, hI⟩
  · exact no_typeII_poly_of_isSquare hM hcop hsq ⟨P₁, P₂, P₃, hII⟩

/-! ### 4. Equivalence & Obstruction for Parametric `ℤ[t]` Identities -/

/-- Convert `x ∈ ℤ[t]` into `P ∈ ℚ[X]` via `t = (X - r) / M`, so `P(M*t + r) = x(t)`. -/
noncomputable def toClassPoly (M : ℕ) (r : ℤ) (p : Polynomial ℤ) : Polynomial ℚ :=
  (p.map (Int.castRingHom ℚ)).comp ((Polynomial.X - Polynomial.C (r : ℚ)) * Polynomial.C ((M : ℚ)⁻¹))

lemma toClassPoly_eval_add {M : ℕ} (hM : 0 < M) (r : ℤ) (p : Polynomial ℤ) (t : ℤ) :
    (toClassPoly M r p).eval ((M : ℚ) * t + r) = ((p.eval t : ℤ) : ℚ) := by
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have harg : (((M : ℚ) * t + r) - r) * (M : ℚ)⁻¹ = (t : ℚ) := by
    field_simp [hMq]
    ring
  rw [toClassPoly, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, harg, Polynomial.eval_map]
  change p.eval₂ (Int.castRingHom ℚ) ((Int.castRingHom ℚ) t) = (Int.castRingHom ℚ) (p.eval t)
  exact Polynomial.eval₂_hom (Int.castRingHom ℚ) t

private lemma linearClassPoly_isPrimitive {M : ℕ} {r : ℤ} (_hM : 0 < M)
    (hcop : Nat.Coprime r.natAbs M) : (linearClassPoly M r).IsPrimitive := by
  intro a ha
  rcases ha with ⟨q, hq⟩
  have h0 : r = a * q.coeff 0 := by
    have hc := congr_arg (fun p => p.coeff 0) hq
    simp only [linearClassPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] at hc
    simpa using hc
  have h1 : (M : ℤ) = a * q.coeff 1 := by
    have hc := congr_arg (fun p => p.coeff 1) hq
    simp only [linearClassPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] at hc
    simpa using hc
  have ha_r : a.natAbs ∣ r.natAbs := by
    have : r.natAbs = a.natAbs * (q.coeff 0).natAbs := by rw [h0, Int.natAbs_mul]
    exact ⟨(q.coeff 0).natAbs, this⟩
  have ha_M : a.natAbs ∣ M := by
    have : M = a.natAbs * (q.coeff 1).natAbs := by
      have := congr_arg Int.natAbs h1
      simpa [Int.natAbs_mul] using this
    exact ⟨(q.coeff 1).natAbs, this⟩
  have ha_eq : a.natAbs = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd ha_r ha_M)
  exact Int.isUnit_iff_natAbs_eq.mpr ha_eq

lemma linearClassPoly_dvd_iff_toClassPoly_eval_zero {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (p : Polynomial ℤ) :
    linearClassPoly M r ∣ p ↔ (toClassPoly M r p).eval 0 = 0 := by
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hmap_L : (linearClassPoly M r).map (Int.castRingHom ℚ) =
      Polynomial.C (M : ℚ) * (Polynomial.X - Polynomial.C (-(r : ℚ) / M)) := by
    have hr_eq : (M : ℚ) * (-(r : ℚ) / M) = -(r : ℚ) := by
      rw [neg_div, mul_neg, mul_div_cancel₀ _ hMq]
    rw [linearClassPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_X]
    simp only [eq_intCast, Int.cast_natCast]
    rw [mul_sub, ← Polynomial.C_mul, hr_eq, Polynomial.C_neg, sub_neg_eq_add]
  have heval_zero : (toClassPoly M r p).eval 0 = (p.map (Int.castRingHom ℚ)).eval (-(r : ℚ) / M) := by
    simp [toClassPoly, div_eq_mul_inv, neg_mul]
  rw [heval_zero,
    Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast (linearClassPoly M r) p
      (linearClassPoly_isPrimitive hM hcop),
    hmap_L]
  have hunit : IsUnit (Polynomial.C (M : ℚ)) := Polynomial.isUnit_C.mpr (Ne.isUnit hMq)
  rw [hunit.mul_left_dvd, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

/-- Bridge from `SolvesParamPolyZ` (`x, y, z ∈ ℤ[t]`) to `SolvesOnClass` (`P₁, P₂, P₃ ∈ ℚ[X]`). -/
theorem solvesOnClass_of_solvesParamPolyZ {M : ℕ} {r : ℤ} {x y z : Polynomial ℤ}
    (hM : 0 < M) (h : SolvesParamPolyZ M r x y z) :
    SolvesOnClass M r (toClassPoly M r x) (toClassPoly M r y) (toClassPoly M r z) := by
  rcases h with ⟨⟨t₀, hpos⟩, hid⟩
  refine ⟨max 1 ((M : ℤ) * t₀ + r).toNat, le_max_left 1 _, fun n hn hmod => ?_⟩
  have hn_ge_t0 : (M : ℤ) * t₀ + r ≤ (n : ℤ) := by
    have h1 : ((M : ℤ) * t₀ + r).toNat ≤ n := le_trans (le_max_right _ _) hn
    omega
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hn_eq : (n : ℤ) = (M : ℤ) * t + r := by linarith
  have ht_ge : t₀ ≤ t := by
    have : (M : ℤ) * t₀ ≤ (M : ℤ) * t := by linarith
    have hMz : (0 : ℤ) < M := by exact_mod_cast hM
    nlinarith
  obtain ⟨hx_pos, hy_pos, hz_pos⟩ := hpos t ht_ge
  let xv := (x.eval t).toNat
  let yv := (y.eval t).toNat
  let zv := (z.eval t).toNat
  have hxv : (xv : ℤ) = x.eval t := Int.toNat_of_nonneg hx_pos.le
  have hyv : (yv : ℤ) = y.eval t := Int.toNat_of_nonneg hy_pos.le
  have hzv : (zv : ℤ) = z.eval t := Int.toNat_of_nonneg hz_pos.le
  have hxv_pos : 0 < xv := by omega
  have hyv_pos : 0 < yv := by omega
  have hzv_pos : 0 < zv := by omega
  have hn_q : (n : ℚ) = (M : ℚ) * t + r := by exact_mod_cast hn_eq
  refine ⟨xv, yv, zv, hxv_pos, hyv_pos, hzv_pos, ?_, ?_, ?_, ?_⟩
  · rw [hn_q, toClassPoly_eval_add hM r x t, ← hxv, Int.cast_natCast]
  · rw [hn_q, toClassPoly_eval_add hM r y t, ← hyv, Int.cast_natCast]
  · rw [hn_q, toClassPoly_eval_add hM r z t, ← hzv, Int.cast_natCast]
  · have heval_id := congr_arg (Polynomial.eval t) hid
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      linearClassPoly, Polynomial.eval_C, Polynomial.eval_X] at heval_id
    have heval_q : (4 : ℚ) * xv * yv * zv = (n : ℚ) * (yv * zv + xv * zv + xv * yv) := by
      have : (4 : ℤ) * x.eval t * y.eval t * z.eval t =
          ((M : ℤ) * t + r) * (y.eval t * z.eval t + x.eval t * z.eval t + x.eval t * y.eval t) :=
        heval_id
      rw [← hxv, ← hyv, ← hzv, ← hn_eq] at this
      exact_mod_cast this
    have hn_pos : 0 < n := lt_of_lt_of_le (le_max_left 1 _) hn
    have hx' : (xv : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hxv_pos.ne'
    have hy' : (yv : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hyv_pos.ne'
    have hz' : (zv : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hzv_pos.ne'
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    field_simp [hx', hy', hz', hn']
    linarith

/-- Any `ℤ[t]` identity positive for large `t` solving `4/(Mt+r) = 1/x + 1/y + 1/z` pointwise
satisfies the formal `ℤ[t]` polynomial identity `SolvesParamPolyZ`. -/
theorem solvesParamPolyZ_of_eventually_rat_eq {M : ℕ} {r : ℤ} {x y z : Polynomial ℤ}
    (hM : 0 < M) (t₀ : ℤ)
    (hpos : ∀ t : ℤ, t₀ ≤ t → 0 < x.eval t ∧ 0 < y.eval t ∧ 0 < z.eval t)
    (heq : ∀ t : ℤ, t₀ ≤ t → ((M : ℚ) * t + r) ≠ 0 →
      (4 / ((M : ℚ) * t + r)) =
        1 / ((x.eval t : ℤ) : ℚ) + 1 / ((y.eval t : ℤ) : ℚ) + 1 / ((z.eval t : ℤ) : ℚ)) :
    SolvesParamPolyZ M r x y z := by
  refine ⟨⟨t₀, hpos⟩, ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  let T := max t₀ (|r| + 1)
  let f : ℕ → ℤ := fun k => T + k
  have hf_inj : Function.Injective f := fun a b h => by
    dsimp only [f] at h
    omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  have hk_ge : t₀ ≤ T + k := by omega
  have hm_ne : ((M : ℚ) * (T + k : ℤ) + r) ≠ 0 := by
    have hMz : (1 : ℤ) ≤ M := by exact_mod_cast hM
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hr1 : |r| + 1 ≤ T + k := by omega
    have hmul : (1 : ℤ) * (|r| + 1) ≤ (M : ℤ) * (T + k) :=
      mul_le_mul hMz hr1 (by positivity) (by positivity)
    have hge1 : (1 : ℤ) ≤ (M : ℤ) * (T + k) + r := by
      have hrle : -|r| ≤ r := neg_abs_le r
      linarith
    intro h0
    have hz0 : (M : ℤ) * (T + k) + r = 0 := by exact_mod_cast h0
    omega
  obtain ⟨hx, hy, hz⟩ := hpos (T + k) hk_ge
  have hx' : ((x.eval (T + k) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx.ne'
  have hy' : ((y.eval (T + k) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy.ne'
  have hz' : ((z.eval (T + k) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz.ne'
  have hq := heq (T + k) hk_ge hm_ne
  field_simp [hx', hy', hz', hm_ne] at hq
  push_cast at hq
  have hzq : (((4 * x * y * z).eval (T + k) : ℤ) : ℚ) =
      (((linearClassPoly M r * (y * z + x * z + x * y)).eval (T + k) : ℤ) : ℚ) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      linearClassPoly, Polynomial.eval_C, Polynomial.eval_X, Int.cast_mul, Int.cast_add,
      Int.cast_ofNat, Int.cast_natCast]
    linarith
  exact_mod_cast hzq

/-- Every parametric `ℤ[t]` solution on a primitive class is either Type I or Type II. -/
theorem solvesParamPolyZ_typeI_or_typeII {M : ℕ} {r : ℤ} {x y z : Polynomial ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (h : SolvesParamPolyZ M r x y z) :
    IsTypeIPolyZ M r x y z ∨ IsTypeIIPolyZ M r x y z := by
  have hclass := solvesOnClass_of_solvesParamPolyZ hM h
  have hdvd := fun p => linearClassPoly_dvd_iff_toClassPoly_eval_zero hM hcop p
  rcases solvesOnClass_typeI_or_typeII hM hcop hclass with ⟨_, h1⟩ | ⟨_, h2⟩
  · left
    refine ⟨h, ?_⟩
    rcases h1 with ⟨a, b, c⟩ | ⟨b, a, c⟩ | ⟨c, a, b⟩
    · exact Or.inl ⟨(hdvd x).mpr a, mt (hdvd y).mp b, mt (hdvd z).mp c⟩
    · exact Or.inr (Or.inl ⟨(hdvd y).mpr b, mt (hdvd x).mp a, mt (hdvd z).mp c⟩)
    · exact Or.inr (Or.inr ⟨(hdvd z).mpr c, mt (hdvd x).mp a, mt (hdvd y).mp b⟩)
  · right
    refine ⟨h, ?_⟩
    rcases h2 with ⟨a, b, c⟩ | ⟨b, a, c⟩ | ⟨c, a, b⟩
    · exact Or.inl ⟨mt (hdvd x).mp a, (hdvd y).mpr b, (hdvd z).mpr c⟩
    · exact Or.inr (Or.inl ⟨mt (hdvd y).mp b, (hdvd x).mpr a, (hdvd z).mpr c⟩)
    · exact Or.inr (Or.inr ⟨mt (hdvd z).mp c, (hdvd x).mpr a, (hdvd y).mpr b⟩)

/-- **Mordell / Yamamoto / Elsholtz–Tao Obstruction (Type I over `ℤ[t]`)**:
If `r` is a primitive quadratic residue mod `M`, there is NO Type I polynomial identity
`x, y, z ∈ ℤ[t]` (positive for large `t`) solving `4 / (M * t + r) = 1 / x + 1 / y + 1 / z`. -/
theorem no_typeI_polyZ_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ ∃ x y z : Polynomial ℤ, IsTypeIPolyZ M r x y z := by
  rintro ⟨x, y, z, hsol, hcases⟩
  have hclass := solvesOnClass_of_solvesParamPolyZ hM hsol
  have hdvd := fun p => linearClassPoly_dvd_iff_toClassPoly_eval_zero hM hcop p
  apply no_typeI_poly_of_isSquare hM hcop hsq
  refine ⟨toClassPoly M r x, toClassPoly M r y, toClassPoly M r z, hclass, ?_⟩
  rcases hcases with ⟨a, b, c⟩ | ⟨b, a, c⟩ | ⟨c, a, b⟩
  · exact Or.inl ⟨(hdvd x).mp a, mt (hdvd y).mpr b, mt (hdvd z).mpr c⟩
  · exact Or.inr (Or.inl ⟨(hdvd y).mp b, mt (hdvd x).mpr a, mt (hdvd z).mpr c⟩)
  · exact Or.inr (Or.inr ⟨(hdvd z).mp c, mt (hdvd x).mpr a, mt (hdvd y).mpr b⟩)

/-- **Mordell / Yamamoto / Elsholtz–Tao Obstruction (Type II over `ℤ[t]`)**:
If `r` is a primitive quadratic residue mod `M`, there is NO Type II polynomial identity
`x, y, z ∈ ℤ[t]` (positive for large `t`) solving `4 / (M * t + r) = 1 / x + 1 / y + 1 / z`. -/
theorem no_typeII_polyZ_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ ∃ x y z : Polynomial ℤ, IsTypeIIPolyZ M r x y z := by
  rintro ⟨x, y, z, hsol, hcases⟩
  have hclass := solvesOnClass_of_solvesParamPolyZ hM hsol
  have hdvd := fun p => linearClassPoly_dvd_iff_toClassPoly_eval_zero hM hcop p
  apply no_typeII_poly_of_isSquare hM hcop hsq
  refine ⟨toClassPoly M r x, toClassPoly M r y, toClassPoly M r z, hclass, ?_⟩
  rcases hcases with ⟨a, b, c⟩ | ⟨b, a, c⟩ | ⟨c, a, b⟩
  · exact Or.inl ⟨mt (hdvd x).mpr a, (hdvd y).mp b, (hdvd z).mp c⟩
  · exact Or.inr (Or.inl ⟨mt (hdvd y).mpr b, (hdvd x).mp a, (hdvd z).mp c⟩)
  · exact Or.inr (Or.inr ⟨mt (hdvd z).mpr c, (hdvd x).mp a, (hdvd y).mp b⟩)

/-- **Mordell / Yamamoto / Elsholtz–Tao General Obstruction over `ℤ[t]`**:
If `r` is a primitive quadratic residue mod `M`, there are NO polynomials `x, y, z ∈ ℤ[t]`
(positive for large `t`) solving `4 / (M * t + r) = 1 / x + 1 / y + 1 / z` identically. -/
theorem no_paramPolyZ_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ ∃ x y z : Polynomial ℤ, SolvesParamPolyZ M r x y z := by
  rintro ⟨x, y, z, hsol⟩
  exact not_solvableByPolynomials_of_isSquare hM hcop hsq
    ⟨toClassPoly M r x, toClassPoly M r y, toClassPoly M r z,
      solvesOnClass_of_solvesParamPolyZ hM hsol⟩

/-! ### 5. Explicit Specialization to the 6 Stubborn Residue Classes Modulo 840 -/

/-- The 6 stubborn residue classes modulo 840: `{1, 121, 169, 289, 361, 529}`. -/
def stubbornResiduesMod840 : List ℕ := [1, 121, 169, 289, 361, 529]

theorem stubbornMod840_coprime_and_isSquare {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    Nat.Coprime r 840 ∧ IsSquare ((r : ℤ) : ZMod 840) := by
  simp only [stubbornResiduesMod840, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, ⟨1, by decide⟩⟩
  · exact ⟨by decide, ⟨11, by decide⟩⟩
  · exact ⟨by decide, ⟨13, by decide⟩⟩
  · exact ⟨by decide, ⟨17, by decide⟩⟩
  · exact ⟨by decide, ⟨19, by decide⟩⟩
  · exact ⟨by decide, ⟨23, by decide⟩⟩

/-- None of the 6 stubborn residue classes `{1, 121, 169, 289, 361, 529} (mod 840)` is
Type I solvable by polynomials. -/
theorem no_typeI_poly_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ TypeISolvableByPoly 840 r := by
  obtain ⟨hcop, hsq⟩ := stubbornMod840_coprime_and_isSquare hr
  exact no_typeI_poly_of_isSquare (by decide) (by simpa using hcop) hsq

/-- None of the 6 stubborn residue classes `{1, 121, 169, 289, 361, 529} (mod 840)` is
Type II solvable by polynomials. -/
theorem no_typeII_poly_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ TypeIISolvableByPoly 840 r := by
  obtain ⟨hcop, hsq⟩ := stubbornMod840_coprime_and_isSquare hr
  exact no_typeII_poly_of_isSquare (by decide) (by simpa using hcop) hsq

/-- None of the 6 stubborn residue classes `{1, 121, 169, 289, 361, 529} (mod 840)` is
solvable by polynomials (`ℚ[X]`). -/
theorem no_poly_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ SolvableByPolynomials 840 r := by
  obtain ⟨hcop, hsq⟩ := stubbornMod840_coprime_and_isSquare hr
  exact not_solvableByPolynomials_of_isSquare (by decide) (by simpa using hcop) hsq

/-- None of the 6 stubborn residue classes `{1, 121, 169, 289, 361, 529} (mod 840)` admits
a Type I `ℤ[t]` polynomial identity positive for large `t`. -/
theorem no_typeI_polyZ_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ ∃ x y z : Polynomial ℤ, IsTypeIPolyZ 840 r x y z := by
  obtain ⟨hcop, hsq⟩ := stubbornMod840_coprime_and_isSquare hr
  exact no_typeI_polyZ_of_isSquare (by decide) (by simpa using hcop) hsq

/-- None of the 6 stubborn residue classes `{1, 121, 169, 289, 361, 529} (mod 840)` admits
a Type II `ℤ[t]` polynomial identity positive for large `t`. -/
theorem no_typeII_polyZ_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ ∃ x y z : Polynomial ℤ, IsTypeIIPolyZ 840 r x y z := by
  obtain ⟨hcop, hsq⟩ := stubbornMod840_coprime_and_isSquare hr
  exact no_typeII_polyZ_of_isSquare (by decide) (by simpa using hcop) hsq

/-- None of the 6 stubborn residue classes `{1, 121, 169, 289, 361, 529} (mod 840)` admits
a Type I, Type II, or any parametric `ℤ[t]` identity positive for large `t`. -/
theorem no_paramPolyZ_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ ∃ x y z : Polynomial ℤ, SolvesParamPolyZ 840 r x y z := by
  obtain ⟨hcop, hsq⟩ := stubbornMod840_coprime_and_isSquare hr
  exact no_paramPolyZ_of_isSquare (by decide) (by simpa using hcop) hsq

end ErdosTrackA
