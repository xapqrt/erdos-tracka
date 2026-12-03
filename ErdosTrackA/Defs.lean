import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Erdős–Straus Conjecture: Core Definitions, Bridge, and Type I / Type II Polynomial Notions

This file formalizes:
1. The Erdős–Straus conjecture over `ℚ` (`ErdosStraus`), the cleared-denominator form over `ℕ`
   (`ErdosStrausNat`, matching `erdos/base/ErdosStraus.lean`), and the strictly distinct
   formulation (`ErdosStrausDistinct`, matching `google-deepmind/formal-conjectures` problem 242),
   together with logical bridges between them.
2. Elsholtz–Tao Type I and Type II integer solutions (`IsTypeISolution`, `IsTypeIISolution`),
   and the exact classification `erdosStraus_odd_prime_iff_typeI_or_typeII` for odd primes.
3. Elsholtz–Tao polynomial solvability on primitive residue classes (`SolvesOnClass`,
   `SolvableByPolynomials`, `IsTypeIPoly`, `IsTypeIIPoly`), as well as parametric integer
   polynomial identities `4 / (M * t + r) = 1 / x(t) + 1 / y(t) + 1 / z(t)` over `ℤ[X]`
   (`SolvesParamPolyZ`, `IsTypeIPolyZ`, `IsTypeIIPolyZ`).

Reference: C. Elsholtz and T. Tao, "Counting the number of solutions to the Erdős–Straus
equation on unit fractions", J. Aust. Math. Soc. 94 (2013), arXiv:1107.1010.
-/

namespace ErdosTrackA

/-! ### 1. Erdős–Straus Formulations & Bridge -/

/-- The Erdős–Straus predicate over `ℚ`: `4 / n = 1 / x + 1 / y + 1 / z` with `x, y, z : ℕ` positive. -/
def ErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- Cleared-denominator formulation over `ℕ` (matching `ErdosStraus.ErdosStraus` in `erdos/base`). -/
def ErdosStrausNat (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- Strictly distinct formulation (`1 ≤ x < y < z`), matching `FormalConjectures/ErdosProblems/242.lean`. -/
def ErdosStrausDistinct (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- Bridge between the Mathlib rational statement and the base `ℕ` cleared-denominator statement. -/
theorem erdosStraus_iff_nat (n : ℕ) : ErdosStraus n ↔ ErdosStrausNat n := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hpos : (0 : ℚ) < 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by positivity
      simp only [Nat.cast_zero, div_zero] at h
      linarith
    · have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
      have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
      have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
      have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hq : (4 : ℚ) * x * y * z = n * (y * z + x * z + x * y) := by
        field_simp [hx', hy', hz', hn'] at h
        linarith
      exact_mod_cast hq
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [zero_mul] at h
      have : 0 < 4 * x * y * z := by positivity
      omega
    · have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
      have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
      have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
      have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hq : (4 : ℚ) * x * y * z = n * (y * z + x * z + x * y) := by exact_mod_cast h
      field_simp [hx', hy', hz', hn']
      linarith

theorem erdosStrausDistinct_imp_erdosStraus {n : ℕ} (h : ErdosStrausDistinct n) :
    ErdosStraus n := by
  rcases h with ⟨x, y, z, hx, hxy, hyz, heq⟩
  exact ⟨x, y, z, by omega, by omega, by omega, heq⟩

/-! ### 2. Elsholtz–Tao Type I & Type II Integer Solutions -/

/-- A solution `(x, y, z)` to `4/n = 1/x + 1/y + 1/z` is **Type I** (Elsholtz–Tao) if
`n ∣ x` and `Nat.Coprime n y ∧ Nat.Coprime n z`. -/
def IsTypeISolution (n x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y) ∧
    n ∣ x ∧ Nat.Coprime n y ∧ Nat.Coprime n z

/-- A solution `(x, y, z)` to `4/n = 1/x + 1/y + 1/z` is **Type II** (Elsholtz–Tao) if
`Nat.Coprime n x` and `n ∣ y ∧ n ∣ z`. -/
def IsTypeIISolution (n x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y) ∧
    Nat.Coprime n x ∧ n ∣ y ∧ n ∣ z

def HasTypeISolution (n : ℕ) : Prop :=
  ∃ x y z : ℕ, IsTypeISolution n x y z

def HasTypeIISolution (n : ℕ) : Prop :=
  ∃ x y z : ℕ, IsTypeIISolution n x y z

theorem hasTypeISolution_imp {n : ℕ} (h : HasTypeISolution n) : ErdosStraus n := by
  rcases h with ⟨x, y, z, hx, hy, hz, heq, _⟩
  exact (erdosStraus_iff_nat n).mpr ⟨x, y, z, hx, hy, hz, heq⟩

theorem hasTypeIISolution_imp {n : ℕ} (h : HasTypeIISolution n) : ErdosStraus n := by
  rcases h with ⟨x, y, z, hx, hy, hz, heq, _⟩
  exact (erdosStraus_iff_nat n).mpr ⟨x, y, z, hx, hy, hz, heq⟩

/-- Every solution for an odd prime `p` is (up to permutation) either Type I or Type II
(Elsholtz–Tao, Section 1, eq. (1.3)). -/
theorem erdosStraus_odd_prime_iff_typeI_or_typeII {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ErdosStraus p ↔ HasTypeISolution p ∨ HasTypeIISolution p := by
  constructor
  · intro hes
    rw [erdosStraus_iff_nat] at hes
    rcases hes with ⟨x, y, z, hx, hy, hz, heq⟩
    have hp_not_dvd_4 : ¬ p ∣ 4 := by
      intro h4
      have := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)
      rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] at this
      subst this
      exact absurd hodd (by decide)
    have hpdvd : p ∣ x * y * z := by
      have h4 : p ∣ 4 * (x * y * z) := ⟨y * z + x * z + x * y, by linear_combination heq⟩
      exact (hp.dvd_mul.mp h4).resolve_left hp_not_dvd_4
    have hnot_all : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
      rintro ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩
      have hx' : 0 < x' := Nat.pos_of_mul_pos_left hx
      have hy' : 0 < y' := Nat.pos_of_mul_pos_left hy
      have hz' : 0 < z' := Nat.pos_of_mul_pos_left hz
      have hp_pos : 0 < p := hp.pos
      have hp0 : 0 < p * p * p := by positivity
      have hcore : 4 * x' * y' * z' = y' * z' + x' * z' + x' * y' := by
        apply Nat.eq_of_mul_eq_mul_left hp0
        linear_combination heq
      have h1 : y' * z' ≤ x' * (y' * z') := Nat.le_mul_of_pos_left _ hx'
      have h2 : x' * z' ≤ y' * (x' * z') := Nat.le_mul_of_pos_left _ hy'
      have h3 : x' * y' ≤ z' * (x' * y') := Nat.le_mul_of_pos_left _ hz'
      have hpos : 0 < x' * y' * z' := by positivity
      have hcore' : 4 * (x' * y' * z') = y' * z' + x' * z' + x' * y' := by linear_combination hcore
      have h1' : y' * z' ≤ x' * y' * z' := by linarith
      have h2' : x' * z' ≤ x' * y' * z' := by linarith
      have h3' : x' * y' ≤ x' * y' * z' := by linarith
      omega
    have cop_of_not_dvd : ∀ u, ¬ p ∣ u → Nat.Coprime p u :=
      fun u hu => hp.coprime_iff_not_dvd.mpr hu
    by_cases hx_d : p ∣ x
    · by_cases hy_d : p ∣ y
      · by_cases hz_d : p ∣ z
        · exact absurd ⟨hx_d, hy_d, hz_d⟩ hnot_all
        · right
          refine ⟨z, x, y, hz, hx, hy, by linear_combination heq,
            cop_of_not_dvd z hz_d, hx_d, hy_d⟩
      · by_cases hz_d : p ∣ z
        · right
          refine ⟨y, x, z, hy, hx, hz, by linear_combination heq,
            cop_of_not_dvd y hy_d, hx_d, hz_d⟩
        · left
          refine ⟨x, y, z, hx, hy, hz, heq,
            hx_d, cop_of_not_dvd y hy_d, cop_of_not_dvd z hz_d⟩
    · by_cases hy_d : p ∣ y
      · by_cases hz_d : p ∣ z
        · right
          refine ⟨x, y, z, hx, hy, hz, heq,
            cop_of_not_dvd x hx_d, hy_d, hz_d⟩
        · left
          refine ⟨y, x, z, hy, hx, hz, by linear_combination heq,
            hy_d, cop_of_not_dvd x hx_d, cop_of_not_dvd z hz_d⟩
      · have hz_d : p ∣ z := by
          rcases hp.dvd_mul.mp hpdvd with hxy | hz'
          · rcases hp.dvd_mul.mp hxy with hx' | hy'
            · exact absurd hx' hx_d
            · exact absurd hy' hy_d
          · exact hz'
        left
        refine ⟨z, x, y, hz, hx, hy, by linear_combination heq,
          hz_d, cop_of_not_dvd x hx_d, cop_of_not_dvd y hy_d⟩
  · rintro (hI | hII)
    · exact hasTypeISolution_imp hI
    · exact hasTypeIISolution_imp hII

/-! ### 3. Elsholtz–Tao Polynomial Solvability & Type I / Type II Polynomial Identities -/

/-- `(P₁, P₂, P₃) ∈ ℚ[X]³` solves the congruence `n ≡ r (mod M)` by polynomials
(Elsholtz–Tao, Section 1): for all sufficiently large `n ≥ N₀` in `r mod M`,
`P₁(n), P₂(n), P₃(n)` are positive integers satisfying `4 / n = 1 / P₁(n) + 1 / P₂(n) + 1 / P₃(n)`. -/
def SolvesOnClass (M : ℕ) (r : ℤ) (P₁ P₂ P₃ : Polynomial ℚ) : Prop :=
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ n : ℕ, N₀ ≤ n → (n : ℤ) ≡ r [ZMOD M] →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        P₁.eval (n : ℚ) = x ∧ P₂.eval (n : ℚ) = y ∧ P₃.eval (n : ℚ) = z ∧
        (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- A residue class `r mod M` is **solvable by polynomials** (Elsholtz–Tao, Section 1). -/
def SolvableByPolynomials (M : ℕ) (r : ℤ) : Prop :=
  ∃ P₁ P₂ P₃ : Polynomial ℚ, SolvesOnClass M r P₁ P₂ P₃

/-- A polynomial solution `(P₁, P₂, P₃)` on `r mod M` is **Type I** (Elsholtz–Tao) if
exactly one of `P₁, P₂, P₃` has zero constant term (`P_i(0) = 0`). -/
def IsTypeIPoly (M : ℕ) (r : ℤ) (P₁ P₂ P₃ : Polynomial ℚ) : Prop :=
  SolvesOnClass M r P₁ P₂ P₃ ∧
    ((P₁.eval 0 = 0 ∧ P₂.eval 0 ≠ 0 ∧ P₃.eval 0 ≠ 0) ∨
     (P₂.eval 0 = 0 ∧ P₁.eval 0 ≠ 0 ∧ P₃.eval 0 ≠ 0) ∨
     (P₃.eval 0 = 0 ∧ P₁.eval 0 ≠ 0 ∧ P₂.eval 0 ≠ 0))

/-- A polynomial solution `(P₁, P₂, P₃)` on `r mod M` is **Type II** (Elsholtz–Tao) if
exactly two of `P₁, P₂, P₃` have zero constant term (`P_i(0) = 0`). -/
def IsTypeIIPoly (M : ℕ) (r : ℤ) (P₁ P₂ P₃ : Polynomial ℚ) : Prop :=
  SolvesOnClass M r P₁ P₂ P₃ ∧
    ((P₁.eval 0 ≠ 0 ∧ P₂.eval 0 = 0 ∧ P₃.eval 0 = 0) ∨
     (P₂.eval 0 ≠ 0 ∧ P₁.eval 0 = 0 ∧ P₃.eval 0 = 0) ∨
     (P₃.eval 0 ≠ 0 ∧ P₁.eval 0 = 0 ∧ P₂.eval 0 = 0))

def TypeISolvableByPoly (M : ℕ) (r : ℤ) : Prop :=
  ∃ P₁ P₂ P₃ : Polynomial ℚ, IsTypeIPoly M r P₁ P₂ P₃

def TypeIISolvableByPoly (M : ℕ) (r : ℤ) : Prop :=
  ∃ P₁ P₂ P₃ : Polynomial ℚ, IsTypeIIPoly M r P₁ P₂ P₃

/-- The linear polynomial `M * t + r ∈ ℤ[t]`. -/
noncomputable def linearClassPoly (M : ℕ) (r : ℤ) : Polynomial ℤ :=
  Polynomial.C (M : ℤ) * Polynomial.X + Polynomial.C r

/-- Parametric polynomial identity over `ℤ[t]`: `x, y, z ∈ ℤ[t]` take positive integer values
for all sufficiently large `t` and solve `4 / (M * t + r) = 1 / x(t) + 1 / y(t) + 1 / z(t)`
identically (cleared denominators in `ℤ[t]`). -/
def SolvesParamPolyZ (M : ℕ) (r : ℤ) (x y z : Polynomial ℤ) : Prop :=
  (∃ t₀ : ℤ, ∀ t : ℤ, t₀ ≤ t → 0 < x.eval t ∧ 0 < y.eval t ∧ 0 < z.eval t) ∧
    4 * x * y * z = linearClassPoly M r * (y * z + x * z + x * y)

/-- Type I parametric polynomial identity over `ℤ[t]`: `(M t + r)` divides exactly one of
`x, y, z` in `ℤ[t]`. -/
def IsTypeIPolyZ (M : ℕ) (r : ℤ) (x y z : Polynomial ℤ) : Prop :=
  let L := linearClassPoly M r
  SolvesParamPolyZ M r x y z ∧
    ((L ∣ x ∧ ¬ L ∣ y ∧ ¬ L ∣ z) ∨
     (L ∣ y ∧ ¬ L ∣ x ∧ ¬ L ∣ z) ∨
     (L ∣ z ∧ ¬ L ∣ x ∧ ¬ L ∣ y))

/-- Type II parametric polynomial identity over `ℤ[t]`: `(M t + r)` divides exactly two of
`x, y, z` in `ℤ[t]`. -/
def IsTypeIIPolyZ (M : ℕ) (r : ℤ) (x y z : Polynomial ℤ) : Prop :=
  let L := linearClassPoly M r
  SolvesParamPolyZ M r x y z ∧
    ((¬ L ∣ x ∧ L ∣ y ∧ L ∣ z) ∨
     (¬ L ∣ y ∧ L ∣ x ∧ L ∣ z) ∨
     (¬ L ∣ z ∧ L ∣ x ∧ L ∣ y))

end ErdosTrackA
