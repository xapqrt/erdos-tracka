import ErdosTrackA.Defs
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Vanishing of Type I and Type II Solutions for Odd Perfect Squares

This module formalizes Proposition 1.2 / Section 6 of Elsholtz–Tao (2013, arXiv:1107.1010)
(originally due to Schinzel, Yamamoto, and Mordell): for every positive odd perfect square
`n = m ^ 2`, there are NO Type I solutions (`no_typeI_of_odd_square`) and NO Type II solutions
(`no_typeII_of_odd_square`) to `4 / n = 1 / x + 1 / y + 1 / z`.

The proof decomposes any Type I or Type II solution for a general `n > 0` into Elsholtz–Tao
parameters `(a, b, c, d, e)` using `Nat.gcd` splitting, and then applies Mathlib's
`jacobiSym` quadratic reciprocity and supplementary laws (`at_neg_one`, `at_two`).
-/

namespace ErdosTrackA

open scoped NumberTheorySymbols

/-- Elementary GCD triple-splitting lemma: if `x', y', z' > 0` have `gcd(x', y', z') = 1`
and each divides the product of the other two, then `(x', y', z') = (a*b, a*c, b*c)`. -/
private lemma gcd_split_triple {x' y' z' : ℕ}
    (hx' : 0 < x') (hy' : 0 < y') (_hz' : 0 < z')
    (hcop : Nat.Coprime x' (Nat.gcd y' z'))
    (h1 : x' ∣ y' * z') (h2 : y' ∣ x' * z') (h3 : z' ∣ x' * y') :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      x' = a * b ∧ y' = a * c ∧ z' = b * c := by
  set a := Nat.gcd x' y'
  have ha : 0 < a := Nat.gcd_pos_of_pos_left y' hx'
  obtain ⟨b, hb_eq⟩ := Nat.gcd_dvd_left x' y'
  obtain ⟨c, hc_eq⟩ := Nat.gcd_dvd_right x' y'
  change x' = a * b at hb_eq
  change y' = a * c at hc_eq
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hb_eq ▸ hx')
  have hc : 0 < c := Nat.pos_of_mul_pos_left (hc_eq ▸ hy')
  have hcop_bc : Nat.Coprime b c := by
    have hdiv := Nat.coprime_div_gcd_div_gcd ha (m := x') (n := y')
    have hxb : x' / a = b := by rw [hb_eq, Nat.mul_div_cancel_left _ ha]
    have hyc : y' / a = c := by rw [hc_eq, Nat.mul_div_cancel_left _ ha]
    rwa [hxb, hyc] at hdiv
  have hcop_az : Nat.Coprime a z' := by
    rw [Nat.Coprime]
    have hd1 : Nat.gcd a z' ∣ x' := Nat.dvd_trans (Nat.gcd_dvd_left a z') (Nat.gcd_dvd_left x' y')
    have hd2 : Nat.gcd a z' ∣ Nat.gcd y' z' :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left a z') (Nat.gcd_dvd_right x' y'))
        (Nat.gcd_dvd_right a z')
    exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2)
  have hzdvd : z' ∣ b * c := by
    have hmul : z' ∣ (a * a) * (b * c) := by
      have hxy : x' * y' = (a * a) * (b * c) := by rw [hb_eq, hc_eq]; ring
      rwa [← hxy]
    exact (hcop_az.symm.mul_right hcop_az.symm).dvd_of_dvd_mul_left hmul
  have hbdvd : b ∣ z' := by
    have hmul : a * b ∣ a * (c * z') := by
      have hyz : y' * z' = a * (c * z') := by rw [hc_eq]; ring
      rwa [← hb_eq, ← hyz]
    exact hcop_bc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left ha hmul)
  have hcdvd : c ∣ z' := by
    have hmul : a * c ∣ a * (b * z') := by
      have hxz : x' * z' = a * (b * z') := by rw [hb_eq]; ring
      rwa [← hc_eq, ← hxz]
    exact hcop_bc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left ha hmul)
  have hbcdvd : b * c ∣ z' := hcop_bc.mul_dvd_of_dvd_of_dvd hbdvd hcdvd
  exact ⟨a, b, c, ha, hb, hc, hb_eq, hc_eq, Nat.dvd_antisymm hzdvd hbcdvd⟩

/-- Elsholtz–Tao Proposition 2.1 (`\Sigma^I_n`): every Type I solution for `n > 0`
yields positive `(a, b, c, d, e)` with `4*a*b*d = n*e + 1`, `c*e = a + b`, and `gcd(n, a*b*d) = 1`. -/
private lemma typeI_elsholtzTao_params {n x y z : ℕ} (hn : 0 < n) (h : IsTypeISolution n x y z) :
    ∃ a b c d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      4 * a * b * d = n * e + 1 ∧ c * e = a + b ∧ Nat.Coprime n (a * b * d) := by
  rcases h with ⟨hx, hy, hz, heq, ⟨x₀, rfl⟩, hny, hnz⟩
  have hx₀ : 0 < x₀ := Nat.pos_of_mul_pos_left hx
  have hcore0 : 4 * x₀ * y * z = y * z + n * x₀ * z + n * x₀ * y := by
    apply Nat.eq_of_mul_eq_mul_left hn
    linear_combination heq
  set d := Nat.gcd x₀ (Nat.gcd y z)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx₀
  obtain ⟨x', hx'_eq⟩ := Nat.gcd_dvd_left x₀ (Nat.gcd y z)
  obtain ⟨y', hy'_eq⟩ := Nat.dvd_trans (Nat.gcd_dvd_right x₀ (Nat.gcd y z)) (Nat.gcd_dvd_left y z)
  obtain ⟨z', hz'_eq⟩ := Nat.dvd_trans (Nat.gcd_dvd_right x₀ (Nat.gcd y z)) (Nat.gcd_dvd_right y z)
  change x₀ = d * x' at hx'_eq
  change y = d * y' at hy'_eq
  change z = d * z' at hz'_eq
  have hx' : 0 < x' := Nat.pos_of_mul_pos_left (hx'_eq ▸ hx₀)
  have hy' : 0 < y' := Nat.pos_of_mul_pos_left (hy'_eq ▸ hy)
  have hz' : 0 < z' := Nat.pos_of_mul_pos_left (hz'_eq ▸ hz)
  have hcop_xyz : Nat.Coprime x' (Nat.gcd y' z') := by
    have hdiv := Nat.coprime_div_gcd_div_gcd hd (m := x₀) (n := Nat.gcd y z)
    have h1 : x₀ / d = x' := by rw [hx'_eq, Nat.mul_div_cancel_left _ hd]
    have hg : d * Nat.gcd y' z' = Nat.gcd y z := by
      rw [← Nat.gcd_mul_left, ← hy'_eq, ← hz'_eq]
    have h2 : Nat.gcd y z / d = Nat.gcd y' z' := by rw [← hg, Nat.mul_div_cancel_left _ hd]
    rwa [h1, h2] at hdiv
  have hny' : Nat.Coprime n y' := hny.coprime_dvd_right ⟨d, by rw [hy'_eq, mul_comm]⟩
  have hnz' : Nat.Coprime n z' := hnz.coprime_dvd_right ⟨d, by rw [hz'_eq, mul_comm]⟩
  have hnd : Nat.Coprime n d := hny.coprime_dvd_right ⟨y', hy'_eq⟩
  have hcore1 : 4 * d * x' * y' * z' = y' * z' + n * x' * y' + n * x' * z' := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hd)
    have h0 : 4 * (d * x') * (d * y') * (d * z') =
        (d * y') * (d * z') + n * (d * x') * (d * z') + n * (d * x') * (d * y') := by
      rwa [← hx'_eq, ← hy'_eq, ← hz'_eq]
    linear_combination h0
  have hcore1_z : (4 : ℤ) * d * x' * y' * z' = y' * z' + n * x' * y' + n * x' * z' := by
    exact_mod_cast hcore1
  have h1 : x' ∣ y' * z' := by
    have hcm : (x' : ℤ) ∣ (y' : ℤ) * z' := ⟨4 * (d : ℤ) * y' * z' - n * (y' + z'), by linarith⟩
    exact Int.natCast_dvd.mp hcm
  have h2 : y' ∣ x' * z' := by
    have hcm : (y' : ℤ) ∣ (n : ℤ) * (x' * z') := ⟨4 * (d : ℤ) * x' * z' - (z' + n * x'), by linarith⟩
    exact hny'.symm.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hcm)
  have h3 : z' ∣ x' * y' := by
    have hcm : (z' : ℤ) ∣ (n : ℤ) * (x' * y') := ⟨4 * (d : ℤ) * x' * y' - (y' + n * x'), by linarith⟩
    exact hnz'.symm.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hcm)
  obtain ⟨a, b, c, ha, hb, hc, rfl, rfl, rfl⟩ :=
    gcd_split_triple hx' hy' hz' hcop_xyz h1 h2 h3
  have habc : 0 < a * b * c := by positivity
  have hcore2 : 4 * a * b * c * d = n * a + n * b + c := by
    apply Nat.eq_of_mul_eq_mul_left habc
    linear_combination hcore1
  have hcore2_z : (4 : ℤ) * a * b * c * d = n * a + n * b + c := by exact_mod_cast hcore2
  have hnc : Nat.Coprime n c := hny'.coprime_dvd_right (Nat.dvd_mul_left c a)
  have hc_dvd : c ∣ a + b := by
    have hcm : (c : ℤ) ∣ (n : ℤ) * (a + b) := ⟨4 * (a : ℤ) * b * d - 1, by linarith⟩
    exact hnc.symm.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hcm)
  obtain ⟨e, he_eq⟩ := hc_dvd
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | he'
    · simp at he_eq; omega
    · exact he'
  have h4abd : 4 * a * b * d = n * e + 1 := by
    apply Nat.eq_of_mul_eq_mul_left hc
    have hce : c * e = a + b := he_eq.symm
    have hcore2' : c * (4 * a * b * d) = n * (a + b) + c := by linear_combination hcore2
    rw [← hce] at hcore2'
    linear_combination hcore2'
  have hna : Nat.Coprime n a := hny'.coprime_dvd_right (Nat.dvd_mul_right a c)
  have hnb : Nat.Coprime n b := hnz'.coprime_dvd_right (Nat.dvd_mul_right b c)
  exact ⟨a, b, c, d, e, ha, hb, hc, hd, he, h4abd, he_eq.symm,
    (hna.mul_right hnb).mul_right hnd⟩

/-- Elsholtz–Tao Proposition 2.3 (`\Sigma^{II}_n`): every Type II solution for `n > 0`
yields positive `(a, b, c, d, e)` with `4*a*b*d = n + e`, `c*e = a + b`, and `gcd(n, a*b*d) = 1`. -/
private lemma typeII_elsholtzTao_params {n x y z : ℕ} (hn : 0 < n) (h : IsTypeIISolution n x y z) :
    ∃ a b c d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      4 * a * b * d = n + e ∧ c * e = a + b ∧ Nat.Coprime n (a * b * d) := by
  rcases h with ⟨hx, hy, hz, heq, hnx, ⟨y₀, rfl⟩, ⟨z₀, rfl⟩⟩
  have hy₀ : 0 < y₀ := Nat.pos_of_mul_pos_left hy
  have hz₀ : 0 < z₀ := Nat.pos_of_mul_pos_left hz
  have hcore0 : 4 * x * y₀ * z₀ = n * y₀ * z₀ + x * z₀ + x * y₀ := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn hn)
    linear_combination heq
  set d := Nat.gcd x (Nat.gcd y₀ z₀)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  obtain ⟨x', hx'_eq⟩ := Nat.gcd_dvd_left x (Nat.gcd y₀ z₀)
  obtain ⟨y', hy'_eq⟩ := Nat.dvd_trans (Nat.gcd_dvd_right x (Nat.gcd y₀ z₀)) (Nat.gcd_dvd_left y₀ z₀)
  obtain ⟨z', hz'_eq⟩ := Nat.dvd_trans (Nat.gcd_dvd_right x (Nat.gcd y₀ z₀)) (Nat.gcd_dvd_right y₀ z₀)
  change x = d * x' at hx'_eq
  change y₀ = d * y' at hy'_eq
  change z₀ = d * z' at hz'_eq
  have hx' : 0 < x' := Nat.pos_of_mul_pos_left (hx'_eq ▸ hx)
  have hy' : 0 < y' := Nat.pos_of_mul_pos_left (hy'_eq ▸ hy₀)
  have hz' : 0 < z' := Nat.pos_of_mul_pos_left (hz'_eq ▸ hz₀)
  have hcop_xyz : Nat.Coprime x' (Nat.gcd y' z') := by
    have hdiv := Nat.coprime_div_gcd_div_gcd hd (m := x) (n := Nat.gcd y₀ z₀)
    have h1 : x / d = x' := by rw [hx'_eq, Nat.mul_div_cancel_left _ hd]
    have hg : d * Nat.gcd y' z' = Nat.gcd y₀ z₀ := by
      rw [← Nat.gcd_mul_left, ← hy'_eq, ← hz'_eq]
    have h2 : Nat.gcd y₀ z₀ / d = Nat.gcd y' z' := by rw [← hg, Nat.mul_div_cancel_left _ hd]
    rwa [h1, h2] at hdiv
  have hnx' : Nat.Coprime n x' := hnx.coprime_dvd_right ⟨d, by rw [hx'_eq, mul_comm]⟩
  have hnd : Nat.Coprime n d := hnx.coprime_dvd_right ⟨x', hx'_eq⟩
  have hcore1 : 4 * d * x' * y' * z' = n * y' * z' + x' * y' + x' * z' := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hd)
    have h0 : 4 * (d * x') * (d * y') * (d * z') =
        n * (d * y') * (d * z') + (d * x') * (d * z') + (d * x') * (d * y') := by
      rwa [← hx'_eq, ← hy'_eq, ← hz'_eq]
    linear_combination h0
  have hcore1_z : (4 : ℤ) * d * x' * y' * z' = n * y' * z' + x' * y' + x' * z' := by
    exact_mod_cast hcore1
  have h1 : x' ∣ y' * z' := by
    have hcm : (x' : ℤ) ∣ (n : ℤ) * (y' * z') := ⟨4 * (d : ℤ) * y' * z' - (y' + z'), by linarith⟩
    exact hnx'.symm.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hcm)
  have h2 : y' ∣ x' * z' := by
    have hcm : (y' : ℤ) ∣ (x' : ℤ) * z' := ⟨4 * (d : ℤ) * x' * z' - (n * z' + x'), by linarith⟩
    exact Int.natCast_dvd.mp hcm
  have h3 : z' ∣ x' * y' := by
    have hcm : (z' : ℤ) ∣ (x' : ℤ) * y' := ⟨4 * (d : ℤ) * x' * y' - (n * y' + x'), by linarith⟩
    exact Int.natCast_dvd.mp hcm
  obtain ⟨a, b, c, ha, hb, hc, rfl, rfl, rfl⟩ :=
    gcd_split_triple hx' hy' hz' hcop_xyz h1 h2 h3
  have habc : 0 < a * b * c := by positivity
  have hcore2 : 4 * a * b * c * d = n * c + a + b := by
    apply Nat.eq_of_mul_eq_mul_left habc
    linear_combination hcore1
  have hcore2_z : (4 : ℤ) * a * b * c * d = n * c + a + b := by exact_mod_cast hcore2
  have hc_dvd : c ∣ a + b := by
    have hcm : (c : ℤ) ∣ (a : ℤ) + b := ⟨4 * (a : ℤ) * b * d - n, by linarith⟩
    exact Int.natCast_dvd.mp hcm
  obtain ⟨e, he_eq⟩ := hc_dvd
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | he'
    · simp at he_eq; omega
    · exact he'
  have h4abd : 4 * a * b * d = n + e := by
    apply Nat.eq_of_mul_eq_mul_left hc
    have hce : c * e = a + b := he_eq.symm
    have hcore2' : c * (4 * a * b * d) = c * n + (a + b) := by linear_combination hcore2
    rw [← hce] at hcore2'
    linear_combination hcore2'
  have hna : Nat.Coprime n a := hnx'.coprime_dvd_right (Nat.dvd_mul_right a b)
  have hnb : Nat.Coprime n b := hnx'.coprime_dvd_right (Nat.dvd_mul_left b a)
  exact ⟨a, b, c, d, e, ha, hb, hc, hd, he, h4abd, he_eq.symm,
    (hna.mul_right hnb).mul_right hnd⟩

/-- Core Jacobi-symbol / quadratic-reciprocity contradiction shared by Type I and Type II
obstructions for odd perfect squares. -/
private lemma jacobi_odd_square_absurd {a b e : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (he4 : e % 4 = 3) (hcop_ae : Nat.Coprime a e)
    (hab_mod : ((a : ℤ) * b) % e = (-(a : ℤ) ^ 2) % e)
    (heven : 2 ∣ a * b → e % 8 = 7)
    (hqr : ∀ q, Odd q → q ∣ a * b → J((e : ℤ) | q) = ZMod.χ₄ q) :
    False := by
  have he_odd : Odd e := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three he4)
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  obtain ⟨k, q, hq_ndvd2, hab_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hab_pos.ne' 2 (by decide)
  have hq_odd : Odd q := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hq_ndvd2)
  have hq_dvd : q ∣ a * b := ⟨2 ^ k, by rw [hab_eq, mul_comm]⟩
  have heq : J((e : ℤ) | q) = ZMod.χ₄ q := hqr q hq_odd hq_dvd
  have hj_qe : J((q : ℤ) | e) = 1 := by
    have hrec := jacobiSym.quadratic_reciprocity hq_odd he_odd
    rw [heq] at hrec
    have hpow : (-1 : ℤ) ^ (q / 2 * (e / 2)) = ZMod.χ₄ q := by
      rw [mul_comm, pow_mul, ZMod.neg_one_pow_div_two_of_three_mod_four he4,
        ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hq_odd)]
    rw [hpow] at hrec
    have hχ : (ZMod.χ₄ q : ℤ) ^ 2 = 1 := by
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq_odd) with h | h <;>
        [rw [ZMod.χ₄_nat_one_mod_four h]; rw [ZMod.χ₄_nat_three_mod_four h]] <;> decide
    calc J((q : ℤ) | e)
        = (ZMod.χ₄ q : ℤ) * ZMod.χ₄ q := hrec
      _ = (ZMod.χ₄ q : ℤ) ^ 2 := by ring
      _ = 1 := hχ
  have hj_abe : J(((a : ℤ) * b) | e) = -1 := by
    have hcop_z : Int.gcd (a : ℤ) e = 1 := by simpa [Int.gcd_natCast_natCast] using hcop_ae
    rw [jacobiSym.mod_left' hab_mod, neg_eq_neg_one_mul, jacobiSym.mul_left,
      jacobiSym.at_neg_one he_odd, ZMod.χ₄_nat_three_mod_four he4, jacobiSym.sq_one' hcop_z]
    ring
  have hpow2 : J((a : ℤ) * b | e) = (ZMod.χ₈ e : ℤ) ^ k * J((q : ℤ) | e) := by
    have : ((a : ℤ) * b) = ((2 : ℤ) ^ k) * (q : ℤ) := by exact_mod_cast hab_eq
    rw [this, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two he_odd]
  rw [hj_abe, hj_qe, mul_one] at hpow2
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hpow2
  · have h2dvd : 2 ∣ a * b := by
      rw [hab_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') q
    have he8 : e % 8 = 7 := heven h2dvd
    have hχ8 : (ZMod.χ₈ e : ℤ) = 1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight]
      have he_mod2 : e % 2 ≠ 0 := by omega
      simp [he_mod2, he8]
    rw [hχ8, one_pow] at hpow2
    omega

private lemma odd_sq_mod_eight {m : ℕ} (hm : Odd m) : m ^ 2 % 8 = 1 := by
  obtain ⟨t, rfl⟩ := hm
  have h2dvd : 2 ∣ t * (t + 1) := by
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  obtain ⟨u, hu⟩ := h2dvd
  have hsq : (2 * t + 1) ^ 2 = 8 * u + 1 := by
    have : 4 * (t * (t + 1)) = 8 * u := by rw [hu]; ring
    linarith [show (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 by ring]
  omega

/-- **Elsholtz–Tao Proposition 1.2 (Type I Vanishing for Odd Squares)**:
No positive odd perfect square `m ^ 2` admits a Type I solution to `4 / n = 1 / x + 1 / y + 1 / z`. -/
theorem no_typeI_of_odd_square {m : ℕ} (hm : Odd m) : ¬ HasTypeISolution (m ^ 2) := by
  rintro ⟨x, y, z, hI⟩
  have hm_pos : 0 < m := hm.pos
  have hn_pos : 0 < m ^ 2 := by positivity
  obtain ⟨a, b, c, d, e, ha, hb, _, _, he, h4abd, hce, hcop⟩ :=
    typeI_elsholtzTao_params hn_pos hI
  have hm2_mod8 : m ^ 2 % 8 = 1 := odd_sq_mod_eight hm
  have hm2_mod4 : m ^ 2 % 4 = 1 := by omega
  have he4 : e % 4 = 3 := by
    have h4 : (4 * a * b * d) % 4 = (m ^ 2 * e + 1) % 4 := congr_arg (· % 4) h4abd
    have hlhs : (4 * a * b * d) % 4 = 0 := by
      rw [show 4 * a * b * d = 4 * (a * b * d) by ring, Nat.mul_mod_right]
    rw [hlhs, Nat.add_mod, Nat.mul_mod, hm2_mod4] at h4
    omega
  have hcop_ae : Nat.Coprime a e := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have hg1 : Nat.gcd a e ∣ 4 * a * b * d :=
      Nat.dvd_trans (Nat.gcd_dvd_left a e) ⟨4 * b * d, by ring⟩
    have hg2 : Nat.gcd a e ∣ m ^ 2 * e :=
      Nat.dvd_trans (Nat.gcd_dvd_right a e) (Nat.dvd_mul_left e (m ^ 2))
    rw [h4abd] at hg1
    exact (Nat.dvd_add_right hg2).mp hg1
  have hab_mod : ((a : ℤ) * b) % e = (-(a : ℤ) ^ 2) % e := by
    have hz : (c : ℤ) * e = a + b := by exact_mod_cast hce
    have hmul : (a : ℤ) * b - (-(a : ℤ) ^ 2) = (e : ℤ) * (a * c) := by linarith [show (a : ℤ) * (c * e) = a * (a + b) by rw [hz]]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hmul]
    exact Int.mul_emod_right _ _
  have heven : 2 ∣ a * b → e % 8 = 7 := by
    rintro ⟨k, hk⟩
    have h8 : 4 * a * b * d = 8 * (k * d) := by linear_combination 4 * d * hk
    have hmod : (8 * (k * d)) % 8 = (m ^ 2 * e + 1) % 8 := congr_arg (· % 8) (h8 ▸ h4abd)
    rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod, hm2_mod8] at hmod
    omega
  have hqr : ∀ q, Odd q → q ∣ a * b → J((e : ℤ) | q) = ZMod.χ₄ q := by
    intro q hq_odd hq_dvd
    have hcop_mq : Nat.Coprime m q := by
      have h2 : Nat.Coprime (m ^ 2) q :=
        hcop.coprime_dvd_right (Nat.dvd_trans hq_dvd (Nat.dvd_mul_right _ d))
      exact h2.coprime_dvd_left (dvd_pow_self m (by decide))
    have hmq_mod : ((m : ℤ) ^ 2 * e) % q = (-1 : ℤ) % q := by
      have hqab : q * (a * b / q) = a * b := Nat.mul_div_cancel' hq_dvd
      have hz1 : (4 : ℤ) * a * b * d = m ^ 2 * e + 1 := by exact_mod_cast h4abd
      have hz2 : (q : ℤ) * ((a * b / q : ℕ) : ℤ) = a * b := by exact_mod_cast hqab
      have hdiff : (m : ℤ) ^ 2 * e - (-1 : ℤ) = (q : ℤ) * (4 * ((a * b / q : ℕ) : ℤ) * d) := by
        linarith [show (4 : ℤ) * d * (q * ((a * b / q : ℕ) : ℤ)) = 4 * a * b * d by rw [hz2]; ring]
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hdiff]
      exact Int.mul_emod_right _ _
    have hcop_mqz : Int.gcd (m : ℤ) q = 1 := by simpa [Int.gcd_natCast_natCast] using hcop_mq
    have hjm : J((m : ℤ) ^ 2 | q) = 1 := jacobiSym.sq_one' hcop_mqz
    have hlhs : J((m : ℤ) ^ 2 * e | q) = J((e : ℤ) | q) := by
      rw [jacobiSym.mul_left, hjm, one_mul]
    rw [← hlhs, jacobiSym.mod_left' hmq_mod, jacobiSym.at_neg_one hq_odd]
  exact jacobi_odd_square_absurd ha hb he4 hcop_ae hab_mod heven hqr

/-- **Elsholtz–Tao Proposition 1.2 (Type II Vanishing for Odd Squares)**:
No positive odd perfect square `m ^ 2` admits a Type II solution to `4 / n = 1 / x + 1 / y + 1 / z`. -/
theorem no_typeII_of_odd_square {m : ℕ} (hm : Odd m) : ¬ HasTypeIISolution (m ^ 2) := by
  rintro ⟨x, y, z, hII⟩
  have hm_pos : 0 < m := hm.pos
  have hn_pos : 0 < m ^ 2 := by positivity
  obtain ⟨a, b, c, d, e, ha, hb, _, _, he, h4abd, hce, hcop⟩ :=
    typeII_elsholtzTao_params hn_pos hII
  have hm2_mod8 : m ^ 2 % 8 = 1 := odd_sq_mod_eight hm
  have hm2_mod4 : m ^ 2 % 4 = 1 := by omega
  have he4 : e % 4 = 3 := by
    have h4 : (4 * a * b * d) % 4 = (m ^ 2 + e) % 4 := congr_arg (· % 4) h4abd
    have hlhs : (4 * a * b * d) % 4 = 0 := by
      rw [show 4 * a * b * d = 4 * (a * b * d) by ring, Nat.mul_mod_right]
    rw [hlhs, Nat.add_mod, hm2_mod4] at h4
    omega
  have hcop_ae : Nat.Coprime a e := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have hg1 : Nat.gcd a e ∣ 4 * a * b * d :=
      Nat.dvd_trans (Nat.gcd_dvd_left a e) ⟨4 * b * d, by ring⟩
    have hg2 : Nat.gcd a e ∣ e := Nat.gcd_dvd_right a e
    have hgm2 : Nat.gcd a e ∣ m ^ 2 := by
      rw [h4abd] at hg1
      exact (Nat.dvd_add_left hg2).mp hg1
    have hga : Nat.gcd a e ∣ a * b * d :=
      Nat.dvd_trans (Nat.gcd_dvd_left a e) ⟨b * d, by ring⟩
    exact hcop ▸ Nat.dvd_gcd hgm2 hga
  have hab_mod : ((a : ℤ) * b) % e = (-(a : ℤ) ^ 2) % e := by
    have hz : (c : ℤ) * e = a + b := by exact_mod_cast hce
    have hmul : (a : ℤ) * b - (-(a : ℤ) ^ 2) = (e : ℤ) * (a * c) := by linarith [show (a : ℤ) * (c * e) = a * (a + b) by rw [hz]]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hmul]
    exact Int.mul_emod_right _ _
  have heven : 2 ∣ a * b → e % 8 = 7 := by
    rintro ⟨k, hk⟩
    have h8 : 4 * a * b * d = 8 * (k * d) := by linear_combination 4 * d * hk
    have hmod : (8 * (k * d)) % 8 = (m ^ 2 + e) % 8 := congr_arg (· % 8) (h8 ▸ h4abd)
    rw [Nat.mul_mod_right, Nat.add_mod, hm2_mod8] at hmod
    omega
  have hqr : ∀ q, Odd q → q ∣ a * b → J((e : ℤ) | q) = ZMod.χ₄ q := by
    intro q hq_odd hq_dvd
    have hcop_mq : Nat.Coprime m q := by
      have h2 : Nat.Coprime (m ^ 2) q :=
        hcop.coprime_dvd_right (Nat.dvd_trans hq_dvd (Nat.dvd_mul_right _ d))
      exact h2.coprime_dvd_left (dvd_pow_self m (by decide))
    have heq_mod : (e : ℤ) % q = (-(m : ℤ) ^ 2) % q := by
      have hqab : q * (a * b / q) = a * b := Nat.mul_div_cancel' hq_dvd
      have hz1 : (4 : ℤ) * a * b * d = m ^ 2 + e := by exact_mod_cast h4abd
      have hz2 : (q : ℤ) * ((a * b / q : ℕ) : ℤ) = a * b := by exact_mod_cast hqab
      have hdiff : (e : ℤ) - (-(m : ℤ) ^ 2) = (q : ℤ) * (4 * ((a * b / q : ℕ) : ℤ) * d) := by
        linarith [show (4 : ℤ) * d * (q * ((a * b / q : ℕ) : ℤ)) = 4 * a * b * d by rw [hz2]; ring]
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hdiff]
      exact Int.mul_emod_right _ _
    have hcop_mqz : Int.gcd (m : ℤ) q = 1 := by simpa [Int.gcd_natCast_natCast] using hcop_mq
    have hjm : J((m : ℤ) ^ 2 | q) = 1 := jacobiSym.sq_one' hcop_mqz
    rw [jacobiSym.mod_left' heq_mod, neg_eq_neg_one_mul, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd, hjm, mul_one]
  exact jacobi_odd_square_absurd ha hb he4 hcop_ae hab_mod heven hqr

end ErdosTrackA
