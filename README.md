# ErdosTrackA — Erdős–Straus Polynomial & Odd-Square Obstructions in Lean 4 + Mathlib

Formalization of the Mordell / Yamamoto / Elsholtz–Tao Type I, Type II, and general polynomial obstructions for the Erdős–Straus equation

$$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z} \qquad (x, y, z \in \mathbb{Z}_{>0})$$

using Lean 4 (`v4.36.0`) and Mathlib, with **zero `sorry`**, **zero custom `axiom`**, and **zero `native_decide`**.

Reference: C. Elsholtz and T. Tao, *"Counting the number of solutions to the Erdős–Straus equation on unit fractions"*, J. Aust. Math. Soc. **94** (2013), [arXiv:1107.1010](https://arxiv.org/abs/1107.1010) (Sections 1, 2, 6, and 10).

---

## 1. Literature Audit (Non-Duplication)

Before formalizing, existing repositories and literature were checked:

1. **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/242.lean`):
   Contains only the open conjecture statements `erdos_242` (`1 ≤ x < y < z`, `(4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by sorry`) and `erdos_242.variants.schinzel_generalization` (with `sorry`). No proofs or obstruction theorems exist there.
2. **`leanprover-community/mathlib4`**:
   Contains no Erdős–Straus conjecture statements or Egyptian-fraction obstruction theorems. It provides the underlying quadratic reciprocity / Jacobi symbol (`Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol`), Chinese remainder theorem (`Mathlib.Data.Nat.ChineseRemainder`), and polynomial Gauss lemma infrastructure used here.
3. **External formalizations** (e.g., Joseph Fletcher, *joscode.com*):
   Proves equivalence between the Erdős–Straus conjecture and a multiplicative reformulation over primes $p \equiv 1 \pmod 4$, not Type I/II polynomial obstructions.
4. **Local verified base (`erdos/base/ErdosStraus.lean`)**:
   A zero-Mathlib Lean `v4.36.0` development defining `ErdosStraus.ErdosStraus (n : Nat)` and finite residue covering reductions. `ErdosTrackA` does **not** import `erdos/base`; instead, `ErdosTrackA.Defs` restates the cleared-denominator form as `ErdosStrausNat` and proves `erdosStraus_iff_nat` as a bridge.

---

## 2. Project Layout

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
- `lakefile.toml`: depends on `mathlib` at revision `v4.36.0`
- `ErdosTrackA.lean`: root library module importing all submodules below
- `ErdosTrackA/Defs.lean`: Erdős–Straus formulations (`ErdosStraus`, `ErdosStrausNat`, `ErdosStrausDistinct`), bridges (`erdosStraus_iff_nat`, `erdosStrausDistinct_imp_erdosStraus`), Elsholtz–Tao integer Type I / Type II solutions (`IsTypeISolution`, `IsTypeIISolution`, `HasTypeISolution`, `HasTypeIISolution`, `erdosStraus_odd_prime_iff_typeI_or_typeII`), and polynomial solvability over `ℚ[X]` (`SolvesOnClass`, `SolvableByPolynomials`, `IsTypeIPoly`, `IsTypeIIPoly`, `TypeISolvableByPoly`, `TypeIISolvableByPoly`) and `ℤ[t]` (`SolvesParamPolyZ`, `IsTypeIPolyZ`, `IsTypeIIPolyZ`).
- `ErdosTrackA/OddSquareObstruction.lean`: Elsholtz–Tao Section 6 / Yamamoto obstruction — no odd square $m^2$ admits a Type I or Type II solution (`no_typeI_of_odd_square`, `no_typeII_of_odd_square`), proved via `Nat.gcd` triple decomposition and Jacobi symbol quadratic reciprocity (`jacobiSym.quadratic_reciprocity`, `jacobiSym.at_neg_one`, `jacobiSym.at_two`).
- `ErdosTrackA/PolynomialObstruction.lean`: Algebraic Type I/II classification for polynomial identities (`solvesOnClass_typeI_or_typeII`, `solvesParamPolyZ_typeI_or_typeII`), CRT lifting to coprime odd squares (`exists_odd_sq_modEq_coprime`), full general primitive-QR polynomial obstructions over `ℚ[X]` and `ℤ[t]`, and explicit specialization to `[1, 121, 169, 289, 361, 529]` modulo `840`.

---

## 3. Main Definitions & Theorem Statements

### Bridges & Integer Type I / Type II (`ErdosTrackA/Defs.lean`)

```lean
def ErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

def ErdosStrausNat (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

def ErdosStrausDistinct (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

theorem erdosStraus_iff_nat (n : ℕ) : ErdosStraus n ↔ ErdosStrausNat n

theorem erdosStrausDistinct_imp_erdosStraus {n : ℕ} (h : ErdosStrausDistinct n) :
    ErdosStraus n

theorem erdosStraus_odd_prime_iff_typeI_or_typeII {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ErdosStraus p ↔ HasTypeISolution p ∨ HasTypeIISolution p
```

### Odd-Square Obstruction (`ErdosTrackA/OddSquareObstruction.lean`)

```lean
theorem no_typeI_of_odd_square {m : ℕ} (hm : Odd m) : ¬ HasTypeISolution (m ^ 2)

theorem no_typeII_of_odd_square {m : ℕ} (hm : Odd m) : ¬ HasTypeIISolution (m ^ 2)
```

### Polynomial Solvability & Type I / Type II Classification (`ErdosTrackA/Defs.lean`, `PolynomialObstruction.lean`)

```lean
def SolvesOnClass (M : ℕ) (r : ℤ) (P₁ P₂ P₃ : Polynomial ℚ) : Prop :=
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ n : ℕ, N₀ ≤ n → (n : ℤ) ≡ r [ZMOD M] →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        P₁.eval (n : ℚ) = x ∧ P₂.eval (n : ℚ) = y ∧ P₃.eval (n : ℚ) = z ∧
        (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

def SolvesParamPolyZ (M : ℕ) (r : ℤ) (x y z : Polynomial ℤ) : Prop :=
  (∃ t₀ : ℤ, ∀ t : ℤ, t₀ ≤ t → 0 < x.eval t ∧ 0 < y.eval t ∧ 0 < z.eval t) ∧
    4 * x * y * z = linearClassPoly M r * (y * z + x * z + x * y)

theorem solvesOnClass_typeI_or_typeII {M : ℕ} {r : ℤ} {P₁ P₂ P₃ : Polynomial ℚ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (h : SolvesOnClass M r P₁ P₂ P₃) :
    IsTypeIPoly M r P₁ P₂ P₃ ∨ IsTypeIIPoly M r P₁ P₂ P₃

theorem solvesParamPolyZ_typeI_or_typeII {M : ℕ} {r : ℤ} {x y z : Polynomial ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (h : SolvesParamPolyZ M r x y z) :
    IsTypeIPolyZ M r x y z ∨ IsTypeIIPolyZ M r x y z
```

### General Mordell / Yamamoto / Elsholtz–Tao Obstruction (`ErdosTrackA/PolynomialObstruction.lean`)

Over `ℚ[X]` (arbitrary rational polynomials taking positive integer values on large $n \equiv r \pmod M$):

```lean
theorem no_typeI_poly_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ TypeISolvableByPoly M r

theorem no_typeII_poly_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ TypeIISolvableByPoly M r

theorem not_solvableByPolynomials_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ SolvableByPolynomials M r
```

Over `ℤ[t]` (parametric integer polynomials $x(t), y(t), z(t) \in \mathbb{Z}[t]$ positive for large $t$ solving $4 / (M t + r) = 1 / x(t) + 1 / y(t) + 1 / z(t)$):

```lean
theorem no_typeI_polyZ_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ ∃ x y z : Polynomial ℤ, IsTypeIPolyZ M r x y z

theorem no_typeII_polyZ_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ ∃ x y z : Polynomial ℤ, IsTypeIIPolyZ M r x y z

theorem no_paramPolyZ_of_isSquare {M : ℕ} {r : ℤ}
    (hM : 0 < M) (hcop : Nat.Coprime r.natAbs M) (hsq : IsSquare (r : ZMod M)) :
    ¬ ∃ x y z : Polynomial ℤ, SolvesParamPolyZ M r x y z
```

### Explicit Mod-840 Corollaries (`stubbornResiduesMod840 = [1, 121, 169, 289, 361, 529]`)

```lean
theorem no_typeI_poly_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ TypeISolvableByPoly 840 r

theorem no_typeII_poly_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ TypeIISolvableByPoly 840 r

theorem no_poly_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ SolvableByPolynomials 840 r

theorem no_typeI_polyZ_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ ∃ x y z : Polynomial ℤ, IsTypeIPolyZ 840 r x y z

theorem no_typeII_polyZ_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ ∃ x y z : Polynomial ℤ, IsTypeIIPolyZ 840 r x y z

theorem no_paramPolyZ_mod840_of_mem {r : ℕ} (hr : r ∈ stubbornResiduesMod840) :
    ¬ ∃ x y z : Polynomial ℤ, SolvesParamPolyZ 840 r x y z
```

---

## 4. Faithfulness, Generalizations, and Omissions

- **Faithful to Elsholtz–Tao (`arXiv:1107.1010`)**:
  - Formalizes **both** Elsholtz–Tao's `ℚ[X]` definition (`SolvesOnClass`, `SolvableByPolynomials` in Section 1 / Section 10) **and** parametric `ℤ[t]` identities (`SolvesParamPolyZ`, proven equivalent via substitution `t = (X - r) / M` and `solvesParamPolyZ_of_eventually_rat_eq`).
  - Proves the **full general quadratic-residue obstruction** for arbitrary `M > 0` and primitive quadratic residue `r` mod `M` (`Nat.Coprime r.natAbs M`, `IsSquare (r : ZMod M)`), with the `840` classes derived as immediate corollaries.
  - Strictly follows Section 6 in forbidding Type I and Type II solutions (`n ∣ x` with `Coprime n y, Coprime n z` vs `Coprime n x` with `n ∣ y, n ∣ z`) for odd squares `m ^ 2` (rather than claiming `¬ ErdosStraus (m ^ 2)` for composite odd squares, which can admit solutions where `gcd(m^2, x) < m^2`).
- **Stronger / cleaner aspects**:
  - `not_solvableByPolynomials_of_isSquare` rules out *any* triple `(P₁, P₂, P₃) ∈ ℚ[X]³` without needing a separate Type I / Type II assumption, and rules out non-strictly-distinct positive integer triples `(x, y, z > 0)` (which immediately also excludes distinct `x < y < z` solutions).
  - Eliminating the degenerate "all three polynomials vanish at `0`" case (`solvesOnClass_typeI_or_typeII`) is proved purely algebraically by clearing denominators, integer-value extraction via Bézout (`gcd(M, n₁) = 1`), and degree comparison, avoiding any dependence on Dirichlet's theorem on primes in arithmetic progressions.
- **What is omitted / narrower vs. Elsholtz–Tao**:
  - Elsholtz–Tao Proposition `res-class` (Section 1 / Section 10) is an *"if and only if"*: we formalize only the **obstruction direction** (`IsSquare (r : ZMod M)` and `Nat.Coprime r.natAbs M` implies non-solvability by polynomials), **not** the converse construction of polynomial identities for the non-square residue classes (and finite exceptional families) or general `A / n` with `A ≠ 4` (Schinzel's variant).

---

## 5. Build Command & Axiom Verification

### Build

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd erdos/trackA
lake build
```

Observed output:

```text
Build completed successfully (6380 jobs).
```

### Axiom Check (`lake env lean --stdin`)

All main theorems depend exclusively on the standard Lean 4 / Mathlib axioms `[propext, Classical.choice, Quot.sound]` (with `stubbornMod840_coprime_and_isSquare` using `[propext, Quot.sound]`):

```text
'ErdosTrackA.erdosStraus_iff_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.erdosStrausDistinct_imp_erdosStraus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.hasTypeISolution_imp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.hasTypeIISolution_imp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.erdosStraus_odd_prime_iff_typeI_or_typeII' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeI_of_odd_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeII_of_odd_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.poly_identity_of_solvesOnClass' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.solvesOnClass_typeI_or_typeII' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.exists_odd_sq_modEq_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeI_poly_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeII_poly_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.not_solvableByPolynomials_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.solvesOnClass_of_solvesParamPolyZ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.solvesParamPolyZ_of_eventually_rat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.solvesParamPolyZ_typeI_or_typeII' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeI_polyZ_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeII_polyZ_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_paramPolyZ_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.stubbornMod840_coprime_and_isSquare' depends on axioms: [propext, Quot.sound]
'ErdosTrackA.no_typeI_poly_mod840_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeII_poly_mod840_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_poly_mod840_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeI_polyZ_mod840_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeII_polyZ_mod840_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_paramPolyZ_mod840_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
```
