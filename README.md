# ErdosTrackA

Machine-checked proofs of the polynomial and odd-square obstructions for the Erdos-Straus equation, written in Lean 4 with Mathlib.

$$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z} \qquad (x, y, z \in \mathbb{Z}_{>0})$$

The results formalized here follow C. Elsholtz and T. Tao, *"Counting the number of solutions to the Erdos-Straus equation on unit fractions"*, J. Aust. Math. Soc. 94 (2013), [arXiv:1107.1010](https://arxiv.org/abs/1107.1010), mainly Sections 1, 2, 6 and 10.

The whole project compiles with zero `sorry`, no custom axioms and no `native_decide`. GitHub Actions builds it from scratch on every push and fails if a `sorry` ever appears. Each main theorem was checked with `#print axioms` and depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]` (the full list is at the bottom of this file).

## What is proved

Fix $M > 0$ and a residue $r$ modulo $M$ with $\gcd(r, M) = 1$ and $r$ a square mod $M$. Then:

1. No odd square $m^2$ admits a Type I or Type II solution. This is the Section 6 / Yamamoto obstruction, proved through the gcd triple decomposition and quadratic reciprocity via the Jacobi symbol.
2. A polynomial identity $4/(Mt+r) = 1/P_1 + 1/P_2 + 1/P_3$ over $\mathbb{Q}[X]$, with $P_1, P_2, P_3$ taking positive integer values on all large $n \equiv r \pmod M$, forces the triple into Type I or Type II. So for square $r$ no such identity exists.
3. The same holds for parametric integer polynomials $x(t), y(t), z(t) \in \mathbb{Z}[t]$ solving the identity for all large $t$.

As an explicit corollary, the six stubborn residue classes $[1, 121, 169, 289, 361, 529]$ modulo $840$ admit no polynomial solutions of any of these forms.

## Layout

- `ErdosTrackA.lean`, the root module
- `ErdosTrackA/Defs.lean`, the Erdos-Straus formulations, the bridges between them, the Elsholtz-Tao Type I / Type II solution definitions for integers and polynomials, and the classification theorem that a polynomial solution must be one of the two types
- `ErdosTrackA/OddSquareObstruction.lean`, the odd-square obstruction
- `ErdosTrackA/PolynomialObstruction.lean`, the general quadratic-residue obstruction over $\mathbb{Q}[X]$ and $\mathbb{Z}[t]$, lifted through CRT to coprime odd squares, plus the mod-840 corollaries

## What is deliberately left out

This is the obstruction direction only. Elsholtz-Tao's Proposition "res-class" is an if and only if; the converse (constructing polynomial identities for the non-square residue classes and the finite exceptional families) is not formalized here. Nor is the Schinzel generalization to $A/n$ with $A \neq 4$. Nothing in this repository proves the Erdos-Straus conjecture itself, which remains open.

One precision worth keeping: for composite odd squares the paper claims the absence of Type I and Type II solutions, not the absence of all solutions, since a solution can exist with $\gcd(m^2, x) < m^2$. The formalization states exactly that narrower claim.

## Building

```bash
git clone https://github.com/xapqrt/erdos-tracka.git
cd erdos-tracka
lake exe cache get
lake build
```

Lean `v4.36.0` and the matching Mathlib revision are pinned in `lean-toolchain` and `lake-manifest.json`, so elan fetches the right toolchain on first run.

## Axiom footprint

<details>
<summary>Full <code>#print axioms</code> output for the main theorems</summary>

```
'ErdosTrackA.erdosStraus_iff_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.erdosStrausDistinct_imp_erdosStraus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.erdosStraus_odd_prime_iff_typeI_or_typeII' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeI_of_odd_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeII_of_odd_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.solvesOnClass_typeI_or_typeII' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.exists_odd_sq_modEq_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeI_poly_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeII_poly_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.not_solvableByPolynomials_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.solvesParamPolyZ_typeI_or_typeII' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeI_polyZ_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_typeII_polyZ_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_paramPolyZ_of_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_poly_mod840_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosTrackA.no_paramPolyZ_mod840_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## References

1. C. Elsholtz, T. Tao, *Counting the number of solutions to the Erdos-Straus equation on unit fractions*, J. Aust. Math. Soc. 94 (2013), [arXiv:1107.1010](https://arxiv.org/abs/1107.1010)
2. L. J. Mordell, Diophantine equations, and the subsequent work of Yamamoto on the odd-square case
3. [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) states the open conjecture (`ErdosProblems/242.lean`) but contains no obstruction proofs; nothing here overlaps it

MIT licensed. PRs and corrections welcome, especially if you spot a place where the formalization is weaker than the paper.
