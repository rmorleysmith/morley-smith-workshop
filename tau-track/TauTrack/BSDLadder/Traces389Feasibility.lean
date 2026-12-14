/-!
# Feasibility sheet: Eichler–Shimura for 389a1 by Honda's route (`Traces389`)

**Goal.** `Traces389 newform389` (`Rank389Clause.lean`): `a_p(f) = a_p(E mod p)` at every prime,
for `E = 389a1 : y² + y = x³ + x² − 2x` (`curve389a1`) and the theta newform
`f = ½ Σ vₖ θₖ = q − 2q² − 2q³ + ⋯` (`newform389`). By `HondaParam.frobeniusTrace_eq_of_param_int`
it suffices, at an odd prime `p ≠ 389`, to have `A, B ∈ ℤ_p⟦q⟧` with `A(0) = 1`, `B(0) = −2`,
`θA − 2A = (f/q)·B` and `B² = 4A³ + 4A²q² − 8Aq⁴ + q⁶` (`b₂ = 4`, `2b₄ = −8`, `b₆ = 1`), that is
`x = A/q²`, `2y + 1 = B/q³` on `E` with `dx/(2y + 1) = f dq/q`. The primes 2 and 389 are already
witnessed (`traces389_below_62`, `traces389_at_389`).

## 1. Geometry of `x ∘ φ`

* `φ : X₀(389) → E` has degree **40** (Zagier, *Modular parametrizations of elliptic curves*, Canad.
  Math. Bull. 28 (1985), table `[memory]`). So `x ∘ φ` has a pole divisor of degree 80: a double
  pole at each of the 40 preimages of `O` (counted with multiplicity).
* `f|W₃₈₉ = −f` (`a₃₈₉ = +1`; root number `+1`, rank 2), so `φ ∘ W = −φ + φ(0)` with
  `φ(∞) = O`. The cusp `0 = W∞` is rational and `φ(0)` is torsion (Manin–Drinfeld `[memory]`),
  so `φ(0) = O` because `E(ℚ)_tors = 0`. Hence `φ ∘ W = −φ`: **`x ∘ φ` is `W`-invariant** and
  `2y + 1` is `W`-anti-invariant.
* **The preimages of `O` need not be cusps, and here 38 of them are not.** Only `∞` and `0` are
  cusps of `X₀(389)`; the other 38 preimages are interior points, in 19 `W`-orbits of size 2 (from
  the dimension count in §3: 40 conditions in the `W`-plus space) `[script]`.

## 2. Weights and Sturm bounds

* **`x = G/F` with `F, G ∈ M₄(Γ₀(389))`.** `F` must vanish to order 2 at every pole of `x`, i.e.
  on a divisor of degree 80. A form of weight `k` on `Γ₀(389)` (index 390) has `390k/12` zeros, so
  weight 2 is impossible (`65 < 80`) and weight 4 is the least (`130 ≥ 80`).
* **`2y + 1 = H/(F²f)`** with `H = F·ϑ₄G − G·ϑ₄F = F·DG − G·DF` of weight 10 (`D = q d/dq`, the
  `E₂` terms of the Serre derivatives cancel), because `Dx = (2y + 1)·f` and `Dx = H/F²`.
* **The identity.** `(2y + 1)² = 4x³ + 4x² − 8x + 1` becomes, after multiplying by `F⁴f²`,

    `H² = f²·F·(4G³ + 4G²F − 8GF² + F³)`  in `M₂₀(Γ₀(389))`,

  with Sturm bound **`⌊20·390/12⌋ = 650`** (coefficients `q⁰, …, q⁶⁵⁰`;
  `ModularForm.eq_of_sturm_bound`, `Gamma0_prime_index`).
* **With `W`-symmetry: 325.** Both sides are `W`-invariant (§1 and §4). A form `g` of weight `k`
  on `Γ₀(p)` with `g|W = ±g` has the same order `m` at `∞` and at `0`, so its norm to level 1 has
  order `≥ m + p·(m/p) = 2m` at `∞`; it vanishes once `2m > k(p + 1)/12`, i.e. `m > 325` here.
  Not in TauCeti (only `sturm_bound_finiteIndex`, `eq_of_sturm_bound`,
  `eq_of_coeff_eq_of_lt_sturmLength` in `NumberTheory/ModularForms/SturmBound.lean`; listing of
  `grep -rn "theorem.*[sS]turm"` over TauCeti's `ModularForms` and Mathlib's, 8 Dec 2026).

## 3. The forms, from the 22 lattices

All numbers in this section are from exact rational arithmetic in scripts (`[script]`); none is
asserted in Lean except where a theorem name is given.

* The 22 theta series `θₖ = Σ rₖ(2m)qᵐ` are linearly independent; the products `θᵢθⱼ` span a
  space of dimension 54 (expected: the `W`-plus part of `M₄(Γ₀(389))`, which has dimension 99 by
  the dimension formula `[memory]`). The products over the 14 lattices with `vₖ ≠ 0` already span
  it.
* Each scaled dual `389L^∨` (Gram matrix `A` of `Gram389`) has the same theta series as `L` to
  `q³⁰`; so `θₖ|W = −θₖ` (`thetaForm_S_smul`), and every product `θᵢθⱼ` is `W`-invariant.
* `A := q²x = 1 + 2q + 4q² + 7q³ + 13q⁴ + ⋯` is determined recursively by
  `(θA − 2A)² = (f/q)²(4A³ + 4A²q² − 8Aq⁴ + q⁶)`; its coefficients are integers up to `q⁷¹⁹`
  (the Manin constant is 1).
* The solutions `(F, G)` of `q²G = A·F` in the span form a space of dimension `14 = 54 − 40`
  (double zeros at 19 `W`-orbits and at the cusp pair). A short integral solution:
  `F = 4q² − 8q⁴ − 4q⁵ + ⋯`, `G = 4 + 8q + 8q² + 8q³ + ⋯`, each an integer combination of the
  105 products `θᵢθⱼ` (`i ≤ j` in the support of `v`) with coefficients in `[−5, 5]`: 82 nonzero
  terms for `F`, 88 for `G` (`X0ThreeEightyNineShells.cF`, `cG`).
* **The weight-20 identity holds coefficient by coefficient up to `q⁷¹⁹ > q⁶⁵⁰`** `[script]`. Sizes:
  `F` has at most 5 digits, `G` 7, `H` 13 and `H²` 23 up to `q⁶⁵⁰`; orders at `∞`: `F` 2, `G` 0,
  `H` 2, `H²` 4.

## 4. Integrality

* With `F = q²F₁`, `F₁(0) = 4`: `A = G/F₁ ∈ ℤ[1/2]⟦q⟧`, so every odd `p` is covered and the
  parametrization is integral at `p` for free. `B = (θA − 2A)/(f/q)` is integral because
  `f/q = 1 + ⋯`.
* **A cheaper route to integrality of `z = −x/y` alone is circular.** The functional-equation
  lemma (Hazewinkel; Honda's criterion) gives `exp_E(Σ aₙqⁿ/n) ∈ ℤ_p⟦q⟧` exactly when the
  logarithm `Σ aₙqⁿ/n` is `p`-typically equivalent to that of `E`, i.e. when `a_p(f) = a_p(E)` —
  the conclusion. The parametrization supplies integrality and the equation together.

## 5. Kernel cost of the 650 coefficients

* **Shells.** `rₖ(2m)` for `m ≤ 650` and the 14 lattices: one box per lattice for `Q ≤ 1300`
  (`rep_eq_shellCount`) has `1.13·10⁶` points in total; counting shell by shell costs `≈ 2.5·10⁸`
  form evaluations, out of reach. A **histogram counter** (one pass over the box, values bucketed)
  with a soundness proof against `shellCount` is needed; bucket updates must avoid `List.set`
  (`O(n)`), e.g. a structural merge sort of the values (well-founded `mergeSort` does not reduce in
  the kernel) followed by run-length counting.
* **Convolutions.** About 40 products of length 651 (`F = Σᵢ θᵢΨᵢ`, `Ψᵢ = Σⱼ cᵢⱼθⱼ`: 14 each for
  `F` and `G`; then `H`, `H²`, `G²`, `G³`, `G²F`, `GF²`, `F³`, `f²`, two more): `≈ 8.5·10⁶`
  multiplications of integers below `10²³`. They must be written on lists without random
  access (`List.getD` is `O(n)`), in blocks of coefficient ranges, one `decide +kernel` per
  block, each well under 16 GB (about 30 GB were seen for one unsplit check elsewhere).
* **With the `W`-trick** (325 coefficients): `2.9·10⁵` box points for `Q ≤ 652`, `≈ 3·10⁷`
  evaluations shell by shell, and `≈ 2.1·10⁶` multiplications; plus the lemma of §2 and an
  explicit isometry `Uᵀ G U = A` for each lattice (14 `decide` checks of 4×4 products).

## 6. What is done (Lane D, round 5)

* `X0ThreeEightyNineShells.lean`: the integral series `θₖ`, `φ = 2f`, `F`, `G`, `H`; the shells
  `rₖ(2m)` for `m ≤ 20` and the identity **up to `q²⁰`** by the kernel (`coeffs389_le_20`), the
  witness for the named input.
* `X0ThreeEightyNineCurve.lean`: the weight-20 forms and **Sturm's bound**: the finite statement
  `Coeffs389` (coefficients `q⁰, …, q⁶⁵⁰`) implies the identity `Rel389` in `ℤ⟦q⟧`.
* `Traces389Honda.lean`: **`Rel389 → Traces389 newform389`** through
  `HondaParam.frobeniusTrace_eq_of_param`; `X0ThreeEightyNineCurve.lean` then gives
  `Coeffs389 →` modularity of 389a1 and the rank clause of BSD for it.
* `Coeffs389/Proof.lean` (14 Dec 2026): **`coeffs389 : Coeffs389`**, the finite kernel check, by
  a route cheaper than the one costed in §5: the shells from one packed histogram per lattice
  (`KroneckerCert.boxPow`, about 30 s and 11 GB each), the identity from one evaluation at
  `B = 2¹⁸⁷` modulo `B⁶⁵¹` with an `ℓ¹` bound (`KroneckerCert.Cert`, a few seconds). Modularity of
  389a1 and the rank clause now hold without hypotheses.

## Search record (8 Dec 2026)

Octo (mathlib, local): "modular parametrization of an elliptic curve by X_0(N)", "Sturm bound for
forms invariant under the Fricke involution", "order of vanishing … at the cusp 0 … Atkin–Lehner",
"modular degree of an elliptic curve": nothing relevant (level-one `evalE₄E₆`,
`sturm_bound_levelOne`).
`grep -rlE "modularDegree|ModularParametri|frickeInvolution|atkinLehner"` in TauCeti: only the
Fricke/Atkin–Lehner operator files (`ModularForms/Fricke/*`, `ModularForms/AtkinLehner/*`), no
parametrization or modular degree. TauTrack and `morley-smith-formal` origin/main
(`git grep -lE "modularDegree|Fricke|Traces389|ModularParametri"`): Fricke-involution files at
levels 5, 11 and 37 and in `Braiding/`, and the level-389 files of this ladder; no
parametrization of `X₀(389)`.

Lane D of the 8 Dec 2026 push, round 5.
-/
