# T020: Néron local heights on elliptic curves, and `ĥ = Σ_v n_v λ_v`

Base branch: `main` after pull request 21 is merged, otherwise `deep/2026-12-14-part2`. Folder for new files:
`tau-track/TauTrack/NeronHeight/`. Existing files that may change: none.
Size estimate: 2 500–5 000 lines. Written: 16 Dec 2026.

## Goal

The local decomposition of the Néron–Tate height on an elliptic curve over a number field: one local height `λ_v` at
each place, characterised by three properties, given by explicit formulas at the archimedean places and at the places
of good reduction, and summing to Tau Ceti's `canonicalHeight`. This is component A11 of the algebraic half of the
Gross–Zagier formula (`docs/V9-REPORT.md` §2.2). The Gross–Zagier formula is the one hypothesis of the rank-three rule
(`docs/RANK-THREE.md` §4, STRUCTURES 1.323). In the "heights on `E`" variant recommended by V9, the height of the
Heegner point is computed place by place from these `λ_v`.

## Target statements

Let `K` be a number field, `E/K` an elliptic curve in Weierstrass form with discriminant `Δ`, and `v` a place of `K`
with completion `K_v` and normalised absolute value `|·|_v`. Write `v(x) = −log|x|_v`.

1. **Characterisation (Silverman, *Advanced Topics*, Ch. VI, Thm 1.1, recalled).** There is a unique function
   `λ_v : E(K_v) ∖ {O} → ℝ` that is
   - (a) continuous, and bounded on the complement of every `v`-adic neighbourhood of `O`;
   - (b) such that `λ_v(P) + ½ v(x(P))` has a limit as `P → O`;
   - (c) quasi-parallelogram: `λ_v(P + Q) + λ_v(P − Q) = 2λ_v(P) + 2λ_v(Q) + v(x(P) − x(Q)) − (1/6) v(Δ)` for
     `P, Q, P ± Q ≠ O`.

   It is independent of the Weierstrass model (the `(1/6)v(Δ)` term is what makes it so).
2. **Good reduction (Silverman VI, Thm 4.1, recalled).** If `v` is non-archimedean and the model is minimal with good
   reduction at `v`, then `λ_v(P) = ½ max(0, −v(x(P))) + (1/12) v(Δ)`.
3. **Archimedean places (Silverman VI, Thm 3.2, recalled).** With `E(ℂ) ≅ ℂ/Λ`, `z ↦ P`:
   `λ_∞(z) = −log |e^{−½ z η(z)} σ(z) Δ(Λ)^{1/12}|`. Here `σ` is the Weierstrass σ-function and `η` the
   quasi-period map, extended ℝ-linearly.
4. **Bad reduction.** Existence at every non-archimedean place, by Tate's series or by the explicit formula through
   the component group (Silverman VI, §4; recalled). At split multiplicative reduction, the formula from the Tate
   parametrisation: Bernoulli polynomial `B₂` in `v(u)/v(q)`.
5. **Decomposition (Silverman VI, Thm 2.1, recalled).** For `P ∈ E(K) ∖ {O}`:
   `ĥ(P) = (1/[K:ℚ]) Σ_v n_v λ_v(P)`, with `n_v = [K_v : ℚ_v]`, and `ĥ` Tau Ceti's `Point.canonicalHeight` (mind its
   normalisation: `ĥ` or `2ĥ`).

Suggested Lean shape (names are suggestions; the content is the spec):

```lean
structure IsNeronLocalHeight (E : WeierstrassCurve Kv) (v : …) (λ : E.Point → ℝ) : Prop  -- (a), (b), (c)
theorem IsNeronLocalHeight.unique …
theorem neronLocalHeight_good … : λ_v P = max 0 (-v (x P)) / 2 + v Δ / 12
theorem neronLocalHeight_arch … (via TauCeti's Weierstrass σ)
theorem canonicalHeight_eq_sum_localHeights (P : (E.baseChange K).Point) : …
```

## Stages

1. **Characterisation and uniqueness** (statement 1, uniqueness half): the difference of two such functions is
   bounded, extends continuously over `O`, and satisfies the exact parallelogram law. So it is a bounded quadratic
   function on the compact group `E(K_v)` (or on the closure argument at archimedean `v`), hence 0. Worth having
   alone: it reduces every later existence statement to checking (a)–(c).
2. **Good reduction** (statement 2). Prove (a)–(c) for the explicit function. Property (c) comes from the
   duplication and addition formulas and the ultrametric inequality.
3. **Archimedean** (statement 3) from Tau Ceti's σ, its quasi-periodicity (Legendre's relation), and the addition
   formula `σ(z + w)σ(z − w)/(σ(z)²σ(w)²) = ℘(w) − ℘(z)`.
4. **Bad reduction** (statement 4): existence at every place, first at split multiplicative reduction, then in
   general by Tate's series `λ_v = ½ max(0, −v(x)) + (1/8)Σ_n 4^{−n} v(z(2ⁿP))`, with `z = 1 − 2b₄x^{−2} − …`
   (Silverman VI, Thm 1.2; recalled).
5. **Decomposition** (statement 5), via the product formula and the limit definition of `ĥ` in Tau Ceti
   (`Point.canonicalHeight`, `tendsto_naiveHeight_two_pow_nsmul_div_four_pow`).

Stretch: the **Néron symbol** for degree-0 divisors with disjoint support on `E(K_v)`. It is bilinear, it is a sum of
`λ_v(P − Q)` terms on divisors of the form `(P) − (O)`, and for principal divisors it is `v` of the function evaluated
on the other divisor (Weil reciprocity). This is the form in which Gross–Zagier take local heights (GZ, Invent. Math.
84 (1986), §II.2 and §III.2; recalled).

## What exists

- Tau Ceti `AlgebraicGeometry/EllipticCurve/CanonicalHeight/{Basic, Limit, Rational, Isogeny}.lean`:
  - `Point.canonicalHeight`, `canonicalHeight_parallelogram_law`, `canonicalHeight_nsmul`;
  - `isOfFinAddOrder_of_canonicalHeight_eq_zero`, `canonicalHeight_eq_zero_of_isOfFinAddOrder`;
  - the naive-height limit.
- Tau Ceti `Analysis/SpecialFunctions/Elliptic/Weierstrass/{Sigma, ReducedSigma, Zeta, Legendre, Addition,
  HalfPeriod, Overlattice}.lean`: `σ`, `ζ`, Legendre's relation and the addition formulas, the archimedean
  ingredients.
- Tau Ceti `NumberTheory/NumberField/Global/Places/Height` and `NumberTheory/Height/Twisted/*`: normalised absolute
  values at all places of a number field, and the product formula.
- Corpus height bounds: `Index11/HeightBound*.lean` (naive versus canonical height on explicit curves).
- Corpus Tamagawa and reduction data: `S48/Tamagawa11.lean`, `LocalTamagawa/`.
- **Absent** (V9 §6.2 listing, 15–16 Dec 2026): Néron local heights in Mathlib, in Tau Ceti at the pin, and in the
  corpus (`grep -rni "local height\|localHeight\|neron" tau-track/TauTrack tau-track/.lake/packages/TauCeti`, re-run
  16 Dec: only Tau Ceti's unrelated twisted heights).

## Route

Suggested, not binding.
- Do stage 1 for an abstract locally compact field first.
- Then do stage 2 over `ℚ_p`, or over the completion `K_v` with Tau Ceti's places API, before general `K_v`.
- The archimedean stage should reuse Tau Ceti's σ API wholesale.
- For stage 5, the cleanest route is the limit: show that `Σ n_v λ_v(2ⁿP)/4ⁿ` and the naive height differ by a
  bounded amount, uniformly in `n`.

## Acceptance

- Each module builds with `lake build TauTrack.NeronHeight.<Module>` under the cap of `README.md`, exit 0.
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for:
  - the uniqueness theorem;
  - the good-reduction formula;
  - the archimedean formula;
  - and, if reached, the decomposition.
- A script `scripts/numerics/neron_heights/local_heights.gp` checks, at 11a1, 37a1 and 389a1 and two points each:
  - the sum of the local heights against PARI's `ellheight`, to `10⁻³⁰`;
  - the good-reduction formula at several primes.

  It asserts these and prints the floats.
