# The framework and the method

The framework is Richard Morley-Smith's. It began in his June 2026 files and has been built out, checked in
Lean and extended in this workshop since 27 October 2026. This page states the central objects and the three
operations on them, follows one example through, and then describes how the work is done and recorded. Entries
of [`STRUCTURES.md`](STRUCTURES.md) are cited as 1.n; each entry gives the status, the classical link and the
Lean names.

## 1. Origins

- **June 2026: the HSLN files.** Kept unchanged in
  [hsln-archive](https://github.com/rmorleysmith/hsln-archive), timestamped in Bitcoin blocks 952138 and 952310,
  and audited in [fugue](https://github.com/rmorleysmith/fugue) (`00-index/THE-STORY.md`). The starting points:
  - modular forms read as landscapes `|F(τ)|²`, whose zeros move as the weight, the level or the Siegel degree is
    raised;
  - the theta series of `E₈` is `E₄`;
  - the same coefficient data carries two products, the Cauchy product of power series and the Dirichlet
    convolution of arithmetic functions, and the multiplicative functions are closed under the second, which is
    therefore the setting in which Euler products compose.
  The same files compose two forms by multiplying them, picture one factor of `E₈ × E₈` twisted against the
  other, name the commutator of two operators their torsion, and state the Birch–Swinnerton-Dyer conjecture on
  an abstract package of L-data; [`JUNE-THREAD.md`](JUNE-THREAD.md) follows these into the present work.
- **November 2026: L-functions.** The notes in
  [l-functions-and-physics](https://github.com/rmorleysmith/l-functions-and-physics). On the critical line the
  four L-functions of `ℚ(ζ₁₂)` wind as a bundle of curves along the `t`-axis, and their product is the Dedekind
  zeta function of `ℚ(ζ₁₂)` (note 04): one object behind several L-functions.
- **Genus two.** Igusa's cusp form `χ₁₀` remembers `Δ ⊠ Δ` to second order along the product locus (1.40). This
  observation took the work up the Siegel tower (stages S58, S62, S65, S66).
- **Ramanujan's `τ`.** Unpicking `τ` through theta series is the thread that ties these together (§4).

## 2. Central objects

- **The Cauchy algebra and the Dirichlet algebra.**
  - The Cauchy algebra is power series under `(f·g)ₙ = Σ_{a+b=n} f_a g_b`; the Dirichlet algebra is arithmetic
    functions under `(f ⋆ g)(n) = Σ_{ab=n} f(a)g(b)`.
  - Both are convolution algebras of coalgebras of factorisations. At each prime `p` the Bell map joins them,
    dual to `k ↦ p^k` (1.51, `S73/DirichletCoalgebra.lean`, `CauchyDirichlet/`).
  - Completely additive functions give derivations of the Dirichlet algebra: `D_log = −d/ds`, `D_{v_p}` is
    `θ = X d/dX` under the Bell map, and `Λ = μ ⋆ D_log ζ` (`DICTIONARY.md` §14,
    `CauchyDirichlet/LogDerivation.lean`).
- **The Hopf algebra `Λ` of symmetric functions.**
  - Euler factors are characters of `Λ`; the antipode is the inverse Euler factor (1.52, `S73/EulerHopf.lean`).
  - λ-rings map to big Witt vectors, and there the ghost components, the Adams operations and the logarithmic
    derivative of the Euler factor agree (1.58, `S73/LambdaWitt.lean`).
  - `Ext¹` in comodules is computed by the cobar complex and is group `H¹` (1.53, `S73/CobarExt.lean`).
  - The arithmetic zeta function is an Euler product of Witt vectors (1.70, `Hub/LocalFactors.lean`).
- **Cohomology built from `H¹`.** For products of elliptic curves, and abelian varieties generally,
  `H² = λ²(H¹ ⊕ H¹)` and every `Hᵏ` is an exterior power of `H¹` (1.59, `S73/LambdaH2.lean`). The arithmetic
  input is therefore `H¹`, the Tate module; Euler factors, Adams operations and extension classes of everything
  built from it are algebra on `Λ`.
- **Theta series and eta quotients.**
  - Theta series of lattices and of their codes, with `Θ_{E₈} = E₄`; `Δ = η²⁴`.
  - Laws of half-integral weight form a graded monoid in which exponents, orders and characters add (1.43,
    [`ETA-MONOID.md`](ETA-MONOID.md)).
  - Braidings are quadratic forms, their modular data is the Weil representation, and gluing a lattice is
    condensing its braiding (1.84, 1.89, 1.94, `Braiding/`).
- **The central object.** A quadratic lattice, its null cone and a linear form that looks at it, counted modulo
  `p^K`; the counts, prime by prime, are local factors, and local factors are big Witt vectors
  ([`CENTRAL-OBJECT.md`](CENTRAL-OBJECT.md), `Hub/NullCone.lean`, `Hub/LocalFactors.lean`). Its arithmetic face
  is `L(H²(E_i × E_i)/ℚ(i))` written as one sum over ideals, through which the higher-genus and Tate-module work
  is routed.
- **The parity.** The twist by `[−1]`: the supertrace, the two half-spin modules (even and odd cohomology), and
  the parity ladder that decides which weights force vanishing (1.41, 1.62). It is the chosen top level of
  abstraction.

## 3. Three operations

1. **Arithmetic: multiplication in the Dirichlet algebra, read through `Λ`.** Euler factors, Witt vectors, Adams
   operations and `Ext¹` (§2).
2. **Genus: the Siegel tower.** Siegel modular forms of genus `g = 1, 2, 3, …`, with theta series of tensor
   products going up and restriction to block-diagonal loci coming down.
   - Siegel theta series are thetanulls of tensor products (1.39, `Hub/SerrePoint.lean`).
   - Along the product locus `χ₁₀ = z²·(Δ ⊠ Δ) + O(z⁴)`, and the parity fixes which weights vanish (1.40).
   - `Sp(4) ≅ Spin(3, 2)`: Lagrangian Plücker points are null vectors (`Hub/NullCone.lean`).
   - Siegel Eisenstein series and their Fourier coefficients in every genus (S65); the Maass lift, with `χ₁₀`
     and `χ₁₂` as Hecke eigenforms (S66, `Hub/`).
3. **Weight: the Serre derivative `ϑ_k = q d/dq − (k/12)E₂`.**
   - On theta components the heat operator is the Serre derivative (1.129, 1.130, `Braiding/HeatOperator.lean`).
   - One differential operator joins the two cusp generators `φ₁₀,₁` and `φ₁₂,₁` of index one (1.131).
   - The Mathur–Mukhi–Sen family and its duality `c ↔ 8 − c` (1.136, 1.137, `Braiding/MMSFamily.lean`,
     `Braiding/MMSDuality.lean`).
   - The `E₈` root line is `η⁷` times the `E₇` characters against the `A₁` thetas (1.138).

Most of the results reached are classical. What is offered is the route between them: three operations, each a
Lean theorem, that keep reappearing and compose. [`ROUTES.md`](ROUTES.md) lists sixteen such results, each with the route
the corpus took, the route usually taken and the Lean names that prove it.

## 4. One example followed through: the faces of `Δ`

| Face of `Δ` | Operation | Where |
|---|---|---|
| the eta product `Δ = η²⁴` | weight | `RamanujanTau/`, [`ETA-MONOID.md`](ETA-MONOID.md) |
| a theta series: `E₈` and its codes | genus 1 | 1.39, `Hub/CodeTheta.lean` |
| the Euler product of `τ` as a character of `Λ` | arithmetic | 1.52, `Hub/RamanujanEuler.lean` |
| Ramanujan's congruences for the six weights `12, …, 26` | arithmetic | `RamanujanCongruences` in morley-smith-formal |
| the congruence mod 691 as an extension class and a Selmer line, given Deligne's `ρ_Δ` | arithmetic | `GaloisSelmer/` (S74) |
| the transverse coefficient of `χ₁₀`: `∂_z²χ₁₀(diag(τ, τ′)) = −8π²Δ(τ)Δ(τ′)` | genus 2 | 1.40 |
| the heat ladder: `∂_z²φ₁₀,₁(τ, 0) = −8π²Δ`, `φ₁₂,₁(τ, 0) = 12Δ` | weight | 1.131 |

## 5. The method

- **Division of the work.** The owner sets the questions, the links between areas and the direction. Claude
  (Anthropic) writes the Lean and the accounts in `docs/`. Lean checks every proof. Finished results are promoted
  to [morley-smith-formal](https://github.com/rmorleysmith/morley-smith-formal) as Challenge/Solution pairs checked
  by Lean's Comparator, each with a `formalization.yaml` recording sources, scope and the use of AI
  ([`GOAL-PROMOTION.md`](GOAL-PROMOTION.md)).
- **Stages.** The work runs in numbered stages, S41 to S77. Each has a plan, a progress log and a closing account
  (`S*-PLAN.md`, `S*-PROGRESS.md`, `S*-PACKAGE.md`). Long stages run as agent loops whose briefs are the
  `RALPH-*.md` files; [`ROADMAP.md`](ROADMAP.md) lists every stage and its status.
- **Construction sheets.** When a step stalls, a sheet states the objects, how they interact, what is missing
  and what to read (`CS-*.md`). Theorems are then proved one at a time.
- **Own constructions.** Classical results are reached by constructions inside the framework. Recomputations
  from the literature are used only to calibrate, and proofs from other libraries are not ported.
- **Search before building.** Before a construction, the corpus, Mathlib, Tau Ceti and the other Lean libraries
  are searched; a claim that something is absent records what was listed and on which date.
- **Named inputs.** A result resting on a theorem not yet formalised takes it as a hypothesis stated as a `Prop`
  and cited (Deligne's `ρ_Δ`, Faltings, Fontaine–Laffaille in higher rank, the Riemann hypothesis). A named input
  never contains its conclusion, and a witness lemma shows that it is satisfiable.
- **Exact numerics.** Numerical checks are arithmetic: linear algebra over `ℚ` or `𝔽_p`, point counts, modular
  symbols, ball arithmetic. Floating-point values are never asserted ([`NUMERICS.md`](NUMERICS.md),
  `scripts/numerics/`).
- **Records.**
  - [`STRUCTURES.md`](STRUCTURES.md): each pivotal or helpful observation, entered when it appears, with
    its status, its classical link and where else the same shape might appear.
  - [`PROOF-OUTLINES.md`](PROOF-OUTLINES.md): the proofs at a glance.
  - [`DICTIONARY.md`](DICTIONARY.md): the vocabulary and the key facts.
  - `REVIEW-*.md`: dated reviews that take stock and propose the next batch.
  - [`PHYSICS-LINKS.md`](PHYSICS-LINKS.md): physical parallels, kept for later.
- **Classical links.** No result is presented as new. Each entry names the classical result its route reached
  and which link of ours reached it.
- **Review before release.** Anything released first has a cold adversarial read: the formal statement must be
  the intended one, and every named input must be true and free of its conclusion.
