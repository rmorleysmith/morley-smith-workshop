# S44 progress (Ralph loop; instructions in docs/RALPH-S44.md)

Started 25 Nov 2026, night, on TauCeti `main` (`522d48f`, Lean v4.37.0-rc1, Mathlib `31ce06e`). Notes:
`docs/S44-NOTES.md`.

> "So something genuinely new begins after 3, and we already have its formula." (the owner's motif)

**Grading tags.** `[Lean]` proved in Lean, no `sorry`. `[script]` asserted by a script that has been run.
`[source, P]` the paper's own text or abstract was read; `[source, S]` a later source states it.
`[memory]` not yet checked. `[hand]` computed by hand here, to be asserted. No statement here claims
novelty or progress on the Schottky problem or the Hodge conjecture.

## Stages
| Stage | Status | Files | Commit |
|---|---|---|---|
| 0(a). Library scan: theta constants with characteristics, Riemann theta, Jacobians, Torelli, Schottky, rank-16 lattices, dimension formulas, hyperelliptic curves | **done 25 Nov 2026** | this file | see git log |
| 0(b). Sources: Igusa, Poor–Yuen, Grushevsky–Salvati Manni (genus 5), the Torelli criterion, van Geemen on Weil type, arXiv:1209.5997, Mumford 1969, heterotic references; a curve-theoretic construction for `y² = x·h(x²)`? | not started | | |
| 1. The count: `dim ℍ_g = g(g + 1)/2`, `3g − 3`, defect `(g − 2)(g − 3)/2` | not started | | |
| 2. The formula evaluated: theta constants, `J⁽ᵍ⁾` for `g ≤ 5` | not started | | |
| 3. The product principle in Lean | not started | | |
| 4. A genus-4 Jacobian, numerically | not started | | |
| 5. Weil-type Jacobians `y² = x·h(x²)` | not started | | |
| 6. What the curve gives | not started | | |
| 7. After four | not started | | |
| 8. Physical reading and synthesis | not started | | |
| 9. Dictionary additions | not started | | |

## Stage 0(a): what exists in Lean (25 Nov 2026)

### Definitions
- **Riemann surface of genus `g`**: a compact connected complex curve; topologically a surface with `g` holes
  (`docs/DICTIONARY.md`, "Genus"). It has a `g`-dimensional space of holomorphic 1-forms (differentials) and
  `2g` independent loops. Example: the elliptic curve `E_i` (`g = 1`) has the one form `dz` and the loops `1`, `i`.
- **Period matrix** (Riemann): choose loops `a₁, …, a_g, b₁, …, b_g` meeting like the standard symplectic basis,
  and normalise the 1-forms `ω_j` so that `∫_{a_k} ω_j = δ_{jk}`; then `Z_{jk} = ∫_{b_k} ω_j` is a symmetric `g × g`
  matrix with `Im Z > 0`, a point of `ℍ_g`, defined up to `Sp(2g, ℤ)`. Example: for `E_τ`, `Z = (τ)`.
- **Jacobian** `J(C) = ℂ^g/(ℤ^g + Zℤ^g)`, a principally polarised abelian variety of dimension `g`. **Torelli's
  theorem** `[memory]`: `C` is determined by `J(C)` with its polarisation. The **Torelli map** `M_g → A_g` sends a
  curve to its Jacobian; the **Schottky problem** asks for its image.
- **Theta constants with characteristics**: for `ε = (a, b) ∈ {0, 1}^{2g}`,
  `θ[ε](Z) = Σ_{n ∈ ℤ^g} exp(πi (n + a/2)ᵀ Z (n + a/2) + πi (n + a/2)ᵀ b)`, even when `a·b` is even. In genus 1 the
  three even ones are the classical `θ₃ = θ[00]`, `θ₄ = θ[01]`, `θ₂ = θ[10]`.

### Search (25 Nov 2026)
Local, full file counts (no truncation), TauCeti `main` `522d48f` and its Mathlib `31ce06e`:

| Term | TauCeti files | Mathlib files | What the hits are |
|---|---|---|---|
| `jacobiTheta₂` | 7 | 5 | genus-1 theta functions `θ(z, τ)` only |
| Riemann theta in genus `g` (`RiemannTheta`) | 0 | 0 | — |
| theta constants, characteristics | 5 | 0 | genus 1 only (`JacobiTheta/Basic.lean`, `ModularLambda/Basic.lean`, Grössencharacter theta) |
| `Schottky` | 14 | 0 | **the Schottky double of a bordered Riemann surface** (`Complex/BorderedHolomorphic/SchottkyDouble/`), a different Schottky; nothing on the Schottky problem or form |
| `Torelli` | 0 | 0 | — |
| period matrix | 5 | 0 | period matrices of lattices and quadratic orders (`ZLattice/PeriodMatrix.lean`), not of curves |
| Riemann surface | 325 | 0 | complex manifolds, holomorphic 1-forms (`CauchyRiemann/HolomorphicOneForm.lean`), symmetric powers (`Manifold/SymmetricPower/`), J-holomorphic curves; no period map |
| Jacobian variety | 3 | 0 | `WeilDivisor/AbelJacobi/`: the Abel–Jacobi map at the level of divisor classes (`Pic⁰`), "without line bundles, the Picard scheme or the Jacobian variety" |
| hyperelliptic | 29 | 0 | `FieldTheory/FunctionField/Hyperelliptic/` (13 files): **regular differentials `ω₀, xω₀, …, x^{g−1}ω₀` with `ω₀ = dx/y` for `y² = f(x)`** (`RegularDifferential.lean`), automorphisms preserve `k(x)` and the hyperelliptic involution generates the kernel (`Automorphism.lean`), genus, Weierstrass gaps |
| `E₈` | 151 | 2 | `IntegralLattice/` (genus, mass of even unimodular lattices), `ThetaSeries/E8.lean`, Niemeier lattices |
| `D₁₆` | 17 | 0 | **`D₁₆⁺` = `checkerboardPlusLattice (8 * 2)`** (`RootLattice/TypeD/Plus.lean`: `Dₙ ∪ (s + Dₙ)`, even unimodular for `8 ∣ n`) |
| unimodular | 344 | 5 | even unimodular lattices, genus and mass |
| Weil type, abelian fourfold, trigonal | 0 (2 unrelated) | 0 | Hecke characters, trigonalizable groups |

The two finds that change the plan:
- **`TauCeti/NumberTheory/ModularForms/ThetaSeries/RankSixteen.lean`**: every even unimodular lattice of rank 16
  has theta series `E₄²` (`thetaSeries_realModel_eq_E₄_sq`); `Θ_{E₈⊕E₈} = Θ_{D₁₆⁺} = E₄²`
  (`thetaSeries_realModel_e8PowLattice_two`, `thetaSeries_realModel_checkerboardPlusLattice_sixteen`); and the two
  lattices are not isometric (`not_forall_exists_map_eq_of_thetaSeries_eq`). **This is degree 1 of the motif,
  already proved** `[Lean, TauCeti]`.
- **Mathlib `NumberTheory/ModularForms/LevelOne/DimensionFormula.lean`**: `ModularForm.rank_eq_one_add_rank_cuspForm`
  (even `k ≥ 3`) and `CuspForm.rank_eq_zero_of_weight_lt_twelve` give `dim M₈(SL₂(ℤ)) = 1`, the degree-1 reason
  for the equality.

Remote (GitHub code search, 25 Nov 2026; control searches return 30 and 365 hits, so the zeros are real):
`google-deepmind/formal-conjectures`: 0 for `Schottky`, `Torelli`, Jacobian with genus, theta characteristic.
`Paul-Lez/HodgeConjecture`: 0 for `Schottky` and `theta`; 1 for `Jacobian`, the Jacobian criterion of commutative
algebra (`Cycle/Component/LocalGenerator.lean`), not the Jacobian of a curve.

Ours (`tau-track/TauTrack/Siegel/`): `siegelTheta` in every degree, `siegelTheta_orthSum`, `siegelTheta_fromBlocks`,
`siegelTheta_m1` (degree 1 = `ZLattice.thetaSeries`, the bridge to TauCeti's `RankSixteen`), `thetaModularForm`,
`thetaE8 n`, `Equivariance.lean` (`g_γ J_{γZ} = J_Z g_γ`).

### What this means for the stages
- **Stage 3** can discharge its degree-1 hypothesis from TauCeti (`RankSixteen.lean` through `siegelTheta_m1`, if the
  real-model lattices fit our `Submodule ℤ E` interface; to check). `D₁₆⁺` exists, so the optional Lean lattice is
  available. Degrees 2 and 3 stay named hypotheses with sources.
- **Stage 2** must build theta constants with characteristics itself (script); nothing exists in any library for
  genus `g ≥ 2`.
- **Stage 4** has no library support for period matrices of curves; it stays a script.
- **Stage 5** may use TauCeti's hyperelliptic regular differentials for the signature `(2, 2)` in Lean (the basis
  `xᵏ dx/y` is there; the action of `σ: x ↦ −x, y ↦ iy` would be new).
- Nobody has the Schottky problem, the Torelli map, or Weil-type Jacobians in Lean.

### Worked example `[hand]`, to be asserted in stage 2
The numbers of even characteristics are `2^{g−1}(2^g + 1)`: 3, 10, 36, 136, 528 for `g = 1, …, 5`. In genus 1 the
formula `Θ_{E₈} = ½(θ₂⁸ + θ₃⁸ + θ₄⁸)` is the sum over the 3, and TauCeti's `Θ_{E₈⊕E₈} = Θ_{D₁₆⁺} = E₄²` says
`¼(θ₂⁸ + θ₃⁸ + θ₄⁸)² = ½(θ₂¹⁶ + θ₃¹⁶ + θ₄¹⁶)`, i.e. `J⁽¹⁾ = 0`. The dimension count of stage 1 at `g = 1, …, 5`:
`dim ℍ_g = 1, 3, 6, 10, 15`; `3g − 3 = 0, 3, 6, 9, 12` (for `g = 1` the curves have one modulus, `τ`); defect
`(g − 2)(g − 3)/2 = 1, 0, 0, 1, 3`, the value at `g = 1` being the formula's, not the geometry's.

**Motif line**: degree 1 of "up to 3" is in the library already; the rest of "up to 3" (degrees 2, 3) and all of
"at 4" are ours to build.

## Reusable components
(none yet; library pieces listed in stage 0(a))

## Open problems
(none yet)

## Sources
See `docs/S44-NOTES.md` §3; graded in stage 0(b).
