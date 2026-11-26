# S46 progress: the boundary map, Siegel's Φ in every degree, and the package

Brief: `docs/RALPH-S46.md`. Notes, primer and the pre-loop source check: `docs/S46-PHI-NOTES.md`. Launched
26 Nov 2026 on the owner's word ("Start the loop, proceed ambitiously, good luck").

**Grading tags.** `[Lean]` proved in Lean, no `sorry`. `[script]` asserted by a script that has been run.
`[source, P]` the paper's own text or abstract was read; `[source, S]` a later source states it. `[memory]` not yet
checked. `[hand]` computed by hand here, to be asserted. No statement here claims novelty or progress on the Hodge
conjecture or the Schottky problem. Unrefereed claims are cited as "claimed".

**Key fact (S43, owner's emphasis): "Four curves give everything."** On `E_i × E_i` the classes of `E×0`, `0×E`,
the diagonal `Δ` and the graph `Γ_i` span the integral Hodge classes (`integralHodgeConjectureFor_EiEi`, `[Lean]`).
In S46: `[E×0] + [0×E] = θ` is the minimal class (two block curves); `Δ`, `Γ_i` are the cross terms `Hom(E, E)`.

**Key fact (S44/S45, owner's emphasis): the split.** Theta sees the diagonal blocks (`Θ_{A⊕B} = Θ_AΘ_B`), Hodge
classes of a product live in the cross terms `Hom(A, B)`, the coupling `Z₁₂` joins them. In S46 the split and Φ
are the two boundary operations, Fourier dual to each other.

**Motif.** "Up to 3 / at 4": `J` is born in `ker Φ` in degree 4; the minimal class stops being automatically
effective at 4, and on a very general ppav of dimension `≥ 4` stops being algebraic (claimed, Engel–de Gaay
Fortman–Schreieder); the first non-cographic regular matroid has rank 4 (`[hand]`, stage 7(a)).

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (corpus `Siegel/`, Mathlib, TauCeti) | done 26 Nov 2026 | see git log |
| 0(b) | Sources: the pre-loop check (`S46-PHI-NOTES.md`) plus the gaps the brief lists | pre-loop check in; gaps being checked by a source agent (26 Nov) | |
| 1(a) | Φ in every degree (Lean): the limit formula, boundedness, the transformation law (`Siegel/SiegelPhiN.lean`) | done 26 Nov 2026 | see git log |
| 1(b) | Holomorphy of `ΦF`; `ΦF` as a `SiegelModularForm` | | |
| 1(c) | Linear, multiplicative, `Φ(c) = c`, kernel = cusp forms; agreement with degree two | | |
| 2 | Φ on theta series; the cone (Lean) | | |
| 3 | The Schottky form as a cusp form (Lean, under S44's degree-3 hypothesis); genus of birth | | |
| 4 | The Fourier dictionary of the split and the pinch; order of `J` in `Z₁₂` | | |
| 5 | The minimal class and the four curves (Lean + statements); the ladder effective ⊂ algebraic ⊂ Hodge | | |
| 6(a) | What a pinch does to the four curves (limiting mixed Hodge structures, script) | | |
| 6(b) | From the cusp: reflection lines as flow lines (Lean), the Morse–Smale complex (script), what the cusp determines | | |
| 7(a) | What the boundary proves: the obstruction at 4 and its matroids | | |
| 7(b) | Weil classes at the boundary (investigation) | | |
| 8 | The categorical package | | |
| 9 | The package `docs/S46-PACKAGE.md`, dictionary §8, outlines, ROADMAP | | |

## Components (filled as they are proved)

| Component | Declaration | File | Grade |
|---|---|---|---|
| The pinch `diag(Z, i·max(t, 1))`; `⟨M, diag(Z, W)⟩ = ⟨M₁₁, Z⟩ + ⟨M₂₂, W⟩` | `pinch`, `fpair_fromBlocks`, `term_pinch` | `tau-track/TauTrack/Siegel/SiegelPhiN.lean` | `[Lean]` |
| A non-zero coefficient with zero corner sits on `diag(M₁₁, 0)`; corners of non-zero coefficients are `≥ 0` | `eq_padZero_of_coeff_ne_zero`, `corner_nonneg_of_coeff_ne_zero` | same | `[Lean]` |
| **The limit formula in every degree**: `F(diag(Z, it)) → ∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}` | `phiSum`, `tendsto_phiSum` | same | `[Lean]` |
| `ΦF` bounded on `Im Z ≥ c·1`; `ΦF(γZ) = det(CZ + D)^k ΦF(Z)` | `norm_phiSum_le`, `phiSum_smul` | same | `[Lean]` |

## Open problems

- (to be filled as the stages reach them)

## Stage 0(a): library scan (26 Nov 2026)

**Corpus, `tau-track/TauTrack/Siegel/`** (rows S2–S5, S10, S18; read 26 Nov 2026):
- `Form.lean`: `SiegelModularForm n k` for any finite index type `n` (fields `holo : IsHolomorphic`, `slash_eq`,
  `bdd : IsBoundedAtInfinity`; the docstring notes that Koecher's principle is not proved, so boundedness is an
  axiom of the definition); `IsHolomorphic F` = complex differentiability of the extension through
  `X ↦ (X + Xᵀ)/2` on the open set `domain n`.
- `Basic.lean`: `IsSiegel`, `SiegelUpperHalfSpace`.
- `FourierCoeff.lean`, `FourierExpansion.lean`, `FourierUnique.lean`: `SiegelModularForm.coeff` (`a(M)`),
  `hasSum_fourier` (`F(Z) = ∑_M a(M) e^{πi⟨M, Z⟩}`, absolutely convergent), `posSemidef_of_coeff_ne_zero`,
  `coeff_eq_zero_of_odd`, `exists_bound_of_pos` (bounded on every `Im Z ≥ c·1`, `c > 0`); uniqueness of the
  expansion (the q-expansion principle in degree `n`).
- `BlockDiagonal.lean`, `BlockRestriction.lean`: `isSiegel_fromBlocks`, `blockEmbed` (`Sp(2n) ↪ Sp(2(n + m))`),
  `act_blockEmbed`, `j_blockEmbed`, `restrict_smul`, `isHolomorphic_restrictLeft`, and
  `SiegelModularForm.restrictLeft F Z₂ : SiegelModularForm n k` for `F` of degree `n ⊕ m`.
- `DegreeOne.lean`: degree one = Mathlib's level-one modular forms (`toSiegel`, `ofSiegel`, `exists_modularForm`).
- `GradedRing.lean`: `M_* = ⨁ M_k` as a graded commutative `ℂ`-algebra; `SiegelModularForm.mul`, `const`.
- `CuspForm.lean`: `SiegelModularForm.IsCusp` (`a(M) = 0` unless `M` is positive definite), `cuspSubmodule`,
  `coeffₗ`.
- `ThetaModular.lean`, `Theta.lean`, `ThetaCoupled.lean`: `thetaModularForm hL hU hk : SiegelModularForm n k` for an
  even unimodular `L` of rank `2k`, in every degree; `thetaE8 n`; `siegelTheta`, `siegelTheta_fromBlocks`,
  `siegelTheta_orthSum`, `siegelTheta_two` (the coupling `z` carries `⟪u, v⟫`).
- **Φ in degree two only:** `SiegelPhi.lean` (`siegelPhi F : ModularForm 𝒮ℒ k` via the constant Fourier–Jacobi
  coefficient), `SiegelPhiCusp.lean` (`isCusp_iff_siegelPhi_eq_zero`), `SiegelPhiHom.lean` (`tendsto_siegelPhi`,
  `siegelPhiₗ`, `ker_siegelPhiₗ`, `siegelPhi_mul`, `siegelPhi_const`, `siegelPhi_thetaModularForm_eq`),
  `HeckePhi.lean` (`siegelPhi_hecke`). They rest on the degree-two Fourier–Jacobi expansion (`FourierJacobi.lean`,
  `fjCoeff`), which does not exist in degree `n`.
- `Hodge.lean`: `siegelHodgeStructure Z` (the weight-one Hodge structure of `Z ∈ ℍ_n`, in TauCeti's sense).
- S44 `ProductPrinciple.lean`: `schottkyForm A B Z = Θ_A(Z)² − Θ_B(Z)` as a function of a matrix (not yet a
  `SiegelModularForm`), `SchottkyVanishes`, `schottkyVanishes_E8_D16_one` (degree 1, TauCeti), the lattices `ΛE₈`,
  `ΛD₁₆` from TauCeti's `ThetaSeries/RankSixteen.lean`.
- S45 `Systole/Epstein.lean`: `fderiv_eq_zero_of_comp_eq` (holomorphic version; stage 6(b) needs a real-linear one).
- S43 `HodgeConjectureFor.lean`: `HodgeConjectureFor hs k Alg`, `IntegralHodgeConjectureFor` (the algebraic
  sublattice `Alg` is an input; no cycle class map exists in any library we import).

**Mathlib** (pin of tau-track): `Combinatorics/Matroid/` (basic theory: independence, circuits, closure, duals,
minors, rank, sums; graphic matroids only mentioned in docstrings; no graphic, cographic or regular matroids, no
representability over `ℤ`); `Data/Nat/Choose/Multinomial.lean` (`Finset.sum_pow`, the multinomial theorem);
`RingTheory/MvPolynomial/Symmetric/Defs.lean` (`Multiset.esymm`, `MvPolynomial.esymm`); `Analysis/Normed/Group/Tannery.lean`
(`tendsto_tsum_of_dominated_convergence`); `Analysis/Calculus/SmoothSeries.lean`. No Siegel modular forms, no Satake
compactification.

**TauCeti** (pin `522d48f`): no Siegel modular forms (its `SiegelFunction/` is about Siegel units, and
`Newforms/Satake.lean` about Satake parameters, both unrelated); `Geometry/Hodge/` (Hodge structures, polarisations,
period domain, Mumford–Tate group, `Mixed/`: mixed Hodge structures with Deligne splitting, kernels, quotients,
strictness); no weight filtration of a nilpotent operator, no limiting mixed Hodge structure, no nilpotent orbits,
no matroids, no exterior-power Hodge classes of abelian varieties.

**Consequences for the plan.** Stage 1 cannot copy the degree-two route (it uses the Fourier–Jacobi expansion);
it goes through the degree-`n` Fourier expansion and dominated convergence, as the brief says, with `restrictLeft`
for the transformation law. Stage 3 must build `J` as a `SiegelModularForm n 8` from `thetaModularForm` of
`ΛE₈ ⊕ ΛE₈` (or `(thetaE8 n)²`) and of `ΛD₁₆`. Stage 5's exterior-algebra identity can use `Finset.sum_pow` or a direct
induction. Stage 6(a), 7 are scripts (no mixed Hodge structures of degenerations in any library). Matroids in 7(a)
by script.

## Stage 0(b): sources

The pre-loop check of 26 Nov 2026 is in `docs/S46-PHI-NOTES.md`, "Sources checked 26 Nov 2026" (nine items, with
grades and five corrections); it is part of this record. Gaps closed in stage 0:
(being checked by a source agent, 26 Nov 2026: Engel–de Gaay Fortman–Schreieder's exact statement and why `g ≥ 4`;
a source for `ΦE_k^{(g)} = E_k^{(g−1)}`; Poincaré's formula; the discriminant conventions for `K = ℚ(i)`; the boundary
components of `U(n, n)` loci. Stage 1 does not depend on them.)

## Stage 1(a): the limit formula for Φ in every degree (26 Nov 2026)

**Definitions.** A *Siegel modular form* `F` of degree `g` and weight `k` (S2, `Siegel/Form.lean`) has a *Fourier
expansion* `F(Z) = ∑_M a(M) e^{πi⟨M, Z⟩}`, `⟨M, Z⟩ = ∑_{i,j} M_ij Z_ij`, summed over integral `g × g` matrices `M`, with
`a(M) = 0` unless `M` is symmetric, even on the diagonal and positive semidefinite (`Siegel/FourierExpansion.lean`). Write
degree `g = n + 1` with index type `n ⊕ Fin 1`, so that the last row and column are the new elliptic factor, and call
`M_{∗∗}` the *corner* entry. The **pinch** is the point `diag(Z, it)` (`Z ∈ ℍ_n`, `t → ∞`): the abelian variety
`A_Z × E_{it}` with the elliptic curve going to the nodal cubic. **Siegel's operator** is
`(ΦF)(Z) = lim_{t→∞} F(diag(Z, it))` (old: "the restriction of `F` to the boundary").

**Result** `[Lean]`, `Siegel/SiegelPhiN.lean`:
- `tendsto_phiSum`: `F(diag(Z, it)) → ∑_M a(diag(M, 0)) e^{πi⟨M, Z⟩}` as `t → ∞`, for every degree.
- `eq_padZero_of_coeff_ne_zero`: if `a(M) ≠ 0` and `M_{∗∗} = 0`, then `M = diag(M₁₁, 0)`. Proof: `M` is positive
  semidefinite, `eᵀMe = M_{∗∗} = 0` for the last basis vector `e`, so `Me = 0` (Mathlib's
  `PosSemidef.dotProduct_mulVec_zero_iff`): the last column is 0, and by symmetry the last row.
- `norm_phiSum_le`, `phiSum_smul`: `ΦF` is bounded on `Im Z ≥ c·1` and satisfies the transformation law of weight `k`
  (pass to the limit in `restrict_smul`, which is the split's transformation law).

**Proof in one line.** At the pinch the term of index `M` is `a(M) e^{πi⟨M₁₁, Z⟩} e^{−π M_{∗∗} t}`; terms with
`M_{∗∗} ≥ 2` tend to 0, terms with `M_{∗∗} = 0` do not move and sit on `diag(M₁₁, 0)`, and for `t ≥ 1` each term is at most
its value at `t = 1`, which is summable (dominated convergence for series).

**Worked example.** `F = Θ_{E₈}⁽²⁾`, the theta series of the `E₈` lattice in degree 2. Its coefficient `a(M)` counts
pairs of lattice vectors `(u, v)` with Gram matrix `M`. The corner is `‖v‖²`. Terms with `v ≠ 0` have `‖v‖² ≥ 2` and are
damped by `e^{−2πt}`: at `t = 2` by `e^{−4π} = 3.5·10⁻⁶`. The surviving terms have `v = 0`, Gram matrix `diag(‖u‖², 0)`,
and give `∑_u e^{πi‖u‖²τ} = Θ_{E₈}(τ) = E₄(τ) = 1 + 240q + ⋯` (240 roots of norm 2). This is `ΦΘ⁽²⁾ = Θ⁽¹⁾`, which
stage 2 proves in every degree.

*Physical reading (an analogy).* Pinching a handle of a genus-`g` worldsheet to a node: the string amplitude
factorises onto genus `g − 1`, and only the states that do not wind the pinched cycle survive.

**Motif.** Boundary row: this is the pinch (the non-separating degeneration) in every degree. Four curves: on
`E_i × E_i = diag(i, i)`, the pinch of the second factor is `diag(i, it)`, `t → ∞`.

**Search recorded.** The degree-two route (Fourier–Jacobi, `FourierJacobi.lean`) does not exist in degree `n`; the
proof uses `hasSum_fourier`, `summable_norm_fourier`, `exists_bound_of_pos`, `restrict_smul` and Mathlib's
`tendsto_tsum_of_dominated_convergence`.
