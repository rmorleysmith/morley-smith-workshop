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
| 1 | Φ in every degree (Lean): limit formula, modularity, ring map, kernel = cusp forms, agreement with degree two | | |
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
