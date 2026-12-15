# T016: Gross's ternary relation at 389, and the ternary split at every prime

## Goal

Two consequences of the ternary split (STRUCTURES 1.304, 1.305; `TauTrack/TernarySplit/`):

1. **Gross's relation for 389a1 in Lean.** Let `S_1, …, S_33` be Gross's ternary lattices at 389 and `φ` the 389a1
   vector, with weights `w_i`. Prove `Σ (φ_i/w_i)·θ_{S_i} = 0`. Combined with the gluings, this gives the vanishing
   of every class-weighted genus-2 Böcherer sum at 389, where the sign is `+1` and the rank is 2. No isometry
   explains this vanishing (experiment E1, 1.304).
2. **The split at every prime `p`.** Give one theorem in place of per-level instances: `Λ²(I_i⁻¹I_j)` glues to
   `S_i ⊕ S_j` with index `2p`.

## The route for 1, through weight 2 (no half-integral weight needed)

The corpus has no scalar weight-`3/2` modularity for non-diagonal ternary forms on `Γ₀(4N)`, and no half-integral
Sturm bound. So multiply by `θ₁ = Σ q^{n²}`:

- For every Gross lattice at 389, `S ⊕ ⟨1⟩` (Gram `2S ⊕ 2`) is an even quaternary form of level `3112`: the dual
  Gram is `adj(S)/389 ⊕ 1556`, and the determinant is `3112²`. This is observed for all 33 lattices; see
  `scripts/numerics/ternary_split/gross389.py`.
- `Σ c_t·θ_{S_t ⊕ 1}` lies in `M₂(Γ₀(3112))`. Its Sturm bound is `2(p + 1) = 780`.
- The relation times `θ₁` vanishes to `q²⁰⁰⁰` (script). Sturm's bound gives the weight-2 identity. Dividing by `θ₁`
  in `ℤ⟦q⟧` (constant term 1) gives the ternary relation.
- Grouped by type, the relation says that 7 ternary theta series sum to 7 others, among 14 pairwise
  non-isometric lattices. Only those 14 types are needed.

## Target statements

1. `EvenQuatGram 3112` instances for the 14 forms `S_t ⊕ ⟨1⟩`. Generate them with
   `scripts/numerics/ternary_split/gross389.py`, which uses `scripts/numerics/bocherer389/qalg.py`.
2. Theta-coefficient certificates to `q⁷⁸⁰`. The box along the `⟨1⟩` axis is about 57 wide, so split by the last
   coordinate. Keep each `decide +kernel` small (see `KroneckerTheta.agree_thetaZ_of_boxPow` and
   `BSDLadder/X0ThreeEightyNineShells.lean`).
3. The convolution lemma `θ_{S ⊕ 1} = θ_S · θ₁` (general).
4. `grossRelation389 : Σ_t c_t·θ_{S_t} = 0` as `q`-series, through `ModularForm.eq_of_sturm_bound` and
   `Gamma0_index_eq_prod_factorization` (Tau Ceti).
5. Stretch: the `TernaryGlue 389` instances (1,089 lattices; generate with
   `scripts/numerics/ternary_split/gen_glue_p.py`). Then the vanishing of the class-weighted genus-2 sums for
   389a1, through `TernaryGlue.sum_sum_orbitalSum_eq_zero`.
6. The general prime (goal 2). The index of the gluing follows from `|det ι|² = 4p²`, which needs
   `det(Λ²G) = det(G)³`. Tau Ceti has the Sylvester–Franke theorem as `Matrix.det_compound`
   (`TauCeti/LinearAlgebra/ExteriorPower/Determinant.lean`). The algebraic split over any commutative ring is
   `TernarySplit/Algebra.lean`. What remains is ideals of maximal orders, or a lattice-only statement that takes the
   two Gross lattices as input.

## Stages

0. Read `TernarySplit/` (`Count.lean`, `Glue.lean`, `Level43.lean`), `Siegel/EvenQuatGram.lean`, and the level-389
   theta material in `BSDLadder/`. Run `gross389.py` and record the 14 forms and the coefficients `c_t`.
1. Targets 1–4 (the relation).
2. Target 5.
3. Target 6.

## Acceptance

- Each new module builds under the 8G cap of `tasks/README.md`, exit 0, no warnings.
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for the convolution lemma and `grossRelation389`.
  The same for the vanishing at 389 and the general gluing, if reached.
- No `sorry`, `admit`, `axiom` or `native_decide`. `decide +kernel` is allowed only for light finite checks, split
  per declaration.

## Report

In this file, as for T012. Then open a pull request against `deep/2026-12-14-part2`.

## Claim

Claimed on 15 Dec 2026 by the reviewer's session, while Gemini works on T014. Two agents run in parallel: `deep/gross389` (goal 1, targets 1–5) and `deep/split-all-p` (goal 2, target 6, and the extension to `p = 2`). Both touch only new files in `TernarySplit/`.

## Report (reviewer, 15 Dec 2026)

Done: both goals, in two branches merged into `deep/2026-12-14-part2`.

- `deep/gross389` (goal 1, targets 1–5): `grossRelation389` and `bocherer389`, with the row and bilinear forms
  (STRUCTURES 1.306). Ternary certificates to `q⁷⁸⁰` and the convolution lemma replace quaternary certificates. The
  sums run over the 22 classes in the support of `φ`; the full `33 × 33` form is mechanical.
- `deep/split-all-p` (goal 2, target 6, and `p = 2`): `orbitalSum_eq_of_prime`, `QuatGlue` and `CyclicGlue`
  (STRUCTURES 1.307). The index comes from the Pfaffian identity, without Sylvester–Franke.
- Review: clean capped rebuilds exit 0, with no warnings in the new files. Peaks are 6.1 GB and 5.9 GB.
  `#print axioms` gives the standard three for every headline theorem. Independent PARI checks of the 389 data are
  recorded in 1.306.
