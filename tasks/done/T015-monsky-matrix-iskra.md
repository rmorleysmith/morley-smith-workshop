# T015: Monsky's matrix: rank zero and `Ш[2] = 0` for congruent number curves with any number of prime factors

Base branch: `deep/2026-12-14-part2`, at its tip when you start. Folder for new files:
`tau-track/TauTrack/CongruentDescent/` (new files only; existing files stay unchanged). Size estimate: 3,000–6,000 lines.
Written: 15 Dec 2026. **Claimed 15 Dec 2026 by the reviewer's session (Claude), at the owner's request, while Gemini works on T012.**
Shared definitions: `CongruentDescent/MonskyMatrix.lean` (`legAdd`, `monskyA`, `monskyD`, `monskyMatrix`, `monskyN`,
`monskyCorank`, `OddPrimes`). Two branches: `deep/monsky-descent` (targets 1–2) and `deep/monsky-matrix` (targets 3–4 on the
matrix side, and the parity law).

## Goal

The corpus proves rank zero, non-congruence, `Ш[2] = 0` and weak BSD for Genocchi's four families (STRUCTURES 1.295,
1.298). Each family uses its own local facts, which feed one general 2-isogeny bound (`CongruentDescent/RankBound.lean`).
This task replaces those family-by-family local facts with one rule for every squarefree `n`. The rule is a single
`2k × 2k` matrix over `𝔽₂` built from Legendre symbols of the prime factors of `n` (Monsky, appendix to Heath-Brown
1994, recalled). Whenever that matrix is invertible, `E_n` has rank zero and `Ш(E_n)[2] = 0`. The first infinite
instance is Iskra's family (1996, recalled): products of any number of primes `≡ 3 (mod 8)` arranged in a Legendre
chain.

## Why the existing descent does not suffice (reviewer's analysis and check, 15 Dec 2026)

- Consider the corpus's isogeny, with kernel `(0, 0)`, and take `n ≡ 3 (mod 8)` whose odd primes are all `≡ 3 (mod 4)`.
- On the `E_n` side, no odd prime cuts the soluble set: whenever `ℓ ∤ d`, one of `d` and `−d` is a square modulo `ℓ`, and the ramified case `ℓ | d` is always soluble modulo `ℓ`.
- At 2, the four unit classes are already images of torsion: `±1` and `±n`, with `n ≡ 3`.
- So `S₁` contains every `±d` with `d | n`, and the bound of Theorem 1.2 gives only `rank ≤ k − 1`.
- PARI agrees. For `n = 2451 = 3·19·43`, `dim Sel₂(E_n) = 2` (minimal), but `dim Sel₂(E'_n) = 3` for `E'_n : y² = x³ + 4n²x`, so `Ш(E'_n)[2] ≠ 0`.
- The isogenies with kernel `(±n, 0)` fail in the same way on the `E_n` side: for `ℓ ≡ 3 (mod 8)`, one of `d` and `2d` is a square modulo `ℓ`. Confirm this in Stage 0.
- The conditions that do cut come from the full 2-descent, where they couple the two coordinates. That coupling is what Monsky's matrix records.

## The matrix (recalled; checked against PARI)

- Write `[a/p] ∈ 𝔽₂` for the additive Legendre symbol: `0` if `(a/p) = 1`, `1` if `(a/p) = −1`.
- Let the odd part of `n` be `p₁ ⋯ p_k`. Define `A ∈ M_k(𝔽₂)` by `A_ij = [p_j/p_i]` for `i ≠ j` and `A_ii = Σ_{j≠i} A_ij`. Write `D_u = diag([u/p_i])`.
- For odd `n`, `M_n = [[A + D₂, D₂], [D₂, A + D₋₂]]`.
- For even `n`, `M_n = [[D₂, A + D₂], [Aᵀ + D₂, D₋₁]]`.
- **Formula.** `dim_{𝔽₂} Sel₂(E_n) = 2 + 2k − rank M_n`.
- **Checked** (`scripts/monsky_matrix_check.py`): PARI's `ell2cover` agrees for all 606 squarefree `n < 1000`. The parity `2k − rank M_n ≡ 0 (mod 2)` holds exactly for `n ≡ 1, 2, 3 (mod 8)`, with no exception below 2000, matching the sign of 1.298 (`RootNumber.lean`, Theorem 10.1).

## Target statements

1. **General upper bound.** For squarefree `n ≥ 1`, prove `#Sel₂(E_n) ≤ 2^{2 + 2k − rank M_n}`. A weaker form suffices for target 2: every Selmer class lies in a subgroup of size `4·#ker M_n`.
   - Only local insolubility is needed. Prove the conditions at each `p_i`, at `2` and at `∞` as refutation lemmas, in the style of `LocalObstructions.lean`.
2. **Monsky's criterion.**
   - `rank E_n(ℚ) = 0`, `¬IsCongruentNumber n` and `Ш(E_n)[2] = 0` whenever `M_n` is invertible over `𝔽₂`.
   - The rank needs `#(E(ℚ)/2E(ℚ)) = 2^r·4 ≤ #Sel₂`.
   - `Ш[2] = 0` holds because `Sel₂` is then the image of the torsion.
3. **Iskra's family.** Take any `k ≥ 1` and primes `p₁, …, p_k ≡ 3 (mod 8)` with `(p_j/p_i) = −1` for all `j < i`. Then `n = p₁ ⋯ p_k` has rank zero, is not congruent and has `Ш(E_n)[2] = 0`.
   - The proof is linear algebra. Here `D₂ = I` and `D₋₂ = 0`. For `j > i`, quadratic reciprocity gives `A_ij = 0`, so `A` is lower triangular. Then `M_n` is invertible because `det(A² + A + I)` has diagonal entries `a² + a + 1 = 1`.
   - Checked: `k = 2, 3, 4` (`3·19`, `3·19·43`, `3·19·43·139` and others) have rank `0` and `dim Sel₂ = 2`.
4. **Cross-check.** Recover F1–F4 of 1.295 from target 2: the matrices for `p`, `2p`, `pq` and `2pq` are invertible under Genocchi's congruences. Done as a lemma, this also links the two folders.

## Stages

0. Read Tau Ceti's 2-descent:
   - `TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/TwoDescent.lean` (the `x − e` Kummer map);
   - `Selmer/EtaleTwoDescent.lean` (`selmerGroupTwoMulEquivSelmerGroup₂`);
   - `EtaleTwoDescent/`;
   - its local conditions.

   Then:
   - Decide whether the local conditions of the étale Selmer group can be refuted pointwise, as the corpus does for quartics.
   - Write the 2-coverings of `E_n` as pairs `(d₁, d₂)`, and list the condition each place imposes.
   - Confirm the analysis of the isogenies above numerically.
   - Rerun `scripts/monsky_matrix_check.py`.
   - Report in this file before Stage 1.
1. The local refutation lemmas at `p_i`, `2` and `∞` for the pair `(d₁, d₂)`.
2. Target 1, then target 2.
3. Target 3, Iskra's family, for every `k`.
4. Target 4.

Stretch:
- Equality in target 1: local solubility by Hensel's lemma, giving `dim Sel₂(E_n)` exactly.
- The parity law `2k − rank M_n ≡ 0 ⟺ n ≡ 1, 2, 3 (mod 8)`. With Theorem 10.1 this is the 2-parity of `E_n` for every squarefree `n`: `(−1)^{dim Sel₂(E_n) − 2} = ε(E_n)`.

## What exists

- `CongruentDescent/`: `KernelDescent`, `RankBound` (Theorem 1.2), `LocalObstructions` (four refutation criteria), `CongruentRank` (`CongruentLocal`), `ShaDescent` (Theorem 9.2, `Ш` of an isogeny) and `RootNumber` (the sign).
- Tau Ceti: the files in Stage 0. Also `index_range_nsmul_of_fg` and Mordell–Weil `Affine.fg_point_of_numberField`.
- Quadratic reciprocity and Legendre symbols: Mathlib, `legendreSym`, `ZMod.exists_sq_eq_two_iff`.

## Acceptance

- Each new module builds under the 8G cap of `tasks/README.md`, exit 0, no warnings.
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for targets 1–4.
- No `sorry`, `admit`, `axiom` or `native_decide`. `decide` is allowed only for identities in finite rings.

## Report

In this file. Then open a pull request against `deep/2026-12-14-part2`.

## Report (reviewer, 15 Dec 2026)

Done, with targets 1–4 and the parity-law stretch, in two branches merged into `deep/2026-12-14-part2`, plus
`Iskra.lean`. Exact equality in target 1 (local solubility by Hensel's lemma) was not attempted.

- `deep/monsky-descent`: `FullDescentLocal`, `FullDescent`, `MonskyRows` and `MonskyDescent` give
  `natCard_selmerGroup_le` and `natCard_selmerGroup_le_pow` (target 1) and `monsky_criterion` (target 2). The route
  is option (a) of Stage 0: the explicit `x − e` maps through `twoTorsionCharacter` at two points of order two.
  Peak 6.0 GB, almost all of it imports.
- `deep/monsky-matrix`: `MonskyBasic`, `MonskyIskra` (target 3, matrix side), `MonskyGenocchi` (target 4), `RankParity`
  and `MonskyParity` (the parity law). Peak 2.5 GB.
- `Iskra.lean` (reviewer): `iskra_criterion` and `iskra_2451`.
- Review: clean capped rebuilds, exit 0, with no warnings in the new files. `#print axioms` gives `[propext,
  Classical.choice, Quot.sound]` for every target. `decide` is used only on `ZMod 2`, `ZMod 8` and `Fin 3`. The six
  determinants evaluated in Lean match PARI.
