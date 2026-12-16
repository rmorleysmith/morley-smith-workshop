# T006: Hecke operators on the plus space and Kohnen–Zagier in every level-one space of dimension two

Base branch: `main` after pull request 21 is merged, otherwise `deep/2026-12-14-part2`.
Folder for new files: `tau-track/TauTrack/ShimuraKohnen/` (new files only). Existing files that may change: none.
Size estimate: 1 500–4 000 lines. Written: 14 Dec 2026.

## Goal

`docs/STRUCTURES.md` 1.271 and 1.274 prove Kohnen–Zagier individually for both newforms of weight 24 at every
fundamental `D > 0`, through Kohnen's `T(4)` on the plus space (`PlusHeckeFour.lean`) and the intertwining
`T₂ ∘ Φ_D = Φ_D ∘ T(4)` (`ShimuraHeckeFour.lean`), and the averaged formula in every dimension
(`KohnenZagierAveraged.lean`). This task removes the weight-specific parts: self-adjointness of `T(4)`, the
statement for every level-one weight `4j` in which `T₂` separates the eigenforms, and the next weights explicitly.

## Target statements

1. **`T(4)` is self-adjoint** for `plusInnerPos` on `PosPlusCuspForm λ` (even `λ`). Then, with
   `heckeT_two_shkLinPos` and `kohnenZagierPos_of_orthogonal_splitting`, the individual formula follows in every
   dimension in which the `T₂`-eigenvalues of the level-one newforms of weight `2λ` are distinct.
2. **The generic theorem.** For even `λ ≥ 2` and every fundamental `D > 0`, under the hypothesis that the
   eigenvalues `a_f(2)` of the newforms of weight `2λ` are pairwise distinct (a true, checkable statement for each
   weight): `|c_{g_f}(D)|²/⟨g_f, g_f⟩ = (constant)·D^{λ−1/2}·L(f ⊗ χ_D, λ)/⟨f, f⟩` for the `T(4)`-eigenform `g_f`
   lifting to `f`. If self-adjointness resists, the route of 1.271 (frequency-4 coefficient of the adjoint,
   `AdjointFourierFour.lean`) generalises to a Gram-matrix argument; say which was used.
3. **Weights 28 and 32** (`λ = 14, 16`) with no hypothesis: the two-coefficient criterion on the plus side (proved
   at `λ = 12` as `eq_zero_of_coeff_one_four_eq_zero` in `PosPlusSpace.lean`), `a₁(2) ≠ a₂(2)`, the individual
   formula. The script `scripts/numerics/plus_hecke_four.py` already has the bases and matrices of `T(4)` there.
4. Stretch: `T(p²)` for odd `p` on `PosPlusCuspForm λ` by the six-arguments method of `PlusHeckeFour.lean`, and
   `T_p ∘ Φ_D = Φ_D ∘ T(p²)`.

## What exists

`ShimuraKohnen/`: `PosPlusSpace.lean`, `KohnenZagierAveraged.lean`, `AdjointFourierFour.lean`,
`KohnenZagierWeight24.lean`, `KohnenZagierWeight24Five.lean`, `PlusHeckeFour.lean`, `ShimuraHeckeFour.lean`,
`KohnenZagierWeight24All.lean`; `HeckePlus.lean` (`plusHecke`, `T(p²)` on the odd-`λ` Jacobi-side space via the
Maass lift); `LiftHecke.lean` (`conv_heckeStep`). Read `docs/KOHNEN-ZAGIER-DIMENSION-TWO.md` first; its §9 lists the
private lemmas reached by `open private` (making them public is in scope if it is done without changing any
statement, and every dependant is rebuilt under the cap).

## Acceptance

- `lake build` of the new modules under the cap, exit 0.
- `#print axioms` standard for self-adjointness (if proved), the generic theorem, and the weight-28 and weight-32
  formulas.
- The script extended with exact checks of every constant at `λ = 14, 16`.
