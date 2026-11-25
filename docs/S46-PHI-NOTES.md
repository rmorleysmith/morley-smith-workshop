# S46 (proposed, 25 Nov 2026): the Siegel Φ operator, and the theta map as a cone over the tower of degrees

Status: **proposed**, not started; the owner asked for it on 25 Nov 2026 (late), after S45 stage 5(b). He hopes
it moves the construction towards a definition aligned with category theory and gives a more succinct
description of the whole construction. Rules as in `docs/RALPH-S44-SYSTOLE.md`.

## The idea in one paragraph
For every degree `g`, the theta map `L ↦ Θ_L^{(g)}` sends lattices to Siegel modular forms. It turns direct sums
into products: `Θ_{L⊕M} = Θ_L Θ_M` (`siegelTheta_orthSum`, `[Lean]`). So for each `g` it is a monoid morphism
`(Lattices, ⊕) → (M_*^{(g)}, ·)`. Siegel's Φ operator, `(ΦF)(Z′) = lim_{t→∞} F(diag(Z′, it))`, is a morphism of
graded rings `M_*^{(g)} → M_*^{(g−1)}` (it preserves products and weights) with `ΦΘ_L^{(g)} = Θ_L^{(g−1)}`. So
the theta maps are compatible with Φ, and together they form **one morphism into the inverse limit**:

    Θ : (Lattices, ⊕)  →  lim_g ( ⋯ → M_*^{(g)} →Φ M_*^{(g−1)} → ⋯ → M_*^{(1)} → M_*^{(0)} = ℂ ).

The kernel of Φ is the cusp forms, so `0 → S_k^{(g)} → M_k^{(g)} →Φ M_k^{(g−1)}` is exact. Two lattices with the same
theta series up to degree `g − 1` therefore differ in degree `g` by a cusp form. That is the whole Schottky story
in one line: `E₈ ⊕ E₈` and `D₁₆⁺` first differ at `g = 4`, so `J = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺} ∈ ker Φ = S₈^{(4)}`. At `g ≥ 5`,
`ΦJ⁽ᵍ⁾ = J⁽ᵍ⁻¹⁾ ≠ 0`, so `J` is cuspidal in exactly one degree. The split (gluing a block, `Split.lean`) and Φ
(pinching a block off at the cusp) are the two directions of the same boundary map.

## Known input
- `[Lean]` `siegelTheta`, `siegelTheta_orthSum`, `siegelTheta_fromBlocks`, `siegelTheta_m1`
  (`TauTrack/Siegel/Theta.lean`); S44 `ProductPrinciple.lean`; S45 `Systole/Split.lean`.
- `[script]` `systole_split.py` (block C): along `Z₄₄ = it`, `J/f₄² ∼ e^{−2πt}` and `f₄ →` its genus-3 value.
- `[source, S]` (owner's paste, LMFDB `mf.siegel.phi`, Wikipedia "Siegel operator"): Φ preserves weight; its kernel
  is the cusp forms; `Φ E_k^{(g)} = E_k^{(g−1)}`; it is surjective at level 1 for large `k`, delicate at small `k`.
- `[memory]` `dim S₈(Sp(8, ℤ)) = 1`, spanned by `J` (Poor–Yuen; Igusa), to check.

## Stages
0. **Sources and scan.** Read the LMFDB and Wikipedia entries and one primary text on Φ (Klingen's book, or
   Freitag). Check `dim S₈^{(4)} = 1`. Scan Mathlib and TauCeti for Siegel modular forms, Φ, cusp forms,
   `tendsto_tsum` / dominated convergence for series, and monoid and graded-ring morphisms. Create
   `docs/S46-PROGRESS.md`.
1. **Φ on theta series** (Lean). `siegelTheta L (fromBlocks Z′ 0 0 (m1 (it))) → siegelTheta L Z′` as `t → ∞`. The
   terms with `n_g ≠ 0` are bounded by `e^{−π λ t n_g²}`·(the degree-`(g−1)` terms); use dominated convergence
   for `tsum` (search first: `tendsto_tsum_of_dominated_convergence`).
2. **Φ is multiplicative** (Lean) on theta series, from stage 1 and `siegelTheta_orthSum`. The compatibility square
   `Φ ∘ Θ^{(g)} = Θ^{(g−1)}` is then the "cone" statement.
3. **`ΦJ = 0`** (Lean). For `g = 4`, `Φ J⁽⁴⁾ = J⁽³⁾`, which is `0` under S44's named degree-3 hypothesis. For
   `g = 5`, `ΦJ⁽⁵⁾ = J⁽⁴⁾`.
4. **The categorical statement** (statement, Lean if reachable). The lattices with `⊕` form a commutative monoid;
   each `Θ^{(g)}` is a monoid morphism; Φ makes the `M^{(g)}` an inverse system and the `Θ^{(g)}` a cone over it.
   The "genus of birth" of a pair `(A, B)` is the least `g` with `Θ_A^{(g)} ≠ Θ_B^{(g)}`, and the difference
   there lies in `ker Φ`. Worked example: `(E₈ ⊕ E₈, D₁₆⁺)` is born at 4.
5. **Synthesis and dictionary.** Place the systole (genus 1, the cusp), the split and Φ in one picture: the
   boundary of `Ā_g` as the domain of Φ. Dictionary: cusp form, inverse limit, cone, monoid morphism.

## Not in scope
Surjectivity of Φ; Klingen–Eisenstein series; levels other than 1.
