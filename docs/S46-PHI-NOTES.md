# S46 (proposed, 25 Nov 2026): the Siegel Φ operator, and the theta map as a cone over the tower of degrees

Status: **proposed**, not started; the owner asked for it on 25 Nov 2026 (late), after S45 stage 5(b). He hopes
it moves the construction towards a definition aligned with category theory and gives a more succinct
description of the whole construction. **Widened 26 Nov 2026** into the package loop with the Hodge thread: the
loop brief is `docs/RALPH-S46.md`, which supersedes the stage list below. Found on 26 Nov: Φ is already in Lean in
degree two (`TauTrack/Siegel/SiegelPhi*.lean`, `HeckePhi.lean`), so the new Lean is Φ in every degree.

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

## Primer: what Φ is, what it acts on, what it describes (26 Nov 2026, for the owner)

Grades as in the briefs; `[memory]` items are checked in S46 stage 0.

**The objects.**
- *The Siegel upper half-space* `ℍ_g`: complex symmetric `g × g` matrices `Z = X + iY` with `Y` positive definite. A
  point is a principally polarised abelian variety (ppav) with a chosen symplectic basis: `A_Z = ℂ^g/(ℤ^g + Zℤ^g)`.
  For `g = 1` this is the upper half-plane and `A_Z` is the elliptic curve `ℂ/(ℤ + τℤ)`. Block-diagonal `diag(Z₁, Z₂)`
  is the product `A_{Z₁} × A_{Z₂}`.
- *The Siegel modular group* `Sp(2g, ℤ)` acts by `Z ↦ (AZ + B)(CZ + D)⁻¹` (change of symplectic basis); the quotient
  `A_g = ℍ_g/Sp(2g, ℤ)` (moduli of ppav) has dimension `g(g + 1)/2`.
- *A Siegel modular form* of degree `g` and weight `k`: holomorphic `F` on `ℍ_g` with `F(γZ) = det(CZ + D)^k F(Z)` and
  bounded towards infinity (automatic for `g ≥ 2`, Koecher `[memory]`) `[Lean: Siegel/Form.lean]`. Geometrically a
  section of `ω^{⊗k}`, `ω` the determinant of the Hodge bundle (the line of holomorphic `g`-forms on `A_Z`) `[memory]`.
- *Its Fourier expansion*: `F(Z) = ∑_{M} a(M) e^{πi⟨M, Z⟩}`, `⟨M, Z⟩ = ∑ M_ij Z_ij`, over even symmetric positive
  semidefinite integral `M` `[Lean: Siegel/FourierExpansion.lean]`. For a theta series `Θ_L^{(g)}`, `a(M)` counts the
  `g`-tuples of lattice vectors whose Gram matrix is `M` (diagonal: the squared lengths; off-diagonal: the inner
  products).

**The definition.** For `F` of degree `g` and `Z′ ∈ ℍ_{g−1}`,

  `(ΦF)(Z′) = lim_{t→∞} F(diag(Z′, it))`.

The result is a Siegel modular form of degree `g − 1` and the same weight. In Fourier coefficients Φ keeps exactly
the `a(M′ ⊕ 0)`: the terms with `M_{gg} > 0` carry `e^{−π M_{gg} t} → 0`, and a positive semidefinite `M` with
`M_{gg} = 0` has its whole last row and column 0 `[Lean in degree two: SiegelPhiHom.lean; hand in general]`.

**What it describes.** `diag(Z′, it)` is the product `A′ × E_{it}`; `t → ∞` is `q = e^{−2πt} → 0`, so the elliptic factor
degenerates to the nodal cubic (the Tate curve at `q = 0`, S45 stage 5(a)) and `A′ × E` to a semi-abelian variety
(`A′` extended by the multiplicative group `𝔾_m`) `[memory]`. The Satake compactification
`A_g^* = A_g ⊔ A_{g−1} ⊔ ⋯ ⊔ A₀` remembers only `A′` at that boundary point, and Φ is the restriction of a modular form
to the boundary stratum `A_{g−1}` `[memory]`. For curves: a non-separating node pinches a handle, the Jacobian
degenerates to an extension of the Jacobian of the normalisation (genus `g − 1`) by `𝔾_m`, and Φ sees the
normalisation's Jacobian `[memory]`.

**Properties.** Linear and multiplicative (a homomorphism of graded rings), `Φ(1) = 1` `[Lean, degree two]`; kernel
= cusp forms (forms vanishing on the whole boundary) `[Lean, degree two]`; `ΦΘ_L^{(g)} = Θ_L^{(g−1)}`: the tuples
whose last vector is non-zero die `[Lean, degree two]`; `ΦE_k^{(g)} = E_k^{(g−1)}` for Siegel Eisenstein series;
surjective in large even weight, where Klingen's Eisenstein series lift cusp forms back up `[memory]`; with Hecke
operators, `Φ(T(p)F) = (1 + p^{k−2})T_p(ΦF)` `[Lean, degree two: HeckePhi.lean]`.

**How it is used.** To define cusp forms; for induction on the degree (dimension formulas; Igusa's structure of
the degree-two ring); to construct Klingen Eisenstein series and the Satake compactification; to find where two
theta series first differ (the Schottky form `J` is born in degree 4); for Hecke eigenvalues of non-cusp forms
(`HeckePhi.lean`). In string theory the same limit is a handle of the worldsheet pinching (the non-separating
factorisation of an amplitude) `[memory]`, an analogy only.

**Related.** *The split* (block restriction `F(diag(Z₁, Z₂))`, the separating degeneration; an interior point of
`A_g`, not a boundary point of the Satake compactification) `[Lean: BlockRestriction.lean, Systole/Split.lean]`. The
two are Fourier dual: the split sums out the off-diagonal index `M₁₂` (it pairs with `Z₁₂`); Φ keeps the indices
with last block 0 `[hand]`. *The Fourier–Jacobi expansion*: Φ is its constant term (`SiegelPhi.lean`). *Degree one*:
`Φf = lim_{τ→i∞} f(τ) = a(0)`, the value at the cusp, and its kernel is the cusp forms; `Δ = q + ⋯` has a simple zero
there, the node of the Tate curve (S45). *Toroidal compactifications* keep the extension data that Φ forgets
`[memory]`.

**The four curves.** `E_i × E_i` is `Z = i·1₂ = diag(i, i)`, a split point. Its Néron–Severi group is
`NS(E) ⊕ NS(E) ⊕ Hom(E, E)` `[memory, standard]`: the block classes `[E×0]`, `[0×E]` and the cross classes `Δ`, `Γ_i`
(graphs of `1` and `i ∈ End E`); together they span the integral Hodge classes (S43, `[Lean]`). The minimal class
`θ = [E×0] + [0×E]` is the sum of the two block curves. Pinching one factor (Φ) keeps the block classes and erases the
cross terms, because an abelian variety has no non-constant map to `𝔾_m` (`[hand]`, S46 stage 6). On theta series the
same division: `Θ⁽²⁾(diag(τ, τ′)) = Θ(τ)Θ(τ′)` sees the blocks, the coupling `z` sees the inner products `⟨u, v⟩`
(`ThetaCoupled.lean`), and Φ keeps the pairs with `v = 0`. In degree 4, `E_i⁴ = i·1₄` lies where `J = 0`
(`ProductPrinciple.lean`), and its minimal class `θ³/3!` is the sum of the four axis curves, effective, as the
Matsusaka–Ran criterion requires of a product of Jacobians.
