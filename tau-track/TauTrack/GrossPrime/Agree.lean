import TauTrack.GrossPrime.Q11GrossSmall
import TauTrack.GrossZagier.GrossDefiniteFormula

/-!
# Agreement with the corpus's Gross formulas at levels 11 and 37

The uniform shape of Gross's formula proved in `GrossPrime.Formula`,
`√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 8π² · ⟨f, f⟩ · ⟨ψ, c_D⟩² / ⟨ψ, ψ⟩`,
`⟨u, v⟩ = Σ_i w_i u_i v_i`, `c_D = (e_i(D)/2w_i)_i`, has the constant `8π²` at every prime
level. At 11 and 37 the corpus proves Gross's formula for every `D` with its own constants
(`GrossDefiniteFormula.gross_definite_formula_11`, `… _37b`); this file checks that they are the
uniform shape.

* `ncard_ternSet_congr`: the counts of a ternary form are invariant under a change of variables.
* `Q11.emb11_eq_corpus`: **the generated embedding numbers at 11 are the corpus's**,
  `e(D) = (emb1 D, emb2 D)`: `S11 0 = S1`, and `S11 1 ≅ S2` by
  `y ↦ (−y₀ − y₁ − y₂, y₁, y₁ + y₂)`.
* `Q11.gross_formula_11_all`: **the uniform shape at 11 for every `D`**, from the corpus:
  `√|D| L(f₁₁, 1) L(f₁₁ ⊗ χ_D, 1) = 2π² ⟨f, f⟩ (Σ_i ψ_i e_i(D))² / 5`, `ψ = psi11_0 = (1, −1)`,
  `⟨ψ, ψ⟩ = 2 + 3 = 5`. This is the conclusion of the generated `Q11.gross_formula_11`, which
  assumes Prop. 6.4; for `D = −3, −4` the generated pipeline proves it independently
  (`Q11.gross_formula_11_neg_three`, `Q11.gross_formula_11_neg_four`).
* `gross_formula_37b_uniform`: **the corpus's formula for `37b` is the uniform shape** with
  `w = (1, 1, 1)`, `ψ = (2, −1, −1)` (orthogonal to the Eisenstein line `(1, 1, 1)` and to the `37a`
  line `(0, 1, −1)`), `e(D) = (embA D, embC D, embC D)`: `⟨ψ, ψ⟩ = 6`, `⟨ψ, c_D⟩ = m_D`, and
  `8π² m_D² / 6 = (4π²/3) m_D²`.

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),
Prop. 11.2; B. Gross and D. Zagier (1986). No novelty is claimed.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.GrossPrime

open TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.S75.TwistFricke (chiD)

/-- **The counts of a ternary form are invariant under a change of variables** `f` with inverse
`g` and `tf S ∘ f = tf S'`. -/
theorem ncard_ternSet_congr (S S' : Matrix (Fin 3) (Fin 3) ℤ) (f g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (hgf : ∀ y, g (f y) = y) (hfg : ∀ y, f (g y) = y)
    (hf : ∀ y, tf S (f y).1 (f y).2.1 (f y).2.2 = tf S' y.1 y.2.1 y.2.2) (n : ℤ) :
    (ternSet S n).ncard = (ternSet S' n).ncard := by
  have h : ternSet S n = f '' ternSet S' n := by
    ext y
    constructor
    · intro hy
      refine ⟨g y, ?_, hfg y⟩
      show tf S' _ _ _ = n
      rw [← hf, hfg]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      show tf S _ _ _ = n
      rw [hf]
      exact hx
  rw [h, Set.ncard_image_of_injective _ (Function.LeftInverse.injective hgf)]

namespace Q11

open TauTrack.TernarySplit.Q11

theorem emb11_one (D : ℤ) : emb11 D 1 = (ternSet S2 (-D)).ncard :=
  ncard_ternSet_congr (S11 1) S2 (fun y ↦ (-y.1 - y.2.1 - y.2.2, y.2.1, y.2.1 + y.2.2))
    (fun x ↦ (-x.1 - x.2.2, x.2.1, x.2.2 - x.2.1))
    (fun y ↦ by
      obtain ⟨a, b, c⟩ := y
      simp only [Prod.mk.injEq]
      exact ⟨by ring, trivial, by ring⟩)
    (fun y ↦ by
      obtain ⟨a, b, c⟩ := y
      simp only [Prod.mk.injEq]
      exact ⟨by ring, trivial, by ring⟩)
    (fun y ↦ by
      obtain ⟨a, b, c⟩ := y
      simp [tf, S11, S11_1, S2]
      ring) _

/-- **The generated embedding numbers at 11 are the corpus's.** -/
theorem emb11_eq_corpus {D : ℤ} (hD : D < 0) : emb11 D = ![emb1 D, emb2 D] := by
  funext i
  fin_cases i
  · show emb11 D 0 = emb1 D
    rw [emb1, ncard_embSet_O1 hD]
    rfl
  · show emb11 D 1 = emb2 D
    rw [emb2, ncard_embSet_O2 hD]
    exact emb11_one D

/-- **The uniform shape of Gross's formula at 11, for every `D`**, from the corpus's
`gross_definite_formula_11`: `√|D| L(f₁₁, 1) L(f₁₁ ⊗ χ_D, 1) = 2π² ⟨f, f⟩ (Σ_i ψ_i e_i(D))² / 5`. -/
theorem gross_formula_11_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund eta11Form) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF eta11Form (CuspForm.toModularFormₗ eta11Form) *
        (((∑ i, (psi11_0 i : ℚ) * emb11 D i) ^ 2 / 5 : ℚ) : ℂ) := by
  rw [GrossDefiniteFormula.gross_definite_formula_11 hD_neg hD_fund hχ, emb11_eq_corpus hD_neg]
  simp [Fin.sum_univ_two, psi11_0, grossM11]
  ring

end Q11

/-- The weights at 37: the three maximal orders have `#O_i^× = 2`. -/
def w37 : Fin 3 → ℕ := ![1, 1, 1]

/-- The `37b` line in Gross coordinates. -/
def psi37b : Fin 3 → ℤ := ![2, -1, -1]

/-- The embedding numbers at 37, `(e_A, e_C, e_C)` (the orders `O_B`, `O_C` are conjugate). -/
noncomputable def emb37 (D : ℤ) : Fin 3 → ℕ := ![embA D, embC D, embC D]

/-- **The corpus's Gross formula for `37b` is the uniform shape**
`8π² ⟨f, f⟩ ⟨ψ, c_D⟩² / ⟨ψ, ψ⟩` with `ψ = (2, −1, −1)`, `⟨ψ, ψ⟩ = 6`. -/
theorem gross_formula_37b_uniform {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
        ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 =
      8 * (Real.pi : ℂ) ^ 2 *
        peterssonInnerCosetsMF TauTrack.S52.cusp37b (CuspForm.toModularFormₗ TauTrack.S52.cusp37b) *
        ((wpair w37 (fun j ↦ (psi37b j : ℚ)) (grossPoint w37 (emb37 D)) ^ 2 /
          wpair w37 (fun j ↦ (psi37b j : ℚ)) (fun j ↦ (psi37b j : ℚ)) : ℚ) : ℂ) := by
  rw [GrossDefiniteFormula.gross_definite_formula_37b hD_neg hD_fund hχ]
  simp [wpair, grossPoint, Fin.sum_univ_three, w37, psi37b, emb37, grossM]
  ring

end TauTrack.GrossPrime
