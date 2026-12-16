/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankThree.GrossZagier
import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced

/-!
# A Heegner system of level 37 and discriminant `−139`

`K = ℚ(√−139)` has class number 3: the primitive reduced forms of discriminant `−139` are
`[1, 1, 35]`, `[5, −1, 7]` and `[5, 1, 7]` (`card_primitiveReducedForms`, counted by the kernel).
The prime 37 splits in `K` (`3² ≡ −139 (mod 4·37)`), and the forms

  `[37, 3, 1]`, `[185, −71, 7]`, `[185, 151, 31]`

have first coefficient divisible by 37 and middle coefficient `≡ 3 (mod 74)`: they are Heegner forms
of level 37 attached to the same residue `β = 3`, i.e. to the same ideal `𝔫 = (37, (3 + √−139)/2)`
(B. Gross, *Heegner points on X₀(N)*, 1984; B. Gross, W. Kohnen and D. Zagier, *Heegner points and
derivatives of L-series. II*, 1987, §I.1). The matrices `!![0, −1; 1, 2]`, `!![1, 0; 5, 1]` and
`!![2, 1; −5, −2]` carry the three reduced forms to them (`gam_smul`), so they lie in the three
classes, one in each.

* `isHeegnerSystem`: **`IsHeegnerSystem 37 3 heegnerQ`**, the Heegner-system hypothesis of
  `GrossZagier` for `N = 37`, `D = −139`.
-/

open Finset TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

namespace TauTrack.RankThree.Neg139

/-- The Heegner forms `[37, 3, 1]`, `[185, −71, 7]`, `[185, 151, 31]`. -/
def heegnerForm : Fin 3 → BinaryQuadraticForm ℤ := ![⟨37, 3, 1⟩, ⟨185, -71, 7⟩, ⟨185, 151, 31⟩]

/-- The primitive reduced forms `[1, 1, 35]`, `[5, −1, 7]`, `[5, 1, 7]` of discriminant `−139`. -/
def reducedForm : Fin 3 → BinaryQuadraticForm ℤ := ![⟨1, 1, 35⟩, ⟨5, -1, 7⟩, ⟨5, 1, 7⟩]

theorem heegnerForm_mem (i : Fin 3) :
    heegnerForm i ∈ posDef 139 ⊓ primitiveForms (-((139 : ℕ) : ℤ)) := by
  rw [mem_posDef_inf_primitiveForms, isPrimitive_iff, content_def, BinaryQuadraticForm.discrim,
    discrim]
  fin_cases i <;> decide

/-- **The Heegner system** of level 37, discriminant `−139` and residue `β = 3`. -/
def heegnerQ (i : Fin 3) : ↥(posDef 139 ⊓ primitiveForms (-((139 : ℕ) : ℤ))) :=
  ⟨heegnerForm i, heegnerForm_mem i⟩

theorem reducedForm_mem (i : Fin 3) : reducedForm i ∈ primitiveReducedForms 139 := by
  rw [mem_primitiveReducedForms (by norm_num), isPrimitive_iff, content_def,
    BinaryQuadraticForm.discrim, discrim, IsReducedForm]
  fin_cases i <;> decide

/-- **The class number of `ℚ(√−139)` is 3**: three primitive reduced forms. -/
theorem card_primitiveReducedForms : #(primitiveReducedForms 139) = 3 := by
  decide +kernel

/-- The matrices carrying the reduced forms to the Heegner forms. -/
def gam : Fin 3 → SL(2, ℤ) :=
  ![⟨!![0, -1; 1, 2], by norm_num [Matrix.det_fin_two_of]⟩,
    ⟨!![1, 0; 5, 1], by norm_num [Matrix.det_fin_two_of]⟩,
    ⟨!![2, 1; -5, -2], by norm_num [Matrix.det_fin_two_of]⟩]

theorem gam_smul (i : Fin 3) : gam i • reducedForm i = heegnerForm i := by
  fin_cases i <;> decide

/-- **`[37, 3, 1]`, `[185, −71, 7]`, `[185, 151, 31]` form a Heegner system**: each is a Heegner
form of level 37 with `b ≡ 3 (mod 74)`, and they meet each proper class of discriminant `−139`
exactly once. -/
theorem isHeegnerSystem : IsHeegnerSystem 37 3 heegnerQ := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · change ((37 : ℕ) : ℤ) ∣ (heegnerForm i).a
    fin_cases i <;> decide
  · change (heegnerForm i).b ≡ 3 [ZMOD 2 * 37]
    fin_cases i <;> decide
  · let ι : Fin 3 → primitiveReducedForms 139 := fun i ↦ ⟨reducedForm i, reducedForm_mem i⟩
    have hι : Function.Bijective ι := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j h ↦ ?_, ?_⟩
      · have h' : reducedForm i = reducedForm j := congrArg Subtype.val h
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h' (by decide)
      · rw [Fintype.card_fin, Fintype.card_coe, card_primitiveReducedForms]
    have e : (fun i ↦ (Quotient.mk _ (heegnerQ i) : PosDefProperClass 139)) =
        (fun f : primitiveReducedForms 139 ↦ (Quotient.mk'' ⟨f,
          mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms f.property⟩ :
            PosDefProperClass 139)) ∘ ι := by
      funext i
      exact Quotient.sound ⟨gam i, Subtype.ext (gam_smul i)⟩
    rw [e]
    exact posDefProperClass_mk_primitiveReducedForms_bijective.comp hι

end TauTrack.RankThree.Neg139
