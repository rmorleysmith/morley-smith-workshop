import TauTrack.S73.HurwitzCount
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Three
import TauTrack.Corners.Integers.Platonic

/-!
# The Hurwitz units are `SL(2, 𝔽₃)`

The `24` units of the Hurwitz order `𝒪 = ℤ⟨1, i, j, ζ⟩`, `ζ = (1 + i + j + k)/2`, form the binary
tetrahedral group `2T`. Reduction modulo `3` is an isomorphism `𝒪^× ≃* SL(2, 𝔽₃)`: the quaternion
algebra splits at `3`, with

`i ↦ !![0, −1; 1, 0]`,  `j ↦ !![1, 1; 1, −1]`,  `ζ ↦ !![−1, −1; 0, −1]`  (mod `3`),

which satisfy `I² = J² = −1` and `IJ = −JI`. The reduced norm becomes the determinant, the map is
multiplicative, its kernel is trivial (a finite check on the `24` units), and both groups have
`24` elements (`TauTrack.S73.HurwitzCount.card_units`, `TauCeti.natCard_sl2_zmod_three`).

Modulo `±1` this is the tetrahedral group: `𝒪^×/{±1} ≅ PSL(2, 𝔽₃) ≅ A₄ ≅ Δ(2, 3, 3)`. At `p = 2`
the Hurwitz order is the maximal order of `B_{2,∞}`, whose single class has `w = |𝒪^×|/2 = 12`;
Eichler's mass is `1/24 = (2 − 1)/24`.

## Main results

* `hurMat3_mul`, `det_hurMat3`: reduction modulo `3` is multiplicative on Hurwitz coordinates and
  takes the reduced norm to the determinant.
* `hurwitzToSL3`: the homomorphism `𝒪^× →* SL(2, 𝔽₃)`; `hurwitzToSL3_injective`.
* `hurwitzUnitsEquivSL3`: `𝒪^× ≃* SL(2, 𝔽₃)`.
* `hurwitzUnitsModCenterEquiv`: `𝒪^× ⧸ Z(𝒪^×) ≃* A₄`.

## References

* A. Hurwitz, *Über die Zahlentheorie der Quaternionen* (1896).
* J. H. Conway and D. A. Smith, *On Quaternions and Octonions*, ch. 3.
* J. Voight, *Quaternion Algebras*, §11.2 and §32.

No novelty is claimed.
-/

noncomputable section

open Quaternion Matrix
open scoped MatrixGroups

namespace TauTrack.Corners.Integers

open TauTrack.GrossZagier TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
  TauTrack.S73.HurwitzCount TauTrack.S73.QuaternionOrders

local notation "𝐇" => ℍ[ℚ, -1, 0, -1]

/-- Reduction modulo `3` of the Hurwitz quaternion with coordinates `c` on `1, i, j, ζ`:
`c₀ + c₁ I + c₂ J + c₃ Z` with `I = !![0, −1; 1, 0]`, `J = !![1, 1; 1, −1]`,
`Z = !![−1, −1; 0, −1]`. -/
def hurMat3 (c : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  !![((c 0 + c 2 - c 3 : ℤ) : ZMod 3), ((-c 1 + c 2 - c 3 : ℤ) : ZMod 3);
     ((c 1 + c 2 : ℤ) : ZMod 3), ((c 0 - c 2 - c 3 : ℤ) : ZMod 3)]

/-- **Reduction modulo `3` is multiplicative** on Hurwitz coordinates. The four entries agree
up to multiples of `3`. -/
theorem hurMat3_mul (c d : Fin 4 → ℤ) : hurMat3 (hurMul c d) = hurMat3 c * hurMat3 d := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hurMat3, hurMul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    push_cast
  · linear_combination ((-(c 1 : ZMod 3)) * d 2 - c 1 * d 3 + c 2 * d 1 - c 2 * d 2 + c 2 * d 3 +
      c 3 * d 1 - c 3 * d 3) * h3
  · linear_combination ((-(c 1 : ZMod 3)) * d 2 - c 1 * d 3 + c 2 * d 1 + c 2 * d 3 -
      c 3 * d 3) * h3
  · linear_combination ((-(c 1 : ZMod 3)) * d 2 + c 2 * d 1 + c 2 * d 3 + c 3 * d 1) * h3
  · linear_combination ((-(c 1 : ZMod 3)) * d 2 + c 2 * d 1 - c 2 * d 2 - c 3 * d 2 -
      c 3 * d 3) * h3

/-- **The reduced norm becomes the determinant** modulo `3`. -/
theorem det_hurMat3 (c : Fin 4 → ℤ) : (hurMat3 c).det = (nrdInt c : ZMod 3) := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [Matrix.det_fin_two]
  simp only [hurMat3, nrdInt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
  push_cast
  linear_combination (-(c 0 : ZMod 3) * c 3 - c 2 ^ 2) * h3

theorem nrdInt_hurMul (c d : Fin 4 → ℤ) : nrdInt (hurMul c d) = nrdInt c * nrdInt d := by
  simp only [nrdInt, hurMul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  ring

/-- The unit of `SL(2, 𝔽₃)` attached to a Hurwitz unit in coordinates. -/
def hurSL3 (c : {c : Fin 4 → ℤ // nrdInt c = 1}) : SL(2, ZMod 3) :=
  ⟨hurMat3 c.1, by rw [det_hurMat3, c.2, Int.cast_one]⟩

/-- Coordinates of the Hurwitz units (`TauTrack.S73.HurwitzCount.unitOfCoord_bijective`). -/
def coordEquiv : {c : Fin 4 → ℤ // nrdInt c = 1} ≃ hurwitz.toSubmonoid.units :=
  Equiv.ofBijective _ unitOfCoord_bijective

theorem unitOfCoord_mul (c d : {c : Fin 4 → ℤ // nrdInt c = 1}) :
    unitOfCoord ⟨hurMul c.1 d.1, by rw [nrdInt_hurMul, c.2, d.2, one_mul]⟩ =
      unitOfCoord c * unitOfCoord d := by
  apply Subtype.ext
  apply Units.ext
  simp only [unitOfCoord, mkUnit, Units.val_mk, Subgroup.coe_mul, Units.val_mul]
  exact (ofCoord_hurB_mul c.1 d.1).symm

/-- **Reduction modulo `3` on the Hurwitz units**, `𝒪^× →* SL(2, 𝔽₃)`. -/
def hurwitzToSL3 : hurwitz.toSubmonoid.units →* SL(2, ZMod 3) :=
  MonoidHom.mk' (fun u ↦ hurSL3 (coordEquiv.symm u)) (by
    intro u v
    obtain ⟨c, rfl⟩ := coordEquiv.surjective u
    obtain ⟨d, rfl⟩ := coordEquiv.surjective v
    have h : coordEquiv c * coordEquiv d =
        coordEquiv ⟨hurMul c.1 d.1, by rw [nrdInt_hurMul, c.2, d.2, one_mul]⟩ :=
      (unitOfCoord_mul c d).symm
    simp only [h, Equiv.symm_apply_apply]
    exact Subtype.ext (hurMat3_mul c.1 d.1))

theorem hurwitzToSL3_coordEquiv (c : {c : Fin 4 → ℤ // nrdInt c = 1}) :
    hurwitzToSL3 (coordEquiv c) = hurSL3 c := by
  simp only [hurwitzToSL3, MonoidHom.mk'_apply, Equiv.symm_apply_apply]

/-- The finite check: among the `24` unit coordinates only `1` reduces to the identity. -/
theorem eq_one_of_hurMat3_eq_one_aux :
    ∀ c ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-2 : ℤ) 2).filter
      (fun c => nrdInt c = 1), hurMat3 c = 1 → c = ![1, 0, 0, 0] := by
  decide

theorem unitOfCoord_one :
    unitOfCoord ⟨![1, 0, 0, 0], by decide⟩ = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp only [unitOfCoord, mkUnit, Units.val_mk, OneMemClass.coe_one, Units.val_one]
  rw [ofCoord_hurB]
  ext <;> simp

/-- **The kernel of reduction modulo `3` is trivial.** -/
theorem hurwitzToSL3_injective : Function.Injective hurwitzToSL3 := by
  rw [injective_iff_map_eq_one]
  intro u hu
  obtain ⟨c, rfl⟩ := coordEquiv.surjective u
  rw [hurwitzToSL3_coordEquiv] at hu
  have hm : hurMat3 c.1 = 1 := congrArg Subtype.val hu
  have hc := eq_one_of_hurMat3_eq_one_aux c.1 ((nrdInt_eq_one_iff c.1).mp c.2) hm
  have : c = ⟨![1, 0, 0, 0], by decide⟩ := Subtype.ext hc
  rw [this]
  exact unitOfCoord_one

/-- **The Hurwitz units are `SL(2, 𝔽₃)`**: `𝒪^× ≃* SL(2, 𝔽₃)`, the binary tetrahedral group. -/
def hurwitzUnitsEquivSL3 : hurwitz.toSubmonoid.units ≃* SL(2, ZMod 3) :=
  MulEquiv.ofBijective hurwitzToSL3
    (hurwitzToSL3_injective.bijective_of_nat_card_le (by
      rw [card_units, TauCeti.natCard_sl2_zmod_three]))

/-- **Modulo the centre, the Hurwitz units are the tetrahedral group**:
`𝒪^× ⧸ Z(𝒪^×) ≃* PSL(2, 𝔽₃) ≃* A₄`. -/
def hurwitzUnitsModCenterEquiv :
    hurwitz.toSubmonoid.units ⧸ Subgroup.center hurwitz.toSubmonoid.units ≃*
      alternatingGroup (Fin 4) :=
  (QuotientGroup.congr _ _ hurwitzUnitsEquivSL3
    (Subgroup.map_center_eq hurwitzUnitsEquivSL3)).trans pslThreeEquivAlternating

end TauTrack.Corners.Integers
