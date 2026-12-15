import TauTrack.TernarySplit.Algebra

/-!
# The plane of a bivector is an intertwiner space

For `x, y` in a quaternion algebra put `u = uL x y = x ȳ − y x̄` and `u′ = uR x y = x̄ y − ȳ x`, the
two halves of the ternary split. Then

  `u z = −z u′` for every `z` in the plane `R x + R y` (`uL_mul_add`).

So the plane of `x ∧ y` lies in the space of `z` with `(−u) z = z u′`: in the notation of the
Tunnell files (`TunnellClassesHurwitzGlue*`, `homSet α β k = {y : α y = y β, nrd y = k}`), the
plane of a bivector with split image `(α, β)` lies in the `y₋`-space `Hom(−α, β)`, and the
flipped pair `(α, −β)` has the same plane as its `y₊`-space `Hom(α, −β)`. The sign choice
`(u, ±u′)` of the ternary count is the choice between the two intertwiner planes of `(α, β)`.

Classical link (recalled): the Klein correspondence between lines of `ℙ³` and pairs of points
on two conics, `SO(4) = (SU(2) × SU(2))/±1` acting by `z ↦ a z b̄`; the intertwiner planes
`{z : α z = z β}` of Tunnell (1983) and Gross (1987).
-/

open Quaternion

namespace TauTrack.TernarySplit.General

open TauTrack.TernarySplit

variable {R : Type*} [CommRing R] {c₁ c₃ : R}

theorem uL_mul_left (x y : ℍ[R, c₁, 0, c₃]) : uL x y * x = -(x * uR x y) := by
  ext <;> simp [uL, uR] <;> ring

theorem uL_mul_right (x y : ℍ[R, c₁, 0, c₃]) : uL x y * y = -(y * uR x y) := by
  ext <;> simp [uL, uR] <;> ring

/-- **The plane of `x ∧ y` anti-intertwines its split image**: `u z = −z u′` on `R x + R y`. -/
theorem uL_mul_add (x y : ℍ[R, c₁, 0, c₃]) (a b : R) :
    uL x y * (a • x + b • y) = -((a • x + b • y) * uR x y) := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, uL_mul_left, uL_mul_right, add_mul, smul_mul_assoc,
    smul_mul_assoc, smul_neg, smul_neg, neg_add]

/-- In intertwiner form: the plane lies in `Hom(−u, u′) = {z : (−u) z = z u′}`. -/
theorem neg_uL_mul_add (x y : ℍ[R, c₁, 0, c₃]) (a b : R) :
    -uL x y * (a • x + b • y) = (a • x + b • y) * uR x y := by
  rw [neg_mul, uL_mul_add, neg_neg]

/-- And in `Hom(u, −u′) = {z : u z = z (−u′)}`, the `y₊`-space of the flipped pair. -/
theorem uL_mul_add_eq_mul_neg (x y : ℍ[R, c₁, 0, c₃]) (a b : R) :
    uL x y * (a • x + b • y) = (a • x + b • y) * -uR x y := by
  rw [mul_neg, uL_mul_add]

end TauTrack.TernarySplit.General
