/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.Twist17
import TauTrack.TwistFamily.Twist19
import TauTrack.Zeta12.RankTwistSum

/-!
# The rank sum `rank E(K) = rank E(ℚ) + rank E^D(ℚ)` for the twists by `−8`

Three notions of the quadratic twist occur in the corpus:

* `HeegnerBridge.BaseOne.quadTwist W D = ⟨0, D b₂, 0, 8D² b₄, 16D³ b₆⟩` over `ℤ`, used for the
  minus part of the Heegner point (`QuadTwist.lean`);
* TauCeti's `WeierstrassCurve.quadraticTwistOf t n`, the twist by a root of `X² − tX + n`;
* TauCeti's `WeierstrassCurve.quadraticTwist L`, the twist by the extension `L`, used by
  `Zeta12.RankTwistSum`.

`quadTwist_baseChange_eq_quadraticTwistOf` shows that the first is the second on the nose:
`(quadTwist W D)_ℚ = (W_ℚ).quadraticTwistOf 0 (−D)`, the twist by a root of `X² − D`.
`Zeta12.rank_point_quadraticTwist_eq_of_sq_eq` identifies the third with the second up to a change
of variables. With this bridge, `Zeta12.finrank_point_eq_add_finrank_quadraticTwist` becomes
`rank E(K) = rank E(ℚ) + rank M(ℚ)` for `E = 17a1, 19a1`, `K = ℚ(√−2)`, `M = M17, M19`.

Applied to the corpus's `rank 17a1(ℚ) = rank 19a1(ℚ) = 0` and Kolyvagin's `rank E(K) = 1`, the
rank sum gives `rank M(ℚ) = 1` a second time, independently of the Selmer descent of
`Descent.lean` (`finrank_point_twist17_eq_one'`, `finrank_point_twist19_eq_one'`). Conversely, the
Selmer descent with the rank sum gives `rank E(ℚ) = 0` without the corpus's descents over `ℚ`
(`finrank_point_E17Q_eq_zero_of_twist`, `finrank_point_E19Q_eq_zero_of_twist`).
-/

namespace TauTrack.TwistFamily

open WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.HeegnerBridge.Instances
  TauTrack.HeegnerBridge.BaseOne TauTrack.BSDLadder Module NumberField

attribute [local instance] TauTrack.Index11.fact_neg2

/-- **`quadTwist` is TauCeti's twist by a root of `X² − D`**:
`(quadTwist W D)_ℚ = (W_ℚ).quadraticTwistOf 0 (−D)`. -/
theorem quadTwist_baseChange_eq_quadraticTwistOf (W : WeierstrassCurve ℤ) (D : ℤ) :
    (quadTwist W D)⁄ℚ = (W⁄ℚ).quadraticTwistOf 0 (-(D : ℚ)) := by
  ext <;>
    simp [WeierstrassCurve.baseChange, quadraticTwistOf, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

private theorem omega_not_mem_range :
    (QuadraticAlgebra.omega : Kneg2) ∉ Set.range (algebraMap ℚ Kneg2) := by
  rintro ⟨r, hr⟩
  have h := congrArg QuadraticAlgebra.im hr
  simp at h

private theorem omega_sq_algebraMap :
    (QuadraticAlgebra.omega : Kneg2) ^ 2 = algebraMap ℚ Kneg2 (-2) := by
  rw [TauTrack.Index11.omega_sq_neg2, map_neg, map_ofNat]

/-- The rank of TauCeti's twist of `W_ℚ` by `ℚ(√−2)` is the rank of `quadTwist W (−2)`. -/
theorem rank_quadraticTwist_Kneg2_eq (W : WeierstrassCurve ℤ) :
    Module.rank ℤ (((W⁄ℚ).quadraticTwist Kneg2)⁄ℚ).toAffine.Point =
      Module.rank ℤ ((quadTwist W (-2))⁄ℚ).toAffine.Point := by
  rw [TauTrack.Zeta12.rank_point_quadraticTwist_eq_of_sq_eq (W⁄ℚ) omega_not_mem_range
    omega_sq_algebraMap, quadTwist_baseChange_eq_quadraticTwistOf]
  push_cast
  rfl

/-- **The rank sum for a twist by `ℚ(√−2)`**: `rank W(K) = rank W(ℚ) + rank (quadTwist W (−2))(ℚ)`. -/
theorem finrank_Kneg2_eq_add_finrank_quadTwist (W : WeierstrassCurve ℤ) [(W⁄ℚ).IsElliptic] :
    finrank ℤ ((W⁄ℚ)⁄Kneg2).toAffine.Point =
      finrank ℤ (W⁄ℚ).toAffine.Point + finrank ℤ ((quadTwist W (-2))⁄ℚ).toAffine.Point := by
  have h := TauTrack.Zeta12.finrank_point_eq_add_finrank_quadraticTwist_of_numberField
    (K := ℚ) (L := Kneg2) (E := W⁄ℚ)
  rw [TauTrack.Zeta12.rts_baseChange_self] at h
  rw [h]
  congr 1
  unfold Module.finrank
  rw [rank_quadraticTwist_Kneg2_eq]

/-- **`rank 17a1(K) = rank 17a1(ℚ) + rank M17(ℚ)`** for `K = ℚ(√−2)`. -/
theorem finrank_K_E17Q_eq_add :
    finrank ℤ (Level17.E17Q⁄Kneg2).toAffine.Point =
      finrank ℤ Level17.E17Q.toAffine.Point + finrank ℤ (M17⁄ℚ).toAffine.Point := by
  rw [finrank_Kneg2_eq_add_finrank_quadTwist Level17.curve17a1]
  congr 1
  exact equivM17.symm.toIntLinearEquiv.finrank_eq

/-- **`rank 19a1(K) = rank 19a1(ℚ) + rank M19(ℚ)`** for `K = ℚ(√−2)`. -/
theorem finrank_K_E19Q_eq_add :
    finrank ℤ (Level19.E19Q⁄Kneg2).toAffine.Point =
      finrank ℤ Level19.E19Q.toAffine.Point + finrank ℤ (M19⁄ℚ).toAffine.Point := by
  rw [finrank_Kneg2_eq_add_finrank_quadTwist Level19.curve19a1]
  congr 1
  exact equivM19.symm.toIntLinearEquiv.finrank_eq

/-- `rank M17(ℚ) = 1` by the rank sum: Kolyvagin's `rank 17a1(K) = 1` and the corpus's
`rank 17a1(ℚ) = 0`. -/
theorem finrank_point_twist17_eq_one' : finrank ℤ (M17⁄ℚ).toAffine.Point = 1 := by
  have h := finrank_K_E17Q_eq_add
  rw [finrank_point_K_E17Q_eq_one, TauTrack.GenusOneBSD.finrank_point_E17Q] at h
  omega

/-- `rank M19(ℚ) = 1` by the rank sum: Kolyvagin's `rank 19a1(K) = 1` and the corpus's
`rank 19a1(ℚ) = 0`. -/
theorem finrank_point_twist19_eq_one' : finrank ℤ (M19⁄ℚ).toAffine.Point = 1 := by
  have h := finrank_K_E19Q_eq_add
  rw [finrank_point_K_E19Q_eq_one, TauTrack.GenusOneBSD.finrank_point_E19Q] at h
  omega

/-- `rank 17a1(ℚ) = 0` from the twist: the Selmer descent gives `rank M17(ℚ) = 1`, and the rank
sum leaves nothing for `17a1(ℚ)`. -/
theorem finrank_point_E17Q_eq_zero_of_twist : finrank ℤ Level17.E17Q.toAffine.Point = 0 := by
  have h := finrank_K_E17Q_eq_add
  rw [finrank_point_K_E17Q_eq_one, finrank_point_twist17_eq_one] at h
  omega

/-- `rank 19a1(ℚ) = 0` from the twist. -/
theorem finrank_point_E19Q_eq_zero_of_twist : finrank ℤ Level19.E19Q.toAffine.Point = 0 := by
  have h := finrank_K_E19Q_eq_add
  rw [finrank_point_K_E19Q_eq_one, finrank_point_twist19_eq_one] at h
  omega

end TauTrack.TwistFamily
