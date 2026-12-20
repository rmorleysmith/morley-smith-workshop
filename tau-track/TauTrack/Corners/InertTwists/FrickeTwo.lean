/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrimeModels

/-!
# The Fricke translations disappear on doubling

The two-chart models at levels 73, 89 and 113 all translate by rational
two-torsion. For the latter two, transport the coordinate calculations from
Corners/ShaAmplitude/Petersson89 and Petersson113 across the change of bridge.
-/

@[expose] public section

open WeierstrassCurve TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

namespace TauTrack.Corners.InertTwists

private theorem transport_T₀ {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {A B : PeriodBridge N W} (h : B = A) {ε : ℤ} (fr : A.FrickeRelation ε) :
    ((h ▸ fr) : B.FrickeRelation ε).T₀ = fr.T₀ := by
  subst B
  rfl

theorem frickeTwo73 : (2 : ℤ) • fricke73.T₀ = 0 := by
  rw [fricke73_T₀, two_zsmul, ← two_nsmul, two_nsmul_T₀73]

theorem frickeTwo89 : (2 : ℤ) • fricke89_fd.T₀ = 0 := by
  rw [fricke89_fd, transport_T₀ _ fricke89]
  swap
  · simp only [bridge89, F89_fd_form, G89_fd_form]
  change (2 : ℤ) • (Affine.Point.some (-5 / 4 : ℚ) (5 / 8) nonsingular_T0_89 :
    E89Q.toAffine.Point) = 0
  rw [two_zsmul, Affine.Point.add_self_of_Y_eq]
  change (5 / 8 : ℚ) = -(5 / 8) - E89Q.a₁ * (-5 / 4) - E89Q.a₃
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
  norm_num

theorem frickeTwo113 : (2 : ℤ) • fricke113_fd.T₀ = 0 := by
  rw [fricke113_fd, transport_T₀ _ fricke113]
  swap
  · simp only [bridge113, F113_fd_form, G113_fd_form]
  change (2 : ℤ) • (Affine.Point.some (7 / 4 : ℚ) (-7 / 8) nonsingular_T0_113 :
    E113Q.toAffine.Point) = 0
  rw [two_zsmul, Affine.Point.add_self_of_Y_eq]
  change (-7 / 8 : ℚ) = -(-7 / 8) - E113Q.a₁ * (7 / 4) - E113Q.a₃
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
  norm_num

end TauTrack.Corners.InertTwists
