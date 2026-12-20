/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormDerivative

/-!
# The cycle and its first moment on the η² shear character
-/

noncomputable section
namespace TauTrack.Corners.InertTwists

open TauTrack.Tones


/-- The return time depends on the shear parameter modulo 12. -/
theorem shear_returns (a : ℤ) (n : ℕ) :
    etaChar (pencilShear a) ^ n = 1 ↔ (12 : ℤ) ∣ a * n := by
  have h : etaChar (pencilShear a) ^ n = etaChar (pencilShear (a*n)) := by
    rw [etaChar_pencilShear,etaChar_pencilShear,zpow_mul,zpow_natCast]
  have hz : etaChar (pencilShear 0) = 1 := by rw [etaChar_pencilShear,zpow_zero]
  rw [h,← hz,etaChar_pencilShear_eq_iff,Int.modEq_zero_iff_dvd]

theorem shear_moment (a : ℤ) (ha : ¬ 12 ∣ a) :
    (etaChar (pencilShear a) - 1) * normMoment 12 (etaChar (pencilShear a)) = 12 := by
  have h : etaChar (pencilShear a) ^ 12 = 1 := (shear_returns a 12).mpr (by norm_num)
  have hn : etaChar (pencilShear a) ≠ 1 := by simpa using (shear_returns a 1).not.mpr (by simpa using ha)
  simpa using normMoment_root h hn

/-- Reversal pairs the two nontrivial moments around -6. The trivial
phase is excluded because there the full norm survives. -/
theorem shear_moment_reversal (a : ℤ) (ha : ¬ 12 ∣ a) :
    normMoment 12 (etaChar (pencilShear a)) + normMoment 12 (etaChar (pencilShear (-a))) = -12 := by
  have hz : etaChar (pencilShear a) * etaChar (pencilShear (-a)) = 1 := by
    rw [etaChar_pencilShear,etaChar_pencilShear,← zpow_add₀ (Complex.exp_ne_zero _),
      add_neg_cancel,zpow_zero]
  have hn : etaChar (pencilShear a) ≠ 1 := by simpa using (shear_returns a 1).not.mpr (by simpa using ha)
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination shear_moment a ha - etaChar (pencilShear a) * shear_moment (-a) (by simpa using ha) +
    normMoment 12 (etaChar (pencilShear (-a))) * hz

theorem shear_moment_trivial : normMoment 12 (etaChar (pencilShear 0)) = 66 := by
  rw [etaChar_pencilShear,zpow_zero,normMoment_sum]
  norm_num [Finset.sum_range_succ]


end TauTrack.Corners.InertTwists
