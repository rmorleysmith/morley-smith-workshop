/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankThree.Neg139.GridChecks

/-!
# `37b1 ⊗ χ₋₁₃₉`: `Σ aₘ K₃(m x) > 0`

* `series_pos`: **`Σ_m aₘ(E) K₃(m x) > 0`** for `x = 2π/√714877`, from
  `K3GridCert.seriesK3_pos_of_grid` with the checks of `GridChecks` and the bound `|aₘ| ≤ m²`
  (`TwistFamily.abs_LFunction_le_sq`). Numerically `Σ aₘ K₃(m x) ≈ 7439.93` and
  `L‴(E, 1)/3! = (2x/6) Σ aₘ K₃(m x) ≈ 18.4294`, in agreement with PARI's `ellanalyticrank`
  (`L‴(E, 1) ≈ 110.5766`); the certified lower bound is `certLB3 − tailBound3 ≈ 7017`.
-/

open Real
open TauTrack.TwistFamily.DerivSeries (xN xN_pos)

namespace TauTrack.RankThree.Neg139

open TauTrack.RankTwoTwist.Grid TauTrack.RankThree.Grid3 GridData

theorem xN_eq : xN (37 * (-139 : ℤ).natAbs ^ 2) = xN 714877 := by
  simp only [xN]
  norm_num

/-- **`Σ aₘ(E) K₃(m x) > 0`**, `x = 2π/√714877`. -/
theorem series_pos :
    0 < ∑' m : ℕ, (EQ.LFunction m : ℝ) * K3 (m * xN (37 * (-139 : ℤ).natAbs ^ 2)) := by
  rw [xN_eq]
  obtain ⟨hul, huh, hwl, hwh⟩ := consts_of_check consts
  have hl2l : ((l2l : ℚ) : ℝ) ≤ log 2 := by
    have := Real.log_two_gt_d9
    simp only [l2l]
    push_cast
    linarith
  have hl2h : log 2 ≤ ((l2h : ℚ) : ℝ) := by
    have := Real.log_two_lt_d9
    simp only [l2h]
    push_cast
    linarith
  refine seriesK3_pos_of_grid (xN_pos 714877) (c := fun m ↦ (EQ.LFunction m : ℝ)) (C := 1)
    (TauTrack.TwistFamily.abs_LFunction_le_sq EQ) 900 vL
    (fun m _ hm ↦ by rw [vL_eq]; exact_mod_cast LFunction_EQ_eq_vE hm) 64 8 13 (by norm_num)
    wl wh hwl hwh ul uh hul huh l2l l2h hl2l hl2h LR (logs_of_check (by norm_num) logs) 1
    (by norm_num) 54 inv ns boxes (fun j hj ↦ ?_) final
  rcases lt_or_ge j 15 with h0 | h0
  · exact checkPoint3_of_checkPoints3 pts_0 (by omega) h0
  rcases lt_or_ge j 30 with h1 | h1
  · exact checkPoint3_of_checkPoints3 pts_1 (by omega) h1
  rcases lt_or_ge j 45 with h2 | h2
  · exact checkPoint3_of_checkPoints3 pts_2 (by omega) h2
  rcases lt_or_ge j 60 with h3 | h3
  · exact checkPoint3_of_checkPoints3 pts_3 (by omega) h3
  rcases lt_or_ge j 75 with h4 | h4
  · exact checkPoint3_of_checkPoints3 pts_4 (by omega) h4
  rcases lt_or_ge j 90 with h5 | h5
  · exact checkPoint3_of_checkPoints3 pts_5 (by omega) h5
  exact checkPoint3_of_checkPoints3 pts_6 (by omega) (by omega)

end TauTrack.RankThree.Neg139
