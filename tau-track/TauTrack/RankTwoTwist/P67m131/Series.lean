/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P67m131.GridChecks

/-!
# Pair `67m131`: `Σ aₘ K(m x) > 0`

* `series_pos`: **`Σ_m aₘ(E) K(m x) > 0`** for `x = 2π/√1149787`, from `GridCert.seriesK_pos_of_grid`
  with the checks of `GridChecks` and the bound `|aₘ| ≤ m²` (`TwistFamily.abs_LFunction_le_sq`).
-/

open Real
open TauTrack.TwistFamily.DerivSeries (xN xN_pos)
open TauTrack.BSDLadder.Rank389 (K)

namespace TauTrack.RankTwoTwist.P67m131

open TauTrack.RankTwoTwist.Grid GridData

theorem xN_eq : xN (67 * (-131 : ℤ).natAbs ^ 2) = xN 1149787 := by
  simp only [xN]
  norm_num

/-- **`Σ aₘ(E) K(m x) > 0`**, `x = 2π/√1149787`. -/
theorem series_pos :
    0 < ∑' m : ℕ, (EQ.LFunction m : ℝ) * K (m * xN (67 * (-131 : ℤ).natAbs ^ 2)) := by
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
  refine seriesK_pos_of_grid (xN_pos 1149787) (c := fun m ↦ (EQ.LFunction m : ℝ)) (C := 1)
    (TauTrack.TwistFamily.abs_LFunction_le_sq EQ) 1700 vL
    (fun m _ hm ↦ by rw [vL_eq]; exact_mod_cast LFunction_EQ_eq_vE hm) 64 8 13 (by norm_num)
    wl wh hwl hwh ul uh hul huh l2l l2h hl2l hl2h LR (logs_of_check (by norm_num) logs) 1
    (by norm_num) 180 inv ns boxes (fun j hj ↦ ?_) final
  rcases lt_or_ge j 25 with h0 | h0
  · exact checkPoint_of_checkPoints pts_0 (by omega) h0
  rcases lt_or_ge j 50 with h1 | h1
  · exact checkPoint_of_checkPoints pts_1 (by omega) h1
  rcases lt_or_ge j 75 with h2 | h2
  · exact checkPoint_of_checkPoints pts_2 (by omega) h2
  rcases lt_or_ge j 100 with h3 | h3
  · exact checkPoint_of_checkPoints pts_3 (by omega) h3
  exact checkPoint_of_checkPoints pts_4 (by omega) (by omega)

end TauTrack.RankTwoTwist.P67m131
