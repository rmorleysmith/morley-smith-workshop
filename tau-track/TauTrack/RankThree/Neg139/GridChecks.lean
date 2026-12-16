/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankThree.Neg139.GridData
import TauTrack.RankThree.Neg139.Twist

/-!
# `37b1 ⊗ χ₋₁₃₉`: the kernel checks of the grid certificate

`vL` is the twisted table (`vL_eq`), the constants are enclosed (`consts`, `logs`), the boxes
contain the power sums `H₁, …, H₄` at every grid point (`pts_i`), and the final rational inequality
holds (`final`).
-/

namespace TauTrack.RankThree.Neg139.GridData

open TauTrack.RankTwoTwist.Grid TauTrack.RankThree.Grid3

theorem vL_eq : vL = TauTrack.RankThree.Neg139.vE := by
  decide +kernel

theorem consts : checkConsts 714877 8 64 s₁ s₂ 12 ul uh wl wh = true := by
  decide +kernel

theorem logs : checkLogs 8 70 LR = true := by
  decide +kernel

theorem pts_0 : checkPoints3 64 8 900 wl wh 54 inv (vL.drop 1) ns boxes 0 15 = true := by
  decide +kernel

theorem pts_1 : checkPoints3 64 8 900 wl wh 54 inv (vL.drop 1) ns boxes 15 30 = true := by
  decide +kernel

theorem pts_2 : checkPoints3 64 8 900 wl wh 54 inv (vL.drop 1) ns boxes 30 45 = true := by
  decide +kernel

theorem pts_3 : checkPoints3 64 8 900 wl wh 54 inv (vL.drop 1) ns boxes 45 60 = true := by
  decide +kernel

theorem pts_4 : checkPoints3 64 8 900 wl wh 54 inv (vL.drop 1) ns boxes 60 75 = true := by
  decide +kernel

theorem pts_5 : checkPoints3 64 8 900 wl wh 54 inv (vL.drop 1) ns boxes 75 90 = true := by
  decide +kernel

theorem pts_6 : checkPoints3 64 8 900 wl wh 54 inv (vL.drop 1) ns boxes 90 105 = true := by
  decide +kernel

theorem final : checkFinal3 64 8 13 900 l2l l2h LR ul uh 1 wh 54 vL boxes = true := by
  decide +kernel

end TauTrack.RankThree.Neg139.GridData
