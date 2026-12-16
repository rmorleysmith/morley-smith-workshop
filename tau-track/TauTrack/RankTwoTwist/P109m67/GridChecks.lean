/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P109m67.GridData
import TauTrack.RankTwoTwist.P109m67.Twist

/-!
# Pair `109m67`: the kernel checks of the grid certificate

`vL` is the twisted table (`vL_eq`), the constants are enclosed (`consts`, `logs`), the boxes
contain the power sums at every grid point (`pts_i`), and the final rational inequality holds
(`final`).
-/

namespace TauTrack.RankTwoTwist.P109m67.GridData

open TauTrack.RankTwoTwist.Grid

theorem vL_eq : vL = TauTrack.RankTwoTwist.P109m67.vE := by
  decide +kernel

theorem consts : checkConsts 489301 8 64 s₁ s₂ 12 ul uh wl wh = true := by
  decide +kernel

theorem logs : checkLogs 8 70 LR = true := by
  decide +kernel

theorem pts_0 : checkPoints 64 8 1050 wl wh 96 inv (vL.drop 1) ns boxes 0 25 = true := by
  decide +kernel

theorem pts_1 : checkPoints 64 8 1050 wl wh 96 inv (vL.drop 1) ns boxes 25 50 = true := by
  decide +kernel

theorem pts_2 : checkPoints 64 8 1050 wl wh 96 inv (vL.drop 1) ns boxes 50 75 = true := by
  decide +kernel

theorem pts_3 : checkPoints 64 8 1050 wl wh 96 inv (vL.drop 1) ns boxes 75 100 = true := by
  decide +kernel

theorem pts_4 : checkPoints 64 8 1050 wl wh 96 inv (vL.drop 1) ns boxes 100 105 = true := by
  decide +kernel

theorem final : checkFinal 64 8 13 1050 l2l l2h LR ul uh 1 wh 96 vL boxes = true := by
  decide +kernel

end TauTrack.RankTwoTwist.P109m67.GridData
