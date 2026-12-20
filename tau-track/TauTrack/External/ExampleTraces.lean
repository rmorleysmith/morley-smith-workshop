/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.BaseCurves
public import TauTrack.RankTwoTwist.TraceTable

/-!
# Two ordinary twisting primes outside the progression at level 17

Count the two possible y-coordinates with their quadratic character. This takes
one summand per x, and the point at infinity is already included in the trace
identity. The two small counts at 5 identify the ordinary lower bounds.
-/

@[expose] public section

open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.RankTwoTwist.Table

namespace TauTrack.External

local instance tracePrime139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩
local instance tracePrime227 : Fact (Nat.Prime 227) := ⟨by norm_num⟩

theorem trace17_139 : ap E17Q 139 = -8 := by
  rw [ap_of_minimal (V := curve17a1) rfl (base17.minimal.isMinimal (place 139)),
    frobeniusTrace_eq_traceLeg _ _ (by decide)]
  decide +kernel

theorem ordinary17_139 : OrdinaryAt E17Q 139 :=
  ordinaryAt_of_ap_ne_zero (base17.good 139 (by decide)) (by decide)
    (by rw [trace17_139]; decide)

theorem trace17_227 : ap E17Q 227 = -24 := by
  rw [ap_of_minimal (V := curve17a1) rfl (base17.minimal.isMinimal (place 227)),
    frobeniusTrace_eq_traceLeg _ _ (by decide)]
  decide +kernel

theorem ordinary17_227 : OrdinaryAt E17Q 227 :=
  ordinaryAt_of_ap_ne_zero (base17.good 227 (by decide)) (by decide)
    (by rw [trace17_227]; decide)

theorem trace17_5 : ap E17Q 5 = -2 := by
  rw [ap_of_minimal (V := curve17a1) rfl (base17.minimal.isMinimal (place 5)),
    frobeniusTrace_eq_traceLeg _ _ (by decide)]
  decide +kernel

theorem ordinary17_5 : OrdinaryAt E17Q 5 :=
  ordinaryAt_of_ap_ne_zero (base17.good 5 (by decide)) (by decide)
    (by rw [trace17_5]; decide)

theorem trace73_5 : ap E73Q 5 = 2 := by
  rw [ap_of_minimal (V := curve73a1) rfl (base73.minimal.isMinimal (place 5)),
    frobeniusTrace_eq_traceLeg _ _ (by decide)]
  decide +kernel

theorem ordinary73_5 : OrdinaryAt E73Q 5 :=
  ordinaryAt_of_ap_ne_zero (base73.good 5 (by decide)) (by decide)
    (by rw [trace73_5]; decide)

end TauTrack.External
