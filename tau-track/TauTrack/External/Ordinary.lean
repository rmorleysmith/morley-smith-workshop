/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.BaseCurves
public import TauTrack.Corners.InertTwists.FrobFour
public import TauTrack.Corners.InertTwists.FrobEight

/-!
# Ordinary reduction of the base at the twisting prime

Good reduction follows from inertness. The point count modulo 4 (modulo 8
at level 17) excludes trace zero. Hasse then excludes every multiple of q.
-/

@[expose] public section

open WeierstrassCurve
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

namespace TauTrack.External

open TauTrack.Corners.InertTwists

variable {q : ℕ} [Fact q.Prime]

private theorem ordinary_of_trace {N e : ℕ} [Fact N.Prime] {a : ℤ}
    {V : WeierstrassCurve ℤ} [(V.baseChange ℚ).IsElliptic]
    (B : BaseFacts (V.baseChange ℚ) N e a) (hq : 5 ≤ q)
    (hi : ¬ IsSquare (N : ZMod q))
    (ht : (V.map (Int.castRingHom (ZMod q))).frobeniusTrace ≠ 0) :
    OrdinaryAt (V.baseChange ℚ) q := by
  have hne : q ≠ N := by
    rintro rfl
    exact hi (by simp)
  apply ordinaryAt_of_ap_ne_zero (B.good q hne) hq
  rwa [ap_of_minimal (V := V) rfl (B.minimal.isMinimal (place q))]

theorem ordinary17 (h8 : q % 8 = 7) (hi : ¬ IsSquare (17 : ZMod q)) :
    OrdinaryAt E17Q q := by
  apply ordinary_of_trace (V := curve17a1) base17 (by omega) (by simpa using hi)
  have h := frob_eight17 (by omega : q % 4 = 3) hi
  omega

theorem ordinary73 (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q)) :
    OrdinaryAt E73Q q := by
  apply ordinary_of_trace (V := curve73a1) base73 hq (by simpa using hi)
  have h := frobeniusTrace_mod_four73 h4 hi
  omega

theorem ordinary89 (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q)) :
    OrdinaryAt E89Q q := by
  apply ordinary_of_trace (V := curve89) base89 hq (by simpa using hi)
  have h := frobeniusTrace_mod_four89 h4 hi
  omega

theorem ordinary113 (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q)) :
    OrdinaryAt E113Q q := by
  apply ordinary_of_trace (V := curve113) base113 hq (by simpa using hi)
  have h := frobeniusTrace_mod_four113 h4 hi
  omega

end TauTrack.External
