/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.BSDLadder.Curve17a1
import TauTrack.Level73.Modularity73
import TauTrack.Level89.Modularity89
import TauTrack.Level113.Modularity113

/-!
# The ordinary and nonordinary cases at three and five

For the four base forms the trace at three distinguishes the two
nonunit examples. The trace at five is a unit in every case.
The criterion on the coefficient a_p here is one part of Sweeting's
Condition ♢ in the 94-page author version, p. 3.
-/

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti TauTrack.BSDLadder.Level17
open TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
namespace TauTrack.Corners.InertTwists

theorem definite_traces_three :
    (curve17a1.map (Int.castRingHom (ZMod 3))).frobeniusTrace = 0 ∧
    (curve73a1.map (Int.castRingHom (ZMod 3))).frobeniusTrace = 0 ∧
    (curve89.map (Int.castRingHom (ZMod 3))).frobeniusTrace = 2 ∧
    (curve113.map (Int.castRingHom (ZMod 3))).frobeniusTrace = 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ?_, frobeniusTrace_curve89_p3, frobeniusTrace_curve113_p3⟩
  · rw [frobeniusTrace_curve17a1, Nat.card_eq_fintype_card]; decide +kernel
  · rw [frobeniusTrace_curve73a1, Nat.card_eq_fintype_card]; decide +kernel

theorem definite_traces_five :
    (curve17a1.map (Int.castRingHom (ZMod 5))).frobeniusTrace = -2 ∧
    (curve73a1.map (Int.castRingHom (ZMod 5))).frobeniusTrace = 2 ∧
    (curve89.map (Int.castRingHom (ZMod 5))).frobeniusTrace = -2 ∧
    (curve113.map (Int.castRingHom (ZMod 5))).frobeniusTrace = 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, ?_, frobeniusTrace_curve89_p5, frobeniusTrace_curve113_p5⟩
  · rw [frobeniusTrace_curve17a1, Nat.card_eq_fintype_card]; decide +kernel
  · rw [frobeniusTrace_curve73a1, Nat.card_eq_fintype_card]; decide +kernel

theorem definite_coeffs_three :
    (qExpansion 1 cusp17).coeff 3 = 0 ∧ (qExpansion 1 cusp73).coeff 3 = 0 ∧
    (qExpansion 1 cusp89).coeff 3 = 2 ∧ (qExpansion 1 cusp113).coeff 3 = 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a,b,c,d⟩ := definite_traces_three
  rw [← traces17, ← traces73, ← traces89, ← traces113, a, b, c, d]
  norm_num

theorem definite_coeffs_five :
    (qExpansion 1 cusp17).coeff 5 = -2 ∧ (qExpansion 1 cusp73).coeff 5 = 2 ∧
    (qExpansion 1 cusp89).coeff 5 = -2 ∧ (qExpansion 1 cusp113).coeff 5 = 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a,b,c,d⟩ := definite_traces_five
  rw [← traces17, ← traces73, ← traces89, ← traces113, a, b, c, d]
  norm_num

end TauTrack.Corners.InertTwists
