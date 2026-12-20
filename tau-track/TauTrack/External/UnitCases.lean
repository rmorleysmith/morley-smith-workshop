/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.Criterion

/-!
# Unit half-amplitudes

The fourth clause of `Conclusions` applies at once since a prime cannot divide 1.
At level 17 we allow any ordinary twisting prime, including ones outside 7 modulo 8.
-/

@[expose] public section

open WeierstrassCurve
open TauTrack.Corners.InertTwists TauTrack.BSDBridge
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

namespace TauTrack.External

local instance unitPrime73 : Fact (Nat.Prime 73) := ⟨prime_73⟩

private theorem unit_order {N : ℕ} [hN : Fact N.Prime] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {A : ℤ} (C : Conclusions N W A) (h : (A / 2).natAbs = 1) :
    Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine := by
  have hn : ¬ N ∣ (A / 2).natAbs := by
    rw [h]
    exact fun hd => hN.out.ne_one (Nat.dvd_one.mp hd)
  simpa only [predicted, h, one_pow] using C.2.2.2 hn

variable {q : ℕ} [Fact q.Prime] {t n : ℤ}

open TauTrack.Corners.ShaAmplitude.Level17 in
/-- A unit half-amplitude at level 17 needs just the upper bound and the twist formula. -/
theorem unit17 (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) (ho : OrdinaryAt E17Q q)
    (h : (amp17 (-(q : ℤ)) / 2).natAbs = 1) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    let W := E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    KatoBound → AdditiveTwistFormula →
      Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine := by
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing17 h4 hi ht
  exact fun K Ad => unit_order (order_of_parts H (parts_of_unit K Ad H
    base17 (reduction17 h4 hi ht) ht rfl hq ho h)) h

open TauTrack.Corners.ShaAmplitude.Level73 in
/-- A unit half-amplitude at level 73 needs just the upper bound and the twist formula. -/
theorem unit73 (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ))
    (h : (amp73 (-(q : ℤ)) / 2).natAbs = 1) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    let W := E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    KatoBound → AdditiveTwistFormula →
      Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine := by
  have := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing73 h4 hi ht
  exact fun K Ad => unit_order (order_of_parts H (parts_of_unit K Ad H
    base73 (reduction73 h4 hi ht) ht rfl hq (ordinary73 hq h4 hi) h)) h

open TauTrack.Corners.ShaAmplitude.Level89 in
/-- A unit half-amplitude at level 89 needs just the upper bound and the twist formula. -/
theorem unit89 (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ))
    (h : (amp89 (-(q : ℤ)) / 2).natAbs = 1) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    let W := E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    KatoBound → AdditiveTwistFormula →
      Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine := by
  have := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing89 h4 hi ht
  exact fun K Ad => unit_order (order_of_parts H (parts_of_unit K Ad H
    base89 (reduction89 h4 hi ht) ht rfl hq (ordinary89 hq h4 hi) h)) h

open TauTrack.Corners.ShaAmplitude.Level113 in
/-- A unit half-amplitude at level 113 needs just the upper bound and the twist formula. -/
theorem unit113 (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ))
    (h : (amp113 (-(q : ℤ)) / 2).natAbs = 1) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    let W := E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    KatoBound → AdditiveTwistFormula →
      Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine := by
  have := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing113 h4 hi ht
  exact fun K Ad => unit_order (order_of_parts H (parts_of_unit K Ad H
    base113 (reduction113 h4 hi ht) ht rfl hq (ordinary113 hq h4 hi) h)) h

end TauTrack.External
