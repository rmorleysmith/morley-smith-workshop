/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.UnitCases
public import TauTrack.External.PrimeCases
public import TauTrack.External.ExampleAmplitudes
public import TauTrack.External.ExampleTraces
public import TauTrack.Corners.InertTwists.Class139

/-!
# Explicit orders of Ш and strong BSD under named inputs

The parameter pair (1, n) presents the twist by 1 − 4n. In every case we
evaluate the signed amplitude before testing divisibility by the level.
The unit cases use two of the four statements in `Cited`. For each other
example the theorem with suffix `_inputs` isolates the three needed. We also
check both twists outside 7 modulo 8 directly with `criterion17_of_ordinary`.
-/

@[expose] public section

open WeierstrassCurve
open TauTrack.Corners.InertTwists TauTrack.BSDBridge
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

namespace TauTrack.External

open TauTrack.Corners.ShaAmplitude.Level17 TauTrack.Corners.ShaAmplitude.Level73
open TauTrack.Corners.ShaAmplitude.Level89 TauTrack.Corners.ShaAmplitude.Level113

local instance exampleLevel73 : Fact (Nat.Prime 73) := ⟨prime_73⟩
local instance examplePrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance examplePrime139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩
local instance examplePrime227 : Fact (Nat.Prime 227) := ⟨by norm_num⟩
local instance examplePrime431 : Fact (Nat.Prime 431) := ⟨by norm_num⟩
local instance examplePrime631 : Fact (Nat.Prime 631) := ⟨by norm_num⟩
local instance examplePrime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance examplePrime59 : Fact (Nat.Prime 59) := ⟨by norm_num⟩

private theorem evaluated {N : ℕ} {W : WeierstrassCurve ℚ} [W.IsElliptic] {A a : ℤ}
    (C : Conclusions N W A) (ha : A = a) (hn : ¬ N ∣ (a / 2).natAbs) :
    Nat.card W.sha = predicted a ∧ FormalConjectures.StrongBSD W.toAffine :=
  ha ▸ C.2.2.2 (ha.symm ▸ hn)

private theorem transport {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    {a k : ℕ} (h : Nat.card W.sha = a ∧ FormalConjectures.StrongBSD W.toAffine)
    (hw : W = V) (hk : a = k) :
    Nat.card V.sha = k ∧ FormalConjectures.StrongBSD V.toAffine := by
  subst V k
  exact h

/-- Level 17, twist by −7. Here B = -1. -/
theorem example17_7 :
    let W := E17Q.quadraticTwistOf 1 2
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 7) (by norm_num)
    KatoBound → AdditiveTwistFormula →
      Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (17 : ZMod 7) := by
    simpa using (legendreSym.eq_neg_one_iff 7 (a := 17)).mp (by norm_num)
  have ht : (1 : ℤ) ^ 2 - 4 * 2 = -↑(7 : ℕ) := by norm_num
  have := twist_elliptic E17Q (q := 7) (t := ↑(1 : ℤ)) (n := ↑(2 : ℤ)) (by exact_mod_cast ht)
  have h := unit17 (by decide) (by decide) hi ht (ordinary17 (by decide) hi)
    (by norm_num [amplitude17_7])
  exact fun K Ad => transport (h K Ad) (by norm_num [W]) rfl

/-- Level 17, twist by −139. Here B = -3. -/
theorem example17_139_inputs :
    let W := E17Q.quadraticTwistOf 1 35
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 139) (by norm_num)
    KatoBound → AdditiveTwistFormula → SupersingularFormula →
      Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (17 : ZMod 139) := by
    simpa using (legendreSym.eq_neg_one_iff 139 (a := 17)).mp (by norm_num)
  have ht : (1 : ℤ) ^ 2 - 4 * 35 = -↑(139 : ℕ) := by norm_num
  have := twist_elliptic E17Q (q := 139) (t := ↑(1 : ℤ)) (n := ↑(35 : ℤ)) (by exact_mod_cast ht)
  intro K Ad L
  have ha : amp17 (-(139 : ℕ) : ℤ) = -6 := by simpa using Capitulation.At139.amplitude
  have h := prime_half (p := 3) (nonvanishing17 (by decide) hi ht) base17
    (reduction17 (by decide) hi ht) ht rfl (by decide) ordinary17_139
    (by rw [ha]; decide) (by decide) (by decide) (by decide) (by decide)
    K Ad (.inr ⟨base17.three, L⟩)
  exact transport h (by norm_num [W]) (by decide)

/-- Level 17, twist by −139. Here B = -3. -/
theorem example17_139 :
    let W := E17Q.quadraticTwistOf 1 35
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 139) (by norm_num)
    Cited → Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (17 : ZMod 139) := by
    simpa using (legendreSym.eq_neg_one_iff 139 (a := 17)).mp (by norm_num)
  have ht : (1 : ℤ) ^ 2 - 4 * 35 = -↑(139 : ℕ) := by norm_num
  have := twist_elliptic E17Q (q := 139) (t := ↑(1 : ℤ)) (n := ↑(35 : ℤ)) (by exact_mod_cast ht)
  intro C
  have h := criterion17_of_ordinary C (by decide) (by decide) hi ht ordinary17_139
  have ha : amp17 (-(139 : ℕ) : ℤ) = -6 := by simpa using Capitulation.At139.amplitude
  exact transport (evaluated h ha (by decide)) (by norm_num [W]) (by decide)

/-- Level 17, twist by −227. Here B = -5. -/
theorem example17_227_inputs :
    let W := E17Q.quadraticTwistOf 1 57
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 227) (by norm_num)
    KatoBound → AdditiveTwistFormula → OrdinaryFormula →
      Nat.card W.sha = 25 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (17 : ZMod 227) := GrossIntegral.inert_m227
  have ht : (1 : ℤ) ^ 2 - 4 * 57 = -↑(227 : ℕ) := by norm_num
  have := twist_elliptic E17Q (q := 227) (t := ↑(1 : ℤ)) (n := ↑(57 : ℤ)) (by exact_mod_cast ht)
  intro K Ad L
  have ha : amp17 (-(227 : ℕ) : ℤ) = -10 := by simpa using GrossIntegral.amp17_m227
  have h := prime_half (p := 5) (nonvanishing17 (by decide) hi ht) base17
    (reduction17 (by decide) hi ht) ht rfl (by decide) ordinary17_227
    (by rw [ha]; decide) (by decide) (by decide) (by decide) (by decide)
    K Ad (.inl ⟨ordinary17_5, L⟩)
  exact transport h (by norm_num [W]) (by decide)

/-- Level 17, twist by −227. Here B = -5. -/
theorem example17_227 :
    let W := E17Q.quadraticTwistOf 1 57
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 227) (by norm_num)
    Cited → Nat.card W.sha = 25 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (17 : ZMod 227) := GrossIntegral.inert_m227
  have ht : (1 : ℤ) ^ 2 - 4 * 57 = -↑(227 : ℕ) := by norm_num
  have := twist_elliptic E17Q (q := 227) (t := ↑(1 : ℤ)) (n := ↑(57 : ℤ)) (by exact_mod_cast ht)
  intro C
  have h := criterion17_of_ordinary C (by decide) (by decide) hi ht ordinary17_227
  have ha : amp17 (-(227 : ℕ) : ℤ) = -10 := by simpa using GrossIntegral.amp17_m227
  exact transport (evaluated h ha (by decide)) (by norm_num [W]) (by decide)

/-- All four orders and strong BSD from one application of the progression criterion. -/
theorem examples431 :
    let W17 := E17Q.quadraticTwistOf 1 108
    let hW17 : W17.IsElliptic := twist_elliptic E17Q (q := 431) (by norm_num)
    let W73 := E73Q.quadraticTwistOf 1 108
    let hW73 : W73.IsElliptic := twist_elliptic E73Q (q := 431) (by norm_num)
    let W89 := E89Q.quadraticTwistOf 1 108
    let hW89 : W89.IsElliptic := twist_elliptic E89Q (q := 431) (by norm_num)
    let W113 := E113Q.quadraticTwistOf 1 108
    let hW113 : W113.IsElliptic := twist_elliptic E113Q (q := 431) (by norm_num)
    Cited →
      (Nat.card W17.sha = 1 ∧ FormalConjectures.StrongBSD W17.toAffine) ∧
      (Nat.card W73.sha = 9 ∧ FormalConjectures.StrongBSD W73.toAffine) ∧
      (Nat.card W89.sha = 1 ∧ FormalConjectures.StrongBSD W89.toAffine) ∧
      (Nat.card W113.sha = 9 ∧ FormalConjectures.StrongBSD W113.toAffine) := by
  intro W17 h17 W73 h73 W89 h89 W113 h113 C
  have ht : (1 : ℤ) ^ 2 - 4 * 108 = -↑(431 : ℕ) := by norm_num
  have := twist_elliptic E17Q (q := 431) (t := ↑(1 : ℤ)) (n := ↑(108 : ℤ)) (by exact_mod_cast ht)
  have := twist_elliptic E73Q (q := 431) (t := ↑(1 : ℤ)) (n := ↑(108 : ℤ)) (by exact_mod_cast ht)
  have := twist_elliptic E89Q (q := 431) (t := ↑(1 : ℤ)) (n := ↑(108 : ℤ)) (by exact_mod_cast ht)
  have := twist_elliptic E113Q (q := 431) (t := ↑(1 : ℤ)) (n := ↑(108 : ℤ)) (by exact_mod_cast ht)
  obtain ⟨c17, c73, c89, c113⟩ := criterion_of_progression C (by decide) ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : amp17 (-(431 : ℕ) : ℤ) = -2 := by simpa using amplitude17_431
    exact transport (evaluated c17 h (by decide)) (by norm_num [W17]) (by decide)
  · have h : amp73 (-(431 : ℕ) : ℤ) = -6 := by simpa using amplitude73_431
    exact transport (evaluated c73 h (by decide)) (by norm_num [W73]) (by decide)
  · have h : amp89 (-(431 : ℕ) : ℤ) = 2 := by simpa using amplitude89_431
    exact transport (evaluated c89 h (by decide)) (by norm_num [W89]) (by decide)
  · have h : amp113 (-(431 : ℕ) : ℤ) = 6 := by simpa using amplitude113_431
    exact transport (evaluated c113 h (by decide)) (by norm_num [W113]) (by decide)

/-- Level 17, twist by −431. Here B = -1. -/
theorem example17_431 :
    let W := E17Q.quadraticTwistOf 1 108
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 431) (by norm_num)
    KatoBound → AdditiveTwistFormula →
      Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (17 : ZMod 431) := (ordinary_of_progression (q := 431) (by decide)).2.1
  have ht : (1 : ℤ) ^ 2 - 4 * 108 = -↑(431 : ℕ) := by norm_num
  have := twist_elliptic E17Q (q := 431) (t := ↑(1 : ℤ)) (n := ↑(108 : ℤ)) (by exact_mod_cast ht)
  have h := unit17 (by decide) (by decide) hi ht (ordinary17 (by decide) hi)
    (by norm_num [amplitude17_431])
  exact fun K Ad => transport (h K Ad) (by norm_num [W]) rfl

/-- Level 17, twist by −431. Here B = -1. -/
theorem example17_431_of_cited :
    let W := E17Q.quadraticTwistOf 1 108
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 431) (by norm_num)
    Cited → Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine :=
  fun C => (examples431 C).1

/-- Level 73, twist by −431. Here B = -3. -/
theorem example73_431_inputs :
    let W := E73Q.quadraticTwistOf 1 108
    let hW : W.IsElliptic := twist_elliptic E73Q (q := 431) (by norm_num)
    KatoBound → AdditiveTwistFormula → SupersingularFormula →
      Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (73 : ZMod 431) := (ordinary_of_progression (q := 431) (by decide)).2.2.1
  have ht : (1 : ℤ) ^ 2 - 4 * 108 = -↑(431 : ℕ) := by norm_num
  have := twist_elliptic E73Q (q := 431) (t := ↑(1 : ℤ)) (n := ↑(108 : ℤ)) (by exact_mod_cast ht)
  intro K Ad L
  have ha : amp73 (-(431 : ℕ) : ℤ) = -6 := by simpa using amplitude73_431
  have h := prime_half (p := 3) (nonvanishing73 (by decide) hi ht) base73
    (reduction73 (by decide) hi ht) ht rfl (by decide) (ordinary73 (by decide) (by decide) hi)
    (by rw [ha]; decide) (by decide) (by decide) (by decide) (by decide)
    K Ad (.inr ⟨base73.three, L⟩)
  exact transport h (by norm_num [W]) (by decide)

/-- Level 73, twist by −431. Here B = -3. -/
theorem example73_431 :
    let W := E73Q.quadraticTwistOf 1 108
    let hW : W.IsElliptic := twist_elliptic E73Q (q := 431) (by norm_num)
    Cited → Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine :=
  fun C => (examples431 C).2.1

/-- Level 89, twist by −431. Here B = 1. -/
theorem example89_431 :
    let W := E89Q.quadraticTwistOf 1 108
    let hW : W.IsElliptic := twist_elliptic E89Q (q := 431) (by norm_num)
    KatoBound → AdditiveTwistFormula →
      Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (89 : ZMod 431) := (ordinary_of_progression (q := 431) (by decide)).2.2.2.1
  have ht : (1 : ℤ) ^ 2 - 4 * 108 = -↑(431 : ℕ) := by norm_num
  have := twist_elliptic E89Q (q := 431) (t := ↑(1 : ℤ)) (n := ↑(108 : ℤ)) (by exact_mod_cast ht)
  have h := unit89 (by decide) (by decide) hi ht
    (by norm_num [amplitude89_431])
  exact fun K Ad => transport (h K Ad) (by norm_num [W]) rfl

/-- Level 89, twist by −431. Here B = 1. -/
theorem example89_431_of_cited :
    let W := E89Q.quadraticTwistOf 1 108
    let hW : W.IsElliptic := twist_elliptic E89Q (q := 431) (by norm_num)
    Cited → Nat.card W.sha = 1 ∧ FormalConjectures.StrongBSD W.toAffine :=
  fun C => (examples431 C).2.2.1

/-- Level 113, twist by −431. Here B = 3. -/
theorem example113_431_inputs :
    let W := E113Q.quadraticTwistOf 1 108
    let hW : W.IsElliptic := twist_elliptic E113Q (q := 431) (by norm_num)
    KatoBound → AdditiveTwistFormula → OrdinaryFormula →
      Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (113 : ZMod 431) := (ordinary_of_progression (q := 431) (by decide)).2.2.2.2.1
  have ht : (1 : ℤ) ^ 2 - 4 * 108 = -↑(431 : ℕ) := by norm_num
  have := twist_elliptic E113Q (q := 431) (t := ↑(1 : ℤ)) (n := ↑(108 : ℤ)) (by exact_mod_cast ht)
  intro K Ad L
  have ha : amp113 (-(431 : ℕ) : ℤ) = 6 := by simpa using amplitude113_431
  have h := prime_half (p := 3) (nonvanishing113 (by decide) hi ht) base113
    (reduction113 (by decide) hi ht) ht rfl (by decide) (ordinary113 (by decide) (by decide) hi)
    (by rw [ha]; decide) (by decide) (by decide) (by decide) (by decide)
    K Ad (.inl ⟨⟨base113.good 3 (by decide), by rw [base113.three]; decide⟩, L⟩)
  exact transport h (by norm_num [W]) (by decide)

/-- Level 113, twist by −431. Here B = 3. -/
theorem example113_431 :
    let W := E113Q.quadraticTwistOf 1 108
    let hW : W.IsElliptic := twist_elliptic E113Q (q := 431) (by norm_num)
    Cited → Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine :=
  fun C => (examples431 C).2.2.2

/-- Level 73, twist by −631. Here B = 5. -/
theorem example73_631_inputs :
    let W := E73Q.quadraticTwistOf 1 158
    let hW : W.IsElliptic := twist_elliptic E73Q (q := 631) (by norm_num)
    KatoBound → AdditiveTwistFormula → OrdinaryFormula →
      Nat.card W.sha = 25 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (73 : ZMod 631) := by
    simpa using (legendreSym.eq_neg_one_iff 631 (a := 73)).mp (by norm_num)
  have ht : (1 : ℤ) ^ 2 - 4 * 158 = -↑(631 : ℕ) := by norm_num
  have := twist_elliptic E73Q (q := 631) (t := ↑(1 : ℤ)) (n := ↑(158 : ℤ)) (by exact_mod_cast ht)
  intro K Ad L
  have ha : amp73 (-(631 : ℕ) : ℤ) = 10 := by simpa using amplitude73_631
  have h := prime_half (p := 5) (nonvanishing73 (by decide) hi ht) base73
    (reduction73 (by decide) hi ht) ht rfl (by decide) (ordinary73 (by decide) (by decide) hi)
    (by rw [ha]; decide) (by decide) (by decide) (by decide) (by decide)
    K Ad (.inl ⟨ordinary73_5, L⟩)
  exact transport h (by norm_num [W]) (by decide)

/-- Level 73, twist by −631. Here B = 5. -/
theorem example73_631 :
    let W := E73Q.quadraticTwistOf 1 158
    let hW : W.IsElliptic := twist_elliptic E73Q (q := 631) (by norm_num)
    Cited → Nat.card W.sha = 25 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (73 : ZMod 631) := by
    simpa using (legendreSym.eq_neg_one_iff 631 (a := 73)).mp (by norm_num)
  have ht : (1 : ℤ) ^ 2 - 4 * 158 = -↑(631 : ℕ) := by norm_num
  have := twist_elliptic E73Q (q := 631) (t := ↑(1 : ℤ)) (n := ↑(158 : ℤ)) (by exact_mod_cast ht)
  intro C
  have h := criterion73 C (by decide) (by decide) hi ht
  have ha : amp73 (-(631 : ℕ) : ℤ) = 10 := by simpa using amplitude73_631
  exact transport (evaluated h ha (by decide)) (by norm_num [W]) (by decide)

/-- Level 89, twist by −23. Here B = -3. -/
theorem example89_23_inputs :
    let W := E89Q.quadraticTwistOf 1 6
    let hW : W.IsElliptic := twist_elliptic E89Q (q := 23) (by norm_num)
    KatoBound → AdditiveTwistFormula → OrdinaryFormula →
      Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (89 : ZMod 23) := by
    simpa using (legendreSym.eq_neg_one_iff 23 (a := 89)).mp (by norm_num)
  have ht : (1 : ℤ) ^ 2 - 4 * 6 = -↑(23 : ℕ) := by norm_num
  have := twist_elliptic E89Q (q := 23) (t := ↑(1 : ℤ)) (n := ↑(6 : ℤ)) (by exact_mod_cast ht)
  intro K Ad L
  have ha : amp89 (-(23 : ℕ) : ℤ) = -6 := by simpa using amplitude89_23
  have h := prime_half (p := 3) (nonvanishing89 (by decide) hi ht) base89
    (reduction89 (by decide) hi ht) ht rfl (by decide) (ordinary89 (by decide) (by decide) hi)
    (by rw [ha]; decide) (by decide) (by decide) (by decide) (by decide)
    K Ad (.inl ⟨⟨base89.good 3 (by decide), by rw [base89.three]; decide⟩, L⟩)
  exact transport h (by norm_num [W]) (by decide)

/-- Level 89, twist by −23. Here B = -3. -/
theorem example89_23 :
    let W := E89Q.quadraticTwistOf 1 6
    let hW : W.IsElliptic := twist_elliptic E89Q (q := 23) (by norm_num)
    Cited → Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (89 : ZMod 23) := by
    simpa using (legendreSym.eq_neg_one_iff 23 (a := 89)).mp (by norm_num)
  have ht : (1 : ℤ) ^ 2 - 4 * 6 = -↑(23 : ℕ) := by norm_num
  have := twist_elliptic E89Q (q := 23) (t := ↑(1 : ℤ)) (n := ↑(6 : ℤ)) (by exact_mod_cast ht)
  intro C
  have h := criterion89 C (by decide) (by decide) hi ht
  have ha : amp89 (-(23 : ℕ) : ℤ) = -6 := by simpa using amplitude89_23
  exact transport (evaluated h ha (by decide)) (by norm_num [W]) (by decide)

/-- Level 113, twist by −59. Here B = -3. -/
theorem example113_59_inputs :
    let W := E113Q.quadraticTwistOf 1 15
    let hW : W.IsElliptic := twist_elliptic E113Q (q := 59) (by norm_num)
    KatoBound → AdditiveTwistFormula → OrdinaryFormula →
      Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (113 : ZMod 59) := by
    simpa using (legendreSym.eq_neg_one_iff 59 (a := 113)).mp (by norm_num)
  have ht : (1 : ℤ) ^ 2 - 4 * 15 = -↑(59 : ℕ) := by norm_num
  have := twist_elliptic E113Q (q := 59) (t := ↑(1 : ℤ)) (n := ↑(15 : ℤ)) (by exact_mod_cast ht)
  intro K Ad L
  have ha : amp113 (-(59 : ℕ) : ℤ) = -6 := by simpa using amplitude113_59
  have h := prime_half (p := 3) (nonvanishing113 (by decide) hi ht) base113
    (reduction113 (by decide) hi ht) ht rfl (by decide) (ordinary113 (by decide) (by decide) hi)
    (by rw [ha]; decide) (by decide) (by decide) (by decide) (by decide)
    K Ad (.inl ⟨⟨base113.good 3 (by decide), by rw [base113.three]; decide⟩, L⟩)
  exact transport h (by norm_num [W]) (by decide)

/-- Level 113, twist by −59. Here B = -3. -/
theorem example113_59 :
    let W := E113Q.quadraticTwistOf 1 15
    let hW : W.IsElliptic := twist_elliptic E113Q (q := 59) (by norm_num)
    Cited → Nat.card W.sha = 9 ∧ FormalConjectures.StrongBSD W.toAffine := by
  intro W hW
  have hi : ¬ IsSquare (113 : ZMod 59) := by
    simpa using (legendreSym.eq_neg_one_iff 59 (a := 113)).mp (by norm_num)
  have ht : (1 : ℤ) ^ 2 - 4 * 15 = -↑(59 : ℕ) := by norm_num
  have := twist_elliptic E113Q (q := 59) (t := ↑(1 : ℤ)) (n := ↑(15 : ℤ)) (by exact_mod_cast ht)
  intro C
  have h := criterion113 C (by decide) (by decide) hi ht
  have ha : amp113 (-(59 : ℕ) : ℤ) = -6 := by simpa using amplitude113_59
  exact transport (evaluated h ha (by decide)) (by norm_num [W]) (by decide)

end TauTrack.External
