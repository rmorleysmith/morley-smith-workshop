/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.Examples
public import TauTrack.BSDBridge.ShaBridge

/-!
# The order of Ш in four families of quadratic twists: the statements in one place

Let `E` be one of the curves 17a1, 73a1, 89b1, 113a1, of prime conductor `N`. Let `q ≡ 3 (mod 4)`
be a prime such that `N` is not a square modulo `q`, and let `W` be the quadratic twist of `E`
by `−q`, in the model `E.quadraticTwistOf t n` with `t² − 4n = −q`. Let `A` be the amplitude
`amp17 (−q)`, `amp73 (−q)`, `amp89 (−q)` or `amp113 (−q)` of the workshop, an integer defined by
counting representations of `q` by ternary quadratic forms of level `N`, and let `B = |A / 2|`.

Throughout, Ш is `FormalConjectures.tateShafarevich W.toAffine`, the group that appears in
`FormalConjectures.StrongBSD`. These two definitions restate those of
`google-deepmind/formal-conjectures`; the folder `upstream-check` at the root of `tau-track`
compiles upstream's file and proves them equal to upstream's.

## With no hypotheses

`Unconditional W B` holds for every member of the four families:
`unconditional17`, `unconditional73`, `unconditional89`, `unconditional113`.

## With statements from the literature as hypotheses

`UnderCited N W B` holds for every member with `q ≥ 5`, and at level 17 with `q ≡ 7 (mod 8)` or
with 17a1 ordinary at `q`, when the four statements of `Cited` are assumed:
`cited17`, `cited17_of_ordinary`, `cited73`, `cited89`, `cited113`. The four statements are
propositions defined in `Sources.lean`. They are hypotheses of these theorems and not axioms.

| Proposition | Source |
|---|---|
| `KatoBound` | Kato; in the form of Theorem 8.1 of Stein–Wuthrich, Math. Comp. 82 (2013) |
| `OrdinaryFormula` | Skinner–Urban, Invent. Math. 195 (2014), Theorem 2 (a) |
| `SupersingularFormula` | Burungale–Skinner–Tian–Wan, arXiv:2409.01350v2, Corollary 10.2, a preprint |
| `AdditiveTwistFormula` | Banwait–Huang, arXiv:2601.16044v3, Proposition 2.9, a preprint |

`UnderCited` determines the order of Ш when `N ∤ B`. When `N ∣ B` it determines the order up
to a power of `N`, and no statement in `Cited` gives the exponent of `N`.

## Members with evaluated amplitudes

`member17_7`, `member89_23` and `member17_139` are three of the ten members of `Examples.lean`,
each with the statements it uses and no others.
-/

@[expose] public section

open WeierstrassCurve
open TauTrack.Corners.InertTwists TauTrack.BSDBridge
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

namespace TauTrack.External

open TauTrack.Corners.ShaAmplitude.Level17 TauTrack.Corners.ShaAmplitude.Level73
open TauTrack.Corners.ShaAmplitude.Level89 TauTrack.Corners.ShaAmplitude.Level113

local instance headlineLevel73 : Fact (Nat.Prime 73) := ⟨prime_73⟩
local instance headlinePrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance headlinePrime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance headlinePrime139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩

/-! ## The two statements -/

/-- What is proved about a twist `W` with `B = |A / 2|`, with no hypotheses. -/
structure Unconditional (W : WeierstrassCurve ℚ) [W.IsElliptic] (B : ℕ) : Prop where
  /-- `W(ℚ)` has exactly two points. -/
  points : Nat.card W.toAffine.Point = 2
  /-- The rank of `W(ℚ)` is zero. -/
  rank : Module.finrank ℤ W.toAffine.Point = 0
  /-- The weak Birch and Swinnerton-Dyer conjecture for `W`. -/
  weak : FormalConjectures.WeakBSD W.toAffine
  /-- `L(W, 1) / Ω_W = B²`: the L-series of `W` has an entire continuation, and for every entire
  continuation `F` the real part of `F 1`, divided by the real period of the minimal model, is
  `B²`. -/
  central : (∃ F, LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ) ∧
    ∀ F : ℂ → ℂ, LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ →
      (F 1).re / W.minimalRealPeriod = (B : ℝ) ^ 2
  /-- `B` is odd. -/
  odd : Odd B
  /-- Ш is finite. -/
  finite : Finite (FormalConjectures.tateShafarevich W.toAffine)
  /-- The order of Ш is odd. -/
  sha_odd : Odd (Nat.card (FormalConjectures.tateShafarevich W.toAffine))
  /-- The strong Birch and Swinnerton-Dyer conjecture for `W` holds exactly when `#Ш = B²`. -/
  strong_iff : FormalConjectures.StrongBSD W.toAffine ↔
    Nat.card (FormalConjectures.tateShafarevich W.toAffine) = B ^ 2

/-- What the statements of `Cited` add, for a twist `W` of a curve of conductor `N`. -/
structure UnderCited (N : ℕ) (W : WeierstrassCurve ℚ) [W.IsElliptic] (B : ℕ) : Prop where
  /-- `#Ш` divides `B²`. -/
  dvd : Nat.card (FormalConjectures.tateShafarevich W.toAffine) ∣ B ^ 2
  /-- The quotient `B² / #Ш` is a power of `N`. -/
  level_power : ∃ δ : ℕ, B ^ 2 = Nat.card (FormalConjectures.tateShafarevich W.toAffine) * N ^ δ
  /-- The strong Birch and Swinnerton-Dyer conjecture for `W` holds exactly when
  `v_N(#Ш) = 2 v_N(B)`. -/
  strong_iff : FormalConjectures.StrongBSD W.toAffine ↔
    (Nat.card (FormalConjectures.tateShafarevich W.toAffine)).factorization N =
      2 * B.factorization N
  /-- If `N ∤ B` then `#Ш = B²` and the strong Birch and Swinnerton-Dyer conjecture holds for
  `W`. -/
  order : ¬ N ∣ B → Nat.card (FormalConjectures.tateShafarevich W.toAffine) = B ^ 2 ∧
    FormalConjectures.StrongBSD W.toAffine

section Core

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}

/-- `Unconditional` from the workshop's `TraceResult`. -/
theorem unconditional_of_trace (H : TraceResult N q E W A) :
    Unconditional W (A / 2).natAbs := by
  have D := H.toFamilyData
  have hc := natCard_tateShafarevich_eq_natCard_sha W
  refine ⟨D.points, D.rank, D.weak, ⟨H.entire, fun F hF => ?_⟩, ?_,
    (finite_tateShafarevich_iff_finite_sha W).mpr H.finite, ?_, ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    exact H.value hF
  · have := D.mod_four
    rw [Nat.odd_iff]
    omega
  · rw [hc]
    exact H.odd_of_finite H.finite
  · rw [hc]
    exact D.strong_iff_card

omit [Fact N.Prime] [NeZero N] in
/-- `UnderCited` from `Conclusions`. -/
theorem underCited_of_conclusions (C : Conclusions N W A) : UnderCited N W (A / 2).natAbs := by
  have hc := natCard_tateShafarevich_eq_natCard_sha W
  obtain ⟨h₁, h₂, h₃, h₄⟩ := C
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc]
    exact h₁
  · rw [hc]
    exact h₂
  · rw [hc]
    exact h₃
  · rw [hc]
    exact h₄

end Core

variable {q : ℕ} [Fact q.Prime] {t n : ℤ}

/-! ## With no hypotheses -/

/-- The twists of 17a1 by `−q`. -/
theorem unconditional17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Unconditional (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ)) / 2).natAbs := by
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact unconditional_of_trace (nonvanishing17 h4 hi ht)

/-- The twists of 73a1 by `−q`. -/
theorem unconditional73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Unconditional (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ)) / 2).natAbs := by
  have := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact unconditional_of_trace (nonvanishing73 h4 hi ht)

/-- The twists of 89b1 by `−q`. -/
theorem unconditional89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Unconditional (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ)) / 2).natAbs := by
  have := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact unconditional_of_trace (nonvanishing89 h4 hi ht)

/-- The twists of 113a1 by `−q`. -/
theorem unconditional113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Unconditional (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ)) / 2).natAbs := by
  have := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact unconditional_of_trace (nonvanishing113 h4 hi ht)

/-! ## With the cited statements as hypotheses -/

/-- The twists of 17a1 by `−q` with `q ≥ 5` and 17a1 ordinary at `q`. -/
theorem cited17_of_ordinary (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3)
    (hi : ¬ IsSquare (17 : ZMod q)) (ht : t ^ 2 - 4 * n = -(q : ℤ)) (ho : OrdinaryAt E17Q q) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 17 (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ)) / 2).natAbs := by
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact underCited_of_conclusions (criterion17_of_ordinary C hq h4 hi ht ho)

/-- The twists of 17a1 by `−q` with `q ≡ 7 (mod 8)`. -/
theorem cited17 (C : Cited) (h8 : q % 8 = 7) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 17 (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ)) / 2).natAbs := by
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact underCited_of_conclusions (criterion17 C h8 hi ht)

/-- The twists of 73a1 by `−q` with `q ≥ 5`. -/
theorem cited73 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 73 (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ)) / 2).natAbs := by
  have := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact underCited_of_conclusions (criterion73 C hq h4 hi ht)

/-- The twists of 89b1 by `−q` with `q ≥ 5`. -/
theorem cited89 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 89 (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ)) / 2).natAbs := by
  have := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact underCited_of_conclusions (criterion89 C hq h4 hi ht)

/-- The twists of 113a1 by `−q` with `q ≥ 5`. -/
theorem cited113 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 113 (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ)) / 2).natAbs := by
  have := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact underCited_of_conclusions (criterion113 C hq h4 hi ht)

/-! ## Members with evaluated amplitudes -/

/-- The twist of 17a1 by `−7`, where `B = 1`: from `KatoBound` and `AdditiveTwistFormula`,
`#Ш = 1` and the strong Birch and Swinnerton-Dyer conjecture holds. -/
theorem member17_7 :
    let W := E17Q.quadraticTwistOf 1 2
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 7) (by norm_num)
    KatoBound → AdditiveTwistFormula →
      Nat.card (FormalConjectures.tateShafarevich W.toAffine) = 1 ∧
        FormalConjectures.StrongBSD W.toAffine := by
  intro W hW K Ad
  have h := example17_7 K Ad
  exact ⟨(natCard_tateShafarevich_eq_natCard_sha W).trans h.1, h.2⟩

/-- The twist of 89b1 by `−23`, where `B = 3` and 89b1 is ordinary at 3: from `KatoBound`,
`AdditiveTwistFormula` and `OrdinaryFormula`, `#Ш = 9` and the strong Birch and Swinnerton-Dyer
conjecture holds. -/
theorem member89_23 :
    let W := E89Q.quadraticTwistOf 1 6
    let hW : W.IsElliptic := twist_elliptic E89Q (q := 23) (by norm_num)
    KatoBound → AdditiveTwistFormula → OrdinaryFormula →
      Nat.card (FormalConjectures.tateShafarevich W.toAffine) = 9 ∧
        FormalConjectures.StrongBSD W.toAffine := by
  intro W hW K Ad O
  have h := example89_23_inputs K Ad O
  exact ⟨(natCard_tateShafarevich_eq_natCard_sha W).trans h.1, h.2⟩

/-- The twist of 17a1 by `−139`, where `B = 3` and 17a1 is supersingular at 3: from `KatoBound`,
`AdditiveTwistFormula` and `SupersingularFormula`, `#Ш = 9` and the strong Birch and
Swinnerton-Dyer conjecture holds. -/
theorem member17_139 :
    let W := E17Q.quadraticTwistOf 1 35
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 139) (by norm_num)
    KatoBound → AdditiveTwistFormula → SupersingularFormula →
      Nat.card (FormalConjectures.tateShafarevich W.toAffine) = 9 ∧
        FormalConjectures.StrongBSD W.toAffine := by
  intro W hW K Ad S
  have h := example17_139_inputs K Ad S
  exact ⟨(natCard_tateShafarevich_eq_natCard_sha W).trans h.1, h.2⟩

end TauTrack.External
