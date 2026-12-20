/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDFamilies.Discriminants
import TauTrack.BSDFamilies.Inputs
import TauTrack.BSDFamilies.Results
import TauTrack.External.Headline

/-!
# Central values and a strong BSD criterion for four quadratic twist families

The vocabulary agrees with the independent Challenge. Each proof applies the
corresponding result of `TauTrack.External.Headline` after converting its inputs.
The three evaluated members require only their displayed hypotheses.
-/

public section
noncomputable section
namespace BSDFamilies

open Bridge

-- The four discriminant proofs are named explicitly to match the constants in
-- the Challenge types. See Discriminants.lean for their independent proofs.
set_option linter.auxLemma false

/-! ## Compared statements -/

/-- Primality for the twist by −7. -/
local instance headlinePrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Primality for the twist by −23. -/
local instance headlinePrime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- Primality for the twist by −139. -/
local instance headlinePrime139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩

variable {q : ℕ} [Fact q.Prime] {t n : ℤ}

/-- The twists of 17a1 by `−q`. -/
theorem unconditional17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (unconditional17._proof_1 ht)
    Unconditional (twist E17Q (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ)) / 2).natAbs := by
  exact of_unconditional (by rw [twist_eq, E17_eq]) (by rw [amp17_eq])
    (TauTrack.External.unconditional17 h4 hi ht)

/-- The twists of 73a1 by `−q`. -/
theorem unconditional73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (unconditional17._proof_1 ht)
    Unconditional (twist E73Q (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ)) / 2).natAbs := by
  exact of_unconditional (by rw [twist_eq, E73_eq]) (by rw [amp73_eq])
    (TauTrack.External.unconditional73 h4 hi ht)

/-- The twists of 89b1 by `−q`. -/
theorem unconditional89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (unconditional17._proof_1 ht)
    Unconditional (twist E89Q (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ)) / 2).natAbs := by
  exact of_unconditional (by rw [twist_eq, E89_eq]) (by rw [amp89_eq])
    (TauTrack.External.unconditional89 h4 hi ht)

/-- The twists of 113a1 by `−q`. -/
theorem unconditional113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (unconditional17._proof_1 ht)
    Unconditional (twist E113Q (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ)) / 2).natAbs := by
  exact of_unconditional (by rw [twist_eq, E113_eq]) (by rw [amp113_eq])
    (TauTrack.External.unconditional113 h4 hi ht)

/-- The twists of 17a1 by `−q` with `q ≥ 5` and 17a1 ordinary at `q`. -/
theorem cited17_of_ordinary (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3)
    (hi : ¬ IsSquare (17 : ZMod q)) (ht : t ^ 2 - 4 * n = -(q : ℤ)) (ho : OrdinaryAt E17Q q) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (unconditional17._proof_1 ht)
    UnderCited 17 (twist E17Q (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ)) / 2).natAbs := by
  exact of_underCited (by rw [twist_eq, E17_eq]) (by rw [amp17_eq])
    (TauTrack.External.cited17_of_ordinary (cited_iff.mp C) hq h4 hi ht
      ((ordinary_iff E17Q q).mp ho))

/-- The twists of 17a1 by `−q` with `q ≡ 7 (mod 8)`. -/
theorem cited17 (C : Cited) (h8 : q % 8 = 7) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (unconditional17._proof_1 ht)
    UnderCited 17 (twist E17Q (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ)) / 2).natAbs := by
  exact of_underCited (by rw [twist_eq, E17_eq]) (by rw [amp17_eq])
    (TauTrack.External.cited17 (cited_iff.mp C) h8 hi ht)

/-- The twists of 73a1 by `−q` with `q ≥ 5`. -/
theorem cited73 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (unconditional17._proof_1 ht)
    UnderCited 73 (twist E73Q (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ)) / 2).natAbs := by
  exact of_underCited (by rw [twist_eq, E73_eq]) (by rw [amp73_eq])
    (TauTrack.External.cited73 (cited_iff.mp C) hq h4 hi ht)

/-- The twists of 89b1 by `−q` with `q ≥ 5`. -/
theorem cited89 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (unconditional17._proof_1 ht)
    UnderCited 89 (twist E89Q (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ)) / 2).natAbs := by
  exact of_underCited (by rw [twist_eq, E89_eq]) (by rw [amp89_eq])
    (TauTrack.External.cited89 (cited_iff.mp C) hq h4 hi ht)

/-- The twists of 113a1 by `−q` with `q ≥ 5`. -/
theorem cited113 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (unconditional17._proof_1 ht)
    UnderCited 113 (twist E113Q (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ)) / 2).natAbs := by
  exact of_underCited (by rw [twist_eq, E113_eq]) (by rw [amp113_eq])
    (TauTrack.External.cited113 (cited_iff.mp C) hq h4 hi ht)

/-- The twist of 17a1 by `−7`, where `B = 1`. From `KatoBound` and `AdditiveTwistFormula`,
`#Ш = 1` and the strong Birch and Swinnerton-Dyer conjecture holds. -/
theorem member17_7 :
    let W := twist E17Q 1 2
    let _hW : W.IsElliptic := twist_elliptic E17Q (q := 7) member17_7._proof_1
    KatoBound → AdditiveTwistFormula →
      Nat.card (FormalConjectures.tateShafarevich W.toAffine) = 1 ∧
        FormalConjectures.StrongBSD W.toAffine := by
  intro W hW K Ad
  exact of_member (by unfold W; rw [twist_eq, E17_eq])
    (TauTrack.External.member17_7 (kato_iff.mp K) (additiveTwistFormula_iff.mp Ad))

/-- The twist of 89b1 by `−23`, where `B = 3` and 89b1 is ordinary at 3. From `KatoBound`,
`AdditiveTwistFormula` and `OrdinaryFormula`, `#Ш = 9` and the strong Birch and Swinnerton-Dyer
conjecture holds. -/
theorem member89_23 :
    let W := twist E89Q 1 6
    let _hW : W.IsElliptic := twist_elliptic E89Q (q := 23) member89_23._proof_1
    KatoBound → AdditiveTwistFormula → OrdinaryFormula →
      Nat.card (FormalConjectures.tateShafarevich W.toAffine) = 9 ∧
        FormalConjectures.StrongBSD W.toAffine := by
  intro W hW K Ad O
  exact of_member (by unfold W; rw [twist_eq, E89_eq])
    (TauTrack.External.member89_23 (kato_iff.mp K) (additiveTwistFormula_iff.mp Ad)
      (ordinaryFormula_iff.mp O))

/-- The twist of 17a1 by `−139`, where `B = 3` and 17a1 is supersingular at 3. From `KatoBound`,
`AdditiveTwistFormula` and `SupersingularFormula`, `#Ш = 9` and the strong Birch and
Swinnerton-Dyer conjecture holds. -/
theorem member17_139 :
    let W := twist E17Q 1 35
    let _hW : W.IsElliptic := twist_elliptic E17Q (q := 139) member17_139._proof_1
    KatoBound → AdditiveTwistFormula → SupersingularFormula →
      Nat.card (FormalConjectures.tateShafarevich W.toAffine) = 9 ∧
        FormalConjectures.StrongBSD W.toAffine := by
  intro W hW K Ad S
  exact of_member (by unfold W; rw [twist_eq, E17_eq])
    (TauTrack.External.member17_139 (kato_iff.mp K) (additiveTwistFormula_iff.mp Ad)
      (supersingularFormula_iff.mp S))

end BSDFamilies
