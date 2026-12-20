/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.MetaplecticTwists

/-!
# Strong BSD from the rank statement, finiteness of `Ш` and the leading term

The strong Birch–Swinnerton-Dyer statement of `google-deepmind/formal-conjectures`
(`BSDBridge/Statements.lean`) has three clauses beyond the continuation of the `L`-series: the
order of vanishing at `s = 1`, finiteness of the Tate–Shafarevich group, and the value of the
leading coefficient. This module separates the third clause from the first two.

For an elliptic curve `E / ℚ` the two hypotheses are

* `FormalConjectures.WeakBSD E.toAffine`, the order clause, and
* `Finite (FormalConjectures.tateShafarevich E.toAffine)`, the finiteness clause.

Given both, each of the following is equivalent to the single identity `LeadingTerm E`:
`FormalConjectures.StrongBSD E.toAffine`, Tau Ceti's `E.BirchSwinnertonDyer` (for a curve whose
`L`-series has an entire continuation) and the predicate `MatchesTateBSD` of
`GrossZagier/SiegelMetaplecticBSD.lean`. No theorem here asserts either hypothesis for a general
curve; `clauses_curve11a1` records that all three clauses hold for `11a1`.

## Main results

* `strongBSD_iff_leadingTerm`: `StrongBSD ↔ LeadingTerm`.
* `birchSwinnertonDyer_iff_leadingTerm`: Tau Ceti's statement `↔ LeadingTerm`.
* `birchSwinnertonDyerConjecture_iff_leadingTerm`: under `ContinuationStatement`,
  `RankStatement` and `ShaFinitenessStatement`, `TauCeti.BirchSwinnertonDyerConjecture` is the
  leading-term clause for every curve.
* `r_aut_eq_finrank`: the automorphic rank of a datum is the Mordell–Weil rank.
* `matchesTateBSD_iff_Q_aut`: `MatchesTateBSD ↔ Q_aut = bsdQuotient`.
* `tateEquivalence_iff_Q_aut`: under `RankStatement` and `ShaFinitenessStatement`, the conjecture
  `SiegelMetaplecticTateEquivalenceConjecture` is the existence, for every curve, of a datum whose
  leading invariant is the Birch–Swinnerton-Dyer quotient.
* `familyData_sha` and `familyData_leadingTerm_iff`: in the inert twist families of
  `Corners/InertTwists/OddBSD.lean`, finiteness gives a group `Ш` of odd order, and the leading
  term identity is the equation `#Ш = (A / 2)²`.
-/

noncomputable section

open WeierstrassCurve TauCeti TauTrack.BSDBridge
open TauTrack.GrossZagier.SiegelMetaplecticBSD
open TauTrack.Corners.InertTwists TauCeti.WorkedExamples

namespace TauTrack.BSDReduction

/-- **The rank statement over `ℚ`**: `FormalConjectures.WeakBSD` for every elliptic curve. -/
def RankStatement : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], FormalConjectures.WeakBSD E.toAffine

/-- **Finiteness of `Ш` over `ℚ`** for the Tate–Shafarevich group of `formal-conjectures`. -/
def ShaFinitenessStatement : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    Finite (FormalConjectures.tateShafarevich E.toAffine)

/-- **Entire continuation over `ℚ`**: the `L`-series of every elliptic curve has an analytic
continuation to `ℂ`. Every `SiegelMetaplecticBSDDatum` supplies one for its curve
(`SiegelMetaplecticBSDDatum.exists_isContinuationOn_univ`). -/
def ContinuationStatement : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ F₀, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F₀ Set.univ

/-- **The leading-term clause**: a meromorphic continuation of the `L`-series of `E` has trailing
coefficient at `s = 1` equal to the Birch–Swinnerton-Dyer quotient of `formal-conjectures`. -/
def LeadingTerm (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  ∃ L : ℂ → ℂ, FormalConjectures.HasMeromorphicContinuation E L ∧
    meromorphicTrailingCoeffAt L 1 = FormalConjectures.bsdQuotient E.toAffine

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- The leading-term clause does not depend on the continuation. -/
theorem LeadingTerm.trailingCoeff_eq (h : LeadingTerm E) {L : ℂ → ℂ}
    (hL : FormalConjectures.HasMeromorphicContinuation E L) :
    meromorphicTrailingCoeffAt L 1 = FormalConjectures.bsdQuotient E.toAffine := by
  obtain ⟨L', hL', ht⟩ := h
  rw [meromorphicTrailingCoeffAt_congr_nhdsNE (hL.unique hL' 1), ht]

/-- Finiteness of the Tate–Shafarevich group of `formal-conjectures` is finiteness of Tau Ceti's
`E.sha`, through the canonical isomorphism `tateShafarevichEquivSha`. -/
theorem finite_sha (hf : Finite (FormalConjectures.tateShafarevich E.toAffine)) :
    Finite E.sha :=
  (finite_tateShafarevich_iff_finite_sha E).mp hf

/-- **Strong BSD is the leading term.** Given the order clause and the finiteness clause for `E`,
`FormalConjectures.StrongBSD E.toAffine` is equivalent to `LeadingTerm E`. -/
theorem strongBSD_iff_leadingTerm (hw : FormalConjectures.WeakBSD E.toAffine)
    (hf : Finite (FormalConjectures.tateShafarevich E.toAffine)) :
    FormalConjectures.StrongBSD E.toAffine ↔ LeadingTerm E := by
  constructor
  · rintro ⟨L, hL, -, -, ht⟩
    exact ⟨L, hL, ht⟩
  · rintro ⟨L, hL, ht⟩
    obtain ⟨L', hL', ho⟩ := hw
    exact ⟨L, hL, (meromorphicOrderAt_congr (hL.unique hL' 1)).trans ho, hf, ht⟩

/-- **Tau Ceti's statement is the leading term.** For a curve whose `L`-series has an entire
continuation, and given the order and finiteness clauses, `E.BirchSwinnertonDyer` is equivalent
to `LeadingTerm E`. -/
theorem birchSwinnertonDyer_iff_leadingTerm
    (hcont : ∃ F₀, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F₀ Set.univ)
    (hw : FormalConjectures.WeakBSD E.toAffine)
    (hf : Finite (FormalConjectures.tateShafarevich E.toAffine)) :
    E.BirchSwinnertonDyer ↔ LeadingTerm E := by
  have hs : Finite E.sha := finite_sha hf
  rw [← strongBSD_iff_leadingTerm hw hf,
    strongBSD_iff_birchSwinnertonDyer_and_finite_sha E hcont]
  exact ⟨fun h ↦ ⟨h, hs⟩, fun h ↦ h.1⟩

/-- Under the order clause, the automorphic rank of a datum is the Mordell–Weil rank. -/
theorem r_aut_eq_finrank (d : SiegelMetaplecticBSDDatum E)
    (hw : FormalConjectures.WeakBSD E.toAffine) :
    d.r_aut = Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨F, hF⟩ := d.exists_isContinuationOn_univ
  have ho := analyticOrderAt_eq_finrank_of_weakBSD E ⟨F, hF⟩ hw hF (Set.mem_univ 1)
  rw [analyticOrderAt_congr (d.eventuallyEq_L_at_one hF (Set.mem_univ 1)),
    d.analyticOrderAt_eq] at ho
  exact Nat.cast_injective ho

/-- **Matching Tate's invariants is one identity.** Given the order and finiteness clauses, a
datum matches Tate's invariants exactly when its leading invariant is the Birch–Swinnerton-Dyer
quotient. -/
theorem matchesTateBSD_iff_Q_aut (d : SiegelMetaplecticBSDDatum E)
    (hw : FormalConjectures.WeakBSD E.toAffine)
    (hf : Finite (FormalConjectures.tateShafarevich E.toAffine)) :
    d.MatchesTateBSD ↔ d.Q_aut = FormalConjectures.bsdQuotient E.toAffine := by
  have hs : Finite E.sha := finite_sha hf
  rw [bsdQuotient_eq E]
  exact ⟨fun ⟨_, _, hQ⟩ ↦ hQ, fun hQ ↦ ⟨r_aut_eq_finrank d hw, hs, hQ⟩⟩

/-- Given the order and finiteness clauses, a datum matches Tate's invariants exactly when the
leading-term clause holds. -/
theorem matchesTateBSD_iff_leadingTerm (d : SiegelMetaplecticBSDDatum E)
    (hw : FormalConjectures.WeakBSD E.toAffine)
    (hf : Finite (FormalConjectures.tateShafarevich E.toAffine)) :
    d.MatchesTateBSD ↔ LeadingTerm E :=
  (matches_iff_strong d).trans (strongBSD_iff_leadingTerm hw hf)

/-- **The strong statement for every curve.** Under the rank statement and finiteness of `Ш`,
strong BSD for every elliptic curve over `ℚ` is the leading-term clause for every curve. -/
theorem strongBSD_forall_iff_leadingTerm (hR : RankStatement) (hS : ShaFinitenessStatement) :
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], FormalConjectures.StrongBSD E.toAffine) ↔
      ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], LeadingTerm E :=
  ⟨fun h E _ ↦ (strongBSD_iff_leadingTerm (hR E) (hS E)).mp (h E),
    fun h E _ ↦ (strongBSD_iff_leadingTerm (hR E) (hS E)).mpr (h E)⟩

/-- **Tau Ceti's conjecture for every curve.** Under entire continuation, the rank statement and
finiteness of `Ш`, `TauCeti.BirchSwinnertonDyerConjecture` is the leading-term clause for every
elliptic curve over `ℚ`. -/
theorem birchSwinnertonDyerConjecture_iff_leadingTerm (hC : ContinuationStatement)
    (hR : RankStatement) (hS : ShaFinitenessStatement) :
    TauCeti.BirchSwinnertonDyerConjecture ↔
      ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], LeadingTerm E :=
  ⟨fun h E _ ↦ (birchSwinnertonDyer_iff_leadingTerm (hC E) (hR E) (hS E)).mp (h E),
    fun h E _ ↦ (birchSwinnertonDyer_iff_leadingTerm (hC E) (hR E) (hS E)).mpr (h E)⟩

/-- **The conjecture is the leading term.** Under the rank statement and finiteness of `Ш`,
`SiegelMetaplecticTateEquivalenceConjecture` holds exactly when every elliptic curve over `ℚ`
has a datum whose leading invariant is the Birch–Swinnerton-Dyer quotient. -/
theorem tateEquivalence_iff_Q_aut (hR : RankStatement) (hS : ShaFinitenessStatement) :
    SiegelMetaplecticTateEquivalenceConjecture ↔
      ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ d : SiegelMetaplecticBSDDatum E,
        d.Q_aut = FormalConjectures.bsdQuotient E.toAffine := by
  constructor
  · intro h E _
    obtain ⟨d, hd⟩ := h E
    exact ⟨d, (matchesTateBSD_iff_Q_aut d (hR E) (hS E)).mp hd⟩
  · intro h E _
    obtain ⟨d, hd⟩ := h E
    exact ⟨d, (matchesTateBSD_iff_Q_aut d (hR E) (hS E)).mpr hd⟩

/-- **The three clauses hold for `11a1`**: the order clause, the finiteness clause and the
leading-term clause, each without hypotheses. -/
theorem clauses_curve11a1 :
    FormalConjectures.WeakBSD (curve11a2.baseChange ℚ).toAffine ∧
      Finite (FormalConjectures.tateShafarevich (curve11a2.baseChange ℚ).toAffine) ∧
      LeadingTerm (curve11a2.baseChange ℚ) :=
  ⟨weakBSD_curve11a1, finite_tateShafarevich_curve11a1,
    (strongBSD_iff_leadingTerm weakBSD_curve11a1 finite_tateShafarevich_curve11a1).mp
      strongBSD_curve11a1⟩

section Families

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ}

/-- **The inert twist families under finiteness.** For a twist carrying `FamilyData`, finiteness
of the Tate–Shafarevich group gives a finite group `W.sha` of odd order, and strong BSD is the
equation `#Ш = (A / 2)²`. -/
theorem familyData_sha (h : FamilyData W A)
    (hf : Finite (FormalConjectures.tateShafarevich W.toAffine)) :
    Finite W.sha ∧ Odd (Nat.card W.sha) ∧
      (FormalConjectures.StrongBSD W.toAffine ↔ Nat.card W.sha = predicted A) :=
  ⟨finite_sha hf, h.odd_of_finite (finite_sha hf), h.strong_iff_card⟩

/-- In the inert twist families the order clause is a theorem, so under finiteness the
leading-term clause is the equation `#Ш = (A / 2)²`. -/
theorem familyData_leadingTerm_iff (h : FamilyData W A)
    (hf : Finite (FormalConjectures.tateShafarevich W.toAffine)) :
    LeadingTerm W ↔ Nat.card W.sha = predicted A :=
  (strongBSD_iff_leadingTerm h.weak hf).symm.trans h.strong_iff_card

end Families

end TauTrack.BSDReduction
