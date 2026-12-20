/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.OddBSD
public import TauTrack.GrossZagier.SiegelMetaplecticBSD

/-!
# Siegel–metaplectic matching and odd Selmer orders

Compare the conjecture of GrossZagier/SiegelMetaplecticBSD with the workshop's
strong BSD and the odd Selmer tests. A supplied datum has automorphic rank
zero in these families by weak BSD. The existence of a datum, including the
rank-zero tower witness, remains distinct from the arithmetic tests.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauTrack.BSDBridge
open TauTrack.GrossZagier.SiegelMetaplecticBSD

namespace TauTrack.Corners.InertTwists

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ}

/-- For every curve a datum gives the continuation needed by the strong BSD bridge. -/
theorem matches_iff_strong (d : SiegelMetaplecticBSDDatum W) :
    d.MatchesTateBSD ↔ FormalConjectures.StrongBSD W.toAffine :=
  d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.trans
    (strongBSD_iff_birchSwinnertonDyer_and_finite_sha W d.exists_isContinuationOn_univ).symm

/-- Separate the two quantifiers in the global conjecture. -/
theorem metaplectic_iff_realization_and_strong :
    SiegelMetaplecticTateEquivalenceConjecture ↔
      SiegelMetaplecticBSDRealizationConjecture ∧
      ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], FormalConjectures.StrongBSD E.toAffine := by
  constructor
  · intro h
    exact ⟨fun E _ ↦ ⟨(h E).choose⟩,
      fun E _ ↦ (matches_iff_strong _).mp (h E).choose_spec⟩
  · rintro ⟨hr, hs⟩ E _
    obtain ⟨d⟩ := hr E
    exact ⟨d, (matches_iff_strong d).mpr (hs E)⟩

theorem FamilyData.automorphic_rank (h : FamilyData W A) (d : SiegelMetaplecticBSDDatum W) :
    d.r_aut = 0 := by
  obtain ⟨F,hF⟩ := d.exists_isContinuationOn_univ
  have ho := analyticOrderAt_eq_finrank_of_weakBSD W ⟨F,hF⟩ h.weak hF (Set.mem_univ 1)
  rw [analyticOrderAt_congr (d.eventuallyEq_L_at_one hF (Set.mem_univ 1)),
    d.analyticOrderAt_eq, h.rank] at ho
  exact_mod_cast ho

theorem FamilyData.matches_iff_card (h : FamilyData W A) (d : SiegelMetaplecticBSDDatum W) :
    d.MatchesTateBSD ↔ Nat.card W.sha = predicted A :=
  (matches_iff_strong d).trans h.strong_iff_card

theorem FamilyData.matches_iff_selmer (h : FamilyData W A) (d : SiegelMetaplecticBSDDatum W) :
    d.MatchesTateBSD ↔ ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      selmerSize W (testOrder (predicted A) ℓ) = ℓ ^ (predicted A).factorization ℓ :=
  (matches_iff_strong d).trans h.strong_iff_selmer

theorem FamilyData.exists_matching_iff (h : FamilyData W A) :
    (∃ d : SiegelMetaplecticBSDDatum W, d.MatchesTateBSD) ↔
      Nonempty (SiegelMetaplecticBSDDatum W) ∧ Nat.card W.sha = predicted A := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨⟨d⟩, (h.matches_iff_card d).mp hd⟩
  · rintro ⟨⟨d⟩,hc⟩
    exact ⟨d, (h.matches_iff_card d).mpr hc⟩

end TauTrack.Corners.InertTwists
