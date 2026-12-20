/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDFamilies.Bridges
public import TauTrack.External.Headline

/-!
# Two family conclusions and the conclusion for an evaluated member

First compare the two statements on a common elliptic equation. Then transport
along the equation and amplitude equalities, allowing the two sides to supply
their own proofs of ellipticity.
-/

public section
noncomputable section
namespace BSDFamilies.Bridge

open TauTrack WeierstrassCurve
open BSDFamilies.FormalConjectures

section Common

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (b : ℕ)

/-- Both the existence clause and the assertion for every continuation are retained. -/
theorem central_iff :
    ((∃ F, Entire W F) ∧ ∀ F : ℂ → ℂ, Entire W F →
      (F 1).re / period W = (b : ℝ) ^ 2) ↔
    ((∃ F, LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ) ∧
      ∀ F : ℂ → ℂ, LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ →
        (F 1).re / W.minimalRealPeriod = (b : ℝ) ^ 2) := by
  simp only [entire_iff, period_eq]

/-- The same order and strong BSD statement on an evaluated twist. -/
theorem member_iff :
    (Nat.card (tateShafarevich W.toAffine) = b ∧ StrongBSD W.toAffine) ↔
    (Nat.card (BSDBridge.FormalConjectures.tateShafarevich W.toAffine) = b ∧
      BSDBridge.FormalConjectures.StrongBSD W.toAffine) := by
  rw [shaCard_eq_library, strongBSD_iff]

theorem unconditional_iff : Unconditional W b ↔ External.Unconditional W b := by
  have hodd : Odd (Nat.card (tateShafarevich W.toAffine)) ↔
      Odd (Nat.card (BSDBridge.FormalConjectures.tateShafarevich W.toAffine)) := by
    rw [shaCard_eq_library]
  have hstrong : (StrongBSD W.toAffine ↔ Nat.card (tateShafarevich W.toAffine) = b ^ 2) ↔
      (BSDBridge.FormalConjectures.StrongBSD W.toAffine ↔
        Nat.card (BSDBridge.FormalConjectures.tateShafarevich W.toAffine) = b ^ 2) := by
    rw [strongBSD_iff, shaCard_eq_library]
  constructor
  · intro h
    exact ⟨h.points, h.rank, (weakBSD_iff W).mp h.weak, (central_iff W b).mp h.central, h.odd,
      (shaFinite_iff_library W).mp h.finite, hodd.mp h.sha_odd, hstrong.mp h.strong_iff⟩
  · intro h
    exact ⟨h.points, h.rank, (weakBSD_iff W).mpr h.weak, (central_iff W b).mpr h.central, h.odd,
      (shaFinite_iff_library W).mpr h.finite, hodd.mpr h.sha_odd, hstrong.mpr h.strong_iff⟩

theorem underCited_iff (N : ℕ) : UnderCited N W b ↔ External.UnderCited N W b := by
  constructor
  · rintro ⟨hd, hp, hs, he⟩
    rw [shaCard_eq_library] at hd hp
    rw [strongBSD_iff, shaCard_eq_library] at hs
    exact ⟨hd, hp, hs, fun hn => (member_iff W (b ^ 2)).mp (he hn)⟩
  · rintro ⟨hd, hp, hs, he⟩
    rw [← shaCard_eq_library] at hd hp
    rw [← strongBSD_iff, ← shaCard_eq_library] at hs
    exact ⟨hd, hp, hs, fun hn => (member_iff W (b ^ 2)).mpr (he hn)⟩

end Common

section Transport

variable {W V : WeierstrassCurve ℚ} {hW : W.IsElliptic} {hV : V.IsElliptic}
  {b c : ℕ}

theorem of_unconditional (model : W = V) (half : b = c)
    (h : @External.Unconditional V hV c) : @Unconditional W hW b := by
  subst V
  subst c
  exact (unconditional_iff W b).mpr h

theorem of_underCited {N : ℕ} (model : W = V) (half : b = c)
    (h : @External.UnderCited N V hV c) : @UnderCited N W hW b := by
  subst V
  subst c
  exact (underCited_iff W b N).mpr h

theorem of_member (model : W = V)
    (h : Nat.card (BSDBridge.FormalConjectures.tateShafarevich V.toAffine) = b ∧
      BSDBridge.FormalConjectures.StrongBSD V.toAffine) :
    Nat.card (tateShafarevich W.toAffine) = b ∧ StrongBSD W.toAffine := by
  subst V
  exact (member_iff W b).mpr h

end Transport

end BSDFamilies.Bridge
