/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrimaryCriterion

/-!
# One element of maximal order gives the full paired count
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

/-- The primary layer either drops in exponent or attains the full
paired count. No negative bound or supplied derivative is needed. -/
theorem ReadySource.primary_alternative (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (hm : 0 < m) :
    (selmerSize W (p^m) = p^(2*m) ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = p^(2*m) ∧
      PairedLayer p (AddCommGroup.primaryComponent W.sha p)) ∨
    ((∀ i : P, ordExp p (κ {i}) ≤ m) ∧
      ∀ x : AddCommGroup.primaryComponent W.sha p, p^(m-1) • x = 0) := by
  by_cases hs : ∀ i : P, ordExp p (κ {i}) ≤ m
  · refine .inr ⟨hs,(D.primary_criterion hc σ h2 hρ h hu ht hdv (m-1)).mp ?_⟩
    rwa [Nat.sub_add_cancel hm]
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  have hf : ordExp p (κ {i}) = m+1 :=
    le_antisymm (ordExp_le_zmod (N := m+1) _) hi
  exact .inl ((D.singleton_of_exact hc σ h2 hρ hu ht hdv i
    ((full_at T h2 hρ).mp hf)).exact_primary h h2)

include hc σ h2 in
/-- A single rational primary element surviving multiplication by
p^(m-1) suffices. -/
theorem ReadySource.exact_of_order (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (hm : 0 < m) {x : AddCommGroup.primaryComponent W.sha p} (hx : p^(m-1) • x ≠ 0) :
    (selmerSize W (p^m) = p^(2*m) ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = p^(2*m) ∧
      PairedLayer p (AddCommGroup.primaryComponent W.sha p)) := by
  exact (D.primary_alternative hc σ h2 (h.image p h2) h hu ht hdv hm).resolve_right
    (fun z => hx (z.2 x))

end TauTrack.Corners.InertTwists
