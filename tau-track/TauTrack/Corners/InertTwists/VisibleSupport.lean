/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrimitiveChildren

/-!
# Local tests for the quadratic count at arbitrary trace depth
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1

local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

/-- Three alternatives. The singleton can be taken from outside
the support. The last test uses a relaxed class of the positive sign. -/
def VisibleSupport (w : Finset P) : Prop :=
  (∃ i ∈ w, L i.1 (κ ∅) ≠ 0) ∨
  (∃ i ∈ w, ∃ r : P, L i.1 (κ {r}) ≠ 0) ∨
  ∃ x : UpperH K W p m, x ≠ 0 ∧ AwayAt w x ∧
    (∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x)

theorem invisible_of_children (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {w : Finset P} (children : ResidualChildren pts h2 hρ w b) :
    ¬ VisibleSupport pts h2 hρ w := by
  rintro (⟨i,hi,det⟩ | ⟨i,hi,r,det⟩ | ⟨x,nx,ax,fx⟩)
  · exact (children i det).1 hi
  · exact det (silent_singletons pts h2 hρ hB hv he children r i hi)
  exact nx (relaxed_zero pts h2 hρ hB he children ax fx)

/-- Any support of size two qualifies for the size hypothesis.
For larger supports, all preceding sizes must be bounded by the
singleton peak. No maximizing parent is part of the input. -/
theorem quadratic_of_visible (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {w : Finset P} (hw : ordExp p (κ w) = m+1)
    (early : w.card ≤ 2 ∨ (Even w.card ∧
      ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ M₀ 1))
    (vis : VisibleSupport pts h2 hρ w) :
    p^(m+1+2*m) ∣ Nat.card S := by
  obtain ⟨i,mi,d,ei⟩ := peak_singleton pts h2 hρ hB he
  by_contra short
  have lt := (shortfall_line pts h2 hρ hB hv he hz ez mi ei short).1
  have hc : 2 ≤ w.card := by
    by_contra! h
    have := mi w (by rw [Finset.card_singleton]; omega)
    omega
  have both : Even w.card ∧ ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ d+1 := by
    rcases early with le | ⟨ew,prior⟩
    · refine ⟨by rw [le_antisymm le hc]; decide, fun t ht => ?_⟩
      exact (mi t (by rw [Finset.card_singleton]; omega)).trans ei.le
    have eq := peak_eq pts h2 hρ mi
    rw [Finset.card_singleton,ei] at eq
    exact ⟨ew,fun t ht => (prior t ht).trans eq.le⟩
  exact invisible_of_children pts h2 hρ hB hv he
    (primitive_children pts h2 hρ hB hv he hz ez mi ei short both.1 hw both.2) vis

end TauTrack.Corners.InertTwists
