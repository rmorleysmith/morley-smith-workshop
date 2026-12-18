/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.BeyondTriples

/-!
# The remaining odd conditions in terms of individual invariant factors
-/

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

local notation "M₀" => peak (m := m) T h2 hρ
local notation "L" => locAtPow W p (m+1)

attribute [local instance] strict_finite
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "c₀" => invFactorExp p G₀
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

/-- In the first plateau case the only numerical comparison needed
for each later odd rise is the upper bound by the next unused factor.
At sizes one and three the corresponding equalities already hold. -/
theorem ReadySource.odd_factor_test (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    D.OddPeaks (m := m) hc σ h2 hρ ↔
      M₀ 2 = M₀ 1 ∧ M₀ (2*m-1) = m+1 ∧
      ∀ j : ℕ, 2 ≤ j → j < m → M₀ (2*j+1) ≤ M₀ (2*j) + c₀ (2*j) := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hB := D.finite_excluded
  constructor
  · intro test
    have lower := ((D.odd_peaks_iff hc σ h2 hρ h hu ht hdv).mp test).1
    have univ := (D.quadratic_peaks hc σ h2 hρ h hu ht hdv lower).2.2.1.mpr test.1 m
    refine ⟨test.1,test.2.1,fun j _ hj => ?_⟩
    have hd := (universal_iff_defect T h2 hρ hB hv he m).mp univ j hj
    exact (peak_mono T h2 hρ hB (Nat.le_succ _)).trans (Nat.sub_eq_zero_iff_le.mp hd)
  rintro ⟨flat,top,le⟩
  apply (D.odd_peaks_after_three hc σ h2 hρ h hu ht hdv).mpr
  refine ⟨flat,top,fun s hs es hm _ ms => ?_⟩
  obtain ⟨j,cj⟩ := es
  rw [← two_mul] at cj
  have cap : M₀ (s.card+1) ≤ M₀ s.card + c₀ s.card := by
    rw [cj]
    exact le j (by omega) (by omega)
  have pos : 0 < ordExp p (κ s) := he.ge.trans (ms ∅ (by simp))
  obtain ⟨lo,⟨r,hr,er⟩,-⟩ := extension_peak T h2 hρ hB hv
    (δ := -1) (.inl ⟨by rw [cj]; exact even_two_mul j,rfl⟩) ms pos ∅
  rw [neg_neg] at lo er
  rw [Finset.union_empty] at hr
  refine ⟨r,hr,fun u hu' => ?_⟩
  have high := (le_peak T h2 hρ (hu'.trans (Finset.card_insert_le _ _))).trans cap
  rw [peak_eq T h2 hρ ms] at high
  exact high.trans ((Nat.add_le_add_left lo _).trans er.ge)

end TauTrack.Corners.InertTwists
