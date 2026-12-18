/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.QuarticTest
import TauTrack.Corners.InertTwists.OddMatching

/-!
# Only odd rises from size four onward still require extension proofs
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

/-- The pair-to-triple step is automatic, including for arbitrary
maximizing pairs. This removes it from the odd peak test. -/
theorem ReadySource.odd_peaks_after_three (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    D.OddPeaks (m := m) hc σ h2 hρ ↔
      M₀ 2 = M₀ 1 ∧ M₀ (2*m-1) = m+1 ∧
      ∀ s : Finset P, 4 ≤ s.card → Even s.card → s.card < 2*m →
        M₀ s.card < M₀ (s.card+1) → MaxThrough T h2 hρ s →
        ∃ r ∉ s, MaxThrough T h2 hρ (insert r s) := by
  constructor
  · rintro ⟨flat,top,steps⟩
    exact ⟨flat,top,fun s hs => steps s (Finset.card_pos.mp (by omega))⟩
  rintro ⟨flat,top,steps⟩
  refine ⟨flat,top,fun s ne es hs jump ms => ?_⟩
  by_cases late : 4 ≤ s.card
  · exact steps s late es hs jump ms
  have pos := Finset.card_pos.mpr ne
  have two : s.card = 2 := by rw [Nat.even_iff] at es; omega
  simpa only [Finset.union_empty] using
    D.triple_exchange hc σ h2 hρ h hu ht hdv two ms ∅

/-- At trace depths zero, one and two the three peaks decide the
whole test on a given source. -/
theorem ReadySource.shallow_odd_peaks (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (shallow : m ≤ 2) :
    D.OddPeaks (m := m) hc σ h2 hρ ↔ M₀ 2 = M₀ 1 ∧ M₀ 3 = m+1 := by
  constructor
  · intro test
    exact ⟨test.1,le_antisymm (peak_ceiling T h2 hρ D.finite_excluded 3)
      (test.2.1.ge.trans (peak_mono T h2 hρ D.finite_excluded (by omega)))⟩
  rintro ⟨flat,top⟩
  apply (D.odd_peaks_iff hc σ h2 hρ h hu ht hdv).mpr
  refine ⟨?_,(D.negative_iff_pair_plateau hc σ h2 hρ h hu ht hdv).mpr flat⟩
  rw [(D.counts_of_third hc σ h2 hρ h hu ht hdv top).1]
  exact pow_dvd_pow _ (Nat.sub_le _ _)

/-- At any exact depth, a full quartic period with the initial
plateau gives the complete primewise chain. -/
theorem ReadySource.chain_of_quartic (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (cw : w.card = 3) {i : P} (hi : i ∈ w)
    (moving : ¬ normReturns T h2 w i (p^m)) (flat : M₀ 2 = M₀ 1) :
    ChainInput N q E W p m := by
  have count := (D.counts_of_quartic hc σ h2 hρ h hu ht hdv cw hi moving).1
  have lower : p^(2*m-1) ∣ X₀ := by rw [count]; exact pow_dvd_pow _ (Nat.sub_le _ _)
  have small := (D.negative_iff_pair_plateau hc σ h2 hρ h hu ht hdv).mpr flat
  exact (chain_iff_quadratic h h2).mpr (.mk D hc hu ht σ lower small)

end TauTrack.Corners.InertTwists
