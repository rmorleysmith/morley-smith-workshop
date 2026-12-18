/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird

import TauTrack.Corners.InertTwists.RunCount
import TauTrack.Corners.InertTwists.FifthReading

/-!
# The deformed norm at a repeated invariant exponent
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
local notation "J" => (fun (s : Finset P) => strictGroup σ s 1)
local notation "c₀" => invFactorExp p (strictGroup σ (∅ : Finset P) 1)
local notation "e₀" => (M₀ 2 - M₀ 1)
local notation "near" => D.Near (m := m) hc σ h2 hρ
local notation "H" => UpperH K W p m
local notation "ib" => (fun (s : Finset P) u => InteriorBound σ s u)

local notation "g₀" => (c₀ 2)
local notation "h₀" => (c₀ 4)
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))
local notation "R₀" => Nat.card (AddCommGroup.primaryComponent W.sha p)

/-- At the top of the run, both counts and the primewise criterion
follow from the same adjacent walk. -/
theorem ReadySource.run_complete (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) {j : ℕ} (same : g₀ ≤ c₀ (2*j))
    (top : M₀ (2*j+1) = m+1) :
    X₀ = p^(2*m) ∧ R₀ = p^(2*m) ∧ ChainInput N q E W p m := by
  have lower := D.run_lower hc σ h2 hρ h hu ht hdv flat same
  rw [← D.run_peak hc σ h2 hρ h hu ht hdv flat same,top,Nat.add_sub_cancel] at lower
  have short := (pow_dvd_pow p (Nat.sub_le (2*m) 1)).trans lower
  have sharp := (D.quadratic_sharp hc σ h2 hρ h hu ht hdv).1.mp short
  have rat := (D.quadratic_peaks hc σ h2 hρ h hu ht hdv short).2.2.2.2.mp flat
  have small := (D.negative_iff_pair_plateau hc σ h2 hρ h hu ht hdv).mpr flat
  exact ⟨sharp,rat,(chain_iff_quadratic h h2).mpr (.mk D hc hu ht σ short small)⟩

/-- When the fifth factor repeats the third, a single degree-six
coefficient with full period suffices at every exact trace depth. -/
theorem ReadySource.counts_of_sextic (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) (same : h₀ = g₀)
    {w : Finset P} (cw : w.card = 5) {i : P} (hi : i ∈ w)
    (moving : ¬ normReturns T h2 w i (p^m)) :
    X₀ = p^(2*m) ∧ R₀ = p^(2*m) ∧ ChainInput N q E W p m := by
  have full := (full_at T h2 hρ).mpr ((norm_period_primitive T h2 hρ hi).mp moving)
  exact D.run_complete hc σ h2 hρ h hu ht hdv flat (j := 2) same.ge
    (le_antisymm (peak_ceiling T h2 hρ D.finite_excluded 5)
      (full.ge.trans (le_peak T h2 hρ cw.le)))

end TauTrack.Corners.InertTwists
