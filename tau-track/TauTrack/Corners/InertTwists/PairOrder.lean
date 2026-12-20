/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PairExchange

/-!
# The second peak measures the negative strict exponent globally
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

local notation "M₀" => peak (m := m) T h2 hρ
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

/-- The difference of the *global* peaks gives the exact annihilator
threshold for the negative strict group at every maximizing singleton. -/
theorem ReadySource.pair_exponent (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {i : P} (mi : MaxThrough T h2 hρ {i}) (d : ℕ) :
    (∀ x, StrictAt σ {i} (-1) x → p^d • x = 0) ↔ M₀ 2 - M₀ 1 ≤ d := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have lo := he.ge.trans (mi ∅ (by simp))
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ {i}) ≠ 0)
  have ei := peak_eq T h2 hρ mi
  rw [Finset.card_singleton,ek] at ei
  rw [strict_gain T h2 hρ D.finite_excluded hv (δ := 1) (.inr ⟨by simp,rfl⟩) ek mi ∅ d,
    Finset.union_empty]
  constructor
  · intro cap
    obtain ⟨r,hr,mr⟩ := D.pair_exchange hc σ h2 hρ h hu ht hdv mi ∅
    have pair := peak_eq T h2 hρ mr
    have hr' : r ∉ ({i} : Finset P) := hr
    rw [Finset.card_insert_of_notMem hr',Finset.card_singleton] at pair
    have le := cap r hr
    change M₀ 2 = _ at pair
    omega
  intro bound r _
  have le := le_peak T h2 hρ (show (insert r ({i} : Finset P)).card ≤ 2 from
    (Finset.card_insert_le _ _).trans (by simp))
  omega

/-- All even jumps are bounded by the very first one. -/
theorem ReadySource.even_gain (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (even : Even n) : M₀ n - M₀ (n-1) ≤ M₀ 2 - M₀ 1 := by
  obtain ⟨i,mi,-⟩ := peak_singleton T h2 hρ D.finite_excluded
    (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.1
  obtain ⟨r,-,le⟩ := D.even_exchange hc σ h2 hρ h hu ht hdv even mi ∅
  have bound := le_peak T h2 hρ (show (insert r ({i} : Finset P)).card ≤ 2 from
    (Finset.card_insert_le _ _).trans (by simp))
  omega

end TauTrack.Corners.InertTwists
