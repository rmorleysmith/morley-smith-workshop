/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.TripleCount
import TauTrack.Corners.InertTwists.NormFamily
import TauTrack.Corners.InertTwists.PeriodSplit

/-!
# A full quartic period determines both primary counts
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

local notation "J" => (fun (s : Finset P) => strictGroup σ s 1)
local notation "C" => (fun (d : ℕ) => ZMod (p^d) × ZMod (p^d))
local notation "d₁" => (M₀ 1 - 1)
local notation "d₃" => (M₀ 3 - M₀ 2)

local notation "R₀" => Nat.card (AddCommGroup.primaryComponent W.sha p)

/-- A full third peak gives the exact rational loss from the negative
jump, including when the residual negative space is larger than one line. -/
theorem ReadySource.counts_of_third (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (top : M₀ 3 = m+1) :
    X₀ = p^(2*m) ∧ R₀ = p^(2*(m-(M₀ 2-M₀ 1))) := by
  obtain ⟨hv,he,_,_,upper⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have lower := D.triple_lower hc σ h2 hρ h hu ht hdv
  rw [top,Nat.add_sub_cancel] at lower
  refine ⟨Nat.dvd_antisymm upper lower,?_⟩
  obtain ⟨w,cw,ge,count,-⟩ := D.triple_count hc σ h2 hρ h hu ht hdv
  have full := le_antisymm (ordExp_le_zmod (N := m+1) (p := p) (κ w)) (top.ge.trans ge)
  have ew : Even w.card := by rw [cw]; decide
  have vanish (x : J w) : x = 0 := by
    apply Subtype.ext
    exact strict_vanish_of_full T h2 hρ D.finite_excluded hv
      (δ := -1) (.inl ⟨ew,rfl⟩) full (by rw [neg_neg]; exact x.property)
  have size : Nat.card (J w) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => (vanish x).trans (vanish y).symm⟩,⟨0⟩⟩
  have start := he.ge.trans (le_peak T h2 hρ (by simp : (∅ : Finset P).card ≤ 1))
  have mono := peak_mono (m := m) T h2 hρ D.finite_excluded
  have le₁ := mono (by decide : 1 ≤ 2)
  have le₂ := mono (by decide : 2 ≤ 3)
  rw [count,size,mul_one,show d₁+d₃ = m-(M₀ 2-M₀ 1) by omega]

/-- A full period on the next coefficient of a triple tests both
counts. Only one member of the triple needs to act. -/
theorem ReadySource.counts_of_quartic (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (cw : w.card = 3) {i : P} (hi : i ∈ w)
    (moving : ¬ normReturns T h2 w i (p^m)) :
    X₀ = p^(2*m) ∧ R₀ = p^(2*(m-(M₀ 2-M₀ 1))) := by
  have full := (full_at T h2 hρ).mpr ((norm_period_primitive T h2 hρ hi).mp moving)
  exact D.counts_of_third hc σ h2 hρ h hu ht hdv
    (le_antisymm (peak_ceiling T h2 hρ D.finite_excluded 3)
      (full.ge.trans (le_peak T h2 hρ cw.le)))

end TauTrack.Corners.InertTwists
