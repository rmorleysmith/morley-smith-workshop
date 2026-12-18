/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird

import TauTrack.Corners.InertTwists.TailDrop

/-!
# Propagation before the first decrease and the remaining tests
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

/-- The factors after the first pair may repeat for an arbitrarily
long run. Every comparison in that run is exact. -/
theorem ReadySource.run_factor (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) {j : ℕ} (pos : 0 < j) (same : g₀ ≤ c₀ (2*j)) :
    M₀ (2*j+1) = M₀ (2*j) + c₀ (2*j) := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  refine le_antisymm ?_ (factor_bound T h2 hρ D.finite_excluded hv he j)
  by_contra! miss
  obtain ⟨_,_,_,_,_,i,lt,ip,drop,_⟩ := D.tail_drop hc σ h2 hρ h hu ht hdv flat pos miss
  have anti {a b : ℕ} (le : a ≤ b) : c₀ b ≤ c₀ a :=
    invFactorExp_antitone (p := p) (N := m+1) strict_kill le
  exact drop.not_ge ((anti (by omega : 2 ≤ 2*i)).trans
    (same.trans (anti (by omega : 2*i+2 ≤ 2*j))))

/-- Any verified odd upper bound at this index gives propagation with
finite avoidance through the following even size. -/
theorem ReadySource.propagate_bound (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) {j : ℕ} (bound : M₀ (2*j+1) ≤ M₀ (2*j) + c₀ (2*j))
    {s : Finset P} (cs : s.card = 2*j) (ms : MaxThrough T h2 hρ s) (avoid : Finset P) :
    ∃ r ∉ avoid, Reaches T h2 hρ s r := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have pos := he.ge.trans (ms ∅ (by simp))
  have es : Even s.card := by rw [cs]; exact even_two_mul j
  have gain := D.even_gain hc σ h2 hρ h hu ht hdv (es.add (by decide : Even 2))
  rw [cs,show 2*j+2-1 = 2*j+1 by omega] at gain
  apply reaches_of_factor T h2 hρ D.finite_excluded hv es ms pos _ avoid
  rw [cs]
  omega

/-- In particular any maximizing four-site support propagates through
six when the third and fifth invariant exponents agree. -/
theorem ReadySource.fifth_exchange (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) (same : h₀ = g₀)
    {s : Finset P} (cs : s.card = 4) (ms : MaxThrough T h2 hρ s) (avoid : Finset P) :
    ∃ r ∉ avoid, Reaches T h2 hρ s r :=
  D.propagate_bound hc σ h2 hρ h hu ht hdv flat (j := 2)
    (D.run_factor hc σ h2 hρ h hu ht hdv flat (by decide : 0 < 2) same.ge).le cs ms avoid

/-- A sufficient condition involving only strict drops after the
initial pair. At other indices containment supplies the test. -/
theorem ReadySource.odd_peaks_of_drops (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) (top : M₀ (2*m-1) = m+1)
    (checks : ∀ j : ℕ, 2 ≤ j → j < m → ∀ (s : Finset P) (r : P),
      s.card = 2*j → r ∉ s → MaxThrough T h2 hρ (insert r s) →
      ∀ i < j, 0 < i → c₀ (2*i+2) < c₀ (2*i) → TailCover σ s (2*i) (c₀ (2*i+2))) :
    D.OddPeaks (m := m) hc σ h2 hρ := by
  apply (D.odd_factor_test hc σ h2 hρ h hu ht hdv).mpr
  refine ⟨flat,top,fun j hj jm => ?_⟩
  by_contra! miss
  obtain ⟨s,r,cs,hr,mr,i,lt,ip,drop,v,vs,cv,fail⟩ :=
    D.tail_drop hc σ h2 hρ h hu ht hdv flat (by omega) miss
  obtain ⟨t,tv,le⟩ := checks j hj jm s r cs hr mr i lt ip drop v vs cv
  exact (fail t tv).not_ge le

end TauTrack.Corners.InertTwists
