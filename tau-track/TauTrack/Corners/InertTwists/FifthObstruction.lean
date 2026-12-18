/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird

import TauTrack.Corners.InertTwists.OddEnvelope

/-!
# Localizing a possible excess at the fifth peak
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

/-- A positive fifth jump after the initial plateau is supported
on an actual triple. It keeps at least two of the old sites. In
every strict group on those retained sites, the third invariant
exponent is at least the jump. -/
theorem ReadySource.fifth_obstruction (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) {b : ℕ} (big : M₀ 4+b < M₀ 5) :
    ∃ (s v : Finset P) (u : ℕ) (j : P), s.card = 4 ∧ v.card = 3 ∧ near s v ∧
      ordExp p (κ s)+u = M₀ 5 ∧ (∃ i ∉ s, MaxThrough T h2 hρ (insert i s)) ∧
      InteriorBound σ s u ∧ j ∈ s ∧ j ∉ v ∧
      M₀ 3-u+b < ordExp p (L j.1 (κ v)) ∧
      ∀ t ⊆ s, t ⊆ v → b < invFactorExp p (strictGroup σ t 1) 2 := by
  obtain ⟨s,u,cs,es,eq,width,child,read⟩ := D.interior_parent hc σ h2 hρ h hu ht hdv
    (by decide : Odd 5) (by change M₀ 4 < _; omega)
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have one := he.ge.trans (le_peak T h2 hρ (by simp : (∅ : Finset P).card ≤ 1))
  have mono := peak_mono (m := m) T h2 hρ D.finite_excluded (by decide : 1 ≤ 3)
  have mono' := peak_mono (m := m) T h2 hρ D.finite_excluded (by decide : 3 ≤ 4)
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M₀ 3-u ≠ 0)
  have nearSelf : near s s := fun _ hi ni => (ni hi).elim
  have existsHigh : ∃ j ∈ s, ∃ v : Finset P, near s v ∧ v.card = 3 ∧
      a+b+1 < ordExp p (L j.1 (κ v)) := by
    by_contra! low
    have le := D.near_even_bound hc σ h2 hρ h hu ht hdv nearSelf es
      (Finset.card_pos.mp (by omega)) (d := a+b)
      (fun j hj v nv cv => low j hj v nv (by omega))
    omega
  obtain ⟨j,hj,v,nv,cv,high⟩ := existsHigh
  have bd : BoundedAt a v (κ v) := by
    intro i hi
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order T h2 hρ hi).1]
    have le := D.interior_start hc σ h2 hρ h hu ht hdv read width _
      (D.near_down hc σ h2 hρ nv (Finset.erase_subset i v))
      (by rw [Finset.card_erase_of_mem hi,cv])
    exact (local_le_global i _).trans (by omega)
  have nj : j ∉ v := fun mem => by
    have := ordExp_le_of_pow_nsmul (bd j mem)
    omega
  refine ⟨s,v,u,j,by omega,cv,nv,eq,child,read,hj,nj,by omega,?_⟩
  intro t ts tv
  have hz := odd_scaled T h2 hρ hv (by rw [cv]; decide) bd
  have iz : StrictAt σ t 1 (p^(a+1) • κ v) := ⟨hz.1,hz.2.1,fun i hi => by
    rw [map_nsmul,bd i (tv hi)]⟩
  have kz : p^u • p^(a+1) • κ v = 0 := by
    rw [← mul_smul,← pow_add,pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    exact (le_peak T h2 hρ cv.le).trans (by omega)
  have zero := read t ts j hj _ iz kz
  rw [map_nsmul,← mul_smul,← pow_add] at zero
  have := ordExp_le_of_pow_nsmul zero
  omega

end TauTrack.Corners.InertTwists
