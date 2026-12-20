/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.TripleExchange

/-!
# The third invariant factor measures the odd jump exactly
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

include hc h2 hρ in
/-- Some two-site kernel has precisely the third invariant exponent.
This conclusion needs no assumption about a pair peak. -/
theorem ReadySource.two_site_minimum (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    ∃ t : Finset P, t.card = 2 ∧ ∀ v, StrictAt σ t 1 v → p^(c₀ 2) • v = 0 := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hB := D.finite_excluded
  by_cases nz : ∃ x : UpperH K W p m, StrictAt σ (∅ : Finset P) 1 x ∧ x ≠ 0
  · obtain ⟨x,hx,nx⟩ := nz
    obtain ⟨a,⟨z,hz,ez⟩,kill⟩ := strict_top hx nx
    have emp : MaxThrough (m := m) T h2 hρ ∅ := by
      intro t ht'
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht')]
    have split := strict_split T h2 hρ hB hv (δ := -1)
      (.inl ⟨by simp,rfl⟩) (k := 0) he emp (b := a) (z := z)
    rw [neg_neg] at split
    obtain ⟨i,_,r,hr,_,_,_,iso,_⟩ := split hz ez kill ∅
    rw [Finset.union_empty] at hr
    refine ⟨insert r (insert i ∅),by rw [Finset.card_insert_of_notMem hr]; simp,?_⟩
    have shift := pair_shift (p := p) iso
      (fun y => Subtype.ext (kill _ y.property)) 0
    rw [strict_first] at shift
    exact strict_exponent.mp shift.ge
  obtain ⟨t,ct,-⟩ := exists_level_max (m := m) T h2 hρ hB 2
  refine ⟨t,ct,fun v hv' => ?_⟩
  have eq : v = 0 := by
    by_contra ne
    exact nz ⟨v,⟨hv'.1,hv'.2.1,by simp⟩,ne⟩
  rw [eq,smul_zero]

/-- No quadratic lower bound or sign hypothesis is required. -/
theorem ReadySource.third_factor (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    M₀ 3 = M₀ 2 + c₀ 2 := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  obtain ⟨t,ct,kill⟩ := D.two_site_minimum hc σ h2 hρ h hu ht hdv
  exact le_antisymm (D.third_bound hc σ h2 hρ h hu ht hdv ct kill)
    (factor_bound T h2 hρ D.finite_excluded hv he 1)

/-- Every maximizing pair minimizes the exponent among all pairs. -/
theorem ReadySource.pair_minimizes (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {t : Finset P} (ct : t.card = 2) (mt : MaxThrough T h2 hρ t) :
    expExp p (strictGroup σ t 1) = c₀ 2 := by
  have gain := (D.triple_order hc σ h2 hρ h hu ht hdv ct mt ∅).1
  exact Nat.add_left_cancel (gain.symm.trans (D.third_factor hc σ h2 hρ h hu ht hdv))

end TauTrack.Corners.InertTwists
