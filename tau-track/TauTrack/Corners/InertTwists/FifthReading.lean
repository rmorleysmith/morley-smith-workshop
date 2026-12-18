/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird

import TauTrack.Corners.InertTwists.FifthObstruction
import TauTrack.Corners.InertTwists.RunExchange

/-!
# A test using only actual localizations of derivatives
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

/-- A single full reading splits off the leading pair. There is no
hypothesis on the order of the two-site derivative. -/
theorem ReadySource.full_singleton_shift (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {i r : P} (det : M₀ 1 ≤ ordExp p (L r.1 (κ {i}))) :
    ∀ j, c₀ (j+2) = invFactorExp p (strictGroup σ {r,i} 1) j := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have lo := det.trans (local_le_global r _)
  have ei := le_antisymm (le_peak T h2 hρ (by simp : ({i} : Finset P).card ≤ 1)) lo
  have mi : MaxThrough T h2 hρ {i} := fun _ hv' =>
    (le_peak T h2 hρ (hv'.trans (by simp))).trans lo
  have emp : MaxThrough (m := m) T h2 hρ ∅ := by
    intro t ht'
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht')]
  have pos := he.ge.trans (mi ∅ (by simp))
  have split := detected_split T h2 hρ D.finite_excluded hv (δ := -1)
    (.inl ⟨by simp,rfl⟩) emp (k := 0) he (Finset.notMem_empty i) mi
    (le_antisymm (local_le_global r _) (ei.le.trans det)) (d := M₀ 1-1)
    (by change ordExp p (κ {i}) = _; omega)
  rw [neg_neg] at split
  obtain ⟨⟨f⟩,kill⟩ := split
  exact pair_shift f (fun x => Subtype.ext (kill _ x.property))

/-- If the fifth jump exceeds the fifth factor, the triple in the
obstruction contains no fully detected singleton on its old sites. -/
theorem ReadySource.fifth_weak_triple (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) (big : M₀ 4+h₀ < M₀ 5) :
    ∃ (s v : Finset P) (u : ℕ) (j : P), s.card = 4 ∧ v.card = 3 ∧ near s v ∧
      (∃ i ∉ s, MaxThrough T h2 hρ (insert i s)) ∧
      ordExp p (κ s)+u = M₀ 5 ∧ InteriorBound σ s u ∧ j ∈ s ∧ j ∉ v ∧
      M₀ 3-u+h₀ < ordExp p (L j.1 (κ v)) ∧
      ∀ i ∈ s ∩ v, ∀ r ∈ s ∩ v, ordExp p (L r.1 (κ {i})) < M₀ 1 := by
  obtain ⟨s,v,u,j,cs,cv,nv,eq,child,read,hj,nj,large,fail⟩ :=
    D.fifth_obstruction hc σ h2 hρ h hu ht hdv flat big
  refine ⟨s,v,u,j,cs,cv,nv,child,eq,read,hj,nj,large,?_⟩
  intro i hi r hr
  by_contra! det
  have eq' := D.full_singleton_shift hc σ h2 hρ h hu ht hdv det 2
  have sub : ({r,i} : Finset P) ⊆ s ∩ v :=
    Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hi)
  exact (fail _ (sub.trans Finset.inter_subset_left) (sub.trans Finset.inter_subset_right)).ne eq'

/-- Conditional propagation across a strict drop via a local reading
on each relevant triple. No test on the other triples is needed. -/
theorem ReadySource.fifth_of_readings (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1)
    (check : ∀ (s v : Finset P) (u : ℕ) (j : P), s.card = 4 → v.card = 3 → near s v →
      (∃ i ∉ s, MaxThrough T h2 hρ (insert i s)) →
      ordExp p (κ s)+u = M₀ 5 → InteriorBound σ s u → j ∈ s → j ∉ v →
      M₀ 3-u+h₀ < ordExp p (L j.1 (κ v)) →
      ∃ i ∈ s ∩ v, ∃ r ∈ s ∩ v, M₀ 1 ≤ ordExp p (L r.1 (κ {i}))) :
    M₀ 5 = M₀ 4+h₀ ∧ ∀ s : Finset P, s.card = 4 → MaxThrough T h2 hρ s →
      ∀ avoid : Finset P, ∃ r ∉ avoid, Reaches T h2 hρ s r := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have bound : M₀ 5 ≤ M₀ 4+h₀ := by
    by_contra! big
    obtain ⟨s,v,u,j,cs,cv,nv,child,eq,read,hj,nj,large,weak⟩ :=
      D.fifth_weak_triple hc σ h2 hρ h hu ht hdv flat big
    obtain ⟨i,hi,r,hr,full⟩ := check s v u j cs cv nv child eq read hj nj large
    exact (weak i hi r hr).not_ge full
  exact ⟨le_antisymm bound (factor_bound T h2 hρ D.finite_excluded hv he 2),
    fun _ cs => D.propagate_bound hc σ h2 hρ h hu ht hdv flat (j := 2) bound cs⟩

end TauTrack.Corners.InertTwists
