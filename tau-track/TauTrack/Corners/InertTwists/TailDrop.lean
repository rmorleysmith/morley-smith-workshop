/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird

import TauTrack.Corners.InertTwists.OddEnvelope

/-!
# Only decreases in the even-indexed factors require new tests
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

/-- A set of old sites fails the two-coordinate test even after
passing to any subset. -/
def MissedTail {B : Set (HeightOneSpectrum (𝓞 ℚ))} (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    (v : Finset (KolyvaginPlacePowAway K W p (m+1) B)) (b : ℕ) : Prop :=
  ∀ t ⊆ v, b < invFactorExp p (strictGroup σ t 1) 2

/-- At the start of each constant run the test is enough for that
whole run. Thus failure forces a strict decrease somewhere in the parent. -/
theorem ReadySource.tail_drop (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) {j : ℕ} (pos : 0 < j)
    (miss : M₀ (2*j) + c₀ (2*j) < M₀ (2*j+1)) :
    ∃ (s : Finset P) (r : P), s.card = 2*j ∧ r ∉ s ∧ MaxThrough T h2 hρ (insert r s) ∧
      ∃ i < j, 0 < i ∧ c₀ (2*i+2) < c₀ (2*i) ∧ ∃ v ⊆ s, v.card = 2*i ∧
        MissedTail σ v (c₀ (2*i+2)) := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hb := D.finite_excluded
  let R := fun i : ℕ => if i < j then M₀ (2*i+1) else M₀ (2*j)+c₀ (2*j)
  have start : M₀ 1 ≤ R 0 := by simp [R,pos]
  have cap : ∀ i < j, M₀ (2*i+1) ≤ R i := fun i lt => by simp [R,lt]
  obtain ⟨s,_,cs,_,_,⟨r,hr,mr⟩,_,bad⟩ := D.interior_obstruction hc σ h2 hρ h hu ht hdv
    start cap (by omega) (by simpa [R] using miss)
  refine ⟨s,r,cs,hr,mr,?_⟩
  by_contra no
  have cover (i : ℕ) (lt : i < j) : TailCover σ s (2*i) (c₀ (2*i+2)) := by
    induction i with
    | zero => exact fun _ _ _ => ⟨∅,Finset.empty_subset _,le_rfl⟩
    | succ i ih =>
      intro v vs cv
      by_cases drop : c₀ (2*(i+1)+2) < c₀ (2*(i+1))
      · by_contra! fail
        exact no ⟨i+1,lt,Nat.succ_pos _,drop,v,vs,cv,fail⟩
      obtain ⟨w,wv,cw⟩ := Finset.exists_subset_card_eq (by omega : 2*i ≤ v.card)
      obtain ⟨t,tw,le⟩ := ih (by omega) _ (wv.trans vs) cw
      rw [show 2*i+2 = 2*(i+1) by omega] at le
      exact ⟨t,tw.trans wv,le.trans (le_of_not_gt drop)⟩
  apply bad
  intro i lt
  refine ⟨_,cover i lt,?_⟩
  have mon := peak_mono (m := m) T h2 hρ hb (by omega : 2*i+1 ≤ 2*(i+1))
  rw [flat,Nat.sub_self,Nat.add_zero,show 2*i+2 = 2*(i+1) by omega]
  by_cases li : i+1 < j
  · simp only [R,ite_eq_left lt,ite_eq_left li]
    exact (Nat.add_le_add_right mon _).trans (factor_bound T h2 hρ hb hv he (i+1))
  simp only [R,ite_eq_left lt,ite_eq_right li]
  rw [show j = i+1 by omega]
  exact Nat.add_le_add_right mon _

end TauTrack.Corners.InertTwists
