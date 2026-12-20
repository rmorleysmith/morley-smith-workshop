/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird

import TauTrack.Corners.InertTwists.InteriorIteration

/-!
# A uniform bound for the entire odd tower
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

/-- An odd peak exceeding a proposed bound forces a parent on
which the smaller two-coordinate tests cannot all hold. -/
theorem ReadySource.interior_obstruction (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {j : ℕ} {R : ℕ → ℕ} (start : M₀ 1 ≤ R 0)
    (cap : ∀ i < j, M₀ (2*i+1) ≤ R i)
    (rise : M₀ (2*j) < M₀ (2*j+1)) (miss : R j < M₀ (2*j+1)) :
    ∃ (s : Finset P) (u : ℕ), s.card = 2*j ∧
      ordExp p (κ s) + u = M₀ (2*j+1) ∧ u ≤ M₀ 1-1 ∧ (∃ i ∉ s, MaxThrough T h2 hρ (insert i s)) ∧ InteriorBound σ s u ∧
      ¬ ∀ i < j, ∃ b, TailCover σ s (2*i) b ∧ R i+b+e₀ ≤ R (i+1) := by
  obtain ⟨s,u,cs,_,eq,le,child,read⟩ := D.interior_parent hc σ h2 hρ h hu ht hdv
    (show Odd (2*j+1) from ⟨j,rfl⟩) (by simpa using rise)
  have c : s.card = 2*j := by omega
  refine ⟨s,u,c,eq,le,child,read,fun steps => ?_⟩
  have nearSelf : near s s := fun _ hi ni => (ni hi).elim
  have bound := D.interior_iteration hc σ h2 hρ h hu ht hdv read le start cap steps s nearSelf c
  omega

/-- The third jump, plus the first even jump, bounds the average
increase per pair after size one. No plateau or endpoint is assumed. -/
theorem ReadySource.odd_envelope (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (j : ℕ) : M₀ (2*j+1) ≤ M₀ 1+j*(g₀+e₀) := by
  let R := fun i : ℕ => M₀ 1+i*(g₀+e₀)
  change M₀ (2*j+1) ≤ R j
  have recR (i : ℕ) : R (i+1) = R i+g₀+e₀ := by
    unfold R
    rw [Nat.succ_mul]; omega
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp [R]
    | succ j =>
      have prev := ih j (Nat.lt_succ_self _)
      have gain := D.even_gain hc σ h2 hρ h hu ht hdv (even_two_mul (j+1))
      rw [show 2*(j+1)-1 = 2*j+1 by omega] at gain
      have bound : M₀ (2*(j+1)) ≤ R (j+1) := by rw [recR]; omega
      by_contra! miss
      obtain ⟨s,_,_,_,_,_,_,bad⟩ := D.interior_obstruction hc σ h2 hρ h hu ht hdv
        (R := R) (by simp [R]) ih (bound.trans_lt miss) miss
      apply bad
      intro i _
      refine ⟨g₀,fun _ _ _ => ⟨∅,Finset.empty_subset _,le_rfl⟩,(recR i).ge⟩

/-- The first genuinely new inequality. -/
theorem ReadySource.fifth_bound (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    : M₀ 5 ≤ M₀ 3 + g₀ + e₀ := by
  have upper := D.odd_envelope hc σ h2 hρ h hu ht hdv 2
  change M₀ 5 ≤ M₀ 1+2*(g₀+e₀) at upper
  have eq := D.third_factor hc σ h2 hρ h hu ht hdv
  have mon := peak_mono (m := m) T h2 hρ D.finite_excluded (by decide : 1 ≤ 2)
  omega

end TauTrack.Corners.InertTwists
