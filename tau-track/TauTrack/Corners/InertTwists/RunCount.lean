/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird

import TauTrack.Corners.InertTwists.RunExchange

/-!
# The arithmetic progression and its square divisor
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

/-- Throughout the first constant run after the leading pair, the
average bound becomes an exact arithmetic progression. -/
theorem ReadySource.run_peak (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) {j : ℕ} (same : g₀ ≤ c₀ (2*j)) :
    M₀ (2*j+1) = M₀ 1 + j*g₀ := by
  have anti {a b : ℕ} (le : a ≤ b) : c₀ b ≤ c₀ a :=
    invFactorExp_antitone (p := p) (N := m+1) strict_kill le
  induction j with
  | zero => simp
  | succ j ih =>
    have factor := D.run_factor hc σ h2 hρ h hu ht hdv flat (Nat.succ_pos _) same
    have prev := ih (same.trans (anti (by omega)))
    have gain := D.even_gain hc σ h2 hρ h hu ht hdv (even_two_mul (j+1))
    rw [show 2*(j+1)-1 = 2*j+1 by omega] at gain
    have mon := peak_mono (m := m) T h2 hρ D.finite_excluded
      (by omega : 2*j+1 ≤ 2*(j+1))
    have back := anti (by omega : 2 ≤ 2*(j+1))
    have eq : M₀ (2*(j+1)) = M₀ (2*j+1) := le_antisymm (by omega) mon
    rw [factor,eq,prev,le_antisymm back same,Nat.succ_mul j g₀,Nat.add_assoc]

/-- Every maximizer through the indicated run extends. This covers
odd and even supports, including every intervening plateau. -/
theorem ReadySource.run_adjacent (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) {j : ℕ} (same : g₀ ≤ c₀ (2*j)) :
    AdjacentThrough (m := m) T h2 hρ (2*j+1) := by
  have hb := D.finite_excluded
  intro s hs ms
  by_cases jump : M₀ s.card < M₀ (s.card+1)
  · by_cases h0 : s = ∅
    · subst s
      obtain ⟨i,mi,-⟩ := peak_singleton T h2 hρ hb
        (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.1
      exact ⟨i,Finset.notMem_empty _,mi⟩
    have es : Even s.card := by
      by_contra hn
      have ev : Even (s.card+1) := by
        rw [Nat.even_iff] at hn ⊢
        omega
      have le := D.even_gain hc σ h2 hρ h hu ht hdv ev
      rw [Nat.add_sub_cancel] at le
      omega
    obtain ⟨i,ci⟩ := es
    rw [← two_mul] at ci
    have pos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)
    have le : c₀ (2*j) ≤ c₀ (2*i) :=
      invFactorExp_antitone (p := p) (N := m+1) strict_kill (by omega)
    have eq := D.run_factor hc σ h2 hρ h hu ht hdv flat (by omega : 0 < i) (same.trans le)
    obtain ⟨r,_,hr,high⟩ := D.propagate_bound hc σ h2 hρ h hu ht hdv flat eq.le ci ms ∅
    exact ⟨r,hr,fun v cv => high v (cv.trans ((Finset.card_insert_le _ _).trans (by omega)))⟩
  obtain ⟨r,hr,er⟩ := detect_fresh T h2 hρ hb s ∅
  rw [Finset.union_empty] at hr
  have ge := (peak_eq T h2 hρ ms).le.trans (er.ge.trans (grow_singular T h2 hρ hr).1)
  refine ⟨r,hr,fun t ht => ?_⟩
  exact (le_peak T h2 hρ (ht.trans (Finset.card_insert_le _ _))).trans
    ((le_of_not_gt jump).trans ge)

/-- Each additional pair in this run contributes twice to the divisor. -/
theorem ReadySource.run_lower (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 2 = M₀ 1) {j : ℕ} (same : g₀ ≤ c₀ (2*j)) :
    p^(2*(M₀ 1 + j*g₀ - 1)) ∣ X₀ := by
  rw [← D.run_peak hc σ h2 hρ h hu ht hdv flat same]
  exact D.quadratic_of_adjacent hc σ h2 hρ h hu ht hdv
    (D.run_adjacent hc σ h2 hρ h hu ht hdv flat same)

end TauTrack.Corners.InertTwists
