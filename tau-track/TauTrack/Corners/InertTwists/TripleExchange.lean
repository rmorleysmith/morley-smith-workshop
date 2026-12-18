/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddWindow

/-!
# The third peak through every maximizing pair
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

/-- Every maximizing pair has the same positive strict exponent.
Both the maximum and the exact exponent are independent of avoidance. -/
theorem ReadySource.triple_order (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {t : Finset P} (ct : t.card = 2) (mt : MaxThrough T h2 hρ t) (avoid : Finset P) :
    M₀ 3 = M₀ 2 + expExp p (strictGroup σ t 1) ∧
    ∃ r ∉ t ∪ avoid, MaxThrough T h2 hρ (insert r t) := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have es : Even t.card := by rw [ct]; decide
  have pos : 0 < ordExp p (κ t) := he.ge.trans (mt ∅ (by simp))
  obtain ⟨-,⟨r,hr,er⟩,-⟩ := extension_peak T h2 hρ D.finite_excluded hv
    (δ := -1) (.inl ⟨es,rfl⟩) mt pos avoid
  have rt : r ∉ t := fun hr' => hr (Finset.mem_union_left _ hr')
  have cr : (insert r t).card = 3 := by rw [Finset.card_insert_of_notMem rt,ct]
  have pt := peak_eq T h2 hρ mt
  rw [ct] at pt
  rw [neg_neg,← pt] at er
  have high := D.third_bound hc σ h2 hρ h hu ht hdv ct
    (strict_exponent.mp (le_refl (expExp p (strictGroup σ t 1))))
  have eq := le_antisymm high (er.ge.trans (le_peak T h2 hρ cr.le))
  exact ⟨eq,r,hr,fun v hv' => (le_peak T h2 hρ (hv'.trans cr.le)).trans (eq.trans er.symm).le⟩

theorem ReadySource.triple_exchange (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {t : Finset P} (ct : t.card = 2) (mt : MaxThrough T h2 hρ t) (avoid : Finset P) :
    ∃ r ∉ t ∪ avoid, MaxThrough T h2 hρ (insert r t) :=
  (D.triple_order hc σ h2 hρ h hu ht hdv ct mt avoid).2

/-- Through size three every maximizing support can take the next step. -/
theorem ReadySource.adjacent_three (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    AdjacentThrough (m := m) T h2 hρ 3 := by
  intro s hs ms
  have he := (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.1
  by_cases hz : s.card = 0
  · rw [Finset.card_eq_zero.mp hz]
    obtain ⟨i,mi,-⟩ := peak_singleton (m := m) T h2 hρ D.finite_excluded he
    exact ⟨i,Finset.notMem_empty _,mi⟩
  by_cases ho : s.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp ho
    exact D.pair_exchange hc σ h2 hρ h hu ht hdv ms ∅
  simpa only [Finset.union_empty] using
    D.triple_exchange hc σ h2 hρ h hu ht hdv (by omega : s.card = 2) ms ∅

/-- The square divisor from the third peak, at every exact depth. -/
theorem ReadySource.triple_lower (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    p^(2*(M₀ 3-1)) ∣ X₀ :=
  D.quadratic_of_adjacent hc σ h2 hρ h hu ht hdv (D.adjacent_three hc σ h2 hρ h hu ht hdv)

end TauTrack.Corners.InertTwists
