/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormFamily

/-!
# A missing pair divisor at depth three forces a two-dimensional strict kernel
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
local notation "P" => KolyvaginPlacePowAway K W p (3+1) D.excluded
local notation "κ" => ringClassKappa (m := 3) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


local notation "M₀" => peak (m := 3) T h2 hρ
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(3+1)))
local notation "H₀" => deepHeegnerSystem hK hd h2 (Nat.succ_pos 3) T

/-- An obstruction at depth three separates maximizing singletons
from maximizing pairs. Every such pair has a full-period extension
outside every finite set, and its fixed kernel is exactly a plane. -/
theorem ReadySource.depth_three_kernel (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(3+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^3 • Q = D.basePoint)
    (short : ¬ p^(2*(M₀ 2-1)) ∣ X₀) :
    M₀ 1 = 2 ∧ M₀ 2 = 3 ∧ M₀ 3 = 4 ∧
    (¬ p^2 ∣ Nat.card (negSlice σ W p 3 1)) ∧
    (∀ i : P, MaxThrough T h2 hρ {i} → ∀ j ≠ i, ordExp p (κ (insert j {i})) ≤ 2) ∧
    ∀ w : Finset P, w.card = 2 → MaxThrough T h2 hρ w →
      Nonempty ((ZMod p × ZMod p) ≃+ strictGroup σ w 1) ∧
        ∀ avoid : Finset P, ∃ r ∉ w ∪ avoid, ¬ normReturns T h2 (insert r w) r (p^3) := by
  obtain ⟨pos,lt,eq,cap⟩ := D.pair_jump hc σ h2 hρ h hu ht hdv short
  have e₁ : M₀ 1 = 2 := by omega
  have e₂ : M₀ 2 = 3 := by omega
  have e₃ : M₀ 3 = 4 := by omega
  rw [e₂] at short
  have line := D.small_of_missing_square hc σ h2 hρ h hu ht hdv (d := 1) e₁ short
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  refine ⟨e₁,e₂,e₃,line,?_,?_⟩
  · intro i mi j hj
    have hji : j ∉ insert i (∅ : Finset P) := by simp [hj]
    have le := (small_iff_pair_bound T h2 hρ D.finite_excluded hv he mi ∅).mp line j hji
    exact le.trans ((le_peak T h2 hρ (by simp : ({i} : Finset P).card ≤ 1)).trans e₁.le)
  intro w cw mw
  have hw := (peak_eq T h2 hρ mw).symm
  rw [cw,e₂] at hw
  have ev : Even w.card := by rw [cw]; decide
  have prior (t : Finset P) (ht' : t.card < w.card) : ordExp p (κ t) ≤ 1+1 :=
    (le_peak T h2 hρ (by omega : t.card ≤ 1)).trans e₁.le
  obtain ⟨-,-,-,jump⟩ := D.early_repeat hc σ h2 hρ h hu ht hdv (b := 2) (d := 1)
    e₁ ev mw hw prior short
  have fresh (avoid : Finset P) :
      ∃ r ∉ w ∪ avoid, ¬ normReturns T h2 (insert r w) r (p^3) := by
    obtain ⟨r,hr,er⟩ := jump avoid
    refine ⟨r,hr,?_⟩
    rw [norm_period_power T h2 hρ (Finset.mem_insert_self r w),er]
    decide
  refine ⟨?_,fresh⟩
  have plane := (full_period_iff T h2 hρ D.finite_excluded hv (δ := -1) (.inl ⟨ev,rfl⟩)
    (k := 2) hw mw (b := 0) rfl ∅).mp (fresh ∅)
  rw [show p^(0+1) = p from pow_one p,show -(-1 : ℤ) = 1 by decide] at plane
  exact plane

end TauTrack.Corners.InertTwists
