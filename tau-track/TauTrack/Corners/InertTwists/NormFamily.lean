/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PeriodCriterion
public import TauTrack.Corners.InertTwists.PairJump

/-!
# Period tests in the four twist families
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
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


local notation "M₀" => peak (m := m) T h2 hρ
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))
local notation "H₀" => deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T

include hρ in
/-- On a pair the cubic coefficient has period p^(m+1) as soon
as it has not returned by p^m. This supplies full quadratic size. -/
theorem ReadySource.quadratic_of_cubic (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2) {i : P} (hi : i ∈ w)
    (moving : ¬ normReturns T h2 w i (p^m)) : X₀ = p^(2*m) :=
  D.quadratic_of_primitive_pair hc σ h2 h hu ht hdv pair
    ((norm_period_primitive T h2 hρ hi).mp moving)

include hρ in
theorem ReadySource.chain_of_cubic (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2) {i : P} (hi : i ∈ w)
    (moving : ¬ normReturns T h2 w i (p^m))
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) :
    ChainInput N q E W p m :=
  D.chain_of_primitive_pair hc σ h2 h hu ht hdv pair
    ((norm_period_primitive T h2 hρ hi).mp moving) small

/-- One missing square above the singleton divisor confines the
negative residual group to the trace line. -/
theorem ReadySource.small_of_missing_square (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {d : ℕ} (e₁ : M₀ 1 = d+1) (short : ¬ p^(2*(d+1)) ∣ X₀) :
    ¬ p^2 ∣ Nat.card (negSlice σ W p m 1) := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,hs,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  obtain ⟨i,mi,-⟩ := peak_singleton T h2 hρ D.finite_excluded he
  have ei := (peak_eq T h2 hρ mi).symm
  rw [Finset.card_singleton,e₁] at ei
  have det := maximal_detects T h2 hρ D.finite_excluded hv he mi
  apply (negative_strict_iff T h2 hρ he det).mpr
  intro x hx
  by_contra nx
  have ex := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) x)).not.mpr nx
  have fs : AtSign ({i} : Finset P) 1 := .inr ⟨by simp,rfl⟩
  have neg := strict_square T h2 hρ D.finite_excluded hv fs mi (by omega) hx
    (by omega : 1 ≤ ordExp p x)
  have pos := fixed_square T h2 hρ D.finite_excluded hv he ei
  have lower := joint_dvd (hK := hK) h2 hz (trace_full T h2 hρ D.finite_excluded hv he ez mi) pos neg
  rw [hs,pow_add p (m+1),Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)] at lower
  exact short lower

end TauTrack.Corners.InertTwists
