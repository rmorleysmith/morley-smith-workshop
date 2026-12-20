/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FirstPairTest
public import TauTrack.Corners.InertTwists.TraceTower

/-!
# The quadratic lower bound and the rational peak test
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



attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) T h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)

/-- A lower bound over K forces adjacent attainment at all sizes.
The first comparison then decides the rational primary count. -/
theorem ReadySource.quadratic_peaks (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (lower : p^(2*m-1) ∣ Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))) :
    (∀ s : Finset P, MaxThrough T h2 hρ s → ∀ avoid : Finset P,
      ∃ r ∉ s ∪ avoid, MaxThrough T h2 hρ (insert r s)) ∧
    M₀ (2*m) = m+1 ∧
    ((∀ n, UniversalSteps (m := m) T h2 hρ n) ↔ M₀ 2 = M₀ 1) ∧
    (M₀ 2 = M₀ 1 ↔ ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) ∧
    (M₀ 2 = M₀ 1 ↔ Nat.card (AddCommGroup.primaryComponent W.sha p) = p^(2*m)) := by
  have compare := D.universal_iff_primary hc σ h2 hρ h hu ht hdv (le_refl m)
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w :=
    fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w
  obtain ⟨Q,hQ⟩ := hdv
  have he := bottom_order (m := m) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    ⟨(2 : ℤ) • Q,by rw [smul_comm,hQ]⟩
  obtain ⟨-,hs,-⟩ := kolyvagin_deep_over_K_of_vanishing hK hd σ W h2
    (fun w j => h.all_places hK hu _ (ho.pow_right j) w) hρ D.finite_excluded
    (by decide : (-1 : ℤ) * -1 = 1) T (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
  have le := Nat.mul_dvd_mul_left (p^(m+1)) lower
  rw [← hs, signed_size (hK := hK) (σ := σ) (B := D.excluded) h2,
    ← pow_add p (m+1) (2*m-1),Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at le
  have top := invFactorExp_le_modulus (p := p) (N := m+1) (fun x : G₁ => strict_kill x) 0
  have joint : 2*m + invFactorExp p G₁ 0 ≤ lenExp p G₀ + lenExp p G₁ + 1 := by omega
  have full := full_of_joint T h2 hρ D.finite_excluded hv he joint
  obtain ⟨steps,small⟩ := first_pair_decides T h2 hρ D.finite_excluded hv he joint
  refine ⟨fun _ ms => adjacent_of_joint T h2 hρ D.finite_excluded hv he joint ms,
    full,steps,small,?_⟩
  rw [full,Nat.add_sub_cancel] at compare
  refine ⟨fun flat => compare.mp (steps.mpr flat m),fun count => steps.mp ?_⟩
  have hw : TraceWitness N q E W (p^(m+1)) := .mk D hc hu ht
  have rat : p^(2*m-1) ∣ selmerSize W (p^m) := by
    rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),hw.primary_layer h h2 le_rfl,count]
    exact pow_dvd_pow _ (Nat.sub_le _ _)
  exact (D.tower_from_trace hc σ h2 hρ h hu ht rat).1

end TauTrack.Corners.InertTwists
