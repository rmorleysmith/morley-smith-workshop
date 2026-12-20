/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PeakTower
public import TauTrack.Corners.InertTwists.PrimaryCriterion

/-!
# Universal maxima at a complete trace source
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


/-- A bound one power short already forbids any shallow witness. -/
theorem ReadySource.forced_depth (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (h2 : p ≠ 2) (h : LocalFamily q W A) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (lower : p^(2*m-1) ∣ selmerSize W (p^m)) :
    ∃ Q, p^m • Q = D.basePoint := by
  cases m with
  | zero => exact ⟨D.basePoint,by simp⟩
  | succ k =>
    by_contra! ht
    have hw : TraceWitness N q E W (p^(k+1)) := .mk D hc hu ht
    obtain ⟨d,hd',hc',-⟩ := hw.structure_bound h h2 (le_refl (k+1))
    change selmerSize W (p^(k+1)) ∣ p^(2*d) at hc'
    have le := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (lower.trans hc')
    omega

theorem ReadySource.universal_iff_primary (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (hn : m ≤ n) :
    UniversalSteps (m := m) T h2 hρ n ↔
      Nat.card (AddCommGroup.primaryComponent W.sha p) =
        p^(2*(peak (m := m) T h2 hρ (2*n)-1)) := by
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w :=
    fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w
  obtain ⟨Q,hQ⟩ := hdv
  have he := bottom_order (m := m) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    ⟨(2 : ℤ) • Q,by rw [smul_comm,hQ]⟩
  have hw : TraceWitness N q E W (p^(m+1)) := .mk D hc hu ht
  have size (n : ℕ) (hn : m ≤ n) :
      selmerSize W (p^n) = Nat.card (AddCommGroup.primaryComponent W.sha p) := by
    rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),hw.primary_layer h h2 hn]
  rw [universal_iff_size T h2 hρ D.finite_excluded hv he hn,size _ (Nat.le_succ m)]

/-- At every such witness, including witnesses on different fields, the
same rational divisibility forces every step and a primitive chain. -/
theorem ReadySource.tower_from_trace (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint)
    (lower : p^(2*m-1) ∣ selmerSize W (p^m)) :
    (∀ n, UniversalSteps (m := m) T h2 hρ n) ∧
    peak (m := m) T h2 hρ (2*m) = m+1 ∧ PairChain (m := m) T h2 hρ ∅ 0 := by
  have hdv := D.forced_depth hc h2 h hu lower
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w :=
    fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w
  obtain ⟨Q,hQ⟩ := hdv
  have he := bottom_order (m := m) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    ⟨(2 : ℤ) • Q,by rw [smul_comm,hQ]⟩
  have hw : TraceWitness N q E W (p^(m+1)) := .mk D hc hu ht
  have size (n : ℕ) (hn : m ≤ n) :
      selmerSize W (p^n) = Nat.card (AddCommGroup.primaryComponent W.sha p) := by
    rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),hw.primary_layer h h2 hn]
  rw [size _ le_rfl,← size _ (Nat.le_succ m)] at lower
  obtain ⟨rule,full⟩ := tower_of_lower T h2 hρ D.finite_excluded hv he lower
  exact ⟨rule,full,chain_of_lower T h2 hρ D.finite_excluded hv he lower⟩

end TauTrack.Corners.InertTwists
