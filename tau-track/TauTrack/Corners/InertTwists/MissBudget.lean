/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PeakSaturation

/-!
# A bound on all failed sizes, independent of the choice of supports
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "c₀" => invFactorExp p G₀
local notation "D₀" => peakDefect (m := m) pts h2 hρ

/-- The total error in an arbitrary finite set of sizes has a bound
independent of the largest size inspected. -/
theorem defect_budget (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (F : Finset ℕ) :
    lenExp p G₀ + 2 * ∑ n ∈ F, D₀ n ≤ 2*m := by
  let N := max m (F.sup id + 1)
  have sub : F ⊆ Finset.range N := by
    intro n hn
    have le : n ≤ F.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_range.mpr ((Nat.lt_succ_of_le le).trans_le (le_max_right _ _))
  have le := Finset.sum_le_sum_of_subset (f := D₀) sub
  have eq := selmer_account pts h2 hρ hB hv he (show m ≤ N from le_max_left _ _)
  have hi := peak_ceiling (m := m) pts h2 hρ hB (2*N)
  omega

/-- Count sizes, not supports. One failure, even with a finite list
of forbidden auxiliary primes, charges the whole size at least two. -/
theorem failure_budget (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (F : Finset ℕ)
    (miss : ∀ n ∈ F, ∃ s avoid : Finset P, s.card = 2*n ∧ MaxThrough pts h2 hρ s ∧
      ¬ ∃ r ∉ avoid, Reaches pts h2 hρ s r) :
    lenExp p G₀ + 2 * F.card ≤ 2*m := by
  have le : ∑ _n ∈ F, (1 : ℕ) ≤ ∑ n ∈ F, D₀ n := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨s,avoid,hc,ms,fail⟩ := miss n hn
    by_contra! h
    apply fail
    have pos : 0 < ordExp p (κ s) := (show 0 < ordExp p (κ ∅) by omega).trans_le (ms ∅ (by simp))
    apply reaches_of_factor pts h2 hρ hB hv (hc.symm ▸ even_two_mul n) ms pos
    rw [hc,peak_step pts h2 hρ hB hv he n]
    omega
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at le
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _).trans
    (defect_budget pts h2 hρ hB hv he F)

end TauTrack.Corners.InertTwists
