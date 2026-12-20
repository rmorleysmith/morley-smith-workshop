/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NegativeFactors

/-!
# Attainment at every adjacent size from the two signed lengths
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
local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
local notation "c₁" => invFactorExp p G₁

open TauCeti.AddCommGroup

/-- A joint lower bound one unit below the ceiling leaves room
only for compulsory gains. The leading negative factor is free. -/
theorem joint_sharp (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (lower : 2*m + c₁ 0 ≤ lenExp p G₀ + lenExp p G₁ + 1) (n : ℕ) :
    D₀ n = c₁ (2*n+1) := by
  let N := max m (n+1)
  have sum := negative_sum pts h2 hρ hB hv he (show m ≤ N from le_max_left _ _)
  have budget := defect_budget pts h2 hρ hB hv he (Finset.range N)
  have le := negative_le_defect pts h2 hρ hB hv he
  refine le_antisymm (le_of_not_gt ?_) (le n)
  intro gt
  have lt : ∑ j ∈ Finset.range N, c₁ (2*j+1) < ∑ j ∈ Finset.range N, D₀ j :=
    Finset.sum_lt_sum (fun j _ => le j) ⟨n,Finset.mem_range.mpr
      ((Nat.lt_succ_self _).trans_le (le_max_right _ _)),gt⟩
  omega

theorem joint_steps (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (lower : 2*m + c₁ 0 ≤ lenExp p G₀ + lenExp p G₁ + 1) (n : ℕ) :
    M₀ (2*n+1) = M₀ (2*n) + c₀ (2*n) ∧
    M₀ (2*n+2) = M₀ (2*n+1) + c₁ (2*n+1) := by
  have h := peak_step pts h2 hρ hB hv he n
  rw [joint_sharp pts h2 hρ hB hv he lower] at h
  have lo := factor_bound pts h2 hρ hB hv he n
  have hi := negative_factor_bound pts h2 hρ hB hv he n
  omega

/-- Both parities, arbitrary prescribed maximizing support and finite exclusions. -/
theorem adjacent_of_joint (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (lower : 2*m + c₁ 0 ≤ lenExp p G₀ + lenExp p G₁ + 1)
    {s : Finset P} (ms : MaxThrough pts h2 hρ s) (avoid : Finset P) :
    ∃ r ∉ s ∪ avoid, MaxThrough pts h2 hρ (insert r s) := by
  have pos : 0 < ordExp p (κ s) := (show 0 < ordExp p (κ ∅) by omega).trans_le (ms ∅ (by simp))
  have use_step (δ : ℤ) (fs : AtSign s δ)
      (eq : M₀ (s.card+1) = M₀ s.card +
        invFactorExp p (strictGroup σ (∅ : Finset P) (-δ)) s.card) :
      ∃ r ∉ s ∪ avoid, MaxThrough pts h2 hρ (insert r s) := by
    obtain ⟨lo,⟨r,hr,er⟩,-⟩ := extension_peak pts h2 hρ hB hv fs ms pos avoid
    refine ⟨r,hr,fun t ht => (le_peak pts h2 hρ (ht.trans (Finset.card_insert_le _ _))).trans ?_⟩
    rw [eq,er,peak_eq pts h2 hρ ms]
    exact Nat.add_le_add_left lo _
  rcases Nat.even_or_odd s.card with hs | hs
  · apply use_step (-1) (.inl ⟨hs,rfl⟩)
    obtain ⟨n,hc⟩ := hs
    rw [hc,← two_mul,neg_neg]
    exact (joint_steps pts h2 hρ hB hv he lower n).1
  · apply use_step 1 (.inr ⟨hs,rfl⟩)
    obtain ⟨n,hc⟩ := hs
    rw [hc]
    exact (joint_steps pts h2 hρ hB hv he lower n).2

/-- The negative second factor is precisely the obstruction to
skipping the intermediate size, under the joint bound. -/
theorem universal_iff_negative (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (lower : 2*m + c₁ 0 ≤ lenExp p G₀ + lenExp p G₁ + 1) :
    (∀ N, UniversalSteps (m := m) pts h2 hρ N) ↔ c₁ 1 = 0 := by
  constructor
  · intro rule
    have zero := (universal_iff_defect pts h2 hρ hB hv he 1).mp (rule 1) 0 Nat.zero_lt_one
    exact (joint_sharp pts h2 hρ hB hv he lower 0).symm.trans zero
  intro zero N
  apply (universal_iff_defect pts h2 hρ hB hv he N).mpr
  intro n _
  rw [joint_sharp pts h2 hρ hB hv he lower]
  exact Nat.eq_zero_of_le_zero ((invFactorExp_antitone (p := p) (N := m+1)
    (fun x : G₁ => strict_kill x) (show 1 ≤ 2*n+1 by omega)).trans zero.le)

end TauTrack.Corners.InertTwists
