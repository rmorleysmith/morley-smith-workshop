/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.AdjacentLower

/-!
# The quadratic count detects every missed adjacent peak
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

local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

local notation "c₀" => invFactorExp p G₀
local notation "c₁" => invFactorExp p G₁
local notation "D₀" => peakDefect (m := m) pts h2 hρ
local notation "ll" => lenExp p G₀ + lenExp p G₁

open TauCeti.AddCommGroup

/-- For an endpoint beyond the length bounds, the peak controls
the entire quadratic Selmer count. No extension hypothesis. -/
theorem signed_peak_bound (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {n : ℕ} (hn : m ≤ n) :
    ll ≤ m+1 + 2*(M₀ (2*n)-1) := by
  have sum := negative_sum pts h2 hρ hB hv he hn
  have eq := selmer_account pts h2 hρ hB hv he hn
  have le : ∑ j ∈ Finset.range n, c₁ (2*j+1) ≤ ∑ j ∈ Finset.range n, D₀ j :=
    Finset.sum_le_sum (fun j _ => negative_le_defect pts h2 hρ hB hv he j)
  have top := invFactorExp_le_modulus (p := p) (N := m+1) (fun x : G₁ => strict_kill x) 0
  omega

/-- One unit of slack still forces each compulsory gain before
the endpoint. This includes the case of a peak below full order. -/
theorem signed_peak_steps (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {n : ℕ} (hn : m ≤ n) (lower : m+1+2*(M₀ (2*n)-1) ≤ ll + 1)
    {a : ℕ} (ha : a < n) :
    M₀ (2*a+1) = M₀ (2*a) + c₀ (2*a) ∧
    M₀ (2*a+2) = M₀ (2*a+1) + c₁ (2*a+1) := by
  have sharp : D₀ a = c₁ (2*a+1) := by
    have sum := negative_sum pts h2 hρ hB hv he hn
    have eq := selmer_account pts h2 hρ hB hv he hn
    have le := negative_le_defect pts h2 hρ hB hv he
    refine le_antisymm (le_of_not_gt ?_) (le a)
    intro gt
    have lt : ∑ j ∈ Finset.range n, c₁ (2*j+1) < ∑ j ∈ Finset.range n, D₀ j :=
      Finset.sum_lt_sum (fun j _ => le j) ⟨a,Finset.mem_range.mpr ha,gt⟩
    have top := invFactorExp_le_modulus (p := p) (N := m+1) (fun x : G₁ => strict_kill x) 0
    omega
  have e := peak_step pts h2 hρ hB hv he a
  rw [sharp] at e
  have lo := factor_bound pts h2 hρ hB hv he a
  have hi := negative_factor_bound pts h2 hρ hB hv he a
  omega

theorem adjacent_of_peak_count (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {n : ℕ} (hn : m ≤ n) (lower : m+1+2*(M₀ (2*n)-1) ≤ ll + 1) :
    AdjacentThrough (m := m) pts h2 hρ (2*n) := by
  intro s hs ms
  have pos : 0 < ordExp p (κ s) := (show 0 < ordExp p (κ ∅) by omega).trans_le (ms ∅ (by simp))
  obtain ⟨δ,fs,step⟩ : ∃ δ : ℤ, AtSign s δ ∧ M₀ (s.card+1) = M₀ s.card +
      invFactorExp p (strictGroup σ (∅ : Finset P) (-δ)) s.card := by
    rcases Nat.even_or_odd s.card with ev | od
    · refine ⟨-1,.inl ⟨ev,rfl⟩,?_⟩
      obtain ⟨j,hj⟩ := ev
      rw [hj,← two_mul,neg_neg]
      exact (signed_peak_steps pts h2 hρ hB hv he hn lower (a := j) (by omega)).1
    refine ⟨1,.inr ⟨od,rfl⟩,?_⟩
    obtain ⟨j,hj⟩ := od
    rw [hj]
    exact (signed_peak_steps pts h2 hρ hB hv he hn lower (a := j) (by omega)).2
  obtain ⟨lo,⟨r,hr,er⟩,-⟩ := extension_peak pts h2 hρ hB hv fs ms pos ∅
  refine ⟨r,fun h => hr (Finset.mem_union_left _ h),
    fun t ht => (le_peak pts h2 hρ (ht.trans (Finset.card_insert_le _ _))).trans ?_⟩
  rw [step,er,peak_eq pts h2 hρ ms]
  exact Nat.add_le_add_left lo _

end TauTrack.Corners.InertTwists
