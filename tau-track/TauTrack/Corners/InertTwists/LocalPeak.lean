/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictInterlace

/-!
# An extension bound uniform in the choice of maximizing support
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

theorem extension_peak (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (ms : MaxThrough pts h2 hρ s)
    (pos : 0 < ordExp p (κ s)) (avoid : Finset P) :
    invFactorExp p (strictGroup σ (∅ : Finset P) (-δ)) s.card ≤ expExp p (strictGroup σ s (-δ)) ∧
    (∃ r ∉ s ∪ avoid, ordExp p (κ (insert r s)) =
      ordExp p (κ s) + expExp p (strictGroup σ s (-δ))) ∧
    ∀ j ∉ s, ordExp p (κ (insert j s)) ≤ ordExp p (κ s) + expExp p (strictGroup σ s (-δ)) := by
  obtain ⟨k,es⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have hd : -δ * -δ = 1 := by rcases fs with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> decide
  let a := expExp p (strictGroup σ s (-δ))
  have bound : ∀ j ∉ s, ordExp p (κ (insert j s)) ≤ k+1+a := by
    simpa only [Finset.union_empty] using
      (strict_gain pts h2 hρ hB hv fs es ms ∅ a).mp (strict_exponent.mp le_rfl)
  rw [es]
  refine ⟨strict_interlace (hK := hK) h2 good s hd,?_,bound⟩
  by_cases h : a = 0
  · obtain ⟨r,hr,hx⟩ := detect_fresh pts h2 hρ hB s avoid
    have hrs : r ∉ s := fun m => hr (Finset.mem_union_left _ m)
    refine ⟨r,hr,le_antisymm (bound _ hrs) ?_⟩
    change k+1+a ≤ _
    rw [h,Nat.add_zero,← Nat.succ_eq_add_one,← es,← hx]
    exact (grow_singular pts h2 hρ hrs).1
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero h
  have miss : ¬ ∀ r ∉ s ∪ avoid, ordExp p (κ (insert r s)) ≤ k+1+b := by
    rw [← strict_gain pts h2 hρ hB hv fs es ms,← strict_exponent]
    change ¬ a ≤ b
    omega
  push Not at miss
  obtain ⟨r,hr,hx⟩ := miss
  exact ⟨r,hr,le_antisymm (bound r (fun h => hr (Finset.mem_union_left _ h))) (by
    change k+1+a ≤ _
    omega)⟩

/-- Sufficient to force *every* even maximizer of this size to
reach through the next two levels. The prime can avoid a finite set. -/
theorem reaches_of_factor (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (ms : MaxThrough pts h2 hρ s)
    (pos : 0 < ordExp p (κ s))
    (enough : M₀ (s.card+2) ≤ M₀ s.card + c₀ s.card) (avoid : Finset P) :
    ∃ r ∉ avoid, Reaches pts h2 hρ s r := by
  obtain ⟨lo,⟨r,hr,er⟩,-⟩ := extension_peak pts h2 hρ hB hv (δ := -1)
    (.inl ⟨hs,rfl⟩) ms pos avoid
  rw [neg_neg] at lo er
  refine ⟨r,fun h => hr (Finset.mem_union_right _ h),fun h => hr (Finset.mem_union_left _ h),
    fun t ht => (le_peak pts h2 hρ ht).trans (enough.trans ?_)⟩
  rw [peak_eq pts h2 hρ ms,er]
  exact Nat.add_le_add_left lo _

theorem factor_bound (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (n : ℕ) :
    M₀ (2*n) + c₀ (2*n) ≤ M₀ (2*n+1) := by
  obtain ⟨s,hc,ms⟩ := exists_level_max (m := m) pts h2 hρ hB (2*n)
  have pos : 0 < ordExp p (κ s) := (show 0 < ordExp p (κ ∅) by omega).trans_le (ms ∅ (by simp))
  obtain ⟨lo,⟨r,hr,er⟩,-⟩ := extension_peak pts h2 hρ hB hv (δ := -1)
    (.inl ⟨by rw [hc]; exact even_two_mul n,rfl⟩) ms pos ∅
  rw [neg_neg] at lo er
  rw [← hc,peak_eq pts h2 hρ ms]
  exact (Nat.add_le_add_left lo _).trans (er.ge.trans
    (le_peak pts h2 hρ (Finset.card_insert_le _ _)))

end TauTrack.Corners.InertTwists
