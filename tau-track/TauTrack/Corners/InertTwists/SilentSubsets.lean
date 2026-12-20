/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SupportRise

/-!
# Localization on every subset of a support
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

variable {b k : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

/-- It suffices to control each Selmer parent at the deleted prime.
The edge equality then gives zero localization for the child. -/
theorem subset_descent
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w : Finset P}
    (parent : ∀ t ⊂ w, κ t ∈ S → ∀ i ∈ w, L i.1 (κ t) = 0) :
    ∀ t ⊆ w, κ t ∈ S ∧ ∀ i ∈ t, L i.1 (κ t) = 0 := by
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht
    have hl (i : P) (hi : i ∈ t) : L i.1 (κ t) = 0 := by
      have h := Finset.erase_ssubset hi
      have hs := Finset.Subset.trans h.1 ht
      have hz := parent _ ⟨hs,fun hw => h.2 (Finset.Subset.trans ht hw)⟩ (ih _ h hs).1 i (ht hi)
      rw [← ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),
        (edge_order pts h2 hρ hi).1,ordExp_eq_zero_iff
          (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
      exact hz
    refine ⟨?_,hl⟩
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff]
    intro v
    by_cases h : v ∈ Sum.inl '' (↑(t.image (fun t => t.1.w)) : Set _)
    · obtain ⟨u,hu,rfl⟩ := h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      apply (condition_iff_unramified i.1 (good _ i.2) _).mpr
      rw [hl i hi]
      exact Submodule.zero_mem _
    exact ring_away pts h2 hρ hv t v h

theorem silent_subsets (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1))
    {w : Finset P} (zero : ∀ i ∈ w, L i.1 (κ ∅) = 0)
    (low : ∀ t ⊂ w, ordExp p (κ t) ≤ 1) :
    ∀ t ⊆ w, κ t ∈ S ∧ ∀ i ∈ t, L i.1 (κ t) = 0 := by
  apply subset_descent pts h2 hρ hv
  intro t ht ax i hi
  rcases Nat.even_or_odd t.card with ew | ow
  · obtain ⟨hx,nx⟩ := bottom_residual pts h2 hρ he
    have hy : κ t ∈ negSlice σ W p m 1 := ⟨ax,
      (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := m+1) _) _).mpr (low _ ht),fun _ hg => even_sign pts h2 hρ hg ew⟩
    obtain ⟨c,hc⟩ := negative_span small hx nx hy
    rw [hc,map_zsmul,zero _ hi,smul_zero]
  rw [fixed_zero_of_flat pts h2 hρ hB hv he flat ax
    (fun _ hg => odd_fixed pts h2 hρ hg ow),map_zero]

end TauTrack.Corners.InertTwists
