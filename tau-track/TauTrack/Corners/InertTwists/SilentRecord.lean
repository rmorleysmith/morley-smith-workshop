/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EvenRecord

/-!
# The remaining even obstruction when the negative layer is small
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


/-- If the negative layer killed by p has fewer than p² elements, a
strict even record has only zero odd derivatives inside its support.
The whole record then lies in Selmer and vanishes on the support. -/
theorem silent_record (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w : Finset P} (hw : RecordAt pts h2 hρ w b) (ew : Even w.card) (hb : 0 < b)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) :
    (∀ t : Finset P, t ⊂ w → Odd t.card → κ t = 0) ∧
      κ w ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1)) ∧
      ∀ i ∈ w, locAtPow W p (m+1) i.1 (κ w) = 0 := by
  have hn : ¬ HasAncestor pts h2 hρ w (-1) := by
    intro ha
    have h := even_record_lower pts h2 hρ hB hv hw ew (k := b-1)
      (fun t ht => (hw.2.2 _ ht).trans (by omega)) ha
    rw [show b-(b-1) = 1 by omega,mul_one] at h
    exact small h
  have hz (t : Finset P) (ht : t ⊂ w) (ft : AtSign t (-(-1))) : κ t = 0 := by
    have h : ordExp p (κ t) ≤ 0 := le_of_not_gt fun he => hn ⟨t,ht,ft,he⟩
    simpa using (pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ t)) 0).mpr h
  have hl (i : P) (hi : i ∈ w) : locAtPow W p (m+1) i.1 (κ w) = 0 := by
    have ht := hz _ (Finset.erase_ssubset hi) (AtSign.erase (δ := -1) (.inl ⟨ew,rfl⟩) hi)
    have h : ordExp p (locAtPow W p (m+1) i.1 (κ w)) ≤ 0 := by
      rw [(edge_order pts h2 hρ hi).1, ht,map_zero,← pow_nsmul_eq_zero_iff_ordExp_le
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _) 0]
      rw [smul_zero]
    simpa using (pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _) 0).mpr h
  refine ⟨fun t ht ho => hz t ht (.inr ⟨ho,by decide⟩),?_,hl⟩
  rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff]
  intro v
  by_cases h : v ∈ Sum.inl '' (↑(w.image (fun t => t.1.w)) : Set _)
  · obtain ⟨u,hu,rfl⟩ := h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    apply (condition_iff_unramified i.1 (good _ i.2) _).mpr
    rw [hl i hi]
    exact Submodule.zero_mem _
  exact ring_away pts h2 hρ hv w v h

end TauTrack.Corners.InertTwists
