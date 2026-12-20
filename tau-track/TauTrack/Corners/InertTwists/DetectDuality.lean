/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ResidualDuality

/-!
# Exact one-place comparison from simultaneous detection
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


/-- Detect a rational residual class and the Heegner bottom at the
same place, with admissibility at the original working depth. -/
theorem detect_residual (hB : B.Finite)
    (x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p)) :
    ∃ i : P, ordExp p (L i.1 (κ ∅)) = ordExp p (κ ∅) ∧
      (siteLoc W p i.1.v x = 0 → x = 0) := by
  suffices ∀ y : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff (p^1)),
      ∃ i : P, ordExp p (L i.1 (κ ∅)) = ordExp p (κ ∅) ∧
        (siteLoc W (p^1) i.1.v y = 0 → y = 0) by
    rw [pow_one] at this
    exact this x
  intro y
  have hn : 1 ≤ m+1 := Nat.succ_pos m
  let c := W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^(m+1)) (h1PowIncl W hn y)
  obtain ⟨i,hi,loc⟩ := detect_fixed_bottom pts h2 hρ hB (x := c)
    (fun g _ => galoisConj_torsionRes_sepEquiv σ W _ g _)
  refine ⟨i,hi,fun hz => ?_⟩
  have zero : L i.1 c = 0 := site_zero_tower W p i.1.v σ i.1.w hn hz
  have e : c = 0 := by
    rw [← ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) c),← loc]
    exact (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _)).mpr zero
  apply h1PowIncl_injective_of_torsion_eq_zero W hn (no_rational_torsion W h2 hρ)
  rw [map_zero]
  exact torsionRes_sepEquiv_injective_pow hK σ W h2 (m+1) (e.trans (map_zero _).symm)

/-- In the absence of ordinary rational classes, every nonzero
singleton certifies the strict versus relaxed comparison at its site. -/
theorem duality_of_singleton (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (triv : ¬ ∃ y ∈ selmerSpace W p, y ≠ 0)
    {i : P} (ne : κ {i} ≠ 0) : SiteDuality W p i.1.v :=
  ((rational_site_plane p i.1 (good _ i.2)).residual_iff.mp
    (residual_of_singleton pts h2 hρ hv ne)).resolve_right triv

/-- A nonzero bottom at the working depth suffices for exact
comparison at a prime detecting that bottom. -/
theorem exists_site_duality (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (ne : κ ∅ ≠ 0) :
    ∃ i : P, ordExp p (L i.1 (κ ∅)) = ordExp p (κ ∅) ∧ SiteDuality W p i.1.v := by
  by_cases ord : ∃ y ∈ selmerSpace W p, y ≠ 0
  · obtain ⟨y,hy,ny⟩ := ord
    obtain ⟨i,hi,read⟩ := detect_residual pts h2 hρ (m := m) hB y
    exact ⟨i,hi,(rational_site_plane p i.1 (good _ i.2)).duality_of_reading
      (isSelmerAway_of_mem_selmerSpace _ hy) (fun e => ny (read e))⟩
  obtain ⟨i,_,hi⟩ := detect_fresh pts h2 hρ hB (∅ : Finset P) ∅
  have det : L i.1 (κ ∅) ≠ 0 := by
    rw [ne_eq,← ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),hi,ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := m+1) _)]
    exact ne
  exact ⟨i,hi,((rational_site_plane p i.1 (good _ i.2)).residual_iff.mp
    (residual_of_bottom pts h2 hρ hv det)).resolve_right ord⟩

end TauTrack.Corners.InertTwists
