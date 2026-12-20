/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.DetectDuality
public import TauTrack.Corners.InertTwists.TraceInertia
public import TauTrack.Corners.InertTwists.LocalWitness

/-!
# A trace witness on the curve over a finite residue field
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

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open private good_over_completion from TauTrack.Corners.InertTwists.TraceInertia
variable {K : Type} [Field K] [NumberField K]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}

/-- A test in the finite residue group of the quadratic field. -/
def ResidueMiss (p n : ℕ) (w : HeightOneSpectrum (𝓞 K))
    (Y : (W⁄K).toAffine.Point) : Prop :=
  let F := w.adicCompletion K
  let C := (W⁄K)⁄F
  ∃ _ : IsIntegral 𝒪[F] C, ∃ _ : (integralModel 𝒪[F] C).IsElliptic,
    letI : (integralModel (valuation F).valuationSubring C.toAffine).IsElliptic :=
      inferInstanceAs ((integralModel 𝒪[F] C).IsElliptic)
    ∀ Q, p^n • Q ≠ Affine.Point.reductionHom (valuation F) ((W⁄K).toAffine.pointMap F Y)

omit [W.IsElliptic] in
theorem residue_miss_iff (i : KolyvaginPlacePow K W p (m+1)) (good : HasGoodReductionAt W i.v)
    (Y : (W⁄K).toAffine.Point) :
    ResidueMiss p (m+1) i.w Y ↔
    ∀ Q, p^(m+1) • Q ≠ (W⁄K).toAffine.pointMap (i.w.adicCompletion K) Y := by
  let F := i.w.adicCompletion K
  let C := (W⁄K)⁄F
  constructor
  · rintro ⟨hI,hE,test⟩ Q eq
    have : (integralModel (valuation F).valuationSubring C.toAffine).IsElliptic := hE
    apply test (Affine.Point.reductionHom (W := C.toAffine) (valuation F) Q)
    rw [← map_nsmul,eq]
  intro localTest
  obtain ⟨hI,hE⟩ := good_over_completion W i.w
    (by rwa [HeightOneSpectrum.under_eq_iff_liesOver.mpr i.liesOver])
  refine ⟨hI,hE,fun Q eq => ?_⟩
  have hpF : (p : 𝓀[F]) ≠ 0 := by
    let := i.w.finitePadicExtension
    let l := Rat.HeightOneSpectrum.primesEquiv (i.w.under (𝓞 ℚ))
    have : Fact (l : ℕ).Prime := ⟨l.prop⟩
    have hchar := charP_residueField F (l : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[F] (l : ℕ) p).not.mpr i.isKolyvagin.not_dvd
  have hn : ((p^(m+1) : ℕ) : 𝓀[F]) ≠ 0 := by push_cast; exact pow_ne_zero _ hpF
  obtain ⟨R,hR⟩ := exists_nsmul_eq_of_reductionHom_mem_nsmul C hn
    (P := (W⁄K).toAffine.pointMap F Y) ⟨Q,eq⟩
  exact localTest R hR

variable [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

theorem detects_iff_residue (i : KolyvaginPlacePowAway K W p (m+1) B) :
    locAtPow W p (m+1) i.1 (ringClassKappa pts h2 hρ ∅) ≠ 0 ↔
    ResidueMiss p (m+1) i.1.w Y := by
  rw [residue_miss_iff i.1 (good _ i.2)]
  have hu : IsUnit ((p^(m+1) : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)).isUnit
  have eq : ringClassKappa (m := m) pts h2 hρ ∅ = (W⁄K).kummerMap (p^(m+1)) hu Y := by
    unfold ringClassKappa
    dsimp only
    exact HeegnerSystem.kappa_empty_eq_kummerMap _ _ _
      (deepHeegnerSystem_basePointCoeff_yK hK hd h2 (Nat.succ_pos m) pts)
  rw [eq]
  change (W⁄K).torsionRes (localization i.1.w) (p^(m+1))
    ((W⁄K).kummerMap (p^(m+1)) hu Y) ≠ 0 ↔ _
  rw [torsionRes_kummerMap,ne_eq,WeierstrassCurve.kummerMap_eq_zero_iff,not_exists]

end TauTrack.Corners.InertTwists
