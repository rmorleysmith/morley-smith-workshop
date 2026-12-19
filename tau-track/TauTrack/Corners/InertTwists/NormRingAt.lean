/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormRingDescent
import TauTrack.Corners.InertTwists.RayGood
import TauTrack.Corners.InertTwists.RingAnnihilator

/-!
# One local test at each conductor prime

Use the decomposition argument of RingAnnihilator.deep_local_kill.
Only the inertia generator and good reduction are needed here.
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

open TauCeti.Multiquadratic MonoidAlgebra IsLocalRing ValuativeRel

open private good_over_completion from TauTrack.Corners.InertTwists.TraceInertia

namespace SecondTrace
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 5000

theorem ring_at (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N d : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁))
    {q : KolyvaginPlacePowAway K W p N B₁} (hq : q ∈ s) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    let Kw := q.1.w.adicCompletion K
    let ρ := localization q.1.w
    ∃ _ : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw),
    ∃ _ : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic,
    ∃ g ∈ separableClosureInertiaSubgroup Kw,
      (H.level s).res (absoluteGaloisGroupMap ρ g) = H.σ s q ∧
      ∀ {P : (W⁄K).PointCoeff} (D : DescentDatum (H.level s).N (p^d) P)
        (hu : IsUnit ((p^d : ℕ) : K)),
      (W⁄K).pointRes (placeEmb (Sum.inl q.1.w)) (toPointH1 (W⁄K) (p^d) (D.kappa hu)) = 0 ↔
        (W⁄K).pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ g)) ∈ redKernel ((W⁄K)⁄Kw) := by
  intro H Kw ρ
  have hv := HeightOneSpectrum.under_eq_iff_liesOver.mpr q.1.liesOver
  obtain ⟨hi,he⟩ := good_over_completion W q.1.w (by rw [hv]; exact hgood _ q.2)
  let emb := kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p) (B₁ := B₁) hN
  let prim := kolyvaginPrime K W p B₁
  have hprim_p := kolyvaginPrime_prime (K := K) (W := W) (p := p) (B₁ := B₁)
  have hprim_inj := kolyvaginPrime_injective (K := K) (W := W) (p := p) (B₁ := B₁) hK
  have hplace := kolyvaginPlace_asIdeal_eq (K := K) (W := W) (p := p) (B₁ := B₁) hK
  have hram : ∃ g ∈ separableClosureInertiaSubgroup Kw,
      (H.level s).res (absoluteGaloisGroupMap (localization q.1.w) g) = H.σ s q :=
    exists_mem_inertia_res_eq_ringClassGen hK hdiscr (W⁄K) hprim_p hprim_inj
      (fun ℓ ↦ ℓ.1.w) hplace (s.map emb) (Finset.mem_map_of_mem emb hq) (localization q.1.w)

  obtain ⟨g,hg,hr⟩ := hram
  refine ⟨hi,he,g,hg,hr,?_⟩
  intro P D hu
  have hres : (p : 𝓀[Kw]) ≠ 0 := by
    let := HeightOneSpectrum.finitePadicExtension q.1.w
    set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) q.1.w)
    have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
    have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr q.1.isKolyvagin.not_dvd
  have hn : ((p^d : ℕ) : 𝓀[Kw]) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hres
  have cyc : ∀ h ∈ separableClosureInertiaSubgroup Kw, ∃ j : ℤ,
      (absoluteGaloisGroupMap ρ (g ^ j))⁻¹ * absoluteGaloisGroupMap ρ h ∈ (H.level s).N := by
    intro h _
    obtain ⟨j,hj⟩ := relative_zpow hK hdiscr (W⁄K) hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w)
      hplace (s.map emb) (Finset.mem_map_of_mem emb hq)
      (absoluteGaloisGroupMap (localization q.1.w) g)
      (absoluteGaloisGroupMap (localization q.1.w) h) hr
      (kolyvagin_localGalois_le_erase hK (s.map emb) (emb q) h)
    exact ⟨j, by rw [map_zpow]; exact hj⟩

  rw [← mem_siteKummer_iff]
  unfold siteLoc siteKummer
  rw [WeierstrassCurve.ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology _ _ hn,
    unramified_iff_red_Q ρ D hu hn hg cyc]
  exact QuotientAddGroup.eq_zero_iff _

end SecondTrace
end TauTrack.Corners.InertTwists
