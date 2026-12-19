/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormRingAt
import TauTrack.Corners.InertTwists.NormCorrection

/-!
# A finite criterion for a nonzero secondary Selmer class

All variable point calculations on the right take place at the original
ring class level. There is no choice of inertia lift in the criterion.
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

namespace SecondTrace
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 5000

theorem nonzero_selmer_iff (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N d : ℕ} (hd : d ≤ N) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N) (hρ : RhoBarSurjective W p)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p ^ d) w)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁)) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    have hmN : IsUnit ((p ^ d : ℕ) : K) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero d hp.out.ne_zero)).isUnit
    let hAN : ∀ (t : Finset (KolyvaginPlacePowAway K W p N B₁)),
        ∀ a : ((W⁄K)⁄(ringClassFieldOf K
          (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))).toAffine.Point,
          p ^ d • a = 0 → a = 0 :=
      fun t a ha ↦ nsmul_pow_eq_zero_of_nsmul_eq_zero
        (torsion_eq_zero_of_isAbelianGalois hp2 hK hρ hpK
          (ringClassFieldOf K (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))) d a ha
    ∀ h : normPoint H s s.card ∈ nsmulRange (p^d),
    let c := secondary H s hp.out (by have := hp.out.two_le; omega) hd h (hAN s) hmN
    c ≠ 0 ∧ c ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^d) ↔
      twice H s ∉ nsmulRange (p^d) ∧
      ∀ q ∈ s, let Kw := q.1.w.adicCompletion K
        ∃ _ : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw),
        ∃ _ : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic,
        ∃ Q : ((W⁄K)⁄(ringClassFieldOf K
          (kolyvaginConductor (s.map (kolyvaginPlacePowAwayEmb hN))))).toAffine.Point,
          p^d • Q = H.σ s q • twice H s - twice H s ∧
          (W⁄K).pointCoeffBaseChange (localization q.1.w) ((H.level s).incl Q) ∈
            redKernel ((W⁄K)⁄Kw) := by
  intro H hpK hmN hAN h c
  have odd : 2 < p := by have := hp.out.two_le; omega
  let D := datum H s hp.out odd hd h (hAN s)
  have hz : c = 0 ↔ twice H s ∈ nsmulRange (p^d) :=
    secondary_zero H s hp.out odd hd h (hAN s) hmN
  rw [ne_eq,hz,mem_selmerGroup_iff,mem_shafarevichTateGroup_iff]
  apply and_congr_right
  intro _
  have local_test (q) (hq : q ∈ s) :
      (W⁄K).pointRes (placeEmb (Sum.inl q.1.w)) (toPointH1 (W⁄K) (p^d) c) = 0 ↔
      let Kw := q.1.w.adicCompletion K
      ∃ _ : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw),
      ∃ _ : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic,
      ∃ Q : ((W⁄K)⁄(ringClassFieldOf K
        (kolyvaginConductor (s.map (kolyvaginPlacePowAwayEmb hN))))).toAffine.Point,
        p^d • Q = H.σ s q • twice H s - twice H s ∧
        (W⁄K).pointCoeffBaseChange (localization q.1.w) ((H.level s).incl Q) ∈
          redKernel ((W⁄K)⁄Kw) := by
    obtain ⟨hi,he,g,_,hg,test⟩ := ring_at (d := d) hK hdiscr hp2 hN pts s hq
    let τ := absoluteGaloisGroupMap (localization q.1.w) g
    obtain ⟨Q,hQ⟩ := (H.level s).exists_incl_eq _ (D.smul_Q τ)
    have eq := D.nsmul_Q τ
    have e : (H.level s).res τ = H.σ s q := hg
    rw [← hQ,← map_nsmul,← (H.level s).incl_smul,← map_sub,e] at eq
    have v := (H.level s).incl_injective eq
    have iff := test D hmN
    change _ ↔ (W⁄K).pointCoeffBaseChange _ (D.Q τ) ∈ _ at iff
    rw [← hQ] at iff
    refine ⟨fun z => ⟨hi,he,Q,v,iff.mp z⟩,?_⟩
    rintro ⟨_,_,R,hR,red⟩
    have same : R = Q := sub_eq_zero.mp (hAN s _ (by rw [smul_sub,hR,v,sub_self]))
    subst R
    exact iff.mpr red
  constructor
  · exact fun glob q hq => (local_test q hq).mp (glob _)
  intro close v
  have away := ring_away hK hdiscr hd hp2 hN hρ hloc pts s h
  by_cases hv : v ∈ Sum.inl '' ((s.image (fun ℓ ↦ ℓ.1.w) : Finset _) : Set _)
  · obtain ⟨w,hw,rfl⟩ := hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    exact (local_test q hq).mpr (close q hq)
  exact away v hv

end SecondTrace
end TauTrack.Corners.InertTwists
