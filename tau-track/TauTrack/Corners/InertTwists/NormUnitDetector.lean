/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormUnitClass

/-!
# Detecting a nonzero secondary class by reducing the divided leading point

Reduce in the image of the original ring class point group. If the
divided leading term survives modulo p^(N-d) there, the secondary class
has nonzero singular localization. This certifies nonvanishing and
rules out Selmer membership at the same time.
The surviving quotient uses reductions of global points of the level,
not arbitrary geometric points. At d = N the quotient is trivial.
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

private theorem lift_from_quotient {A : Type*} [AddCommGroup A] (L : AddSubgroup A)
    {x y : A} {a m : ℕ} (h : a.Coprime m) (hy : y ∈ L) (he : y - a • x ∈ nsmulRange m) :
    ∃ v : A, x - m • v ∈ L := by
  let π := QuotientAddGroup.mk' L
  have hz : π y = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hy
  have hd : π x ∈ nsmulRange m := by
    apply (unit_mem h _).mp
    obtain ⟨w, hw⟩ := he
    refine ⟨-π w,?_⟩
    rw [nsmulAddMonoidHom_apply,smul_neg,← map_nsmul,show m • w = _ from hw,
      map_sub,hz,map_nsmul,zero_sub,neg_neg]
  obtain ⟨z,hz⟩ := hd
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective L z
  refine ⟨v,(QuotientAddGroup.eq_zero_iff _).mp ?_⟩
  change π (x - m • v) = 0
  rw [map_sub,map_nsmul,sub_eq_zero]
  exact hz.symm


theorem detect_at (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N d : ℕ} (hd : d ≤ N) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N) (hρ : RhoBarSurjective W p)
    (hcl : ¬p ∣ Nat.card (ClassGroup (𝓞 K)))
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁)) {q : KolyvaginPlacePowAway K W p N B₁} (hq : q ∈ s) :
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
    let Kw := q.1.w.adicCompletion K
    ∀ u : ((W⁄K)⁄(ringClassFieldOf K
          (kolyvaginConductor (s.map (kolyvaginPlacePowAwayEmb hN))))).toAffine.Point,
      p^d • u = normPoint H s s.card →
      (∀ _ : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw),
       ∀ _ : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic,
       ∀ v, (W⁄K).pointCoeffBaseChange (localization q.1.w)
         ((H.level s).incl (u - p^(N-d) • v)) ∉ redKernel ((W⁄K)⁄Kw)) →
    (W⁄K).pointRes (placeEmb (Sum.inl q.1.w)) (toPointH1 (W⁄K) (p^d) c) ≠ 0 ∧
      c ∉ (W⁄K).selmerGroup (placeEmb (K := K)) (p^d) ∧
      twice H s ∉ nsmulRange (p^d) ∧ powerTrace H s ∉ nsmulRange (p^d) := by
  intro H hpK hmN hAN h c Kw u hu detect
  have odd : 2 < p := by have := hp.out.two_le; omega
  have eq : (H.R s).card = Nat.card (ClassGroup (𝓞 K)) := card_deep hK hdiscr hp2 hN pts s
  have hc : (H.R s).card.Coprime p := by
    rw [eq]
    exact (hp.out.coprime_iff_not_dvd.mpr hcl).symm
  have hn : (W⁄K).pointRes (placeEmb (Sum.inl q.1.w)) (toPointH1 (W⁄K) (p^d) c) ≠ 0 := by
    obtain ⟨hi,he,g,_,hg,test⟩ := ring_at (d := d) hK hdiscr hp2 hN pts s hq
    let D := datum H s hp.out odd hd h (hAN s)
    obtain ⟨Q,hQ,hcmp⟩ := correction H s hp.out odd hd h (hAN s) u hu hq _ hg
    intro hz
    have hred := (test D hmN).mp hz
    change (W⁄K).pointCoeffBaseChange _ ((datum H s hp.out odd hd h (hAN s)).Q _) ∈ _ at hred
    rw [← hQ] at hred
    let L := ((redKernel ((W⁄K)⁄Kw)).comap
      ((W⁄K).pointCoeffBaseChange (localization q.1.w))).comap (H.level s).incl
    obtain ⟨v,hv⟩ := lift_from_quotient L (hc.pow_right (N-d)) hred hcmp
    exact detect hi he v hv
  have ns : c ∉ (W⁄K).selmerGroup (placeEmb (K := K)) (p^d) := by
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff]
    exact fun hz => hn (hz _)
  have nz : c ≠ 0 := fun hz => ns (hz.symm ▸ zero_mem _)
  have ht := (not_congr (secondary_zero H s hp.out odd hd h (hAN s) hmN)).mp nz
  exact ⟨hn,ns,ht,(not_congr (powerTrace_iff H s hp.out odd hd ⟨q,hq⟩ hc h)).mp ht⟩

end SecondTrace
end TauTrack.Corners.InertTwists
