/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormUnit
import TauTrack.Corners.InertTwists.NormSelmer

/-!
# The class number and the two possible outcomes at a support

The auxiliary class number counts the representatives at every
ring class level. When it is a unit, one powered transversal suffices.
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

omit [IsGalois ℚ K] [IsTotallyComplex K] in
theorem card_transversal {ι : Type*} (hK : Module.finrank ℚ K = 2)
    (prim : ι → ℕ) [∀ q, NeZero (prim q)] (s : Finset ι) :
    (ringClassTransversal K prim s).card = Nat.card (ClassGroup (𝓞 K)) := by
  let f := fun γ : AbelianGal K (ringClassFieldOf K 1) =>
    (AbelianGal.mulEquiv K (ringClassFieldOf K (conductorOf prim s))).symm
      (AlgEquiv.restrictNormalHom (ringClassFieldOf K (conductorOf prim s)) (ringClassBaseSection K γ))
  have hin : Function.Injective f := by
    intro a b e
    have e' := congrArg (abelianGalProj (ringClassFieldOf_le hK (one_dvd (conductorOf prim s)))) e
    unfold f at e'
    rwa [abelianGalProj_restrictNormalHom, abelianGalProj_restrictNormalHom,
      restrictNormalHom_ringClassBaseSection, restrictNormalHom_ringClassBaseSection] at e'
  let : Finite (AbelianGal K (ringClassFieldOf K 1)) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let : Fintype (AbelianGal K (ringClassFieldOf K 1)) := Fintype.ofFinite _
  have eq : ringClassTransversal K prim s = Finset.univ.image f := by
    ext
    simp only [mem_ringClassTransversal_iff,Finset.mem_image,Finset.mem_univ,true_and,f]
  rw [eq,Finset.card_image_of_injective _ hin,Finset.card_univ,← Nat.card_eq_fintype_card,
    Nat.card_congr (AbelianGal.mulEquiv K (ringClassFieldOf K 1)).toEquiv,
    ← Nat.card_congr (ringClassArtinEquiv (intAddMulOrder K 1)).toEquiv,card_pic_intAddMulOrder_one]

theorem card_deep (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁)) :
    ((deepHeegnerSystem hK hdiscr hp2 hN pts).R s).card = Nat.card (ClassGroup (𝓞 K)) :=
  card_transversal hK (kolyvaginPrime K W p B₁) (s.map (kolyvaginPlacePowAwayEmb hN))

/-- At d = 1 the first alternative is primitivity. More generally this tests
the leading point at any d ≤ N. Only in the second alternative is the
secondary class defined. Its nonvanishing is an additional finite test. -/
theorem primitive_or_secondary (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N d : ℕ} (hd : d ≤ N) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N) (hρ : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁)) (hs : s.Nonempty) :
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
    (normPoint H s s.card ∉ nsmulRange (p^d) ∧ H.derivativePoint s ∉ nsmulRange (p^d)) ∨
    ∃ h : normPoint H s s.card ∈ nsmulRange (p^d),
    let c := secondary H s hp.out (by have := hp.out.two_le; omega) hd h (hAN s) hmN
    (c ≠ 0 ↔ twice H s ∉ nsmulRange (p^d)) ∧
    (¬p ∣ Nat.card (ClassGroup (𝓞 K)) →
      (twice H s - Nat.card (ClassGroup (𝓞 K)) • powerTrace H s ∈ nsmulRange (p^d)) ∧
      (c ≠ 0 ↔ powerTrace H s ∉ nsmulRange (p^d))) := by
  intro H hpK hmN hAN
  by_cases h : normPoint H s s.card ∈ nsmulRange (p^d)
  · refine Or.inr ⟨h,?_⟩
    have odd : 2 < p := by have := hp.out.two_le; omega
    have hz := not_congr (secondary_zero H s hp.out odd hd h (hAN s) hmN)
    refine ⟨hz,fun hcl => ?_⟩
    have eq : (H.R s).card = Nat.card (ClassGroup (𝓞 K)) := card_deep hK hdiscr hp2 hN pts s
    have hu : (H.R s).card.Coprime p := by
      rw [eq]
      exact (hp.out.coprime_iff_not_dvd.mpr hcl).symm
    have he := powerTrace_compare H s hp.out odd hd hs hu h
    rw [eq] at he
    exact ⟨he,hz.trans (not_congr (powerTrace_iff H s hp.out odd hd hs hu h))⟩
  · refine Or.inl ⟨h,?_⟩
    rwa [range_lower hd (normPoint_leading H s),range_signed] at h

end SecondTrace
end TauTrack.Corners.InertTwists
