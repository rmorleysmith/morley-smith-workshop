/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormSelmer
import TauTrack.Corners.InertTwists.DefiniteLocal

/-!
# Exact detection of the secondary point at a fresh Kolyvagin place

The split local Kummer calculation works for any fresh inert site.
Simultaneous detection of the two conjugation components then chooses
one site retaining the whole order. The divisibility test is in the
finite residue group, with no hypothesis on the auxiliary class number.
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

/-- A test on the local point after reduction. -/
def ResidueDivisible {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (E : WeierstrassCurve L)
    [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    (m : ℕ) (P : E.toAffine.Point) : Prop :=
  letI : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
  ∃ y, m • y = Affine.Point.reductionHom (valuation L) P

theorem residue_iff {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (E : WeierstrassCurve L) [E.IsElliptic]
    [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    {m : ℕ} (hres : (m : 𝓀[L]) ≠ 0) (hm : IsUnit (m : L)) (P : E.toAffine.Point) :
    E.kummerMap m hm P = 0 ↔ ResidueDivisible E m P := by
  rw [WeierstrassCurve.kummerMap_eq_zero_iff]
  refine ⟨?_,fun h => exists_nsmul_eq_of_reductionHom_mem_nsmul E hres h⟩
  rintro ⟨Q,rfl⟩
  have : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
  exact ⟨_,(map_nsmul (Affine.Point.reductionHom (valuation L)) _ _).symm⟩

private theorem split_fresh (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N d : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N)
    (hd1 : 1 ≤ d)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁)) (i : KolyvaginPlacePow K W p d)
    (hv : i.v ∉ B₁) (hf : ∀ q ∈ s, q.1.v ≠ i.v) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    ∀ g : AbsoluteGaloisGroup (i.w.adicCompletion K),
      absoluteGaloisGroupMap (localization i.w) g ∈ (H.level s).N := by
  intro H g
  let emb := kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p) (B₁ := B₁) hN
  let j : KolyvaginPlaceAway K W p B₁ := ⟨i.toKolyvaginPlace hd1,hv⟩
  have hj : j ∉ s.map emb := by
    intro hm
    obtain ⟨q,hq,hj⟩ := Finset.mem_map.mp hm
    exact hf q hq (congrArg (fun a => a.1.v) hj)
  have hz := kolyvagin_localGalois_le_erase hK (s.map emb) j g
  rw [Finset.erase_eq_of_notMem hj] at hz
  exact hz

theorem fresh (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N d : ℕ} (hd : d ≤ N) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N) (hρ : RhoBarSurjective W p)
    (hd1 : 1 ≤ d)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁)) (hB : B₁.Finite)
    {T : Set (HeightOneSpectrum (𝓞 ℚ))} (hT : T.Finite) :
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
    ∃ i : KolyvaginPlacePow K W p d, i.v ∉ T ∧ i.v ∉ B₁ ∧ (∀ q ∈ s, q.1.v ≠ i.v) ∧
      let Kw := i.w.adicCompletion K
      let E := (W⁄K)⁄Kw
      ∃ _ : IsIntegral 𝒪[Kw] E,
      ∃ _ : (integralModel 𝒪[Kw] E).IsElliptic,
      ∃ P : E.toAffine.Point, E.basePointCoeff P =
        (W⁄K).pointCoeffBaseChange (localization i.w) ((H.level s).incl (twice H s)) ∧
        (twice H s ∈ nsmulRange (p^d) ↔ ResidueDivisible E (p^d) P) ∧
        ∀ e : ℕ, p^e • c = 0 ↔ ResidueDivisible E (p^d) (p^e • P) := by
  intro H hpK hmN hAN h c
  have odd : 2 < p := by have := hp.out.two_le; omega
  let D := datum H s hp.out odd hd h (hAN s)
  obtain ⟨i,hi,ho⟩ := Definite.detect_raw hK hp2 hd1 hρ c
    ((hT.union hB).union (s.finite_toSet.image (fun q => q.1.v)))
  have hv : i.v ∉ B₁ := fun hv => hi (.inl (.inr hv))
  have hf (q) (hq : q ∈ s) : q.1.v ≠ i.v := fun eq => hi (.inr ⟨q,hq,eq⟩)
  refine ⟨i,fun ht => hi (.inl (.inl ht)),hv,hf,?_⟩
  intro Kw E
  obtain ⟨hi₀,he⟩ := good_over_completion W i.w
    (by rw [HeightOneSpectrum.under_eq_iff_liesOver.mpr i.liesOver]; exact hgood _ hv)
  refine ⟨hi₀,he,?_⟩
  have split := split_fresh hK hdiscr hp2 hN hd1 pts s i hv hf
  obtain ⟨P,hP⟩ : ∃ P : E.toAffine.Point, E.basePointCoeff P =
        (W⁄K).pointCoeffBaseChange (localization i.w) ((H.level s).incl (twice H s)) :=
    E.mem_H0_pointCoeff_iff.mp fun g => by
      rw [← (W⁄K).pointCoeffBaseChange_smul,(H.level s).smul_incl_of_mem _ (split g)]
  have hres : (p : 𝓀[Kw]) ≠ 0 := by
    let := HeightOneSpectrum.finitePadicExtension i.w
    set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) i.w)
    have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
    have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr i.isKolyvagin.not_dvd
  have hn : ((p^d : ℕ) : 𝓀[Kw]) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hres
  have hm : IsUnit ((p^d : ℕ) : Kw) := (Nat.cast_ne_zero.mpr (pow_ne_zero d hp.out.ne_zero)).isUnit
  have loc : locAtPow W p d i c = E.kummerMap (p^d) hm P := by
    obtain ⟨R,hR⟩ := exists_nsmul_eq_of_isUnit hmN ((H.level s).incl (twice H s))
    change (W⁄K).torsionRes (localization i.w) (p^d) (D.kappa hmN) = _
    rw [D.kappa_eq_descentClass hmN hR]
    exact D.torsionRes_descentClass_eq_kummerMap_of_split _ hR hm split hP
  have test (e : ℕ) : p^e • c = 0 ↔ ResidueDivisible E (p^d) (p^e • P) := by
    rw [← residue_iff E hn hm,map_nsmul,← loc,
      pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := d) c),
      pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := d) _),ho]
  refine ⟨P,hP,?_,test⟩
  have eq : c = 0 ↔ twice H s ∈ nsmulRange (p^d) := secondary_zero H s hp.out odd hd h (hAN s) hmN
  rw [← eq]
  simpa only [pow_zero,one_smul] using test 0

/-- A supplied witness needs no order computation and can avoid any
finite set. Finding a witness is guaranteed when the point survives. -/
theorem twice_nonzero_iff_fresh (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N d : ℕ} (hd : d ≤ N) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N) (hρ : RhoBarSurjective W p)
    (hd1 : 1 ≤ d)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁)) (hB : B₁.Finite)
    {T : Set (HeightOneSpectrum (𝓞 ℚ))} (hT : T.Finite) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    normPoint H s s.card ∈ nsmulRange (p^d) →
    (twice H s ∉ nsmulRange (p^d) ↔
    ∃ i : KolyvaginPlacePow K W p d, i.v ∉ T ∧ i.v ∉ B₁ ∧ (∀ q ∈ s, q.1.v ≠ i.v) ∧
      let Kw := i.w.adicCompletion K
      let E := (W⁄K)⁄Kw
      ∃ _ : IsIntegral 𝒪[Kw] E,
      ∃ _ : (integralModel 𝒪[Kw] E).IsElliptic,
      ∃ P : E.toAffine.Point, E.basePointCoeff P =
        (W⁄K).pointCoeffBaseChange (localization i.w) ((H.level s).incl (twice H s)) ∧
        ¬ ResidueDivisible E (p^d) P) := by
  intro H h
  constructor
  · intro hn
    obtain ⟨i,hT',hv,hf,hint,he,P,hP,ht,-⟩ :=
      fresh hK hdiscr hd hp2 hN hρ hd1 pts s hB hT h
    exact ⟨i,hT',hv,hf,hint,he,P,hP,fun hred => hn (ht.mpr hred)⟩
  rintro ⟨i,_,hv,hf,hint,he,P,hP,hred⟩ ⟨Q,hQ⟩
  let Kw := i.w.adicCompletion K
  let E := (W⁄K)⁄Kw
  have split := split_fresh hK hdiscr hp2 hN hd1 pts s i hv hf
  obtain ⟨Q₀,hQ₀⟩ : ∃ Q₀ : E.toAffine.Point, E.basePointCoeff Q₀ =
        (W⁄K).pointCoeffBaseChange (localization i.w) ((H.level s).incl Q) :=
    E.mem_H0_pointCoeff_iff.mp fun g => by
      rw [← (W⁄K).pointCoeffBaseChange_smul,(H.level s).smul_incl_of_mem _ (split g)]
  have eq : P = p^d • Q₀ := by
    apply E.basePointCoeff_injective
    rw [hP,map_nsmul,hQ₀,← map_nsmul,← map_nsmul,show p^d • Q = twice H s from hQ]
  apply hred
  rw [eq]
  have : (integralModel (valuation Kw).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[Kw] E).IsElliptic)
  exact ⟨_,(map_nsmul (Affine.Point.reductionHom (valuation Kw)) _ _).symm⟩

end SecondTrace
end TauTrack.Corners.InertTwists
