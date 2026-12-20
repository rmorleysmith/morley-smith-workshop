/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.VisiblePair
import TauTrack.Corners.InertTwists.EtaMoment

/-!
# Even Frobenius traces from the rational point count
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension


open IsLocalRing ValuativeRel

set_option maxHeartbeats 800000
set_option maxRecDepth 5000

/-- Specialize the reduction-kernel argument of KolyvaginPlacePow
to the rational points of the four families, away from two. -/
theorem even_trace_at {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hc : Nat.card W.toAffine.Point = 2) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : HasGoodReductionAt W v) (ho : Odd (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :
    (2 : ℤ) ∣ frobeniusTraceAt W v hv := by
  let F := v.adicCompletion ℚ
  let _ : Algebra ℚ F := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let q : ℕ := Rat.HeightOneSpectrum.primesEquiv v
  have hq : q.Prime := (Rat.HeightOneSpectrum.primesEquiv v).property
  have hcard : Nat.card 𝓀[F] = q := natCard_residueField_rat_eq_primesEquiv v
  have h2 : ((2 : ℕ) : 𝓀[F]) ≠ 0 := by
    let _ := Fintype.ofFinite 𝓀[F]
    have : Fact q.Prime := ⟨hq⟩
    have : CharP 𝓀[F] q := charP_of_card_eq_prime ((Nat.card_eq_fintype_card).symm.trans hcard)
    rw [Ne,CharP.cast_eq_zero_iff _ q,Nat.prime_dvd_prime_iff_eq hq Nat.prime_two]
    change Odd q at ho
    obtain ⟨k,hk⟩ := ho
    omega
  let : IsIntegral 𝒪[F] (W⁄F) := hv.choose
  have : (integralModel 𝒪[F] (W⁄F)).IsElliptic := hv.choose_spec
  let e : (W⁄ℚ).toAffine.Point ≃+ W.toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ => V.toAffine.Point) W.map_id
  let f := (Affine.Point.map (W' := W.toAffine) (Algebra.ofId ℚ F)).comp e.symm.toAddMonoidHom
  have : (integralModel (valuation F).valuationSubring (W⁄F).toAffine).IsElliptic :=
    hv.choose_spec
  let g := (Affine.Point.reductionHom (W := (W⁄F).toAffine) (valuation F)).comp f
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    have ht : 2 • f x = 0 := by
      rw [← map_nsmul,addOrderOf_dvd_iff_nsmul_eq_zero.mp (hc ▸ addOrderOf_dvd_natCard x),map_zero]
    have hm : f x ∈ (W⁄F).toAffine.nonsingularReduction (valuation F) := by simp
    have hk : (⟨f x,hm⟩ : (W⁄F).toAffine.nonsingularReduction (valuation F)) ∈
        ((W⁄F).toAffine.nonsingularReductionHom (valuation F)).ker := hx
    have hinj := (Affine.nsmul_ker_nonsingularReductionHom_bijective_of_localField
      (W⁄F).toAffine h2).1
    have hz : (⟨⟨f x,hm⟩,hk⟩ : ((W⁄F).toAffine.nonsingularReductionHom (valuation F)).ker) = 0 :=
      hinj (Subtype.ext (Subtype.ext (by
        change 2 • f x = 2 • (0 : (W⁄F).toAffine.Point)
        rw [ht,nsmul_zero])))
    have hf : Function.Injective f :=
      (Affine.Point.map_injective (Algebra.ofId ℚ F)).comp e.symm.injective
    exact hf ((congrArg (fun z => z.val.val) hz).trans (map_zero f).symm)
  have hd : 2 ∣ Nat.card (reducedCurveAt W v hv).toAffine.Point := by
    rw [← hc]
    exact AddSubgroup.card_dvd_of_injective g hg
  have : (reducedCurveAt W v hv).IsElliptic := by
    exact inferInstanceAs (((integralModel 𝒪[F] (W⁄F)).map (residue 𝒪[F])).IsElliptic)
  rw [frobeniusTraceAt,frobeniusTrace_eq_card_point,natCard_residueField_rat_eq_primesEquiv]
  obtain ⟨k,hk⟩ := ho
  omega

end TauTrack.Corners.InertTwists
