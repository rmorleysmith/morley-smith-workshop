/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FrobMoment
import all Mathlib.Algebra.Group.Subgroup.Ker
import all Mathlib.Algebra.Group.Subgroup.Map
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauTrack.Corners.InertTwists.ReductionKernel
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.Kolyvagin.DerivativeInvariance
import all TauTrack.Kolyvagin.FiniteSingular
import all TauTrack.Kolyvagin.HeegnerSystem
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.KolyvaginDeep.KolyvaginPlacePow
import all TauTrack.S54.Gauss32
import all TauTrack.Szpiro.SelmerDual11

/-!
# Annihilators across a Kolyvagin edge

The setup and finite representatives follow KolyvaginDeep/FiniteSingularDeep,
locAtPow_eq_zero_of_mem_unramified. We start from a multiple of the split
Kummer class and use the first moment to reach the entire child class.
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

open IntermediateField ValuativeRel IsLocalRing MonoidAlgebra TauCeti.Isogeny

open TauTrack.KolyvaginDeep (isIntegral_valExt_fs isElliptic_integralModel_valExt_fs isElliptic_integralModel_eq_fs integralModel_map_residue_valExt_fs integralModel_map_residue_congr_fs integralModel_map_residue_baseChange_tower_fs cast_reductionHom_mapAlong_fs map_P0_F_eq_fs)

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  {W : WeierstrassCurve k} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime]

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

/-- Every annihilator of the split parent localization kills the full child
localization. The cyclicity hypothesis is verified for ring class systems below. -/
theorem kill_child_of_kill_parent {M N : ℕ}
    {ι : Type*} [DecidableEq ι]
    {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem (W⁄K) (p ^ M) ι Γ A)
    (hA : ∀ s, ∀ a : A s, p ^ M • a = 0 → a = 0)
    (hm : IsUnit ((p ^ M : ℕ) : K)) (hp2 : p ≠ 2)
    (s : Finset ι) {q : ι} (hq : q ∈ s) (ℓ : KolyvaginPlacePow K W p N)
    [IsIntegral 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))]
    [(integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).IsElliptic]
    [DecidableEq (ℓ.w.adicCompletion K)]
    [Fintype 𝓀[ℓ.v.adicCompletion k]] [Fintype 𝓀[ℓ.w.adicCompletion K]]
    [DecidableEq 𝓀[ℓ.w.adicCompletion K]]
    (hm_eq : (H.m q : ℤ) = (Nat.card 𝓀[ℓ.v.adicCompletion k] : ℤ) + 1)
    (ha_eq : H.a q =
      ((integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
        (residue 𝒪[ℓ.v.adicCompletion k])).frobeniusTrace)
    {y' : A s} (hy' : (H.level s).incl y' = (H.level (s.erase q)).incl (H.y (s.erase q)))
    (hcompat : (H.level s).incl (∑ r ∈ H.R s, r • groupRingAct (Γ s) (A s)
        (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) y') =
      (H.level (s.erase q)).incl (H.derivativePoint (s.erase q)))
    (hsplit : ∀ g : AbsoluteGaloisGroup (ℓ.w.adicCompletion K),
      absoluteGaloisGroupMap (localization ℓ.w) g ∈ (H.level (s.erase q)).N)
    (hram : ∃ g ∈ separableClosureInertiaSubgroup (ℓ.w.adicCompletion K),
      (H.level s).res (absoluteGaloisGroupMap (localization ℓ.w) g) = H.σ s q)
    (hfrob_cong : ∀ (P₀ : ((W⁄K)⁄(ℓ.w.adicCompletion K)).toAffine.Point),
      ((W⁄K)⁄(ℓ.w.adicCompletion K)).basePointCoeff P₀ =
        (W⁄K).pointCoeffBaseChange (localization ℓ.w)
          ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q))) →
      ∃ (F : IntermediateField (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)))
        (_ : FiniteDimensional (ℓ.w.adicCompletion K) F)
        (D'_F : (((W⁄K)⁄(ℓ.w.adicCompletion K))⁄F).toAffine.Point),
        letI := Classical.decEq (AlgebraicClosure (ℓ.w.adicCompletion K))
        letI := Classical.decEq F
        letI := finiteIntermediateFieldValuativeRel (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        letI := finiteIntermediateFieldTopology (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        haveI := finiteIntermediateField_isNonarchimedeanLocalField (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        haveI := finiteIntermediateField_valuativeExtension (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        letI := Classical.decEq 𝓀[F]
        let C := (integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
          (residue 𝒪[ℓ.v.adicCompletion k])
        let hW := baseChange_square (k := ℓ.v.adicCompletion k) (F₀ := K)
          (F := ℓ.w.adicCompletion K) W
        haveI : IsIntegral 𝒪[ℓ.w.adicCompletion K] ((W⁄(ℓ.v.adicCompletion k))⁄
            (ℓ.w.adicCompletion K)) :=
          isIntegral_valExt_fs (W⁄(ℓ.v.adicCompletion k))
        haveI : IsIntegral 𝒪[ℓ.w.adicCompletion K] ((W⁄K)⁄(ℓ.w.adicCompletion K)) :=
          hW ▸ inferInstance
        haveI : (integralModel 𝒪[ℓ.w.adicCompletion K]
            ((W⁄K)⁄(ℓ.w.adicCompletion K))).IsElliptic :=
          isElliptic_integralModel_eq_fs hW
            (isElliptic_integralModel_valExt_fs (W⁄(ℓ.v.adicCompletion k)))
        haveI : (integralModel (valuation (ℓ.w.adicCompletion K)).valuationSubring
            ((W⁄K)⁄(ℓ.w.adicCompletion K)).toAffine).IsElliptic :=
          inferInstanceAs ((integralModel 𝒪[ℓ.w.adicCompletion K]
            ((W⁄K)⁄(ℓ.w.adicCompletion K))).IsElliptic)
        haveI := isElliptic_integralModel_valExt_fs (M := F) ((W⁄K)⁄(ℓ.w.adicCompletion K))
        let hKw_red := (integralModel_map_residue_congr_fs hW.symm).trans
          (integralModel_map_residue_valExt_fs (M := ℓ.w.adicCompletion K) (W⁄(ℓ.v.adicCompletion k)))
        let hCF := integralModel_map_residue_baseChange_tower_fs (M := F)
          ((W⁄K)⁄(ℓ.w.adicCompletion K)) hKw_red
        Affine.Point.map F.val D'_F =
          Affine.Point.map (separableClosure (ℓ.w.adicCompletion K)
            (AlgebraicClosure (ℓ.w.adicCompletion K))).val
            (((W⁄K)⁄(ℓ.w.adicCompletion K)).pointCoeffEquiv.symm
              ((W⁄K).pointCoeffBaseChange (localization ℓ.w)
                ((H.level s).incl (H.partialDerivativePoint s q)))) ∧
        AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hCF
            (Affine.Point.reductionHom (valuation F) D'_F) =
          Affine.Point.mapAlong (algebraMap 𝓀[ℓ.w.adicCompletion K] 𝓀[F])
            (algebraMap 𝓀[ℓ.w.adicCompletion K] 𝓀[F]).injective
            (quadFrob C (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hKw_red
              (Affine.Point.reductionHom (valuation (ℓ.w.adicCompletion K)) P₀))))
    (hcyc : ∀ g : AbsoluteGaloisGroup (ℓ.w.adicCompletion K),
      (H.level s).res (absoluteGaloisGroupMap (localization ℓ.w) g) = H.σ s q →
      ∀ h : AbsoluteGaloisGroup (ℓ.w.adicCompletion K), ∃ j : ℤ,
        (absoluteGaloisGroupMap (localization ℓ.w) (g ^ j))⁻¹ *
          absoluteGaloisGroupMap (localization ℓ.w) h ∈ (H.level s).N)
    {d : ℕ} (hd : d • (W⁄K).torsionRes (localization ℓ.w) (p ^ M)
      (H.kappa hA hm (s.erase q)) = 0) :
    d • (W⁄K).torsionRes (localization ℓ.w) (p ^ M) (H.kappa hA hm s) = 0 := by
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  let C := (integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])
  have hW : (W⁄kv)⁄Kw = (W⁄K)⁄Kw := baseChange_square W
  have : IsIntegral 𝒪[Kw] ((W⁄kv)⁄Kw) := isIntegral_valExt_fs (W⁄kv)
  have : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW ▸ inferInstance
  have : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
    isElliptic_integralModel_eq_fs hW (isElliptic_integralModel_valExt_fs (W⁄kv))
  have : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic)
  have hp_res : (p : 𝓀[Kw]) ≠ 0 := by
    let := HeightOneSpectrum.finitePadicExtension ℓ.w
    set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)
    have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
    have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr ℓ.isKolyvagin.not_dvd
  have hpM_res : ((p ^ M : ℕ) : 𝓀[Kw]) ≠ 0 := by push_cast; exact pow_ne_zero M hp_res
  have hpMKw : IsUnit ((p ^ M : ℕ) : Kw) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero M hp.out.ne_zero)).isUnit
  -- Step 1: `P_{s\q}` is `Kw`-rational, and `loc_ℓ κ_{s\q, M} = kummerMap (p^M) P₀`.
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ((W⁄K)⁄Kw).toAffine.Point,
      ((W⁄K)⁄Kw).basePointCoeff P₀ =
        (W⁄K).pointCoeffBaseChange (localization ℓ.w)
          ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q))) :=
    ((W⁄K)⁄Kw).mem_H0_pointCoeff_iff.1 fun g ↦ by
      rw [← (W⁄K).pointCoeffBaseChange_smul,
        (H.level (s.erase q)).smul_incl_of_mem _ (hsplit g)]
  obtain ⟨R', hR'⟩ := exists_nsmul_eq_of_isUnit hm
    ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q)))
  rw [HeegnerSystem.kappa, DescentDatum.kappa_eq_descentClass _ hm hR',
    (H.descentDatum hA (s.erase q)).torsionRes_descentClass_eq_kummerMap_of_split
      (localization ℓ.w) hR' hpMKw hsplit hP₀, ← map_nsmul] at hd
  obtain ⟨Z, hZ⟩ := (((W⁄K)⁄Kw).kummerMap_eq_zero_iff hpMKw).mp hd
  -- Step 2: inertia lift `g` of `σ_q` gives `Q_s(φ g) = m' • D' y_s - a' • P_{s\q}`.
  obtain ⟨g, hgI, hgres⟩ := hram
  obtain ⟨m', hm'⟩ := H.p_dvd_m q
  obtain ⟨a', ha'⟩ := H.p_dvd_a q
  have hQ_eq := H.Q_eq_of_res_eq_sigma hA s hq hy' hcompat hm'.symm ha'.symm hgres
  -- Step 3: apply (S3) to obtain `D'_F` over a finite `F/Kw`, and form `Q_F`.
  obtain ⟨F, hFfin, D'_F, hDF_val, hDF_red⟩ := hfrob_cong P₀ hP₀
  let : DecidableEq (AlgebraicClosure Kw) := Classical.decEq (AlgebraicClosure Kw)
  let : DecidableEq F := Classical.decEq F
  let := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  let := finiteIntermediateFieldTopology Kw (AlgebraicClosure Kw) F
  have := finiteIntermediateField_isNonarchimedeanLocalField Kw (AlgebraicClosure Kw) F
  have := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  let : DecidableEq 𝓀[F] := Classical.decEq 𝓀[F]
  have := isElliptic_integralModel_valExt_fs (M := F) ((W⁄K)⁄Kw)
  let P₀_F : (((W⁄K)⁄Kw)⁄F).toAffine.Point :=
    Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective P₀
  let Q_F : (((W⁄K)⁄Kw)⁄F).toAffine.Point := (m' : ℤ) • D'_F - a' • P₀_F
  have hQF_val : Affine.Point.map F.val Q_F =
      Affine.Point.map (separableClosure Kw (AlgebraicClosure Kw)).val
        (((W⁄K)⁄Kw).pointCoeffEquiv.symm
          ((W⁄K).pointCoeffBaseChange (localization ℓ.w)
            ((H.descentDatum hA s).Q (absoluteGaloisGroupMap (localization ℓ.w) g)))) := by
    dsimp only [Q_F]
    rw [map_sub, map_zsmul, map_zsmul, hDF_val, map_P0_F_eq_fs ((W⁄K)⁄Kw) F P₀,
      hQ_eq, map_sub, map_zsmul, map_zsmul, map_sub, map_zsmul, map_zsmul,
      map_sub, map_zsmul, map_zsmul, ← hP₀]
  -- Apply the characteristic polynomial to the division point of d • P₀.
  let hKw_red := (integralModel_map_residue_congr_fs hW.symm).trans
    (integralModel_map_residue_valExt_fs (M := Kw) (W⁄kv))
  have hm'z : ((p ^ M : ℕ) : ℤ) * (m' : ℤ) = (Nat.card 𝓀[kv] : ℤ) + 1 := by
    rw [← hm_eq]; exact_mod_cast hm'.symm
  have ha'z : ((p ^ M : ℕ) : ℤ) * a' = C.frobeniusTrace := by rw [← ha_eq, ha']
  have hodd : (p ^ M).Coprime 2 :=
    (hp.out.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out
      Nat.prime_two).mp h))).pow_left M
  apply kill_local_of_red_Q H (localization ℓ.w) hA hm hpM_res hodd hq hgI hgres (hcyc g hgres)
  refine ⟨F, hFfin, d • Q_F, ?_, ?_⟩
  · suffices key : Affine.Point.reductionHom (valuation F) (d • Q_F) = 0 by
      convert (AddMonoidHom.mem_ker (f := Affine.Point.reductionHom (valuation F))).mpr key using 2
      first | (simp only [SetLike.mem_coe]; done) | (simp only [SetLike.mem_coe]; exact iff_of_eq (by congr; all_goals exact Subsingleton.elim _ _)) | (simp only [SetLike.mem_coe]; exact iff_of_eq (by congr 1 <;> congr 1 <;> congr 1 <;> exact Subsingleton.elim _ _))
    apply red_zero_of_quadFrob_combo ((W⁄K)⁄Kw) C hKw_red F D'_F P₀ (m' : ℤ) a' hDF_red
    let red := (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point)
      hKw_red).toAddMonoidHom.comp (Affine.Point.reductionHom (valuation Kw))
    have hz := congrArg red hZ
    rw [map_nsmul, map_nsmul] at hz
    exact frob_kills_divisible C ℓ.isKolyvagin.inertiaDegree_eq hm'z ha'z hz
  · change Affine.Point.map F.val (d • Q_F) = geomPoint ((W⁄K)⁄Kw)
      (d • (W⁄K).pointCoeffBaseChange (localization ℓ.w)
        ((H.descentDatum hA s).Q (absoluteGaloisGroupMap (localization ℓ.w) g)))
    rw [map_nsmul, map_nsmul]
    exact congrArg (d • ·) hQF_val

end TauTrack.Corners.InertTwists
