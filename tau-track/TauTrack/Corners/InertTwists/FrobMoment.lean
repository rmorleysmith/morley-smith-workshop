/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MomentDescent
public import TauTrack.KolyvaginDeep.FiniteSingularDeep

/-!
# The divided Frobenius polynomial on a multiple of the split point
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

open TauTrack.KolyvaginDeep (isIntegral_valExt_fs isElliptic_integralModel_valExt_fs)
  isElliptic_integralModel_eq_fs integralModel_map_residue_valExt_fs
  integralModel_map_residue_congr_fs integralModel_map_residue_baseChange_tower_fs
  cast_reductionHom_mapAlong_fs map_P0_F_eq_fs from TauTrack.KolyvaginDeep.FiniteSingularDeep

/-- Cayley–Hamilton on the quadratic residue extension, applied at Fr(Z). -/
theorem frob_kills_divisible {F F₂ : Type*} [Field F] [Fintype F] [Field F₂] [Fintype F₂]
    [Algebra F F₂] [DecidableEq F₂] (C : WeierstrassCurve F) [C.IsElliptic]
    (hdeg : Module.finrank F F₂ = 2) {m a : ℤ} {n d : ℕ}
    (hm : (n : ℤ) * m = (Nat.card F : ℤ) + 1) (ha : (n : ℤ) * a = C.frobeniusTrace)
    {P Z : (C⁄F₂).toAffine.Point} (h : n • Z = d • P) :
    d • (m • quadFrob C P - a • P) = 0 := by
  have he : quadFrob C (quadFrob C (quadFrob C Z)) =
      C.frobeniusTrace • quadFrob C (quadFrob C Z) - Nat.card F • quadFrob C Z :=
    map_frobeniusAlgHom_map_frobeniusAlgHom C.toAffine (quadFrob C Z)
  rw [quadFrob_quadFrob C hdeg, quadFrob_quadFrob C hdeg] at he
  rw [smul_sub, smul_comm d m, smul_comm d a, ← map_nsmul, ← h, map_nsmul,
    ← natCast_zsmul Z, ← natCast_zsmul (quadFrob C Z), ← mul_smul, ← mul_smul,
    mul_comm m, mul_comm a, hm, ha, add_smul, one_smul, natCast_zsmul]
  exact sub_eq_zero.mpr (by rw [add_comm]; exact eq_sub_iff_add_eq.mp he)

/-- Reverse the reduction calculation of FiniteSingularDeep at a scalar multiple. -/
theorem red_zero_of_quadFrob_combo
    {kv Kw : Type*} [Field kv] [ValuativeRel kv] [TopologicalSpace kv] [IsNonarchimedeanLocalField kv]
    [Field Kw] [ValuativeRel Kw] [TopologicalSpace Kw] [IsNonarchimedeanLocalField Kw]
    [Algebra kv Kw] [ValuativeExtension kv Kw] [DecidableEq Kw]
    [Fintype 𝓀[kv]] [Fintype 𝓀[Kw]] [DecidableEq 𝓀[Kw]]
    (E : WeierstrassCurve Kw) [IsIntegral 𝒪[Kw] E] [(integralModel 𝒪[Kw] E).IsElliptic]
    [(integralModel (valuation Kw).valuationSubring E.toAffine).IsElliptic]
    (C : WeierstrassCurve 𝓀[kv])
    (hKw_red : (integralModel (valuation Kw).valuationSubring E.toAffine).map
        (residue (valuation Kw).valuationSubring) = C⁄𝓀[Kw])
    (F : Type*) [Field F] [Algebra Kw F] [DecidableEq F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeExtension Kw F] [DecidableEq 𝓀[F]]
    [(integralModel (valuation F).valuationSubring (E⁄F).toAffine).IsElliptic]
    (D'_F : (E⁄F).toAffine.Point) (P₀ : E.toAffine.Point) (m' a' : ℤ)
    (hDF_red :
      let hCF := integralModel_map_residue_baseChange_tower_fs (M := F) E hKw_red
      AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hCF
          (Affine.Point.reductionHom (valuation F) D'_F) =
        Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
          (quadFrob C (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hKw_red
            (Affine.Point.reductionHom (valuation Kw) P₀))))
    {d : ℕ} (hc :
      let redP₀ : (C⁄𝓀[Kw]).toAffine.Point :=
        AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point) hKw_red
          (Affine.Point.reductionHom (valuation Kw) P₀)
      d • (m' • quadFrob C redP₀ - a' • redP₀) = 0) :
    let P₀_F : (E⁄F).toAffine.Point := Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective P₀
    Affine.Point.reductionHom (valuation F) (d • (m' • D'_F - a' • P₀_F)) = 0 := by
  intro P₀_F
  let hCF := integralModel_map_residue_baseChange_tower_fs (M := F) E hKw_red
  let redP₀ : (C⁄𝓀[Kw]).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point) hKw_red
      (Affine.Point.reductionHom (valuation Kw) P₀)
  have hred_P₀F : AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF
      (Affine.Point.reductionHom (valuation F) P₀_F) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective redP₀ :=
    cast_reductionHom_mapAlong_fs (M := F) E hKw_red P₀
  apply (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF).injective
  rw [map_nsmul, map_nsmul, map_sub, map_sub, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, hDF_red, hred_P₀F, map_zero]
  change d • (m' • quadFrob C redP₀ - a' • redP₀) = 0 at hc
  have he := congrArg (Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F])
    (algebraMap 𝓀[Kw] 𝓀[F]).injective) hc
  rw [← natCast_zsmul, Affine.Point.mapAlong_zsmul, natCast_zsmul, sub_eq_add_neg,
    Affine.Point.mapAlong_add, Affine.Point.mapAlong_neg, ← sub_eq_add_neg,
    Affine.Point.mapAlong_zsmul, Affine.Point.mapAlong_zsmul, Affine.Point.mapAlong_zero] at he
  exact he

end TauTrack.Corners.InertTwists
