/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Kolyvagin.Main
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Action.Defs
import all Mathlib.Algebra.Group.Equiv.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Logic.Basic
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import all Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import all Mathlib.RingTheory.Valuation.ValuationSubring
import all Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauTrack.Kolyvagin.ChebotarevStep
import all TauTrack.Kolyvagin.FiniteSingular
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import all TauTrack.S62.WeilFrobenius
import all TauTrack.Szpiro.Places11
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.NumberTheory.Height.NumberField

/-!
# Functoriality of `ringClassRedAt` and `ringClassFrobRedAt` along field extensions

Embeds `RingClassRedPoint W place hgood m` into the reduced elliptic curve over
`𝓀[AlgebraicClosure K_w]` (`redToAlgClosure`), proving:

* `ringClassSplitToLocal_inclusion`: `ringClassSplitToLocal` commutes with `K[n₁] ↪ K[n₂]`.
* `eq_of_ringClassRedAt_ext_eq`: for any `K[m₁] ≤ K[m₂]` and `K[n₁] ≤ K[n₂]` (with `w` split in
  both `K[n₁]` and `K[n₂]`), an equality
  `k • ringClassRedAt m₂ (map incl P) = k • ringClassFrobRedAt m₂ n₂ (map incl₀ Q)`
  pulls back faithfully to
  `k • ringClassRedAt m₁ P = k • ringClassFrobRedAt m₁ n₁ Q`.
-/

@[expose] public section

open NumberField IsDedekindDomain IsLocalRing ValuativeRel WeierstrassCurve
open TauCeti TauCeti.ClassFieldTheory TauTrack.Kolyvagin
open scoped NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.HeegnerDenom

private theorem isIntegral_valExt_rf {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] : IsIntegral 𝒪[M] (E⁄M) :=
  isIntegral_valuationSubring_baseChange E

private theorem isElliptic_integralModel_valExt_rf {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_rf E
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_rf E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

private theorem isElliptic_integralModel_eq_rf {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂) [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    (hE₁ : (integralModel 𝒪[L] E₁).IsElliptic) : (integralModel 𝒪[L] E₂).IsElliptic := by
  subst h; exact hE₁

private theorem integralModel_map_residue_valExt_rf {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_rf E
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).map
        (residue (valuation M).valuationSubring) =
      ((integralModel 𝒪[L] E).map (residue 𝒪[L]))⁄𝓀[M] := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_rf E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  change (integralModel 𝒪[M] (E⁄M)).map (residue 𝒪[M]) = _
  rw [h, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg _ (RingHom.ext fun x ↦ (ResidueField.algebraMap_residue x).symm)

private theorem integralModel_map_residue_congr_rf {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂) [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂] :
    (integralModel (valuation L).valuationSubring E₁.toAffine).map
        (residue (valuation L).valuationSubring) =
      (integralModel (valuation L).valuationSubring E₂.toAffine).map
        (residue (valuation L).valuationSubring) := by
  subst h; rfl

private theorem integralModel_map_residue_baseChange_tower_rf {L M : Type*} [Field L]
    [ValuativeRel L] [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] {D : WeierstrassCurve 𝓀[L]}
    (hD : (integralModel (valuation L).valuationSubring E.toAffine).map
        (residue (valuation L).valuationSubring) = D) :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_rf E
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).map
        (residue (valuation M).valuationSubring) = D⁄𝓀[M] := by
  rw [integralModel_map_residue_valExt_rf (M := M) E]
  exact congrArg (·⁄𝓀[M]) hD

private theorem cast_reductionHom_mapAlong_rf {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    [DecidableEq L] [DecidableEq M] [DecidableEq 𝓀[L]] [DecidableEq 𝓀[M]]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    {D : WeierstrassCurve 𝓀[L]}
    (hD : (integralModel (valuation L).valuationSubring E.toAffine).map
        (residue (valuation L).valuationSubring) = D)
    (P : E.toAffine.Point) :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_rf E
    haveI := isElliptic_integralModel_valExt_rf (M := M) E
    haveI : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
      inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
    AddEquiv.cast (M := fun V ↦ V.toAffine.Point)
        (integralModel_map_residue_baseChange_tower_rf (M := M) E hD)
        (Affine.Point.reductionHom (valuation M)
          (Affine.Point.mapAlong (algebraMap L M) (algebraMap L M).injective P)) =
      Affine.Point.mapAlong (algebraMap 𝓀[L] 𝓀[M]) (algebraMap 𝓀[L] 𝓀[M]).injective
        (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hD
          (Affine.Point.reductionHom (valuation L) P)) := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_rf E
  have := isElliptic_integralModel_valExt_rf (M := M) E
  have : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
  rcases P with _ | ⟨x, y, hxy⟩
  · have h0 : Affine.Point.mapAlong (algebraMap L M) (algebraMap L M).injective
        (0 : E.toAffine.Point) = (0 : (E⁄M).toAffine.Point) := rfl
    rw [← Affine.Point.zero_def, h0, map_zero, map_zero, map_zero, map_zero,
      Affine.Point.mapAlong_zero]
    rfl
  · have hnsM_pt : (E⁄M).toAffine.Nonsingular (algebraMap L M x) (algebraMap L M y) :=
      (Affine.map_nonsingular E.toAffine (algebraMap L M).injective x y).mpr hxy
    have hsome : Affine.Point.mapAlong (algebraMap L M) (algebraMap L M).injective
        (Affine.Point.some x y hxy) =
        Affine.Point.some (W' := (E⁄M).toAffine) (algebraMap L M x) (algebraMap L M y)
          hnsM_pt := rfl
    by_cases hx : valuation L x ≤ 1
    · have hxM : valuation M (algebraMap L M x) ≤ 1 :=
        (ValuativeRel.isEquiv (valuation L)
          ((valuation M).comap (algebraMap L M))).le_one_iff_le_one.mp hx
      have hnsL := (Affine.some_mem_nonsingularReduction_iff (valuation L) hxy hx).mp (by simp)
      have hnsM := (Affine.some_mem_nonsingularReduction_iff (valuation M) hnsM_pt hxM).mp (by simp)
      rw [hsome,
        Affine.Point.reductionHom_some_of_valuation_le_one (valuation M) _ hxM hnsM,
        Affine.Point.reductionHom_some_of_valuation_le_one (valuation L) _ hx hnsL,
        AddEquiv.cast_apply, AddEquiv.cast_apply,
        Affine.Point.cast_some (integralModel_map_residue_baseChange_tower_rf (M := M) E hD),
        Affine.Point.cast_some hD, Affine.Point.mapAlong_some]
      congr 1
    · have hx1 : 1 < valuation L x := not_le.mp hx
      have hxM1 : 1 < valuation M (algebraMap L M x) :=
        (ValuativeRel.isEquiv (valuation L)
          ((valuation M).comap (algebraMap L M))).one_lt_iff_one_lt.mp hx1
      rw [hsome, Affine.Point.reductionHom_some_of_one_lt _ _ hxM1,
        Affine.Point.reductionHom_some_of_one_lt _ _ hx1, map_zero, map_zero]
      rfl

private theorem mapAlong_injective_rf {A B : Type*} [Field A] [Field B] (φ : A →+* B)
    (hφ : Function.Injective φ) (E : WeierstrassCurve A) :
    Function.Injective (Affine.Point.mapAlong (W := E.toAffine) φ hφ) := by
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h =>
      rw [← Affine.Point.zero_def, Affine.Point.mapAlong_zero, Affine.Point.mapAlong_some] at hPQ
      cases hPQ
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      rw [← Affine.Point.zero_def, Affine.Point.mapAlong_zero, Affine.Point.mapAlong_some] at hPQ
      cases hPQ
    | some x₂ y₂ h₂ =>
      rw [Affine.Point.mapAlong_some, Affine.Point.mapAlong_some, Affine.Point.some.injEq] at hPQ
      exact (Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨hφ hPQ.1, hφ hPQ.2⟩

private theorem residue_algebraMap_comp {Kw F Ω : Type*} [Field Kw] [ValuativeRel Kw]
    [Field F] [ValuativeRel F] [Algebra Kw F] [ValuativeExtension Kw F]
    [Field Ω] [ValuativeRel Ω] [Algebra Kw Ω] [ValuativeExtension Kw Ω]
    [Algebra F Ω] [ValuativeExtension F Ω]
    (hcomm : ∀ x : Kw, algebraMap F Ω (algebraMap Kw F x) = algebraMap Kw Ω x)
    (z : 𝓀[Kw]) :
    algebraMap 𝓀[F] 𝓀[Ω] (algebraMap 𝓀[Kw] 𝓀[F] z) = algebraMap 𝓀[Kw] 𝓀[Ω] z := by
  obtain ⟨zO, rfl⟩ := IsLocalRing.residue_surjective z
  rw [ResidueField.algebraMap_residue, ResidueField.algebraMap_residue,
    ResidueField.algebraMap_residue]
  congr 1
  apply Subtype.ext
  exact hcomm (zO : Kw)

private theorem isScalarTower_residue_rf {Kw F Ω : Type*} [Field Kw] [ValuativeRel Kw]
    [Field F] [ValuativeRel F] [Algebra Kw F] [ValuativeExtension Kw F]
    [Field Ω] [ValuativeRel Ω] [Algebra Kw Ω] [ValuativeExtension Kw Ω]
    [Algebra F Ω] [ValuativeExtension F Ω]
    (hcomm : ∀ x : Kw, algebraMap F Ω (algebraMap Kw F x) = algebraMap Kw Ω x) :
    IsScalarTower 𝓀[Kw] 𝓀[F] 𝓀[Ω] := by
  constructor
  intro a b c
  simp only [Algebra.smul_def, map_mul, mul_assoc]
  rw [residue_algebraMap_comp hcomm a]

private theorem isScalarTower_field_rf {Kw F Ω : Type*} [Field Kw] [Field F] [Field Ω]
    [Algebra Kw F] [Algebra Kw Ω] [Algebra F Ω]
    (hcomm : ∀ x : Kw, algebraMap F Ω (algebraMap Kw F x) = algebraMap Kw Ω x) :
    IsScalarTower Kw F Ω := by
  constructor
  intro a b c
  simp only [Algebra.smul_def, map_mul, mul_assoc]
  rw [hcomm a]

private theorem cast_comp_eq {K : Type*} [Field K] [DecidableEq K]
    {E₁ E₂ E₃ E₄ : WeierstrassCurve K}
    (h₁₂ : E₁ = E₂) (h₂₄ : E₂ = E₄) (h₁₃ : E₁ = E₃) (h₃₄ : E₃ = E₄)
    (Q : E₁.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) h₂₄
        (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) h₁₂ Q) =
      AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) h₃₄
        (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point) h₁₃ Q) := by
  subst h₁₂ h₁₃ h₂₄; rfl

private theorem cast_reductionHom_eq {L : Type*} [Field L] [ValuativeRel L] [DecidableEq L]
    [DecidableEq 𝓀[L]] {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂)
    [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    [(integralModel (valuation L).valuationSubring E₁.toAffine).IsElliptic]
    [(integralModel (valuation L).valuationSubring E₂.toAffine).IsElliptic]
    (R : E₁.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point)
        (integralModel_map_residue_congr_rf h)
        (Affine.Point.reductionHom (valuation L) R) =
      Affine.Point.reductionHom (valuation L)
        (AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point) h R) := by
  subst h; rfl

open scoped Classical in
/-- Push a reduced point in `RingClassRedPoint W place hgood m` into the reduced elliptic curve
over `𝓀[AlgebraicClosure K_w]`. -/
private def redToAlgClosure {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (m : ℕ) [NeZero m] :
    let Kw := place.w.adicCompletion K
    let Ω := AlgebraicClosure Kw
    letI := algebraicExtensionValuativeRel Kw Ω
    haveI := algebraicExtension_valuativeExtension Kw Ω
    RingClassRedPoint W place hgood m →+
      (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[Ω]).toAffine.Point := by
  intro Kw Ω
  let _ := algebraicExtensionValuativeRel Kw Ω
  have _ : ValuativeExtension Kw Ω := algebraicExtension_valuativeExtension Kw Ω
  let F := ringClassLocalField K place.w m
  let _ := finiteIntermediateFieldValuativeRel Kw Ω F
  have _ := finiteIntermediateField_valuativeExtension Kw Ω F
  let _ : Algebra F Ω := F.val.toAlgebra
  have _ : ValuativeExtension F Ω := F.val.valuativeExtension
  have _ : IsScalarTower 𝓀[Kw] 𝓀[F] 𝓀[Ω] :=
    isScalarTower_residue_rf (Kw := Kw) (F := F) (Ω := Ω) fun x ↦ F.val.commutes x
  have hbc : (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F])⁄𝓀[Ω] =
      ((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[Ω] :=
    ((reducedCurveAt W place.v hgood)⁄𝓀[Kw]).map_baseChange (IsScalarTower.toAlgHom 𝓀[Kw] 𝓀[F] 𝓀[Ω])
  exact (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Ω] ↦ V.toAffine.Point) hbc).toAddMonoidHom.comp
    { toFun := Affine.Point.mapAlong (algebraMap 𝓀[F] 𝓀[Ω]) (algebraMap 𝓀[F] 𝓀[Ω]).injective
      map_zero' := Affine.Point.mapAlong_zero _ _
      map_add' := fun a b ↦ Affine.Point.mapAlong_add _ _ a b }

open scoped Classical in
private theorem redToAlgClosure_injective {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (m : ℕ) [NeZero m] :
    let Kw := place.w.adicCompletion K
    let Ω := AlgebraicClosure Kw
    letI := algebraicExtensionValuativeRel Kw Ω
    haveI := algebraicExtension_valuativeExtension Kw Ω
    Function.Injective (redToAlgClosure W place hgood m) := by
  intro Kw Ω
  let _ := algebraicExtensionValuativeRel Kw Ω
  have _ : ValuativeExtension Kw Ω := algebraicExtension_valuativeExtension Kw Ω
  let F := ringClassLocalField K place.w m
  let _ := finiteIntermediateFieldValuativeRel Kw Ω F
  have _ := finiteIntermediateField_valuativeExtension Kw Ω F
  let _ : Algebra F Ω := F.val.toAlgebra
  have _ : ValuativeExtension F Ω := F.val.valuativeExtension
  have _ : IsScalarTower 𝓀[Kw] 𝓀[F] 𝓀[Ω] :=
    isScalarTower_residue_rf (Kw := Kw) (F := F) (Ω := Ω) fun x ↦ F.val.commutes x
  have hbc : (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F])⁄𝓀[Ω] =
      ((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[Ω] :=
    ((reducedCurveAt W place.v hgood)⁄𝓀[Kw]).map_baseChange (IsScalarTower.toAlgHom 𝓀[Kw] 𝓀[F] 𝓀[Ω])
  intro a b h
  unfold redToAlgClosure at h
  dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at h
  have h1 := (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Ω] ↦ V.toAffine.Point) hbc).injective h
  exact mapAlong_injective_rf (algebraMap 𝓀[F] 𝓀[Ω]) (algebraMap 𝓀[F] 𝓀[Ω]).injective
    (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F]) h1

open scoped Classical in
private theorem redToAlgClosure_ringClassRedAt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (m : ℕ) [NeZero m]
    (P : ((W⁄K)⁄(ringClassFieldOf K m)).toAffine.Point) :
    let kv := place.v.adicCompletion ℚ
    let Kw := place.w.adicCompletion K
    let Ω := AlgebraicClosure Kw
    letI := algebraicExtensionValuativeRel Kw Ω
    haveI := algebraicExtension_valuativeExtension Kw Ω
    letI : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ place.v
    letI : IsIntegral 𝒪[kv] (ratAdicBaseChange W place.v) := hgood.choose
    haveI : (integralModel 𝒪[kv] (ratAdicBaseChange W place.v)).IsElliptic := hgood.choose_spec
    have hW : (ratAdicBaseChange W place.v)⁄Kw = (W⁄K)⁄Kw := by
      simp only [ratAdicBaseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1; exact RingHom.ext_rat _ _
    haveI : IsIntegral 𝒪[Kw] ((ratAdicBaseChange W place.v)⁄Kw) := isIntegral_valExt_rf _
    haveI : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW ▸ inferInstance
    haveI : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
      isElliptic_integralModel_eq_rf hW (isElliptic_integralModel_valExt_rf _)
    haveI : IsIntegral 𝒪[Ω] (((W⁄K)⁄Kw)⁄Ω) := isIntegral_valExt_rf _
    haveI : (integralModel (valuation Ω).valuationSubring (((W⁄K)⁄Kw)⁄Ω).toAffine).IsElliptic :=
      isElliptic_integralModel_valExt_rf (M := Ω) ((W⁄K)⁄Kw)
    have hKw_red : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).map
        (residue (valuation Kw).valuationSubring) = (reducedCurveAt W place.v hgood)⁄𝓀[Kw] :=
      (integralModel_map_residue_congr_rf hW.symm).trans
        (integralModel_map_residue_valExt_rf (M := Kw) (ratAdicBaseChange W place.v))
    have hCΩ : (integralModel (valuation Ω).valuationSubring (((W⁄K)⁄Kw)⁄Ω).toAffine).map
        (residue (valuation Ω).valuationSubring) = ((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[Ω] := by
      rw [integralModel_map_residue_valExt_rf (M := Ω) ((W⁄K)⁄Kw)]
      exact congrArg (·⁄𝓀[Ω]) hKw_red
    let iSep : SeparableClosure Kw →ₐ[Kw] Ω := (separableClosure Kw Ω).val
    let loc : SeparableClosure K →ₐ[K] Ω := (iSep.restrictScalars K).comp (localization place.w)
    let emb : ringClassFieldOf K m →ₐ[K] Ω := loc.comp (ringClassFieldOf K m).val
    have hbcΩ : ((W⁄K)⁄Kw)⁄Ω = (W⁄K)⁄Ω :=
      (W⁄K).map_baseChange (IsScalarTower.toAlgHom K Kw Ω)
    redToAlgClosure W place hgood m (ringClassRedAt W place hgood m P) =
      AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Ω] ↦ V.toAffine.Point) hCΩ
        (Affine.Point.reductionHom (valuation Ω)
          (AddEquiv.cast (M := fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hbcΩ.symm
            (Affine.Point.map (W' := (W⁄K).toAffine) emb P))) := by
  intro kv Kw Ω
  let _ := algebraicExtensionValuativeRel Kw Ω
  have _ : ValuativeExtension Kw Ω := algebraicExtension_valuativeExtension Kw Ω
  let _ : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ place.v
  let _ : IsIntegral 𝒪[kv] (ratAdicBaseChange W place.v) := hgood.choose
  have _ : (integralModel 𝒪[kv] (ratAdicBaseChange W place.v)).IsElliptic := hgood.choose_spec
  have hW : (ratAdicBaseChange W place.v)⁄Kw = (W⁄K)⁄Kw := by
    simp only [ratAdicBaseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1; exact RingHom.ext_rat _ _
  have _ : IsIntegral 𝒪[Kw] ((ratAdicBaseChange W place.v)⁄Kw) := isIntegral_valExt_rf _
  have _ : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW ▸ inferInstance
  have _ : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
    isElliptic_integralModel_eq_rf hW (isElliptic_integralModel_valExt_rf _)
  have _ : IsIntegral 𝒪[Ω] (((W⁄K)⁄Kw)⁄Ω) := isIntegral_valExt_rf _
  have _ : (integralModel (valuation Ω).valuationSubring (((W⁄K)⁄Kw)⁄Ω).toAffine).IsElliptic :=
    isElliptic_integralModel_valExt_rf (M := Ω) ((W⁄K)⁄Kw)
  have hKw_red : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).map
      (residue (valuation Kw).valuationSubring) = (reducedCurveAt W place.v hgood)⁄𝓀[Kw] :=
    (integralModel_map_residue_congr_rf hW.symm).trans
      (integralModel_map_residue_valExt_rf (M := Kw) (ratAdicBaseChange W place.v))
  have hCΩ : (integralModel (valuation Ω).valuationSubring (((W⁄K)⁄Kw)⁄Ω).toAffine).map
      (residue (valuation Ω).valuationSubring) = ((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[Ω] := by
    rw [integralModel_map_residue_valExt_rf (M := Ω) ((W⁄K)⁄Kw)]
    exact congrArg (·⁄𝓀[Ω]) hKw_red
  let F := ringClassLocalField K place.w m
  let _ := finiteIntermediateFieldValuativeRel Kw Ω F
  let _ := finiteIntermediateFieldTopology Kw Ω F
  have _ := finiteIntermediateField_isNonarchimedeanLocalField Kw Ω F
  have _ := finiteIntermediateField_valuativeExtension Kw Ω F
  let _ : Algebra F Ω := F.val.toAlgebra
  have _ : ValuativeExtension F Ω := F.val.valuativeExtension
  have _ : IsIntegral 𝒪[F] (((W⁄K)⁄Kw)⁄F) := isIntegral_valExt_rf _
  have _ : (integralModel 𝒪[F] (((W⁄K)⁄Kw)⁄F)).IsElliptic :=
    isElliptic_integralModel_valExt_rf (M := F) ((W⁄K)⁄Kw)
  have _ : (integralModel (valuation F).valuationSubring (((W⁄K)⁄Kw)⁄F).toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[F] (((W⁄K)⁄Kw)⁄F)).IsElliptic)
  have _ : IsIntegral 𝒪[Ω] ((((W⁄K)⁄Kw)⁄F)⁄Ω) := isIntegral_valExt_rf _
  have _ : (integralModel (valuation Ω).valuationSubring ((((W⁄K)⁄Kw)⁄F)⁄Ω).toAffine).IsElliptic :=
    isElliptic_integralModel_valExt_rf (M := Ω) (((W⁄K)⁄Kw)⁄F)
  have hCF : (integralModel (valuation F).valuationSubring (((W⁄K)⁄Kw)⁄F).toAffine).map
      (residue (valuation F).valuationSubring) = ((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F] := by
    rw [integralModel_map_residue_valExt_rf (M := F) ((W⁄K)⁄Kw)]
    exact congrArg (·⁄𝓀[F]) hKw_red
  have _ : IsScalarTower Kw F Ω := isScalarTower_field_rf fun x ↦ F.val.commutes x
  have hbc_FΩ : (((W⁄K)⁄Kw)⁄F)⁄Ω = ((W⁄K)⁄Kw)⁄Ω :=
    ((W⁄K)⁄Kw).map_baseChange (IsScalarTower.toAlgHom Kw F Ω)
  have _ : IsScalarTower 𝓀[Kw] 𝓀[F] 𝓀[Ω] :=
    isScalarTower_residue_rf (Kw := Kw) (F := F) (Ω := Ω) fun x ↦ F.val.commutes x
  have hbc_res : (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F])⁄𝓀[Ω] =
      ((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[Ω] :=
    ((reducedCurveAt W place.v hgood)⁄𝓀[Kw]).map_baseChange (IsScalarTower.toAlgHom 𝓀[Kw] 𝓀[F] 𝓀[Ω])
  have hstep := cast_reductionHom_mapAlong_rf (L := F) (M := Ω) (((W⁄K)⁄Kw)⁄F) hCF
    (ringClassLocalPoint K W place.w m P)
  unfold redToAlgClosure ringClassRedAt
  dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  change AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Ω] ↦ V.toAffine.Point) hbc_res
      (Affine.Point.mapAlong (algebraMap 𝓀[F] 𝓀[Ω]) (algebraMap 𝓀[F] 𝓀[Ω]).injective
        (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF
          (Affine.Point.reductionHom (valuation F) (ringClassLocalPoint K W place.w m P)))) = _
  rw [← hstep,
    cast_comp_eq
      (integralModel_map_residue_baseChange_tower_rf (M := Ω) (((W⁄K)⁄Kw)⁄F) hCF) hbc_res
      (integralModel_map_residue_congr_rf hbc_FΩ) hCΩ]
  let P_FΩ : ((((W⁄K)⁄Kw)⁄F)⁄Ω).toAffine.Point :=
    Affine.Point.mapAlong (algebraMap F Ω) (algebraMap F Ω).injective
      (ringClassLocalPoint K W place.w m P)
  change AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Ω] ↦ V.toAffine.Point) hCΩ
      (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Ω] ↦ V.toAffine.Point)
        (integralModel_map_residue_congr_rf hbc_FΩ)
        (Affine.Point.reductionHom (valuation Ω) P_FΩ)) = _
  rw [cast_reductionHom_eq hbc_FΩ]
  congr 2
  have hbcF : ((W⁄K)⁄Kw)⁄F = (W⁄K)⁄F := (W⁄K).map_baseChange (IsScalarTower.toAlgHom K Kw F)
  have hbcΩ : ((W⁄K)⁄Kw)⁄Ω = (W⁄K)⁄Ω := (W⁄K).map_baseChange (IsScalarTower.toAlgHom K Kw Ω)
  cases P with
  | zero =>
    have h0 : P_FΩ = (0 : ((((W⁄K)⁄Kw)⁄F)⁄Ω).toAffine.Point) := by
      dsimp only [P_FΩ]
      rw [← Affine.Point.zero_def, map_zero]
      rfl
    have h0' : Affine.Point.map (W' := (W⁄K).toAffine)
        ((((separableClosure Kw Ω).val.restrictScalars K).comp (localization place.w)).comp
          (ringClassFieldOf K m).val) Affine.Point.zero = (0 : ((W⁄K)⁄Ω).toAffine.Point) := by
      rw [← Affine.Point.zero_def, map_zero]
    rw [h0, h0', map_zero, map_zero]
  | some x y hxy =>
    have hnsF : (((W⁄K)⁄Kw)⁄F).toAffine.Nonsingular (ringClassToLocal K place.w m x)
        (ringClassToLocal K place.w m y) :=
      hbcF.symm ▸ ((W⁄K).toAffine.baseChange_nonsingular (ringClassToLocal K place.w m).injective
        x y).mpr hxy
    have hlocF : ringClassLocalPoint K W place.w m (.some x y hxy) =
        .some (ringClassToLocal K place.w m x) (ringClassToLocal K place.w m y) hnsF := by
      simp only [ringClassLocalPoint, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        Affine.Point.map_some, AddEquiv.cast_apply, Affine.Point.cast_some hbcF.symm]
    have hnsFΩ : ((((W⁄K)⁄Kw)⁄F)⁄Ω).toAffine.Nonsingular
        (algebraMap F Ω (ringClassToLocal K place.w m x))
        (algebraMap F Ω (ringClassToLocal K place.w m y)) :=
      (Affine.map_nonsingular _ (algebraMap F Ω).injective _ _).mpr hnsF
    have hPFΩ : P_FΩ = Affine.Point.some (W' := ((((W⁄K)⁄Kw)⁄F)⁄Ω).toAffine)
        (algebraMap F Ω (ringClassToLocal K place.w m x))
        (algebraMap F Ω (ringClassToLocal K place.w m y)) hnsFΩ := by
      dsimp only [P_FΩ]; rw [hlocF]; rfl
    rw [hPFΩ, Affine.Point.map_some, AddEquiv.cast_apply, AddEquiv.cast_apply,
      Affine.Point.cast_some hbc_FΩ, Affine.Point.cast_some hbcΩ.symm, Affine.Point.some.injEq]
    exact ⟨ringClassToLocal_val K place.w m x, ringClassToLocal_val K place.w m y⟩

open scoped Classical in
private theorem redToAlgClosure_ringClassFrobRedAt {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (m n : ℕ) [NeZero m] [NeZero n]
    (hsplit : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K n).fixingSubgroup)
    (Q : ((W⁄K)⁄(ringClassFieldOf K n)).toAffine.Point) :
    let Kw := place.w.adicCompletion K
    let Ω := AlgebraicClosure Kw
    letI := algebraicExtensionValuativeRel Kw Ω
    haveI := algebraicExtension_valuativeExtension Kw Ω
    letI : Fintype 𝓀[place.v.adicCompletion ℚ] := Fintype.ofFinite _
    letI : Fintype 𝓀[Kw] := Fintype.ofFinite _
    redToAlgClosure W place hgood m (ringClassFrobRedAt W place hgood m n hsplit Q) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[Ω]) (algebraMap 𝓀[Kw] 𝓀[Ω]).injective
        (quadFrob (reducedCurveAt W place.v hgood)
          (ringClassSplitRedAt W place hgood n hsplit Q)) := by
  intro Kw Ω
  let _ := algebraicExtensionValuativeRel Kw Ω
  have _ : ValuativeExtension Kw Ω := algebraicExtension_valuativeExtension Kw Ω
  let _ : Fintype 𝓀[place.v.adicCompletion ℚ] := Fintype.ofFinite _
  let _ : Fintype 𝓀[Kw] := Fintype.ofFinite _
  let F := ringClassLocalField K place.w m
  let _ := finiteIntermediateFieldValuativeRel Kw Ω F
  have _ := finiteIntermediateField_valuativeExtension Kw Ω F
  let _ : Algebra F Ω := F.val.toAlgebra
  have _ : ValuativeExtension F Ω := F.val.valuativeExtension
  have _ : IsScalarTower 𝓀[Kw] 𝓀[F] 𝓀[Ω] :=
    isScalarTower_residue_rf (Kw := Kw) (F := F) (Ω := Ω) fun x ↦ F.val.commutes x
  have hbc_res : (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F])⁄𝓀[Ω] =
      ((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[Ω] :=
    ((reducedCurveAt W place.v hgood)⁄𝓀[Kw]).map_baseChange (IsScalarTower.toAlgHom 𝓀[Kw] 𝓀[F] 𝓀[Ω])
  have hcomp : ∀ z : 𝓀[Kw], algebraMap 𝓀[F] 𝓀[Ω] (algebraMap 𝓀[Kw] 𝓀[F] z) =
      algebraMap 𝓀[Kw] 𝓀[Ω] z :=
    residue_algebraMap_comp (Kw := Kw) (F := F) (Ω := Ω) fun x ↦ F.val.commutes x
  unfold redToAlgClosure ringClassFrobRedAt
  dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  generalize quadFrob (reducedCurveAt W place.v hgood)
      (ringClassSplitRedAt W place hgood n hsplit Q) = R
  cases R with
  | zero =>
    change AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Ω] ↦ V.toAffine.Point) hbc_res
        (Affine.Point.mapAlong (algebraMap 𝓀[F] 𝓀[Ω]) (algebraMap 𝓀[F] 𝓀[Ω]).injective
          (Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective 0)) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[Ω]) (algebraMap 𝓀[Kw] 𝓀[Ω]).injective 0
    have h0 : Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
        (0 : ((reducedCurveAt W place.v hgood)⁄𝓀[Kw]).toAffine.Point) =
        (0 : (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F]).toAffine.Point) := rfl
    rw [h0]
    have h1 : Affine.Point.mapAlong (algebraMap 𝓀[F] 𝓀[Ω]) (algebraMap 𝓀[F] 𝓀[Ω]).injective
        (0 : (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F]).toAffine.Point) =
        (0 : ((((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F])⁄𝓀[Ω]).toAffine.Point) := rfl
    rw [h1, map_zero]
    rfl
  | some x y h =>
    change AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Ω] ↦ V.toAffine.Point) hbc_res
        (Affine.Point.mapAlong (algebraMap 𝓀[F] 𝓀[Ω]) (algebraMap 𝓀[F] 𝓀[Ω]).injective
          (Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
            (.some x y h))) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[Ω]) (algebraMap 𝓀[Kw] 𝓀[Ω]).injective (.some x y h)
    have hnsF : (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F]).toAffine.Nonsingular
        (algebraMap 𝓀[Kw] 𝓀[F] x) (algebraMap 𝓀[Kw] 𝓀[F] y) :=
      (Affine.map_nonsingular _ (algebraMap 𝓀[Kw] 𝓀[F]).injective x y).mpr h
    have hnsΩ : ((((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F])⁄𝓀[Ω]).toAffine.Nonsingular
        (algebraMap 𝓀[F] 𝓀[Ω] (algebraMap 𝓀[Kw] 𝓀[F] x))
        (algebraMap 𝓀[F] 𝓀[Ω] (algebraMap 𝓀[Kw] 𝓀[F] y)) :=
      (Affine.map_nonsingular _ (algebraMap 𝓀[F] 𝓀[Ω]).injective _ _).mpr hnsF
    have h1 : Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
        (Affine.Point.some x y h) =
        Affine.Point.some (W' := (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F]).toAffine)
          (algebraMap 𝓀[Kw] 𝓀[F] x) (algebraMap 𝓀[Kw] 𝓀[F] y) hnsF := rfl
    have h2 : Affine.Point.mapAlong (algebraMap 𝓀[F] 𝓀[Ω]) (algebraMap 𝓀[F] 𝓀[Ω]).injective
        (Affine.Point.some (W' := (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F]).toAffine)
          (algebraMap 𝓀[Kw] 𝓀[F] x) (algebraMap 𝓀[Kw] 𝓀[F] y) hnsF) =
        Affine.Point.some (W' := ((((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[F])⁄𝓀[Ω]).toAffine)
          (algebraMap 𝓀[F] 𝓀[Ω] (algebraMap 𝓀[Kw] 𝓀[F] x))
          (algebraMap 𝓀[F] 𝓀[Ω] (algebraMap 𝓀[Kw] 𝓀[F] y)) hnsΩ := rfl
    have hnsΩ' : (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[Ω]).toAffine.Nonsingular
        (algebraMap 𝓀[Kw] 𝓀[Ω] x) (algebraMap 𝓀[Kw] 𝓀[Ω] y) :=
      (Affine.map_nonsingular _ (algebraMap 𝓀[Kw] 𝓀[Ω]).injective x y).mpr h
    have h3 : Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[Ω]) (algebraMap 𝓀[Kw] 𝓀[Ω]).injective
        (Affine.Point.some x y h) =
        Affine.Point.some (W' := (((reducedCurveAt W place.v hgood)⁄𝓀[Kw])⁄𝓀[Ω]).toAffine)
          (algebraMap 𝓀[Kw] 𝓀[Ω] x) (algebraMap 𝓀[Kw] 𝓀[Ω] y) hnsΩ' := rfl
    rw [h1, h2, h3, AddEquiv.cast_apply, Affine.Point.cast_some hbc_res, Affine.Point.some.injEq]
    exact ⟨hcomp x, hcomp y⟩

theorem ringClassSplitToLocal_inclusion {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂]
    (hle : ringClassFieldOf K n₁ ≤ ringClassFieldOf K n₂)
    (hsplit₁ : ∀ g : AbsoluteGaloisGroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) g ∈ (ringClassFieldOf K n₁).fixingSubgroup)
    (hsplit₂ : ∀ g : AbsoluteGaloisGroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) g ∈ (ringClassFieldOf K n₂).fixingSubgroup)
    (x : ringClassFieldOf K n₁) :
    ringClassSplitToLocal K w n₂ hsplit₂ (IntermediateField.inclusion hle x) =
      ringClassSplitToLocal K w n₁ hsplit₁ x := by
  apply (algebraMap (w.adicCompletion K) (SeparableClosure (w.adicCompletion K))).injective
  rw [algebraMap_ringClassSplitToLocal, algebraMap_ringClassSplitToLocal]
  rfl

open scoped Classical in
private theorem ringClassSplitLocalPoint_map_inclusion {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve ℚ) (w : HeightOneSpectrum (𝓞 K)) (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂]
    (hle : ringClassFieldOf K n₁ ≤ ringClassFieldOf K n₂)
    (hsplit₁ : ∀ g : AbsoluteGaloisGroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) g ∈ (ringClassFieldOf K n₁).fixingSubgroup)
    (hsplit₂ : ∀ g : AbsoluteGaloisGroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) g ∈ (ringClassFieldOf K n₂).fixingSubgroup)
    (Q : ((W⁄K)⁄(ringClassFieldOf K n₁)).toAffine.Point) :
    ringClassSplitLocalPoint K W w n₂ hsplit₂
        (Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle) Q) =
      ringClassSplitLocalPoint K W w n₁ hsplit₁ Q := by
  cases Q with
  | zero => rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero]
  | some x y hxy =>
    simp only [ringClassSplitLocalPoint, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨ringClassSplitToLocal_inclusion w n₁ n₂ hle hsplit₁ hsplit₂ x,
      ringClassSplitToLocal_inclusion w n₁ n₂ hle hsplit₁ hsplit₂ y⟩

open scoped Classical in
private theorem ringClassSplitRedAt_map_inclusion {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂]
    (hle : ringClassFieldOf K n₁ ≤ ringClassFieldOf K n₂)
    (hsplit₁ : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K n₁).fixingSubgroup)
    (hsplit₂ : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K n₂).fixingSubgroup)
    (Q : ((W⁄K)⁄(ringClassFieldOf K n₁)).toAffine.Point) :
    ringClassSplitRedAt W place hgood n₂ hsplit₂
        (Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle) Q) =
      ringClassSplitRedAt W place hgood n₁ hsplit₁ Q := by
  unfold ringClassSplitRedAt
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [ringClassSplitLocalPoint_map_inclusion]

open scoped Classical in
/-- **Faithful pullback of reduction equalities along `K[m₁] ↪ K[m₂]` and `K[n₁] ↪ K[n₂]`**:
if `k • ringClassRedAt m₂ (map incl P) = k • ringClassFrobRedAt m₂ n₂ (map incl₀ Q)`, then
`k • ringClassRedAt m₁ P = k • ringClassFrobRedAt m₁ n₁ Q`. -/
theorem eq_of_ringClassRedAt_ext_eq {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v)
    {m₁ m₂ n₁ n₂ : ℕ} [NeZero m₁] [NeZero m₂] [NeZero n₁] [NeZero n₂]
    (hm : ringClassFieldOf K m₁ ≤ ringClassFieldOf K m₂)
    (hn : ringClassFieldOf K n₁ ≤ ringClassFieldOf K n₂)
    (hsplit₁ : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K n₁).fixingSubgroup)
    (hsplit₂ : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K n₂).fixingSubgroup)
    (k : ℤ)
    (P : ((W⁄K)⁄(ringClassFieldOf K m₁)).toAffine.Point)
    (Q : ((W⁄K)⁄(ringClassFieldOf K n₁)).toAffine.Point)
    (heq : k • ringClassRedAt W place hgood m₂
        (Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hm) P) =
      k • ringClassFrobRedAt W place hgood m₂ n₂ hsplit₂
        (Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hn) Q)) :
    k • ringClassRedAt W place hgood m₁ P =
      k • ringClassFrobRedAt W place hgood m₁ n₁ hsplit₁ Q := by
  let Kw := place.w.adicCompletion K
  let Ω := AlgebraicClosure Kw
  let _ := algebraicExtensionValuativeRel Kw Ω
  have _ : ValuativeExtension Kw Ω := algebraicExtension_valuativeExtension Kw Ω
  apply redToAlgClosure_injective W place hgood m₁
  rw [map_zsmul, map_zsmul,
    redToAlgClosure_ringClassRedAt W place hgood m₁ P,
    redToAlgClosure_ringClassFrobRedAt W place hgood m₁ n₁ hsplit₁ Q]
  have h2 := congrArg (redToAlgClosure W place hgood m₂) heq
  rw [map_zsmul, map_zsmul,
    redToAlgClosure_ringClassRedAt W place hgood m₂,
    redToAlgClosure_ringClassFrobRedAt W place hgood m₂ n₂ hsplit₂] at h2
  have hP_eq :
      Affine.Point.map (W' := (W⁄K).toAffine)
        ((((separableClosure Kw Ω).val.restrictScalars K).comp (localization place.w)).comp
          (ringClassFieldOf K m₂).val)
        (Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hm) P) =
      Affine.Point.map (W' := (W⁄K).toAffine)
        ((((separableClosure Kw Ω).val.restrictScalars K).comp (localization place.w)).comp
          (ringClassFieldOf K m₁).val) P := by
    cases P with
    | zero => rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero]
    | some x y hxy =>
      simp only [Affine.Point.map_some, Affine.Point.some.injEq]
      exact ⟨rfl, rfl⟩
  rw [hP_eq, ringClassSplitRedAt_map_inclusion] at h2
  exact h2

end TauTrack.HeegnerDenom
