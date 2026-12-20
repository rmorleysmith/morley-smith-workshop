/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MaxChain

/-!
# Reduction of geometric points over a local field

We assemble the finite-field-of-definition argument of Kolyvagin/FiniteSingular
into one subgroup. This lets us compare *sums* of division points. The torsion
argument follows KolyvaginDeep/KolyvaginPlacePow.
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


open TauCeti.Isogeny ValuativeRel IsLocalRing

/-- An integral elliptic model over `𝒪[L]` stays elliptic after base change along a compatible
valuation extension `M/L`. -/
theorem goodModelOver {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valuationSubring_baseChange E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x => Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (E : WeierstrassCurve L)
    [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]

def geomPoint := (Affine.Point.map (separableClosure L (AlgebraicClosure L)).val).comp
  E.pointCoeffEquiv.symm.toAddMonoidHom

/-- The part of the reduction kernel represented over a specified finite extension. -/
def kerOver (F : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L F] :
    AddSubgroup E.PointCoeff :=
  let := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  let := finiteIntermediateFieldTopology L (AlgebraicClosure L) F
  have := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) F
  have := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  have := goodModelOver (M := F) E
  (((Affine.Point.reductionHom (W := (E⁄F).toAffine) (valuation F)).ker.map
    (Affine.Point.map F.val)).comap (geomPoint E))

theorem kerOver_mono {F M : IntermediateField L (AlgebraicClosure L)}
    [FiniteDimensional L F] [FiniteDimensional L M] (hle : F ≤ M) :
    kerOver E F ≤ kerOver E M := by
  let := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  let := finiteIntermediateFieldTopology L (AlgebraicClosure L) F
  have := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) F
  have := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  have := goodModelOver (M := F) E
  let := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) M
  let := finiteIntermediateFieldTopology L (AlgebraicClosure L) M
  have := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) M
  have := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) M
  have := goodModelOver (M := M) E
  rintro x ⟨P, hP, he⟩
  let i := IntermediateField.inclusion hle
  refine ⟨Affine.Point.map i P, ?_, ?_⟩
  · change Affine.Point.reductionHom (valuation F) P = 0 at hP
    change Affine.Point.reductionHom (valuation M) (Affine.Point.map i P) = 0
    rw [Affine.Point.reductionHom_eq_zero_iff] at hP ⊢
    rcases hP with rfl | hpole
    · exact Or.inl (map_zero _)
    · right
      rw [Affine.Point.xCoord_map]
      let : Algebra F M := i.toRingHom.toAlgebra
      have : IsScalarTower L F M := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
      have : ValuativeExtension F M := ValuativeExtension.of_isScalarTower (K := L)
      exact (ValuativeRel.isEquiv (valuation F)
        ((valuation M).comap (algebraMap F M))).one_lt_iff_one_lt.mp hpole
  · rw [Affine.Point.map_map]
    exact he

/-- Geometric points reducing to the origin, allowing any finite field of definition. -/
def redKernel : AddSubgroup E.PointCoeff where
  carrier := {x | ∃ F : IntermediateField L (AlgebraicClosure L),
    ∃ _ : FiniteDimensional L F, x ∈ kerOver E F}
  zero_mem' := ⟨⊥, inferInstance, zero_mem _⟩
  neg_mem' := by
    rintro x ⟨F, hf, hx⟩
    exact ⟨F, hf, neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨F, hf, hx⟩ ⟨M, hm, hy⟩
    have := IntermediateField.finiteDimensional_sup F M
    exact ⟨F ⊔ M, this, add_mem (kerOver_mono E le_sup_left hx) (kerOver_mono E le_sup_right hy)⟩

theorem zero_of_redKernel {n : ℕ} (hn : (n : 𝓀[L]) ≠ 0) {x : E.PointCoeff}
    (hx : x ∈ redKernel E) (ht : n • x = 0) : x = 0 := by
  obtain ⟨F, hf, P, hred, he⟩ := hx
  let := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  let := finiteIntermediateFieldTopology L (AlgebraicClosure L) F
  have := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) F
  have := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  have := goodModelOver (M := F) E
  have hnF : (n : 𝓀[F]) ≠ 0 := by
    rw [← map_natCast (algebraMap 𝓀[L] 𝓀[F])]
    exact (map_ne_zero_iff _ (algebraMap 𝓀[L] 𝓀[F]).injective).mpr hn
  have hP : n • P = 0 := by
    apply Affine.Point.map_injective F.val
    rw [map_nsmul, he, ← map_nsmul, ht, map_zero, map_zero]
  have : IsIntegral 𝒪[F] (E⁄F).toAffine := isIntegral_valuationSubring_baseChange E
  have hm : P ∈ (E⁄F).toAffine.nonsingularReduction (valuation F) := by simp
  have hk : (⟨P, hm⟩ : (E⁄F).toAffine.nonsingularReduction (valuation F)) ∈
      ((E⁄F).toAffine.nonsingularReductionHom (valuation F)).ker := by
    rw [AddMonoidHom.mem_ker, ← Affine.Point.reductionHom_apply (valuation F)]
    exact hred
  have : E.IsElliptic := by rw [← baseChange_integralModel_eq 𝒪[L] E]; infer_instance
  have hinj := (Affine.nsmul_ker_nonsingularReductionHom_bijective_of_localField
    (E⁄F).toAffine hnF).1
  have hz : (⟨⟨P, hm⟩, hk⟩ : ((E⁄F).toAffine.nonsingularReductionHom (valuation F)).ker) = 0 :=
    hinj (Subtype.ext (Subtype.ext (by
      change n • P = n • (0 : (E⁄F).toAffine.Point)
      rw [hP, nsmul_zero])))
  have h0 : P = 0 := congrArg (fun z => z.val.val) hz
  apply E.pointCoeffEquiv.symm.injective
  apply Affine.Point.map_injective (separableClosure L (AlgebraicClosure L)).val
  change geomPoint E x = geomPoint E 0
  rw [← he, h0, map_zero, map_zero]

/-- Inertia acts trivially modulo the geometric reduction kernel. -/
theorem inertia_sub_mem {g : AbsoluteGaloisGroup L}
    (hg : g ∈ separableClosureInertiaSubgroup L) (x : E.PointCoeff) :
    g • x - x ∈ redKernel E := by
  rw [separableClosureInertiaSubgroup_def] at hg
  obtain ⟨σ, hσ, rfl⟩ := hg
  let R_alg := geomPoint E x
  obtain ⟨M, _, _, hM⟩ := Affine.Point.exists_finiteDimensional_normal_map_val_eq R_alg
  obtain ⟨R_M, hRM⟩ := hM
  let σ' : Gal(AlgebraicClosure L/L) := σ
  let σ_M : Gal(M/L) := AlgEquiv.restrictNormal σ' M
  let := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) M
  let := finiteIntermediateFieldTopology L (AlgebraicClosure L) M
  have := finiteIntermediateField_isNonarchimedeanLocalField L (AlgebraicClosure L) M
  have := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) M
  have := goodModelOver (M := M) E
  have hσM : σ_M ∈ LocalFieldsRamification.lowerRamificationGroup L M 0 :=
    restrictNormal_mem_lowerRamificationGroup_zero M hσ
  have hdec : σ_M ∈ (valuation M).valuationSubring.decompositionSubgroup L := by
    rw [TauCeti.decompositionSubgroup_valuationSubring_eq_top]
    exact Subgroup.mem_top σ_M
  have hinert : (⟨σ_M, hdec⟩ : (valuation M).valuationSubring.decompositionSubgroup L) ∈
      (valuation M).valuationSubring.inertiaSubgroup L := by
    rw [← TauCeti.IsLocalRing.ramificationGroup_zero_eq_inertiaSubgroup,
      TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff]
    rintro ⟨x, hx⟩
    rw [LocalFieldsRamification.lowerRamificationGroup_def,
      TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff] at hσM
    have h := hσM ⟨x, hx⟩
    rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h
    exact (Valuation.mem_maximalIdeal_iff _ _).mpr h
  refine ⟨M, inferInstance, Affine.Point.map σ_M.toAlgHom R_M - R_M, ?_, ?_⟩
  · change Affine.Point.reductionHom (valuation M) _ = 0
    rw [map_sub, Affine.Point.reductionHom_map_of_mem_inertiaSubgroup (valuation M) hinert,
      sub_self]
  · have h1 := Affine.Point.map_map_val_eq_map_val_map_restrictNormal (W := E) (σ := σ') (M := M)
      R_M
    rw [map_sub, ← h1, hRM]
    change _ = Affine.Point.map (separableClosure L (AlgebraicClosure L)).val
      (E.pointCoeffEquiv.symm (absoluteGaloisGroupRestrictEquiv L σ • x - x))
    rw [map_sub, map_sub, pointCoeffEquiv_symm_smul]
    have h2 := Affine.Point.map_map_separableClosure_val (W := E) (σ := σ')
      (E.pointCoeffEquiv.symm x)
    exact congrArg (· - R_alg) h2

end TauTrack.Corners.InertTwists
