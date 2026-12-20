/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayJoint
public import TauTrack.Corners.InertTwists.RayValue
import all Mathlib.Basic.Real.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension

/-!
# A degree-one prime from an embedded decomposition group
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

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open IntermediateField
open scoped Classical

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (ψ : F →ₐ[k] SeparableClosure k)
    (v : HeightOneSpectrum (𝓞 k))
    (ι : SeparableClosure k →ₐ[k] SeparableClosure (v.adicCompletion k))

/-- Adapt the descent to a completion in Kolyvagin/Main to one
specified embedding. Other primes over v may have higher degree. -/
theorem local_degree_one
    (fix : ∀ g : AbsoluteGaloisGroup (v.adicCompletion k),
      absoluteGaloisGroupMap ι g ∈ ψ.fieldRange.fixingSubgroup) :
    ∃ (w : HeightOneSpectrum (𝓞 F)) (_ : w.asIdeal.LiesOver v.asIdeal)
      (j : w.adicCompletion F →ₐ[v.adicCompletion k] v.adicCompletion k),
      ∀ x, ι (ψ x) = algebraMap _ (SeparableClosure (v.adicCompletion k))
        (j (algebraMap F (w.adicCompletion F) x)) := by
  let f := ι.comp ψ
  let A := algebraMap (v.adicCompletion k) (SeparableClosure (v.adicCompletion k))
  have mem (x : F) : ∃ a, A a = f x := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    have e := (IntermediateField.mem_fixingSubgroup_iff _ _).mp (fix g) (ψ x) ⟨x,rfl⟩
    change g (ι (ψ x)) = ι (ψ x)
    rw [← absoluteGaloisGroupMap_commutes,e]
  let b := fun x => (mem x).choose
  have hb (x) : A (b x) = f x := (mem x).choose_spec
  let t : F →ₐ[k] v.adicCompletion k :=
    { toFun := b
      map_zero' := A.injective (by rw [hb,map_zero,map_zero])
      map_one' := A.injective (by rw [hb,map_one,map_one])
      map_add' := fun x y => A.injective (by rw [hb,map_add,map_add,hb,hb])
      map_mul' := fun x y => A.injective (by rw [hb,map_mul,map_mul,hb,hb])
      commutes' := fun r => A.injective (by
        rw [hb,AlgHom.commutes]
        exact IsScalarTower.algebraMap_apply k (v.adicCompletion k) _ r) }
  obtain ⟨w,hw,j,hj⟩ := exists_algHom_adicCompletion_eq F v t
  exact ⟨w,hw,j,fun x => (hb x).symm.trans (congrArg A (hj x))⟩

variable (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (j : w.adicCompletion F →ₐ[v.adicCompletion k] v.adicCompletion k)

include j in
theorem degree_one_data :
    ramificationIndex (v.adicCompletion k) (w.adicCompletion F) = 1 ∧
    inertiaDegree (v.adicCompletion k) (w.adicCompletion F) = 1 := by
  have le := LinearMap.finrank_le_finrank_of_injective (show Function.Injective j.toLinearMap from j.injective)
  rw [Module.finrank_self,← ramificationIndex_mul_inertiaDegree] at le
  have e : 0 < ramificationIndex (v.adicCompletion k) (w.adicCompletion F) := ramificationIndex_pos
  have f : 0 < inertiaDegree (v.adicCompletion k) (w.adicCompletion F) := inertiaDegree_pos
  exact ⟨le_antisymm ((Nat.le_mul_of_pos_right _ f).trans le) e,
    le_antisymm ((Nat.le_mul_of_pos_left _ e).trans le) f⟩

/-- A degree-one version of Kolyvagin/LocalFrobenius. -/
theorem degree_one_lift {k F : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra k F] [ValuativeExtension k F] [FiniteDimensional k F]
    (σ₀ : F →ₐ[k] SeparableClosure k) (he : ramificationIndex k F = 1)
    (hf : inertiaDegree k F = 1) {Φ : AbsoluteGaloisGroup k}
    (hΦ : (Φ : AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) =
      unramifiedQuotientFrobenius k) :
    ∃ g : AbsoluteGaloisGroup F,
      (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ g : AbsoluteGaloisGroup k) = Φ ∧
        (g : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
          unramifiedQuotientFrobenius F := by
  obtain ⟨ΦF, hΦF⟩ := exists_isArithFrobeniusLift F
  set Ψ := absoluteGaloisGroupRestrictEquiv F ΦF
  have hΨ : (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ Ψ : AbsoluteGaloisGroup k) =
      absoluteGaloisGroupRestrictEquiv k (absoluteGaloisGroupExtend k F σ₀ ΦF) :=
    (absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend k F σ₀ ΦF).symm
  have hq : ((absoluteGaloisGroupEquivFixingSubgroup k F σ₀ Ψ : AbsoluteGaloisGroup k) :
      AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) =
        ((Φ : AbsoluteGaloisGroup k) :
          AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) := by
    apply (quotientSeparableClosureInertiaSubgroupEquivZHat k).injective
    rw [hΨ, quotientSeparableClosureInertiaSubgroupEquivZHat_mk,
      ContinuousMulEquiv.symm_apply_apply, hΦF.unramifiedZHatHom_absoluteGaloisGroupExtend σ₀, hf,
      hΦ,
      quotientSeparableClosureInertiaSubgroupEquivZHat_unramifiedQuotientFrobenius, pow_one]
  rw [QuotientGroup.eq] at hq
  obtain ⟨s, hs, hse⟩ := exists_mem_separableClosureInertiaSubgroup_eq σ₀ he hq
  refine ⟨Ψ * s, ?_, ?_⟩
  · rw [map_mul, Subgroup.coe_mul, hse, mul_inv_cancel_left]
  · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff s).2 hs, mul_one,
      unramifiedQuotientFrobenius_eq_mk_of_isArithFrobeniusLift hΦF]


end TauTrack.Corners.InertTwists
