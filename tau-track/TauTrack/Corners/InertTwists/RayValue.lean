/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
public import TauTrack.Corners.InertTwists.PrescribedSites
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension

/-!
# Ray classes and local Frobenius over a second field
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

variable {F : Type} [Field F] [NumberField F]

/-- The Artin coordinate of a global Galois element. -/
def rayValue (m : Modulus F) : AbsoluteGaloisGroup F →* RayClassGroup m :=
  (rayClassArtinEquiv m).symm.toMonoidHom.comp (rayClassField m).val.restrictNormalHom

def rayPrime (m : Modulus F) (w : HeightOneSpectrum (𝓞 F)) (away : w ∉ m.support) :
    integralIdealsPrimeTo m :=
  ⟨w.asIdeal,by
    exact Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr
      (Ideal.isPrimeTo_iff.mp (Ideal.isPrimeTo_asIdeal_iff.mpr away)))⟩

theorem rayValue_frob (m : Modulus F) (w : HeightOneSpectrum (𝓞 F)) (away : w ∉ m.support)
    (ι : SeparableClosure F →ₐ[F] SeparableClosure (w.adicCompletion F))
    {Φ : AbsoluteGaloisGroup (w.adicCompletion F)}
    (hΦ : (Φ : AbsoluteGaloisGroup (w.adicCompletion F) ⧸
      separableClosureInertiaSubgroup (w.adicCompletion F)) =
        unramifiedQuotientFrobenius (w.adicCompletion F)) :
    rayValue m (absoluteGaloisGroupMap ι Φ) = idealClass m (rayPrime m w away) := by
  have ha := isAdmissibleModulus_rayClassField m
  have hur (Q : Ideal (𝓞 (rayClassField m))) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
      Algebra.IsUnramifiedAt (𝓞 F) Q :=
    ha.isUnramifiedAt_of_notMem_support away
      ⟨Q,inferInstance,Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  obtain ⟨u,hu,hfro⟩ := exists_isArithFrobAt_restrictNormalHom_absoluteGaloisGroupMap
    (rayClassField m).val w hur ι hΦ
  have := hur u.asIdeal
  have : u.asIdeal.LiesOver (rayPrime m w away : Ideal (𝓞 F)) := hu
  apply (rayClassArtinEquiv m).injective
  rw [rayValue,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply,rayClassArtinEquiv_apply]
  exact isArithFrobAt_eq_of_isUnramifiedAt hfro
    (isArithFrobAt_rayClassArtinMap_idealClass ha _ _)

theorem degree_one_frob (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] (deg : w.asIdeal.inertiaDeg ℤ = 1) :
    ∃ Φ : AbsoluteGaloisGroup (w.adicCompletion F),
      (Φ : AbsoluteGaloisGroup (w.adicCompletion F) ⧸
        separableClosureInertiaSubgroup (w.adicCompletion F)) =
          unramifiedQuotientFrobenius (w.adicCompletion F) ∧
      ((absoluteGaloisGroupEquivFixingSubgroup _ _ (localEmb v w) Φ :
        AbsoluteGaloisGroup (v.adicCompletion ℚ)) :
          AbsoluteGaloisGroup (v.adicCompletion ℚ) ⧸
          separableClosureInertiaSubgroup (v.adicCompletion ℚ)) =
        unramifiedQuotientFrobenius (v.adicCompletion ℚ) := by
  have hd : inertiaDegree (v.adicCompletion ℚ) (w.adicCompletion F) = 1 := by
    rwa [inertiaDegree_def,HeightOneSpectrum.finrank_residueField_adicCompletion,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
  obtain ⟨g,hg⟩ := exists_isArithFrobeniusLift (w.adicCompletion F)
  refine ⟨absoluteGaloisGroupRestrictEquiv _ g,?_,?_⟩
  · exact (unramifiedQuotientFrobenius_eq_mk_of_isArithFrobeniusLift hg).symm
  have hΨ : (absoluteGaloisGroupEquivFixingSubgroup _ _ (localEmb v w)
      (absoluteGaloisGroupRestrictEquiv _ g) : AbsoluteGaloisGroup (v.adicCompletion ℚ)) =
      absoluteGaloisGroupRestrictEquiv _ (absoluteGaloisGroupExtend _ _ (localEmb v w) g) :=
    (absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend _ _ (localEmb v w) g).symm
  apply (quotientSeparableClosureInertiaSubgroupEquivZHat _).injective
  rw [hΨ,quotientSeparableClosureInertiaSubgroupEquivZHat_mk,
    ContinuousMulEquiv.symm_apply_apply,hg.unramifiedZHatHom_absoluteGaloisGroupExtend,hd,
    quotientSeparableClosureInertiaSubgroupEquivZHat_unramifiedQuotientFrobenius,pow_one]

end TauTrack.Corners.InertTwists
