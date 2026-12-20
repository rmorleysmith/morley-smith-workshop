/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayJoint
public import TauTrack.Corners.InertTwists.RayValue
public import TauTrack.Corners.InertTwists.RayDetect

/-!
# Degree-one Chebotarev with a prescribed ray coordinate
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

/-- Follow the same local Frobenius down both sides of the square. -/
private theorem under_frob {k : Type} [Field k] [NumberField k] [Algebra k F]
    (ψ : F →ₐ[k] SeparableClosure k)
    (M : IntermediateField k (SeparableClosure k)) [IsGalois k M] [NumberField M]
    (v : HeightOneSpectrum (𝓞 k)) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (away : v ∉ ramifiedSupport k M)
    (Φ : AbsoluteGaloisGroup (w.adicCompletion F))
    (hf : ((absoluteGaloisGroupEquivFixingSubgroup _ _ (localEmb v w) Φ :
        AbsoluteGaloisGroup (v.adicCompletion k)) :
          AbsoluteGaloisGroup (v.adicCompletion k) ⧸
          separableClosureInertiaSubgroup (v.adicCompletion k)) =
        unramifiedQuotientFrobenius (v.adicCompletion k)) :
    v ∈ Chebotarev.frobeniusPrimeSet k M (ConjClasses.mk (M.val.restrictNormalHom
      (absoluteGaloisGroupEquivFixingSubgroup k F ψ
        (absoluteGaloisGroupMap (localization w) Φ) : AbsoluteGaloisGroup k))) := by
  have hur (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
      Algebra.IsUnramifiedAt (𝓞 k) Q :=
    NumberField.isUnramifiedAway_ramifiedSupport (K := k) (L := M) v away Q
  refine Chebotarev.mem_frobeniusPrimeSet_iff.mpr ⟨hur,?_⟩
  rw [← absoluteGaloisGroupMap_ι_eq ψ (localEmb v w) (localization w)
    (sepLocalization ψ v w) (sepLocalization_spec ψ v w) Φ]
  exact artinSymbol_eq_mk_restrictNormalHom_absoluteGaloisGroupMap M.val v hur
    (sepLocalization ψ v w) hf

def RayAt (m : Modulus F) (a : RayClassGroup m) (v : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  ∃ (w : HeightOneSpectrum (𝓞 F)) (hw : w ∉ m.support),
    w.under (𝓞 ℚ) = v ∧ w.asIdeal.inertiaDeg ℤ = 1 ∧ idealClass m (rayPrime m w hw) = a

/-- Force a degree-one prime in a specified ray class over F, and keep
the rational Frobenius class in every given finite Galois quotient.
Compatibility is encoded by the *same* element g of the absolute group. -/
theorem realize_ray (ψ : F →ₐ[ℚ] SeparableClosure ℚ) (m : Modulus F)
    (g : AbsoluteGaloisGroup F) (C : Set (HeightOneSpectrum (𝓞 ℚ))) (hc : C.Finite) :
    Realizes (overRat ψ g) (fun v => v ∉ C ∧ RayAt m (rayValue m g) v) := by
  intro M _ _ _ B hb
  obtain ⟨L,hl,hg,agree⟩ := joint_restriction ψ M (rayClassField m)
  have : NumberField L := NumberField.of_module_finite F L
  let bad := B ∪ C ∪ (ramifiedSupport ℚ M : Set _)
  have fin : bad.Finite := (hb.union hc).union (Finset.finite_toSet _)
  have badF := (HeightOneSpectrum.primesAbove_finite (𝓞 ℚ) (𝓞 F) fin).union
    m.support.finite_toSet
  obtain ⟨w,⟨hw,hd⟩,ok⟩ := ((Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_inertiaDeg_eq_one
    F L (ConjClasses.mk (L.val.restrictNormalHom g))).sdiff badF).nonempty
  let v := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp rfl
  have away : w ∉ m.support := fun h => ok (.inr h)
  have hv : v ∉ bad := fun h => ok (.inl (by rw [HeightOneSpectrum.mem_primesAbove_iff]; exact h))
  simp only [bad,Set.mem_union,not_or] at hv
  obtain ⟨⟨nv,nc⟩,unr⟩ := hv
  obtain ⟨Φ,hΦ,hvΦ⟩ := degree_one_frob v w hd
  let X := absoluteGaloisGroupMap (localization w) Φ
  obtain ⟨hur,art⟩ := Chebotarev.mem_frobeniusPrimeSet_iff.mp hw
  have conj : IsConj (L.val.restrictNormalHom g) (L.val.restrictNormalHom X) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj,← art]
    exact artinSymbol_eq_mk_restrictNormalHom_absoluteGaloisGroupMap L.val w hur (localization w) hΦ
  obtain ⟨b,hb'⟩ := isConj_iff.mp conj
  obtain ⟨a,ha⟩ := L.val.restrictNormalHom_surjective b
  obtain ⟨eq,ray⟩ := agree (a * g * a⁻¹) X (by rw [map_mul,map_mul,map_inv,ha,hb'])
  refine ⟨v,?_,nv,nc,w,away,rfl,hd,?_⟩
  · have step := under_frob ψ M v w unr Φ hvΦ
    change v ∈ Chebotarev.frobeniusPrimeSet ℚ M
      (ConjClasses.mk (M.val.restrictNormalHom (overRat ψ X))) at step
    rwa [← eq,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,
      ← show ConjClasses.mk (M.val.restrictNormalHom (overRat ψ g)) =
        ConjClasses.mk (M.val.restrictNormalHom (overRat ψ a) *
          M.val.restrictNormalHom (overRat ψ g) * (M.val.restrictNormalHom (overRat ψ a))⁻¹)
        from ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨_,rfl⟩)] at step
  rw [← rayValue_frob m w away (localization w) hΦ]
  change rayValue m X = _
  have hr : rayValue m (a*g*a⁻¹) = rayValue m X := congrArg (rayClassArtinEquiv m).symm ray
  rw [← hr,map_mul,map_mul,map_inv]
  rw [mul_comm (rayValue m a),mul_assoc,mul_inv_cancel,mul_one]

end TauTrack.Corners.InertTwists
