/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayLocal
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension

/-!
# Identifying the prescribed ray class at a degree-one prime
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

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

/-- One prime of F above v, with its ray coordinate valid for every
modulus avoiding it. No global splitting hypothesis on v is needed. -/
theorem ray_origin (ψ : F →ₐ[k] SeparableClosure k)
    (v : HeightOneSpectrum (𝓞 k))
    (ι : SeparableClosure k →ₐ[k] SeparableClosure (v.adicCompletion k))
    (fix : ∀ g : AbsoluteGaloisGroup (v.adicCompletion k),
      absoluteGaloisGroupMap ι g ∈ ψ.fieldRange.fixingSubgroup) :
    ∃ (w : HeightOneSpectrum (𝓞 F)) (g : AbsoluteGaloisGroup F),
      (∃ (_ : w.asIdeal.LiesOver v.asIdeal)
        (j : w.adicCompletion F →ₐ[v.adicCompletion k] v.adicCompletion k),
        ∀ x, ι (ψ x) = algebraMap _ (SeparableClosure (v.adicCompletion k))
          (j (algebraMap F (w.adicCompletion F) x))) ∧
      w.under (𝓞 k) = v ∧ w.asIdeal.inertiaDeg (𝓞 k) = 1 ∧
      (absoluteGaloisGroupEquivFixingSubgroup k F ψ g : AbsoluteGaloisGroup k) =
        absoluteGaloisGroupMap ι (frobLift (v.adicCompletion k)) ∧
      ∀ (m : Modulus F) (hw : w ∉ m.support), rayValue m g = idealClass m (rayPrime m w hw) := by
  obtain ⟨w,hw,j,hj⟩ := local_degree_one ψ v ι fix
  obtain ⟨he,hf⟩ := degree_one_data v w j
  let V := v.adicCompletion k
  let U := w.adicCompletion F
  let t : U →ₐ[V] SeparableClosure V := (Algebra.ofId V (SeparableClosure V)).comp j
  let a := sepEquiv k F ψ
  let b := sepEquiv V U t
  let r : SeparableClosure F →ₐ[F] SeparableClosure U :=
    { toRingHom := b.toRingEquiv.toRingHom.comp (ι.toRingHom.comp a.symm.toRingEquiv.toRingHom)
      commutes' := by
        intro x
        change b (ι (a.symm (algebraMap F _ x))) = _
        have ha : a.symm (algebraMap F _ x) = ψ x := by
          apply a.injective
          rw [AlgEquiv.apply_symm_apply]
          exact (separableClosureRingEquiv_symm_apply_eq_algebraMap k F ψ x).symm
        rw [ha,hj]
        change b (t (algebraMap F U x)) = _
        rw [IsScalarTower.algebraMap_apply F U (SeparableClosure U)]
        exact separableClosureRingEquiv_symm_apply_eq_algebraMap V U t _ }
  have square (x) : b (ι x) = r (a x) := by
    change _ = b (ι (a.symm (a x)))
    rw [AlgEquiv.symm_apply_apply]
  obtain ⟨Φ,eq,hΦ⟩ := degree_one_lift t he hf (mk_frobLift V)
  refine ⟨w,absoluteGaloisGroupMap r Φ,⟨hw,j,hj⟩,HeightOneSpectrum.under_eq_iff_liesOver.mpr hw,?_,?_,
    fun m h => rayValue_frob m w h r hΦ⟩
  · rwa [inertiaDegree_def,HeightOneSpectrum.finrank_residueField_adicCompletion] at hf
  rw [← absoluteGaloisGroupMap_ι_eq ψ t r ι square Φ,eq]

end TauTrack.Corners.InertTwists
