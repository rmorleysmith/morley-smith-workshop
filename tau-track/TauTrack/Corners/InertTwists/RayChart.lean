/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayField
public import TauTrack.Corners.InertTwists.RayOrigin

/-!
# The prescribed place in the residual torsion field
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

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

open IntermediateField

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] (σ : K →ₐ[k] SeparableClosure k)
  (W : WeierstrassCurve k) [W.IsElliptic] {p n : ℕ} [hp : Fact p.Prime]

/-- Data over the preimage of the order-two Frobenius group.
The first condition records the residual action, and the next three
specify the prime and its Artin coordinate simultaneously for all
moduli. -/
structure RayChart (i : KolyvaginPlacePow K W p (n+1))
    (F : Type) [Field F] [NumberField F] [Algebra k F] (ψ : F →ₐ[k] SeparableClosure k)
    (w : HeightOneSpectrum (𝓞 F)) (g : AbsoluteGaloisGroup F) : Prop where
  action : ∀ a : AbsoluteGaloisGroup k, a ∈ ψ.fieldRange.fixingSubgroup ↔
    (∀ x : W.TorsionCoeff p, a • x = x) ∨
    (∀ x : W.TorsionCoeff p, a • x =
      (absoluteGaloisGroupEquivFixingSubgroup k F ψ g : AbsoluteGaloisGroup k) • x)
  lift : ∃ (_ : w.asIdeal.LiesOver i.v.asIdeal)
      (j : w.adicCompletion F →ₐ[i.v.adicCompletion k] i.v.adicCompletion k),
      ∀ x, sepLocalization σ i.v i.w (ψ x) = algebraMap _ (SeparableClosure (i.v.adicCompletion k))
        (j (algebraMap F (w.adicCompletion F) x))
  place : w.under (𝓞 k) = i.v ∧ w.asIdeal.inertiaDeg (𝓞 k) = 1
  artin : ∀ (m : Modulus F) (hw : w ∉ m.support), rayValue m g = idealClass m (rayPrime m w hw)
  outside : (absoluteGaloisGroupEquivFixingSubgroup k F ψ g : AbsoluteGaloisGroup k) ∉
    σ.fieldRange.fixingSubgroup
  square : ∀ x : W.TorsionCoeff (p^(n+1)),
    (absoluteGaloisGroupEquivFixingSubgroup k F ψ g : AbsoluteGaloisGroup k) •
    (absoluteGaloisGroupEquivFixingSubgroup k F ψ g : AbsoluteGaloisGroup k) • x = x
  nonscalar : ∀ d : ZMod p, d*d = 1 → ∃ x : W.TorsionCoeff p,
    (absoluteGaloisGroupEquivFixingSubgroup k F ψ g : AbsoluteGaloisGroup k) • x ≠ d • x

omit [IsGalois k K] in
private theorem chart_of_action (i : KolyvaginPlacePow K W p (n+1))
    (F : Type) [Field F] [NumberField F] [Algebra k F] (ψ : F →ₐ[k] SeparableClosure k)
    (eq : ψ.fieldRange.fixingSubgroup = twoActions W
      (absoluteGaloisGroupMap (sepLocalization σ i.v i.w) (frobLift (i.v.adicCompletion k)))
      (residual_involution W σ i)) :
    ∃ (w : HeightOneSpectrum (𝓞 F)) (g : AbsoluteGaloisGroup F), RayChart σ W i F ψ w g := by
  let ι := sepLocalization σ i.v i.w
  obtain ⟨w,g,lift,hw,hd,hg,artin⟩ := ray_origin ψ i.v ι (by
    rw [eq]; exact local_twoActions W σ i)
  refine ⟨w,g,RayChart.mk ?_ lift ⟨hw,hd⟩ artin ?_ ?_ ?_⟩
  · rw [hg,eq]
    exact fun _ => Iff.rfl
  · rw [hg]
    exact absoluteGaloisGroupMap_not_mem_fixingSubgroup σ i.v i.w
      (by rw [i.isKolyvagin.inertiaDegree_eq]; decide)
  · intro x
    apply torsionCoeffBaseChange_injective W ι (p^(n+1))
    rw [hg,torsionCoeffBaseChange_smul,torsionCoeffBaseChange_smul,i.isKolyvagin.frob_sq]
  intro d hd
  obtain ⟨x,hx⟩ := i.isKolyvagin.frob_ne d hd
  obtain ⟨P,rfl⟩ := (torsionCoeffBaseChange_bijective_of_isUnit W ι
    (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit).surjective x
  refine ⟨P,fun h => hx ?_⟩
  rw [hg] at h
  rw [← torsionCoeffBaseChange_smul,h]
  exact ((W.torsionCoeffBaseChange ι p).toZModLinearMap p).map_smul d _

omit [IsGalois k K] in
/-- Construct the field and a prime of degree one starting at the
prescribed Kolyvagin place. No compatibility condition is imposed
on a later choice of modulus except coprimality. -/
theorem exists_ray_chart (i : KolyvaginPlacePow K W p (n+1)) :
    ∃ (F : IntermediateField k (SeparableClosure k)) (_ : NumberField F)
      (w : HeightOneSpectrum (𝓞 F)) (g : AbsoluteGaloisGroup F),
        RayChart σ W i F F.val w g := by
  let ι := sepLocalization σ i.v i.w
  let τ := absoluteGaloisGroupMap ι (frobLift (i.v.adicCompletion k))
  let H := twoActions W τ (residual_involution W σ i)
  let F := fixedField H
  have op : IsOpen (H : Set (AbsoluteGaloisGroup k)) := twoActions_open W τ _
  have : FiniteDimensional k F := finiteDimensional_fixedField_of_isOpen op
  have : NumberField F := NumberField.of_module_finite k F
  have eq : F.val.fieldRange.fixingSubgroup = H := by
    rw [fieldRange_val]
    exact fixingSubgroup_fixedField_of_isOpen op
  exact ⟨F,inferInstance,chart_of_action σ W i F F.val eq⟩

end TauTrack.Corners.InertTwists
