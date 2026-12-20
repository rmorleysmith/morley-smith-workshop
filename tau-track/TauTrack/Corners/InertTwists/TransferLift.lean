/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TransferSquare

/-!
# Exactly one embedding above the distinguished lift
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

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 6000
set_option quotPrecheck false

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (ψ : F →ₐ[k] SeparableClosure k)
    (v : HeightOneSpectrum (𝓞 k))
    (ι : SeparableClosure k →ₐ[k] SeparableClosure (v.adicCompletion k))

local notation "G" => AbsoluteGaloisGroup k
local notation "U" => ψ.fieldRange.fixingSubgroup
local notation "L" => v.adicCompletion k
local notation "H" => AbsoluteGaloisGroup L

variable (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (d : w.adicCompletion F →ₐ[v.adicCompletion k] v.adicCompletion k)
    (hd : ∀ x, ι (ψ x) = algebraMap _ (SeparableClosure (v.adicCompletion k))
      (d (algebraMap F (w.adicCompletion F) x)))
local notation "M" => w.adicCompletion F

include hd in
theorem lift_fixed (g : H) : absoluteGaloisGroupMap ι g ∈ U := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rintro _ ⟨x,rfl⟩
  apply (show Function.Injective ι from ι.injective)
  change ι (absoluteGaloisGroupMap ι g (ψ x)) = ι (ψ x)
  rw [absoluteGaloisGroupMap_commutes,hd,AlgEquiv.commutes]

include hd in
theorem lift_unique (t : G) (e : M →ₐ[L] SeparableClosure L)
    (ht : ∀ x, ι (t (ψ x)) = e (algebraMap F M x)) : t ∈ U := by
  have inv (y : M) : algebraMap L M (d y) = y := by
    exact d.injective (d.commutes (d y))
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rintro _ ⟨x,rfl⟩
  apply (show Function.Injective ι from ι.injective)
  change ι (t (ψ x)) = ι (ψ x)
  rw [ht,hd]
  exact (congrArg e (inv _).symm).trans (e.commutes _)

include hd in
theorem lift_other (t : G) (ht : t ∉ U) :
    ∃ (w' : HeightOneSpectrum (𝓞 F)) (_ : w'.asIdeal.LiesOver v.asIdeal)
      (e : w'.adicCompletion F →ₐ[L] SeparableClosure L), w' ≠ w ∧
        ∀ x, ι (t (ψ x)) = e (algebraMap F (w'.adicCompletion F) x) := by
  obtain ⟨w',hw',e,he⟩ := exists_algHom_adicCompletion_eq F v ((ι.comp t.toAlgHom).comp ψ)
  refine ⟨w',hw',e,?_,he⟩
  intro h
  subst w'
  exact ht (lift_unique ψ v ι w d hd t e he)

end TauTrack.Corners.InertTwists
