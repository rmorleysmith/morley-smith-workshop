/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrescribedSites

/-!
# Combining a ray field with an independent finite Galois test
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

/-- Restrict a Galois element over F to the chosen copy of the rational
separable closure. No normality of F over the rationals is required. -/
def overRat (ψ : F →ₐ[ℚ] SeparableClosure ℚ) :
    AbsoluteGaloisGroup F →* AbsoluteGaloisGroup ℚ :=
  ψ.fieldRange.fixingSubgroup.subtype.comp
    (absoluteGaloisGroupEquivFixingSubgroup ℚ F ψ).toMulEquiv.toMonoidHom

/-- One finite Galois test over F simultaneously remembers both
restrictions. The fields are allowed to intersect. -/
theorem joint_restriction (ψ : F →ₐ[ℚ] SeparableClosure ℚ)
    (M : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (J : IntermediateField F (SeparableClosure F)) [FiniteDimensional F J] [IsGalois F J] :
    ∃ (L : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F L) (_ : IsGalois F L),
      ∀ a b : AbsoluteGaloisGroup F, L.val.restrictNormalHom a = L.val.restrictNormalHom b →
        M.val.restrictNormalHom (overRat ψ a) = M.val.restrictNormalHom (overRat ψ b) ∧
        J.val.restrictNormalHom a = J.val.restrictNormalHom b := by
  have cont : Continuous (overRat ψ) :=
    continuous_subtypeVal.comp (absoluteGaloisGroupEquivFixingSubgroup ℚ F ψ).continuous
  let S := overRat ψ ⁻¹' (M.fixingSubgroup : Set _) ∩ (J.fixingSubgroup : Set _)
  have op : IsOpen S :=
    ((IntermediateField.fixingSubgroup_isOpen M).preimage cont).inter
      (IntermediateField.fixingSubgroup_isOpen J)
  have one : (1 : AbsoluteGaloisGroup F) ∈ S := ⟨by
    rw [Set.mem_preimage,map_one]; exact one_mem _,one_mem _⟩
  obtain ⟨L,hL,hsub⟩ := (krullTopology_mem_nhds_one_iff F (SeparableClosure F) S).mp
    (op.mem_nhds one)
  have := hL
  let U := IntermediateField.normalClosure F L (SeparableClosure F)
  refine ⟨U,inferInstance,inferInstance,fun a b h => ?_⟩
  have mem := hsub (IntermediateField.fixingSubgroup_le (IntermediateField.le_normalClosure L)
    (mem_fixingSubgroup_of_restrictNormalHom_eq U h))
  have h1 : overRat ψ (a⁻¹*b) ∈ M.val.restrictNormalHom.ker := by
    rw [AlgHom.ker_restrictNormalHom,fieldRange_val]
    exact mem.1
  have h2 : a⁻¹*b ∈ J.val.restrictNormalHom.ker := by
    rw [AlgHom.ker_restrictNormalHom,fieldRange_val]
    exact mem.2
  rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_inv,inv_mul_eq_one] at h1
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at h2
  exact ⟨h1,h2⟩

end TauTrack.Corners.InertTwists
