/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

The theorem and its proof are taken from Tau Ceti,
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/MaximalUnramified.lean`, tag `main-2026-12-01`.
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified
import all TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower

/-! Tau Ceti's private theorem `TauCeti.ClassFieldTheory.exists_relBrInfl_eq_layerInv_eq`
(tag `main-2026-12-01`) with one line of its proof replaced by a lemma on arbitrary intermediate
fields. The statement is unchanged. See `README.md`. -/

noncomputable section

open IntermediateField TauCeti TauCeti.ClassFieldTheory

namespace ReplayCheck

/-- For intermediate fields `S ≤ T` of `L/K`, with `T` an `S`-algebra by the inclusion: the
inclusion followed by the embedding of `T` is the embedding of `S`. Stated for arbitrary
intermediate fields, so that the kernel checks the `rfl` on variables. -/
theorem val_comp_toAlgHom_of_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S T : IntermediateField K L} (h : S ≤ T) :
    letI : Algebra S T := (IntermediateField.inclusion h).toAlgebra
    haveI : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    T.val.comp (IsScalarTower.toAlgHom K S T) = S.val :=
  AlgHom.ext fun _ => rfl

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

local notation "𝓤" f:max => unramifiedExtension K (SeparableClosure K) f

theorem patched (f g : ℕ+) (hfg : (f : ℕ) ∣ g)
    (y : groupCohomology (Rep.ofMulDistribMulAction Gal(𝓤 f/K) (𝓤 f)ˣ) 2) :
    ∃ y' : groupCohomology (Rep.ofMulDistribMulAction Gal(𝓤 g/K) (𝓤 g)ˣ) 2,
      relBrInfl K (𝓤 g) (𝓤 g).val y' = relBrInfl K (𝓤 f) (𝓤 f).val y ∧
        layerInv K g y' = layerInv K f y := by
  let _ : Algebra (𝓤 f) (𝓤 g) :=
    (IntermediateField.inclusion (unramifiedExtension_le_of_dvd g.ne_zero hfg)).toAlgebra
  have : IsScalarTower K (𝓤 f) (𝓤 g) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨groupCohomology.map (AlgEquiv.restrictNormalHom (𝓤 f))
    (unitsInflationHom K (𝓤 f) (𝓤 g)) 2 y, ?_, ?_⟩
  · have hσ : (𝓤 g).val.comp (IsScalarTower.toAlgHom K (𝓤 f) (𝓤 g)) = (𝓤 f).val :=
      val_comp_toAlgHom_of_le (unramifiedExtension_le_of_dvd g.ne_zero hfg)
    rw [relBrInfl_map, hσ]
  · let _ := algebraicExtensionValuativeRel K (𝓤 f)
    let _ := algebraicExtensionNormedFieldTopology K (𝓤 f)
    have := finiteExtension_isNonarchimedeanLocalField K (𝓤 f)
    have := algebraicExtension_valuativeExtension K (𝓤 f)
    have : IsUnramified K (𝓤 f) := isUnramified_unramifiedExtension
    let _ := algebraicExtensionValuativeRel K (𝓤 g)
    let _ := algebraicExtensionNormedFieldTopology K (𝓤 g)
    have := finiteExtension_isNonarchimedeanLocalField K (𝓤 g)
    have := algebraicExtension_valuativeExtension K (𝓤 g)
    have : IsUnramified K (𝓤 g) := isUnramified_unramifiedExtension
    have : ValuativeExtension (𝓤 f) (𝓤 g) :=
      algebraicExtension_valuativeExtension_tower K (𝓤 f) (𝓤 g)
    exact unramifiedInv_map K (𝓤 f) (𝓤 g) y

/-- Public handle, so that the exporter can be pointed at the theorem above. -/
public theorem patchedUse : True := by
  have := @patched
  trivial

end ReplayCheck
