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

/-! A copy of Tau Ceti's private theorem `TauCeti.ClassFieldTheory.exists_relBrInfl_eq_layerInv_eq`
(tag `main-2026-12-01`), with its proof unchanged, for replaying on its own. See `README.md`. -/

noncomputable section

open IntermediateField TauCeti TauCeti.ClassFieldTheory

namespace ReplayCheck

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

local notation "𝓤" f:max => unramifiedExtension K (SeparableClosure K) f

theorem original (f g : ℕ+) (hfg : (f : ℕ) ∣ g)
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
      AlgHom.ext fun _ => rfl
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
public theorem originalUse : True := by
  have := @original
  trivial

end ReplayCheck
