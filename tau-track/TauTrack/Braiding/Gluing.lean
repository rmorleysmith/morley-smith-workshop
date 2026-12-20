module

public import TauTrack.Braiding.LatticeTheta
public import TauTrack.Braiding.Condensation
import all Mathlib.Algebra.Module.Submodule.Defs
import all Mathlib.Algebra.Module.ZLattice.Basic
import all Mathlib.Analysis.InnerProductSpace.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.LinearAlgebra.FiniteDimensional.Defs
import all Mathlib.Topology.Order
import all TauCeti.Algebra.Module.ZLattice.Integral
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Even
import all TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Isotropic
import all TauTrack.Braiding.LatticeTheta
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.Echelon.Core
import Mathlib.Tactic.Echelon.Rat
import Mathlib.Tactic.Matrix.MulExpand
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Gluing an even lattice is condensing its braiding (S76)

Let `L ≤ M` be even full lattices in a Euclidean space. Then `M ≤ L^∨`, and the classes of `M`
form a subgroup `H = M/L` of the discriminant module `A_L` (`glueSubgroup`), isotropic because
`M` is even (`isIsotropic_glueSubgroup`). The classes of `M^∨` lie in `H^⊥`
(`mem_orthogonalComplement_glueSubgroup`), so each class of `M^∨` gives a point of `H^⊥/H`.

* `thetaCoset_eq_isotropicRes`: for `x ∈ M^∨`, the coset theta series `θ_{x+M}` is the
  condensation of the theta vector of `L` at the class of `x`: `θ_{x+M} = Σ_{h ∈ H} θ_{[x]+h}`.
  The coset `x + M` splits into the cosets `x + m + L`, `m ∈ M/L` (TauCeti's
  `hasSum_thetaCoset_add_out`).
* `thetaSeries_eq_sum_glueSubgroup`: `Θ_M = Σ_{h ∈ H} θ_h`.
* `isotropicRes_thetaVec_mk`: the same identity read through condensation: `θ_{x+M}` is the
  component of `R Θ_L` at the class of `x` in `H^⊥/H` (`condensedModule`).
* `isotropicRes_thetaVec_one_vadd`, `isotropicRes_thetaVec_S_smul`: the condensed theta vector
  `R Θ_L` transforms by the Weil operators of `H^⊥/H`, from the laws for `L` (`LatticeTheta`) and
  condensation (`Condensation`).

Not done here: transporting TauCeti's rational isometry `A_M ≅ H^⊥/H`
(`discriminantOrthogonalQuotientIsometry`) to `latticeModule hM`, which would identify `R Θ_L`
with the theta vector `Θ_M` of `LatticeTheta` component by component.

In anyon language: the lattice `M` glued from `L` along `H` is the theory obtained from that of
`L` by condensing the bosons `H`. Its characters are the orbit sums of those of `L`, and its
modular data is the condensed modular data.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauTrack.Braiding.WeilOwn
open TauCeti ZLattice Complex Module FiniteQuadraticModule
open scoped UpperHalfPlane RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L M : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- An integral lattice containing `L` lies in `L^∨`. -/
theorem le_dual_of_le (hM : IsIntegral M) (hLM : L ≤ M) : M ≤ dual L :=
  (isIntegral_iff_le_dual.mp hM).trans (dual_anti hLM)

/-- The class map `M → A_L`, for `M ≤ L^∨`. -/
noncomputable def glueHom (hL : IsEven L) (hMd : M ≤ dual L) : M →+ latticeModule hL :=
  (latticeEquiv hL).toAddMonoidHom.comp
    ((L.submoduleOf (dual L)).mkQ.toAddMonoidHom.comp (Submodule.inclusion hMd).toAddMonoidHom)

theorem glueHom_apply (hL : IsEven L) (hMd : M ≤ dual L) (m : M) :
    glueHom hL hMd m = latticeEquiv hL (Submodule.Quotient.mk (Submodule.inclusion hMd m)) := rfl

/-- **The glue subgroup** `H = M/L ≤ A_L`. -/
noncomputable def glueSubgroup (hL : IsEven L) (hMd : M ≤ dual L) :
    AddSubgroup (latticeModule hL) :=
  (glueHom hL hMd).range

/-- The pairing of `latticeModule` on classes of representatives is `e(⟪x, y⟫)`. -/
theorem expCircle_pairing_mk (hL : IsEven L) (x y : dual L) :
    expCircle ((latticeModule hL).toFiniteBilinearModule.pairing
      (latticeEquiv hL (Submodule.Quotient.mk x)) (latticeEquiv hL (Submodule.Quotient.mk y))) =
      cexp (2 * Real.pi * I * (⟪(x : E), (y : E)⟫ : ℝ)) := by
  rw [← discriminantPairingChar_eq, IsIntegral.discriminantPairingChar_mk_mk]

/-- The quadratic map of `latticeModule` on a class is `e(‖x‖²/2)`. -/
theorem expCircle_quadratic_mk (hL : IsEven L) (x : dual L) :
    expCircle ((latticeModule hL).quadratic (latticeEquiv hL (Submodule.Quotient.mk x))) =
      cexp (Real.pi * I * (‖(x : E)‖ ^ 2 : ℝ)) := by
  rw [← discriminantQuadraticChar_eq, IsEven.discriminantQuadraticChar_mk]

/-- **The glue subgroup of an even overlattice is isotropic.** -/
theorem isIsotropic_glueSubgroup (hL : IsEven L) (hM : IsEven M) (hMd : M ≤ dual L) :
    (latticeModule hL).IsIsotropic (glueSubgroup hL hMd) := by
  rintro _ ⟨m, rfl⟩
  rw [← expCircle_eq_one_iff, glueHom_apply, expCircle_quadratic_mk]
  obtain ⟨n, hn⟩ := hM m m.2
  rw [Submodule.coe_inclusion, hn,
    show (Real.pi : ℂ) * I * ((2 * n : ℝ) : ℂ) = n * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- **The classes of `M^∨` lie in `H^⊥`.** -/
theorem mem_orthogonalComplement_glueSubgroup (hL : IsEven L) (hMd : M ≤ dual L) (x : dual L)
    (hx : (x : E) ∈ dual M) :
    latticeEquiv hL (Submodule.Quotient.mk x) ∈
      (latticeModule hL).toFiniteBilinearModule.orthogonalComplement (glueSubgroup hL hMd) := by
  rw [FiniteBilinearModule.mem_orthogonalComplement_iff]
  rintro _ ⟨m, rfl⟩
  rw [← expCircle_eq_one_iff, glueHom_apply, expCircle_pairing_mk]
  obtain ⟨n, hn⟩ := mem_dual.mp hx m m.2
  rw [Submodule.coe_inclusion, hn,
    show 2 * (Real.pi : ℂ) * I * ((n : ℝ) : ℂ) = n * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- The map `M/L → H`, `y ↦ [y]`. -/
noncomputable def glueQuotMap (hL : IsEven L) (hMd : M ≤ dual L) :
    M ⧸ L.submoduleOf M → glueSubgroup hL hMd :=
  fun y ↦ ⟨glueHom hL hMd (Quotient.out y), ⟨_, rfl⟩⟩

/-- `glueHom` vanishes on `L`. -/
theorem glueHom_eq_zero_of_mem (hL : IsEven L) (hMd : M ≤ dual L) {m : M} (hm : (m : E) ∈ L) :
    glueHom hL hMd m = 0 := by
  rw [glueHom_apply, AddEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  exact hm

/-- `M/L ≅ H`. -/
theorem glueQuotMap_bijective (hL : IsEven L) (hMd : M ≤ dual L) :
    Function.Bijective (glueQuotMap hL hMd) := by
  constructor
  · intro y₁ y₂ h
    have h' := congrArg Subtype.val h
    simp only [glueQuotMap, glueHom_apply, EmbeddingLike.apply_eq_iff_eq,
      Submodule.Quotient.eq] at h'
    rw [← Quotient.out_eq y₁, ← Quotient.out_eq y₂]
    exact (Submodule.Quotient.eq _).mpr h'
  · rintro ⟨_, ⟨m, rfl⟩⟩
    refine ⟨Submodule.Quotient.mk m, Subtype.ext ?_⟩
    have hsub : (Quotient.out (Submodule.Quotient.mk m : M ⧸ L.submoduleOf M) : M) - m ∈
        L.submoduleOf M :=
      (Submodule.Quotient.eq _).mp (Quotient.out_eq _)
    show glueHom hL hMd _ = glueHom hL hMd m
    rw [← sub_eq_zero, ← map_sub]
    exact glueHom_eq_zero_of_mem hL hMd hsub

/-- **The coset theta series of the overlattice split over the glue subgroup**:
`θ_{x+M} = Σ_{h ∈ H} θ_{[x]+h}` for `x ∈ L^∨`. -/
theorem thetaCoset_eq_sum_glueSubgroup (hL : IsEven L) (hM : IsEven M) (hLM : L ≤ M)
    [Fintype (glueSubgroup hL (le_dual_of_le hM.isIntegral hLM))] (x : dual L) (τ : ℍ) :
    thetaCoset M x τ = ∑ h : glueSubgroup hL (le_dual_of_le hM.isIntegral hLM),
      thetaVec hL τ (latticeEquiv hL (Submodule.Quotient.mk x) + h) := by
  have hMd : M ≤ dual L := le_dual_of_le hM.isIntegral hLM
  have : DiscreteTopology M :=
    DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hMd)
      (continuous_inclusion hMd) (Submodule.inclusion_injective hMd)
  have hbij := glueQuotMap_bijective hL hMd
  have : Finite (M ⧸ L.submoduleOf M) := Finite.of_injective _ hbij.injective
  have : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
  rw [← (hasSum_thetaCoset_add_out M hLM (x : E) τ).tsum_eq, tsum_fintype]
  refine Fintype.sum_bijective _ hbij (fun y ↦ thetaCoset L ((x : E) + (Quotient.out y : M)) τ)
    (fun h ↦ thetaVec hL τ (latticeEquiv hL (Submodule.Quotient.mk x) + h)) fun y ↦ ?_
  show _ = thetaVec hL τ (latticeEquiv hL (Submodule.Quotient.mk x) +
    glueHom hL hMd (Quotient.out y))
  rw [glueHom_apply, ← map_add, thetaVec, AddEquiv.symm_apply_apply,
    ← Submodule.Quotient.mk_add, thetaCosetClass_mk]
  rfl

/-- **The theta series of the overlattice**: `Θ_M = Σ_{h ∈ H} θ_h`. -/
theorem thetaSeries_eq_sum_glueSubgroup (hL : IsEven L) (hM : IsEven M) (hLM : L ≤ M)
    [Fintype (glueSubgroup hL (le_dual_of_le hM.isIntegral hLM))] (τ : ℍ) :
    thetaSeries M τ =
      ∑ h : glueSubgroup hL (le_dual_of_le hM.isIntegral hLM), thetaVec hL τ h := by
  rw [← thetaCoset_zero, ← (show ((0 : dual L) : E) = 0 from rfl),
    thetaCoset_eq_sum_glueSubgroup hL hM hLM]
  simp

section Condensed

variable (hL : IsEven L) (hM : IsEven M) (hLM : L ≤ M)

/-- The glue subgroup `M/L` of an even overlattice. -/
noncomputable abbrev glueOf : AddSubgroup (latticeModule hL) :=
  glueSubgroup hL (le_dual_of_le hM.isIntegral hLM)

theorem isIsotropic_glueOf : (latticeModule hL).IsIsotropic (glueOf hL hM hLM) :=
  isIsotropic_glueSubgroup hL hM _

/-- The condensed module `H^⊥/H`, `H = M/L`. It is the discriminant module of `M`: TauCeti proves
`A_M ≅ H^⊥/H` for rational lattices (`discriminantOrthogonalQuotientIsometry`). That isometry is
not transported to `latticeModule hM` here. -/
noncomputable abbrev condensedModule : FiniteQuadraticModule :=
  (latticeModule hL).orthogonalQuotient (glueOf hL hM hLM) (isIsotropic_glueOf hL hM hLM)

variable [Fintype (latticeModule hL)] [Fintype (glueOf hL hM hLM)]

omit [Fintype (latticeModule hL)] in
/-- **The overlattice's coset theta series are the condensed theta vector of `L`**: for
`x ∈ L^∨ ∩ M^∨`, `θ_{x+M} = (R Θ_L)([x])`, `R` the condensation along `H = M/L`. -/
theorem isotropicRes_thetaVec_mk (x : dual L) (hx : (x : E) ∈ dual M) (τ : ℍ) :
    isotropicRes (latticeModule hL) (isIsotropic_glueOf hL hM hLM) (thetaVec hL τ)
      ((latticeModule hL).orthogonalQuotientMk (glueOf hL hM hLM) (isIsotropic_glueOf hL hM hLM)
        ⟨latticeEquiv hL (Submodule.Quotient.mk x),
          mem_orthogonalComplement_glueSubgroup hL (le_dual_of_le hM.isIntegral hLM) x hx⟩) =
      thetaCoset M x τ := by
  rw [isotropicRes_orthogonalQuotientMk_eq_sum, thetaCoset_eq_sum_glueSubgroup hL hM hLM]

omit [Fintype (latticeModule hL)] in
/-- **The `T`-law of the condensed theta vector** is the Weil `T` of `H^⊥/H`. -/
theorem isotropicRes_thetaVec_one_vadd (τ : ℍ) :
    isotropicRes (latticeModule hL) (isIsotropic_glueOf hL hM hLM)
        (thetaVec hL ((1 : ℝ) +ᵥ τ)) =
      weilT (condensedModule hL hM hLM)
        (isotropicRes (latticeModule hL) (isIsotropic_glueOf hL hM hLM) (thetaVec hL τ)) := by
  rw [thetaVec_one_vadd, ← LinearMap.comp_apply, isotropicRes_comp_weilT, LinearMap.comp_apply]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The `S`-law of the condensed theta vector** is the Weil `S` of `H^⊥/H`:
`R Θ_L(−1/τ) = (−i)^k τ^k · S_{H^⊥/H} R Θ_L(τ)` for `dim E = 2k`. -/
theorem isotropicRes_thetaVec_S_smul [Fintype (DiscriminantGroup L)] {k : ℕ}
    (hk : finrank ℝ E = 2 * k) (τ : ℍ) :
    isotropicRes (latticeModule hL) (isIsotropic_glueOf hL hM hLM)
        (thetaVec hL (ModularGroup.S • τ)) =
      ((-I) ^ k * (τ : ℂ) ^ k) •
        weilS (condensedModule hL hM hLM)
          (isotropicRes (latticeModule hL) (isIsotropic_glueOf hL hM hLM)
            (thetaVec hL τ)) := by
  rw [thetaVec_S_smul hL hk, map_smul, ← LinearMap.comp_apply,
    isotropicRes_comp_weilS _ (isNondegenerate_latticeModule hL), LinearMap.comp_apply]

end Condensed

end TauTrack.Braiding
