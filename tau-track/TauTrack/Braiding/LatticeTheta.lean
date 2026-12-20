module

public import TauTrack.Braiding.Weil
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.DiscriminantGroup
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Milgram
import all Mathlib.Basic.FunLike.Basic
import all TauCeti.Algebra.Module.ZLattice.DiscriminantCharacter
import all TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.RootSystem.Hom
import all Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import all Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import all Mathlib.CategoryTheory.Limits.Shapes.Terminal
import all Mathlib.LinearAlgebra.RootSystem.Defs
import all Mathlib.Tactic.Monotonicity.Attr
import all TauCeti.Algebra.Module.ZLattice.Determinant
import all TauCeti.Algebra.Module.ZLattice.Dual
import all TauCeti.Algebra.Module.ZLattice.RationalModel
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
import all TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.DiscriminantGroup
import all TauTrack.Braiding.Quadratic
import all TauTrack.Braiding.Weil

/-!
# The theta series of an even lattice carry the Weil representation of its braiding (S76)

Let `L` be an even full lattice in a Euclidean space `E` of dimension `2k`, with discriminant
group `A_L = L^∨ ⧸ L`. TauCeti identifies `A_L` with the discriminant group of the rational model
of `L` (`ZLattice.ratModelDiscriminantGroupEquiv`), and defines the phases `e(q_L)`, `e(b_L)` of
its theta transformation laws through that identification. Here the rational model's
discriminant quadratic module is taken as the finite quadratic module of `L`
(`latticeModule`, with `latticeEquiv : A_L ≃+ latticeModule hL`). Then:

* TauCeti's characters are `e` of its quadratic map and pairing
  (`discriminantQuadraticChar_eq`, `discriminantPairingChar_eq`);
* the **theta vector** `Θ_L(τ) = (θ_a(τ))_a` (`thetaVec`) satisfies
  `Θ_L(τ + 1) = T Θ_L(τ)` and `Θ_L(−1/τ) = (−i)^k τ^k · S Θ_L(τ)` with the Weil operators `T`, `S`
  of `latticeModule hL` (`thetaVec_one_vadd`, `thetaVec_S_smul`). The `S`-law comes from
  TauCeti's vector-valued inversion law (`ZLattice.IsIntegral.thetaCoset_S_smul`), the
  covolume `√|A_L|`, and `θ_{−a} = θ_a`;
* so for any braiding (or abelian cocycle) whose twist is `e(q_L)`, its modular data acts on the
  theta vector (`thetaVec_modularT`, `thetaVec_modularS`), and `(ST)³ = i^k · C`
  (`latticeModule_modular`, from TauCeti's analytic Milgram formula
  `ZLattice.IsEven.sum_discriminantQuadraticChar`): the anomaly is `e(2k/8)`, the central
  charge `2k` of the lattice.

The theta series of `L` is the `0`-component (`thetaVec_zero`), so every `ZLattice.thetaSeries`
of an even lattice in the corpus is a component of a vector transforming by a Weil representation.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauTrack.Braiding.WeilOwn
open TauCeti ZLattice Complex Module
open scoped UpperHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The finite quadratic module of an even lattice in Euclidean space**: the discriminant
quadratic module of its rational model. -/
noncomputable abbrev latticeModule (hL : IsEven L) : FiniteQuadraticModule :=
  (ratModel hL.isIntegral).discriminantQuadraticModule ((isEven_ratModel_iff hL.isIntegral).mpr hL)

/-- The identification of `A_L = L^∨ ⧸ L` with the carrier of `latticeModule`. -/
noncomputable def latticeEquiv (hL : IsEven L) : DiscriminantGroup L ≃+ latticeModule hL :=
  (ratModelDiscriminantGroupEquiv hL.isIntegral).toAddEquiv

theorem isNondegenerate_latticeModule (hL : IsEven L) : (latticeModule hL).IsNondegenerate :=
  IntegralLattice.isNondegenerate_discriminantQuadraticModule _ _

/-- TauCeti's quadratic phase is `e` of the quadratic map of `latticeModule`. -/
theorem discriminantQuadraticChar_eq (hL : IsEven L) (γ : DiscriminantGroup L) :
    hL.discriminantQuadraticChar γ =
      expCircle ((latticeModule hL).quadratic (latticeEquiv hL γ)) := by rfl

/-- TauCeti's pairing phase is `e` of the pairing of `latticeModule`. -/
theorem discriminantPairingChar_eq (hL : IsEven L) (γ δ : DiscriminantGroup L) :
    hL.isIntegral.discriminantPairingChar γ δ =
      expCircle ((latticeModule hL).toFiniteBilinearModule.pairing (latticeEquiv hL γ)
        (latticeEquiv hL δ)) := by rfl

theorem natCard_latticeModule (hL : IsEven L) :
    Nat.card (latticeModule hL) = Nat.card (DiscriminantGroup L) :=
  (Nat.card_congr (latticeEquiv hL).toEquiv).symm

/-- **The theta vector** `Θ_L(τ) = (θ_a(τ))_{a ∈ A_L}` of coset theta series. -/
noncomputable def thetaVec (hL : IsEven L) (τ : ℍ) : latticeModule hL → ℂ :=
  fun a ↦ thetaCosetClass L ((latticeEquiv hL).symm a) τ

/-- The theta series of `L` is the `0`-component of the theta vector. -/
theorem thetaVec_zero (hL : IsEven L) (τ : ℍ) : thetaVec hL τ 0 = thetaSeries L τ := by
  rw [thetaVec, map_zero, thetaCosetClass_zero]

/-- The theta vector is even: `θ_{−a} = θ_a`. -/
theorem thetaVec_neg (hL : IsEven L) (τ : ℍ) (a : latticeModule hL) :
    thetaVec hL τ (-a) = thetaVec hL τ a := by
  rw [thetaVec, thetaVec, map_neg, thetaCosetClass_neg]

/-- **The `T`-law of the theta vector is the Weil `T`**: `Θ_L(τ + 1) = T Θ_L(τ)`. -/
theorem thetaVec_one_vadd (hL : IsEven L) (τ : ℍ) :
    thetaVec hL ((1 : ℝ) +ᵥ τ) = weilT (latticeModule hL) (thetaVec hL τ) := by
  funext a
  rw [thetaVec, hL.thetaCosetClass_one_vadd, WeilOwn.weilT_apply,
    discriminantQuadraticChar_eq, AddEquiv.apply_symm_apply]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- **The `S`-law of the theta vector is the Weil `S`**: `Θ_L(−1/τ) = (−i)^k τ^k · S Θ_L(τ)` for
`dim E = 2k`. -/
theorem thetaVec_S_smul (hL : IsEven L) [Fintype (DiscriminantGroup L)] {k : ℕ}
    (hk : finrank ℝ E = 2 * k) (τ : ℍ) :
    thetaVec hL (ModularGroup.S • τ) =
      ((-I) ^ k * (τ : ℂ) ^ k) • weilS (latticeModule hL) (thetaVec hL τ) := by
  classical
  have : Fintype (latticeModule hL) := Fintype.ofEquiv _ (latticeEquiv hL).toEquiv
  funext a
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((latticeEquiv hL).symm a)
  rw [thetaVec, ← hx, thetaCosetClass_mk, hL.isIntegral.thetaCoset_S_smul hk,
    hL.isIntegral.covolume_eq_sqrt_card_discriminantGroup, Pi.smul_apply,
    WeilOwn.weilS_def, LinearMap.smul_apply, Pi.smul_apply,
    WeilOwn.weilFourier_apply_eq_sum, smul_eq_mul, smul_eq_mul,
    natCard_latticeModule, show ∀ c P S : ℂ, c * P * S = P * (c * S) from fun _ _ _ ↦ by ring]
  congr 2
  refine Fintype.sum_equiv ((latticeEquiv hL).toEquiv.trans (Equiv.neg _)) _ _ fun δ ↦ ?_
  simp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Equiv.neg_apply]
  rw [thetaVec_neg, thetaVec, AddEquiv.symm_apply_apply, discriminantPairingChar_eq, hx,
    AddEquiv.apply_symm_apply, FiniteBilinearModule.pairing_neg_right, neg_neg]

section ModularData

variable (hL : IsEven L) [Fintype (latticeModule hL)] [DecidableEq (latticeModule hL)]
  {q : QuadForm (Multiplicative (latticeModule hL)) ℂ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The theta vector under `T` is the T-matrix of any braiding with twist `e(q_L)`.** -/
theorem thetaVec_modularT
    (hq : ∀ a, (q (Multiplicative.ofAdd a) : ℂ) = expCircle ((latticeModule hL).quadratic a))
    (τ : ℍ) : thetaVec hL ((1 : ℝ) +ᵥ τ) = (modularT q).mulVec (thetaVec hL τ) := by
  rw [thetaVec_one_vadd, ← toLinAlgEquiv'_modularT hq, Matrix.toLinAlgEquiv'_apply]

/-- **The theta vector under `S` is the S-matrix of any braiding with twist `e(q_L)`**:
`Θ_L(−1/τ) = (−i)^k τ^k · S Θ_L(τ)`. -/
theorem thetaVec_modularS [Fintype (DiscriminantGroup L)] {k : ℕ} (hk : finrank ℝ E = 2 * k)
    (hq : ∀ a, (q (Multiplicative.ofAdd a) : ℂ) = expCircle ((latticeModule hL).quadratic a))
    (τ : ℍ) :
    thetaVec hL (ModularGroup.S • τ) =
      ((-I) ^ k * (τ : ℂ) ^ k) • (modularS q).mulVec (thetaVec hL τ) := by
  rw [thetaVec_S_smul hL hk, ← toLinAlgEquiv'_modularS hq, Matrix.toLinAlgEquiv'_apply]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The anomaly of an even lattice's modular data is `i^k = e(2k/8)`**: for a braiding with
twist `e(q_L)`, `S² = C` and `(ST)³ = i^k · C`, by TauCeti's analytic Milgram formula
(`ZLattice.IsEven.sum_discriminantQuadraticChar`). -/
theorem latticeModule_modular [Fintype (DiscriminantGroup L)] {k : ℕ} (hk : finrank ℝ E = 2 * k)
    (hq : ∀ a, (q (Multiplicative.ofAdd a) : ℂ) = expCircle ((latticeModule hL).quadratic a)) :
    modularS q * modularS q = chargeConjMatrix (latticeModule hL) ∧
      (modularS q * modularT q) ^ 3 = I ^ k • chargeConjMatrix (latticeModule hL) := by
  have hA := isNondegenerate_latticeModule hL
  refine ⟨modularS_mul_self hA hq, ?_⟩
  rw [modularS_mul_modularT_pow_three hA hq]
  congr 1
  have hsum : ∑ a : latticeModule hL, (q (Multiplicative.ofAdd a) : ℂ) =
      ∑ γ : DiscriminantGroup L, hL.discriminantQuadraticChar γ := by
    refine Fintype.sum_equiv (latticeEquiv hL).toEquiv.symm
      (fun a ↦ (q (Multiplicative.ofAdd a) : ℂ)) (fun γ ↦ hL.discriminantQuadraticChar γ)
      fun a ↦ ?_
    rw [hq, discriminantQuadraticChar_eq]
    simp
  have h0 : (√(Nat.card (DiscriminantGroup L) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.card_pos
  rw [hsum, hL.sum_discriminantQuadraticChar hk, natCard_latticeModule]
  field_simp

end ModularData

end TauTrack.Braiding
