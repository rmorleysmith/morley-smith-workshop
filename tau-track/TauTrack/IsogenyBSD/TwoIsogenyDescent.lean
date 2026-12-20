/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.IsogenyBSD.Transfer
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.KummerComparison
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.TwoDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Real
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Algebra.Group.Invertible.Basic
import all Mathlib.Algebra.Group.Invertible.Defs
import all Mathlib.Algebra.Group.Monoid
import all Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import all Mathlib.Algebra.Group.TypeTags.Basic
import all Mathlib.Algebra.Group.Units.Defs
import all Mathlib.Algebra.Group.Units.Hom
import all Mathlib.Algebra.GroupWithZero.Units.Basic
import all Mathlib.Algebra.Squarefree.Basic
import all Mathlib.Computability.TuringMachine.Config
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Fintype.EquivFin
import all Mathlib.GroupTheory.QuotientGroup.Basic
import all Mathlib.ModelTheory.Syntax
import all Mathlib.SetTheory.Cardinal.Finite
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Tactic.ITauto
import all Mathlib.Tactic.TermCongr
import all TauCeti.Algebra.Category.ModuleCat.Topology.RestrictScalars
import all TauCeti.Algebra.Group.PowerClassGroup.Basic
import all TauCeti.Algebra.GroupAction.TypeTags
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Ratio
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Map
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.TwoDescent
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FunctionField
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Coordinates
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Equation
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import all TauCeti.CategoryTheory.Exact.Equivalence
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.FieldTheory.GaloisCohomology.MuTwo.Basic
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.NumberField.Global.Places.Completion
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Basic
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ZHat.Component
import all TauCeti.Topology.PathComponent
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import all TauTrack.Szpiro.SelmerDual11
import Aesop.Search.Queue
import TauCeti.Algebra.Group.Even
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Cover
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Data.Fintype.BigOperators
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Cyclic.SecondCohomology
import TauCeti.RingTheory.PicardGroup.Quotient
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.SetTheory.Cardinal.Finite

/-!
# General 2-isogeny descent over `ℚ`

This module develops general, reusable machinery for descent via 2-isogeny on elliptic curves
over `ℚ` with a rational 2-torsion point:

1. **Short 2-torsion model `E_{a,b} : y² = x(x² + ax + b)` & variable-change transport**:
   * `twoTorsionCurve`, `twoTorsionCurveQ`, `Δ_twoTorsionCurve`, `isElliptic_twoTorsionCurveQ`,
     `T0`, `two_nsmul_T0`, `T0_ne_zero`.
   * `toTwoTorsionVarChange`: moves any rational Weierstrass curve `W` with a rational 2-torsion
     point `(x₀, y₀)` to the short form `y² = x(x² + a₂' x + a₄')`.
   * `selmerGroupEquivOfVariableChange` and `card_selmerGroup_congr_of_variableChange`: transport
     `Nat.card (φ.selmerGroup τ)` across variable-change isomorphisms on source and target.

2. **General Vélu 2-isogeny `twoIsogeny` & real Kummer ratios**:
   * `Φ2`, `twoIsogenyVeluCurve`, `veluCurve_Φ2`, `twoIsogenyTarget`, `twoIsogeny`,
     `degree_twoIsogeny`, `pullbackDifferential_twoIsogeny`.
   * General 2-isogeny real Kummer ratio theorems (`natCard_ker_eq_two_of_degree_eq_two`,
     `index_range_mul_index_range_dual_real_eq_two`, `range_pointMapHom_real_eq_top_of_Δ_neg`,
     `realKummerRatio_deg_two_of_surj_real`, `realKummerRatio_deg_two_of_not_surj_real`,
     `xCoord_pointMap_twoIsogeny_real_nonneg`).

3. **General 2-isogeny Kummer cohomology isomorphism**:
   * `degTwoKummerEquiv`, `twoIsogenyKummerEquiv`, `twoIsogenyKummerEquivQ`:
     `H¹(G_L, E'[φ̂]) ≃+ Additive (Lˣ ⧸ (Lˣ)²)` with explicit point formula `P ↦ twoDescentUnit P`
     and naturality under restriction `kerRes`.

4. **Homogeneous-space quartic characterization**:
   * `mem_range_twoDescentUnit_iff_exists_quartic`:
     `[d] ∈ range(twoDescentUnit) ↔ ∃ M e N, (M ≠ 0 ∨ e ≠ 0) ∧ N² = d M⁴ + a M² e² + (b/d) e⁴`.
   * `mem_selmerGroup_twoIsogeny_iff`: Selmer membership iff local quartic solubility at every
     place `v` of `ℚ`.

5. **Valuation theorem `d ∣ b`, Selmer cardinality bound, and reusable local obstructions**:
   * `even_padicVal_twoDescentUnit_of_not_dvd`, `squarefreeRep`,
     `dvd_b_of_mem_selmerGroup_twoIsogeny`, `card_selmerGroup_twoIsogeny_le`.
   * `not_exists_quartic_real_of_neg_of_disc_neg`, `not_exists_quartic_real_of_neg_of_a_le_zero`,
     `not_exists_quartic_padic2_of_v2_one_and_a_mod_four`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain ValuativeRel
open TauCeti TauCeti.Isogeny TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.Szpiro.Places
open scoped NumberField WithZero

namespace TauTrack.IsogenyBSD

/-! ### 1. Short 2-torsion model `E_{a,b} : y² = x(x² + ax + b)` & variable-change transport -/

section ShortTwoTorsionModel

/-- The integral Weierstrass curve `E_{a,b} : y² = x³ + a x² + b x = x(x² + ax + b)`. -/
abbrev twoTorsionCurve (a b : ℤ) : WeierstrassCurve ℤ := ⟨0, a, 0, b, 0⟩

/-- The rational Weierstrass curve `E_{a,b} / ℚ : y² = x(x² + ax + b)`. -/
noncomputable abbrev twoTorsionCurveQ (a b : ℤ) : WeierstrassCurve ℚ :=
  (twoTorsionCurve a b).baseChange ℚ

/-- The discriminant of `twoTorsionCurve a b` is `16 b² (a² - 4b)`. -/
theorem Δ_twoTorsionCurve (a b : ℤ) :
    (twoTorsionCurve a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The discriminant of `twoTorsionCurveQ a b` over `ℚ` is `16 b² (a² - 4b)`. -/
theorem Δ_twoTorsionCurveQ (a b : ℤ) :
    (twoTorsionCurveQ a b).Δ = 16 * (b : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 4 * (b : ℚ)) := by
  rw [show (twoTorsionCurveQ a b).Δ = ((twoTorsionCurve a b).map (algebraMap ℤ ℚ)).Δ from rfl,
    map_Δ, Δ_twoTorsionCurve, eq_intCast]
  push_cast
  ring

/-- `twoTorsionCurveQ a b` is elliptic whenever `b ≠ 0` and `a² - 4b ≠ 0`. -/
theorem isElliptic_twoTorsionCurveQ {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (twoTorsionCurveQ a b).IsElliptic := by
  rw [isElliptic_iff, Δ_twoTorsionCurveQ, isUnit_iff_ne_zero]
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hdQ : (a : ℚ) ^ 2 - 4 * (b : ℚ) ≠ 0 := by exact_mod_cast hd
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hbQ)) hdQ

/-- The affine equation of `(twoTorsionCurveQ a b).baseChange L` over any `ℚ`-algebra `L`. -/
theorem equation_twoTorsionCurveQ_baseChange_iff {L : Type*} [CommRing L] [Algebra ℚ L]
    (a b : ℤ) (x y : L) :
    ((twoTorsionCurveQ a b).baseChange L).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + (a : L) * x ^ 2 + (b : L) * x := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_zero, eq_intCast, map_intCast, zero_mul, add_zero]

/-- The affine equation of `twoTorsionCurveQ a b` over `ℚ`. -/
theorem equation_twoTorsionCurveQ_iff (a b : ℤ) (x y : ℚ) :
    (twoTorsionCurveQ a b).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x := by
  simpa [WeierstrassCurve.baseChange] using
    equation_twoTorsionCurveQ_baseChange_iff (L := ℚ) a b x y

/-- `(0, 0)` is nonsingular on `(twoTorsionCurveQ a b).baseChange L` whenever `(b : L) ≠ 0`. -/
theorem nonsingular_zero_twoTorsionCurveQ_baseChange {L : Type*} [CommRing L] [Algebra ℚ L]
    (a b : ℤ) (hb : (b : L) ≠ 0) :
    ((twoTorsionCurveQ a b).baseChange L).toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_iff, equation_twoTorsionCurveQ_baseChange_iff]
  refine ⟨by ring, Or.inl ?_⟩
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, eq_intCast, map_intCast,
    mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
  exact hb.symm

/-- `ψ₂(0, 0) = 0` on `(twoTorsionCurveQ a b).baseChange L`. -/
theorem evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange {L : Type*} [CommRing L]
    [Algebra ℚ L] (a b : ℤ) :
    ((twoTorsionCurveQ a b).baseChange L).toAffine.polynomialY.evalEval 0 0 = 0 := by
  simp [Affine.evalEval_polynomialY, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- `-W_X(0, 0) = b` on `(twoTorsionCurveQ a b).baseChange L`. -/
theorem neg_evalEval_polynomialX_zero_twoTorsionCurveQ_baseChange {L : Type*} [CommRing L]
    [Algebra ℚ L] (a b : ℤ) :
    -((twoTorsionCurveQ a b).baseChange L).toAffine.polynomialX.evalEval 0 0 = (b : L) := by
  simp [Affine.evalEval_polynomialX, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- `(0, 0)` is nonsingular on `twoTorsionCurveQ a b` when `b ≠ 0`. -/
theorem nonsingular_T0 (a b : ℤ) (hb : b ≠ 0) :
    (twoTorsionCurveQ a b).toAffine.Nonsingular 0 0 := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  simpa [WeierstrassCurve.baseChange] using
    nonsingular_zero_twoTorsionCurveQ_baseChange (L := ℚ) a b hbQ

/-- The canonical rational 2-torsion point `T0 = (0, 0)` on `twoTorsionCurveQ a b`. -/
noncomputable def T0 (a b : ℤ) (hb : b ≠ 0) : (twoTorsionCurveQ a b).toAffine.Point :=
  .some 0 0 (nonsingular_T0 a b hb)

/-- `T0 = (0, 0)` is nonzero. -/
theorem T0_ne_zero (a b : ℤ) (hb : b ≠ 0) : T0 a b hb ≠ 0 :=
  Affine.Point.some_ne_zero _

/-- `2 • T0 = 0`: `T0 = (0, 0)` is a 2-torsion point. -/
theorem two_nsmul_T0 (a b : ℤ) (hb : b ≠ 0) : 2 • T0 a b hb = 0 := by
  rw [two_nsmul, T0, Affine.Point.some_add_self_eq_zero_iff]
  simp [Affine.evalEval_polynomialY, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- `T0 = (0, 0)` has exact additive order `2`. -/
theorem addOrderOf_T0 (a b : ℤ) (hb : b ≠ 0) : addOrderOf (T0 a b hb) = 2 :=
  addOrderOf_eq_prime (two_nsmul_T0 a b hb) (T0_ne_zero a b hb)

/-! #### Variable change moving any curve with a rational 2-torsion point to `y² = x(x² + ax + b)` -/

/-- The variable change `⟨u, x₀, -W.a₁ / 2, y₀⟩` moving a curve `W / ℚ` with a rational 2-torsion
point `(x₀, y₀)` to the short 2-torsion form `y² = x(x² + a₂' x + a₄')`. -/
def toTwoTorsionVarChange (W : WeierstrassCurve ℚ) (u : ℚˣ) (x₀ y₀ : ℚ) : VariableChange ℚ :=
  ⟨u, x₀, -W.a₁ / 2, y₀⟩

theorem toTwoTorsionVarChange_a₁ (W : WeierstrassCurve ℚ) (u : ℚˣ) (x₀ y₀ : ℚ) :
    (toTwoTorsionVarChange W u x₀ y₀ • W).a₁ = 0 := by
  simp only [toTwoTorsionVarChange, variableChange_a₁]
  ring

theorem toTwoTorsionVarChange_a₂ (W : WeierstrassCurve ℚ) (u : ℚˣ) (x₀ y₀ : ℚ) :
    (toTwoTorsionVarChange W u x₀ y₀ • W).a₂ = (3 * x₀ + W.b₂ / 4) / (u : ℚ) ^ 2 := by
  simp only [toTwoTorsionVarChange, variableChange_a₂, WeierstrassCurve.b₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem toTwoTorsionVarChange_a₃ (W : WeierstrassCurve ℚ) (u : ℚˣ) {x₀ y₀ : ℚ}
    (h2 : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0) :
    (toTwoTorsionVarChange W u x₀ y₀ • W).a₃ = 0 := by
  simp only [toTwoTorsionVarChange, variableChange_a₃, Units.val_inv_eq_inv_val]
  linear_combination (u : ℚ)⁻¹ ^ 3 * h2

theorem toTwoTorsionVarChange_a₄ (W : WeierstrassCurve ℚ) (u : ℚˣ) (x₀ y₀ : ℚ) :
    (toTwoTorsionVarChange W u x₀ y₀ • W).a₄ =
      (3 * x₀ ^ 2 + W.b₂ * x₀ / 2 + W.b₄ / 2) / (u : ℚ) ^ 4 := by
  simp only [toTwoTorsionVarChange, variableChange_a₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem toTwoTorsionVarChange_a₆ (W : WeierstrassCurve ℚ) (u : ℚˣ) {x₀ y₀ : ℚ}
    (heq : W.toAffine.Equation x₀ y₀) :
    (toTwoTorsionVarChange W u x₀ y₀ • W).a₆ = 0 := by
  rw [Affine.equation_iff] at heq
  simp only [toTwoTorsionVarChange, variableChange_a₆, Units.val_inv_eq_inv_val]
  linear_combination -(u : ℚ)⁻¹ ^ 6 * heq

/-- If `u` clears the denominators of `a₂'` and `a₄'` to integers `a` and `b`, then
`toTwoTorsionVarChange W u x₀ y₀ • W = twoTorsionCurveQ a b`. -/
theorem toTwoTorsionVarChange_smul_eq (W : WeierstrassCurve ℚ) (u : ℚˣ) {x₀ y₀ : ℚ}
    (heq : W.toAffine.Equation x₀ y₀) (h2 : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0)
    {a b : ℤ} (ha : (3 * x₀ + W.b₂ / 4) / (u : ℚ) ^ 2 = (a : ℚ))
    (hb : (3 * x₀ ^ 2 + W.b₂ * x₀ / 2 + W.b₄ / 2) / (u : ℚ) ^ 4 = (b : ℚ)) :
    toTwoTorsionVarChange W u x₀ y₀ • W = twoTorsionCurveQ a b := by
  ext
  · rw [toTwoTorsionVarChange_a₁]; simp [WeierstrassCurve.baseChange]
  · rw [toTwoTorsionVarChange_a₂, ha]; simp [WeierstrassCurve.baseChange]
  · rw [toTwoTorsionVarChange_a₃ W u h2]; simp [WeierstrassCurve.baseChange]
  · rw [toTwoTorsionVarChange_a₄, hb]; simp [WeierstrassCurve.baseChange]
  · rw [toTwoTorsionVarChange_a₆ W u heq]; simp [WeierstrassCurve.baseChange]

/-! #### Transporting isogeny Selmer groups across variable changes -/

section SelmerTransport

variable {K : Type*} [Field K]
  {W₁ W₂ W₁' W₂' : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [W₁'.IsElliptic] [W₂'.IsElliptic]
  {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

theorem variableChangeIsogeny_comp_inv {A B : WeierstrassCurve.Affine K}
    (C : VariableChange K) (h : C • A = B) (h' : C⁻¹ • B = A) :
    (variableChangeIsogeny C h).comp (variableChangeIsogeny C⁻¹ h') = Isogeny.id B := by
  rw [variableChangeIsogeny_comp C⁻¹ C h' h]
  convert variableChangeIsogeny_one (one_smul _ B) using 2
  exact mul_inv_cancel C

/-- **Isomorphism of isogeny Selmer groups under variable changes on source and target**:
if `C₁ • W₁ = W₁'`, `C₂ • W₂ = W₂'`, and `ψ ∘ C₁ = C₂ ∘ φ`, then `φ.selmerGroup τ ≃+ ψ.selmerGroup τ`. -/
@[no_expose] noncomputable def selmerGroupEquivOfVariableChange
    (φ : Isogeny W₁.toAffine W₂.toAffine) (ψ : Isogeny W₁'.toAffine W₂'.toAffine)
    (C₁ C₂ : VariableChange K) (h₁ : C₁ • W₁.toAffine = W₁'.toAffine)
    (h₂ : C₂ • W₂.toAffine = W₂'.toAffine)
    (hcomm : ψ.comp (variableChangeIsogeny C₁ h₁) = (variableChangeIsogeny C₂ h₂).comp φ)
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i)) :
    φ.selmerGroup τ ≃+ ψ.selmerGroup τ := by
  have h₁' : C₁⁻¹ • W₁'.toAffine = W₁.toAffine := by rw [← h₁, inv_smul_smul]
  have h₂' : C₂⁻¹ • W₂'.toAffine = W₂.toAffine := by rw [← h₂, inv_smul_smul]
  let e₁ := variableChangeIsogeny C₁ h₁
  let e₁Inv := variableChangeIsogeny C₁⁻¹ h₁'
  let e₂ := variableChangeIsogeny C₂ h₂
  let e₂Inv := variableChangeIsogeny C₂⁻¹ h₂'
  have he₁_left : e₁Inv.comp e₁ = Isogeny.id W₁.toAffine :=
    variableChangeIsogeny_inv_comp C₁ h₁ h₁'
  have he₁_right : e₁.comp e₁Inv = Isogeny.id W₁'.toAffine :=
    variableChangeIsogeny_comp_inv C₁ h₁ h₁'
  have he₂_left : e₂Inv.comp e₂ = Isogeny.id W₂.toAffine :=
    variableChangeIsogeny_inv_comp C₂ h₂ h₂'
  have hcomm_inv : φ.comp e₁Inv = e₂Inv.comp ψ := by
    have h1 := congrArg (fun χ ↦ (e₂Inv.comp χ).comp e₁Inv) hcomm
    rw [Isogeny.comp_assoc, Isogeny.comp_assoc, he₁_right, Isogeny.comp_id] at h1
    rw [← Isogeny.comp_assoc e₂Inv e₂, he₂_left, Isogeny.id_comp] at h1
    exact h1.symm
  -- Equivariant equivalence `KerCoeff φ ≃+ KerCoeff ψ`
  let kerFwd : (Hom.ofIsogeny φ).KerCoeff →+ (Hom.ofIsogeny ψ).KerCoeff :=
    { toFun := fun P ↦ ⟨(Hom.ofIsogeny e₁).pointCoeffMap P.1, by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, ← DistribMulActionHom.comp_apply,
          ← Hom.pointCoeffMap_comp, Hom.ofIsogeny_comp_ofIsogeny, hcomm,
          ← Hom.ofIsogeny_comp_ofIsogeny, Hom.pointCoeffMap_comp, DistribMulActionHom.comp_apply]
        have hP : (Hom.ofIsogeny φ).pointCoeffMap P.1 = 0 := P.2
        rw [hP, _root_.map_zero]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun P Q ↦ Subtype.ext (by simp) }
  let kerBwd : (Hom.ofIsogeny ψ).KerCoeff →+ (Hom.ofIsogeny φ).KerCoeff :=
    { toFun := fun Q ↦ ⟨(Hom.ofIsogeny e₁Inv).pointCoeffMap Q.1, by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, ← DistribMulActionHom.comp_apply,
          ← Hom.pointCoeffMap_comp, Hom.ofIsogeny_comp_ofIsogeny, hcomm_inv,
          ← Hom.ofIsogeny_comp_ofIsogeny, Hom.pointCoeffMap_comp, DistribMulActionHom.comp_apply]
        have hQ : (Hom.ofIsogeny ψ).pointCoeffMap Q.1 = 0 := Q.2
        rw [hQ, _root_.map_zero]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun P Q ↦ Subtype.ext (by simp) }
  let kerEquiv : (Hom.ofIsogeny φ).KerCoeff ≃+ (Hom.ofIsogeny ψ).KerCoeff :=
    { kerFwd with
      invFun := kerBwd
      left_inv := fun P ↦ Subtype.ext <| by
        change (Hom.ofIsogeny e₁Inv).pointCoeffMap ((Hom.ofIsogeny e₁).pointCoeffMap P.1) = P.1
        rw [← DistribMulActionHom.comp_apply, ← Hom.pointCoeffMap_comp,
          Hom.ofIsogeny_comp_ofIsogeny, he₁_left, ← Hom.id_def, Hom.pointCoeffMap_id,
          DistribMulActionHom.id_apply]
      right_inv := fun Q ↦ Subtype.ext <| by
        change (Hom.ofIsogeny e₁).pointCoeffMap ((Hom.ofIsogeny e₁Inv).pointCoeffMap Q.1) = Q.1
        rw [← DistribMulActionHom.comp_apply, ← Hom.pointCoeffMap_comp,
          Hom.ofIsogeny_comp_ofIsogeny, he₁_right, ← Hom.id_def, Hom.pointCoeffMap_id,
          DistribMulActionHom.id_apply] }
  have hsmul : ∀ (g : AbsoluteGaloisGroup K) (P : (Hom.ofIsogeny φ).KerCoeff),
      kerEquiv (g • P) = g • kerEquiv P := fun g P ↦ Subtype.ext <| by
    change (Hom.ofIsogeny e₁).pointCoeffMap (g • P.1) = g • (Hom.ofIsogeny e₁).pointCoeffMap P.1
    exact map_smul _ g P.1
  let kerMap : (Hom.ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup K] (Hom.ofIsogeny ψ).KerCoeff :=
    { kerEquiv.toAddMonoidHom with map_smul' := hsmul }
  let h1Equiv := explicitCoeff1Equiv (AbsoluteGaloisGroup K) (Hom.ofIsogeny φ).KerCoeff
    kerEquiv continuous_of_discreteTopology continuous_of_discreteTopology hsmul
  have hcomp_incl : (Hom.ofIsogeny ψ).kerCoeffIncl.comp kerMap =
      (Hom.ofIsogeny e₁).pointCoeffMap.comp (Hom.ofIsogeny φ).kerCoeffIncl :=
    DistribMulActionHom.ext fun _ ↦ rfl
  have hincl : ∀ c : H1 (AbsoluteGaloisGroup K) (Hom.ofIsogeny φ).KerCoeff,
      explicitCoeff1 _ _ (Hom.ofIsogeny ψ).kerCoeffIncl continuous_of_discreteTopology (h1Equiv c) =
        (Hom.ofIsogeny e₁).pointH1Map
          (explicitCoeff1 _ _ (Hom.ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology c) := by
    intro c
    have h1 : h1Equiv c =
        explicitCoeff1 _ _ kerMap continuous_of_discreteTopology c :=
      explicitCoeff1Equiv_apply _ _ kerEquiv continuous_of_discreteTopology
        continuous_of_discreteTopology hsmul c
    rw [h1, Hom.pointH1Map_def, ← AddMonoidHom.comp_apply,
      ← explicitCoeff1_comp _ _ kerMap (Hom.ofIsogeny ψ).kerCoeffIncl
        continuous_of_discreteTopology continuous_of_discreteTopology]
    simp only [hcomp_incl]
    rw [explicitCoeff1_comp _ _ (Hom.ofIsogeny φ).kerCoeffIncl (Hom.ofIsogeny e₁).pointCoeffMap
        continuous_of_discreteTopology continuous_of_discreteTopology,
      AddMonoidHom.comp_apply]
  have hmem : ∀ c : H1 (AbsoluteGaloisGroup K) (Hom.ofIsogeny φ).KerCoeff,
      c ∈ φ.selmerGroup τ ↔ h1Equiv c ∈ ψ.selmerGroup τ := by
    intro c
    rw [φ.mem_selmerGroup_iff τ, ψ.mem_selmerGroup_iff τ, hincl]
    constructor
    · exact (Hom.ofIsogeny e₁).pointH1Map_mem_shafarevichTateGroup τ
    · intro h
      have h' := (Hom.ofIsogeny e₁Inv).pointH1Map_mem_shafarevichTateGroup τ h
      rwa [← AddMonoidHom.comp_apply, ← Hom.pointH1Map_comp, Hom.ofIsogeny_comp_ofIsogeny,
        he₁_left, ← Hom.id_def, Hom.pointH1Map_id, AddMonoidHom.id_apply] at h'
  exact AddEquiv.addSubgroupMap h1Equiv (φ.selmerGroup τ) |>.trans
    (AddEquiv.subsemigroupCongr (by
      ext x
      change x ∈ (φ.selmerGroup τ).map h1Equiv.toAddMonoidHom ↔ x ∈ ψ.selmerGroup τ
      rw [AddSubgroup.mem_map]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact (hmem c).mp hc
      · intro hx
        refine ⟨h1Equiv.symm x, (hmem _).mpr ?_, h1Equiv.apply_symm_apply x⟩
        rwa [h1Equiv.apply_symm_apply]))

/-- **Transporting `#Sel_φ` across variable-change isomorphisms on source and target**:
if `C₁ • W₁ = W₁'`, `C₂ • W₂ = W₂'`, and `ψ ∘ C₁ = C₂ ∘ φ`, then
`Nat.card (φ.selmerGroup τ) = Nat.card (ψ.selmerGroup τ)`. -/
theorem card_selmerGroup_congr_of_variableChange
    (φ : Isogeny W₁.toAffine W₂.toAffine) (ψ : Isogeny W₁'.toAffine W₂'.toAffine)
    (C₁ C₂ : VariableChange K) (h₁ : C₁ • W₁.toAffine = W₁'.toAffine)
    (h₂ : C₂ • W₂.toAffine = W₂'.toAffine)
    (hcomm : ψ.comp (variableChangeIsogeny C₁ h₁) = (variableChangeIsogeny C₂ h₂).comp φ)
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i)) :
    Nat.card (φ.selmerGroup τ) = Nat.card (ψ.selmerGroup τ) :=
  Nat.card_congr (selmerGroupEquivOfVariableChange φ ψ C₁ C₂ h₁ h₂ hcomm τ).toEquiv

/-- Dual version of `card_selmerGroup_congr_of_variableChange`: if `ψ ∘ C₁ = C₂ ∘ φ`, then
`Nat.card (φ.dual.selmerGroup τ) = Nat.card (ψ.dual.selmerGroup τ)`. -/
theorem card_selmerGroup_dual_congr_of_variableChange
    (φ : Isogeny W₁.toAffine W₂.toAffine) (ψ : Isogeny W₁'.toAffine W₂'.toAffine)
    (C₁ C₂ : VariableChange K) (h₁ : C₁ • W₁.toAffine = W₁'.toAffine)
    (h₂ : C₂ • W₂.toAffine = W₂'.toAffine)
    (hcomm : ψ.comp (variableChangeIsogeny C₁ h₁) = (variableChangeIsogeny C₂ h₂).comp φ)
    (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i)) :
    Nat.card (φ.dual.selmerGroup τ) = Nat.card (ψ.dual.selmerGroup τ) := by
  have h₁' : C₁⁻¹ • W₁'.toAffine = W₁.toAffine := by rw [← h₁, inv_smul_smul]
  have h₂' : C₂⁻¹ • W₂'.toAffine = W₂.toAffine := by rw [← h₂, inv_smul_smul]
  have hdual_vc : ∀ {A B : WeierstrassCurve.Affine K} [A.IsElliptic] [B.IsElliptic]
      (C : VariableChange K) (hC : C • A = B) (hC' : C⁻¹ • B = A),
      (variableChangeIsogeny C hC).dual = variableChangeIsogeny C⁻¹ hC' := by
    intro A B _ _ C hC hC'
    apply Hom.ofIsogeny_injective
    have h1 := Hom.dual_comp_self (Hom.ofIsogeny (variableChangeIsogeny C hC))
    rw [Hom.degree_ofIsogeny, degree_variableChangeIsogeny, one_nsmul, Hom.dual_ofIsogeny] at h1
    have hright : (Hom.ofIsogeny (variableChangeIsogeny C hC)).comp
        (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ hC')) = Hom.id B := by
      rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp_inv C hC hC', ← Hom.id_def]
    calc Hom.ofIsogeny (variableChangeIsogeny C hC).dual
        = (Hom.ofIsogeny (variableChangeIsogeny C hC).dual).comp (Hom.id B) :=
            (Hom.comp_id _).symm
      _ = (Hom.ofIsogeny (variableChangeIsogeny C hC).dual).comp
            ((Hom.ofIsogeny (variableChangeIsogeny C hC)).comp
              (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ hC'))) := by rw [hright]
      _ = ((Hom.ofIsogeny (variableChangeIsogeny C hC).dual).comp
            (Hom.ofIsogeny (variableChangeIsogeny C hC))).comp
              (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ hC')) := (Hom.comp_assoc _ _ _).symm
      _ = Hom.ofIsogeny (variableChangeIsogeny C⁻¹ hC') := by rw [h1, Hom.id_comp]
  have hcomm_dual : ψ.dual.comp (variableChangeIsogeny C₂ h₂) =
      (variableChangeIsogeny C₁ h₁).comp φ.dual := by
    have hd := congrArg Isogeny.dual hcomm
    rw [← Isogeny.dual_comp_dual, ← Isogeny.dual_comp_dual,
      hdual_vc C₁ h₁ h₁', hdual_vc C₂ h₂ h₂'] at hd
    have hstep := congrArg (fun χ ↦ ((variableChangeIsogeny C₁ h₁).comp χ).comp
      (variableChangeIsogeny C₂ h₂)) hd
    have he₁_right : (variableChangeIsogeny C₁ h₁).comp (variableChangeIsogeny C₁⁻¹ h₁') =
        Isogeny.id W₁'.toAffine := variableChangeIsogeny_comp_inv C₁ h₁ h₁'
    have he₂_left : (variableChangeIsogeny C₂⁻¹ h₂').comp (variableChangeIsogeny C₂ h₂) =
        Isogeny.id W₂.toAffine := variableChangeIsogeny_inv_comp C₂ h₂ h₂'
    rw [← Isogeny.comp_assoc (variableChangeIsogeny C₁ h₁), he₁_right, Isogeny.id_comp] at hstep
    rw [Isogeny.comp_assoc (variableChangeIsogeny C₁ h₁),
      Isogeny.comp_assoc φ.dual, he₂_left, Isogeny.comp_id] at hstep
    exact hstep
  exact card_selmerGroup_congr_of_variableChange φ.dual ψ.dual C₂ C₁ h₂ h₁ hcomm_dual τ

end SelmerTransport

end ShortTwoTorsionModel

/-! ### 2. General Vélu 2-isogeny `twoIsogeny` & real Kummer ratios -/

section VeluTwoIsogeny

theorem nonsingular_T0Base (a b : ℤ) (hb : b ≠ 0) :
    ((twoTorsionCurveQ a b).toAffine ⁄ ℚ).toAffine.Nonsingular 0 0 :=
  nonsingular_T0 a b hb

/-- `T0 = (0, 0)` typed on `((twoTorsionCurveQ a b).toAffine ⁄ ℚ).toAffine.Point` for Vélu's API. -/
noncomputable abbrev T0Base (a b : ℤ) (hb : b ≠ 0) :
    ((twoTorsionCurveQ a b).toAffine ⁄ ℚ).toAffine.Point :=
  .some 0 0 (nonsingular_T0Base a b hb)

/-- The 2-torsion kernel subgroup `Φ₂ = {O, (0, 0)}` on `twoTorsionCurveQ a b`. -/
noncomputable def Φ2 (a b : ℤ) (hb : b ≠ 0) :
    AddSubgroup ((twoTorsionCurveQ a b).toAffine ⁄ ℚ).toAffine.Point :=
  AddSubgroup.zmultiples (T0Base a b hb)

theorem mem_Φ2 {a b : ℤ} (hb : b ≠ 0)
    {P : ((twoTorsionCurveQ a b).toAffine ⁄ ℚ).toAffine.Point} :
    P ∈ Φ2 a b hb ↔ P = 0 ∨ P = T0Base a b hb := by
  constructor
  · rintro ⟨k, rfl⟩
    change k • T0 a b hb = 0 ∨ k • T0 a b hb = T0 a b hb
    rw [← mod_addOrderOf_zsmul, addOrderOf_T0 a b hb]
    simp only [Nat.cast_ofNat]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · left; rw [h, zero_zsmul]
    · right; rw [h, one_zsmul]
  · rintro (rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples _

theorem coe_Φ2 {a b : ℤ} (hb : b ≠ 0) :
    (Φ2 a b hb : Set ((twoTorsionCurveQ a b).toAffine ⁄ ℚ).toAffine.Point) =
      {0, T0Base a b hb} := by
  ext P
  rw [SetLike.mem_coe, mem_Φ2, Set.mem_insert_iff, Set.mem_singleton_iff]

instance finite_Φ2 {a b : ℤ} {hb : b ≠ 0} : Finite (Φ2 a b hb) :=
  Set.finite_coe_iff.2 (coe_Φ2 hb ▸ Set.toFinite ({0, T0Base a b hb} : Set _))

theorem natCard_Φ2 {a b : ℤ} (hb : b ≠ 0) : Nat.card (Φ2 a b hb) = 2 := by
  change Nat.card (AddSubgroup.zmultiples (T0 a b hb)) = 2
  rw [Nat.card_zmultiples, addOrderOf_T0 a b hb]

open Classical in
/-- A sum over `Φ₂` is the sum of its two terms `f 0 + f T0`. -/
theorem sum_Φ2 {a b : ℤ} (hb : b ≠ 0) {M : Type*} [AddCommMonoid M]
    (f : ((twoTorsionCurveQ a b).toAffine ⁄ ℚ).toAffine.Point → M) :
    letI : Fintype (Φ2 a b hb) := Fintype.ofFinite _
    ∑ Q : Φ2 a b hb, f Q = f 0 + f (T0Base a b hb) := by
  let _ : Fintype (Φ2 a b hb) := Fintype.ofFinite _
  have hTne : (0 : ((twoTorsionCurveQ a b).toAffine ⁄ ℚ).toAffine.Point) ≠ T0Base a b hb :=
    (T0_ne_zero a b hb).symm
  rw [← Finset.sum_subtype ({0, T0Base a b hb} : Finset _) (fun x ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_Φ2])]
  rw [Finset.sum_insert (by simp [hTne]), Finset.sum_singleton]

/-- The raw Vélu quotient curve `y² = x³ + a x² - 4b x - 4ab` of `twoTorsionCurveQ a b` by `Φ2`. -/
noncomputable abbrev twoIsogenyVeluCurve (a b : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, (a : ℚ), 0, -4 * (b : ℚ), -4 * (a : ℚ) * (b : ℚ)⟩

/-- The shifted target curve `E' = twoTorsionCurveQ (-2a) (a² - 4b)` of the general 2-isogeny. -/
noncomputable abbrev twoIsogenyTarget (a b : ℤ) : WeierstrassCurve ℚ :=
  twoTorsionCurveQ (-2 * a) (a ^ 2 - 4 * b)

theorem isElliptic_twoIsogenyTarget {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyTarget a b).IsElliptic := by
  refine isElliptic_twoTorsionCurveQ hd ?_
  have : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
  rw [this]
  exact mul_ne_zero (by norm_num) hb

/-- The translation change of variables `⟨1, -a, 0, 0⟩` carrying `twoIsogenyVeluCurve a b`
to `twoIsogenyTarget a b`. -/
def twoIsogenyShift (a : ℤ) : VariableChange ℚ := ⟨1, -(a : ℚ), 0, 0⟩

theorem twoIsogenyShift_smul (a b : ℤ) :
    twoIsogenyShift a • twoIsogenyVeluCurve a b = twoIsogenyTarget a b := by
  ext <;>
    simp [twoIsogenyShift, twoIsogenyVeluCurve, twoIsogenyTarget,
      WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
      variableChange_a₃, variableChange_a₄, variableChange_a₆] <;>
    ring

private theorem generic_eq_twoTorsionCurveQ {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    (twoTorsionCurveQ a b).toAffine.genericY ^ 2 =
      (twoTorsionCurveQ a b).toAffine.genericX ^ 3 +
        algebraMap ℚ _ (a : ℚ) * (twoTorsionCurveQ a b).toAffine.genericX ^ 2 +
        algebraMap ℚ _ (b : ℚ) * (twoTorsionCurveQ a b).toAffine.genericX := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  have h := (twoTorsionCurveQ a b).toAffine.equation_genericX_genericY
  rw [Affine.equation_iff] at h
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_zero, eq_intCast, map_intCast, zero_mul, add_zero] at h
  simp only [map_intCast]
  linear_combination h

private theorem genericX_twoTorsionCurveQ_ne_zero {a b : ℤ} (hb : b ≠ 0)
    (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    (twoTorsionCurveQ a b).toAffine.genericX ≠ 0 := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  intro h
  have hv := (twoTorsionCurveQ a b).toAffine.infinityPlace_genericX
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

/-- Explicit Vélu `X`-coordinate: `veluX = x + b / x = (x² + b) / x`. -/
theorem veluX_Φ2 {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    veluX (twoTorsionCurveQ a b).toAffine (Φ2 a b hb) =
      ((twoTorsionCurveQ a b).toAffine.genericX ^ 2 +
        algebraMap ℚ _ (b : ℚ)) / (twoTorsionCurveQ a b).toAffine.genericX := by
  classical
  let _ := isElliptic_twoTorsionCurveQ hb hd
  set W := (twoTorsionCurveQ a b).toAffine
  have h0 : W.genericX ≠ 0 := genericX_twoTorsionCurveQ_ne_zero hb hd
  have hE : W.genericY ^ 2 = W.genericX ^ 3 +
      algebraMap ℚ W.FunctionField (a : ℚ) * W.genericX ^ 2 +
      algebraMap ℚ W.FunctionField (b : ℚ) * W.genericX :=
    generic_eq_twoTorsionCurveQ hb hd
  have ha₁ : (W ⁄ W.FunctionField).toAffine.a₁ = 0 := by simp [W, WeierstrassCurve.baseChange]
  have ha₂ : (W ⁄ W.FunctionField).toAffine.a₂ = algebraMap ℚ W.FunctionField (a : ℚ) := by
    simp [W, WeierstrassCurve.baseChange]
  rw [veluX, sum_Φ2 hb (fun Q ↦ translation W Q W.genericX -
    algebraMap ℚ W.FunctionField (Affine.Point.xCoord Q))]
  rw [T0Base, translation_apply_genericX_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W 0)]
  simp only [translation_zero, AlgEquiv.one_apply, Affine.Point.xCoord_zero,
    Affine.Point.xCoord_some, Affine.addX, ha₁, ha₂, map_zero, zero_mul, add_zero, sub_zero]
  apply mul_right_cancel₀ (pow_ne_zero 2 h0)
  simp only [add_mul, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
  conv_rhs => rw [sq, ← mul_assoc, div_mul_cancel₀ _ h0]
  linear_combination hE

/-- Explicit Vélu `Y`-coordinate: `veluY = y (x² - b) / x²`. -/
theorem veluY_Φ2 {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    veluY (twoTorsionCurveQ a b).toAffine (Φ2 a b hb) =
      (twoTorsionCurveQ a b).toAffine.genericY *
        ((twoTorsionCurveQ a b).toAffine.genericX ^ 2 - algebraMap ℚ _ (b : ℚ)) /
        (twoTorsionCurveQ a b).toAffine.genericX ^ 2 := by
  classical
  let _ := isElliptic_twoTorsionCurveQ hb hd
  set W := (twoTorsionCurveQ a b).toAffine
  have h0 : W.genericX ≠ 0 := genericX_twoTorsionCurveQ_ne_zero hb hd
  have hE : W.genericY ^ 2 = W.genericX ^ 3 +
      algebraMap ℚ W.FunctionField (a : ℚ) * W.genericX ^ 2 +
      algebraMap ℚ W.FunctionField (b : ℚ) * W.genericX :=
    generic_eq_twoTorsionCurveQ hb hd
  have ha₁ : (W ⁄ W.FunctionField).toAffine.a₁ = 0 := by simp [W, WeierstrassCurve.baseChange]
  have ha₂ : (W ⁄ W.FunctionField).toAffine.a₂ = algebraMap ℚ W.FunctionField (a : ℚ) := by
    simp [W, WeierstrassCurve.baseChange]
  have ha₃ : (W ⁄ W.FunctionField).toAffine.a₃ = 0 := by simp [W, WeierstrassCurve.baseChange]
  rw [veluY, sum_Φ2 hb (fun Q ↦ translation W Q W.genericY -
    algebraMap ℚ W.FunctionField (Affine.Point.yCoord Q))]
  rw [T0Base, translation_apply_genericY_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W 0)]
  simp only [translation_zero, AlgEquiv.one_apply, Affine.Point.yCoord_zero,
    Affine.Point.yCoord_some, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
    ha₁, ha₂, ha₃, map_zero, zero_mul, add_zero, sub_zero]
  have hinv2 : W.genericX ^ 2 * (W.genericX⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  field_simp
  linear_combination -W.genericY * hE +
    (W.genericY * W.genericX * algebraMap ℚ W.FunctionField (b : ℚ) -
      W.genericY * W.genericX ^ 3) * hinv2

/-- **The Vélu quotient curve `E_{a,b} / Φ₂` is `y² = x³ + a x² - 4b x - 4ab`.** -/
theorem veluCurve_Φ2 {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    veluCurve (twoTorsionCurveQ a b).toAffine (Φ2 a b hb) = twoIsogenyVeluCurve a b := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  refine (eq_veluCurve_of_equation (twoTorsionCurveQ a b).toAffine (Φ2 a b hb) ?_).symm
  rw [veluX_Φ2 hb hd, veluY_Φ2 hb hd, Affine.equation_iff]
  set W := (twoTorsionCurveQ a b).toAffine
  have h0 : W.genericX ≠ 0 := genericX_twoTorsionCurveQ_ne_zero hb hd
  have hE := generic_eq_twoTorsionCurveQ hb hd
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_zero, map_neg, map_mul, map_ofNat, map_intCast, zero_mul, add_zero] at hE ⊢
  field_simp
  linear_combination (W.genericX ^ 2 - (b : W.FunctionField)) ^ 2 * hE

/-- **The general Vélu 2-isogeny** `φ : E_{a,b} → E_{-2a, a² - 4b}` over `ℚ`. -/
noncomputable def twoIsogeny (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    Isogeny (twoTorsionCurveQ a b).toAffine (twoIsogenyTarget a b).toAffine :=
  letI := isElliptic_twoTorsionCurveQ hb hd
  (Isogeny.variableChangeIsogeny (twoIsogenyShift a)
    (by
      change (twoIsogenyShift a • veluCurve (twoTorsionCurveQ a b).toAffine (Φ2 a b hb)).toAffine =
        (twoIsogenyTarget a b).toAffine
      rw [veluCurve_Φ2 hb hd, twoIsogenyShift_smul])).comp
    (veluIsogeny (twoTorsionCurveQ a b).toAffine (Φ2 a b hb))

/-- `twoIsogeny` has degree `2`. -/
@[simp]
theorem degree_twoIsogeny (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogeny a b hb hd).degree = 2 := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  rw [twoIsogeny, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, degree_veluIsogeny,
    one_mul, natCard_Φ2 hb]

/-- The `x`-coordinate pullback of `twoIsogeny`: `x' ∘ φ = (x² + ax + b) / x`. -/
theorem fieldPullback_twoIsogeny_genericX (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    (twoIsogeny a b hb hd).fieldPullback (twoIsogenyTarget a b).toAffine.genericX =
      ((twoTorsionCurveQ a b).toAffine.genericX ^ 2 +
        algebraMap ℚ _ (a : ℚ) * (twoTorsionCurveQ a b).toAffine.genericX +
        algebraMap ℚ _ (b : ℚ)) / (twoTorsionCurveQ a b).toAffine.genericX := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  have h0 : (twoTorsionCurveQ a b).toAffine.genericX ≠ 0 := genericX_twoTorsionCurveQ_ne_zero hb hd
  rw [twoIsogeny, Isogeny.comp_fieldPullback, AlgHom.comp_apply]
  have hvc : (Isogeny.variableChangeIsogeny (twoIsogenyShift a)
      (by
        change (twoIsogenyShift a • veluCurve (twoTorsionCurveQ a b).toAffine (Φ2 a b hb)).toAffine =
          (twoIsogenyTarget a b).toAffine
        rw [veluCurve_Φ2 hb hd, twoIsogenyShift_smul])).fieldPullback
        (twoIsogenyTarget a b).toAffine.genericX =
      (veluCurve (twoTorsionCurveQ a b).toAffine (Φ2 a b hb)).toAffine.genericX +
        algebraMap ℚ _ (a : ℚ) := by
    simp only [genericX_def, Isogeny.fieldPullback_algebraMap,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      Affine.CoordinateRing.mk, AdjoinRoot.mk_C,
      Affine.CoordinateRing.variableChangeEquiv_symm_of_X]
    simp [twoIsogenyShift, VariableChange.inv_def]
  rw [hvc, map_add, AlgHom.commutes, fieldPullback_veluIsogeny_genericX, veluX_Φ2 hb hd]
  field_simp
  ring

/-- `(0, 0)` lies in the kernel of `(twoIsogeny a b hb hd).baseChange L` over any `ℚ`-algebra
field `L`. -/
theorem pointMap_twoIsogeny_baseChange_zero {L : Type*} [Field L] [Algebra ℚ L] [DecidableEq L]
    (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    letI : ((twoTorsionCurveQ a b).baseChange L).IsElliptic := inferInstance
    letI : ((twoIsogenyTarget a b).baseChange L).IsElliptic := inferInstance
    have hbL : (b : L) ≠ 0 := by
      have : (b : L) = algebraMap ℚ L (b : ℚ) := by simp
      rw [this]
      exact (map_ne_zero (algebraMap ℚ L)).mpr (Int.cast_ne_zero.mpr hb)
    (Hom.ofIsogeny ((twoIsogeny a b hb hd).baseChange L)).pointMap
      (.some 0 0 (nonsingular_zero_twoTorsionCurveQ_baseChange a b hbL)) = 0 := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  have hbL : (b : L) ≠ 0 := by
    have : (b : L) = algebraMap ℚ L (b : ℚ) := by simp
    rw [this]
    exact (map_ne_zero (algebraMap ℚ L)).mpr (Int.cast_ne_zero.mpr hb)
  set φ := twoIsogeny a b hb hd
  set φL := φ.baseChange L
  have hfp : φL.fieldPullback ((twoIsogenyTarget a b).baseChange L).toAffine.genericX =
      (((twoTorsionCurveQ a b).baseChange L).toAffine.genericX ^ 2 +
        algebraMap L _ (a : L) * ((twoTorsionCurveQ a b).baseChange L).toAffine.genericX +
        algebraMap L _ (b : L)) /
      ((twoTorsionCurveQ a b).baseChange L).toAffine.genericX := by
    have hgx₁ : Affine.FunctionField.map (twoTorsionCurveQ a b).toAffine (algebraMap ℚ L)
        (twoTorsionCurveQ a b).toAffine.genericX =
        ((twoTorsionCurveQ a b).baseChange L).toAffine.genericX := by
      simp [genericX_def, Affine.CoordinateRing.mk]; rfl
    have hgx₂ : Affine.FunctionField.map (twoIsogenyTarget a b).toAffine (algebraMap ℚ L)
        (twoIsogenyTarget a b).toAffine.genericX =
        ((twoIsogenyTarget a b).baseChange L).toAffine.genericX := by
      simp [genericX_def, Affine.CoordinateRing.mk]; rfl
    change (φ.map (algebraMap ℚ L)).fieldPullback
        ((twoIsogenyTarget a b).baseChange L).toAffine.genericX = _
    rw [← hgx₂, Isogeny.map_fieldPullback_map,
      fieldPullback_twoIsogeny_genericX a b hb hd]
    simp only [map_div₀, map_add, map_mul, map_pow, map_intCast, hgx₁]
    rfl
  have hrL : φL.xRatFunc =
      algebraMap L[X] (RatFunc L) (X ^ 2 + C (a : L) * X + C (b : L)) /
        algebraMap L[X] (RatFunc L) X := by
    refine ((Isogeny.eq_xRatFunc_iff (φ := φL)).mpr ?_).symm
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX, hfp]
    simp
  have hpoly_eq : φL.xRatFunc.num * (X : L[X]) =
      (X ^ 2 + C (a : L) * X + C (b : L)) * φL.xRatFunc.denom := by
    apply IsFractionRing.injective L[X] (RatFunc L)
    have hDne : algebraMap L[X] (RatFunc L) φL.xRatFunc.denom ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))]
      exact RatFunc.denom_ne_zero _
    have hXne : algebraMap L[X] (RatFunc L) (X : L[X]) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))]
      exact X_ne_zero
    have hdiv := (RatFunc.num_div_denom φL.xRatFunc).trans hrL
    simp only [map_mul]
    rw [div_eq_div_iff hDne hXne] at hdiv
    linear_combination hdiv
  have heval := congrArg (Polynomial.eval 0) hpoly_eq
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_add] at heval
  have hD0 : φL.xRatFunc.denom.eval 0 = 0 :=
    (mul_eq_zero.mp heval.symm).resolve_left hbL
  exact (Isogeny.pointMap_ofIsogeny_some_eq_zero_iff _).mpr hD0

/-- `T0 = (0, 0)` lies in the kernel of `twoIsogeny`. -/
theorem pointMap_twoIsogeny_T0 (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    (Hom.ofIsogeny (twoIsogeny a b hb hd)).pointMap (T0 a b hb) = 0 := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  have h := pointMap_twoIsogeny_baseChange_zero (L := ℚ) a b hb hd
  have hid : (twoIsogeny a b hb hd).baseChange ℚ = twoIsogeny a b hb hd := Isogeny.map_id _
  rw [hid] at h
  exact h

/-- **Differential pullback of `twoIsogeny`**: `φ^* ω_{E'} = 1 • ω_E`. -/
theorem pullbackDifferential_twoIsogeny (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    (twoIsogeny a b hb hd).pullbackDifferential
        (invariantDifferential (twoIsogenyTarget a b).toAffine) =
      (1 : ℚ) • invariantDifferential (twoTorsionCurveQ a b).toAffine := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  set W := (twoTorsionCurveQ a b).toAffine
  set gx := W.genericX
  set gy := W.genericY
  have h0 : gx ≠ 0 := genericX_twoTorsionCurveQ_ne_zero hb hd
  have hr_ne : (gx ^ 2 - algebraMap ℚ W.FunctionField (b : ℚ)) / gx ^ 2 ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero 2 h0)
    have hP : (X ^ 2 - C (b : ℚ) : ℚ[X]) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp [Int.cast_ne_zero.mpr hb] at this
    have hne : aeval gx (X ^ 2 - C (b : ℚ) : ℚ[X]) ≠ 0 := fun h ↦
      transcendental_genericX W ⟨_, hP, h⟩
    simpa using hne
  have hD : KaehlerDifferential.D ℚ W.FunctionField (veluX W (Φ2 a b hb)) =
      ((gx ^ 2 - algebraMap ℚ W.FunctionField (b : ℚ)) / gx ^ 2) •
        KaehlerDifferential.D ℚ W.FunctionField gx := by
    have hX : veluX W (Φ2 a b hb) =
        aeval gx (X ^ 2 + C (b : ℚ) : ℚ[X]) / aeval gx (X : ℚ[X]) := by
      rw [veluX_Φ2 hb hd]; simp [gx, W]
    rw [hX, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval,
      smul_smul, smul_smul, ← sub_smul, smul_smul]
    congr 1
    simp only [derivative_X_pow, derivative_C, derivative_X,
      add_zero, map_add, map_mul, map_pow, map_natCast, map_one, aeval_X, aeval_C]
    field_simp
    ring
  have hvelu : (veluIsogeny W (Φ2 a b hb)).pullbackDifferential
      (invariantDifferential (veluCurve W (Φ2 a b hb)).toAffine) = invariantDifferential W := by
    have ha₁ : (veluCurve W (Φ2 a b hb)).a₁ = 0 := by rw [veluCurve_Φ2 hb hd]
    have ha₃ : (veluCurve W (Φ2 a b hb)).a₃ = 0 := by rw [veluCurve_Φ2 hb hd]
    rw [invariantDifferential_def, invariantDifferential_def, Isogeny.pullbackDifferential_smul,
      Isogeny.pullbackDifferential_D, map_inv₀, invariantDifferentialDenom_def,
      invariantDifferentialDenom_def]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, fieldPullback_veluIsogeny_genericX,
      fieldPullback_veluIsogeny_genericY]
    rw [ha₁, ha₃, hD, smul_smul, veluY_Φ2 hb hd]
    have hWa₁ : (W.a₁ : ℚ) = 0 := by simp [W, WeierstrassCurve.baseChange]
    have hWa₃ : (W.a₃ : ℚ) = 0 := by simp [W, WeierstrassCurve.baseChange]
    rw [hWa₁, hWa₃]
    congr 1
    simp only [map_zero, zero_mul, add_zero]
    have hfac : 2 * (gy * (gx ^ 2 - algebraMap ℚ W.FunctionField (b : ℚ)) / gx ^ 2) =
        (2 * gy) * ((gx ^ 2 - algebraMap ℚ W.FunctionField (b : ℚ)) / gx ^ 2) := by ring
    rw [hfac, mul_inv, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]
  rw [one_smul, twoIsogeny, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  simp only [twoIsogenyShift, Units.val_one, one_smul]
  exact hvelu

end VeluTwoIsogeny

/-! ### 2B. General 2-isogeny real Kummer ratio helpers -/

section RealKummerTwoIsogeny

/-- **Every degree-2 isogeny over a field of characteristic ≠ 2 has full rational kernel**:
`#ker(φ_K) = 2`, because the unique nonzero point of the geometric kernel `E₁(Kˢ)[φ]` is
automatically fixed by `G_K`. -/
theorem natCard_ker_eq_two_of_degree_eq_two {K : Type*} [Field K] [DecidableEq K]
    (h2 : IsUnit ((2 : ℕ) : K)) {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) (hdeg : φ.degree = 2) :
    Nat.card (Hom.ofIsogeny φ).pointMapHom.ker = 2 := by
  classical
  have _ : Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField :=
    (φ.isSeparable_dual_and_self_iff.mpr (by rw [hdeg]; exact h2.ne_zero)).2
  have hcard : Nat.card (Hom.ofIsogeny φ).KerCoeff = 2 :=
    (φ.natCard_kerCoeff_eq_degree).trans hdeg
  have htriv : ∀ (g : AbsoluteGaloisGroup K) (x : (Hom.ofIsogeny φ).KerCoeff), g • x = x := by
    intro g x
    by_cases hx : x = 0
    · rw [hx, smul_zero]
    · have hgne : g • x ≠ 0 := by
        intro h
        apply hx
        have := congrArg (g⁻¹ • ·) h
        simpa using this
      let _ : Fintype (Hom.ofIsogeny φ).KerCoeff := Fintype.ofFinite _
      have hfc : Fintype.card (Hom.ofIsogeny φ).KerCoeff = 2 := by
        rwa [← Nat.card_eq_fintype_card]
      have hsub : ({0, x} : Finset (Hom.ofIsogeny φ).KerCoeff) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair (Ne.symm hx), hfc]
      have hmem : g • x ∈ ({0, x} : Finset (Hom.ofIsogeny φ).KerCoeff) := by
        rw [hsub]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hgne
  have hH0 : Nat.card (H0 (AbsoluteGaloisGroup K) (Hom.ofIsogeny φ).KerCoeff) = 2 := by
    let e : (Hom.ofIsogeny φ).KerCoeff ≃ H0 (AbsoluteGaloisGroup K) (Hom.ofIsogeny φ).KerCoeff :=
      { toFun := fun x ↦ ⟨x, (FixedPoints.mem_addSubgroup _ _ _).2 fun g ↦ htriv g x⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_congr e, hcard]
  rw [Nat.card_congr (Hom.ofIsogeny φ).kerPointMapEquivInvariants.toEquiv, hH0]

/-- **Product of real cokernel indices for any degree-2 isogeny over `ℚ`**:
`[E₂(ℝ) : φ(E₁(ℝ))] · [E₁(ℝ) : φ̂(E₂(ℝ))] = 2`. -/
theorem index_range_mul_index_range_dual_real_eq_two
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hdeg : φ.degree = 2) :
    (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.range.index *
      (Hom.ofIsogeny (φ.dual.map (algebraMap ℚ ℝ))).pointMapHom.range.index = 2 := by
  have h2R : IsUnit ((2 : ℕ) : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hdegR : (φ.map (algebraMap ℚ ℝ)).degree = 2 := by rw [Isogeny.degree_map, hdeg]
  have hker₁ : Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker = 2 :=
    natCard_ker_eq_two_of_degree_eq_two h2R (W₁ := E₁.map (algebraMap ℚ ℝ))
      (W₂ := E₂.map (algebraMap ℚ ℝ)) (φ.map (algebraMap ℚ ℝ)) hdegR
  have hker₂ : Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ)).dual).pointMapHom.ker = 2 :=
    natCard_ker_eq_two_of_degree_eq_two h2R (W₁ := E₂.map (algebraMap ℚ ℝ))
      (W₂ := E₁.map (algebraMap ℚ ℝ)) (φ.map (algebraMap ℚ ℝ)).dual
      (by rw [Isogeny.degree_dual, hdegR])
  have h := (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).degree_mul_index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual
    (W₁ := E₁.map (algebraMap ℚ ℝ)) (W₂ := E₂.map (algebraMap ℚ ℝ)) (Hom.ofIsogeny_ne_zero _)
  rw [Hom.degree_ofIsogeny, hdegR, Hom.dual_ofIsogeny] at h
  have hker₁' : Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker = 2 := hker₁
  have hker₂' : Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ)).dual).pointMapHom.ker = 2 := hker₂
  erw [hker₁', hker₂'] at h
  have hdual_eq : (φ.map (algebraMap ℚ ℝ)).dual = φ.dual.map (algebraMap ℚ ℝ) :=
    (Isogeny.dual_map φ (algebraMap ℚ ℝ)).symm
  erw [hdual_eq] at h
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h

/-- If `W` is a real elliptic curve with `W.Δ < 0`, then `Ψ₂Sq` cannot have three real roots
(so every real point lies on the unbounded component `[e, ∞)`), and consequently **every isogeny
into `W` is surjective on real points**. -/
theorem range_pointMapHom_real_eq_top_of_Δ_neg
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hΔ : E₂.Δ < 0) :
    (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.range = ⊤ := by
  set W₂ := (E₂.map (algebraMap ℚ ℝ)).toAffine
  have hΔR : W₂.Δ < 0 := by
    have : W₂.Δ = (E₂.Δ : ℝ) := by
      change (E₂.map (algebraMap ℚ ℝ)).Δ = _
      rw [map_Δ]; rfl
    rw [this]
    exact_mod_cast hΔ
  obtain ⟨e, he, hpos⟩ := exists_isRoot_Ψ₂Sq_and_forall_lt_pos_eval W₂
  rw [eq_top_iff]
  intro P _
  rcases eq_or_ne P 0 with rfl | hP
  · exact zero_mem _
  obtain ⟨x₀, y₀, h₀, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP
  by_cases hle : e ≤ x₀
  · exact mem_range_pointMapHom_of_le_xCoord (φ.map (algebraMap ℚ ℝ)) hpos (by simpa using hle)
  · exfalso
    have hlt : x₀ < e := lt_of_not_ge hle
    have hnn : 0 ≤ W₂.Ψ₂Sq.eval x₀ := exists_equation_iff_nonneg_eval_Ψ₂Sq.mp ⟨y₀, h₀.1⟩
    obtain ⟨e₁, e₂, h₁₂, h₂, hfac⟩ := exists_Ψ₂Sq_eq_prod_three_roots he hpos hlt hnn
    have hpoly : C (4 : ℝ) * (X - C e₁) * (X - C e₂) * (X - C e) =
        C 4 * X ^ 3 + C (-4 * (e₁ + e₂ + e)) * X ^ 2 +
          C (4 * (e₁ * e₂ + e₂ * e + e * e₁)) * X + C (-4 * e₁ * e₂ * e) :=
      Polynomial.funext fun x ↦ by simp; ring
    rw [hpoly] at hfac
    have hb2 : W₂.b₂ = -4 * (e₁ + e₂ + e) := by
      have := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hfac
      simp only [WeierstrassCurve.Ψ₂Sq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
        coeff_C] at this
      norm_num at this
      linarith
    have hb4 : 2 * W₂.b₄ = 4 * (e₁ * e₂ + e₂ * e + e * e₁) := by
      have := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hfac
      simp only [WeierstrassCurve.Ψ₂Sq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
        coeff_C] at this
      norm_num at this
      linarith
    have hb6 : W₂.b₆ = -4 * e₁ * e₂ * e := by
      have := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hfac
      simp only [WeierstrassCurve.Ψ₂Sq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
        coeff_C] at this
      norm_num at this
      linarith
    have h4b8 : 4 * W₂.b₈ = W₂.b₂ * W₂.b₆ - W₂.b₄ ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      ring
    have hΔpos : W₂.Δ = 16 * (e₁ - e₂) ^ 2 * (e₂ - e) ^ 2 * (e - e₁) ^ 2 := by
      have h4Δ : 4 * W₂.Δ = -W₂.b₂ ^ 2 * (4 * W₂.b₈) - 32 * W₂.b₄ ^ 3 - 108 * W₂.b₆ ^ 2 +
          36 * W₂.b₂ * W₂.b₄ * W₂.b₆ := by
        simp only [WeierstrassCurve.Δ]
        ring
      rw [h4b8] at h4Δ
      have hb4' : W₂.b₄ = 2 * (e₁ * e₂ + e₂ * e + e * e₁) := by linarith
      rw [hb2, hb4', hb6] at h4Δ
      linarith
    have hposΔ : 0 < W₂.Δ := by
      rw [hΔpos]
      have h1 : (e₁ - e₂) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr h₁₂.ne)
      have h2' : (e₂ - e) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr h₂.ne)
      have h3 : (e - e₁) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr (h₁₂.trans h₂).ne')
      positivity
    linarith

/-- **Real Kummer ratios of a degree-2 isogeny when `φ_ℝ` is surjective**:
`φ.realKummerRatio = 1 / 2` and `φ.dual.realKummerRatio = 1`. -/
theorem realKummerRatio_deg_two_of_surj_real
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hdeg : φ.degree = 2)
    (hsurj : (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.range = ⊤) :
    φ.realKummerRatio = 1 / 2 ∧ φ.dual.realKummerRatio = 1 := by
  have h2R : IsUnit ((2 : ℕ) : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hker₁ : Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker = 2 :=
    natCard_ker_eq_two_of_degree_eq_two h2R _ (by rw [Isogeny.degree_map, hdeg])
  have hker₂ : Nat.card (Hom.ofIsogeny (φ.dual.map (algebraMap ℚ ℝ))).pointMapHom.ker = 2 :=
    natCard_ker_eq_two_of_degree_eq_two h2R _
      (by rw [Isogeny.degree_map, Isogeny.degree_dual, hdeg])
  have hidx₁ : (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.range.index = 1 := by
    rw [hsurj, AddSubgroup.index_top]
  have hprod := index_range_mul_index_range_dual_real_eq_two φ hdeg
  rw [hidx₁, one_mul] at hprod
  constructor
  · rw [realKummerRatio_def, kummerRatio_def, hidx₁, hker₁]; norm_num
  · rw [realKummerRatio_def, kummerRatio_def, hprod, hker₂]; norm_num

/-- **Real Kummer ratios of a degree-2 isogeny when `φ_ℝ` is NOT surjective**:
if some real point `Q ∈ E₂(ℝ)` does not lie in `range(φ_ℝ)`, then
`φ.realKummerRatio = 1` and `φ.dual.realKummerRatio = 1 / 2`. -/
theorem realKummerRatio_deg_two_of_not_surj_real
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hdeg : φ.degree = 2)
    (hnot : ∃ Q : (E₂.map (algebraMap ℚ ℝ)).toAffine.Point,
      Q ∉ (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.range) :
    φ.realKummerRatio = 1 ∧ φ.dual.realKummerRatio = 1 / 2 := by
  have h2R : IsUnit ((2 : ℕ) : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hker₁ : Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker = 2 :=
    natCard_ker_eq_two_of_degree_eq_two h2R _ (by rw [Isogeny.degree_map, hdeg])
  have hker₂ : Nat.card (Hom.ofIsogeny (φ.dual.map (algebraMap ℚ ℝ))).pointMapHom.ker = 2 :=
    natCard_ker_eq_two_of_degree_eq_two h2R _
      (by rw [Isogeny.degree_map, Isogeny.degree_dual, hdeg])
  have hne1 : (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.range.index ≠ 1 := by
    intro h1
    obtain ⟨Q, hQ⟩ := hnot
    exact hQ (by rw [AddSubgroup.index_eq_one.mp h1]; trivial)
  have hprod := index_range_mul_index_range_dual_real_eq_two φ hdeg
  have hidx₁ : (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.range.index = 2 := by
    have hdvd : (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.range.index ∣ 2 :=
      ⟨_, hprod.symm⟩
    exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hne1
  have hidx₂ : (Hom.ofIsogeny (φ.dual.map (algebraMap ℚ ℝ))).pointMapHom.range.index = 1 := by
    rw [hidx₁] at hprod
    omega
  constructor
  · rw [realKummerRatio_def, kummerRatio_def, hidx₁, hker₁]; norm_num
  · rw [realKummerRatio_def, kummerRatio_def, hidx₂, hker₂]; norm_num

/-- **Real Kummer ratios of a degree-2 isogeny when `E₂.Δ < 0`**:
`φ.realKummerRatio = 1 / 2` and `φ.dual.realKummerRatio = 1`. -/
theorem realKummerRatio_deg_two_of_Δ_target_neg
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hdeg : φ.degree = 2) (hΔ : E₂.Δ < 0) :
    φ.realKummerRatio = 1 / 2 ∧ φ.dual.realKummerRatio = 1 :=
  realKummerRatio_deg_two_of_surj_real φ hdeg (range_pointMapHom_real_eq_top_of_Δ_neg φ hΔ)

/-- **Real Kummer ratios of a degree-2 isogeny when `E₁.Δ < 0`**:
`φ.realKummerRatio = 1` and `φ.dual.realKummerRatio = 1 / 2`. -/
theorem realKummerRatio_deg_two_of_Δ_source_neg
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hdeg : φ.degree = 2) (hΔ : E₁.Δ < 0) :
    φ.realKummerRatio = 1 ∧ φ.dual.realKummerRatio = 1 / 2 := by
  have h := realKummerRatio_deg_two_of_Δ_target_neg φ.dual (by rw [Isogeny.degree_dual, hdeg]) hΔ
  rw [Isogeny.dual_dual] at h
  exact ⟨h.2, h.1⟩

/-- Every point in the real image of `twoIsogeny a b` has nonnegative `x`-coordinate
(`X = (y / x)² ≥ 0` on affine non-kernel points, and `0` at the identity). -/
theorem xCoord_pointMap_twoIsogeny_real_nonneg (a b : ℤ) (hb : b ≠ 0)
    (hd : a ^ 2 - 4 * b ≠ 0) (P : ((twoTorsionCurveQ a b).map (algebraMap ℚ ℝ)).toAffine.Point) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    0 ≤ ((Hom.ofIsogeny ((twoIsogeny a b hb hd).map (algebraMap ℚ ℝ))).pointMap P).xCoord := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  set φ := twoIsogeny a b hb hd
  set φR := φ.map (algebraMap ℚ ℝ)
  rcases P with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, Hom.pointMap_zero, Affine.Point.xCoord_zero]
  by_cases hD : φR.xRatFunc.denom.eval x = 0
  · rw [(Isogeny.pointMap_ofIsogeny_some_eq_zero_iff hxy).mpr hD, Affine.Point.xCoord_zero]
  have hfp : φR.fieldPullback ((twoIsogenyTarget a b).map (algebraMap ℚ ℝ)).toAffine.genericX =
      (((twoTorsionCurveQ a b).map (algebraMap ℚ ℝ)).toAffine.genericX ^ 2 +
        algebraMap ℝ _ (a : ℝ) * ((twoTorsionCurveQ a b).map (algebraMap ℚ ℝ)).toAffine.genericX +
        algebraMap ℝ _ (b : ℝ)) /
      ((twoTorsionCurveQ a b).map (algebraMap ℚ ℝ)).toAffine.genericX := by
    have hgx₁ : Affine.FunctionField.map (twoTorsionCurveQ a b).toAffine (algebraMap ℚ ℝ)
        (twoTorsionCurveQ a b).toAffine.genericX =
        ((twoTorsionCurveQ a b).map (algebraMap ℚ ℝ)).toAffine.genericX := by
      simp [genericX_def, Affine.CoordinateRing.mk]
    have hgx₂ : Affine.FunctionField.map (twoIsogenyTarget a b).toAffine (algebraMap ℚ ℝ)
        (twoIsogenyTarget a b).toAffine.genericX =
        ((twoIsogenyTarget a b).map (algebraMap ℚ ℝ)).toAffine.genericX := by
      simp [genericX_def, Affine.CoordinateRing.mk]
    rw [← hgx₂, Isogeny.map_fieldPullback_map, fieldPullback_twoIsogeny_genericX a b hb hd]
    simp only [map_div₀, map_add, map_mul, map_pow, map_intCast, hgx₁]
  have hrR : φR.xRatFunc =
      algebraMap ℝ[X] (RatFunc ℝ) (X ^ 2 + C (a : ℝ) * X + C (b : ℝ)) /
        algebraMap ℝ[X] (RatFunc ℝ) X := by
    refine ((Isogeny.eq_xRatFunc_iff (φ := φR)).mpr ?_).symm
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX, hfp]
    simp
  have hpoly_eq : φR.xRatFunc.num * (X : ℝ[X]) =
      (X ^ 2 + C (a : ℝ) * X + C (b : ℝ)) * φR.xRatFunc.denom := by
    apply IsFractionRing.injective ℝ[X] (RatFunc ℝ)
    have hDne : algebraMap ℝ[X] (RatFunc ℝ) φR.xRatFunc.denom ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))]
      exact RatFunc.denom_ne_zero _
    have hXne : algebraMap ℝ[X] (RatFunc ℝ) (X : ℝ[X]) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))]
      exact X_ne_zero
    have hdiv := (RatFunc.num_div_denom φR.xRatFunc).trans hrR
    simp only [map_mul]
    rw [div_eq_div_iff hDne hXne] at hdiv
    linear_combination hdiv
  have heval := congrArg (Polynomial.eval x) hpoly_eq
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C] at heval
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx] at heval
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have : (b : ℝ) * φR.xRatFunc.denom.eval 0 = 0 := by linear_combination -heval
    rcases mul_eq_zero.mp this with h | h
    · exact hbR h
    · exact hD (hx ▸ h)
  have hratio : φR.xRatFunc.num.eval x / φR.xRatFunc.denom.eval x =
      (x ^ 2 + (a : ℝ) * x + (b : ℝ)) / x := by
    rw [div_eq_div_iff hD hx0]
    exact heval
  rw [Isogeny.xCoord_pointMap_ofIsogeny_some hxy hD, hratio]
  have heq : y ^ 2 = x ^ 3 + (a : ℝ) * x ^ 2 + (b : ℝ) * x :=
    (equation_twoTorsionCurveQ_baseChange_iff (L := ℝ) a b x y).mp hxy.1
  have hsq : (x ^ 2 + (a : ℝ) * x + (b : ℝ)) / x = (y / x) ^ 2 := by
    field_simp
    linear_combination -heq
  rw [hsq]
  exact sq_nonneg _

end RealKummerTwoIsogeny

/-! ### 3. General 2-isogeny Kummer cohomology isomorphism -/

section KummerEquiv

/-- The map on additive square classes `Kˣ/(Kˣ)² → Lˣ/(Lˣ)²` induced by a field homomorphism. -/
@[no_expose] noncomputable def mapModSq {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    Additive (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) →+
      Additive (Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) :=
  (powerClassMap 2 (Units.map f.toMonoidHom)).toAdditive

private theorem mapModSq_eq_powerClassMap {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (x : powerClassQuotient Kˣ 2) :
    mapModSq f (Additive.ofMul
      (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_eq_range_powMonoidHom Kˣ 2) x)) =
      Additive.ofMul
        (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_eq_range_powMonoidHom Lˣ 2)
          (powerClassMap 2 (Units.map f.toMonoidHom) x)) := by
  induction x using QuotientGroup.induction_on with
  | H u => rfl

@[simp]
theorem mapModSq_mk {K L : Type*} [Field K] [Field L] (f : K →+* L) (u : Kˣ) :
    mapModSq f (Additive.ofMul (QuotientGroup.mk u)) =
      Additive.ofMul (QuotientGroup.mk (Units.map f.toMonoidHom u)) := by
  change Additive.ofMul (powerClassMap 2 (Units.map f.toMonoidHom) (QuotientGroup.mk u)) = _
  rw [powerClassMap_mk]
  rfl

theorem exists_unique_ne_zero_of_natCard_eq_two {M : Type*} [AddCommGroup M]
    (hM : Nat.card M = 2) : ∃ m₀ : M, m₀ ≠ 0 ∧ ∀ x : M, x = 0 ∨ x = m₀ := by
  classical
  have hfin : Finite M := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype M := Fintype.ofFinite M
  have hfc : Fintype.card M = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hnt : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  refine ⟨m₀, hm₀, fun x ↦ ?_⟩
  have huniv : ({0, m₀} : Finset M) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hm₀.symm, hfc]
  have hx : x ∈ ({0, m₀} : Finset M) := huniv ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

/-- The canonical additive equivalence `M ≃+ μ₂(Kˢ)` for any 2-element additive group `M` over a
field `K` in which `2` is invertible: `0 ↦ 0` and the unique nonzero element `↦ -1`. -/
noncomputable def equivMu2OfCardTwo {K : Type*} [Field K] (h2 : IsUnit ((2 : ℕ) : K))
    {M : Type*} [AddCommGroup M] (hM : Nat.card M = 2) :
    M ≃+ KummerCoeff K 2 := by
  classical
  letI : Invertible (2 : K) := (by simpa using h2 : IsUnit (2 : K)).invertible
  let m₀ := (exists_unique_ne_zero_of_natCard_eq_two hM).choose
  have hm₀ : m₀ ≠ 0 := (exists_unique_ne_zero_of_natCard_eq_two hM).choose_spec.1
  have hall : ∀ x : M, x = 0 ∨ x = m₀ := (exists_unique_ne_zero_of_natCard_eq_two hM).choose_spec.2
  have h2m₀ : m₀ + m₀ = 0 := by
    rcases hall (m₀ + m₀) with h | h
    · exact h
    · exfalso; exact hm₀ (by simpa using congrArg (· - m₀) h)
  have h2μ : (mu2NegOne : KummerCoeff K 2) + mu2NegOne = 0 :=
    Additive.toMul.injective <| Subtype.ext <| Units.ext <| by simp
  exact
    { toFun := fun x ↦ if x = 0 then 0 else mu2NegOne
      invFun := fun ζ ↦ if ζ = 0 then 0 else m₀
      left_inv := fun x ↦ by
        rcases hall x with rfl | rfl
        · simp
        · simp [hm₀, mu2NegOne_ne_zero]
      right_inv := fun ζ ↦ by
        rcases eq_zero_or_eq_mu2NegOne ζ with rfl | rfl
        · simp
        · simp [hm₀, mu2NegOne_ne_zero]
      map_add' := fun x y ↦ by
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
          simp [hm₀, h2m₀, h2μ] }

open scoped Classical in
theorem equivMu2OfCardTwo_apply {K : Type*} [Field K] (h2 : IsUnit ((2 : ℕ) : K))
    {M : Type*} [AddCommGroup M] (hM : Nat.card M = 2) (x : M) :
    equivMu2OfCardTwo h2 hM x = if x = 0 then 0 else mu2NegOne :=
  rfl

theorem equivMu2OfCardTwo_smul {K : Type*} [Field K] (h2 : IsUnit ((2 : ℕ) : K))
    {M : Type*} [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M]
    (hM : Nat.card M = 2) (g : AbsoluteGaloisGroup K) (x : M) :
    equivMu2OfCardTwo h2 hM (g • x) = g • equivMu2OfCardTwo h2 hM x := by
  classical
  rw [equivMu2OfCardTwo_apply, equivMu2OfCardTwo_apply, mu2_smul_eq_self]
  have hiff : g • x = 0 ↔ x = 0 := smul_eq_zero_iff_eq g
  simp [hiff]

theorem equivMu2OfCardTwo_natural {K L : Type*} [Field K] [Field L] [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (h2K : IsUnit ((2 : ℕ) : K)) (h2L : IsUnit ((2 : ℕ) : L))
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (hM₁ : Nat.card M₁ = 2) (hM₂ : Nat.card M₂ = 2)
    (f : M₁ →+ M₂) (hf : Function.Injective f) (x : M₁) :
    equivMu2OfCardTwo h2L hM₂ (f x) = kummerCoeffBaseChange 2 τ (equivMu2OfCardTwo h2K hM₁ x) := by
  classical
  rw [equivMu2OfCardTwo_apply, equivMu2OfCardTwo_apply]
  have hiff : f x = 0 ↔ x = 0 := map_eq_zero_iff f hf
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right (hiff.not.mpr hx), ite_eq_right hx]
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    simp [toMul_kummerCoeffBaseChange, toMul_mu2NegOne]

private theorem pointCoeffBaseChange_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Injective (W.pointCoeffBaseChange τ) := by
  classical
  intro P Q hPQ
  obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
  obtain ⟨Q, rfl⟩ := W.pointCoeffEquiv.surjective Q
  rw [pointCoeffBaseChange_pointCoeffEquiv, pointCoeffBaseChange_pointCoeffEquiv] at hPQ
  have h1 := (W⁄L).pointCoeffEquiv.injective hPQ
  rw [AddEquiv.cast_apply, AddEquiv.cast_apply] at h1
  have h2 := (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure L) ↦ V.toAffine.Point)
    (W.map_baseChange (IsScalarTower.toAlgHom K L (SeparableClosure L))).symm).injective h1
  exact congrArg W.pointCoeffEquiv (Affine.Point.map_injective (f := τ) h2)

/-- **General Kummer equivalence for any degree-2 isogeny** `χ : W₁ → W₂` over a field `K` with
`2` invertible: `H¹(G_K, E₁[χ]) ≃+ Additive (Kˣ ⧸ (Kˣ)²)`. -/
noncomputable def degTwoKummerEquiv {K : Type*} [Field K] [DecidableEq K]
    (h2 : IsUnit ((2 : ℕ) : K)) {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (χ : Isogeny W₁.toAffine W₂.toAffine) (hdeg : χ.degree = 2) :
    H1 (AbsoluteGaloisGroup K) (Hom.ofIsogeny χ).KerCoeff ≃+
      Additive (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) :=
  letI : Algebra.IsSeparable χ.fieldPullback.fieldRange W₁.toAffine.FunctionField :=
    (χ.isSeparable_dual_and_self_iff.mpr (by rw [hdeg]; exact h2.ne_zero)).2
  have hcard : Nat.card (Hom.ofIsogeny χ).KerCoeff = 2 :=
    (χ.natCard_kerCoeff_eq_degree).trans hdeg
  (explicitCoeff1Equiv (AbsoluteGaloisGroup K) (Hom.ofIsogeny χ).KerCoeff
    (equivMu2OfCardTwo h2 hcard) continuous_of_discreteTopology continuous_of_discreteTopology
    (equivMu2OfCardTwo_smul h2 hcard)).trans
    ((MulEquiv.toAdditiveLeft (TauCeti.kummerIso K 2 h2)).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_eq_range_powMonoidHom Kˣ 2)).toAdditive)

private theorem degTwoKummerEquiv_apply_eq_iff {K : Type*} [Field K] [DecidableEq K]
    (h2 : IsUnit ((2 : ℕ) : K)) {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (χ : Isogeny W₁.toAffine W₂.toAffine) (hdeg : χ.degree = 2)
    (hcard : Nat.card (Hom.ofIsogeny χ).KerCoeff = 2)
    (c : H1 (AbsoluteGaloisGroup K) (Hom.ofIsogeny χ).KerCoeff)
    (x : powerClassQuotient Kˣ 2) :
    degTwoKummerEquiv h2 χ hdeg c =
      Additive.ofMul
        (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_eq_range_powMonoidHom Kˣ 2) x) ↔
      explicitCoeff1Equiv (AbsoluteGaloisGroup K) (Hom.ofIsogeny χ).KerCoeff
        (equivMu2OfCardTwo h2 hcard) continuous_of_discreteTopology continuous_of_discreteTopology
        (equivMu2OfCardTwo_smul h2 hcard) c =
      Multiplicative.toAdd (TauCeti.kummerIso K 2 h2 x) := by
  dsimp only [degTwoKummerEquiv]
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply]
  change (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_eq_range_powMonoidHom Kˣ 2)).toAdditive _ =
    (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_eq_range_powMonoidHom Kˣ 2)).toAdditive
      (Additive.ofMul x) ↔ _
  rw [AddEquiv.apply_eq_iff_eq, AddEquiv.symm_apply_eq]
  rfl

/-- **Naturality of `degTwoKummerEquiv` under restriction `kerRes`**: for any field extension `L/K`
and `τ : Kˢ →ₐ[K] Lˢ`, `degTwoKummerEquiv (χ.baseChange L) (χ.kerRes τ c) = mapModSq (algebraMap K L) (degTwoKummerEquiv χ c)`. -/
theorem degTwoKummerEquiv_kerRes {K L : Type*} [Field K] [DecidableEq K]
    [Field L] [Algebra K L] [DecidableEq L]
    (h2 : IsUnit ((2 : ℕ) : K)) {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (χ : Isogeny W₁.toAffine W₂.toAffine) (hdeg : χ.degree = 2)
    (h2L : IsUnit ((2 : ℕ) : L)) (hdegL : (χ.baseChange L).degree = 2)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (c : H1 (AbsoluteGaloisGroup K) (Hom.ofIsogeny χ).KerCoeff) :
    degTwoKummerEquiv h2L (χ.baseChange L) hdegL (χ.kerRes τ c) =
      mapModSq (algebraMap K L) (degTwoKummerEquiv h2 χ hdeg c) := by
  let _ : Algebra.IsSeparable χ.fieldPullback.fieldRange W₁.toAffine.FunctionField :=
    (χ.isSeparable_dual_and_self_iff.mpr (by rw [hdeg]; exact h2.ne_zero)).2
  let _ : Algebra.IsSeparable (χ.baseChange L).fieldPullback.fieldRange (W₁⁄L).toAffine.FunctionField :=
    ((χ.baseChange L).isSeparable_dual_and_self_iff.mpr (by rw [hdegL]; exact h2L.ne_zero)).2
  have hcardK : Nat.card (Hom.ofIsogeny χ).KerCoeff = 2 :=
    (χ.natCard_kerCoeff_eq_degree).trans hdeg
  have hcardL : Nat.card (Hom.ofIsogeny (χ.baseChange L)).KerCoeff = 2 :=
    ((χ.baseChange L).natCard_kerCoeff_eq_degree).trans hdegL
  set qK := QuotientGroup.quotientMulEquivOfEq (powerSubgroup_eq_range_powMonoidHom Kˣ 2)
  set x : powerClassQuotient Kˣ 2 := qK.symm (Additive.toMul (degTwoKummerEquiv h2 χ hdeg c))
  have hqx : degTwoKummerEquiv h2 χ hdeg c = Additive.ofMul (qK x) := by
    simp [x]
  have hxK : explicitCoeff1Equiv (AbsoluteGaloisGroup K) (Hom.ofIsogeny χ).KerCoeff
      (equivMu2OfCardTwo h2 hcardK) continuous_of_discreteTopology continuous_of_discreteTopology
      (equivMu2OfCardTwo_smul h2 hcardK) c =
      Multiplicative.toAdd (TauCeti.kummerIso K 2 h2 x) :=
    (degTwoKummerEquiv_apply_eq_iff h2 χ hdeg hcardK c x).mp hqx
  rw [hqx, mapModSq_eq_powerClassMap, degTwoKummerEquiv_apply_eq_iff h2L (χ.baseChange L) hdegL hcardL]
  have hmap_eq : powerClassMap 2 (Units.map (algebraMap K L).toMonoidHom) x =
      powerClassMap 2 (Units.map (algebraMap K L : K →* L)) x := rfl
  rw [hmap_eq, ← TauCeti.explicitMap1_kummerIso 2 τ h2 x, ← hxK]
  have hker_inj : Function.Injective (χ.kerCoeffBaseChange τ) := fun P Q hPQ ↦
    Subtype.ext (pointCoeffBaseChange_injective W₁ τ (congrArg Subtype.val hPQ))
  have hcomp_coeff :
      (equivMu2OfCardTwo h2L hcardL).toAddMonoidHom.comp (χ.kerCoeffBaseChange τ) =
        (kummerCoeffBaseChange 2 τ).comp (equivMu2OfCardTwo h2 hcardK).toAddMonoidHom :=
    AddMonoidHom.ext fun P ↦
      equivMu2OfCardTwo_natural τ h2 h2L hcardK hcardL (χ.kerCoeffBaseChange τ) hker_inj P
  rw [Isogeny.kerRes_eq_explicitMap1]
  change explicitMap1 (AbsoluteGaloisGroup L) (Hom.ofIsogeny (χ.baseChange L)).KerCoeff
      (AbsoluteGaloisGroup L) (KummerCoeff L 2)
      (ContinuousMonoidHom.id _) (equivMu2OfCardTwo h2L hcardL).toAddMonoidHom
      continuous_of_discreteTopology (equivMu2OfCardTwo_smul h2L hcardL)
      (explicitMap1 (AbsoluteGaloisGroup K) (Hom.ofIsogeny χ).KerCoeff
        (AbsoluteGaloisGroup L) (Hom.ofIsogeny (χ.baseChange L)).KerCoeff
        (absoluteGaloisGroupMap τ) (χ.kerCoeffBaseChange τ)
        continuous_of_discreteTopology (χ.kerCoeffBaseChange_smul τ) c) =
    explicitMap1 (AbsoluteGaloisGroup K) (KummerCoeff K 2)
      (AbsoluteGaloisGroup L) (KummerCoeff L 2)
      (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange 2 τ)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul 2 τ)
      (explicitMap1 (AbsoluteGaloisGroup K) (Hom.ofIsogeny χ).KerCoeff
        (AbsoluteGaloisGroup K) (KummerCoeff K 2)
        (ContinuousMonoidHom.id _) (equivMu2OfCardTwo h2 hcardK).toAddMonoidHom
        continuous_of_discreteTopology (equivMu2OfCardTwo_smul h2 hcardK) c)
  apply explicitMap1_explicitMap1_of_comp_eq
  · exact ContinuousMonoidHom.ext fun _ ↦ rfl
  · exact hcomp_coeff

private theorem explicitCoeff1_torsionCast_kummerMap {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] {n m : ℕ} (h : n = m)
    (hn : IsUnit (n : K)) (hm : IsUnit (m : K)) (P : W.toAffine.Point) :
    let e : W.TorsionCoeff n →+[AbsoluteGaloisGroup K] W.TorsionCoeff m :=
      { (AddEquiv.cast (M := fun k : ℕ ↦ W.TorsionCoeff k) h).toAddMonoidHom with
        map_smul' := fun g x ↦ by subst h; rfl }
    explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff n) e continuous_of_discreteTopology
      (W.kummerMap n hn P) = W.kummerMap m hm P := by
  subst h
  change explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff n) (DistribMulActionHom.id _)
    continuous_of_discreteTopology (W.kummerMap n hn P) = W.kummerMap n hm P
  rw [explicitCoeff1_id]
  rfl

/-- **Point formula for `degTwoKummerEquiv`**: if `ψ : W₁ → W₂` is a degree-2 isogeny over `K`
(`2` invertible) with rational 2-torsion kernel point `T = (e, t)`, then `degTwoKummerEquiv`
sends `ψ.dual.kummerMap P` to the square class of `W₁.twoDescentUnit hT hψ P`. -/
theorem degTwoKummerEquiv_dual_kummerMap {K : Type*} [Field K] [DecidableEq K]
    (h2 : IsUnit ((2 : ℕ) : K)) {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (ψ : Isogeny W₁.toAffine W₂.toAffine) (hdeg : ψ.degree = 2)
    (hdeg' : ψ.dual.degree = 2)
    [Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W₂.toAffine.FunctionField]
    {e t : K} (hT : W₁.toAffine.Nonsingular e t)
    (hψ : W₁.toAffine.polynomialY.evalEval e t = 0)
    (hker : (Hom.ofIsogeny ψ).pointMap (.some e t hT) = 0)
    (P : W₁.toAffine.Point) :
    degTwoKummerEquiv h2 ψ.dual hdeg' (ψ.dual.kummerMap P) =
      Additive.ofMul (QuotientGroup.mk (W₁.twoDescentUnit hT hψ P)) := by
  classical
  have _ : Algebra.IsSeparable ψ.fieldPullback.fieldRange W₁.toAffine.FunctionField :=
    (ψ.isSeparable_dual_and_self_iff.mpr (by rw [hdeg]; exact h2.ne_zero)).2
  have hcard : Nat.card (Hom.ofIsogeny ψ).KerCoeff = 2 :=
    (ψ.natCard_kerCoeff_eq_degree).trans hdeg
  have hcard_dual : Nat.card (Hom.ofIsogeny ψ.dual).KerCoeff = 2 :=
    (ψ.dual.natCard_kerCoeff_eq_degree).trans hdeg'
  change degTwoKummerEquiv h2 ψ.dual hdeg' (ψ.dual.kummerMap P) =
    Additive.ofMul
      (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_eq_range_powMonoidHom Kˣ 2)
        (QuotientGroup.mk (W₁.twoDescentUnit hT hψ P)))
  rw [degTwoKummerEquiv_apply_eq_iff h2 ψ.dual hdeg' hcard_dual, TauCeti.kummerIso_mk]
  have hdegUnit : IsUnit (ψ.degree : K) := by rw [hdeg]; exact h2
  rw [← ψ.explicitCoeff1_torsionCoeffToDualKerCoeff_kummerMap hdegUnit P]
  rw [← explicitCoeff1_torsionCast_kummerMap W₁ hdeg.symm h2 hdegUnit P]
  -- Compose the three coefficient maps `W₁[2] → W₁[deg ψ] → W₂[ψ̂] → μ₂` and match `twoTorsionCharacter`
  let castMap : W₁.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] W₁.TorsionCoeff ψ.degree :=
    { (AddEquiv.cast (M := fun k : ℕ ↦ W₁.TorsionCoeff k) hdeg.symm).toAddMonoidHom with
      map_smul' := fun g x ↦ by
        have : ∀ {m : ℕ} (hm : 2 = m) (x : W₁.TorsionCoeff 2),
            AddEquiv.cast (M := fun k : ℕ ↦ W₁.TorsionCoeff k) hm (g • x) =
              g • AddEquiv.cast (M := fun k : ℕ ↦ W₁.TorsionCoeff k) hm x := by
          intro m hm; subst hm; intro _; rfl
        exact this hdeg.symm x }
  let muMap : (Hom.ofIsogeny ψ.dual).KerCoeff →+[AbsoluteGaloisGroup K] KummerCoeff K 2 :=
    { (equivMu2OfCardTwo h2 hcard_dual).toAddMonoidHom with
      map_smul' := equivMu2OfCardTwo_smul h2 hcard_dual }
  have hcomp_eq : muMap.comp (ψ.torsionCoeffToDualKerCoeff.comp castMap) =
      W₁.twoTorsionCharacter hT hψ h2 := by
    apply DistribMulActionHom.ext
    intro S
    -- Both sides take values in `{0, mu2NegOne}`, so it suffices to check their zero sets agree
    have hTmem : W₁.basePointCoeff (.some e t hT) ∈
        ((Hom.ofIsogeny ψ).pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker := by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, Hom.pointCoeffMap_basePointCoeff, hker,
        _root_.map_zero]
    let Tker : (Hom.ofIsogeny ψ).KerCoeff := ⟨W₁.basePointCoeff (.some e t hT), hTmem⟩
    have hTker_ne : Tker ≠ 0 := fun h0 ↦
      Affine.Point.some_ne_zero hT <| W₁.basePointCoeff_injective <| by
        simpa [Tker] using congrArg Subtype.val h0
    have hker_all : ∀ x : (Hom.ofIsogeny ψ).KerCoeff, x = 0 ∨ x = Tker := by
      obtain ⟨m₀, hm₀, hall⟩ := exists_unique_ne_zero_of_natCard_eq_two hcard
      have hm₀_eq : Tker = m₀ := (hall Tker).resolve_left hTker_ne
      exact fun x ↦ hm₀_eq ▸ hall x
    have hcast_val : ((castMap S : W₁.TorsionCoeff ψ.degree) : W₁.PointCoeff) = (S : W₁.PointCoeff) := by
      have : ∀ {m : ℕ} (hm : 2 = m) (S : W₁.TorsionCoeff 2),
          ((AddEquiv.cast (M := fun k : ℕ ↦ W₁.TorsionCoeff k) hm S : W₁.TorsionCoeff m) :
            W₁.PointCoeff) = (S : W₁.PointCoeff) := by
        intro m hm; subst hm; intro _; rfl
      exact this hdeg.symm S
    have hzero_iff :
        muMap (ψ.torsionCoeffToDualKerCoeff (castMap S)) = 0 ↔
          W₁.twoTorsionCharacter hT hψ h2 S = 0 := by
      rw [W₁.twoTorsionCharacter_eq_zero_iff hT hψ h2]
      change equivMu2OfCardTwo h2 hcard_dual (ψ.torsionCoeffToDualKerCoeff (castMap S)) = 0 ↔ _
      rw [map_eq_zero_iff _ (equivMu2OfCardTwo h2 hcard_dual).injective, ← Subtype.val_inj,
        ZeroMemClass.coe_zero, Isogeny.coe_torsionCoeffToDualKerCoeff, hcast_val]
      constructor
      · intro h0
        have hx : (S : W₁.PointCoeff) ∈
            ((Hom.ofIsogeny ψ).pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker := h0
        rcases hker_all ⟨(S : W₁.PointCoeff), hx⟩ with h | h
        · left; exact congrArg Subtype.val h
        · right; exact congrArg Subtype.val h
      · rintro (h | h)
        · rw [h, _root_.map_zero]
        · rw [h]; exact hTmem
    rcases eq_zero_or_eq_mu2NegOne (muMap (ψ.torsionCoeffToDualKerCoeff (castMap S))) with hL | hL <;>
      rcases eq_zero_or_eq_mu2NegOne (W₁.twoTorsionCharacter hT hψ h2 S) with hR | hR
    · exact hL.trans hR.symm
    · exfalso
      let _ : Invertible (2 : K) := (by simpa using h2 : IsUnit (2 : K)).invertible
      exact mu2NegOne_ne_zero (hR.symm.trans (hzero_iff.mp hL))
    · exfalso
      let _ : Invertible (2 : K) := (by simpa using h2 : IsUnit (2 : K)).invertible
      exact mu2NegOne_ne_zero (hL.symm.trans (hzero_iff.mpr hR))
    · exact hL.trans hR.symm
  have hstep : explicitCoeff1Equiv (AbsoluteGaloisGroup K) (Hom.ofIsogeny ψ.dual).KerCoeff
      (equivMu2OfCardTwo h2 hcard_dual) continuous_of_discreteTopology
      continuous_of_discreteTopology (equivMu2OfCardTwo_smul h2 hcard_dual)
      (explicitCoeff1 _ _ ψ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology
        (explicitCoeff1 _ _ castMap continuous_of_discreteTopology (W₁.kummerMap 2 h2 P))) =
      explicitCoeff1 _ _ (W₁.twoTorsionCharacter hT hψ h2) continuous_of_discreteTopology
        (W₁.kummerMap 2 h2 P) := by
    rw [explicitCoeff1Equiv_apply]
    change explicitCoeff1 _ _ muMap continuous_of_discreteTopology
      (explicitCoeff1 _ _ ψ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology
        (explicitCoeff1 _ _ castMap continuous_of_discreteTopology (W₁.kummerMap 2 h2 P))) = _
    rw [← hcomp_eq,
      explicitCoeff1_comp _ _ (ψ.torsionCoeffToDualKerCoeff.comp castMap) muMap
        continuous_of_discreteTopology continuous_of_discreteTopology,
      AddMonoidHom.comp_apply,
      explicitCoeff1_comp _ _ castMap ψ.torsionCoeffToDualKerCoeff
        continuous_of_discreteTopology continuous_of_discreteTopology,
      AddMonoidHom.comp_apply]
  rw [hstep]
  exact W₁.explicitCoeff1_twoTorsionCharacter_kummerMap hT hψ h2 P

private theorem degTwoKummerEquiv_kummerMap_of_eq {K : Type*} [Field K] [DecidableEq K]
    (h2 : IsUnit ((2 : ℕ) : K)) {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    {χ₁ χ₂ : Isogeny W₁.toAffine W₂.toAffine} (heq : χ₁ = χ₂) (hdeg₁ : χ₁.degree = 2)
    (hdeg₂ : χ₂.degree = 2)
    [Algebra.IsSeparable χ₁.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    [Algebra.IsSeparable χ₂.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (P : W₂.toAffine.Point) :
    degTwoKummerEquiv h2 χ₁ hdeg₁ (χ₁.kummerMap P) =
      degTwoKummerEquiv h2 χ₂ hdeg₂ (χ₂.kummerMap P) := by
  subst heq
  rfl

theorem isUnit_two_of_ratAlgebra (L : Type*) [Field L] [Algebra ℚ L] :
    IsUnit ((2 : ℕ) : L) := by
  have h2Q : IsUnit ((2 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_natCast] using h2Q.map (algebraMap ℚ L)

theorem intCast_ne_zero_of_ratAlgebra {L : Type*} [Field L] [Algebra ℚ L] {n : ℤ}
    (hn : n ≠ 0) : (n : L) ≠ 0 := by
  have : (n : L) = algebraMap ℚ L (n : ℚ) := by simp
  rw [this]
  exact (map_ne_zero (algebraMap ℚ L)).mpr (Int.cast_ne_zero.mpr hn)

/-- **Global 2-isogeny Kummer isomorphism over `ℚ`**:
`H¹(G_ℚ, E'[φ̂]) ≃+ Additive (ℚˣ ⧸ (ℚˣ)²)`. -/
noncomputable def twoIsogenyKummerEquivQ (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny (twoIsogeny a b hb hd).dual).KerCoeff ≃+
      Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) :=
  letI := isElliptic_twoTorsionCurveQ hb hd
  letI := isElliptic_twoIsogenyTarget hb hd
  degTwoKummerEquiv (isUnit_iff_ne_zero.mpr (by norm_num)) (twoIsogeny a b hb hd).dual
    (by rw [Isogeny.degree_dual, degree_twoIsogeny])

theorem degree_twoIsogeny_dual_baseChange (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (L : Type*) [Field L] [Algebra ℚ L] [DecidableEq L] :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    ((twoIsogeny a b hb hd).dual.baseChange L).degree = 2 := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  exact (Isogeny.degree_map (twoIsogeny a b hb hd).dual (algebraMap ℚ L)).trans
    (by rw [Isogeny.degree_dual, degree_twoIsogeny])

/-- **General 2-isogeny Kummer isomorphism over any `ℚ`-algebra field `L`**:
`H¹(G_L, E'[φ̂_L]) ≃+ Additive (Lˣ ⧸ (Lˣ)²)`. -/
noncomputable def twoIsogenyKummerEquiv (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (L : Type*) [Field L] [Algebra ℚ L] [DecidableEq L] :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    H1 (AbsoluteGaloisGroup L)
        (Hom.ofIsogeny ((twoIsogeny a b hb hd).dual.baseChange L)).KerCoeff ≃+
      Additive (Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) :=
  letI := isElliptic_twoTorsionCurveQ hb hd
  letI := isElliptic_twoIsogenyTarget hb hd
  degTwoKummerEquiv (isUnit_two_of_ratAlgebra L)
    ((twoIsogeny a b hb hd).dual.baseChange L)
    (degree_twoIsogeny_dual_baseChange a b hb hd L)

/-- **Point formula for `twoIsogenyKummerEquiv`**: over any `ℚ`-algebra field `L`,
`twoIsogenyKummerEquiv` sends the local Kummer class of `P ∈ E_{a,b}(L)` to the square class of
`twoDescentUnit P` (`O ↦ 1`, `(0, 0) ↦ b`, `(x, y) ↦ x`). -/
theorem twoIsogenyKummerEquiv_kummerMap (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (L : Type*) [Field L] [Algebra ℚ L] [DecidableEq L]
    (P : ((twoTorsionCurveQ a b).baseChange L).toAffine.Point) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    letI : Algebra.IsSeparable ((twoIsogeny a b hb hd).dual.baseChange L).fieldPullback.fieldRange
        ((twoIsogenyTarget a b).baseChange L).toAffine.FunctionField :=
      (((twoIsogeny a b hb hd).dual.baseChange L).isSeparable_dual_and_self_iff.mpr (by
        rw [degree_twoIsogeny_dual_baseChange a b hb hd L]
        exact (isUnit_two_of_ratAlgebra L).ne_zero)).2
    twoIsogenyKummerEquiv a b hb hd L (((twoIsogeny a b hb hd).dual.baseChange L).kummerMap P) =
      Additive.ofMul (QuotientGroup.mk (((twoTorsionCurveQ a b).baseChange L).twoDescentUnit
        (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
        (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b) P)) := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  have h2L : IsUnit ((2 : ℕ) : L) := isUnit_two_of_ratAlgebra L
  have hbL : (b : L) ≠ 0 := intCast_ne_zero_of_ratAlgebra hb
  have hdegL : ((twoIsogeny a b hb hd).baseChange L).degree = 2 :=
    (Isogeny.degree_map (twoIsogeny a b hb hd) (algebraMap ℚ L)).trans (degree_twoIsogeny a b hb hd)
  have hdegL_dual : (((twoIsogeny a b hb hd).baseChange L).dual).degree = 2 := by
    rw [Isogeny.degree_dual, hdegL]
  have _ : Algebra.IsSeparable
      (((twoIsogeny a b hb hd).baseChange L).dual).fieldPullback.fieldRange
      ((twoIsogenyTarget a b).baseChange L).toAffine.FunctionField :=
    (((twoIsogeny a b hb hd).baseChange L).isSeparable_dual_and_self_iff.mpr
      (by rw [hdegL]; exact h2L.ne_zero)).1
  have hdual_eq : (twoIsogeny a b hb hd).dual.baseChange L =
      ((twoIsogeny a b hb hd).baseChange L).dual :=
    Isogeny.dual_map (twoIsogeny a b hb hd) (algebraMap ℚ L)
  rw [twoIsogenyKummerEquiv,
    degTwoKummerEquiv_kummerMap_of_eq h2L hdual_eq
      (degree_twoIsogeny_dual_baseChange a b hb hd L) hdegL_dual]
  exact degTwoKummerEquiv_dual_kummerMap h2L ((twoIsogeny a b hb hd).baseChange L) hdegL hdegL_dual
    (nonsingular_zero_twoTorsionCurveQ_baseChange a b hbL)
    (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b)
    (pointMap_twoIsogeny_baseChange_zero a b hb hd) P

/-- **Naturality of `twoIsogenyKummerEquiv` under restriction**: for any `ℚ`-algebra field `L`
(in particular every completion `v.Completion` of `ℚ`) and `τ : ℚˢ →ₐ[ℚ] Lˢ`,
`twoIsogenyKummerEquiv L (φ.dual.kerRes τ c) = mapModSq (algebraMap ℚ L) (twoIsogenyKummerEquivQ c)`. -/
theorem twoIsogenyKummerEquiv_kerRes (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (L : Type*) [Field L] [Algebra ℚ L] [DecidableEq L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L)
    (c : letI := isElliptic_twoTorsionCurveQ hb hd
      letI := isElliptic_twoIsogenyTarget hb hd
      H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny (twoIsogeny a b hb hd).dual).KerCoeff) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    twoIsogenyKummerEquiv a b hb hd L ((twoIsogeny a b hb hd).dual.kerRes τ c) =
      mapModSq (algebraMap ℚ L) (twoIsogenyKummerEquivQ a b hb hd c) := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  exact degTwoKummerEquiv_kerRes (isUnit_iff_ne_zero.mpr (by norm_num))
    (twoIsogeny a b hb hd).dual (by rw [Isogeny.degree_dual, degree_twoIsogeny])
    (isUnit_two_of_ratAlgebra L) (degree_twoIsogeny_dual_baseChange a b hb hd L) τ c

end KummerEquiv

/-! ### 4. Homogeneous-space quartic characterization -/

section QuarticCharacterization

/-- **Exact homogeneous-space characterization**: over any `ℚ`-algebra field `L`, a square class
`[d] ∈ Lˣ ⧸ (Lˣ)²` lies in the image of `twoDescentUnit` on `E_{a,b}(L)` if and only if the
quartic `N² = d M⁴ + a M² e² + (b / d) e⁴` has a solution `(M, e, N)` in `L` with
`M ≠ 0 ∨ e ≠ 0`. -/
theorem mem_range_twoDescentUnit_iff_exists_quartic {L : Type*} [Field L] [Algebra ℚ L]
    [DecidableEq L] (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (d : Lˣ) :
    (QuotientGroup.mk d : Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) ∈
      Set.range (fun P : ((twoTorsionCurveQ a b).baseChange L).toAffine.Point ↦
        (QuotientGroup.mk (((twoTorsionCurveQ a b).baseChange L).twoDescentUnit
          (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
          (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b) P) :
          Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range)) ↔
      ∃ M e N : L, (M ≠ 0 ∨ e ≠ 0) ∧
        N ^ 2 = (d : L) * M ^ 4 + (a : L) * M ^ 2 * e ^ 2 + ((b : L) / (d : L)) * e ^ 4 := by
  have hbL : (b : L) ≠ 0 := intCast_ne_zero_of_ratAlgebra hb
  have hdL : (d : L) ≠ 0 := d.ne_zero
  have hdiscL : (a : L) ^ 2 - 4 * (b : L) ≠ 0 := by
    have := intCast_ne_zero_of_ratAlgebra (L := L) hd
    push_cast at this
    exact this
  have h2L : (2 : L) ≠ 0 := by
    have := (isUnit_two_of_ratAlgebra L).ne_zero
    simpa using this
  have hmk_eq : ∀ u : Lˣ,
      (QuotientGroup.mk u : Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) = QuotientGroup.mk d ↔
        ∃ v : Lˣ, u = d * v ^ 2 := by
    intro u
    rw [QuotientGroup.eq]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v⁻¹, ?_⟩
      have h1 : (v : Lˣ) ^ 2 = u⁻¹ * d := hv
      calc u = d * (u⁻¹ * d)⁻¹ := by group
        _ = d * (v ^ 2)⁻¹ := by rw [← h1]
        _ = d * (v⁻¹) ^ 2 := by group
    · rintro ⟨v, rfl⟩
      refine ⟨v⁻¹, ?_⟩
      change (v⁻¹) ^ 2 = (d * v ^ 2)⁻¹ * d
      group
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨u, hu⟩ := (hmk_eq _).mp hP
    have hu_val : (((twoTorsionCurveQ a b).baseChange L).twoDescentUnit
        (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
        (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b) P : L) =
        (d : L) * (u : L) ^ 2 := by
      simpa using congrArg Units.val hu
    rcases P with _ | ⟨x, y, hxy⟩
    · rw [← Affine.Point.zero_def, WeierstrassCurve.twoDescentUnit_zero, Units.val_one] at hu_val
      refine ⟨1, 0, (u : L)⁻¹, Or.inl one_ne_zero, ?_⟩
      have hu0 : (u : L) ≠ 0 := u.ne_zero
      have hinv : ((u : L)⁻¹) ^ 2 = (d : L) := by
        rw [inv_pow, inv_eq_iff_eq_inv]
        calc (u : L) ^ 2 = (d : L)⁻¹ * ((d : L) * (u : L) ^ 2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hdL, one_mul]
          _ = (d : L)⁻¹ := by rw [← hu_val, mul_one]
      rw [hinv]
      ring
    · by_cases hx : x = 0
      · rw [WeierstrassCurve.coe_twoDescentUnit_some_of_eq _ _ _ hxy hx,
          neg_evalEval_polynomialX_zero_twoTorsionCurveQ_baseChange] at hu_val
        refine ⟨0, 1, (u : L), Or.inr one_ne_zero, ?_⟩
        simp only [zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), one_pow,
          mul_zero, add_zero, zero_add, mul_one]
        rw [hu_val, mul_div_cancel_left₀ _ hdL]
      · rw [WeierstrassCurve.coe_twoDescentUnit_some_of_ne _ _ _ hxy hx, sub_zero] at hu_val
        have heq : y ^ 2 = x ^ 3 + (a : L) * x ^ 2 + (b : L) * x :=
          (equation_twoTorsionCurveQ_baseChange_iff a b x y).mp hxy.1
        have hu0 : (u : L) ≠ 0 := u.ne_zero
        refine ⟨(u : L), 1, y / ((d : L) * (u : L)), Or.inl hu0, ?_⟩
        rw [hu_val] at heq
        have hdu2 : ((d : L) * (u : L)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hdL hu0)
        rw [div_pow, div_eq_iff hdu2]
        calc y ^ 2 = ((d : L) * (u : L) ^ 2) ^ 3 + (a : L) * ((d : L) * (u : L) ^ 2) ^ 2 +
              (b : L) * ((d : L) * (u : L) ^ 2) := heq
          _ = ((d : L) * (u : L) ^ 4 + (a : L) * (u : L) ^ 2 * 1 ^ 2) * ((d : L) * (u : L)) ^ 2 +
              ((b : L) / (d : L)) * 1 ^ 4 * ((d : L) * (u : L)) ^ 2 := by
            have hbd : (b : L) / (d : L) * (d : L) ^ 2 = (b : L) * (d : L) := by
              rw [sq, ← mul_assoc, div_mul_cancel₀ _ hdL]
            linear_combination -(u : L) ^ 2 * hbd
          _ = ((d : L) * (u : L) ^ 4 + (a : L) * (u : L) ^ 2 * 1 ^ 2 +
                ((b : L) / (d : L)) * 1 ^ 4) * ((d : L) * (u : L)) ^ 2 := by ring
  · rintro ⟨M, e, N, hne, hq⟩
    by_cases he : e = 0
    · have hM : M ≠ 0 := hne.resolve_right (not_not.mpr he)
      rw [he] at hq
      have hq' : N ^ 2 = (d : L) * M ^ 4 := by
        simpa [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0)] using hq
      have hM4 : M ^ 4 ≠ 0 := pow_ne_zero 4 hM
      have hd_eq : (d : L) = (N / M ^ 2) ^ 2 := by
        rw [div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, eq_div_iff hM4, hq']
      have hv0 : N / M ^ 2 ≠ 0 := fun h0 ↦ hdL (by rw [hd_eq, h0]; norm_num)
      refine ⟨0, (hmk_eq _).mpr ⟨(Units.mk0 (N / M ^ 2) hv0)⁻¹, Units.ext ?_⟩⟩
      simp only [WeierstrassCurve.twoDescentUnit_zero, Units.val_one, Units.val_mul,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [hd_eq, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hv0)]
    · by_cases hM : M = 0
      · rw [hM] at hq
        have hq' : N ^ 2 = ((b : L) / (d : L)) * e ^ 4 := by
          simpa [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0)] using hq
        have he4 : e ^ 4 ≠ 0 := pow_ne_zero 4 he
        have hbd : (b : L) / (d : L) = (N / e ^ 2) ^ 2 := by
          rw [div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, eq_div_iff he4, hq']
        have hv0 : N / e ^ 2 ≠ 0 := fun h0 ↦
          div_ne_zero hbL hdL (by rw [hbd, h0]; norm_num)
        refine ⟨.some 0 0 (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb)),
          (hmk_eq _).mpr ⟨Units.mk0 (N / e ^ 2) hv0, Units.ext ?_⟩⟩
        rw [WeierstrassCurve.coe_twoDescentUnit_some_of_eq _ _ _ _ rfl,
          neg_evalEval_polynomialX_zero_twoTorsionCurveQ_baseChange]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
        rw [← hbd, mul_div_cancel₀ _ hdL]
      · set x : L := (d : L) * (M / e) ^ 2
        set y : L := (d : L) * M * N / e ^ 3
        have hx0 : x ≠ 0 := mul_ne_zero hdL (pow_ne_zero 2 (div_ne_zero hM he))
        have heq_alg : y ^ 2 = x ^ 3 + (a : L) * x ^ 2 + (b : L) * x := by
          have hq' : (d : L) * N ^ 2 = (d : L) ^ 2 * M ^ 4 + (d : L) * (a : L) * M ^ 2 * e ^ 2 +
              (b : L) * e ^ 4 := by
            calc (d : L) * N ^ 2
                = (d : L) * ((d : L) * M ^ 4 + (a : L) * M ^ 2 * e ^ 2 + ((b : L) / (d : L)) * e ^ 4) := by
                  rw [hq]
              _ = (d : L) ^ 2 * M ^ 4 + (d : L) * (a : L) * M ^ 2 * e ^ 2 + (b : L) * e ^ 4 := by
                  rw [mul_add, mul_add, ← mul_assoc (d : L) ((b : L) / (d : L)), mul_div_cancel₀ _ hdL]
                  ring
          have he6 : e ^ 6 ≠ 0 := pow_ne_zero 6 he
          apply mul_right_cancel₀ he6
          have hx_e2 : x * e ^ 2 = (d : L) * M ^ 2 := by
            simp only [x, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 he)]
          have hy_e3 : y * e ^ 3 = (d : L) * M * N := by
            simp only [y, div_mul_cancel₀ _ (pow_ne_zero 3 he)]
          calc y ^ 2 * e ^ 6 = (y * e ^ 3) ^ 2 := by ring
            _ = (d : L) ^ 2 * M ^ 2 * N ^ 2 := by rw [hy_e3]; ring
            _ = (d : L) * M ^ 2 * ((d : L) * N ^ 2) := by ring
            _ = (d : L) * M ^ 2 * ((d : L) ^ 2 * M ^ 4 + (d : L) * (a : L) * M ^ 2 * e ^ 2 +
                  (b : L) * e ^ 4) := by rw [hq']
            _ = (x * e ^ 2) ^ 3 + (a : L) * (x * e ^ 2) ^ 2 * e ^ 2 +
                  (b : L) * (x * e ^ 2) * e ^ 4 := by rw [hx_e2]; ring
            _ = (x ^ 3 + (a : L) * x ^ 2 + (b : L) * x) * e ^ 6 := by ring
        have heq : ((twoTorsionCurveQ a b).baseChange L).toAffine.Equation x y :=
          (equation_twoTorsionCurveQ_baseChange_iff a b x y).mpr heq_alg
        have hxy : ((twoTorsionCurveQ a b).baseChange L).toAffine.Nonsingular x y := by
          rw [Affine.nonsingular_iff]
          refine ⟨heq, ?_⟩
          by_cases hy0 : y = 0
          · left
            simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map,
              map_zero, eq_intCast, map_intCast, zero_mul]
            intro hpx
            have hquad : x ^ 2 + (a : L) * x + (b : L) = 0 := by
              have : x * (x ^ 2 + (a : L) * x + (b : L)) = 0 := by
                rw [hy0] at heq_alg; linear_combination -heq_alg
              exact (mul_eq_zero.mp this).resolve_left hx0
            have hlin : 2 * x + (a : L) = 0 := by
              have : x * (2 * x + (a : L)) = 0 := by linear_combination -hpx - hquad
              exact (mul_eq_zero.mp this).resolve_left hx0
            apply hdiscL
            linear_combination (2 * x + (a : L)) * hlin - 4 * hquad
          · right
            simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map,
              map_zero, zero_mul, sub_zero]
            intro hy
            apply hy0
            have : (2 : L) * y = 0 := by linear_combination hy
            exact (mul_eq_zero.mp this).resolve_left h2L
        refine ⟨.some x y hxy, (hmk_eq _).mpr ⟨Units.mk0 (M / e) (div_ne_zero hM he), Units.ext ?_⟩⟩
        rw [WeierstrassCurve.coe_twoDescentUnit_some_of_ne _ _ _ hxy hx0, sub_zero]
        simp [x]

/-- **Selmer membership for `twoIsogeny` via local quartics**: a class `c ∈ H¹(G_ℚ, E'[φ̂])`
corresponding to `[d] ∈ ℚˣ ⧸ (ℚˣ)²` lies in `Sel_φ̂` if and only if for every place `v` of `ℚ`,
the quartic `N² = d M⁴ + a M² e² + (b / d) e⁴` has a nontrivial solution in `v.Completion`. -/
theorem mem_selmerGroup_twoIsogeny_iff (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (c : letI := isElliptic_twoTorsionCurveQ hb hd
      letI := isElliptic_twoIsogenyTarget hb hd
      H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny (twoIsogeny a b hb hd).dual).KerCoeff)
    (d : ℚˣ) (hcd : twoIsogenyKummerEquivQ a b hb hd c = Additive.ofMul (QuotientGroup.mk d)) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    c ∈ (twoIsogeny a b hb hd).dual.selmerGroup τ ↔
      ∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = algebraMap ℚ v.Completion (d : ℚ) * M ^ 4 +
            (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / algebraMap ℚ v.Completion (d : ℚ)) * e ^ 4 := by
  classical
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  have h2Q : IsUnit ((2 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have _ : Algebra.IsSeparable (twoIsogeny a b hb hd).dual.fieldPullback.fieldRange
      (twoIsogenyTarget a b).toAffine.FunctionField :=
    ((twoIsogeny a b hb hd).isSeparable_dual_and_self_iff.mpr (by
      rw [degree_twoIsogeny]; exact h2Q.ne_zero)).1
  rw [(twoIsogeny a b hb hd).dual.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap τ]
  refine forall_congr' fun v ↦ ?_
  have _ : Algebra.IsSeparable
      ((twoIsogeny a b hb hd).dual.baseChange v.Completion).fieldPullback.fieldRange
      ((twoIsogenyTarget a b).baseChange v.Completion).toAffine.FunctionField :=
    (((twoIsogeny a b hb hd).dual.baseChange v.Completion).isSeparable_dual_and_self_iff.mpr (by
      rw [show ((twoIsogeny a b hb hd).dual.baseChange v.Completion).degree = 2 from
        (Isogeny.degree_map _ _).trans (by rw [Isogeny.degree_dual, degree_twoIsogeny])]
      exact (isUnit_two_of_ratAlgebra v.Completion).ne_zero)).2
  let eV := twoIsogenyKummerEquiv a b hb hd v.Completion
  let dV : v.Completionˣ := Units.map (algebraMap ℚ v.Completion : ℚ →* v.Completion) d
  have hres : eV ((twoIsogeny a b hb hd).dual.kerRes (τ v) c) =
      Additive.ofMul (QuotientGroup.mk dV) := by
    rw [twoIsogenyKummerEquiv_kerRes a b hb hd v.Completion (τ v) c, hcd, mapModSq_mk]
    rfl
  have hiff : (twoIsogeny a b hb hd).dual.kerRes (τ v) c ∈
      ((twoIsogeny a b hb hd).dual.baseChange v.Completion).kummerMap.range ↔
      (QuotientGroup.mk dV : v.Completionˣ ⧸ (powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range) ∈
        Set.range (fun P : ((twoTorsionCurveQ a b).baseChange v.Completion).toAffine.Point ↦
          (QuotientGroup.mk (((twoTorsionCurveQ a b).baseChange v.Completion).twoDescentUnit
            (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
            (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b) P) :
            v.Completionˣ ⧸ (powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range)) := by
    constructor
    · rintro ⟨P, hP⟩
      refine ⟨P, ?_⟩
      have h1 := congrArg eV hP
      rw [hres, twoIsogenyKummerEquiv_kummerMap a b hb hd v.Completion P] at h1
      exact Additive.ofMul.injective h1
    · rintro ⟨P, hP⟩
      refine ⟨P, eV.injective ?_⟩
      dsimp only at hP
      rw [hres, twoIsogenyKummerEquiv_kummerMap a b hb hd v.Completion P, hP]
  rw [hiff, mem_range_twoDescentUnit_iff_exists_quartic (L := v.Completion) a b hb hd dV]
  rfl

end QuarticCharacterization

/-! ### 5. Valuation theorem `d ∣ b`, `squarefreeRep`, Selmer bound, and local obstructions -/

section ValuationAndSelmerBound

/-- The additive `v`-adic valuation `-WithZero.log (Valued.v x) : ℤ` on `v.adicCompletion ℚ`. -/
noncomputable abbrev padicValAt (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) : ℤ :=
  -WithZero.log (Valued.v x)

section LocalValuation

private theorem valued_intCast_eq_natAbs (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    Valued.v (n : v.adicCompletion ℚ) = Valued.v (n.natAbs : v.adicCompletion ℚ) := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    simp
  · have : (n : v.adicCompletion ℚ) = -((n.natAbs : ℕ) : v.adicCompletion ℚ) := by
      exact_mod_cast h
    rw [this, Valuation.map_neg]

private theorem valued_intCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    Valued.v (n : v.adicCompletion ℚ) ≤ 1 := by
  rw [valued_intCast_eq_natAbs, valued_natCast]
  have h2 : (n.natAbs : ℚ) = algebraMap (𝓞 ℚ) ℚ (n.natAbs : 𝓞 ℚ) := by simp
  rw [h2, HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one _

private theorem valued_intCast_place_eq_one {p : ℕ} (hp : p.Prime) {n : ℤ} (hndvd : ¬ (p : ℤ) ∣ n) :
    Valued.v (n : (place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ) = 1 := by
  rw [valued_intCast_eq_natAbs, valued_natCast]
  have h2 : (n.natAbs : ℚ) = algebraMap (𝓞 ℚ) ℚ (n.natAbs : 𝓞 ℚ) := by simp
  rw [h2, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  apply hndvd
  have hdvd : p ∣ n.natAbs := (natCast_mem_place_iff (⟨p, hp⟩ : Nat.Primes)).mp hmem
  exact Int.natCast_dvd.mpr hdvd

private theorem valued_intCast_place_of_squarefree_dvd {p : ℕ} (hp : p.Prime) {d : ℤ}
    (hsq : Squarefree d) (hdvd : (p : ℤ) ∣ d) :
    Valued.v (d : (place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hpk : ¬ (p : ℤ) ∣ k := by
    intro h
    obtain ⟨m, rfl⟩ := h
    have hunit := hsq (p : ℤ) ⟨m, by ring⟩
    exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hunit)
  rw [Int.cast_mul, map_mul, valued_intCast_place_eq_one hp hpk, mul_one]
  simpa using valued_natCast_place (⟨p, hp⟩ : Nat.Primes)

/-- **10-line valuation theorem**: for any prime `p` with `¬ (p : ℤ) ∣ b` and any local point
`P ∈ E_{a,b}(ℚ_p)`, the `p`-adic valuation of `twoDescentUnit P` is even. -/
theorem even_padicVal_twoDescentUnit_of_not_dvd {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpb : ¬ (p : ℤ) ∣ b)
    [DecidableEq ((place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ)]
    (P : ((twoTorsionCurveQ a b).baseChange ((place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ)).toAffine.Point) :
    Even (padicValAt (place (⟨p, hp⟩ : Nat.Primes))
      ((((twoTorsionCurveQ a b).baseChange
          ((place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ)).twoDescentUnit
        (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
        (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b) P :
        (place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ))) := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let v := place (⟨p, hp⟩ : Nat.Primes)
  let K := v.adicCompletion ℚ
  have hvb : Valued.v (b : K) = 1 := valued_intCast_place_eq_one hp hpb
  have hva : Valued.v (a : K) ≤ 1 := valued_intCast_le_one v a
  rcases P with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, WeierstrassCurve.twoDescentUnit_zero, Units.val_one]
    simp [padicValAt]
  · by_cases hx : x = 0
    · rw [WeierstrassCurve.coe_twoDescentUnit_some_of_eq _ _ _ hxy hx,
        neg_evalEval_polynomialX_zero_twoTorsionCurveQ_baseChange]
      simp [padicValAt, hvb]
    · rw [WeierstrassCurve.coe_twoDescentUnit_some_of_ne _ _ _ hxy hx, sub_zero]
      have heq : y ^ 2 = x * (x ^ 2 + (a : K) * x + (b : K)) := by
        have h := (equation_twoTorsionCurveQ_baseChange_iff (L := K) a b x y).mp hxy.1
        linear_combination h
      have hvx0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      set m : ℤ := WithZero.log (Valued.v x)
      have hvx_eq : Valued.v x = WithZero.exp m := (WithZero.exp_log hvx0).symm
      -- Show `Even m`, which gives `Even (-m) = Even (padicValAt v x)`
      suffices hm : Even m by
        simpa [padicValAt, m] using hm.neg
      rcases lt_trichotomy m 0 with hm_lt | hm_eq | hm_gt
      · -- `Valued.v x < 1`: then `Valued.v (x² + ax) < 1 = Valued.v b`
        have hvx_lt : Valued.v x < 1 := by
          rw [hvx_eq, ← WithZero.exp_zero, WithZero.exp_lt_exp]; exact hm_lt
        have hvx2_lt : Valued.v (x ^ 2) < 1 := by
          rw [map_pow, hvx_eq, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          simp only [two_nsmul]; omega
        have hvax_lt : Valued.v ((a : K) * x) < 1 := by
          rw [map_mul]
          exact (mul_le_mul_of_nonneg_right hva zero_le).trans_lt (by simpa using hvx_lt)
        have hsum_lt : Valued.v (x ^ 2 + (a : K) * x) < Valued.v (b : K) := by
          rw [hvb]
          exact (Valuation.map_add _ _ _).trans_lt (max_lt hvx2_lt hvax_lt)
        have hquad : Valued.v (x ^ 2 + (a : K) * x + (b : K)) = 1 := by
          rw [Valuation.map_add_eq_of_lt_right _ hsum_lt, hvb]
        have hy2 : Valued.v (y ^ 2) = WithZero.exp m := by
          rw [heq, map_mul, hquad, mul_one, hvx_eq]
        have hy0 : Valued.v y ≠ 0 := fun h0 ↦ by
          rw [map_pow, h0, zero_pow (by norm_num)] at hy2
          exact WithZero.exp_ne_zero hy2.symm
        set n : ℤ := WithZero.log (Valued.v y)
        have hvy_eq : Valued.v y = WithZero.exp n := (WithZero.exp_log hy0).symm
        rw [map_pow, hvy_eq, ← WithZero.exp_nsmul] at hy2
        have h2n : 2 * n = m := by
          have := WithZero.exp_injective hy2
          simpa [two_nsmul, two_mul] using this
        exact ⟨n, by omega⟩
      · exact ⟨0, by omega⟩
      · -- `Valued.v x > 1`: then `Valued.v (ax + b) < Valued.v (x²)`
        have hvx_gt : 1 < Valued.v x := by
          rw [hvx_eq, ← WithZero.exp_zero, WithZero.exp_lt_exp]; exact hm_gt
        have hvax_lt : Valued.v ((a : K) * x) < Valued.v (x ^ 2) := by
          rw [map_mul, map_pow, sq]
          exact (mul_le_mul_of_nonneg_right hva zero_le).trans_lt
            (by rw [one_mul]; simpa only [one_mul] using
              mul_lt_mul_of_pos_right hvx_gt (zero_lt_one.trans hvx_gt))
        have hvb_lt : Valued.v (b : K) < Valued.v (x ^ 2) := by
          rw [hvb, map_pow, hvx_eq, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          simp only [two_nsmul]; omega
        have hsum_lt : Valued.v ((a : K) * x + (b : K)) < Valued.v (x ^ 2) :=
          (Valuation.map_add _ _ _).trans_lt (max_lt hvax_lt hvb_lt)
        have hquad : Valued.v (x ^ 2 + (a : K) * x + (b : K)) = WithZero.exp (2 * m) := by
          rw [add_assoc, Valuation.map_add_eq_of_lt_left _ hsum_lt, map_pow, hvx_eq,
            ← WithZero.exp_nsmul]
          simp [two_mul]
        have hy2 : Valued.v (y ^ 2) = WithZero.exp (3 * m) := by
          rw [heq, map_mul, hvx_eq, hquad, ← WithZero.exp_add]
          congr 1; ring
        have hy0 : Valued.v y ≠ 0 := fun h0 ↦ by
          rw [map_pow, h0, zero_pow (by norm_num)] at hy2
          exact WithZero.exp_ne_zero hy2.symm
        set n : ℤ := WithZero.log (Valued.v y)
        have hvy_eq : Valued.v y = WithZero.exp n := (WithZero.exp_log hy0).symm
        rw [map_pow, hvy_eq, ← WithZero.exp_nsmul] at hy2
        have h2n : 2 * n = 3 * m := by
          have := WithZero.exp_injective hy2
          simpa [two_nsmul, two_mul] using this
        exact ⟨n - m, by omega⟩

end LocalValuation

/-! #### Canonical squarefree integer representative `squarefreeRep` -/

private theorem int_squarefree_iff_natAbs (d : ℤ) : Squarefree d ↔ Squarefree d.natAbs := by
  constructor
  · intro h n hn
    have hz : (n : ℤ) * (n : ℤ) ∣ d := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_mul] using hn
    have hu : IsUnit (n : ℤ) := h (n : ℤ) hz
    exact Nat.isUnit_iff.mpr (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)
  · intro h z hz
    have hn : z.natAbs * z.natAbs ∣ d.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natAbs_dvd_natAbs.mpr hz
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.isUnit_iff.mp (h z.natAbs hn))

private theorem nat_exists_squarefree_mul_sq : ∀ n : ℕ, n ≠ 0 →
    ∃ s k : ℕ, Squarefree s ∧ n = s * k ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hsq : Squarefree n
    · exact ⟨n, 1, hsq, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp, hp2⟩ := hsq
      obtain ⟨m, rfl⟩ := hp2
      have hm0 : m ≠ 0 := fun h0 ↦ hn (by simp [h0])
      have hmlt : m < p * p * m := by
        have hp2gt : 1 < p * p := by nlinarith [hp.two_le]
        nlinarith [Nat.pos_of_ne_zero hm0]
      obtain ⟨s, k, hs, hmk⟩ := ih m hmlt hm0
      exact ⟨s, p * k, hs, by rw [hmk]; ring⟩

theorem exists_squarefree_rep (x : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) :
    ∃ (d : ℤ) (hd : d ≠ 0), Squarefree d ∧
      QuotientGroup.mk (Units.mk0 (d : ℚ) (Int.cast_ne_zero.mpr hd)) = x := by
  induction x using QuotientGroup.induction_on with
  | H q =>
    have hq0 : (q : ℚ) ≠ 0 := q.ne_zero
    have hnum0 : q.val.num ≠ 0 := Rat.num_ne_zero.mpr hq0
    have hden0 : (q.val.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.val.den_ne_zero
    set n : ℤ := q.val.num * (q.val.den : ℤ)
    have hn0 : n ≠ 0 := mul_ne_zero hnum0 hden0
    obtain ⟨s, k, hs, hnk⟩ := nat_exists_squarefree_mul_sq n.natAbs (Int.natAbs_ne_zero.mpr hn0)
    have hs0 : s ≠ 0 := fun h0 ↦ Int.natAbs_ne_zero.mpr hn0 (by simp [hnk, h0])
    have hk0 : k ≠ 0 := fun h0 ↦ Int.natAbs_ne_zero.mpr hn0 (by simp [hnk, h0])
    set d : ℤ := n.sign * (s : ℤ)
    have hsign : n.sign = 1 ∨ n.sign = -1 := by
      rcases lt_or_gt_of_ne hn0 with hlt | hgt
      · exact Or.inr (Int.sign_eq_neg_one_of_neg hlt)
      · exact Or.inl (Int.sign_eq_one_of_pos hgt)
    have hsign_unit : IsUnit n.sign := by
      rcases hsign with h | h <;> rw [h]
      · exact isUnit_one
      · exact isUnit_neg_one
    have hdsq : Squarefree d := by
      rw [int_squarefree_iff_natAbs]
      have hna : d.natAbs = s := by
        simp only [d, Int.natAbs_mul, Int.natAbs_natCast]
        rcases hsign with h | h <;> simp [h]
      rwa [hna]
    have hd0 : d ≠ 0 := mul_ne_zero hsign_unit.ne_zero (Int.natCast_ne_zero.mpr hs0)
    refine ⟨d, hd0, hdsq, ?_⟩
    rw [QuotientGroup.eq]
    have hnd : (n : ℚ) = (d : ℚ) * (k : ℚ) ^ 2 := by
      have h1 : n = d * (k : ℤ) ^ 2 := by
        calc n = n.sign * (n.natAbs : ℤ) := (Int.sign_mul_natAbs n).symm
          _ = n.sign * ((s * k ^ 2 : ℕ) : ℤ) := by rw [hnk]
          _ = d * (k : ℤ) ^ 2 := by simp only [d]; push_cast; ring
      exact_mod_cast h1
    set vQ : ℚ := (k : ℚ) / (q.val.den : ℚ)
    have hqd : (q : ℚ) = (d : ℚ) * vQ ^ 2 := by
      have hdenQ : (q.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.val.den_ne_zero
      have hmul' : (q : ℚ) * (q.val.den : ℚ) = (q.val.num : ℚ) := by
        calc (q : ℚ) * (q.val.den : ℚ)
            = ((q.val.num : ℚ) / (q.val.den : ℚ)) * (q.val.den : ℚ) := by rw [Rat.num_div_den]
          _ = (q.val.num : ℚ) := div_mul_cancel₀ _ hdenQ
      have hnQ : (n : ℚ) = (q.val.num : ℚ) * (q.val.den : ℚ) := by simp [n]
      have hstep : (q : ℚ) * (q.val.den : ℚ) ^ 2 = (d : ℚ) * (k : ℚ) ^ 2 := by
        calc (q : ℚ) * (q.val.den : ℚ) ^ 2
            = ((q : ℚ) * (q.val.den : ℚ)) * (q.val.den : ℚ) := by ring
          _ = (q.val.num : ℚ) * (q.val.den : ℚ) := by rw [hmul']
          _ = (n : ℚ) := hnQ.symm
          _ = (d : ℚ) * (k : ℚ) ^ 2 := hnd
      have hden2 : (q.val.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hdenQ
      calc (q : ℚ) = ((q : ℚ) * (q.val.den : ℚ) ^ 2) / (q.val.den : ℚ) ^ 2 :=
            (mul_div_cancel_right₀ _ hden2).symm
        _ = ((d : ℚ) * (k : ℚ) ^ 2) / (q.val.den : ℚ) ^ 2 := by rw [hstep]
        _ = (d : ℚ) * vQ ^ 2 := by simp only [vQ, div_pow, mul_div_assoc]
    have hv0 : vQ ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr hk0) (Nat.cast_ne_zero.mpr q.val.den_ne_zero)
    refine ⟨Units.mk0 vQ hv0, Units.ext ?_⟩
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mul,
      Units.val_inv_eq_inv_val]
    have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
    rw [hqd, ← mul_assoc, inv_mul_cancel₀ hdQ, one_mul]

private theorem squarefree_eq_of_mk_eq {d₁ d₂ : ℤ} (hsq₁ : Squarefree d₁) (hsq₂ : Squarefree d₂)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (h : (QuotientGroup.mk (Units.mk0 (d₁ : ℚ) (Int.cast_ne_zero.mpr hd₁)) :
        ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) =
      QuotientGroup.mk (Units.mk0 (d₂ : ℚ) (Int.cast_ne_zero.mpr hd₂))) :
    d₁ = d₂ := by
  rw [QuotientGroup.eq] at h
  obtain ⟨r, hr⟩ := h
  have hr_val : (r : ℚ) ^ 2 = (d₁ : ℚ)⁻¹ * (d₂ : ℚ) := by
    simpa [powMonoidHom_apply] using congrArg Units.val hr
  have hmul : (d₂ : ℚ) = (d₁ : ℚ) * (r : ℚ) ^ 2 := by
    have hd₁Q : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₁
    calc (d₂ : ℚ) = (d₁ : ℚ) * ((d₁ : ℚ)⁻¹ * (d₂ : ℚ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hd₁Q, one_mul]
      _ = (d₁ : ℚ) * (r : ℚ) ^ 2 := by rw [← hr_val]
  -- Same sign
  have hr2pos : (0 : ℚ) < (r : ℚ) ^ 2 := sq_pos_of_ne_zero r.ne_zero
  -- Clear denominators: `d₂ * r.den² = d₁ * r.num²`
  have hclear_Q : (d₂ : ℚ) * (r.val.den : ℚ) ^ 2 = (d₁ : ℚ) * (r.val.num : ℚ) ^ 2 := by
    have hdenQ : (r.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.val.den_ne_zero
    have hmul' : (r : ℚ) * (r.val.den : ℚ) = (r.val.num : ℚ) := by
      calc (r : ℚ) * (r.val.den : ℚ)
          = ((r.val.num : ℚ) / (r.val.den : ℚ)) * (r.val.den : ℚ) := by rw [Rat.num_div_den]
        _ = (r.val.num : ℚ) := div_mul_cancel₀ _ hdenQ
    calc (d₂ : ℚ) * (r.val.den : ℚ) ^ 2
        = (d₁ : ℚ) * ((r : ℚ) * (r.val.den : ℚ)) ^ 2 := by rw [hmul]; ring
      _ = (d₁ : ℚ) * (r.val.num : ℚ) ^ 2 := by rw [hmul']
  have hclear : d₂ * (r.val.den : ℤ) ^ 2 = d₁ * r.val.num ^ 2 := by exact_mod_cast hclear_Q
  have hnat : d₂.natAbs * r.val.den ^ 2 = d₁.natAbs * r.val.num.natAbs ^ 2 := by
    have := congrArg Int.natAbs hclear
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hna₁ : d₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd₁
  have hna₂ : d₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd₂
  have hnum0 : r.val.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr r.ne_zero)
  have hden0 : r.val.den ≠ 0 := r.val.den_ne_zero
  have hsqN₁ : Squarefree d₁.natAbs := (int_squarefree_iff_natAbs d₁).mp hsq₁
  have hsqN₂ : Squarefree d₂.natAbs := (int_squarefree_iff_natAbs d₂).mp hsq₂
  have hfac_eq : d₂.natAbs.factorization = d₁.natAbs.factorization := by
    ext p
    have hp := congrArg (fun n : ℕ ↦ n.factorization p) hnat
    rw [Nat.factorization_mul hna₂ (pow_ne_zero 2 hden0),
      Nat.factorization_mul hna₁ (pow_ne_zero 2 hnum0),
      Nat.factorization_pow, Nat.factorization_pow] at hp
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp
    have hle1 : d₁.natAbs.factorization p ≤ 1 := by
      by_cases hpr : p.Prime
      · by_contra hgt
        push Not at hgt
        have hdvd2 : p ^ 2 ∣ d₁.natAbs :=
          (hpr.pow_dvd_iff_le_factorization hna₁).mpr hgt
        exact hpr.not_isUnit (hsqN₁ p (by simpa [sq] using hdvd2))
      · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; exact Nat.zero_le 1
    have hle2 : d₂.natAbs.factorization p ≤ 1 := by
      by_cases hpr : p.Prime
      · by_contra hgt
        push Not at hgt
        have hdvd2 : p ^ 2 ∣ d₂.natAbs :=
          (hpr.pow_dvd_iff_le_factorization hna₂).mpr hgt
        exact hpr.not_isUnit (hsqN₂ p (by simpa [sq] using hdvd2))
      · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; exact Nat.zero_le 1
    omega
  have habs_eq : d₁.natAbs = d₂.natAbs :=
    (Nat.factorization_inj hna₂ hna₁ hfac_eq).symm
  rcases Int.natAbs_eq_natAbs_iff.mp habs_eq with h | h
  · exact h
  · exfalso
    have hneg : d₂ = -d₁ := by omega
    have hnegQ : (d₂ : ℚ) = -(d₁ : ℚ) := by exact_mod_cast hneg
    rw [hnegQ] at hmul
    have hd₁Q : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₁
    have hprod : (d₁ : ℚ) * (1 + (r : ℚ) ^ 2) = 0 := by linear_combination -hmul
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact hd₁Q h0
    · linarith

/-- **Canonical nonzero squarefree integer representative** of a square class in
`ℚˣ ⧸ (ℚˣ)²`. -/
noncomputable def squarefreeRep (x : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) : ℤ :=
  (exists_squarefree_rep x).choose

theorem squarefreeRep_ne_zero (x : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) :
    squarefreeRep x ≠ 0 :=
  (exists_squarefree_rep x).choose_spec.1

theorem squarefree_squarefreeRep (x : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) :
    Squarefree (squarefreeRep x) :=
  (exists_squarefree_rep x).choose_spec.2.1

theorem mk_squarefreeRep (x : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) :
    (QuotientGroup.mk (Units.mk0 (squarefreeRep x : ℚ)
      (Int.cast_ne_zero.mpr (squarefreeRep_ne_zero x))) :
      ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) = x :=
  (exists_squarefree_rep x).choose_spec.2.2

theorem squarefreeRep_injective : Function.Injective squarefreeRep := by
  intro x y hxy
  rw [← mk_squarefreeRep x, ← mk_squarefreeRep y]
  congr 1
  exact Units.ext (by simp [hxy])

/-- A nonzero squarefree integer `d` all of whose prime divisors divide `b` satisfies `d ∣ b`. -/
private theorem dvd_of_squarefree_of_forall_prime_dvd {d b : ℤ} (hsq : Squarefree d) (hd : d ≠ 0)
    (hprime : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → (p : ℤ) ∣ b) : d ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  rw [← Int.natAbs_dvd_natAbs]
  have hna_d : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hna_b : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  rw [← Nat.factorization_le_iff_dvd hna_d hna_b]
  intro p
  by_cases hpr : p.Prime
  · by_cases hpd : p ∣ d.natAbs
    · have hle1 : d.natAbs.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hdvd2 : p ^ 2 ∣ d.natAbs := (hpr.pow_dvd_iff_le_factorization hna_d).mpr hgt
        exact hpr.not_isUnit ((int_squarefree_iff_natAbs d).mp hsq p (by simpa [sq] using hdvd2))
      have hpb : p ∣ b.natAbs := Int.natCast_dvd.mp (hprime p hpr (Int.natCast_dvd.mpr hpd))
      have hge1 : 1 ≤ b.natAbs.factorization p :=
        (hpr.pow_dvd_iff_le_factorization hna_b).mp (by simpa using hpb)
      exact hle1.trans hge1
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; exact Nat.zero_le _

/-- **Main structural theorem for the dual 2-isogeny Selmer group**: for every
`c ∈ (twoIsogeny a b hb hd).dual.selmerGroup τ`, its canonical squarefree integer representative
`d := squarefreeRep (Additive.toMul (twoIsogenyKummerEquivQ a b hb hd c))` satisfies
`Squarefree d`, `d ≠ 0`, **`d ∣ b`**, and the quartic
`N² = d M⁴ + a M² e² + (b / d) e⁴` has a nontrivial solution in `v.Completion` at every place `v`
of `ℚ`. -/
theorem dvd_b_of_mem_selmerGroup_twoIsogeny (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (c : letI := isElliptic_twoTorsionCurveQ hb hd
      letI := isElliptic_twoIsogenyTarget hb hd
      H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny (twoIsogeny a b hb hd).dual).KerCoeff)
    (hc : letI := isElliptic_twoTorsionCurveQ hb hd
      letI := isElliptic_twoIsogenyTarget hb hd
      c ∈ (twoIsogeny a b hb hd).dual.selmerGroup τ) :
    let d := squarefreeRep (Additive.toMul (twoIsogenyKummerEquivQ a b hb hd c))
    Squarefree d ∧ d ≠ 0 ∧ d ∣ b ∧
      ∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4 := by
  classical
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  set x := Additive.toMul (twoIsogenyKummerEquivQ a b hb hd c)
  set d := squarefreeRep x
  have hsq : Squarefree d := squarefree_squarefreeRep x
  have hd0 : d ≠ 0 := squarefreeRep_ne_zero x
  let dQ : ℚˣ := Units.mk0 (d : ℚ) (Int.cast_ne_zero.mpr hd0)
  have hcd : twoIsogenyKummerEquivQ a b hb hd c = Additive.ofMul (QuotientGroup.mk dQ) := by
    rw [mk_squarefreeRep x]; rfl
  have hquartic := (mem_selmerGroup_twoIsogeny_iff a b hb hd τ c dQ hcd).mp hc
  have hquartic' : ∀ v : Place ℚ,
      ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
        N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
          ((b : v.Completion) / (d : v.Completion)) * e ^ 4 := by
    intro v
    have hv := hquartic v
    simpa [dQ] using hv
  refine ⟨hsq, hd0, ?_, hquartic'⟩
  -- Prove `d ∣ b` from `even_padicVal_twoDescentUnit_of_not_dvd`
  refine dvd_of_squarefree_of_forall_prime_dvd hsq hd0 fun p hp hpd ↦ ?_
  by_contra hpb
  let v : HeightOneSpectrum (𝓞 ℚ) := place (⟨p, hp⟩ : Nat.Primes)
  let K := v.adicCompletion ℚ
  have hv_sol := hquartic' (Sum.inl v)
  have hdK : (d : K) ≠ 0 := intCast_ne_zero_of_ratAlgebra hd0
  let dKu : Kˣ := Units.mk0 (d : K) hdK
  -- From the quartic solution over `K`, extract a point `P ∈ E_{a,b}(K)` with `[twoDescentUnit P] = [d]`
  have hmem := (mem_range_twoDescentUnit_iff_exists_quartic (L := K) a b hb hd dKu).mpr hv_sol
  obtain ⟨P, hP⟩ := hmem
  rw [QuotientGroup.eq] at hP
  obtain ⟨u, hu⟩ := hP
  set uP := ((twoTorsionCurveQ a b).baseChange K).twoDescentUnit
    (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
    (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b) P
  have hmul_val : (d : K) = (uP : K) * (u : K) ^ 2 := by
    have h1 : (u : K) ^ 2 = (uP : K)⁻¹ * (d : K) := by
      simpa [uP, dKu, powMonoidHom_apply] using congrArg Units.val hu
    calc (d : K) = (uP : K) * ((uP : K)⁻¹ * (d : K)) := by
          rw [← mul_assoc, mul_inv_cancel₀ uP.ne_zero, one_mul]
      _ = (uP : K) * (u : K) ^ 2 := by rw [← h1]
  -- Compare `p`-adic valuations: LHS has `padicValAt = 1`, RHS has even `padicValAt`!
  have heven := even_padicVal_twoDescentUnit_of_not_dvd hb hd hp hpb P
  have hvd : Valued.v (d : K) = WithZero.exp (-1 : ℤ) :=
    valued_intCast_place_of_squarefree_dvd hp hsq hpd
  have hvP0 : Valued.v (uP : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr uP.ne_zero
  have hvu0 : Valued.v (u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr u.ne_zero
  have hlog : WithZero.log (Valued.v (d : K)) =
      WithZero.log (Valued.v (uP : K)) + 2 * WithZero.log (Valued.v (u : K)) := by
    rw [hmul_val, map_mul, map_pow, WithZero.log_mul hvP0 (pow_ne_zero 2 hvu0), WithZero.log_pow]
    simp [two_mul]
  rw [hvd, WithZero.log_exp] at hlog
  obtain ⟨k, hk⟩ := heven
  simp only [padicValAt] at hk
  change -WithZero.log (Valued.v (uP : K)) = k + k at hk
  omega

/-- **General 2-isogeny Selmer cardinality bound**: if `S : Finset ℤ` contains every nonzero
squarefree divisor `d ∣ b` for which the quartic `N² = d M⁴ + a M² e² + (b / d) e⁴` has a
nontrivial solution in every completion `v.Completion` of `ℚ`, then
`Nat.card ((twoIsogeny a b hb hd).dual.selmerGroup τ) ≤ S.card`. -/
theorem card_selmerGroup_twoIsogeny_le (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (S : Finset ℤ)
    (hS : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b →
      (∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    Nat.card ((twoIsogeny a b hb hd).dual.selmerGroup τ) ≤ S.card := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  let f : (twoIsogeny a b hb hd).dual.selmerGroup τ → S := fun c ↦
    ⟨squarefreeRep (Additive.toMul (twoIsogenyKummerEquivQ a b hb hd c.1)), by
      obtain ⟨hsq, hd0, hdvd, hloc⟩ := dvd_b_of_mem_selmerGroup_twoIsogeny a b hb hd τ c.1 c.2
      exact hS _ hsq hd0 hdvd hloc⟩
  have hf : Function.Injective f := fun c₁ c₂ h ↦ Subtype.ext <|
    (twoIsogenyKummerEquivQ a b hb hd).injective <| Additive.toMul.injective <|
      squarefreeRep_injective (congrArg Subtype.val h)
  calc Nat.card ((twoIsogeny a b hb hd).dual.selmerGroup τ)
      ≤ Nat.card S := Nat.card_le_card_of_injective f hf
    _ = S.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe S)

/-! #### Reusable local obstruction lemmas -/

/-- Transport a quartic solution from `Rat.infinitePlace.Completion` (the infinite place of `ℚ`)
to `ℝ`. -/
theorem exists_quartic_real_of_infinitePlace {a b d : ℤ}
    (h : ∃ M e N : Place.Completion (Sum.inr Rat.infinitePlace), (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : Place.Completion (Sum.inr Rat.infinitePlace)) * M ^ 4 +
        (a : Place.Completion (Sum.inr Rat.infinitePlace)) * M ^ 2 * e ^ 2 +
        ((b : Place.Completion (Sum.inr Rat.infinitePlace)) /
          (d : Place.Completion (Sum.inr Rat.infinitePlace))) * e ^ 4) :
    ∃ M e N : ℝ, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : ℝ) * M ^ 4 + (a : ℝ) * M ^ 2 * e ^ 2 + ((b : ℝ) / (d : ℝ)) * e ^ 4 := by
  let σ : Place.Completion (Sum.inr Rat.infinitePlace) ≃+* ℝ :=
    NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  obtain ⟨M, e, N, hne, hq⟩ := h
  refine ⟨σ M, σ e, σ N, ?_, ?_⟩
  · exact hne.imp (fun hM ↦ (map_ne_zero σ).mpr hM) (fun he ↦ (map_ne_zero σ).mpr he)
  · have := congrArg σ hq
    simpa [map_pow, map_add, map_mul, map_div₀, map_intCast] using this

/-- **Real obstruction (negative discriminant)**: if `d < 0` and `a² - 4b < 0`, the quartic
`N² = d M⁴ + a M² e² + (b / d) e⁴` has no nontrivial real solution. -/
theorem not_exists_quartic_real_of_neg_of_disc_neg {a b d : ℤ}
    (hd : d < 0) (hdisc : a ^ 2 - 4 * b < 0) :
    ¬ ∃ M e N : ℝ, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : ℝ) * M ^ 4 + (a : ℝ) * M ^ 2 * e ^ 2 + ((b : ℝ) / (d : ℝ)) * e ^ 4 := by
  rintro ⟨M, e, N, hne, hq⟩
  have hdR : (d : ℝ) < 0 := Int.cast_lt_zero.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := hdR.ne
  have hdiscR : (0 : ℝ) < 4 * (b : ℝ) - (a : ℝ) ^ 2 := by
    have : (a : ℝ) ^ 2 - 4 * (b : ℝ) < 0 := by exact_mod_cast hdisc
    linarith
  have hid : 4 * (d : ℝ) * N ^ 2 =
      (2 * (d : ℝ) * M ^ 2 + (a : ℝ) * e ^ 2) ^ 2 + (4 * (b : ℝ) - (a : ℝ) ^ 2) * e ^ 4 := by
    have hq' : (d : ℝ) * N ^ 2 = (d : ℝ) ^ 2 * M ^ 4 + (d : ℝ) * (a : ℝ) * M ^ 2 * e ^ 2 +
        (b : ℝ) * e ^ 4 := by
      calc (d : ℝ) * N ^ 2
          = (d : ℝ) * ((d : ℝ) * M ^ 4 + (a : ℝ) * M ^ 2 * e ^ 2 + ((b : ℝ) / (d : ℝ)) * e ^ 4) := by
            rw [hq]
        _ = (d : ℝ) ^ 2 * M ^ 4 + (d : ℝ) * (a : ℝ) * M ^ 2 * e ^ 2 + (b : ℝ) * e ^ 4 := by
            rw [mul_add, mul_add, ← mul_assoc (d : ℝ) ((b : ℝ) / (d : ℝ)), mul_div_cancel₀ _ hd0]; ring
    linear_combination 4 * hq'
  have hlhs : 4 * (d : ℝ) * N ^ 2 ≤ 0 := by nlinarith [sq_nonneg N]
  have hrhs_pos : 0 < (2 * (d : ℝ) * M ^ 2 + (a : ℝ) * e ^ 2) ^ 2 +
      (4 * (b : ℝ) - (a : ℝ) ^ 2) * e ^ 4 := by
    rcases hne with hM | he
    · by_cases he0 : e = 0
      · rw [he0]
        have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
        have hterm : 2 * (d : ℝ) * M ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hd0) hM2.ne'
        nlinarith [sq_pos_of_ne_zero hterm]
      · have he4 : 0 < e ^ 4 := by positivity
        nlinarith [sq_nonneg (2 * (d : ℝ) * M ^ 2 + (a : ℝ) * e ^ 2), mul_pos hdiscR he4]
    · have he4 : 0 < e ^ 4 := by positivity
      nlinarith [sq_nonneg (2 * (d : ℝ) * M ^ 2 + (a : ℝ) * e ^ 2), mul_pos hdiscR he4]
  linarith

/-- **Real obstruction (`a ≤ 0`, `b > 0`, `d < 0`)**: every term of
`d M⁴ + a M² e² + (b / d) e⁴` is nonpositive and at least one is strictly negative. -/
theorem not_exists_quartic_real_of_neg_of_a_le_zero {a b d : ℤ}
    (hd : d < 0) (hb : 0 < b) (ha : a ≤ 0) :
    ¬ ∃ M e N : ℝ, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : ℝ) * M ^ 4 + (a : ℝ) * M ^ 2 * e ^ 2 + ((b : ℝ) / (d : ℝ)) * e ^ 4 := by
  rintro ⟨M, e, N, hne, hq⟩
  have hdR : (d : ℝ) < 0 := Int.cast_lt_zero.mpr hd
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have haR : (a : ℝ) ≤ 0 := Int.cast_nonpos.mpr ha
  have hbd : (b : ℝ) / (d : ℝ) < 0 := div_neg_of_pos_of_neg hbR hdR
  have ht1 : (d : ℝ) * M ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdR.le (by positivity)
  have ht2 : (a : ℝ) * M ^ 2 * e ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg haR (sq_nonneg M)) (sq_nonneg e)
  have ht3 : ((b : ℝ) / (d : ℝ)) * e ^ 4 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hbd.le (by positivity)
  have hrhs_neg : (d : ℝ) * M ^ 4 + (a : ℝ) * M ^ 2 * e ^ 2 + ((b : ℝ) / (d : ℝ)) * e ^ 4 < 0 := by
    rcases hne with hM | he
    · have hM4 : 0 < M ^ 4 := by positivity
      linarith [mul_neg_of_neg_of_pos hdR hM4]
    · have he4 : 0 < e ^ 4 := by positivity
      linarith [mul_neg_of_neg_of_pos hbd he4]
  linarith [sq_nonneg N]

/-- The prime `2` as an element of `Nat.Primes`. -/
abbrev primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The finite place `2` of `ℚ`. -/
noncomputable abbrev placeTwo : HeightOneSpectrum (𝓞 ℚ) := place primeTwo

section PadicTwoObstruction

private theorem valued_two_placeTwo :
    Valued.v (2 : placeTwo.adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
  have h := valued_natCast_place primeTwo
  rwa [show ((primeTwo : ℕ) : placeTwo.adicCompletion ℚ) = 2 by norm_cast] at h

private theorem valued_le_one_of_sq_le_one_placeTwo {z : placeTwo.adicCompletion ℚ}
    (hz2 : Valued.v (z ^ 2) ≤ 1) : Valued.v z ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hne0 : Valued.v z ≠ 0 := (zero_lt_one.trans hgt).ne'
  rw [← WithZero.exp_log hne0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt
  rw [map_pow, ← WithZero.exp_log hne0, ← WithZero.exp_nsmul, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at hz2
  simp only [two_nsmul] at hz2
  omega

private theorem valued_sub_one_le_of_valued_eq_one_placeTwo {x : placeTwo.adicCompletion ℚ}
    (hx : Valued.v x = 1) :
    Valued.v (x - 1) ≤ WithZero.exp (-1 : ℤ) := by
  let K := placeTwo.adicCompletion ℚ
  have hxmem : x ∈ 𝒪[K] := by
    rw [placeTwo.integer_eq_adicCompletionIntegers (K := ℚ), ValuationSubring.mem_toSubring]
    exact hx.le
  let xO : 𝒪[K] := ⟨x, hxmem⟩
  have hcard : Nat.card 𝓀[K] = 2 := by
    rw [← Nat.card_congr (placeTwo.residueFieldEquivAdicCompletion (K := ℚ)).toEquiv]
    simpa [placeTwo, primeTwo] using natCard_quotient_place primeTwo
  obtain ⟨r₁, hr₁, hall⟩ := exists_unique_ne_zero_of_natCard_eq_two hcard
  have h1ne : (1 : 𝓀[K]) ≠ 0 := one_ne_zero
  have hr₁_eq : r₁ = 1 := ((hall 1).resolve_left h1ne).symm
  -- Image of `xO` in `𝓀[K]` is nonzero since `Valued.v x = 1`, hence equals `1`
  have hx_ne : IsLocalRing.residue 𝒪[K] xO ≠ 0 := by
    intro h0
    have hm : xO ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ 1 := by
      rw [pow_one]
      exact (IsLocalRing.residue_eq_zero_iff xO).mp h0
    have hle : Valued.v (xO : K) ≤ WithZero.exp (-1 : ℤ) := by
      simpa using (placeTwo.mem_maximalIdeal_integer_pow_iff (K := ℚ) (x := xO) (n := 1)).mp hm
    change Valued.v x ≤ WithZero.exp (-1 : ℤ) at hle
    rw [hx, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
    omega
  have hx_eq1 : IsLocalRing.residue 𝒪[K] xO = 1 :=
    hr₁_eq ▸ (hall (IsLocalRing.residue 𝒪[K] xO)).resolve_left hx_ne
  have hsub_mem : xO - 1 ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ 1 := by
    rw [pow_one]
    exact (IsLocalRing.residue_eq_zero_iff (xO - 1)).mp (by rw [map_sub, map_one, hx_eq1, sub_self])
  have hle := (placeTwo.mem_maximalIdeal_integer_pow_iff (K := ℚ) (x := xO - 1) (n := 1)).mp hsub_mem
  simpa [xO] using hle

private theorem valued_sq_sub_one_le_placeTwo {x : placeTwo.adicCompletion ℚ}
    (hx : Valued.v x = 1) :
    Valued.v (x ^ 2 - 1) ≤ WithZero.exp (-2 : ℤ) := by
  have hsub : Valued.v (x - 1) ≤ WithZero.exp (-1 : ℤ) :=
    valued_sub_one_le_of_valued_eq_one_placeTwo hx
  have hadd : Valued.v (x + 1) ≤ WithZero.exp (-1 : ℤ) := by
    have heq : x + 1 = (x - 1) + 2 := by ring
    rw [heq]
    exact (Valuation.map_add _ _ _).trans (max_le hsub valued_two_placeTwo.le)
  have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  rw [hfac, map_mul]
  calc Valued.v (x - 1) * Valued.v (x + 1)
      ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) :=
        mul_le_mul' hsub hadd
    _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_add]; norm_num

private theorem valued_two_mul_sub_two_le_placeTwo {x : placeTwo.adicCompletion ℚ}
    (hx : Valued.v x = 1) :
    Valued.v (2 * x - 2) ≤ WithZero.exp (-2 : ℤ) := by
  have hfac : 2 * x - 2 = 2 * (x - 1) := by ring
  rw [hfac, map_mul, valued_two_placeTwo]
  calc WithZero.exp (-1 : ℤ) * Valued.v (x - 1)
      ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) :=
        mul_le_mul_of_nonneg_left (valued_sub_one_le_of_valued_eq_one_placeTwo hx) zero_le
    _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_add]; norm_num

private theorem not_valued_sq_sub_three_le_placeTwo (z : placeTwo.adicCompletion ℚ)
    (hz : Valued.v z ≤ 1) :
    ¬ Valued.v (z ^ 2 - 3) ≤ WithZero.exp (-2 : ℤ) := by
  intro hle
  have hv3 : Valued.v (3 : placeTwo.adicCompletion ℚ) = 1 := by
    simpa [placeTwo, primeTwo] using valued_intCast_place_eq_one Nat.prime_two (n := 3) (by decide)
  rcases hz.eq_or_lt with hz1 | hzlt
  · have hsq : Valued.v (z ^ 2 - 1) ≤ WithZero.exp (-2 : ℤ) :=
      valued_sq_sub_one_le_placeTwo hz1
    have h2 : (2 : placeTwo.adicCompletion ℚ) = (z ^ 2 - 1) - (z ^ 2 - 3) := by ring
    have h2le : Valued.v (2 : placeTwo.adicCompletion ℚ) ≤ WithZero.exp (-2 : ℤ) := by
      rw [h2]
      exact (Valuation.map_sub _ _ _).trans (max_le hsq hle)
    rw [valued_two_placeTwo, WithZero.exp_le_exp] at h2le
    omega
  · have hz2le : Valued.v (z ^ 2) ≤ WithZero.exp (-2 : ℤ) := by
      by_cases h0 : z = 0
      · simp [h0]
      · have hne0 : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
        rw [← WithZero.exp_log hne0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hzlt
        rw [map_pow, ← WithZero.exp_log hne0, ← WithZero.exp_nsmul, WithZero.exp_le_exp]
        simp only [two_nsmul]; omega
    have h3 : (3 : placeTwo.adicCompletion ℚ) = z ^ 2 - (z ^ 2 - 3) := by ring
    have h3le : Valued.v (3 : placeTwo.adicCompletion ℚ) ≤ WithZero.exp (-2 : ℤ) := by
      rw [h3]
      exact (Valuation.map_sub _ _ _).trans (max_le hz2le hle)
    rw [hv3, ← WithZero.exp_zero, WithZero.exp_le_exp] at h3le
    omega

private theorem not_valued_sq_eq_exp_odd_placeTwo (z : placeTwo.adicCompletion ℚ) {k : ℤ}
    (hk : Odd k) : Valued.v (z ^ 2) ≠ WithZero.exp k := by
  intro h
  have hz0 : Valued.v z ≠ 0 := fun h0 ↦ by
    rw [map_pow, h0, zero_pow (by norm_num)] at h
    exact WithZero.exp_ne_zero h.symm
  rw [map_pow, ← WithZero.exp_log hz0, ← WithZero.exp_nsmul] at h
  have h2 := WithZero.exp_injective h
  obtain ⟨m, hm⟩ := hk
  simp only [two_nsmul] at h2
  omega

/-- **2-adic obstruction for `b = 16 b₀` (`Odd b₀`), `a ≡ 1 (mod 4)`, `d = 2 d₀` (`Odd d₀`)**:
the quartic `N² = d M⁴ + a M² e² + (b / d) e⁴` has no nontrivial solution in `ℚ₂`
(`placeTwo.adicCompletion ℚ`). -/
theorem not_exists_quartic_padic2_of_v2_one_and_a_mod_four {a b b₀ d d₀ : ℤ}
    (hb : b = 16 * b₀) (hb₀ : Odd b₀) (ha : a % 4 = 1) (hd : d = 2 * d₀) (hd₀ : Odd d₀) :
    ¬ ∃ M e N : placeTwo.adicCompletion ℚ, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : placeTwo.adicCompletion ℚ) * M ^ 4 +
        (a : placeTwo.adicCompletion ℚ) * M ^ 2 * e ^ 2 +
        ((b : placeTwo.adicCompletion ℚ) / (d : placeTwo.adicCompletion ℚ)) * e ^ 4 := by
  set K := placeTwo.adicCompletion ℚ
  rintro ⟨M₀, e₀, N₀, hne₀, hq₀⟩
  -- Scale `(M₀, e₀, N₀)` by `s = M₀` or `s = e₀` to get `Valued.v M ≤ 1`, `Valued.v e ≤ 1`,
  -- and `Valued.v M = 1 ∨ Valued.v e = 1`
  obtain ⟨M, e, N, hvM_le, hve_le, hprim, hq⟩ :
      ∃ M e N : K, Valued.v M ≤ 1 ∧ Valued.v e ≤ 1 ∧ (Valued.v M = 1 ∨ Valued.v e = 1) ∧
        N ^ 2 = (d : K) * M ^ 4 + (a : K) * M ^ 2 * e ^ 2 + ((b : K) / (d : K)) * e ^ 4 := by
    by_cases hle : Valued.v e₀ ≤ Valued.v M₀
    · have hM₀ : M₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hle
        have he₀ : e₀ = 0 := (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
        exact hne₀.elim (· h0) (· he₀)
      refine ⟨1, e₀ / M₀, N₀ / M₀ ^ 2, by simp, ?_, Or.inl (by simp), ?_⟩
      · rw [map_div₀]; exact div_le_one_of_le₀ hle zero_le
      · field_simp; linear_combination hq₀
    · push Not at hle
      have he₀ : e₀ ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hle
        exact not_lt_of_ge zero_le hle
      refine ⟨M₀ / e₀, 1, N₀ / e₀ ^ 2, ?_, by simp, Or.inr (by simp), ?_⟩
      · rw [map_div₀]; exact div_le_one_of_le₀ hle.le zero_le
      · field_simp; linear_combination hq₀
  -- Compute valuations of `d₀, b₀, a, d, b/d`
  have hndvd_b₀ : ¬ (2 : ℤ) ∣ b₀ := fun h ↦ by obtain ⟨k, rfl⟩ := hb₀; omega
  have hndvd_d₀ : ¬ (2 : ℤ) ∣ d₀ := fun h ↦ by obtain ⟨k, rfl⟩ := hd₀; omega
  have hndvd_a : ¬ (2 : ℤ) ∣ a := fun h ↦ by omega
  have hvb₀ : Valued.v (b₀ : K) = 1 := valued_intCast_place_eq_one Nat.prime_two hndvd_b₀
  have hvd₀ : Valued.v (d₀ : K) = 1 := valued_intCast_place_eq_one Nat.prime_two hndvd_d₀
  have hva : Valued.v (a : K) = 1 := valued_intCast_place_eq_one Nat.prime_two hndvd_a
  have hd₀0 : (d₀ : K) ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hvd₀]; exact one_ne_zero)
  have h2K : Valued.v (2 : K) = WithZero.exp (-1 : ℤ) := valued_two_placeTwo
  have h20 : (2 : K) ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [h2K]; exact WithZero.exp_ne_zero)
  have hd_cast : (d : K) = 2 * (d₀ : K) := by rw [hd]; push_cast; ring
  have hbd_cast : (b : K) / (d : K) = 8 * ((b₀ : K) / (d₀ : K)) := by
    rw [hb, hd]; push_cast; field_simp; ring
  have hvd : Valued.v (d : K) = WithZero.exp (-1 : ℤ) := by
    rw [hd_cast, map_mul, h2K, hvd₀, mul_one]
  have hv8 : Valued.v (8 : K) = WithZero.exp (-3 : ℤ) := by
    have : (8 : K) = (2 : K) ^ 3 := by norm_num
    rw [this, map_pow, h2K, ← WithZero.exp_nsmul]; norm_num
  have hvbd : Valued.v ((b : K) / (d : K)) = WithZero.exp (-3 : ℤ) := by
    rw [hbd_cast, map_mul, map_div₀, hv8, hvb₀, hvd₀, div_one, mul_one]
  -- Helper: `a - 1 = 4 * k` has `Valued.v (a - 1) ≤ exp(-2)`
  have hva1 : Valued.v ((a : K) - 1) ≤ WithZero.exp (-2 : ℤ) := by
    have ha4 : a - 1 = 4 * (a / 4) := by omega
    have heq : (a : K) - 1 = (2 : K) ^ 2 * ((a / 4 : ℤ) : K) := by
      have : (a : K) - 1 = ((a - 1 : ℤ) : K) := by push_cast; ring
      rw [this, ha4]; push_cast; ring
    rw [heq, map_mul, map_pow, h2K, ← WithZero.exp_nsmul]
    have h2m1 : (2 : ℕ) • (-1 : ℤ) = -2 := by norm_num
    rw [h2m1]
    calc WithZero.exp (-2 : ℤ) * Valued.v ((a / 4 : ℤ) : K)
        ≤ WithZero.exp (-2 : ℤ) * 1 :=
          mul_le_mul_of_nonneg_left (valued_intCast_le_one placeTwo (a / 4)) zero_le
      _ = WithZero.exp (-2 : ℤ) := mul_one _
  -- Case split on `Valued.v e < 1` vs `Valued.v e = 1`
  rcases hve_le.eq_or_lt with hve1 | hve_lt
  · -- `Valued.v e = 1`; case split on `Valued.v M = 1`, `Valued.v M = exp (-1)`, or `Valued.v M ≤ exp (-2)`
    rcases hvM_le.eq_or_lt with hvM1 | hvM_lt
    · -- Case 4: `Valued.v M = 1` and `Valued.v e = 1` → `N² ≡ 3 (mod 4)`
      have hvN_le : Valued.v N ≤ 1 := by
        apply valued_le_one_of_sq_le_one_placeTwo
        rw [hq]
        refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) ?_)
        · rw [map_mul, hvd, map_pow, hvM1, one_pow, mul_one]; exact WithZero.exp_le_exp.mpr (by norm_num)
        · rw [map_mul, map_mul, hva, map_pow, hvM1, map_pow, hve1]; simp
        · rw [map_mul, hvbd, map_pow, hve1, one_pow, mul_one]; exact WithZero.exp_le_exp.mpr (by norm_num)
      apply not_valued_sq_sub_three_le_placeTwo N hvN_le
      have hdecomp : N ^ 2 - 3 =
          (2 * ((d₀ : K) * M ^ 4) - 2) +
          (((a : K) - 1) * (M * e) ^ 2 + ((M * e) ^ 2 - 1)) +
          (8 * ((b₀ : K) / (d₀ : K)) * e ^ 4) := by
        rw [hq, hbd_cast, hd_cast]; ring
      rw [hdecomp]
      refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) ?_)
      · exact valued_two_mul_sub_two_le_placeTwo (by rw [map_mul, hvd₀, map_pow, hvM1]; simp)
      · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [map_mul, map_pow, map_mul, hvM1, hve1, mul_one, one_pow, mul_one]; exact hva1
        · exact valued_sq_sub_one_le_placeTwo (by rw [map_mul, hvM1, hve1, mul_one])
      · rw [map_mul, map_mul, map_div₀, hv8, hvb₀, hvd₀, map_pow, hve1, div_one, one_pow, mul_one,
          mul_one, WithZero.exp_le_exp]
        omega
    · -- `Valued.v M < 1`, so `Valued.v M ≤ exp (-1)`
      by_cases hvM_eq : Valued.v M = WithZero.exp (-1 : ℤ)
      · -- Case 3: `Valued.v M = exp (-1)` and `Valued.v e = 1` → `(N / 2)² ≡ 3 (mod 4)`
        set u : K := M / 2
        have hvu : Valued.v u = 1 := by
          rw [map_div₀, hvM_eq, h2K, div_self WithZero.exp_ne_zero]
        have hq' : (N / 2) ^ 2 = 8 * (d₀ : K) * u ^ 4 + (a : K) * u ^ 2 * e ^ 2 +
            2 * ((b₀ : K) / (d₀ : K)) * e ^ 4 := by
          have hM : M = 2 * u := by simp [u, mul_div_cancel₀ _ h20]
          rw [hM, hbd_cast, hd_cast] at hq
          rw [div_pow, div_eq_iff (pow_ne_zero 2 h20)]
          linear_combination hq
        have hvN2_le : Valued.v (N / 2) ≤ 1 := by
          apply valued_le_one_of_sq_le_one_placeTwo
          rw [hq']
          refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) ?_)
          · rw [map_mul, map_mul, hv8, hvd₀, map_pow, hvu, one_pow, mul_one, mul_one]
            exact WithZero.exp_le_exp.mpr (by norm_num)
          · rw [map_mul, map_mul, hva, map_pow, hvu, map_pow, hve1]; simp
          · rw [map_mul, map_mul, map_div₀, h2K, hvb₀, hvd₀, map_pow, hve1, div_one, one_pow,
              mul_one, mul_one]
            exact WithZero.exp_le_exp.mpr (by norm_num)
        apply not_valued_sq_sub_three_le_placeTwo (N / 2) hvN2_le
        have hdecomp : (N / 2) ^ 2 - 3 =
            (8 * (d₀ : K) * u ^ 4) +
            (((a : K) - 1) * (u * e) ^ 2 + ((u * e) ^ 2 - 1)) +
            (2 * (((b₀ : K) / (d₀ : K)) * e ^ 4) - 2) := by
          rw [hq']; ring
        rw [hdecomp]
        refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) ?_)
        · rw [map_mul, map_mul, hv8, hvd₀, map_pow, hvu, one_pow, mul_one, mul_one, WithZero.exp_le_exp]
          omega
        · refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_mul, map_pow, map_mul, hvu, hve1, mul_one, one_pow, mul_one]; exact hva1
          · exact valued_sq_sub_one_le_placeTwo (by rw [map_mul, hvu, hve1, mul_one])
        · exact valued_two_mul_sub_two_le_placeTwo
            (by rw [map_mul, map_div₀, hvb₀, hvd₀, map_pow, hve1]; simp)
      · -- Case 2: `Valued.v M ≤ exp (-2)` and `Valued.v e = 1` → `Valued.v (N²) = exp (-3)`
        have hvM_le2 : Valued.v M ≤ WithZero.exp (-2 : ℤ) := by
          by_cases h0 : M = 0
          · simp [h0]
          · have hne0 : Valued.v M ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
            rw [← WithZero.exp_log hne0] at hvM_lt hvM_eq ⊢
            rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hvM_lt
            have hne1 : WithZero.log (Valued.v M) ≠ -1 := fun h1 ↦ hvM_eq (by rw [h1])
            rw [WithZero.exp_le_exp]; omega
        have ht1 : Valued.v ((d : K) * M ^ 4) < WithZero.exp (-3 : ℤ) := by
          rw [map_mul, hvd, map_pow]
          calc WithZero.exp (-1 : ℤ) * Valued.v M ^ 4
              ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-2 : ℤ) ^ 4 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left' hvM_le2 4) zero_le
            _ = WithZero.exp (-9 : ℤ) := by
                rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; norm_num
            _ < WithZero.exp (-3 : ℤ) := WithZero.exp_lt_exp.mpr (by norm_num)
        have ht2 : Valued.v ((a : K) * M ^ 2 * e ^ 2) < WithZero.exp (-3 : ℤ) := by
          rw [map_mul, map_mul, hva, map_pow, map_pow, hve1, one_mul, one_pow, mul_one]
          calc Valued.v M ^ 2
              ≤ WithZero.exp (-2 : ℤ) ^ 2 := pow_le_pow_left' hvM_le2 2
            _ = WithZero.exp (-4 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
            _ < WithZero.exp (-3 : ℤ) := WithZero.exp_lt_exp.mpr (by norm_num)
        have ht3 : Valued.v (((b : K) / (d : K)) * e ^ 4) = WithZero.exp (-3 : ℤ) := by
          rw [map_mul, hvbd, map_pow, hve1, one_pow, mul_one]
        have hvN2 : Valued.v (N ^ 2) = WithZero.exp (-3 : ℤ) := by
          rw [hq, Valuation.map_add_eq_of_lt_right _
            ((Valuation.map_add _ _ _).trans_lt (by rw [ht3]; exact max_lt ht1 ht2)), ht3]
        exact not_valued_sq_eq_exp_odd_placeTwo N ⟨-2, by norm_num⟩ hvN2
  · -- Case 1: `Valued.v e < 1` (so `Valued.v M = 1`, `Valued.v e ≤ exp (-1)`) → `Valued.v (N²) = exp (-1)`
    have hvM1 : Valued.v M = 1 := hprim.resolve_right hve_lt.ne
    have hve_le1 : Valued.v e ≤ WithZero.exp (-1 : ℤ) := by
      by_cases h0 : e = 0
      · simp [h0]
      · have hne0 : Valued.v e ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
        rw [← WithZero.exp_log hne0] at hve_lt ⊢
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hve_lt
        rw [WithZero.exp_le_exp]; omega
    have ht1 : Valued.v ((d : K) * M ^ 4) = WithZero.exp (-1 : ℤ) := by
      rw [map_mul, hvd, map_pow, hvM1, one_pow, mul_one]
    have ht2 : Valued.v ((a : K) * M ^ 2 * e ^ 2) < WithZero.exp (-1 : ℤ) := by
      rw [map_mul, map_mul, hva, map_pow, hvM1, map_pow, one_mul, one_pow, one_mul]
      calc Valued.v e ^ 2
          ≤ WithZero.exp (-1 : ℤ) ^ 2 := pow_le_pow_left' hve_le1 2
        _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
        _ < WithZero.exp (-1 : ℤ) := WithZero.exp_lt_exp.mpr (by norm_num)
    have ht3 : Valued.v (((b : K) / (d : K)) * e ^ 4) < WithZero.exp (-1 : ℤ) := by
      rw [map_mul, hvbd, map_pow]
      calc WithZero.exp (-3 : ℤ) * Valued.v e ^ 4
          ≤ WithZero.exp (-3 : ℤ) * WithZero.exp (-1 : ℤ) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left' hve_le1 4) zero_le
        _ = WithZero.exp (-7 : ℤ) := by
            rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; norm_num
        _ < WithZero.exp (-1 : ℤ) := WithZero.exp_lt_exp.mpr (by norm_num)
    have hvN2 : Valued.v (N ^ 2) = WithZero.exp (-1 : ℤ) := by
      rw [hq, add_assoc, Valuation.map_add_eq_of_lt_left _
        ((Valuation.map_add _ _ _).trans_lt (by rw [ht1]; exact max_lt ht2 ht3)), ht1]
    exact not_valued_sq_eq_exp_odd_placeTwo N ⟨-1, by norm_num⟩ hvN2

end PadicTwoObstruction

end ValuationAndSelmerBound

end TauTrack.IsogenyBSD
