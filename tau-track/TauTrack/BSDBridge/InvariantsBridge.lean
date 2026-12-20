module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.DiscriminantIdeal
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Local
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
public import TauTrack.BSDBridge.Statements
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
public import TauCeti.LinearAlgebra.Unimodular
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Equiv.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.NumberTheory.Height.Basic
import all Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.DiscriminantIdeal
import all TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
import all TauTrack.BSDBridge.Statements
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.Data.PNat.Prime
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Prime
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.Tactic.Basify
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Corecursion
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
import Mathlib.Tactic.Determinant.Echelon.Cert
import Mathlib.Tactic.DuplicateDecls
import Mathlib.Tactic.Echelon.Cert
import Mathlib.Tactic.Explode.Datatypes
import Mathlib.Tactic.ITauto
import Mathlib.Tactic.Inclusion.Core.Extensions
import Mathlib.Tactic.Inclusion.Core.Types
import Mathlib.Tactic.Primality.Producers
import Mathlib.Tactic.ProdAssoc
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Replace
import Mathlib.Tactic.Simproc.IsIndecomposable
import Mathlib.Tactic.Simproc.VecPerm
import Mathlib.Topology.ShrinkingLemma
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Frobenius
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.QuotSMulTop
import all Mathlib.Tactic.ITauto
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import all Mathlib.CategoryTheory.Limits.Shapes.Terminal
import all Mathlib.Tactic.Inclusion.Core.ToSet
import all Mathlib.Tactic.Monotonicity.Attr
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Quotient
import all TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Local
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.RepresentationTheory.Continuous.Subrepresentation
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauCeti.Topology.PathComponent

/-!
# Bridge for the arithmetic BSD invariants (period, regulator, Tamagawa product, discriminant)

This module identifies four of the five arithmetic factors in `FormalConjectures.bsdQuotient`
with the corresponding factors in Tau Ceti's `WeierstrassCurve.bsdQuotient` for every elliptic
curve `E` over `ℚ`:

* **Discriminant factor**: `|(NumberField.discr ℚ : ℝ)|.sqrt = 1` (`sqrt_abs_discr_rat`).
* **Regulator**: `FormalConjectures.regulator W = W.regulator` for every elliptic curve `W` over
  any number field `K` (`regulator_eq`). In our pinned Tau Ceti, `Point.canonicalHeight` and
  `neronTatePairing` carry the exact same normalisation as `formal-conjectures`, so the two
  regulators agree identically in every rank.
* **Real period**: `FormalConjectures.realPeriod W = W.realPeriod` over `ℝ` (`realPeriod_eq`),
  `FormalConjectures.minimalDiscriminant E = WeierstrassCurve.minimalDiscriminantIdeal (𝓞 K) E`
  over any number field `K` (`minimalDiscriminant_eq_minimalDiscriminantIdeal`), and
  `FormalConjectures.period E = E.minimalRealPeriod` for every elliptic curve `E / ℚ`
  (`period_eq_minimalRealPeriod`).
* **Tamagawa product**: `FormalConjectures.tamagawaNumber` agrees with Tau Ceti's
  `WeierstrassCurve.tamagawaNumber` at every non-archimedean local field (`tamagawaNumber_eq_index`),
  and `FormalConjectures.tamagawaProduct E.toProjective = E.tamagawaProduct (R := ℤ)` for every
  elliptic curve `E / ℚ` (`tamagawaProduct_eq`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField MeasureTheory ValuativeRel
open Rat.HeightOneSpectrum
open scoped NumberField ENNReal

namespace TauTrack.BSDBridge

open FormalConjectures

/-! ### 1. Discriminant factor over `ℚ` -/

/-- Over `ℚ`, the discriminant factor `√|Δ(ℚ)|` in `FormalConjectures.bsdQuotient` is `1`. -/
@[simp]
theorem sqrt_abs_discr_rat : |(NumberField.discr ℚ : ℝ)|.sqrt = 1 := by
  rw [NumberField.discr_rat]
  simp

/-! ### 2. Regulator bridge (arbitrary number field `K`, arbitrary rank) -/

/-- The canonical height of `formal-conjectures` is definitionally equal to Tau Ceti's
`WeierstrassCurve.Affine.Point.canonicalHeight`. -/
theorem canonicalHeight_eq {K : Type*} [DecidableEq K] [Field K] [Height.AdmissibleAbsValues K]
    {W : WeierstrassCurve.Affine K} (P : W.Point) :
    FormalConjectures.canonicalHeight P = P.canonicalHeight := by rfl

/-- The Néron–Tate pairing of `formal-conjectures` equals Tau Ceti's `neronTatePairing`. -/
theorem neronTatePairing_eq {K : Type*} [DecidableEq K] [Field K] [Height.AdmissibleAbsValues K]
    {W : WeierstrassCurve.Affine K} [W.toAffine.IsElliptic] (P Q : W.Point) :
    FormalConjectures.neronTatePairing P Q = WeierstrassCurve.Affine.neronTatePairing W P Q := by
  rw [WeierstrassCurve.Affine.neronTatePairing_apply]
  rfl

/-- **Regulator bridge**: for every elliptic curve `W` over a field with admissible absolute values
and finitely generated Mordell–Weil quotient (in particular every elliptic curve over a number
field), `FormalConjectures.regulator W = W.regulator`. -/
theorem regulator_eq {K : Type*} [DecidableEq K] [Field K] [Height.AdmissibleAbsValues K]
    (W : WeierstrassCurve.Affine K) [W.toAffine.IsElliptic]
    [Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)] :
    FormalConjectures.regulator W = W.regulator := by
  rw [FormalConjectures.regulator, WeierstrassCurve.Affine.regulator]
  congr 2
  ext i j
  simp only [FormalConjectures.neronTateMatrix, Matrix.gram_apply, Function.comp_apply,
    WeierstrassCurve.Affine.neronTateGramMatrix_apply]
  let b := Module.finBasis ℤ (WeierstrassCurve.Affine.PointModTorsion W)
  have hi : Submodule.Quotient.mk (Quotient.out (b i)) = b i := Quotient.out_eq (b i)
  have hj : Submodule.Quotient.mk (Quotient.out (b j)) = b j := Quotient.out_eq (b j)
  change FormalConjectures.neronTatePairing (Quotient.out (b i)) (Quotient.out (b j)) =
    WeierstrassCurve.Affine.neronTatePairingModTorsion W (b i) (b j)
  conv_rhs => rw [← hi, ← hj]
  rw [WeierstrassCurve.Affine.neronTatePairingModTorsion_mk, neronTatePairing_eq]

/-! ### 3. Real period and minimal discriminant ideal bridge -/

/-- Over `ℝ`, the Bochner-integral real period of `formal-conjectures` equals Tau Ceti's
Lebesgue-integral `WeierstrassCurve.realPeriod` for every elliptic curve `W / ℝ`. -/
theorem realPeriod_eq (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    FormalConjectures.realPeriod W = W.realPeriod := by
  rw [FormalConjectures.realPeriod, WeierstrassCurve.realPeriod_def,
    W.realPeriodLIntegral_eq_lintegral]
  congr 1
  have hmeas : AEStronglyMeasurable (FormalConjectures.realPeriodIntegrand W) volume := by
    unfold FormalConjectures.realPeriodIntegrand
    exact (W.Ψ₂Sq.continuous.measurable.sqrt.inv).aestronglyMeasurable
  have hnonneg : 0 ≤ᶠ[ae volume] FormalConjectures.realPeriodIntegrand W :=
    Filter.Eventually.of_forall fun x ↦ by
      unfold FormalConjectures.realPeriodIntegrand
      positivity
  simpa [FormalConjectures.realPeriodIntegrand] using
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg hmeas

/-- Over any number field `K`, `FormalConjectures.minimalDiscriminantExponent W v` equals Tau Ceti's
`W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)`. -/
theorem minimalDiscriminantExponent_eq {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (v : HeightOneSpectrum (𝓞 K)) :
    FormalConjectures.minimalDiscriminantExponent W v =
      W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal) := by
  unfold FormalConjectures.minimalDiscriminantExponent
  set F := v.adicCompletion K
  set R := v.adicCompletionIntegers K
  let Wv := W.baseChange F
  have hval := Wv.valuation_Δ_eq_exp_neg_of_isMinimal_smul R (W' := Wv.minimal R)
    (Wv.exists_smul_eq_minimal R).choose
    (Wv.exists_smul_eq_minimal R).choose_spec
  rw [hval, WithZero.log_exp, neg_neg, Int.toNat_natCast]
  exact W.localMinimalDiscriminantValuation_baseChange_adicCompletion v

/-- Over any number field `K`, `FormalConjectures.minimalDiscriminant W` equals Tau Ceti's
`WeierstrassCurve.minimalDiscriminantIdeal (𝓞 K) W`. -/
theorem minimalDiscriminant_eq_minimalDiscriminantIdeal {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    FormalConjectures.minimalDiscriminant W = WeierstrassCurve.minimalDiscriminantIdeal (𝓞 K) W := by
  unfold FormalConjectures.minimalDiscriminant WeierstrassCurve.minimalDiscriminantIdeal
  refine finprod_congr fun v ↦ ?_
  rw [minimalDiscriminantExponent_eq W v]

/-- Helper: in a DVR `R` with uniformizer `ϖ`, any element of `Frac(R)` with valuation `≤ 1` lies
in the image of `R`. -/
private theorem dvr_valuation_le_one_iff_exists_algebraMap
    {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] (z : F) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation F z ≤ 1 ↔
      ∃ r : R, algebraMap R F r = z := by
  constructor
  · intro hz
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbF : algebraMap R F b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb0
    by_cases ha0 : a = 0
    · exact ⟨0, by simp [ha0]⟩
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨m, ua, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    obtain ⟨n, ub, hb_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
    have hϖF : algebraMap R F ϖ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hϖ0
    have hua_val : (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F (ua : R)) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.mpr fun hmem ↦
        (IsLocalRing.mem_maximalIdeal (ua : R)).mp hmem ua.isUnit
    have hub_val : (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F (ub : R)) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.mpr fun hmem ↦
        (IsLocalRing.mem_maximalIdeal (ub : R)).mp hmem ub.isUnit
    have hϖ_lt : (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F ϖ) < 1 :=
      (IsDiscreteValuationRing.maximalIdeal R).valuation_lt_one_iff_mem ϖ |>.mpr
        ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)
    have hϖ_pos : 0 < (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F ϖ) :=
      pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hϖF)
    by_cases hnm : n ≤ m
    · refine ⟨(ua : R) * (ub⁻¹ : Rˣ) * ϖ ^ (m - n), ?_⟩
      have hpow : ϖ ^ (m - n) * ϖ ^ n = ϖ ^ m := by rw [← pow_add, Nat.sub_add_cancel hnm]
      rw [eq_div_iff hbF, hb_eq, ← map_mul]
      congr 1
      calc ((ua : R) * (ub⁻¹ : Rˣ) * ϖ ^ (m - n)) * ((ub : R) * ϖ ^ n)
          = (ua : R) * ((ub⁻¹ : Rˣ) * (ub : R)) * (ϖ ^ (m - n) * ϖ ^ n) := by ring
        _ = (ua : R) * 1 * ϖ ^ m := by rw [Units.inv_mul, hpow]
        _ = (ua : R) * ϖ ^ m := by ring
    · exfalso
      have hmn : m < n := Nat.lt_of_not_le hnm
      rw [hb_eq, map_div₀, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        map_pow, map_pow, hua_val, hub_val, one_mul, one_mul] at hz
      have hlt : (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F ϖ) ^ n <
          (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F ϖ) ^ m :=
        pow_lt_pow_right_of_lt_one₀ hϖ_pos hϖ_lt hmn
      have hdiv_gt : 1 < (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F ϖ) ^ m /
          (IsDiscreteValuationRing.maximalIdeal R).valuation F (algebraMap R F ϖ) ^ n := by
        rwa [one_lt_div₀ (pow_pos hϖ_pos n)]
      exact not_lt_of_ge hz hdiv_gt
  · rintro ⟨r, rfl⟩
    exact (IsDiscreteValuationRing.maximalIdeal R).valuation_le_one r

/-- Transport of `IsMinimal` along a compatible ring isomorphism `R₁ ≃+* R₂` between DVRs with
fraction fields `F₁ ≃+* F₂`. -/
private theorem isMinimal_of_ringEquiv
    {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra R₁ F₁] [IsFractionRing R₁ F₁]
    [Algebra R₂ F₂] [IsFractionRing R₂ F₂]
    (eR : R₁ ≃+* R₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ r : R₁, eF (algebraMap R₁ F₁ r) = algebraMap R₂ F₂ (eR r))
    (W : WeierstrassCurve F₁) [hmin : W.IsMinimal R₁] :
    (W.map eF.toRingHom).IsMinimal R₂ := by
  have hcomm_symm : ∀ s : R₂, eF.symm (algebraMap R₂ F₂ s) = algebraMap R₁ F₁ (eR.symm s) := by
    intro s
    apply eF.injective
    rw [eF.apply_symm_apply, hcomm, eR.apply_symm_apply]
  have hmap_int : ∀ V : WeierstrassCurve F₁,
      V.IsIntegral R₁ ↔ (V.map eF.toRingHom).IsIntegral R₂ := by
    intro V
    constructor
    · intro hV
      obtain ⟨V₀, hV₀⟩ := hV.integral
      refine ⟨V₀.map eR.toRingHom, ?_⟩
      rw [hV₀, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      congr 1
      ext r
      exact hcomm r
    · intro hV
      obtain ⟨V₀, hV₀⟩ := hV.integral
      refine ⟨V₀.map eR.symm.toRingHom, ?_⟩
      have h1 := congrArg (fun X ↦ X.map eF.symm.toRingHom) hV₀
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map] at h1
      have hid : eF.symm.toRingHom.comp eF.toRingHom = RingHom.id F₁ := by ext x; simp
      rw [hid, WeierstrassCurve.map_id] at h1
      rw [h1, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext s
      exact hcomm_symm s
  have hval_le : ∀ x y : F₁,
      (IsDiscreteValuationRing.maximalIdeal R₁).valuation F₁ x ≤
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation F₁ y ↔
      (IsDiscreteValuationRing.maximalIdeal R₂).valuation F₂ (eF x) ≤
        (IsDiscreteValuationRing.maximalIdeal R₂).valuation F₂ (eF y) := by
    intro x y
    by_cases hy : y = 0
    · subst hy
      simp [map_zero]
    · have h1 : (IsDiscreteValuationRing.maximalIdeal R₁).valuation F₁ x ≤
            (IsDiscreteValuationRing.maximalIdeal R₁).valuation F₁ y ↔
          (IsDiscreteValuationRing.maximalIdeal R₁).valuation F₁ (x / y) ≤ 1 := by
        rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))]
      have h2 : (IsDiscreteValuationRing.maximalIdeal R₂).valuation F₂ (eF x) ≤
            (IsDiscreteValuationRing.maximalIdeal R₂).valuation F₂ (eF y) ↔
          (IsDiscreteValuationRing.maximalIdeal R₂).valuation F₂ (eF x / eF y) ≤ 1 := by
        rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr
          ((Valuation.ne_zero_iff _).mpr (eF.map_ne_zero_iff.mpr hy)))]
      rw [h1, h2, ← map_div₀ eF, dvr_valuation_le_one_iff_exists_algebraMap,
        dvr_valuation_le_one_iff_exists_algebraMap]
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨eR r, by rw [← hcomm, hr]⟩
      · rintro ⟨s, hs⟩
        exact ⟨eR.symm s, by rw [← hcomm_symm, hs, eF.symm_apply_apply]⟩
  have hW_int : (W.map eF.toRingHom).IsIntegral R₂ := (hmap_int W).mp inferInstance
  constructor
  refine ⟨by dsimp only; rw [one_smul]; exact hW_int, ?_⟩
  intro C hC hle
  set C₁ : WeierstrassCurve.VariableChange F₁ := C.map eF.symm.toRingHom
  have hC1_eq : (C₁ • W).map eF.toRingHom = C • (W.map eF.toRingHom) := by
    have hmapC : C₁.map eF.toRingHom = C := by
      simp only [C₁, WeierstrassCurve.VariableChange.map_map]
      have hid : eF.toRingHom.comp eF.symm.toRingHom = RingHom.id F₂ := by ext x; simp
      rw [hid, WeierstrassCurve.VariableChange.map_id]
    rw [← WeierstrassCurve.map_variableChange, hmapC]
  have hC1_int : (C₁ • W).IsIntegral R₁ := (hmap_int (C₁ • W)).mpr (hC1_eq.symm ▸ hC)
  have hW1_int : ((1 : WeierstrassCurve.VariableChange F₁) • W).IsIntegral R₁ := by
    rw [one_smul]; infer_instance
  have hW2_int : ((1 : WeierstrassCurve.VariableChange F₂) • W.map eF.toRingHom).IsIntegral R₂ := by
    rw [one_smul]; exact hW_int
  have hle_val :
      (IsDiscreteValuationRing.maximalIdeal R₂).valuation F₂
          ((1 : WeierstrassCurve.VariableChange F₂) • W.map eF.toRingHom).Δ ≤
        (IsDiscreteValuationRing.maximalIdeal R₂).valuation F₂ (C • W.map eF.toRingHom).Δ := by
    have hle' : ((WeierstrassCurve.valuation_Δ_aux R₂
          ((1 : WeierstrassCurve.VariableChange F₂) • W.map eF.toRingHom) :
          WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R₂ (C • W.map eF.toRingHom) :
          WithZero (Multiplicative ℤ))) := hle
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₂ (hW := hW2_int),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₂ (hW := hC)] at hle'
  have hle₁ : WeierstrassCurve.valuation_Δ_aux R₁ ((1 : WeierstrassCurve.VariableChange F₁) • W) ≤
      WeierstrassCurve.valuation_Δ_aux R₁ (C₁ • W) := by
    change (WeierstrassCurve.valuation_Δ_aux R₁ ((1 : WeierstrassCurve.VariableChange F₁) • W) :
        WithZero (Multiplicative ℤ)) ≤
      (WeierstrassCurve.valuation_Δ_aux R₁ (C₁ • W) : WithZero (Multiplicative ℤ))
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₁ (hW := hW1_int),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₁ (hW := hC1_int), hval_le]
    rw [one_smul, ← hC1_eq, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at hle_val
    rw [one_smul]
    exact hle_val
  have hge₁ := hmin.val_Δ_maximal.2 hC1_int hle₁
  have hge₁_val : (IsDiscreteValuationRing.maximalIdeal R₁).valuation F₁ (C₁ • W).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R₁).valuation F₁
        ((1 : WeierstrassCurve.VariableChange F₁) • W).Δ := by
    have hge' : ((WeierstrassCurve.valuation_Δ_aux R₁ (C₁ • W) : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R₁ ((1 : WeierstrassCurve.VariableChange F₁) • W) :
          WithZero (Multiplicative ℤ))) := hge₁
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₁ (hW := hC1_int),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₁ (hW := hW1_int)] at hge'
  change (WeierstrassCurve.valuation_Δ_aux R₂ (C • W.map eF.toRingHom) :
      WithZero (Multiplicative ℤ)) ≤
    (WeierstrassCurve.valuation_Δ_aux R₂
      ((1 : WeierstrassCurve.VariableChange F₂) • W.map eF.toRingHom) :
      WithZero (Multiplicative ℤ))
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₂ (hW := hC),
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R₂ (hW := hW2_int)]
  rw [hval_le] at hge₁_val
  rw [one_smul] at hge₁_val
  rw [one_smul, ← hC1_eq, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
  exact hge₁_val

/-- Any two `Algebra ℚ F` structures produce the same base-changed Weierstrass curve over a field
`F` (since `ℚ →+* F` is unique). -/
private theorem baseChange_rat_eq {F : Type*} [Field F] (inst₁ inst₂ : Algebra ℚ F)
    (W : WeierstrassCurve ℚ) :
    @WeierstrassCurve.baseChange ℚ _ W F _ inst₁ =
      @WeierstrassCurve.baseChange ℚ _ W F _ inst₂ := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange]
  congr 1
  exact RingHom.ext_rat _ _

section PadicEquivHelpers

private local instance (priority := 2000) instAlgRatAdic {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ] (v : HeightOneSpectrum R) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion R ℚ v

/-- Ring isomorphism between `v.adicCompletion ℚ` and `ℚ_[p]` when `primesEquiv v = p`. -/
private def padicRingEquivOfEq {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
    [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ]
    (v : HeightOneSpectrum R) {p : Nat.Primes} (hp : primesEquiv v = p) :
    v.adicCompletion ℚ ≃+* ℚ_[p] :=
  hp ▸ (adicCompletion.padicEquiv v).toRingEquiv

/-- Ring isomorphism between `v.adicCompletionIntegers ℚ` and `ℤ_[p]` when `primesEquiv v = p`. -/
private def padicIntRingEquivOfEq {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
    [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ]
    (v : HeightOneSpectrum R) {p : Nat.Primes} (hp : primesEquiv v = p) :
    v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
  hp ▸ (adicCompletionIntegers.padicIntEquiv v).toRingEquiv

private theorem padicRingEquivOfEq_algebraMap {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ]
    (v : HeightOneSpectrum R) {p : Nat.Primes} (hp : primesEquiv v = p)
    (r : v.adicCompletionIntegers ℚ) :
    padicRingEquivOfEq v hp (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) r) =
      algebraMap ℤ_[p] ℚ_[p] (padicIntRingEquivOfEq v hp r) := by
  subst hp
  exact (adicCompletionIntegers.coe_padicIntEquiv_apply v r).symm

private theorem padicRingEquivOfEq_symm_algebraMap {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ]
    (v : HeightOneSpectrum R) {p : Nat.Primes} (hp : primesEquiv v = p)
    (s : ℤ_[p]) :
    (padicRingEquivOfEq v hp).symm (algebraMap ℤ_[p] ℚ_[p] s) =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
        ((padicIntRingEquivOfEq v hp).symm s) := by
  subst hp
  exact (adicCompletionIntegers.coe_padicIntEquiv_symm_apply v s).symm

end PadicEquivHelpers

/-- A globally minimal equation over `ℤ` for `M : WeierstrassCurve ℚ` is also globally minimal
over `𝓞 ℚ`. -/
theorem isGlobalMinimal_ringOfIntegers_rat {M : WeierstrassCurve ℚ} [M.IsElliptic]
    (hM : WeierstrassCurve.IsGlobalMinimal ℤ M) :
    WeierstrassCurve.IsGlobalMinimal (𝓞 ℚ) M := by
  refine WeierstrassCurve.IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  let p : Nat.Primes := primesEquiv v
  let u : HeightOneSpectrum ℤ := primesEquiv.symm p
  have hu : primesEquiv u = p := primesEquiv.apply_symm_apply p
  have hmin_u_inst :
      (@WeierstrassCurve.baseChange ℚ _ M (u.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u)).IsMinimal
        (u.adicCompletionIntegers ℚ) :=
    hM.isMinimal_adicCompletionIntegers u
  let eF : u.adicCompletion ℚ ≃+* v.adicCompletion ℚ :=
    (padicRingEquivOfEq u hu).trans (padicRingEquivOfEq v rfl).symm
  let eR : u.adicCompletionIntegers ℚ ≃+* v.adicCompletionIntegers ℚ :=
    (padicIntRingEquivOfEq u hu).trans (padicIntRingEquivOfEq v rfl).symm
  have hcomm : ∀ r : u.adicCompletionIntegers ℚ,
      eF (algebraMap (u.adicCompletionIntegers ℚ) (u.adicCompletion ℚ) r) =
        algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) (eR r) := fun r ↦ by
    change (padicRingEquivOfEq v rfl).symm
      (padicRingEquivOfEq u hu (algebraMap _ _ r)) = _
    rw [padicRingEquivOfEq_algebraMap u hu r, padicRingEquivOfEq_symm_algebraMap v rfl]
    rfl
  have hmap : (@WeierstrassCurve.baseChange ℚ _ M (u.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u)).map eF.toRingHom =
      @WeierstrassCurve.baseChange ℚ _ M (v.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have hmin_v : (@WeierstrassCurve.baseChange ℚ _ M (v.adicCompletion ℚ) _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)).IsMinimal
        (v.adicCompletionIntegers ℚ) := by
    rw [← hmap]
    have := hmin_u_inst
    exact isMinimal_of_ringEquiv eR eF hcomm _
  exact (WeierstrassCurve.isMinimal_adicCompletionIntegers_baseChange_iff v M).mp hmin_v

/-- For every elliptic curve `E / ℚ`, the norm of `FormalConjectures.minimalDiscriminant E` equals
`|Δ(E.reducedMinimalModel)|`. -/
theorem absNorm_minimalDiscriminant_eq_abs_Δ_reducedMinimalModel (E : WeierstrassCurve ℚ)
    [E.IsElliptic] :
    ((FormalConjectures.minimalDiscriminant E).absNorm : ℝ) =
      |(E.reducedMinimalModel.Δ : ℝ)| := by
  set M := E.reducedMinimalModel
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_reducedMinimalModel E
  have hM : WeierstrassCurve.IsGlobalMinimal ℤ M :=
    (WeierstrassCurve.isReducedMinimal_reducedMinimalModel E).isGlobalMinimal
  have hM_O : WeierstrassCurve.IsGlobalMinimal (𝓞 ℚ) M :=
    isGlobalMinimal_ringOfIntegers_rat hM
  have : M.IsIntegral ℤ := hM.isIntegral
  set d : ℤ := (M.integralModel ℤ).Δ
  have hd_rat : (d : ℚ) = M.Δ := by
    simpa [d] using WeierstrassCurve.integralModel_Δ_eq ℤ M
  have hd_O : algebraMap (𝓞 ℚ) ℚ (d : 𝓞 ℚ) = M.Δ := by
    simpa using hd_rat
  have hideal : FormalConjectures.minimalDiscriminant E = Ideal.span {(d : 𝓞 ℚ)} := by
    have hcongr : ∀ (W₁ W₂ : WeierstrassCurve ℚ) [W₁.IsElliptic] [W₂.IsElliptic],
        W₁ = W₂ → WeierstrassCurve.minimalDiscriminantIdeal (𝓞 ℚ) W₁ =
          WeierstrassCurve.minimalDiscriminantIdeal (𝓞 ℚ) W₂ := by
      rintro W₁ _ _ _ rfl; rfl
    rw [minimalDiscriminant_eq_minimalDiscriminantIdeal E,
      ← WeierstrassCurve.minimalDiscriminantIdeal_smul (𝓞 ℚ) C E,
      hcongr (C • E) M hC,
      WeierstrassCurve.minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal hM_O hd_O]
  have hnorm_d : Algebra.norm ℤ (d : 𝓞 ℚ) = d := by
    have heq : (d : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) d := rfl
    rw [heq, Algebra.norm_algebraMap]
    let eLin : 𝓞 ℚ ≃ₗ[ℤ] ℤ :=
      { __ := Rat.ringOfIntegersEquiv
        map_smul' := fun n x ↦ by simp }
    have hfin : Module.finrank ℤ (𝓞 ℚ) = 1 := by
      rw [LinearEquiv.finrank_eq eLin, Module.finrank_self]
    rw [hfin, pow_one]
  rw [hideal, Ideal.absNorm_span_singleton, hnorm_d, ← hd_rat]
  simp [Int.cast_abs]

/-- **Global period bridge over `ℚ`**: for every elliptic curve `E / ℚ`,
`FormalConjectures.period E = E.minimalRealPeriod`. -/
theorem period_eq_minimalRealPeriod (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    FormalConjectures.period E = E.minimalRealPeriod := by
  classical
  unfold FormalConjectures.period
  have hprod :
      (∏ v : NumberField.InfinitePlace ℚ,
        if hv : v.IsReal then
          FormalConjectures.realPeriod (E.map <| NumberField.InfinitePlace.embedding_of_isReal hv)
        else FormalConjectures.complexPeriod (E.map v.embedding)) =
      (E.baseChange ℝ).realPeriod := by
    rw [Fintype.prod_subsingleton _ Rat.infinitePlace]
    have hreal : (Rat.infinitePlace : NumberField.InfinitePlace ℚ).IsReal :=
      NumberField.InfinitePlace.isReal_iff.mpr (by ext x; simp)
    simp only [hreal, ↓reduceDIte]
    have hmap : E.map (NumberField.InfinitePlace.embedding_of_isReal hreal) = E.baseChange ℝ := by
      rw [WeierstrassCurve.baseChange]
      congr 1
      exact RingHom.ext_rat _ _
    rw [hmap, realPeriod_eq]
  rw [hprod, Algebra.norm_self, MonoidHom.id_apply,
    absNorm_minimalDiscriminant_eq_abs_Δ_reducedMinimalModel E]
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_reducedMinimalModel E
  have hM : WeierstrassCurve.IsGlobalMinimal ℤ (C • E) := by
    have hcongr : ∀ (W₁ W₂ : WeierstrassCurve ℚ) [W₁.IsElliptic] [W₂.IsElliptic],
        W₁ = W₂ → WeierstrassCurve.IsGlobalMinimal ℤ W₂ →
          WeierstrassCurve.IsGlobalMinimal ℤ W₁ := by
      rintro W₁ _ _ _ rfl h; exact h
    exact hcongr (C • E) E.reducedMinimalModel hC
      (WeierstrassCurve.isReducedMinimal_reducedMinimalModel E).isGlobalMinimal
  rw [E.minimalRealPeriod_eq_abs_mul hM]
  congr 1
  have hΔ : (E.reducedMinimalModel.Δ : ℚ) = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 * E.Δ := by
    rw [← hC, WeierstrassCurve.variableChange_Δ]
  have hΔR : (E.reducedMinimalModel.Δ : ℝ) = ((C.u : ℚ) : ℝ)⁻¹ ^ 12 * (E.Δ : ℝ) := by
    have := congrArg (fun q : ℚ ↦ (q : ℝ)) hΔ
    simpa [Units.val_inv_eq_inv_val] using this
  have hEΔ : (E.Δ : ℝ) ≠ 0 := by exact_mod_cast E.isUnit_Δ.ne_zero
  have hCu : ((C.u : ℚ) : ℝ) ≠ 0 := by exact_mod_cast C.u.ne_zero
  have hratio : |(E.Δ : ℝ)| / |(E.reducedMinimalModel.Δ : ℝ)| = |((C.u : ℚ) : ℝ)| ^ 12 := by
    rw [hΔR, abs_mul, abs_pow, abs_inv]
    field_simp [abs_ne_zero.mpr hEΔ, abs_ne_zero.mpr hCu]
  rw [hratio, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num

/-! ### 4. Tamagawa product bridge -/

/-- For any subgroup `H` of an additive commutative group `G`, the cardinality of the set of
additive translates `(P + ·) '' H` equals `H.index`. -/
private theorem natCard_range_translate_eq_index {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    Nat.card (Set.range fun P : G ↦ (P + ·) '' (H : Set G)) = H.index := by
  have heq : ∀ P Q : G, ((P + ·) '' (H : Set G) = (Q + ·) '' (H : Set G)) ↔
      (P : G ⧸ H) = (Q : G ⧸ H) := by
    intro P Q
    rw [QuotientAddGroup.eq]
    constructor
    · intro h
      have hQ : Q ∈ (P + ·) '' (H : Set G) := by
        rw [h]
        exact ⟨0, H.zero_mem, by simp⟩
      obtain ⟨h₀, hh₀, hPQ⟩ := hQ
      dsimp only at hPQ
      have : -P + Q = h₀ := by rw [← hPQ]; abel
      rwa [this]
    · intro hPQ
      ext x
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨(-Q + P) + a, H.add_mem (by simpa [neg_add_rev] using H.neg_mem hPQ) ha, ?_⟩
        abel
      · rintro ⟨b, hb, rfl⟩
        refine ⟨(-P + Q) + b, H.add_mem hPQ hb, ?_⟩
        abel
  let f : G ⧸ H → Set.range (fun P : G ↦ (P + ·) '' (H : Set G)) :=
    Quotient.lift (fun P ↦ ⟨(P + ·) '' (H : Set G), P, rfl⟩)
      fun P Q h ↦ Subtype.ext ((heq P Q).mpr (Quotient.sound h))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using QuotientAddGroup.induction_on with
      | H P =>
        induction b using QuotientAddGroup.induction_on with
        | H Q =>
          exact (heq P Q).mp (congrArg Subtype.val hab)
    · rintro ⟨S, P, rfl⟩
      exact ⟨(P : G ⧸ H), rfl⟩
  rw [AddSubgroup.index, ← Nat.card_congr (Equiv.ofBijective f hf_bij)]

/-- Over a DVR `R = v.valuationSubring` with fraction field `F`, `FormalConjectures.nonsingularReduction`
for an integral model `W₀ : WeierstrassCurve R` is the preimage of Tau Ceti's subgroup
`WeierstrassCurve.Affine.nonsingularReduction v` under `toAffineAddEquiv`. -/
theorem mem_nonsingularReduction_iff_toAffine {F Γ₀ : Type*} [Field F] [DecidableEq F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [IsDiscreteValuationRing v.valuationSubring]
    (W₀ : WeierstrassCurve v.valuationSubring)
    (P : (W₀.baseChange F).toProjective.Point) :
    P ∈ FormalConjectures.nonsingularReduction F W₀.toProjective ↔
      WeierstrassCurve.Projective.Point.toAffineAddEquiv (W₀.baseChange F).toProjective P ∈
        (W₀.baseChange F).toAffine.nonsingularReduction v := by
  have : WeierstrassCurve.IsIntegral v.valuationSubring (W₀.baseChange F) := ⟨W₀, rfl⟩
  have hint : WeierstrassCurve.integralModel v.valuationSubring (W₀.baseChange F) = W₀ :=
    WeierstrassCurve.integralModel_eq_of_baseChange_eq rfl
  set Pa := WeierstrassCurve.Projective.Point.toAffineAddEquiv (W₀.baseChange F).toProjective P
  have hPa_proj : Pa.toProjective = P := by
    simpa [Pa] using (WeierstrassCurve.Projective.Point.toAffineAddEquiv
      (W₀.baseChange F).toProjective).symm_apply_apply P
  rw [WeierstrassCurve.Affine.mem_nonsingularReduction_iff, hint]
  constructor
  · rintro ⟨q, hq_pt, hq_ns⟩
    have hq_ne : (IsLocalRing.residue v.valuationSubring ∘ q) ≠ 0 :=
      WeierstrassCurve.Projective.ne_zero_of_nonsingular hq_ns
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hq_ne
    have hunit : IsUnit (q i) := by
      by_contra hnu
      exact hi ((IsLocalRing.residue_eq_zero_iff (q i)).mpr
        ((IsLocalRing.mem_maximalIdeal (q i)).mpr hnu))
    have hunim : Module.IsUnimodular v.valuationSubring q := IsUnit.isUnimodular_pi hunit
    have hP_pt : Pa.toProjective.point = ⟦algebraMap v.valuationSubring F ∘ q⟧ := by
      rw [hPa_proj]
      exact hq_pt
    rw [WeierstrassCurve.Affine.Point.reduction_eq_mk v hunim hP_pt,
      WeierstrassCurve.Projective.nonsingularLift_iff]
    exact hq_ns
  · intro hns
    obtain ⟨q, -, hq_unim, hq_pt⟩ :=
      WeierstrassCurve.Affine.Point.exists_isUnimodular_toProjective_point_eq v Pa
    rw [WeierstrassCurve.Affine.Point.reduction_eq_mk v hq_unim hq_pt,
      WeierstrassCurve.Projective.nonsingularLift_iff] at hns
    refine ⟨q, ?_, hns⟩
    rw [← hPa_proj]
    exact hq_pt

/-- Over a DVR `R = v.valuationSubring`, `FormalConjectures.tamagawaNumber F W₀.toProjective`
equals `((W₀.baseChange F).toAffine.nonsingularReduction v).index`. -/
theorem tamagawaNumber_eq_index {F Γ₀ : Type*} [Field F] [DecidableEq F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [IsDiscreteValuationRing v.valuationSubring]
    (W₀ : WeierstrassCurve v.valuationSubring) :
    FormalConjectures.tamagawaNumber F W₀.toProjective =
      ((W₀.baseChange F).toAffine.nonsingularReduction v).index := by
  have : WeierstrassCurve.IsIntegral v.valuationSubring (W₀.baseChange F) := ⟨W₀, rfl⟩
  let e := WeierstrassCurve.Projective.Point.toAffineAddEquiv (W₀.baseChange F).toProjective
  let H := (W₀.baseChange F).toAffine.nonsingularReduction v
  let H' : AddSubgroup (W₀.baseChange F).toProjective.Point := H.comap e.toAddMonoidHom
  have hset : FormalConjectures.nonsingularReduction F W₀.toProjective = (H' : Set _) := by
    ext P
    exact mem_nonsingularReduction_iff_toAffine v W₀ P
  rw [FormalConjectures.tamagawaNumber, hset, natCard_range_translate_eq_index H']
  have hquot : ((W₀.baseChange F).toProjective.Point ⧸ H') ≃+
      ((W₀.baseChange F).toAffine.Point ⧸ H) :=
    QuotientAddGroup.congr H' H e (by
      ext Q
      simp only [H', AddSubgroup.mem_map, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
      exact ⟨fun ⟨x, hx, hxq⟩ ↦ hxq ▸ hx, fun hQ ↦ ⟨e.symm Q, by simpa using hQ, e.apply_symm_apply Q⟩⟩)
  exact Nat.card_congr hquot.toEquiv

/-- Transport of `FormalConjectures.tamagawaNumber` along a compatible ring isomorphism
`(eR : R₁ ≃+* R₂, eF : F₁ ≃+* F₂)`. -/
private theorem tamagawaNumber_map_ringEquiv
    {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra R₁ F₁] [IsFractionRing R₁ F₁]
    [Algebra R₂ F₂] [IsFractionRing R₂ F₂]
    (eR : R₁ ≃+* R₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ r : R₁, eF (algebraMap R₁ F₁ r) = algebraMap R₂ F₂ (eR r))
    (W₁ : WeierstrassCurve R₁) :
    FormalConjectures.tamagawaNumber F₁ W₁.toProjective =
      FormalConjectures.tamagawaNumber F₂ (W₁.map eR.toRingHom).toProjective := by
  classical
  have hW_eq : (W₁.baseChange F₁).map eF.toRingHom = (W₁.map eR.toRingHom).baseChange F₂ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
      WeierstrassCurve.map_map]
    congr 1
    ext r
    exact hcomm r
  let e_aff : (W₁.baseChange F₁).toAffine.Point ≃+
      ((W₁.map eR.toRingHom).baseChange F₂).toAffine.Point :=
    (WeierstrassCurve.Affine.Point.mapAlongAddEquiv (W := (W₁.baseChange F₁).toAffine)
      eF.toRingHom eF.bijective).trans
      (AddEquiv.cast (M := fun W : WeierstrassCurve.Affine F₂ ↦ W.Point)
        (congrArg WeierstrassCurve.toAffine hW_eq))
  let e_proj : (W₁.baseChange F₁).toProjective.Point ≃+
      ((W₁.map eR.toRingHom).baseChange F₂).toProjective.Point :=
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).trans <|
      e_aff.trans (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).symm
  have hres : ∀ P : (W₁.baseChange F₁).toProjective.Point,
      P ∈ FormalConjectures.nonsingularReduction F₁ W₁.toProjective ↔
        e_proj P ∈ FormalConjectures.nonsingularReduction F₂ (W₁.map eR.toRingHom).toProjective := by
    intro P
    have hpt_eq : ∀ q : Fin 3 → R₁,
        P.point = ⟦algebraMap R₁ F₁ ∘ q⟧ ↔
          (e_proj P).point = ⟦algebraMap R₂ F₂ ∘ (eR ∘ q)⟧ := by
      intro q
      set Pa := WeierstrassCurve.Projective.Point.toAffineAddEquiv _ P
      have hP : Pa.toProjective = P :=
        (WeierstrassCurve.Projective.Point.toAffineAddEquiv _).symm_apply_apply P
      have heP : (e_aff Pa).toProjective = e_proj P := rfl
      rw [← heP, ← hP]
      rcases Pa with _ | ⟨x, y, hxy⟩
      · simp only [WeierstrassCurve.Affine.Point.toProjective,
          ← WeierstrassCurve.Affine.Point.zero_def, map_zero,
          WeierstrassCurve.Projective.Point.fromAffine_zero,
          WeierstrassCurve.Projective.Point.zero_point]
        constructor <;> intro h
        · obtain ⟨u, hu⟩ := Quotient.exact h
          refine Quotient.sound ⟨Units.map eF.toMonoidHom u, ?_⟩
          ext i
          have hi := congrFun hu i
          have := congrArg eF hi
          fin_cases i <;> simp [hcomm, Units.smul_def] at this ⊢ <;> exact this
        · obtain ⟨u, hu⟩ := Quotient.exact h
          refine Quotient.sound ⟨Units.map eF.symm.toMonoidHom u, ?_⟩
          ext i
          have hi := congrFun hu i
          have := congrArg eF.symm hi
          fin_cases i <;> simp [← hcomm, Units.smul_def] at this ⊢ <;> exact this
      · have haff_some : e_aff (WeierstrassCurve.Affine.Point.some x y hxy) =
            WeierstrassCurve.Affine.Point.some (eF x) (eF y)
              (by
                rw [← hW_eq]
                exact (WeierstrassCurve.Affine.map_nonsingular (W₁.baseChange F₁).toAffine
                  eF.injective x y).mpr hxy) := by
          have hcast : ∀ (V₁ V₂ : WeierstrassCurve.Affine F₂) (hV : V₁ = V₂) (a b : F₂)
              (h₁ : V₁.Nonsingular a b) (h₂ : V₂.Nonsingular a b),
              AddEquiv.cast (M := fun W : WeierstrassCurve.Affine F₂ ↦ W.Point) hV
                (WeierstrassCurve.Affine.Point.some a b h₁) =
                WeierstrassCurve.Affine.Point.some a b h₂ := by
            rintro V₁ _ rfl a b h₁ h₂; rfl
          exact hcast _ _ (congrArg WeierstrassCurve.toAffine hW_eq) (eF x) (eF y) _ _
        rw [haff_some]
        simp only [WeierstrassCurve.Affine.Point.toProjective,
          WeierstrassCurve.Projective.Point.fromAffine_some,
          WeierstrassCurve.Projective.Point.mk_point]
        constructor <;> intro h
        · obtain ⟨u, hu⟩ := Quotient.exact h
          refine Quotient.sound ⟨Units.map eF.toMonoidHom u, ?_⟩
          ext i
          have hi := congrFun hu i
          have := congrArg eF hi
          fin_cases i <;> simp [hcomm, Units.smul_def] at this ⊢ <;> exact this
        · obtain ⟨u, hu⟩ := Quotient.exact h
          refine Quotient.sound ⟨Units.map eF.symm.toMonoidHom u, ?_⟩
          ext i
          have hi := congrFun hu i
          have := congrArg eF.symm hi
          fin_cases i <;> simp [← hcomm, Units.smul_def] at this ⊢ <;> exact this
    let eκ : IsLocalRing.ResidueField R₁ ≃+* IsLocalRing.ResidueField R₂ :=
      IsLocalRing.ResidueField.mapEquiv eR
    have hκ_comm : ∀ r : R₁,
        IsLocalRing.residue R₂ (eR r) = eκ (IsLocalRing.residue R₁ r) := fun r ↦ by
      simp [eκ]
    have hWκ : (W₁.map eR.toRingHom).toProjective.map (IsLocalRing.residue R₂) =
        (W₁.toProjective.map (IsLocalRing.residue R₁)).map eκ.toRingHom := by
      show ((W₁.map eR.toRingHom).map (IsLocalRing.residue R₂)).toProjective =
        ((W₁.map (IsLocalRing.residue R₁)).map eκ.toRingHom).toProjective
      congr 1
    constructor
    · rintro ⟨q, hq_pt, hq_ns⟩
      refine ⟨eR ∘ q, (hpt_eq q).mp hq_pt, ?_⟩
      rw [hWκ]
      have hcomp : (fun i ↦ IsLocalRing.residue R₂ ((eR ∘ q) i)) =
          eκ ∘ (fun i ↦ IsLocalRing.residue R₁ (q i)) := by
        ext i; exact hκ_comm (q i)
      rw [hcomp]
      exact (WeierstrassCurve.Projective.map_nonsingular
        (W₁.toProjective.map (IsLocalRing.residue R₁)) eκ.injective
        (fun i ↦ IsLocalRing.residue R₁ (q i))).mpr hq_ns
    · rintro ⟨q₂, hq₂_pt, hq₂_ns⟩
      let q : Fin 3 → R₁ := eR.symm ∘ q₂
      have hq2 : eR ∘ q = q₂ := by ext i; simp [q]
      refine ⟨q, (hpt_eq q).mpr (hq2.symm ▸ hq₂_pt), ?_⟩
      rw [hWκ] at hq₂_ns
      have hcomp : (fun i ↦ IsLocalRing.residue R₂ (q₂ i)) =
          eκ ∘ (fun i ↦ IsLocalRing.residue R₁ (q i)) := by
        ext i; rw [← hq2]; exact hκ_comm (q i)
      rw [hcomp] at hq₂_ns
      exact (WeierstrassCurve.Projective.map_nonsingular
        (W₁.toProjective.map (IsLocalRing.residue R₁)) eκ.injective
        (fun i ↦ IsLocalRing.residue R₁ (q i))).mp hq₂_ns
  unfold FormalConjectures.tamagawaNumber
  have himg : ∀ P : (W₁.baseChange F₁).toProjective.Point,
      e_proj '' ((P + ·) '' FormalConjectures.nonsingularReduction F₁ W₁.toProjective) =
        (e_proj P + ·) '' FormalConjectures.nonsingularReduction F₂ (W₁.map eR.toRingHom).toProjective := by
    intro P
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e_proj x, (hres x).mp hx, by rw [map_add]⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : e_proj.symm z ∈ FormalConjectures.nonsingularReduction F₁ W₁.toProjective :=
        (hres (e_proj.symm z)).mpr (by rw [e_proj.apply_symm_apply]; exact hz)
      refine ⟨P + e_proj.symm z, ⟨e_proj.symm z, hz', rfl⟩, ?_⟩
      rw [map_add, e_proj.apply_symm_apply]
  have himg_symm : ∀ Q : ((W₁.map eR.toRingHom).baseChange F₂).toProjective.Point,
      e_proj.symm '' ((Q + ·) '' FormalConjectures.nonsingularReduction F₂ (W₁.map eR.toRingHom).toProjective) =
        (e_proj.symm Q + ·) '' FormalConjectures.nonsingularReduction F₁ W₁.toProjective := by
    intro Q
    have h1 := congrArg (Set.image e_proj.symm) (himg (e_proj.symm Q))
    rw [e_proj.apply_symm_apply, Set.image_image] at h1
    simpa only [AddEquiv.symm_apply_apply, Set.image_id'] using h1.symm
  let Φ : Set.range (fun P : (W₁.baseChange F₁).toProjective.Point ↦
        (P + ·) '' FormalConjectures.nonsingularReduction F₁ W₁.toProjective) ≃
      Set.range (fun Q : ((W₁.map eR.toRingHom).baseChange F₂).toProjective.Point ↦
        (Q + ·) '' FormalConjectures.nonsingularReduction F₂ (W₁.map eR.toRingHom).toProjective) :=
    { toFun := fun ⟨S, hS⟩ ↦ ⟨e_proj '' S, by
        obtain ⟨P, rfl⟩ := hS
        exact ⟨e_proj P, (himg P).symm⟩⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨e_proj.symm '' T, by
        obtain ⟨Q, rfl⟩ := hT
        exact ⟨e_proj.symm Q, (himg_symm Q).symm⟩⟩
      left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [Set.image_image]
        simp only [AddEquiv.symm_apply_apply, Set.image_id'])
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [Set.image_image]
        simp only [AddEquiv.apply_symm_apply, Set.image_id']) }
  exact Nat.card_congr Φ

/-- At each finite place `v : HeightOneSpectrum (𝓞 ℚ)` corresponding to `u : HeightOneSpectrum ℤ`,
the local Tamagawa number of `formal-conjectures` equals Tau Ceti's `E.tamagawaNumberAt u`. -/
theorem tamagawaNumber_rat_eq_tamagawaNumberAt (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    FormalConjectures.tamagawaNumber (v.adicCompletion ℚ)
        ((((E.toProjective.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).integralModel
          (v.adicCompletionIntegers ℚ)).toProjective) =
      E.tamagawaNumberAt (R := ℤ) (primesEquiv.symm (primesEquiv v)) := by
  classical
  set p : Nat.Primes := primesEquiv v
  set u : HeightOneSpectrum ℤ := primesEquiv.symm p
  have hu : primesEquiv u = p := primesEquiv.apply_symm_apply p
  set M := E.reducedMinimalModel
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_reducedMinimalModel E
  have hM : WeierstrassCurve.IsGlobalMinimal ℤ M :=
    (WeierstrassCurve.isReducedMinimal_reducedMinimalModel E).isGlobalMinimal
  have hM_O : WeierstrassCurve.IsGlobalMinimal (𝓞 ℚ) M :=
    isGlobalMinimal_ringOfIntegers_rat hM
  have : M.IsIntegral ℤ := hM.isIntegral
  set M₀ : WeierstrassCurve ℤ := M.integralModel ℤ
  have hM₀_rat : M₀.baseChange ℚ = M := WeierstrassCurve.baseChange_integralModel_eq ℤ M
  -- Work at `Fv = v.adicCompletion ℚ` and `Rv = v.adicCompletionIntegers ℚ`.
  set Fv := v.adicCompletion ℚ
  set Rv := v.adicCompletionIntegers ℚ
  have hM_bc_v : @WeierstrassCurve.baseChange ℚ _ M Fv _
      (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) =
      @WeierstrassCurve.baseChange ℚ _ M Fv _ DivisionRing.toRatAlgebra :=
    baseChange_rat_eq _ _ M
  have hmin_v : (@WeierstrassCurve.baseChange ℚ _ M Fv _ DivisionRing.toRatAlgebra).IsMinimal Rv := by
    rw [← hM_bc_v]
    exact hM_O.isMinimal_adicCompletionIntegers v
  have hMv_eq : (M₀.map (Int.castRingHom Rv)).baseChange Fv =
      @WeierstrassCurve.baseChange ℚ _ M Fv _ DivisionRing.toRatAlgebra := by
    rw [← hM₀_rat, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hLHS : FormalConjectures.tamagawaNumber Fv
        ((((E.toProjective.baseChange Fv).minimal Rv).integralModel Rv).toProjective) =
      FormalConjectures.tamagawaNumber Fv (M₀.map (Int.castRingHom Rv)).toProjective := by
    let Wv_min_int : WeierstrassCurve (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))).valuationSubring :=
      ((E.toProjective.baseChange Fv).minimal Rv).integralModel Rv
    let Wv_M_int : WeierstrassCurve (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))).valuationSubring :=
      M₀.map (Int.castRingHom Rv)
    have h1 := tamagawaNumber_eq_index (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))) Wv_min_int
    have h2 := tamagawaNumber_eq_index (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))) Wv_M_int
    change FormalConjectures.tamagawaNumber Fv Wv_min_int.toProjective =
      FormalConjectures.tamagawaNumber Fv Wv_M_int.toProjective
    rw [h1, h2]
    have hbase1 : Wv_min_int.baseChange Fv = (E.toProjective.baseChange Fv).minimal Rv :=
      WeierstrassCurve.baseChange_integralModel_eq Rv _
    have : WeierstrassCurve.IsIntegral (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))).valuationSubring
        ((E.toProjective.baseChange Fv).minimal Rv) := ⟨Wv_min_int, hbase1.symm⟩
    have : WeierstrassCurve.IsIntegral (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))).valuationSubring
        (@WeierstrassCurve.baseChange ℚ _ M Fv _ DivisionRing.toRatAlgebra) := ⟨Wv_M_int, hMv_eq.symm⟩
    have hidx1 : ∀ (W₁ W₂ : WeierstrassCurve Fv)
        [WeierstrassCurve.IsIntegral (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))).valuationSubring W₁]
        [WeierstrassCurve.IsIntegral (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))).valuationSubring W₂],
        W₁ = W₂ →
        (W₁.toAffine.nonsingularReduction (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ)))).index =
        (W₂.toAffine.nonsingularReduction (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ)))).index := by
      rintro W₁ _ _ _ rfl; rfl
    have hMv_eq' : Wv_M_int.baseChange Fv =
        @WeierstrassCurve.baseChange ℚ _ M Fv _ DivisionRing.toRatAlgebra := hMv_eq
    rw [hidx1 _ _ hbase1, hidx1 _ _ hMv_eq']
    have hCv : C.baseChange Fv • (E.toProjective.baseChange Fv : WeierstrassCurve Fv) =
        @WeierstrassCurve.baseChange ℚ _ M Fv _ DivisionRing.toRatAlgebra := by
      show C.baseChange Fv • (@WeierstrassCurve.baseChange ℚ _ E Fv _ DivisionRing.toRatAlgebra) = _
      rw [WeierstrassCurve.baseChange_smul_baseChange, hC]
    have : (@WeierstrassCurve.baseChange ℚ _ M Fv _ DivisionRing.toRatAlgebra).IsMinimal
        (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))).valuationSubring := hmin_v
    have hE_eq := (E.toProjective.baseChange Fv : WeierstrassCurve Fv).tamagawaNumber_eq_index_of_isMinimal_smul
      (Valued.v : Valuation Fv (WithZero (Multiplicative ℤ))) (C.baseChange Fv) hCv
    rw [← hE_eq, WeierstrassCurve.tamagawaNumber_def]
    rfl
  -- Work at `Fu = u.adicCompletion ℚ` and `Ru = u.adicCompletionIntegers ℚ`.
  set Fu := u.adicCompletion ℚ
  set Ru := u.adicCompletionIntegers ℚ
  have hMu_eq : (M₀.map (Int.castRingHom Ru)).baseChange Fu =
      @WeierstrassCurve.baseChange ℚ _ M Fu _ (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u) := by
    rw [← hM₀_rat, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hRHS : E.tamagawaNumberAt (R := ℤ) u =
      FormalConjectures.tamagawaNumber Fu (M₀.map (Int.castRingHom Ru)).toProjective := by
    rw [WeierstrassCurve.tamagawaNumberAt_def]
    let Wu_M_int : WeierstrassCurve (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ))).valuationSubring :=
      M₀.map (Int.castRingHom Ru)
    have h2 := tamagawaNumber_eq_index (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ))) Wu_M_int
    change _ = FormalConjectures.tamagawaNumber Fu Wu_M_int.toProjective
    have : WeierstrassCurve.IsIntegral (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ))).valuationSubring
        (@WeierstrassCurve.baseChange ℚ _ M Fu _ (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u)) :=
      ⟨Wu_M_int, hMu_eq.symm⟩
    have hidx2 : ∀ (W₁ W₂ : WeierstrassCurve Fu)
        [WeierstrassCurve.IsIntegral (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ))).valuationSubring W₁]
        [WeierstrassCurve.IsIntegral (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ))).valuationSubring W₂],
        W₁ = W₂ →
        (W₁.toAffine.nonsingularReduction (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ)))).index =
        (W₂.toAffine.nonsingularReduction (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ)))).index := by
      rintro W₁ _ _ _ rfl; rfl
    have hMu_eq' : Wu_M_int.baseChange Fu =
        @WeierstrassCurve.baseChange ℚ _ M Fu _ (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u) := hMu_eq
    rw [h2, hidx2 _ _ hMu_eq']
    have hCu : (@WeierstrassCurve.VariableChange.baseChange ℚ _ C Fu _
        (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u)) •
        (@WeierstrassCurve.baseChange ℚ _ E Fu _
          (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u)) =
        @WeierstrassCurve.baseChange ℚ _ M Fu _
          (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u) := by
      rw [WeierstrassCurve.baseChange_smul_baseChange, hC]
    have : (@WeierstrassCurve.baseChange ℚ _ M Fu _
        (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u)).IsMinimal
        (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ))).valuationSubring :=
      hM.isMinimal_adicCompletionIntegers u
    have hcongr :
        (@WeierstrassCurve.baseChange ℚ _ E Fu _
          (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u)).tamagawaNumber (ValuativeRel.valuation Fu) =
        (@WeierstrassCurve.baseChange ℚ _ E Fu _
          (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u)).tamagawaNumber
          (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ))) :=
      WeierstrassCurve.tamagawaNumber_congr _ _
        (ValuativeRel.isEquiv (ValuativeRel.valuation Fu)
          (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ))))
    rw [hcongr]
    exact (@WeierstrassCurve.baseChange ℚ _ E Fu _
        (HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ u)).tamagawaNumber_eq_index_of_isMinimal_smul
      (Valued.v : Valuation Fu (WithZero (Multiplicative ℤ))) _ hCu
  -- Transport `M₀` from `Rv` to `Ru` via `ℤ_[p]`.
  rw [hLHS, hRHS]
  let eF : Fv ≃+* Fu := (padicRingEquivOfEq v rfl).trans (padicRingEquivOfEq u hu).symm
  let eR : Rv ≃+* Ru := (padicIntRingEquivOfEq v rfl).trans (padicIntRingEquivOfEq u hu).symm
  have hcomm : ∀ r : Rv, eF (algebraMap Rv Fv r) = algebraMap Ru Fu (eR r) := fun r ↦ by
    change (padicRingEquivOfEq u hu).symm (padicRingEquivOfEq v rfl (algebraMap _ _ r)) = _
    rw [padicRingEquivOfEq_algebraMap v rfl r, padicRingEquivOfEq_symm_algebraMap u hu]
    rfl
  have hM_map : (M₀.map (Int.castRingHom Rv)).map eR.toRingHom = M₀.map (Int.castRingHom Ru) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [← hM_map]
  exact tamagawaNumber_map_ringEquiv eR eF hcomm (M₀.map (Int.castRingHom Rv))

/-- **Tamagawa product bridge over `ℚ`**: for every elliptic curve `E / ℚ`,
`FormalConjectures.tamagawaProduct E.toProjective = E.tamagawaProduct (R := ℤ)`. -/
theorem tamagawaProduct_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    FormalConjectures.tamagawaProduct E.toProjective = E.tamagawaProduct (R := ℤ) := by
  rw [FormalConjectures.tamagawaProduct, WeierstrassCurve.tamagawaProduct_def]
  let e : HeightOneSpectrum (𝓞 ℚ) ≃ HeightOneSpectrum ℤ :=
    (primesEquiv (R := 𝓞 ℚ)).trans (primesEquiv (R := ℤ)).symm
  refine (finprod_congr fun v ↦ ?_).trans
    (finprod_comp_equiv e (f := fun u : HeightOneSpectrum ℤ ↦ E.tamagawaNumberAt (R := ℤ) u))
  have hbc :
      @WeierstrassCurve.Projective.baseChange ℚ Rat.instField.toCommRing E.toProjective
        (v.adicCompletion ℚ) (HeightOneSpectrum.adicCompletion.instField ℚ v).toCommRing
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) =
      E.toProjective.baseChange (v.adicCompletion ℚ) := by
    show (E.map _).toProjective = (E.map _).toProjective
    congr 1
    exact congrArg (E.map) (Subsingleton.elim _ _)
  have hfn : ∀ (W₁ W₂ : WeierstrassCurve.Projective (v.adicCompletion ℚ))
      [W₁.IsElliptic] [W₂.IsElliptic], W₁ = W₂ →
      FormalConjectures.tamagawaNumber (v.adicCompletion ℚ)
          (((W₁.minimal (v.adicCompletionIntegers ℚ)).integralModel
            (v.adicCompletionIntegers ℚ)).toProjective) =
      FormalConjectures.tamagawaNumber (v.adicCompletion ℚ)
          (((W₂.minimal (v.adicCompletionIntegers ℚ)).integralModel
            (v.adicCompletionIntegers ℚ)).toProjective) := by
    rintro W₁ _ _ _ rfl; rfl
  exact (hfn _ _ hbc).trans (tamagawaNumber_rat_eq_tamagawaNumberAt E v)

end TauTrack.BSDBridge
