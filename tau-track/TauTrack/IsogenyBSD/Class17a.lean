/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.IsogenyBSD.TwoIsogenyDescent
public import TauTrack.BSDBridge.StrongBSDCurves
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant
import all Mathlib.Basic.Real.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Ratio
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
import all TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.LSeries.Continuation
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import all TauTrack.BSDBridge.Statements
import all TauTrack.BSDLadder.Curve17a1
import all TauTrack.IsogenyBSD.TwoIsogenyDescent
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import all TauTrack.Szpiro.SelmerDual11

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for the isogeny class of `X₀(17)`

Cremona's isogeny class **`17a`** consists of four elliptic curves of conductor `17`, linked by
a star of 2-isogenies centered at `17a2`:

* **`17a1 = X₀(17)`** (`Level17.E17Q`, `[1, -1, 1, -1, -14]`, `Δ = -17⁴`, `c₁₇ = 4`, `#tors = 4`):
  already proved in `BSDBridge.StrongBSDCurves.strongBSD_curve17a1`.
* **`17a2`** (`[1, -1, 1, -6, -4]`, `Δ = 17²`, `c₁₇ = 2`, `#tors = 4`):
  reached along `17a1 → 17a2` via `twoIsogeny 30 289` (`|c| = 2`, `r_ℝ = 1`, `#Sel ≤ 2 = index`).
* **`17a3`** (`[1, -1, 1, -91, -310]`, `Δ = 17`, `c₁₇ = 1`, `#tors = 2`):
  reached along `17a2 → 17a3` via `twoIsogeny 33 272` (`|c| = 1`, `r_ℝ = 1/2`, `#Sel ≤ 4 = index`).
* **`17a4`** (`[1, -1, 1, -1, 0]`, `Δ = 17`, `c₁₇ = 1`, `#tors = 4`):
  reached along `17a2 → 17a4` via `twoIsogeny (-18) 17` (`|c| = 2`, `r_ℝ = 1`, `#Sel ≤ 2 = index`).

Each edge is constructed without bespoke Vélu formulas by conjugating `TwoIsogenyDescent.twoIsogeny`
by explicit rational changes of variables, computing the dual Selmer bound via
`card_selmerGroup_twoIsogeny_le` and the general real / 2-adic obstructions, computing the dual
image index directly from `natCard_ker_eq_two_of_degree_eq_two`, and transferring rank 0, `Ш = 0`,
`BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD` via
`Transfer.strongBSD_target_of_isogeny_of_dual_selmer_le`.

## Main results

* `strongBSD_curve17a2`, `strongBSD_curve17a3`, `strongBSD_curve17a4`: unconditional
  `FormalConjectures.StrongBSD` for `17a2`, `17a3`, and `17a4`.
* `strongBSD_isogenyClass_X₀_17`: unconditional `FormalConjectures.StrongBSD` for all four curves
  in Cremona's isogeny class `17a`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open TauCeti TauCeti.Isogeny TauCeti.GlobalNumberFields
open TauTrack.BSDLadder TauTrack.GenusOneBSD TauTrack.BSDBridge

namespace TauTrack.IsogenyBSD

/-! ### 1. General conjugation, rank-0 image index, and real Kummer ratio helpers -/

section ConjugatedTwoIsogeny

/-- **A 2-isogeny `E₁ → E₂` obtained by conjugating `twoIsogeny a b` by changes of variables**
`C₁ • E₁ = E_{a,b}` and `C₂ • E_{-2a, a² - 4b} = E₂`. -/
noncomputable def conjugatedTwoIsogeny
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂) :
    Isogeny E₁.toAffine E₂.toAffine :=
  letI := isElliptic_twoTorsionCurveQ hb hd
  letI := isElliptic_twoIsogenyTarget hb hd
  (variableChangeIsogeny C₂ (congrArg WeierstrassCurve.toAffine h₂)).comp
    ((twoIsogeny a b hb hd).comp
      (variableChangeIsogeny C₁ (congrArg WeierstrassCurve.toAffine h₁)))

theorem degree_conjugatedTwoIsogeny
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂) :
    (conjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂).degree = 2 := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  rw [conjugatedTwoIsogeny, Isogeny.degree_comp, Isogeny.degree_comp,
    Isogeny.degree_variableChangeIsogeny, Isogeny.degree_variableChangeIsogeny,
    degree_twoIsogeny, one_mul, mul_one]

/-- **Differential pullback of a conjugated 2-isogeny**:
`(C₂ ∘ twoIsogeny a b ∘ C₁)^* ω₂ = (C₁.u * C₂.u) • ω₁`. -/
theorem pullbackDifferential_conjugatedTwoIsogeny
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂) :
    (conjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂).pullbackDifferential
        (invariantDifferential E₂.toAffine) =
      ((C₁.u : ℚ) * (C₂.u : ℚ)) • invariantDifferential E₁.toAffine := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  rw [conjugatedTwoIsogeny, Isogeny.pullbackDifferential_comp, Isogeny.pullbackDifferential_comp,
    LinearMap.comp_apply, LinearMap.comp_apply,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential,
    map_smul, pullbackDifferential_twoIsogeny a b hb hd, one_smul, map_smul,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential, smul_smul, mul_comm]

/-- **Dual Selmer order of a conjugated 2-isogeny** equals that of `twoIsogeny a b`. -/
theorem card_selmerGroup_dual_conjugatedTwoIsogeny
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    Nat.card ((conjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂).dual.selmerGroup τ) =
      Nat.card ((twoIsogeny a b hb hd).dual.selmerGroup τ) := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  have h₁A : C₁ • E₁.toAffine = (twoTorsionCurveQ a b).toAffine :=
    congrArg WeierstrassCurve.toAffine h₁
  have h₂A : C₂ • (twoIsogenyTarget a b).toAffine = E₂.toAffine :=
    congrArg WeierstrassCurve.toAffine h₂
  have h₂' : C₂⁻¹ • E₂.toAffine = (twoIsogenyTarget a b).toAffine := by
    rw [← h₂A, inv_smul_smul]
  have hcomm : (twoIsogeny a b hb hd).comp (variableChangeIsogeny C₁ h₁A) =
      (variableChangeIsogeny C₂⁻¹ h₂').comp (conjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂) := by
    rw [conjugatedTwoIsogeny, ← Isogeny.comp_assoc,
      variableChangeIsogeny_inv_comp C₂ h₂A h₂', Isogeny.id_comp]
  exact card_selmerGroup_dual_congr_of_variableChange (conjugatedTwoIsogeny hb hd C₁ C₂ h₁ h₂)
    (twoIsogeny a b hb hd) C₁ C₂⁻¹ h₁A h₂' hcomm τ

/-- **Rank-0 dual image index formula for any degree-2 isogeny over `ℚ`**:
since `#ker(φ̂_ℚ) = 2`, the First Isomorphism Theorem yields
`[E₁(ℚ) : φ̂(E₂(ℚ))] * #E₂(ℚ)_tors = 2 * #E₁(ℚ)_tors`. -/
theorem index_range_dual_mul_card_torsion_of_deg_two
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hdeg : φ.degree = 2)
    (hrank₁ : Module.finrank ℤ E₁.toAffine.Point = 0) :
    (Hom.ofIsogeny φ.dual).pointMapHom.range.index *
        Nat.card (AddCommGroup.torsion E₂.toAffine.Point) =
      2 * Nat.card (AddCommGroup.torsion E₁.toAffine.Point) := by
  have hrank₂ : Module.finrank ℤ E₂.toAffine.Point = 0 :=
    (finrank_point_eq_of_isogeny φ).symm.trans hrank₁
  have hc₁ : Nat.card E₁.toAffine.Point = Nat.card (AddCommGroup.torsion E₁.toAffine.Point) :=
    card_point_eq_card_torsion_of_finrank_eq_zero E₁ hrank₁
  have hc₂ : Nat.card E₂.toAffine.Point = Nat.card (AddCommGroup.torsion E₂.toAffine.Point) :=
    card_point_eq_card_torsion_of_finrank_eq_zero E₂ hrank₂
  rw [← hc₁, ← hc₂]
  set f := (Hom.ofIsogeny φ.dual).pointMapHom
  have hker : Nat.card f.ker = 2 :=
    natCard_ker_eq_two_of_degree_eq_two (isUnit_iff_ne_zero.mpr (by norm_num))
      φ.dual (by rw [Isogeny.degree_dual, hdeg])
  have h1 : Nat.card f.range * Nat.card f.ker = Nat.card E₂.toAffine.Point := by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
    rw [← hq, ← f.ker.card_mul_index, mul_comm, AddSubgroup.index_eq_card]
  have h2 : Nat.card f.range * f.range.index = Nat.card E₁.toAffine.Point :=
    f.range.card_mul_index
  rw [hker] at h1
  calc f.range.index * Nat.card E₂.toAffine.Point
      = f.range.index * (Nat.card f.range * 2) := by rw [h1]
    _ = 2 * (Nat.card f.range * f.range.index) := by ring
    _ = 2 * Nat.card E₁.toAffine.Point := by rw [h2]

/-- **Real surjectivity of `twoIsogeny a b` when `a > 0`, `b > 0`, and `a² - 4b > 0`**:
every real point of `E_{-2a, a²-4b}` has `X ≥ 0`, and `x = (X - a + √((X - a)² - 4b)) / 2` gives an
explicit real preimage up to sign. -/
theorem range_pointMapHom_twoIsogeny_real_eq_top {a b : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < a ^ 2 - 4 * b) :
    letI := isElliptic_twoTorsionCurveQ hb.ne' hd.ne'
    letI := isElliptic_twoIsogenyTarget hb.ne' hd.ne'
    (Hom.ofIsogeny ((twoIsogeny a b hb.ne' hd.ne').map (algebraMap ℚ ℝ))).pointMapHom.range = ⊤ := by
  let _ := isElliptic_twoTorsionCurveQ hb.ne' hd.ne'
  let _ := isElliptic_twoIsogenyTarget hb.ne' hd.ne'
  set φ := twoIsogeny a b hb.ne' hd.ne'
  set φR := φ.map (algebraMap ℚ ℝ)
  set WR₁ := (twoTorsionCurveQ a b).map (algebraMap ℚ ℝ)
  set WR₂ := (twoIsogenyTarget a b).map (algebraMap ℚ ℝ)
  have haR : (0 : ℝ) < (a : ℝ) := Int.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hdR : (0 : ℝ) < (a : ℝ) ^ 2 - 4 * (b : ℝ) := by exact_mod_cast hd
  have hfp : φR.fieldPullback WR₂.toAffine.genericX =
      (WR₁.toAffine.genericX ^ 2 + algebraMap ℝ _ (a : ℝ) * WR₁.toAffine.genericX +
        algebraMap ℝ _ (b : ℝ)) / WR₁.toAffine.genericX := by
    have hgx₁ : Affine.FunctionField.map (twoTorsionCurveQ a b).toAffine (algebraMap ℚ ℝ)
        (twoTorsionCurveQ a b).toAffine.genericX = WR₁.toAffine.genericX := by
      simp [genericX_def, Affine.CoordinateRing.mk, WR₁]
    have hgx₂ : Affine.FunctionField.map (twoIsogenyTarget a b).toAffine (algebraMap ℚ ℝ)
        (twoIsogenyTarget a b).toAffine.genericX = WR₂.toAffine.genericX := by
      simp [genericX_def, Affine.CoordinateRing.mk, WR₂]
    rw [← hgx₂, Isogeny.map_fieldPullback_map, fieldPullback_twoIsogeny_genericX a b hb.ne' hd.ne']
    simp only [map_div₀, map_add, map_mul, map_pow, map_intCast, hgx₁]
  have hrR : φR.xRatFunc =
      algebraMap ℝ[X] (RatFunc ℝ) (X ^ 2 + C (a : ℝ) * X + C (b : ℝ)) /
        algebraMap ℝ[X] (RatFunc ℝ) X := by
    refine ((Isogeny.eq_xRatFunc_iff (φ := φR)).mpr ?_).symm
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX, hfp]
    simp [WR₁]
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
  have hD_eval_ne : ∀ x : ℝ, x ≠ 0 → φR.xRatFunc.denom.eval x ≠ 0 := by
    intro x hx hDx
    have hcop : IsCoprime φR.xRatFunc.num φR.xRatFunc.denom :=
      RatFunc.isCoprime_num_denom φR.xRatFunc
    have hN0 : φR.xRatFunc.num.eval x = 0 := by
      have hev := congrArg (Polynomial.eval x) hpoly_eq
      simp only [eval_mul, eval_X, hDx, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_right hx
    obtain ⟨u, v, huv⟩ := hcop
    have hev := congrArg (Polynomial.eval x) huv
    simp only [eval_add, eval_mul, eval_one, hN0, hDx, mul_zero, add_zero] at hev
    norm_num at hev
  have hphi_xCoord : ∀ (x y : ℝ) (hxy : WR₁.toAffine.Nonsingular x y), x ≠ 0 →
      (Hom.ofIsogeny φR).pointMap (.some x y hxy) ≠ 0 ∧
        ((Hom.ofIsogeny φR).pointMap (.some x y hxy)).xCoord =
          (x ^ 2 + (a : ℝ) * x + (b : ℝ)) / x := by
    intro x y hxy hx
    have hDne : φR.xRatFunc.denom.eval x ≠ 0 := hD_eval_ne x hx
    have hne : (Hom.ofIsogeny φR).pointMap (.some x y hxy) ≠ 0 := fun h0 ↦
      hDne ((Isogeny.pointMap_ofIsogeny_some_eq_zero_iff hxy).mp h0)
    have hxC : ((Hom.ofIsogeny φR).pointMap (.some x y hxy)).xCoord =
        φR.xRatFunc.num.eval x / φR.xRatFunc.denom.eval x :=
      Isogeny.xCoord_pointMap_ofIsogeny_some hxy hDne
    have hev := congrArg (Polynomial.eval x) hpoly_eq
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C] at hev
    refine ⟨hne, ?_⟩
    rw [hxC, div_eq_div_iff hDne hx]
    exact hev
  have heq_WR₁ : ∀ x y : ℝ, WR₁.toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + (a : ℝ) * x ^ 2 + (b : ℝ) * x := fun x y ↦ by
    simpa [WR₁, WeierstrassCurve.baseChange] using
      equation_twoTorsionCurveQ_baseChange_iff (L := ℝ) a b x y
  have heq_WR₂ : ∀ X Y : ℝ, WR₂.toAffine.Equation X Y ↔
      Y ^ 2 = X ^ 3 + ((-2 * a : ℤ) : ℝ) * X ^ 2 + ((a ^ 2 - 4 * b : ℤ) : ℝ) * X := fun X Y ↦ by
    exact equation_twoTorsionCurveQ_baseChange_iff (L := ℝ) (-2 * a) (a ^ 2 - 4 * b) X Y
  -- Helper: any `P` whose image is nonzero with `xCoord = X` hits `Q = (X, Y)` via `P` or `-P`.
  have hmem_of_xCoord : ∀ (X Y : ℝ) (hQ : WR₂.toAffine.Nonsingular X Y) (P : WR₁.toAffine.Point),
      (Hom.ofIsogeny φR).pointMap P ≠ 0 →
      ((Hom.ofIsogeny φR).pointMap P).xCoord = X →
      Affine.Point.some X Y hQ ∈ (Hom.ofIsogeny φR).pointMapHom.range := by
    intro X Y hQ P hne hxC
    obtain ⟨X', Y', h', hPeq⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
    rw [hPeq, Affine.Point.xCoord_some] at hxC
    subst hxC
    have hY2 : Y' ^ 2 = Y ^ 2 := by
      have h1 := (heq_WR₂ X' Y').mp h'.1
      have h2 := (heq_WR₂ X' Y).mp hQ.1
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hY2 with rfl | hneg
    · exact ⟨P, hPeq⟩
    · refine ⟨-P, ?_⟩
      change (Hom.ofIsogeny φR).pointMapHom (-P) = _
      rw [map_neg]
      change -(Hom.ofIsogeny φR).pointMap P = _
      rw [hPeq, Affine.Point.neg_some]
      have hnegY : WR₂.toAffine.negY X' Y' = Y := by
        simp only [Affine.negY, WR₂, twoIsogenyTarget, twoTorsionCurveQ, WeierstrassCurve.baseChange,
          WeierstrassCurve.map, map_zero, zero_mul, sub_zero]
        linarith
      congr 1
  rw [eq_top_iff]
  rintro (_ | ⟨X, Y, hQ⟩) _
  · exact zero_mem _
  have hQeq : Y ^ 2 = X * ((X - (a : ℝ)) ^ 2 - 4 * (b : ℝ)) := by
    have h := (heq_WR₂ X Y).mp hQ.1
    push_cast at h
    linear_combination h
  have hXnn : 0 ≤ X := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (X - (a : ℝ)) ^ 2 - 4 * (b : ℝ) := by nlinarith
    have hneg : X * ((X - (a : ℝ)) ^ 2 - 4 * (b : ℝ)) < 0 := mul_neg_of_neg_of_pos hlt hpos
    nlinarith [sq_nonneg Y]
  rcases hXnn.eq_or_lt with rfl | hXpos
  · -- `X = 0`: take `x = (-a + √(a² - 4b)) / 2`, `y = 0`
    set s : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * (b : ℝ))
    have hs2 : s ^ 2 = (a : ℝ) ^ 2 - 4 * (b : ℝ) := Real.sq_sqrt hdR.le
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdR
    set x : ℝ := (-(a : ℝ) + s) / 2
    have hquad : x ^ 2 + (a : ℝ) * x + (b : ℝ) = 0 := by
      have : (2 * x + (a : ℝ)) ^ 2 = s ^ 2 := by simp only [x]; ring
      nlinarith
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0] at hquad
      nlinarith
    have hns : WR₁.toAffine.Nonsingular x 0 := by
      rw [Affine.nonsingular_iff, heq_WR₁]
      refine ⟨by linear_combination -x * hquad, Or.inl ?_⟩
      simp only [WR₁, twoTorsionCurveQ, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_zero, eq_intCast, map_intCast, mul_zero]
      have hderiv : 3 * x ^ 2 + 2 * (a : ℝ) * x + (b : ℝ) = x * s := by
        have h2x : 2 * x + (a : ℝ) = s := by simp only [x]; ring
        linear_combination hquad + x * h2x
      intro h0
      exact (mul_ne_zero hx0 hs_pos.ne') (by linear_combination -hderiv - h0)
    obtain ⟨hne, hxC⟩ := hphi_xCoord x 0 hns hx0
    exact hmem_of_xCoord 0 Y hQ (.some x 0 hns) hne (by rw [hxC, hquad, zero_div])
  · -- `X > 0`: take `D = (X - a)² - 4b ≥ 0`, `x = (X - a + √D) / 2`, `y = x * √X`
    set D : ℝ := (X - (a : ℝ)) ^ 2 - 4 * (b : ℝ)
    have hDnn : 0 ≤ D := by nlinarith [sq_nonneg Y]
    set s : ℝ := Real.sqrt D
    have hs2 : s ^ 2 = D := Real.sq_sqrt hDnn
    set x : ℝ := (X - (a : ℝ) + s) / 2
    have hquad : x ^ 2 + (a : ℝ) * x + (b : ℝ) = X * x := by
      have : (2 * x - (X - (a : ℝ))) ^ 2 = s ^ 2 := by simp only [x]; ring
      nlinarith [hs2]
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0] at hquad
      nlinarith
    set y : ℝ := x * Real.sqrt X
    have hy0 : y ≠ 0 := mul_ne_zero hx0 (Real.sqrt_pos.mpr hXpos).ne'
    have hy2 : y ^ 2 = x ^ 3 + (a : ℝ) * x ^ 2 + (b : ℝ) * x := by
      have hsq : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hXpos.le
      have : y ^ 2 = x ^ 2 * (Real.sqrt X) ^ 2 := by simp only [y]; ring
      rw [this, hsq]
      linear_combination -x * hquad
    have hns : WR₁.toAffine.Nonsingular x y := by
      rw [Affine.nonsingular_iff, heq_WR₁]
      refine ⟨hy2, Or.inr ?_⟩
      simp only [WR₁, twoTorsionCurveQ, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_zero, zero_mul]
      intro h0
      exact hy0 (by linarith)
    obtain ⟨hne, hxC⟩ := hphi_xCoord x y hns hx0
    exact hmem_of_xCoord X Y hQ (.some x y hns) hne (by
      rw [hxC, hquad, mul_div_cancel_right₀ X hx0])

/-- **Real Kummer ratio of a conjugated 2-isogeny when `a > 0, b > 0, a² - 4b > 0`**:
`φ.realKummerRatio = 1 / 2`. -/
theorem realKummerRatio_conjugatedTwoIsogeny_of_pos
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < a ^ 2 - 4 * b)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂) :
    (conjugatedTwoIsogeny hb.ne' hd.ne' C₁ C₂ h₁ h₂).realKummerRatio = 1 / 2 := by
  let _ := isElliptic_twoTorsionCurveQ hb.ne' hd.ne'
  let _ := isElliptic_twoIsogenyTarget hb.ne' hd.ne'
  set φ := conjugatedTwoIsogeny hb.ne' hd.ne' C₁ C₂ h₁ h₂
  refine (realKummerRatio_deg_two_of_surj_real φ
    (degree_conjugatedTwoIsogeny hb.ne' hd.ne' C₁ C₂ h₁ h₂) ?_).1
  have h₁A : C₁ • E₁.toAffine = (twoTorsionCurveQ a b).toAffine :=
    congrArg WeierstrassCurve.toAffine h₁
  have h₂A : C₂ • (twoIsogenyTarget a b).toAffine = E₂.toAffine :=
    congrArg WeierstrassCurve.toAffine h₂
  have h₁' : C₁⁻¹ • (twoTorsionCurveQ a b).toAffine = E₁.toAffine := by rw [← h₁A, inv_smul_smul]
  have h₂' : C₂⁻¹ • E₂.toAffine = (twoIsogenyTarget a b).toAffine := by rw [← h₂A, inv_smul_smul]
  have he₁ : (variableChangeIsogeny C₁ h₁A).comp (variableChangeIsogeny C₁⁻¹ h₁') =
      Isogeny.id (twoTorsionCurveQ a b).toAffine := by
    rw [variableChangeIsogeny_comp C₁⁻¹ C₁ h₁' h₁A]
    have hmul : C₁ * C₁⁻¹ = 1 := mul_inv_cancel C₁
    simp only [hmul, variableChangeIsogeny_one]
  have he₂ : (variableChangeIsogeny C₂ h₂A).comp (variableChangeIsogeny C₂⁻¹ h₂') =
      Isogeny.id E₂.toAffine := by
    rw [variableChangeIsogeny_comp C₂⁻¹ C₂ h₂' h₂A]
    have hmul : C₂ * C₂⁻¹ = 1 := mul_inv_cancel C₂
    simp only [hmul, variableChangeIsogeny_one]
  have hsurj_base := range_pointMapHom_twoIsogeny_real_eq_top ha hb hd
  rw [eq_top_iff]
  intro Q _
  set Q₀ := (Hom.ofIsogeny ((variableChangeIsogeny C₂⁻¹ h₂').map (algebraMap ℚ ℝ))).pointMapHom Q
  have hmem : Q₀ ∈
      (Hom.ofIsogeny ((twoIsogeny a b hb.ne' hd.ne').map (algebraMap ℚ ℝ))).pointMapHom.range := by
    rw [hsurj_base]; trivial
  obtain ⟨P₀, hP₀⟩ := hmem
  refine ⟨(Hom.ofIsogeny ((variableChangeIsogeny C₁⁻¹ h₁').map (algebraMap ℚ ℝ))).pointMapHom P₀, ?_⟩
  have hcomp_map : φ.map (algebraMap ℚ ℝ) =
      ((variableChangeIsogeny C₂ h₂A).map (algebraMap ℚ ℝ)).comp
        (((twoIsogeny a b hb.ne' hd.ne').map (algebraMap ℚ ℝ)).comp
          ((variableChangeIsogeny C₁ h₁A).map (algebraMap ℚ ℝ))) := by
    simp only [φ, conjugatedTwoIsogeny, Isogeny.comp_map]
  rw [hcomp_map]
  simp only [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMapHom, AddMonoidHom.comp_apply]
  have h1 : (Hom.ofIsogeny ((variableChangeIsogeny C₁ h₁A).map (algebraMap ℚ ℝ))).pointMapHom
      ((Hom.ofIsogeny ((variableChangeIsogeny C₁⁻¹ h₁').map (algebraMap ℚ ℝ))).pointMapHom P₀) =
      P₀ := by
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_pointMapHom, Hom.ofIsogeny_comp_ofIsogeny,
      ← Isogeny.comp_map, he₁, Isogeny.id_map, ← Hom.id_def, Hom.id_pointMapHom,
      AddMonoidHom.id_apply]
  rw [h1, hP₀]
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_pointMapHom, Hom.ofIsogeny_comp_ofIsogeny,
    ← Isogeny.comp_map, he₂, Isogeny.id_map, ← Hom.id_def, Hom.id_pointMapHom,
    AddMonoidHom.id_apply]

/-- **Real Kummer ratio of a conjugated 2-isogeny when `a < 0, b > 0, a² - 4b > 0`**:
the real point `(a - 2√b, 0)` on `E_{-2a, a²-4b}(ℝ)` has negative `x`-coordinate, so it cannot lie
in the image of `twoIsogeny a b`; hence `φ.realKummerRatio = 1`. -/
theorem realKummerRatio_conjugatedTwoIsogeny_of_a_neg
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    {a b : ℤ} (ha : a < 0) (hb : 0 < b) (hd : 0 < a ^ 2 - 4 * b)
    (C₁ C₂ : VariableChange ℚ)
    (h₁ : C₁ • E₁ = twoTorsionCurveQ a b)
    (h₂ : C₂ • twoIsogenyTarget a b = E₂) :
    (conjugatedTwoIsogeny hb.ne' hd.ne' C₁ C₂ h₁ h₂).realKummerRatio = 1 := by
  let _ := isElliptic_twoTorsionCurveQ hb.ne' hd.ne'
  let _ := isElliptic_twoIsogenyTarget hb.ne' hd.ne'
  set φ := conjugatedTwoIsogeny hb.ne' hd.ne' C₁ C₂ h₁ h₂
  refine (realKummerRatio_deg_two_of_not_surj_real φ
    (degree_conjugatedTwoIsogeny hb.ne' hd.ne' C₁ C₂ h₁ h₂) ?_).1
  have h₁A : C₁ • E₁.toAffine = (twoTorsionCurveQ a b).toAffine :=
    congrArg WeierstrassCurve.toAffine h₁
  have h₂A : C₂ • (twoIsogenyTarget a b).toAffine = E₂.toAffine :=
    congrArg WeierstrassCurve.toAffine h₂
  have h₂' : C₂⁻¹ • E₂.toAffine = (twoIsogenyTarget a b).toAffine := by rw [← h₂A, inv_smul_smul]
  have he₂_inv : (variableChangeIsogeny C₂⁻¹ h₂').comp (variableChangeIsogeny C₂ h₂A) =
      Isogeny.id (twoIsogenyTarget a b).toAffine := variableChangeIsogeny_inv_comp C₂ h₂A h₂'
  set WR₂ := (twoIsogenyTarget a b).map (algebraMap ℚ ℝ)
  have haR : (a : ℝ) < 0 := Int.cast_lt_zero.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  set r : ℝ := Real.sqrt (b : ℝ)
  have hr2 : r ^ 2 = (b : ℝ) := Real.sq_sqrt hbR.le
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hbR
  set X₀ : ℝ := (a : ℝ) - 2 * r
  have hX₀_neg : X₀ < 0 := by linarith
  have hns : WR₂.toAffine.Nonsingular X₀ 0 := by
    rw [Affine.nonsingular_iff]
    have heq : WR₂.toAffine.Equation X₀ 0 := by
      have h := equation_twoTorsionCurveQ_baseChange_iff (L := ℝ) (-2 * a) (a ^ 2 - 4 * b) X₀ 0
      change ((twoIsogenyTarget a b).baseChange ℝ).toAffine.Equation X₀ 0
      rw [h]
      push_cast
      have : X₀ ^ 2 - 2 * (a : ℝ) * X₀ + ((a : ℝ) ^ 2 - 4 * (b : ℝ)) = 0 := by
        simp only [X₀]; linear_combination 4 * hr2
      linear_combination -X₀ * this
    refine ⟨heq, Or.inl ?_⟩
    simp only [WR₂, twoIsogenyTarget, twoTorsionCurveQ,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, eq_intCast, map_intCast,
      mul_zero]
    push_cast
    have hderiv : 3 * X₀ ^ 2 + 2 * (-2 * (a : ℝ)) * X₀ + ((a : ℝ) ^ 2 - 4 * (b : ℝ)) =
        2 * X₀ * (-2 * r) := by
      simp only [X₀]; linear_combination 4 * hr2
    rw [hderiv]
    have hpos : 0 < 2 * X₀ * (-2 * r) := by nlinarith
    linarith
  set Q₀ : WR₂.toAffine.Point := .some X₀ 0 hns
  refine ⟨(Hom.ofIsogeny ((variableChangeIsogeny C₂ h₂A).map (algebraMap ℚ ℝ))).pointMapHom Q₀, ?_⟩
  rintro ⟨P, hP⟩
  have hcomp_map : φ.map (algebraMap ℚ ℝ) =
      ((variableChangeIsogeny C₂ h₂A).map (algebraMap ℚ ℝ)).comp
        (((twoIsogeny a b hb.ne' hd.ne').map (algebraMap ℚ ℝ)).comp
          ((variableChangeIsogeny C₁ h₁A).map (algebraMap ℚ ℝ))) := by
    simp only [φ, conjugatedTwoIsogeny, Isogeny.comp_map]
  have hQ₀_eq :
      (Hom.ofIsogeny ((twoIsogeny a b hb.ne' hd.ne').map (algebraMap ℚ ℝ))).pointMap
        ((Hom.ofIsogeny ((variableChangeIsogeny C₁ h₁A).map (algebraMap ℚ ℝ))).pointMapHom P) =
      Q₀ := by
    have h1 := congrArg
      (Hom.ofIsogeny ((variableChangeIsogeny C₂⁻¹ h₂').map (algebraMap ℚ ℝ))).pointMapHom hP
    rw [hcomp_map] at h1
    simp only [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMapHom, AddMonoidHom.comp_apply] at h1
    have hcancel : ∀ Z : WR₂.toAffine.Point,
        (Hom.ofIsogeny ((variableChangeIsogeny C₂⁻¹ h₂').map (algebraMap ℚ ℝ))).pointMapHom
          ((Hom.ofIsogeny ((variableChangeIsogeny C₂ h₂A).map (algebraMap ℚ ℝ))).pointMapHom Z) =
        Z := fun Z ↦ by
      rw [← AddMonoidHom.comp_apply, ← Hom.comp_pointMapHom, Hom.ofIsogeny_comp_ofIsogeny,
        ← Isogeny.comp_map, he₂_inv, Isogeny.id_map, ← Hom.id_def, Hom.id_pointMapHom,
        AddMonoidHom.id_apply]
    rw [hcancel, hcancel] at h1
    exact h1
  have hnn := xCoord_pointMap_twoIsogeny_real_nonneg a b hb.ne' hd.ne'
    ((Hom.ofIsogeny ((variableChangeIsogeny C₁ h₁A).map (algebraMap ℚ ℝ))).pointMapHom P)
  rw [hQ₀_eq, Affine.Point.xCoord_some] at hnn
  linarith

end ConjugatedTwoIsogeny

/-! ### 2. Curve `17a2` (`y² + xy + y = x³ − x² − 6x − 4`) -/

section Curve17a2

/-- Cremona's minimal Weierstrass model for **`17a2`**: `y² + xy + y = x³ − x² − 6x − 4`. -/
abbrev curve17a2 : WeierstrassCurve ℤ := ⟨1, -1, 1, -6, -4⟩

/-- The rational curve **`17a2`** over `ℚ`. -/
noncomputable abbrev E17a2 : WeierstrassCurve ℚ := curve17a2.baseChange ℚ

theorem Δ_curve17a2 : curve17a2.Δ = 289 := by decide

theorem c₄_curve17a2 : curve17a2.c₄ = 273 := by decide

instance isElliptic_E17a2 : E17a2.IsElliptic :=
  LargeImage.isElliptic_Q curve17a2 (by rw [Δ_curve17a2]; norm_num)

/-- `17a2` is globally minimal over `ℤ`: `c₄ = 273` and `Δ = 289` are coprime. -/
theorem isGlobalMinimal_curve17a2 : IsGlobalMinimal ℤ E17a2 := by
  refine isGlobalMinimal_of_coprime_c4_Δ curve17a2 ?_
  rw [c₄_curve17a2, Δ_curve17a2, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- **`∏_v c_v(17a2) = 2`**: good reduction away from `17`, split multiplicative type `I₂` at `17`
via the shift `(1, 3, 0, 15)` and tangent root `6`. -/
theorem tamagawaProduct_curve17a2 : E17a2.tamagawaProduct (R := ℤ) = 2 :=
  tamagawaProduct_of_split_Ik_abs curve17a2 (N := 17) (k := 2) (by norm_num) (by norm_num)
    (by rw [Δ_curve17a2]; norm_num) ⟨1, 3, 0, 15⟩
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve17a2, Δ, b₂, b₄, b₆, b₈]
      norm_num)
    (by
      rw [hasTateTangentRoot_def]
      refine ⟨6, ?_⟩
      simp only [variableChange_def, curve17a2]
      norm_num)

private theorem curve17a2_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve17a2.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - 6 * x - 4 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_curve17a2_zmod_three :
    Nat.card (curve17a2.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have hcount : Nat.card (curve17a2.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 //
        xy.2 ^ 2 + xy.1 * xy.2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - 6 * xy.1 - 4} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : (curve17a2.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        curve17a2_equation_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

private theorem E17a2_equation_iff (x y : ℚ) :
    E17a2.toAffine.Equation x y ↔ y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - 6 * x - 4 := by
  rw [Affine.equation_iff]
  simp only [E17a2, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem nonsingular_E17a2_of_order_two {x y : ℚ}
    (heq : y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - 6 * x - 4)
    (hdx : -(3 * x ^ 2 - 2 * x - 6 - y) ≠ 0) :
    E17a2.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff, E17a2_equation_iff]
  refine ⟨heq, Or.inl ?_⟩
  simp only [E17a2, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, map_one, map_neg, map_ofNat]
  intro h
  exact hdx (by linear_combination h)

private noncomputable def T17a2_1 : E17a2.toAffine.Point :=
  .some (-1) 0 (nonsingular_E17a2_of_order_two (by norm_num) (by norm_num))

private noncomputable def T17a2_2 : E17a2.toAffine.Point :=
  .some (-5 / 4) (1 / 8) (nonsingular_E17a2_of_order_two (by norm_num) (by norm_num))

private noncomputable def T17a2_3 : E17a2.toAffine.Point :=
  .some 3 (-2) (nonsingular_E17a2_of_order_two (by norm_num) (by norm_num))

private theorem two_nsmul_E17a2_some {x y : ℚ} (h : E17a2.toAffine.Nonsingular x y)
    (h2 : 2 * y + x + 1 = 0) : 2 • Affine.Point.some x y h = 0 := by
  rw [two_nsmul, Affine.Point.some_add_self_eq_zero_iff]
  simp only [Affine.evalEval_polynomialY, E17a2, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, map_one, map_neg, map_ofNat]
  linear_combination h2

/-- **`#17a2(ℚ)_tors = 4`**: `17a2(ℚ)_tors ≅ ℤ/2 × ℤ/2` generated by `(−1, 0)`, `(−5/4, 1/8)`,
`(3, −2)`, and `#17a2(𝔽₃) = 4`. -/
theorem card_torsion_curve17a2 :
    Nat.card (AddCommGroup.torsion E17a2.toAffine.Point) = 4 := by
  have hdvd : Nat.card (AddCommGroup.torsion E17a2.toAffine.Point) ∣ 4 := by
    rw [← card_point_curve17a2_zmod_three]
    exact card_torsion_dvd_card_zmod curve17a2 (q := 3) (by norm_num) (by norm_num)
      (by rw [Δ_curve17a2]; norm_num)
  have hmem1 : T17a2_1 ∈ AddCommGroup.torsion E17a2.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr <|
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, two_nsmul_E17a2_some _ (by norm_num)⟩
  have hmem2 : T17a2_2 ∈ AddCommGroup.torsion E17a2.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr <|
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, two_nsmul_E17a2_some _ (by norm_num)⟩
  have hmem3 : T17a2_3 ∈ AddCommGroup.torsion E17a2.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr <|
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, two_nsmul_E17a2_some _ (by norm_num)⟩
  let f : Fin 4 → AddCommGroup.torsion E17a2.toAffine.Point :=
    ![0, ⟨T17a2_1, hmem1⟩, ⟨T17a2_2, hmem2⟩, ⟨T17a2_3, hmem3⟩]
  have hf : Function.Injective f := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | (exfalso; simp [f, T17a2_1, T17a2_2, T17a2_3] at hval; done)
        | (exfalso; simp [f, T17a2_1, T17a2_2, T17a2_3] at hval; norm_num at hval)
  have _ : Finite (AddCommGroup.torsion E17a2.toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion (W := E17a2.toAffine)
  have h4le : 4 ≤ Nat.card (AddCommGroup.torsion E17a2.toAffine.Point) := by
    have h := Nat.card_le_card_of_injective f hf
    simpa using h
  have hle4 : Nat.card (AddCommGroup.torsion E17a2.toAffine.Point) ≤ 4 :=
    Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- Variable change `17a1 → E_{30, 289}` moving `(11/4, −15/8)` to `(0, 0)`. -/
def vc17a1_to_short : VariableChange ℚ :=
  toTwoTorsionVarChange Level17.E17Q (Units.mk0 (1 / 2) (by norm_num)) (11 / 4) (-15 / 8)

/-- Variable change `E_{-60, -256} → 17a2`. -/
def vc_short_to_17a2 : VariableChange ℚ :=
  ⟨Units.mk0 4 (by norm_num), 16, 2, 32⟩

theorem vc17a1_to_short_smul : vc17a1_to_short • Level17.E17Q = twoTorsionCurveQ 30 289 := by
  refine toTwoTorsionVarChange_smul_eq Level17.E17Q _ ?_ ?_ ?_ ?_
  · rw [Affine.equation_iff]
    simp only [Level17.E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      map_one, map_neg, map_ofNat]
    norm_num
  · simp only [Level17.E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      map_one]
    norm_num
  · simp only [Level17.E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.b₂, map_one, map_neg]
    norm_num
  · simp only [Level17.E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_one, map_neg]
    norm_num

theorem vc_short_to_17a2_smul : vc_short_to_17a2 • twoIsogenyTarget 30 289 = E17a2 := by
  ext <;> simp only [vc_short_to_17a2, twoIsogenyTarget, twoTorsionCurveQ, E17a2,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0, map_zero, map_one, map_neg, map_ofNat, eq_intCast, Int.cast_ofNat,
    Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_pow] <;> norm_num

/-- **The 2-isogeny `17a1 → 17a2`** obtained by conjugating `twoIsogeny 30 289`. -/
noncomputable def isogeny17a1_17a2 : Isogeny Level17.E17Q.toAffine E17a2.toAffine :=
  conjugatedTwoIsogeny (a := 30) (b := 289) (by norm_num) (by norm_num)
    vc17a1_to_short vc_short_to_17a2 vc17a1_to_short_smul vc_short_to_17a2_smul

theorem degree_isogeny17a1_17a2 : isogeny17a1_17a2.degree = 2 :=
  degree_conjugatedTwoIsogeny _ _ _ _ _ _

theorem pullbackDifferential_isogeny17a1_17a2 :
    isogeny17a1_17a2.pullbackDifferential (invariantDifferential E17a2.toAffine) =
      (2 : ℚ) • invariantDifferential Level17.E17Q.toAffine := by
  have h := pullbackDifferential_conjugatedTwoIsogeny (a := 30) (b := 289) (by norm_num)
    (by norm_num) vc17a1_to_short vc_short_to_17a2 vc17a1_to_short_smul vc_short_to_17a2_smul
  have hval : ((vc17a1_to_short.u : ℚ) * (vc_short_to_17a2.u : ℚ)) = 2 := by
    simp [vc17a1_to_short, toTwoTorsionVarChange, vc_short_to_17a2]
    norm_num
  rwa [hval] at h

theorem realKummerRatio_isogeny17a1_17a2 : isogeny17a1_17a2.realKummerRatio = 1 := by
  refine (realKummerRatio_deg_two_of_Δ_source_neg isogeny17a1_17a2 degree_isogeny17a1_17a2 ?_).1
  have hΔ : Level17.E17Q.Δ = (-17 ^ 4 : ℚ) := by
    change (Level17.curve17a1.map (algebraMap ℤ ℚ)).Δ = _
    rw [map_Δ, Level17.Δ_curve17a1]
    norm_num
  rw [hΔ]
  norm_num

/-- **Squarefree divisors of `289 = 17²`**: `d ∈ {1, -1, 17, -17}`. -/
private theorem mem_sqf_289 {d : ℤ} (hsq : Squarefree d) (hdvd : d ∣ 289) :
    d = 1 ∨ d = -1 ∨ d = 17 ∨ d = -17 := by
  have hnat : d.natAbs ∣ 17 ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hnat with ⟨k, hk, heq⟩
  interval_cases k
  · rcases Int.natAbs_eq d with h | h <;> omega
  · rcases Int.natAbs_eq d with h | h <;> omega
  · exfalso
    have hsq17 : (17 : ℤ) * 17 ∣ d := by
      have : (289 : ℤ) ∣ d := by
        rw [← Int.natAbs_dvd_natAbs]
        simp [heq]
      simpa using this
    exact (by decide : ¬ IsUnit (17 : ℤ)) (hsq 17 hsq17)

/-- **`#Sel_{φ̂}(17a2) ≤ 2`** via `card_selmerGroup_twoIsogeny_le` (`a = 30, b = 289`,
`a² - 4b = -256 < 0`, real obstruction kills `d < 0`, leaving `S = {1, 17}`). -/
theorem card_selmerGroup_dual_isogeny17a1_17a2_le
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card (isogeny17a1_17a2.dual.selmerGroup τ) ≤ 2 := by
  rw [isogeny17a1_17a2, card_selmerGroup_dual_conjugatedTwoIsogeny]
  have h := card_selmerGroup_twoIsogeny_le 30 289 (by norm_num) (by norm_num) τ ({1, 17} : Finset ℤ)
    (fun d hsq _ hdvd hloc ↦ by
      rcases mem_sqf_289 hsq hdvd with rfl | rfl | rfl | rfl
      · simp
      · exfalso
        exact not_exists_quartic_real_of_neg_of_disc_neg (a := 30) (b := 289) (d := -1)
          (by norm_num) (by norm_num)
          (exists_quartic_real_of_infinitePlace (hloc (Sum.inr Rat.infinitePlace)))
      · simp
      · exfalso
        exact not_exists_quartic_real_of_neg_of_disc_neg (a := 30) (b := 289) (d := -17)
          (by norm_num) (by norm_num)
          (exists_quartic_real_of_infinitePlace (hloc (Sum.inr Rat.infinitePlace))))
  simpa using h

theorem index_range_dual_isogeny17a1_17a2 :
    (Hom.ofIsogeny isogeny17a1_17a2.dual).pointMapHom.range.index = 2 := by
  have h := index_range_dual_mul_card_torsion_of_deg_two isogeny17a1_17a2
    degree_isogeny17a1_17a2 finrank_point_E17Q
  rw [card_torsion_E17Q, card_torsion_curve17a2] at h
  omega

private theorem transfer_17a2 :
    Module.finrank ℤ E17a2.toAffine.Point = 0 ∧
      E17a2.sha = ⊥ ∧
      E17a2.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E17a2.toAffine := by
  refine strongBSD_target_of_isogeny_of_dual_selmer_le isogeny17a1_17a2
    isGlobalMinimal_E17Q isGlobalMinimal_curve17a2
    finrank_point_E17Q sha_E17Q_eq_bot
    birchSwinnertonDyer_E17Q Level17.exists_isContinuationOn_univ_E17Q
    TauTrack.Szpiro.ShaFive.τ₀
    (by rw [index_range_dual_isogeny17a1_17a2]; exact card_selmerGroup_dual_isogeny17a1_17a2_le _)
    pullbackDifferential_isogeny17a1_17a2 ?_
  rw [realKummerRatio_isogeny17a1_17a2, tamagawaProduct_E17Q, tamagawaProduct_curve17a2,
    card_torsion_E17Q, card_torsion_curve17a2]
  norm_num

theorem finrank_point_curve17a2 : Module.finrank ℤ E17a2.toAffine.Point = 0 := transfer_17a2.1

/-- **`Ш(17a2/ℚ) = 0`**, unconditionally. -/
theorem sha_curve17a2_eq_bot : E17a2.sha = ⊥ := transfer_17a2.2.1

instance finite_sha_curve17a2 : Finite E17a2.sha := by rw [sha_curve17a2_eq_bot]; infer_instance

theorem tateShafarevich_curve17a2_eq_bot :
    FormalConjectures.tateShafarevich E17a2.toAffine = ⊥ :=
  tateShafarevich_eq_bot_of_sha_eq_bot _ sha_curve17a2_eq_bot

theorem birchSwinnertonDyer_curve17a2 : E17a2.BirchSwinnertonDyer := transfer_17a2.2.2.1

theorem exists_isContinuationOn_univ_E17a2 :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E17a2.LFunction) F Set.univ :=
  (exists_isContinuationOn_univ_iff_of_isogeny isogeny17a1_17a2).mp
    Level17.exists_isContinuationOn_univ_E17Q

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `17a2`**
(`y² + xy + y = x³ − x² − 6x − 4`, conductor `17`). -/
theorem strongBSD_curve17a2 : FormalConjectures.StrongBSD E17a2.toAffine := transfer_17a2.2.2.2

end Curve17a2

/-! ### 3. Curve `17a3` (`y² + xy + y = x³ − x² − 91x − 310`) -/

section Curve17a3

/-- Cremona's minimal Weierstrass model for **`17a3`**: `y² + xy + y = x³ − x² − 91x − 310`. -/
abbrev curve17a3 : WeierstrassCurve ℤ := ⟨1, -1, 1, -91, -310⟩

/-- The rational curve **`17a3`** over `ℚ`. -/
noncomputable abbrev E17a3 : WeierstrassCurve ℚ := curve17a3.baseChange ℚ

theorem Δ_curve17a3 : curve17a3.Δ = 17 := by decide

theorem c₄_curve17a3 : curve17a3.c₄ = 4353 := by decide

instance isElliptic_E17a3 : E17a3.IsElliptic :=
  LargeImage.isElliptic_Q curve17a3 (by rw [Δ_curve17a3]; norm_num)

/-- `17a3` is globally minimal over `ℤ`: `c₄ = 4353` and `Δ = 17` are coprime. -/
theorem isGlobalMinimal_curve17a3 : IsGlobalMinimal ℤ E17a3 := by
  refine isGlobalMinimal_of_coprime_c4_Δ curve17a3 ?_
  rw [c₄_curve17a3, Δ_curve17a3, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- **`∏_v c_v(17a3) = 1`**: good reduction away from `17`, type `I₁` at `17` via `(1, 3, 0, 15)`. -/
theorem tamagawaProduct_curve17a3 : E17a3.tamagawaProduct (R := ℤ) = 1 :=
  tamagawaProduct_of_I1_abs curve17a3 (N := 17) (by norm_num)
    (by rw [Δ_curve17a3]; norm_num) ⟨1, 3, 0, 15⟩
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve17a3, Δ, b₂, b₄, b₆, b₈]
      norm_num)

private theorem E17a3_equation_iff (x y : ℚ) :
    E17a3.toAffine.Equation x y ↔ y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - 91 * x - 310 := by
  rw [Affine.equation_iff]
  simp only [E17a3, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem nonsingular_Q17a3 : E17a3.toAffine.Nonsingular (-21 / 4) (17 / 8) := by
  rw [Affine.nonsingular_iff, E17a3_equation_iff]
  refine ⟨by norm_num, Or.inl ?_⟩
  simp only [E17a3, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, map_one, map_neg, map_ofNat]
  norm_num

/-- The unique rational 2-torsion point `(−21/4, 17/8)` on `17a3`. -/
private noncomputable def Q17a3 : E17a3.toAffine.Point := .some (-21 / 4) (17 / 8) nonsingular_Q17a3

private theorem two_nsmul_Q17a3 : 2 • Q17a3 = 0 := by
  rw [two_nsmul, Q17a3, Affine.Point.some_add_self_eq_zero_iff]
  simp only [Affine.evalEval_polynomialY, E17a3, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, map_one, map_neg, map_ofNat]
  norm_num

private theorem cubic17a3_t1_ne_zero (x : ℤ) :
    4 * x ^ 3 - 3 * x ^ 2 - 362 * x - 1240 ≠ 0 := by
  intro h
  have h' : ((4 * x ^ 3 - 3 * x ^ 2 - 362 * x - 1240 : ℤ) : ZMod 11) = 0 := by rw [h]; rfl
  push_cast at h'
  generalize (x : ZMod 11) = t at h'
  revert t h'
  decide

private theorem cubic17a3_t2_ne_zero (x : ℤ) :
    4 * x ^ 3 - 3 * x ^ 2 - 362 * x - 1243 ≠ 0 := by
  intro h
  have h' : ((4 * x ^ 3 - 3 * x ^ 2 - 362 * x - 1243 : ℤ) : ZMod 5) = 0 := by rw [h]; rfl
  push_cast at h'
  generalize (x : ZMod 5) = t at h'
  revert t h'
  decide

private theorem quad17a3_two_ne_zero (u : ℤ) : u ^ 2 - 24 * u - 944 ≠ 0 := by
  intro h
  have h' : ((u ^ 2 - 24 * u - 944 : ℤ) : ZMod 3) = 0 := by rw [h]; rfl
  push_cast at h'
  generalize (u : ZMod 3) = t at h'
  revert t h'
  decide

/-- **Nagell–Lutz for `17a3`**: the only rational affine torsion point is `Q17a3 = (−21/4, 17/8)`. -/
private theorem eq_Q17a3_of_isOfFinAddOrder {x y : ℚ} (h : E17a3.toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y h)) :
    Affine.Point.some x y h = Q17a3 := by
  have heq := (E17a3_equation_iff x y).mp h.1
  rcases isInteger_or_order_two_of_torsion_rat h htor with
    ⟨⟨x₀, rfl⟩, ⟨y₀, rfl⟩⟩ | ⟨h2, ⟨u, hu⟩, -⟩
  · -- Integral coordinates: `(2y₀ + x₀ + 1)² ∣ 4Δ = 68` ⇒ `2y₀ + x₀ + 1 ∈ {0, ±1, ±2}`
    have hd := evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_rat h htor rfl rfl
    rw [WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY, Δ_curve17a3] at hd
    simp only [algebraMap_int_eq, eq_intCast] at heq hd
    have heq' : y₀ ^ 2 + x₀ * y₀ + y₀ = x₀ ^ 3 - x₀ ^ 2 - 91 * x₀ - 310 := by exact_mod_cast heq
    have hd' : 2 * y₀ + x₀ + 1 = 0 ∨ (2 * y₀ + x₀ + 1) ^ 2 ∣ 4 * 17 := by
      simpa [curve17a3] using hd
    have hsq_id : (2 * y₀ + x₀ + 1) ^ 2 = 4 * x₀ ^ 3 - 3 * x₀ ^ 2 - 362 * x₀ - 1239 := by
      linear_combination 4 * heq'
    rcases hd' with h0 | hdvd
    · exfalso
      rw [h0] at hsq_id
      have hfac : (4 * x₀ + 21) * (x₀ ^ 2 - 6 * x₀ - 59) = 0 := by linear_combination -hsq_id
      rcases mul_eq_zero.mp hfac with hlin | hq
      · omega
      · exact quad17a3_two_ne_zero (4 * x₀) (by linear_combination 16 * hq)
    · exfalso
      set t : ℤ := 2 * y₀ + x₀ + 1
      have hle : t ^ 2 ≤ 68 := Int.le_of_dvd (by norm_num) hdvd
      have ht₁ : -8 ≤ t := by nlinarith
      have ht₂ : t ≤ 8 := by nlinarith
      have ht_cases : t ^ 2 = 1 ∨ t ^ 2 = 4 := by
        interval_cases t <;>
          first | (left; norm_num; done) | (right; norm_num; done) | exact absurd hdvd (by decide)
      rcases ht_cases with ht1 | ht4
      · exact cubic17a3_t1_ne_zero x₀ (by linear_combination -hsq_id + ht1)
      · exact cubic17a3_t2_ne_zero x₀ (by linear_combination -hsq_id + ht4)
  · -- Order two: `2y + x + 1 = 0` and `u = 4x ∈ ℤ` satisfies `(u + 21)(u² − 24u − 944) = 0`
    have h0 : Affine.Point.some x y h + Affine.Point.some x y h = 0 := by
      rw [← two_nsmul, ← h2, addOrderOf_nsmul_eq_zero]
    rw [add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq] at h0
    have hneg : E17a3.toAffine.negY x y = -y - x - 1 := by
      simp [Affine.negY, E17a3, WeierstrassCurve.baseChange]
    rw [hneg] at h0
    have h2y : 2 * y + x + 1 = 0 := by linarith [h0.2]
    simp only [algebraMap_int_eq, eq_intCast] at hu
    have hcubQ : ((u + 21) * (u ^ 2 - 24 * u - 944) : ℚ) = 0 := by
      have hx : x = (u : ℚ) / 4 := by linarith
      have hy : y = -((u : ℚ) + 4) / 8 := by linarith
      rw [hx, hy] at heq
      linear_combination -64 * heq
    have hcub : (u + 21) * (u ^ 2 - 24 * u - 944) = 0 := by exact_mod_cast hcubQ
    have hu_eq : u = -21 := by
      rcases mul_eq_zero.mp hcub with hlin | hq
      · omega
      · exact absurd hq (quad17a3_two_ne_zero u)
    have hx_eq : x = -21 / 4 := by rw [hu_eq] at hu; push_cast at hu; linarith
    have hy_eq : y = 17 / 8 := by linarith
    simp [Q17a3, hx_eq, hy_eq]

/-- **`#17a3(ℚ)_tors = 2`**: `17a3(ℚ)_tors = {0, (−21/4, 17/8)}`. -/
theorem card_torsion_curve17a3 :
    Nat.card (AddCommGroup.torsion E17a3.toAffine.Point) = 2 := by
  have hmemQ : Q17a3 ∈ AddCommGroup.torsion E17a3.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr <|
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, two_nsmul_Q17a3⟩
  let e : Bool ≃ AddCommGroup.torsion E17a3.toAffine.Point :=
    { toFun := fun b ↦ if b then ⟨Q17a3, hmemQ⟩ else 0
      invFun := fun P ↦ P.1 != 0
      left_inv := fun b ↦ by cases b <;> simp [Q17a3]
      right_inv := fun ⟨P, hP⟩ ↦ by
        rcases P with _ | ⟨x, y, h⟩
        · simp only [Affine.Point.zero_def, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact Subtype.ext rfl
        · have hne : Affine.Point.some x y h ≠ 0 := Affine.Point.some_ne_zero _
          simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
          exact Subtype.ext (eq_Q17a3_of_isOfFinAddOrder h ((AddCommGroup.mem_torsion _).mp hP)).symm }
  rw [← Nat.card_congr e]
  simp

/-- Variable change `17a2 → E_{33, 272}` moving `(3, −2)` to `(0, 0)`. -/
noncomputable def vc17a2_to_short33 : VariableChange ℚ :=
  toTwoTorsionVarChange E17a2 (Units.mk0 (1 / 2) (by norm_num)) 3 (-2)

/-- Variable change `E_{-66, 1} → 17a3`. -/
def vc_short_to_17a3 : VariableChange ℚ :=
  ⟨Units.mk0 2 (by norm_num), 21, 1, 4⟩

theorem vc17a2_to_short33_smul : vc17a2_to_short33 • E17a2 = twoTorsionCurveQ 33 272 := by
  refine toTwoTorsionVarChange_smul_eq E17a2 _ ?_ ?_ ?_ ?_
  · rw [E17a2_equation_iff]; norm_num
  · simp only [E17a2, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_one]
    norm_num
  · simp only [E17a2, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.b₂, map_one, map_neg]
    norm_num
  · simp only [E17a2, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_one, map_neg, map_ofNat]
    norm_num

theorem vc_short_to_17a3_smul : vc_short_to_17a3 • twoIsogenyTarget 33 272 = E17a3 := by
  ext <;> simp only [vc_short_to_17a3, twoIsogenyTarget, twoTorsionCurveQ, E17a3,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0, map_zero, map_one, map_neg, map_ofNat, eq_intCast, Int.cast_ofNat,
    Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_pow] <;> norm_num

/-- **The 2-isogeny `17a2 → 17a3`** obtained by conjugating `twoIsogeny 33 272`. -/
noncomputable def isogeny17a2_17a3 : Isogeny E17a2.toAffine E17a3.toAffine :=
  conjugatedTwoIsogeny (a := 33) (b := 272) (by norm_num) (by norm_num)
    vc17a2_to_short33 vc_short_to_17a3 vc17a2_to_short33_smul vc_short_to_17a3_smul

theorem degree_isogeny17a2_17a3 : isogeny17a2_17a3.degree = 2 :=
  degree_conjugatedTwoIsogeny _ _ _ _ _ _

theorem pullbackDifferential_isogeny17a2_17a3 :
    isogeny17a2_17a3.pullbackDifferential (invariantDifferential E17a3.toAffine) =
      (1 : ℚ) • invariantDifferential E17a2.toAffine := by
  have h := pullbackDifferential_conjugatedTwoIsogeny (a := 33) (b := 272) (by norm_num)
    (by norm_num) vc17a2_to_short33 vc_short_to_17a3 vc17a2_to_short33_smul vc_short_to_17a3_smul
  have hval : ((vc17a2_to_short33.u : ℚ) * (vc_short_to_17a3.u : ℚ)) = 1 := by
    simp [vc17a2_to_short33, toTwoTorsionVarChange, vc_short_to_17a3]
  rwa [hval] at h

theorem realKummerRatio_isogeny17a2_17a3 : isogeny17a2_17a3.realKummerRatio = 1 / 2 :=
  realKummerRatio_conjugatedTwoIsogeny_of_pos (a := 33) (b := 272) (by norm_num) (by norm_num)
    (by norm_num) vc17a2_to_short33 vc_short_to_17a3 vc17a2_to_short33_smul vc_short_to_17a3_smul

/-- **Squarefree divisors of `272 = 16 · 17`**: either `d ∈ {1, -1, 17, -17}` or
`d = 2 * d₀` with `Odd d₀`. -/
private theorem mem_sqf_272 {d : ℤ} (hsq : Squarefree d) (hd0 : d ≠ 0) (hdvd : d ∣ 272) :
    d ∈ ({1, -1, 17, -17} : Finset ℤ) ∨ ∃ d₀ : ℤ, d = 2 * d₀ ∧ Odd d₀ := by
  have hle : d.natAbs ≤ 272 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.mpr hdvd)
  by_cases h2 : (2 : ℤ) ∣ d
  · right
    obtain ⟨d₀, rfl⟩ := h2
    refine ⟨d₀, rfl, ?_⟩
    by_contra hnot
    rw [Int.not_odd_iff_even] at hnot
    obtain ⟨k, rfl⟩ := hnot
    have h4 : (2 : ℤ) * 2 ∣ 2 * (k + k) := ⟨k, by ring⟩
    exact (by decide : ¬ IsUnit (2 : ℤ)) (hsq 2 h4)
  · left
    have hodd : d.natAbs ∣ 17 := by
      have hnat : d.natAbs ∣ 16 * 17 := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd
        simpa using this
      have hcop : Nat.Coprime d.natAbs 16 := by
        have h2' : ¬ 2 ∣ d.natAbs := fun h ↦ h2 (Int.natCast_dvd.mpr h)
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2').symm).pow_right 4
      exact hcop.dvd_of_dvd_mul_left hnat
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hodd with h1 | h17
    · rcases Int.natAbs_eq d with h | h
      · have hd1 : d = 1 := by omega
        simp [hd1]
      · have hdm1 : d = -1 := by omega
        simp [hdm1]
    · rcases Int.natAbs_eq d with h | h
      · have hd17 : d = 17 := by omega
        simp [hd17]
      · have hdm17 : d = -17 := by omega
        simp [hdm17]

/-- **`#Sel_{φ̂}(17a3) ≤ 4`** via `card_selmerGroup_twoIsogeny_le` (`a = 33 ≡ 1 (mod 4)`,
`b = 16 · 17`, 2-adic obstruction kills all even `d = 2 d₀`, leaving `S = {1, -1, 17, -17}`). -/
theorem card_selmerGroup_dual_isogeny17a2_17a3_le
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card (isogeny17a2_17a3.dual.selmerGroup τ) ≤ 4 := by
  rw [isogeny17a2_17a3, card_selmerGroup_dual_conjugatedTwoIsogeny]
  have h := card_selmerGroup_twoIsogeny_le 33 272 (by norm_num) (by norm_num) τ
    ({1, -1, 17, -17} : Finset ℤ)
    (fun d hsq hd0 hdvd hloc ↦ by
      rcases mem_sqf_272 hsq hd0 hdvd with hmem | ⟨d₀, rfl, hd₀⟩
      · exact hmem
      · exfalso
        exact not_exists_quartic_padic2_of_v2_one_and_a_mod_four (a := 33) (b := 272) (b₀ := 17)
          (d := 2 * d₀) (d₀ := d₀) (by norm_num) ⟨8, by norm_num⟩ (by norm_num) rfl hd₀
          (hloc (Sum.inl placeTwo)))
  simpa using h

theorem index_range_dual_isogeny17a2_17a3 :
    (Hom.ofIsogeny isogeny17a2_17a3.dual).pointMapHom.range.index = 4 := by
  have h := index_range_dual_mul_card_torsion_of_deg_two isogeny17a2_17a3
    degree_isogeny17a2_17a3 finrank_point_curve17a2
  rw [card_torsion_curve17a2, card_torsion_curve17a3] at h
  omega

private theorem transfer_17a3 :
    Module.finrank ℤ E17a3.toAffine.Point = 0 ∧
      E17a3.sha = ⊥ ∧
      E17a3.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E17a3.toAffine := by
  refine strongBSD_target_of_isogeny_of_dual_selmer_le isogeny17a2_17a3
    isGlobalMinimal_curve17a2 isGlobalMinimal_curve17a3
    finrank_point_curve17a2 sha_curve17a2_eq_bot
    birchSwinnertonDyer_curve17a2 exists_isContinuationOn_univ_E17a2
    TauTrack.Szpiro.ShaFive.τ₀
    (by rw [index_range_dual_isogeny17a2_17a3]; exact card_selmerGroup_dual_isogeny17a2_17a3_le _)
    pullbackDifferential_isogeny17a2_17a3 ?_
  rw [realKummerRatio_isogeny17a2_17a3, tamagawaProduct_curve17a2, tamagawaProduct_curve17a3,
    card_torsion_curve17a2, card_torsion_curve17a3]
  norm_num

theorem finrank_point_curve17a3 : Module.finrank ℤ E17a3.toAffine.Point = 0 := transfer_17a3.1

/-- **`Ш(17a3/ℚ) = 0`**, unconditionally. -/
theorem sha_curve17a3_eq_bot : E17a3.sha = ⊥ := transfer_17a3.2.1

instance finite_sha_curve17a3 : Finite E17a3.sha := by rw [sha_curve17a3_eq_bot]; infer_instance

theorem tateShafarevich_curve17a3_eq_bot :
    FormalConjectures.tateShafarevich E17a3.toAffine = ⊥ :=
  tateShafarevich_eq_bot_of_sha_eq_bot _ sha_curve17a3_eq_bot

theorem birchSwinnertonDyer_curve17a3 : E17a3.BirchSwinnertonDyer := transfer_17a3.2.2.1

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `17a3`**
(`y² + xy + y = x³ − x² − 91x − 310`, conductor `17`). -/
theorem strongBSD_curve17a3 : FormalConjectures.StrongBSD E17a3.toAffine := transfer_17a3.2.2.2

end Curve17a3

/-! ### 4. Curve `17a4` (`y² + xy + y = x³ − x² − x`) -/

section Curve17a4

/-- Cremona's minimal Weierstrass model for **`17a4`**: `y² + xy + y = x³ − x² − x`. -/
abbrev curve17a4 : WeierstrassCurve ℤ := ⟨1, -1, 1, -1, 0⟩

/-- The rational curve **`17a4`** over `ℚ`. -/
noncomputable abbrev E17a4 : WeierstrassCurve ℚ := curve17a4.baseChange ℚ

theorem Δ_curve17a4 : curve17a4.Δ = 17 := by decide

theorem c₄_curve17a4 : curve17a4.c₄ = 33 := by decide

instance isElliptic_E17a4 : E17a4.IsElliptic :=
  LargeImage.isElliptic_Q curve17a4 (by rw [Δ_curve17a4]; norm_num)

/-- `17a4` is globally minimal over `ℤ`: `c₄ = 33` and `Δ = 17` are coprime. -/
theorem isGlobalMinimal_curve17a4 : IsGlobalMinimal ℤ E17a4 := by
  refine isGlobalMinimal_of_coprime_c4_Δ curve17a4 ?_
  rw [c₄_curve17a4, Δ_curve17a4, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- **`∏_v c_v(17a4) = 1`**: good reduction away from `17`, type `I₁` at `17` via `(1, 2, 0, 7)`. -/
theorem tamagawaProduct_curve17a4 : E17a4.tamagawaProduct (R := ℤ) = 1 :=
  tamagawaProduct_of_I1_abs curve17a4 (N := 17) (by norm_num)
    (by rw [Δ_curve17a4]; norm_num) ⟨1, 2, 0, 7⟩
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, curve17a4, Δ, b₂, b₄, b₆, b₈]
      norm_num)

private theorem curve17a4_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve17a4.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg]
  constructor <;> intro h <;> linear_combination h

private theorem card_point_curve17a4_zmod_three :
    Nat.card (curve17a4.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have hcount : Nat.card (curve17a4.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 //
        xy.2 ^ 2 + xy.1 * xy.2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - xy.1} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : (curve17a4.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        curve17a4_equation_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

private theorem E17a4_equation_iff (x y : ℚ) :
    E17a4.toAffine.Equation x y ↔ y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x := by
  rw [Affine.equation_iff]
  simp only [E17a4, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_one, map_neg]
  constructor <;> intro h <;> linear_combination h

private theorem nonsingular_P17a4 : E17a4.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_iff, E17a4_equation_iff]
  refine ⟨by norm_num, Or.inr ?_⟩
  simp [E17a4, WeierstrassCurve.baseChange]

private theorem nonsingular_twoP17a4 : E17a4.toAffine.Nonsingular 1 (-1) := by
  rw [Affine.nonsingular_iff, E17a4_equation_iff]
  refine ⟨by norm_num, Or.inl ?_⟩
  simp only [E17a4, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, map_zero, map_one, map_neg]
  norm_num

private noncomputable def P17a4 : E17a4.toAffine.Point := .some 0 0 nonsingular_P17a4
private noncomputable def twoP17a4 : E17a4.toAffine.Point := .some 1 (-1) nonsingular_twoP17a4

private theorem two_nsmul_P17a4 : 2 • P17a4 = twoP17a4 := by
  have hneg : (0 : ℚ) ≠ E17a4.toAffine.negY 0 0 := by
    simp [Affine.negY, E17a4, WeierstrassCurve.baseChange]
  rw [two_nsmul, P17a4, twoP17a4, Affine.Point.add_self_of_Y_ne hneg, Affine.Point.some.injEq,
    Affine.slope_of_Y_ne rfl hneg]
  simp [E17a4, WeierstrassCurve.baseChange, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]

private theorem two_nsmul_twoP17a4 : 2 • twoP17a4 = 0 := by
  rw [two_nsmul, twoP17a4, Affine.Point.some_add_self_eq_zero_iff]
  simp only [Affine.evalEval_polynomialY, E17a4, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, map_one]
  norm_num

private theorem addOrderOf_P17a4 : addOrderOf P17a4 = 4 := by
  have h4 : 4 • P17a4 = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, two_nsmul_P17a4, two_nsmul_twoP17a4]
  have h2ne : 2 • P17a4 ≠ 0 := by
    rw [two_nsmul_P17a4, twoP17a4]
    exact Affine.Point.some_ne_zero _
  have hdvd : addOrderOf P17a4 ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4
  have hpos : 0 < addOrderOf P17a4 :=
    Nat.pos_of_ne_zero (addOrderOf_ne_zero_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by norm_num, h4⟩))
  have hle : addOrderOf P17a4 ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases hord : addOrderOf P17a4
  · exfalso
    have h1 : P17a4 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp hord
    exact h2ne (by rw [h1]; exact nsmul_zero 2)
  · exact absurd (hord ▸ addOrderOf_nsmul_eq_zero P17a4) h2ne
  · norm_num at hdvd
  · rfl

/-- **`#17a4(ℚ)_tors = 4`**: `P17a4 = (0, 0)` has order `4` and `#17a4(𝔽₃) = 4`. -/
theorem card_torsion_curve17a4 :
    Nat.card (AddCommGroup.torsion E17a4.toAffine.Point) = 4 := by
  have hdvd : Nat.card (AddCommGroup.torsion E17a4.toAffine.Point) ∣ 4 := by
    rw [← card_point_curve17a4_zmod_three]
    exact card_torsion_dvd_card_zmod curve17a4 (q := 3) (by norm_num) (by norm_num)
      (by rw [Δ_curve17a4]; norm_num)
  have hmem : P17a4 ∈ AddCommGroup.torsion E17a4.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr <|
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by norm_num, by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, two_nsmul_P17a4, two_nsmul_twoP17a4]⟩
  have h4dvd : 4 ∣ Nat.card (AddCommGroup.torsion E17a4.toAffine.Point) := by
    have h := addOrderOf_dvd_natCard
      (⟨P17a4, hmem⟩ : AddCommGroup.torsion E17a4.toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe, addOrderOf_P17a4] at h
  exact Nat.dvd_antisymm hdvd h4dvd

/-- Variable change `17a2 → E_{-18, 17}` moving `(−5/4, 1/8)` to `(0, 0)`. -/
noncomputable def vc17a2_to_short18 : VariableChange ℚ :=
  toTwoTorsionVarChange E17a2 (Units.mk0 (1 / 2) (by norm_num)) (-5 / 4) (1 / 8)

/-- Variable change `E_{36, 256} → 17a4`. -/
def vc_short_to_17a4 : VariableChange ℚ :=
  ⟨Units.mk0 4 (by norm_num), -16, 2, 32⟩

theorem vc17a2_to_short18_smul : vc17a2_to_short18 • E17a2 = twoTorsionCurveQ (-18) 17 := by
  refine toTwoTorsionVarChange_smul_eq E17a2 _ ?_ ?_ ?_ ?_
  · rw [E17a2_equation_iff]; norm_num
  · simp only [E17a2, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_one]
    norm_num
  · simp only [E17a2, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.b₂, map_one, map_neg]
    norm_num
  · simp only [E17a2, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_one, map_neg, map_ofNat]
    norm_num

theorem vc_short_to_17a4_smul : vc_short_to_17a4 • twoIsogenyTarget (-18) 17 = E17a4 := by
  ext <;> simp only [vc_short_to_17a4, twoIsogenyTarget, twoTorsionCurveQ, E17a4,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0, map_zero, map_one, map_neg, eq_intCast, Int.cast_ofNat,
    Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_pow] <;> norm_num

/-- **The 2-isogeny `17a2 → 17a4`** obtained by conjugating `twoIsogeny (-18) 17`. -/
noncomputable def isogeny17a2_17a4 : Isogeny E17a2.toAffine E17a4.toAffine :=
  conjugatedTwoIsogeny (a := -18) (b := 17) (by norm_num) (by norm_num)
    vc17a2_to_short18 vc_short_to_17a4 vc17a2_to_short18_smul vc_short_to_17a4_smul

theorem degree_isogeny17a2_17a4 : isogeny17a2_17a4.degree = 2 :=
  degree_conjugatedTwoIsogeny _ _ _ _ _ _

theorem pullbackDifferential_isogeny17a2_17a4 :
    isogeny17a2_17a4.pullbackDifferential (invariantDifferential E17a4.toAffine) =
      (2 : ℚ) • invariantDifferential E17a2.toAffine := by
  have h := pullbackDifferential_conjugatedTwoIsogeny (a := -18) (b := 17) (by norm_num)
    (by norm_num) vc17a2_to_short18 vc_short_to_17a4 vc17a2_to_short18_smul vc_short_to_17a4_smul
  have hval : ((vc17a2_to_short18.u : ℚ) * (vc_short_to_17a4.u : ℚ)) = 2 := by
    simp [vc17a2_to_short18, toTwoTorsionVarChange, vc_short_to_17a4]
    norm_num
  rwa [hval] at h

theorem realKummerRatio_isogeny17a2_17a4 : isogeny17a2_17a4.realKummerRatio = 1 :=
  realKummerRatio_conjugatedTwoIsogeny_of_a_neg (a := -18) (b := 17) (by norm_num) (by norm_num)
    (by norm_num) vc17a2_to_short18 vc_short_to_17a4 vc17a2_to_short18_smul vc_short_to_17a4_smul

/-- **Divisors of `17`**: `d ∈ {1, -1, 17, -17}`. -/
private theorem mem_div_17 {d : ℤ} (hdvd : d ∣ 17) :
    d = 1 ∨ d = -1 ∨ d = 17 ∨ d = -17 := by
  have hnat : d.natAbs ∣ 17 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hnat with h1 | h17
  · rcases Int.natAbs_eq d with h | h <;> omega
  · rcases Int.natAbs_eq d with h | h <;> omega

/-- **`#Sel_{φ̂}(17a4) ≤ 2`** via `card_selmerGroup_twoIsogeny_le` (`a = -18 ≤ 0`, `b = 17 > 0`,
real obstruction kills `d < 0`, leaving `S = {1, 17}`). -/
theorem card_selmerGroup_dual_isogeny17a2_17a4_le
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card (isogeny17a2_17a4.dual.selmerGroup τ) ≤ 2 := by
  rw [isogeny17a2_17a4, card_selmerGroup_dual_conjugatedTwoIsogeny]
  have h := card_selmerGroup_twoIsogeny_le (-18) 17 (by norm_num) (by norm_num) τ
    ({1, 17} : Finset ℤ)
    (fun d _ _ hdvd hloc ↦ by
      rcases mem_div_17 hdvd with rfl | rfl | rfl | rfl
      · simp
      · exfalso
        exact not_exists_quartic_real_of_neg_of_a_le_zero (a := -18) (b := 17) (d := -1)
          (by norm_num) (by norm_num) (by norm_num)
          (exists_quartic_real_of_infinitePlace (hloc (Sum.inr Rat.infinitePlace)))
      · simp
      · exfalso
        exact not_exists_quartic_real_of_neg_of_a_le_zero (a := -18) (b := 17) (d := -17)
          (by norm_num) (by norm_num) (by norm_num)
          (exists_quartic_real_of_infinitePlace (hloc (Sum.inr Rat.infinitePlace))))
  simpa using h

theorem index_range_dual_isogeny17a2_17a4 :
    (Hom.ofIsogeny isogeny17a2_17a4.dual).pointMapHom.range.index = 2 := by
  have h := index_range_dual_mul_card_torsion_of_deg_two isogeny17a2_17a4
    degree_isogeny17a2_17a4 finrank_point_curve17a2
  rw [card_torsion_curve17a2, card_torsion_curve17a4] at h
  omega

private theorem transfer_17a4 :
    Module.finrank ℤ E17a4.toAffine.Point = 0 ∧
      E17a4.sha = ⊥ ∧
      E17a4.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E17a4.toAffine := by
  refine strongBSD_target_of_isogeny_of_dual_selmer_le isogeny17a2_17a4
    isGlobalMinimal_curve17a2 isGlobalMinimal_curve17a4
    finrank_point_curve17a2 sha_curve17a2_eq_bot
    birchSwinnertonDyer_curve17a2 exists_isContinuationOn_univ_E17a2
    TauTrack.Szpiro.ShaFive.τ₀
    (by rw [index_range_dual_isogeny17a2_17a4]; exact card_selmerGroup_dual_isogeny17a2_17a4_le _)
    pullbackDifferential_isogeny17a2_17a4 ?_
  rw [realKummerRatio_isogeny17a2_17a4, tamagawaProduct_curve17a2, tamagawaProduct_curve17a4,
    card_torsion_curve17a2, card_torsion_curve17a4]
  norm_num

theorem finrank_point_curve17a4 : Module.finrank ℤ E17a4.toAffine.Point = 0 := transfer_17a4.1

/-- **`Ш(17a4/ℚ) = 0`**, unconditionally. -/
theorem sha_curve17a4_eq_bot : E17a4.sha = ⊥ := transfer_17a4.2.1

instance finite_sha_curve17a4 : Finite E17a4.sha := by rw [sha_curve17a4_eq_bot]; infer_instance

theorem tateShafarevich_curve17a4_eq_bot :
    FormalConjectures.tateShafarevich E17a4.toAffine = ⊥ :=
  tateShafarevich_eq_bot_of_sha_eq_bot _ sha_curve17a4_eq_bot

theorem birchSwinnertonDyer_curve17a4 : E17a4.BirchSwinnertonDyer := transfer_17a4.2.2.1

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `17a4`**
(`y² + xy + y = x³ − x² − x`, conductor `17`). -/
theorem strongBSD_curve17a4 : FormalConjectures.StrongBSD E17a4.toAffine := transfer_17a4.2.2.2

end Curve17a4

/-! ### 5. The full isogeny class of `X₀(17)` -/

/-- **Unconditional Strong Birch–Swinnerton-Dyer for every curve in Cremona's isogeny class `17a`**
(`17a1 = X₀(17)`, `17a2`, `17a3`, `17a4`). -/
theorem strongBSD_isogenyClass_X₀_17 :
    FormalConjectures.StrongBSD Level17.E17Q.toAffine ∧
      FormalConjectures.StrongBSD E17a2.toAffine ∧
      FormalConjectures.StrongBSD E17a3.toAffine ∧
      FormalConjectures.StrongBSD E17a4.toAffine :=
  ⟨strongBSD_curve17a1, strongBSD_curve17a2, strongBSD_curve17a3, strongBSD_curve17a4⟩

end TauTrack.IsogenyBSD
