/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Bridge37b.Connected
public import TauTrack.PeriodBridge.Manin
public import TauTrack.PeriodBridge.CentralValue
public import TauTrack.Szpiro.RealPeriodPositive
public import TauTrack.Siegel.EvenQuatGram
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.NumberTheory.ModularForms.Basic
import all Mathlib.NumberTheory.ModularForms.QExpansion
import all Mathlib.Tactic.TermCongr
import all Mathlib.Topology.Defs.Basic
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.Geometry.Symplectic.AlmostComplex
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.LSeries.Continuation
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.RingTheory.Polynomial.Factors
import all TauCeti.Topology.PathComponent
import all TauTrack.BSDBridge.Statements
import all TauTrack.BSDLadder.NewformHalfDiff
import all TauTrack.GenusOneBSD.CentralValuePeriod
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.HeegnerBridge.Instances.GenusOneFricke
import all TauTrack.HeegnerBridge.SystemConj
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Manin.LevelN
import all TauTrack.PeriodBridge.Basic
import all TauTrack.PeriodBridge.EichlerFricke
import all TauTrack.S51.ManinInput
import all TauTrack.S54.Gauss32
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.Siegel.EvenQuatGram
import all TauTrack.Siegel.Form
import all TauTrack.Siegel.PlusSpaceLevelFour
import Aesop.Search.Queue
import ImportGraph.Lean.List
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Multiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Class
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.FormalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.ModularForms.LevelOne.ModularInvariantBound
import TauCeti.Analysis.Contour.PolarPart.Decomposition
import TauCeti.Analysis.Convex.Measure
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.ExcisedIntegrability
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.LogDerivPV
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.NonCorner.Arc
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.Rho.Value
import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.LValue
import TauCeti.NumberTheory.ModularForms.Twist.Hecke
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.HeegnerBridge.BaseOne.FrobCongOne

/-!
# Universal Prime-Level Period Bridge, `L(f, 1)` Fricke Bounds, and Real Period Bounds

Factors out the ~800 lines of repeated analysis across `Bridge73.lean`, `Bridge109.lean`, and the
T017 prime levels (`89, 113, 139, 179, 233`) into level- and weight-independent theorems:

1. **Universal `PeriodBridge` from a weight-`(4k + 4)` Weierstrass identity** (works simultaneously
   for `k = 2` (`139a1, 179a1`) and `k = 4` (`89b1, 113a1, 233a1`)):
   * `U_dom F φ h`: the open preconnected dense `Γ₀(N)`-stable domain `{z ∈ ℍ : F φ h ≠ 0}`.
   * `lift_zero_of_weight_eq`: `eichler cusp z ∉ Λ_W`, `℘(𝓔) = G/F + b₂/12`, `℘'(𝓔) = 2h/(F²φ)`
     on `U_dom`.
   * `periodBridge_of_weight_eq : PeriodBridge N W` with `.f = cusp` by `rfl`.
2. **General `L(f, 1)` Fricke-series interval bounds**:
   * `EvenQuatGram.rep_le_four_m_add_one`: uniform box bound `r_L(2m) ≤ (4m + 1)⁴` whenever
     `0 ≤ c.A i i ≤ 2 N`.
   * `poly_le_geom_six_fifths`: `(4m + 1)⁴ ≤ 1200000 · (6/5)^m` for all `m : ℕ` (covers every
     prime level up to `N = 233`, where `q₂₃₃ ≈ 0.663 < 2/3` and `(6/5)·(2/3) = 4/5 < 1`).
   * `eichler_fricke_re_bounds_of_table`: sign-aware rational interval summation `termLo / termHi`
     plus geometric tail bound, proving `L_lo < L(f, 1).re < L_hi` from two light `decide +kernel`
     rational inequalities.
3. **General real period lower bound (`Δ < 0`)**:
   * `minimalRealPeriod_ge_of_two_bounds`: splits `∫_e^∞ C(X)^{-1/2} dX` over `Ioo a₁ a₂`
     (`C(X) ≤ M₁(X − a₁)`) and `Ioi a₂` (`C(X) ≤ M₂(X − s)³`), handling both rational (`a₁ = e`)
     and irrational (`a₁ = a₂ > e`) real 2-torsion roots in one theorem.
4. **General `FrickeRelation` and `L(E, 1) = Ω / m` constructors**:
   * `frickeRelation_of_two_torsion` + `L_one_eq_period_div_two_of_two_torsion` (`89, 113, 233`).
   * `frickeRelation_of_trivial_torsion` + `L_one_eq_period_of_trivial_torsion` (`139, 179`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology MeasureTheory CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve PowerSeries ModularForm TauCeti
open scoped MatrixGroups Manifold PeriodPair ENNReal

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.HeegnerDenom.PrimeLevelBridge

open TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.Bridge37b TauTrack.EichlerFricke TauTrack.HeegnerBridge
open TauTrack.HeegnerBridge.Instances TauTrack.PeriodBridge TauTrack.Szpiro.RealPeriod
open TauTrack.Siegel TauTrack.Manin.LevelN HeckeRing.GL2 HeckeRing.GLn

protected abbrev Γ0N (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)

/-! ## 1. Universal `PeriodBridge` from a weight-`(4k + 4)` Weierstrass identity -/

section WeightBridge

variable {N : ℕ} [NeZero N] {k : ℤ}

private theorem isOpen_upper : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

omit [NeZero N] in
theorem apply_smul_Gamma0 {m : ℤ} (M : ModularForm (PrimeLevelBridge.Γ0N N) m) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (w : ℍ) : M (γ • w) = denom γ w ^ m * M w := by
  have h := congrFun (M.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) w
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_slash_apply] at h
  have hd := denom_ne_zero γ w
  have h' : M (γ • w) * denom γ w ^ (-m) = M w := h
  rw [← h', _root_.zpow_neg]
  field_simp [hd]

omit [NeZero N] in
private theorem analyticOnNhd_mf {m : ℤ} (M : ModularForm (PrimeLevelBridge.Γ0N N) m) :
    AnalyticOnNhd ℂ (⇑M ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp M.holo').analyticOnNhd isOpen_upper

omit [NeZero N] in
private theorem hasDerivAt_mf {m : ℤ} (M : ModularForm (PrimeLevelBridge.Γ0N N) m) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (⇑M ∘ ofComplex) (2 * π * I * 𝒟 (⇑M) (ofComplex z)) z := by
  have hd := ((analyticOnNhd_mf M z hz).differentiableAt).hasDerivAt
  have he := deriv_comp_ofComplex_eq (⇑M) (ofComplex z)
  rw [coe_ofComplex_of_im_pos hz] at he
  rwa [he] at hd

/-- The holomorphic product `F(z) · φ(z) · h(z)` on `ℍ`. -/
def gU (F : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2)) (z : ℂ) : ℂ :=
  F (ofComplex z) * φ (ofComplex z) * h (ofComplex z)

/-- The open preconnected dense `Γ₀(N)`-stable domain `{z ∈ ℍ : F(z) · φ(z) · h(z) ≠ 0}`. -/
def U_dom (F : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2)) : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ gU F φ h z ≠ 0}

omit [NeZero N] in
theorem mem_U_dom {F : ModularForm (PrimeLevelBridge.Γ0N N) k} {φ : ModularForm (PrimeLevelBridge.Γ0N N) 2}
    {h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2)} {z : ℂ} (hz : z ∈ U_dom F φ h) :
    F (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0 ∧ h (ofComplex z) ≠ 0 := by
  have hg := hz.2
  simp only [gU, ne_eq, mul_eq_zero, not_or] at hg
  exact ⟨hg.1.1, hg.1.2, hg.2⟩

omit [NeZero N] in
theorem mem_U_dom_coe {F : ModularForm (PrimeLevelBridge.Γ0N N) k} {φ : ModularForm (PrimeLevelBridge.Γ0N N) 2}
    {h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2)} {τ : ℍ} :
    (τ : ℂ) ∈ U_dom F φ h ↔ F τ ≠ 0 ∧ φ τ ≠ 0 ∧ h τ ≠ 0 := by
  simp only [U_dom, Set.mem_ofPred_eq, gU, ofComplex_apply, ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h ↦ ⟨h.2.1.1, h.2.1.2, h.2.2⟩, fun h ↦ ⟨τ.im_pos, ⟨h.1, h.2.1⟩, h.2.2⟩⟩

omit [NeZero N] in
theorem analyticOnNhd_gU (F : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2)) :
    AnalyticOnNhd ℂ (gU F φ h) {z : ℂ | 0 < z.im} := fun z hz ↦
  ((analyticOnNhd_mf F z hz).mul (analyticOnNhd_mf φ z hz)).mul (analyticOnNhd_mf h z hz)

set_option maxHeartbeats 1000000 in
theorem exists_mem_U_dom (F : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2))
    (hF : qExpansion 1 F ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0) :
    ∃ τ : ℍ, (τ : ℂ) ∈ U_dom F φ h := by
  obtain ⟨τ, hτ⟩ := (((eventually_ne_zero_atImInfty F hF).and
    (eventually_ne_zero_atImInfty φ hφ)).and
    (eventually_ne_zero_atImInfty h hh)).exists
  exact ⟨τ, mem_U_dom_coe.mpr ⟨hτ.1.1, hτ.1.2, hτ.2⟩⟩

omit [NeZero N] in
theorem isOpen_U_dom (F : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2)) : IsOpen (U_dom F φ h) := by
  have ho := (analyticOnNhd_gU F φ h).continuousOn.isOpen_inter_preimage isOpen_upper
    (isOpen_compl_singleton (x := (0 : ℂ)))
  have e : U_dom F φ h = {z : ℂ | 0 < z.im} ∩ gU F φ h ⁻¹' {0}ᶜ := Set.ext fun _ ↦ Iff.rfl
  rw [e]; exact ho

theorem isPreconnected_U_dom (F : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2))
    (hF : qExpansion 1 F ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0) :
    IsPreconnected (U_dom F φ h) := by
  obtain ⟨τ, hτ⟩ := exists_mem_U_dom F φ h hF hφ hh
  exact isPreconnected_upper_setOf_ne_zero (analyticOnNhd_gU F φ h) τ.im_pos hτ.2

theorem mem_closure_U_dom (F : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2))
    (hF : qExpansion 1 F ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0) (τ : ℍ) :
    (τ : ℂ) ∈ closure (U_dom F φ h) := by
  by_contra hnot
  rw [mem_closure_iff_nhds] at hnot
  push Not at hnot
  obtain ⟨t, ht, hdisj⟩ := hnot
  have h0_ev : gU F φ h =ᶠ[𝓝 (τ : ℂ)] 0 := by
    filter_upwards [ht, isOpen_upper.mem_nhds τ.im_pos] with z hzt hzim
    by_contra hgne
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzt, hzim, hgne⟩
  have h0_all : EqOn (gU F φ h) 0 {z : ℂ | 0 < z.im} :=
    (analyticOnNhd_gU F φ h).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected τ.im_pos h0_ev
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U_dom F φ h hF hφ hh
  exact hτ₀.2 (h0_all hτ₀.1)

omit [NeZero N] in
theorem smul_mem_U_dom (F : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) {τ : ℍ}
    (hτ : (τ : ℂ) ∈ U_dom F φ h) : ((γ • τ : ℍ) : ℂ) ∈ U_dom F φ h := by
  obtain ⟨h1, h2, h3⟩ := mem_U_dom_coe.mp hτ
  have hd := denom_ne_zero γ τ
  rw [mem_U_dom_coe, apply_smul_Gamma0 F hγ, apply_smul_Gamma0 φ hγ, apply_smul_Gamma0 h hγ]
  exact ⟨mul_ne_zero (zpow_ne_zero _ hd) h1, mul_ne_zero (zpow_ne_zero _ hd) h2,
    mul_ne_zero (zpow_ne_zero _ hd) h3⟩

/-- `pU(z) = G(z) / F(z) + b₂ / 12`. -/
def pU (W : WeierstrassCurve ℚ) (F G : ModularForm (PrimeLevelBridge.Γ0N N) k) (z : ℂ) : ℂ :=
  G (ofComplex z) / F (ofComplex z) + (W.b₂ : ℂ) / 12

/-- `qU(z) = 2 h(z) / (F(z)² φ(z))`. -/
def qU (F : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2)) (z : ℂ) : ℂ :=
  2 * h (ofComplex z) / (F (ofComplex z) ^ 2 * φ (ofComplex z))

omit [NeZero N] in
private theorem qU_sq_of_weight_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (F G : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2))
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F τ * (4 * G τ ^ 3 +
      (W.b₂ : ℂ) * G τ ^ 2 * F τ + 2 * (W.b₄ : ℂ) * G τ * F τ ^ 2 + (W.b₆ : ℂ) * F τ ^ 3)))
    {z : ℂ} (hz : z ∈ U_dom F φ h) :
    qU F φ h z ^ 2 = 4 * pU W F G z ^ 3 - (periodPair W).g₂ * pU W F G z - (periodPair W).g₃ := by
  obtain ⟨hF, hφ, -⟩ := mem_U_dom hz
  have hw := hweq (ofComplex z)
  rw [periodPair_g₂, periodPair_g₃]
  have hc4 : (W.c₄ : ℂ) = (W.b₂ : ℂ) ^ 2 - 24 * (W.b₄ : ℂ) := by
    rw [WeierstrassCurve.c₄]; push_cast; ring
  have hc6 : (W.c₆ : ℂ) = -(W.b₂ : ℂ) ^ 3 + 36 * (W.b₂ : ℂ) * (W.b₄ : ℂ) - 216 * (W.b₆ : ℂ) := by
    rw [WeierstrassCurve.c₆]; push_cast; ring
  rw [hc4, hc6]
  simp only [qU, pU]
  have hmul : 4 * (G (ofComplex z) / F (ofComplex z) + (W.b₂ : ℂ) / 12) ^ 3 -
      ((W.b₂ : ℂ) ^ 2 - 24 * (W.b₄ : ℂ)) / 12 *
        (G (ofComplex z) / F (ofComplex z) + (W.b₂ : ℂ) / 12) -
      (-(W.b₂ : ℂ) ^ 3 + 36 * (W.b₂ : ℂ) * (W.b₄ : ℂ) - 216 * (W.b₆ : ℂ)) / 216 =
      (4 * G (ofComplex z) ^ 3 + (W.b₂ : ℂ) * G (ofComplex z) ^ 2 * F (ofComplex z) +
        2 * (W.b₄ : ℂ) * G (ofComplex z) * F (ofComplex z) ^ 2 +
        (W.b₆ : ℂ) * F (ofComplex z) ^ 3) / F (ofComplex z) ^ 3 := by
    field_simp [hF]; ring
  rw [hmul]
  field_simp [hF, hφ]
  linear_combination hw

theorem exists_lift_of_weight_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (cusp : CuspForm (PrimeLevelBridge.Γ0N N) 2)
    (F G : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2))
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F τ * 𝒟 (⇑G) τ - G τ * 𝒟 (⇑F) τ)
    (hF : qExpansion 1 F ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F τ * (4 * G τ ^ 3 +
      (W.b₂ : ℂ) * G τ ^ 2 * F τ + 2 * (W.b₄ : ℂ) * G τ * F τ ^ 2 + (W.b₆ : ℂ) * F τ ^ 3))) :
    ∃ c : ℂ, ∀ z ∈ U_dom F φ h,
      eichler cusp (ofComplex z) + c ∉ (periodPair W).lattice ∧
      ℘[periodPair W] (eichler cusp (ofComplex z) + c) = pU W F G z ∧
      ℘'[periodPair W] (eichler cusp (ofComplex z) + c) = qU F φ h z := by
  let eU : ℂ → ℂ := eichler cusp ∘ ofComplex
  have heDeriv : ∀ {z : ℂ}, 0 < z.im → HasDerivAt eU (π * I * φ (ofComplex z)) z := by
    intro z hz
    have h1 := hasDerivAt_eichler cusp hz
    have h2 : φ (ofComplex z) = 2 * cusp (ofComplex z) := congrFun hφ_eq (ofComplex z)
    rw [h2]
    exact h1.congr_deriv (by ring)
  have hderiv_p : ∀ z ∈ U_dom F φ h, deriv (pU W F G) z = deriv eU z * qU F φ h z := by
    intro z hz
    obtain ⟨hF', hφ', -⟩ := mem_U_dom hz
    have hG := hasDerivAt_mf G hz.1
    have hFd := hasDerivAt_mf F hz.1
    have hp : HasDerivAt (pU W F G)
        ((2 * π * I * 𝒟 (⇑G) (ofComplex z) * F (ofComplex z) -
          G (ofComplex z) * (2 * π * I * 𝒟 (⇑F) (ofComplex z))) / F (ofComplex z) ^ 2) z :=
      (hG.div hFd hF').add_const ((W.b₂ : ℂ) / 12)
    have hh' : h (ofComplex z) = F (ofComplex z) * 𝒟 (⇑G) (ofComplex z) -
        G (ofComplex z) * 𝒟 (⇑F) (ofComplex z) := congrFun hh_eq (ofComplex z)
    rw [hp.deriv, (heDeriv hz.1).deriv, qU, hh']
    field_simp [hF', hφ']
  have hderiv_e_ne : ∀ z ∈ U_dom F φ h, deriv eU z ≠ 0 := by
    intro z hz
    obtain ⟨-, hφ', -⟩ := mem_U_dom hz
    rw [(heDeriv hz.1).deriv]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero) hφ'
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U_dom F φ h hF hφ hh
  obtain ⟨hF₀, hφ₀, hh₀⟩ := mem_U_dom hτ₀
  have hpD : DifferentiableOn ℂ (pU W F G) (U_dom F φ h) := fun z hz ↦
    (((hasDerivAt_mf G hz.1).div (hasDerivAt_mf F hz.1) (mem_U_dom hz).1).add_const _).differentiableAt.differentiableWithinAt
  have heD : DifferentiableOn ℂ eU (U_dom F φ h) := fun z hz ↦
    (heDeriv hz.1).differentiableAt.differentiableWithinAt
  have hq : ContinuousAt (qU F φ h) (τ₀ : ℂ) := by
    have hH := analyticOnNhd_mf h _ hτ₀.1
    have hFa := analyticOnNhd_mf F _ hτ₀.1
    have hφa := analyticOnNhd_mf φ _ hτ₀.1
    exact ((analyticAt_const.mul hH).div ((hFa.pow 2).mul hφa)
      (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)).continuousAt
  have hq₀ : qU F φ h (τ₀ : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hh₀) (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)
  exact Szpiro.CurveLift.exists_lift (periodPair W) (isOpen_U_dom F φ h)
    (isPreconnected_U_dom F φ h hF hφ hh) hpD heD
    (fun z hz ↦ qU_sq_of_weight_eq W F G φ h hweq hz) hderiv_p hderiv_e_ne hτ₀ hq hq₀

/-- **Universal elliptic-logarithm lift with `c ∈ Λ_W`**:
whenever `F(i∞) = 0` and `G(i∞) ≠ 0`, `eichler cusp z ∉ Λ_W`, `℘(𝓔) = G/F + b₂/12`, and
`℘'(𝓔) = 2h/(F²φ)` on all of `U_dom F φ h`! -/
theorem lift_zero_of_weight_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (cusp : CuspForm (PrimeLevelBridge.Γ0N N) 2)
    (F G : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2))
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F τ * 𝒟 (⇑G) τ - G τ * 𝒟 (⇑F) τ)
    (hF : qExpansion 1 F ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0)
    (hF0 : (qExpansion 1 F).coeff 0 = 0) (hG0 : (qExpansion 1 G).coeff 0 ≠ 0)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F τ * (4 * G τ ^ 3 +
      (W.b₂ : ℂ) * G τ ^ 2 * F τ + 2 * (W.b₄ : ℂ) * G τ * F τ ^ 2 + (W.b₆ : ℂ) * F τ ^ 3))) :
    ∀ z ∈ U_dom F φ h,
      eichler cusp (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘[periodPair W] (eichler cusp (ofComplex z)) = pU W F G z ∧
      ℘'[periodPair W] (eichler cusp (ofComplex z)) = qU F φ h z := by
  set Λ := periodPair W
  obtain ⟨c, hc⟩ := exists_lift_of_weight_eq W cusp F G φ h hφ_eq hh_eq hF hφ hh hweq
  have hcΛ : c ∈ Λ.lattice := by
    by_contra hcn
    have htend_e : Tendsto (eichler cusp) atImInfty (𝓝 0) :=
      isZeroAtImInfty_eichlerIntegral one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex cusp (one_mem_strictPeriods_Gamma0_map N))
        (ModularFormClass.holo cusp) (ModularFormClass.bdd_at_infty cusp) 0
    have h0 : Tendsto (fun τ : ℍ ↦ eichler cusp τ + c) atImInfty (𝓝 c) := by
      simpa using htend_e.add_const c
    have h1 := ((Λ.analyticOnNhd_weierstrassP c hcn).continuousAt.tendsto.comp h0).norm
    have hU_ev : ∀ᶠ τ : ℍ in atImInfty, (τ : ℂ) ∈ U_dom F φ h := by
      filter_upwards [eventually_ne_zero_atImInfty F hF, eventually_ne_zero_atImInfty φ hφ,
        eventually_ne_zero_atImInfty h hh] with τ h1 h2 h3
      exact mem_U_dom_coe.mpr ⟨h1, h2, h3⟩
    have hev : ∀ᶠ τ : ℍ in atImInfty,
        ‖℘[Λ] (eichler cusp τ + c)‖ = ‖G τ / F τ + (W.b₂ : ℂ) / 12‖ := by
      filter_upwards [hU_ev] with τ hτ
      have h' := (hc (τ : ℂ) hτ).2.1
      simp only [pU, ofComplex_apply] at h'
      rw [h']
    have h2 : Tendsto (fun τ : ℍ ↦ ‖G τ / F τ + (W.b₂ : ℂ) / 12‖) atImInfty (𝓝 ‖℘[Λ] c‖) :=
      h1.congr' hev
    have hG_an := ModularFormClass.analyticAt_cuspFunction_zero G one_pos
      (one_mem_strictPeriods_Gamma0_map N)
    have hF_an := ModularFormClass.analyticAt_cuspFunction_zero F one_pos
      (one_mem_strictPeriods_Gamma0_map N)
    have hq_t : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝 0) :=
      _root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos
    have hGc0 : cuspFunction 1 G 0 = (qExpansion 1 G).coeff 0 := by
      rw [UpperHalfPlane.qExpansion_coeff]; simp [iteratedDeriv_zero]
    have hFc0 : cuspFunction 1 F 0 = 0 := by
      have : (qExpansion 1 F).coeff 0 = cuspFunction 1 F 0 := by
        rw [UpperHalfPlane.qExpansion_coeff]; simp [iteratedDeriv_zero]
      rw [← this, hF0]
    have hG_tend : Tendsto (fun τ : ℍ ↦ G τ) atImInfty (𝓝 ((qExpansion 1 G).coeff 0)) := by
      have h' := hG_an.continuousAt.tendsto.comp hq_t
      rw [hGc0] at h'
      exact h'.congr fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero
        (SlashInvariantFormClass.periodic_comp_ofComplex G (one_mem_strictPeriods_Gamma0_map N))
    have hF_tend : Tendsto (fun τ : ℍ ↦ F τ) atImInfty (𝓝 0) := by
      have h' := hF_an.continuousAt.tendsto.comp hq_t
      rw [hFc0] at h'
      exact h'.congr fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero
        (SlashInvariantFormClass.periodic_comp_ofComplex F (one_mem_strictPeriods_Gamma0_map N))
    have hG_pos : 0 < ‖(qExpansion 1 G).coeff 0‖ / 2 := half_pos (norm_pos_iff.mpr hG0)
    have hG_ge : ∀ᶠ τ : ℍ in atImInfty, ‖(qExpansion 1 G).coeff 0‖ / 2 ≤ ‖G τ‖ := by
      have h' := hG_tend.norm.eventually (Ioi_mem_nhds (by linarith :
        ‖(qExpansion 1 G).coeff 0‖ / 2 < ‖(qExpansion 1 G).coeff 0‖))
      filter_upwards [h'] with τ hτ; exact hτ.le
    have hF_inv : Tendsto (fun τ : ℍ ↦ (‖F τ‖)⁻¹) atImInfty atTop := by
      refine tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hF_tend.norm.trans (by simp), ?_⟩)
      filter_upwards [eventually_ne_zero_atImInfty F hF] with τ hτ; exact norm_pos_iff.mpr hτ
    have hdiv_top : Tendsto (fun τ : ℍ ↦ ‖G τ / F τ‖) atImInfty atTop := by
      refine tendsto_atTop_mono' atImInfty ?_ (hF_inv.const_mul_atTop hG_pos)
      filter_upwards [hG_ge] with τ hτ
      rw [norm_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hτ (inv_nonneg.mpr (norm_nonneg _))
    have hp_cob : Tendsto (fun τ : ℍ ↦ ‖G τ / F τ + (W.b₂ : ℂ) / 12‖) atImInfty atTop := by
      have hle : ∀ τ : ℍ, ‖G τ / F τ‖ - ‖(W.b₂ : ℂ) / 12‖ ≤ ‖G τ / F τ + (W.b₂ : ℂ) / 12‖ :=
        fun τ ↦ by
          have htri := norm_sub_le (G τ / F τ + (W.b₂ : ℂ) / 12) ((W.b₂ : ℂ) / 12)
          rw [add_sub_cancel_right] at htri; linarith
      exact tendsto_atTop_mono hle (hdiv_top.atTop_add tendsto_const_nhds)
    exact not_tendsto_atTop_of_tendsto_nhds h2 hp_cob
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hc z hz
  refine ⟨fun hmem ↦ h1 (add_mem hmem hcΛ), ?_, ?_⟩
  · exact (Λ.weierstrassP_add_coe (eichler cusp (ofComplex z)) ⟨c, hcΛ⟩).symm.trans h2
  · exact (Λ.derivWeierstrassP_add_coe (eichler cusp (ofComplex z)) ⟨c, hcΛ⟩).symm.trans h3

/-- **Periods of `cusp` lie in `Λ_W`** from the weight-`(4k + 4)` Weierstrass identity. -/
theorem period_mem_periodLattice_of_weight_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (cusp : CuspForm (PrimeLevelBridge.Γ0N N) 2)
    (F G : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2))
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F τ * 𝒟 (⇑G) τ - G τ * 𝒟 (⇑F) τ)
    (hF : qExpansion 1 F ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F τ * (4 * G τ ^ 3 +
      (W.b₂ : ℂ) * G τ ^ 2 * F τ + 2 * (W.b₄ : ℂ) * G τ * F τ ^ 2 + (W.b₆ : ℂ) * F τ ^ 3)))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    2 * π * I * Manin.LevelN.period cusp γ ∈ (W.baseChange ℂ).periodLattice := by
  have hlat : (periodPair W).lattice = (W.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange W).choose_spec.1
  obtain ⟨c, hc⟩ := exists_lift_of_weight_eq W cusp F G φ h hφ_eq hh_eq hF hφ hh hweq
  obtain ⟨τ, hτ⟩ := exists_mem_U_dom F φ h hF hφ hh
  have hγτ := smul_mem_U_dom F φ h hγ hτ
  obtain ⟨h1, h2, h3⟩ := hc _ hγτ
  obtain ⟨h1', h2', h3'⟩ := hc _ hτ
  have hp_eq : pU W F G ((γ • τ : ℍ) : ℂ) = pU W F G τ := by
    obtain ⟨hF', -, -⟩ := mem_U_dom_coe.mp hτ
    have hd := zpow_ne_zero k (denom_ne_zero γ τ)
    simp only [pU, ofComplex_apply]
    rw [apply_smul_Gamma0 G hγ, apply_smul_Gamma0 F hγ]
    field_simp [hd, hF']
  have hq_eq : qU F φ h ((γ • τ : ℍ) : ℂ) = qU F φ h τ := by
    obtain ⟨hF', hφ', -⟩ := mem_U_dom_coe.mp hτ
    have hd := denom_ne_zero γ τ
    simp only [qU, ofComplex_apply]
    rw [apply_smul_Gamma0 h hγ, apply_smul_Gamma0 F hγ, apply_smul_Gamma0 φ hγ]
    have e : denom γ τ ^ (2 * k + 2) = (denom γ τ ^ k) ^ 2 * denom γ τ ^ (2 : ℤ) := by
      rw [zpow_add₀ hd, mul_comm 2 k, zpow_mul, zpow_two, sq]
    rw [e]
    have hk := zpow_ne_zero k hd
    have h2' := zpow_ne_zero (2 : ℤ) hd
    field_simp [hk, h2', hF', hφ']
  have hsub := Szpiro.CurveLift.sub_mem_lattice_of_eq (periodPair W) h1 h1'
    (by rw [h2, h2', hp_eq]) (by rw [h3, h3', hq_eq])
  have e : eichler cusp (ofComplex ((γ • τ : ℍ) : ℂ)) + c - (eichler cusp (ofComplex τ) + c) =
      2 * π * I * Manin.LevelN.period cusp γ := by
    simp only [ofComplex_apply]
    rw [eichler_smul cusp hγ]; ring
  rw [← hlat, ← e]
  exact hsub

/-- **Universal `PeriodBridge N W` constructor** from modularity + weight-`(4k + 4)` Weierstrass
identity (`k = 2` or `k = 4`). -/
def periodBridge_of_weight_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (cusp : CuspForm (PrimeLevelBridge.Γ0N N) 2)
    (hmod : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 cusp).coeff n)
    (F G : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2))
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F τ * 𝒟 (⇑G) τ - G τ * 𝒟 (⇑F) τ)
    (hF : qExpansion 1 F ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F τ * (4 * G τ ^ 3 +
      (W.b₂ : ℂ) * G τ ^ 2 * F τ + 2 * (W.b₄ : ℂ) * G τ * F τ ^ 2 + (W.b₆ : ℂ) * F τ ^ 3))) :
    PeriodBridge N W :=
  PeriodBridge.ofLattice cusp hmod fun _ hγ ↦
    period_mem_periodLattice_of_weight_eq W cusp F G φ h hφ_eq hh_eq hF hφ hh hweq hγ

@[simp] theorem periodBridge_of_weight_eq_f (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (cusp : CuspForm (PrimeLevelBridge.Γ0N N) 2)
    (hmod : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 cusp).coeff n)
    (F G : ModularForm (PrimeLevelBridge.Γ0N N) k) (φ : ModularForm (PrimeLevelBridge.Γ0N N) 2)
    (h : ModularForm (PrimeLevelBridge.Γ0N N) (2 * k + 2))
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F τ * 𝒟 (⇑G) τ - G τ * 𝒟 (⇑F) τ)
    (hF : qExpansion 1 F ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F τ * (4 * G τ ^ 3 +
      (W.b₂ : ℂ) * G τ ^ 2 * F τ + 2 * (W.b₄ : ℂ) * G τ * F τ ^ 2 + (W.b₆ : ℂ) * F τ ^ 3))) :
    (periodBridge_of_weight_eq W cusp hmod F G φ h hφ_eq hh_eq hF hφ hh hweq).f = cusp := rfl

end WeightBridge

/-! ## 2. General `L(f, 1)` Fricke-series interval bounds -/

section LValueBounds

/-- **Uniform quaternary representation bound**: for any `c : EvenQuatGram N` with
`0 ≤ c.A i i ≤ 2 N`, `r_c(2m) ≤ (4m + 1)⁴` for every `m : ℕ`. -/
theorem EvenQuatGram.rep_le_four_m_add_one {N : ℕ} [NeZero N] (c : EvenQuatGram N)
    (hA0 : 0 ≤ c.A 0 0) (hA1 : 0 ≤ c.A 1 1) (hA2 : 0 ≤ c.A 2 2) (hA3 : 0 ≤ c.A 3 3)
    (hB0 : c.A 0 0 ≤ 2 * (N : ℤ)) (hB1 : c.A 1 1 ≤ 2 * (N : ℤ))
    (hB2 : c.A 2 2 ≤ 2 * (N : ℤ)) (hB3 : c.A 3 3 ≤ 2 * (N : ℤ))
    (m : ℕ) : (c.lattice.representationNumber (2 * m) : ℝ) ≤ (4 * m + 1) ^ 4 := by
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
  have hlt (a : ℤ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * (N : ℤ)) :
      ((2 * m : ℕ) : ℤ) * a < (N : ℕ) * (((2 * m : ℕ) : ℤ) + 1) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (m : ℤ)]
  have hr := c.representationNumber_eq_shellCount (2 * m) (2 * m) (2 * m) (2 * m) (2 * m)
    (hlt _ hA0 hB0) (hlt _ hA1 hB1) (hlt _ hA2 hB2) (hlt _ hA3 hB3)
  have hsc := shellCount_le c.G (2 * m) (2 * m) (2 * m) (2 * m) ((2 * m : ℕ) : ℤ)
  rw [← hr] at hsc
  have hscR : (c.lattice.representationNumber (2 * m) : ℝ) ≤
      (((2 * (2 * m) + 1) * ((2 * (2 * m) + 1) * ((2 * (2 * m) + 1) * (2 * (2 * m) + 1))) : ℕ) : ℝ) := by
    exact_mod_cast hsc
  push_cast at hscR
  linarith [show (2 * (2 * (m : ℝ)) + 1) * ((2 * (2 * m) + 1) * ((2 * (2 * m) + 1) *
    (2 * (2 * m) + 1))) = (4 * m + 1) ^ 4 by ring]

/-- **Universal polynomial-to-geometric bound** `(4m + 1)⁴ ≤ 1200000 · (6/5)^m` for all `m : ℕ`.
Works for every prime level `N ≤ 233` (since `q₂₃₃ ≈ 0.663 < 2/3` and `(6/5)·(2/3) = 4/5 < 1`). -/
theorem poly_le_geom_six_fifths (m : ℕ) :
    (4 * (m : ℝ) + 1) ^ 4 ≤ 1200000 * (6 / 5 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 22
    · interval_cases k <;> norm_num
    · have hk22 : (22 : ℝ) ≤ k := by exact_mod_cast (show 22 ≤ k by omega)
      have hstep : (4 * ((k : ℝ) + 1) + 1) ^ 4 ≤ (6 / 5 : ℝ) * (4 * (k : ℝ) + 1) ^ 4 := by
        have hpos : (0 : ℝ) < 4 * (k : ℝ) + 1 := by linarith
        have h1 : 89 * (4 * (k : ℝ) + 5) ≤ 93 * (4 * (k : ℝ) + 1) := by linarith
        have h2 : (89 * (4 * (k : ℝ) + 5)) ^ 4 ≤ (93 * (4 * (k : ℝ) + 1)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
        have h3 : (93 : ℝ) ^ 4 ≤ (6 / 5) * (89 : ℝ) ^ 4 := by norm_num
        have h4 : (89 : ℝ) ^ 4 * (4 * (k : ℝ) + 5) ^ 4 ≤
            (6 / 5) * (89 : ℝ) ^ 4 * (4 * (k : ℝ) + 1) ^ 4 := by
          calc (89 : ℝ) ^ 4 * (4 * (k : ℝ) + 5) ^ 4
              = (89 * (4 * (k : ℝ) + 5)) ^ 4 := by ring
            _ ≤ (93 * (4 * (k : ℝ) + 1)) ^ 4 := h2
            _ = (93 : ℝ) ^ 4 * (4 * (k : ℝ) + 1) ^ 4 := by ring
            _ ≤ (6 / 5) * (89 : ℝ) ^ 4 * (4 * (k : ℝ) + 1) ^ 4 :=
                mul_le_mul_of_nonneg_right h3 (by positivity)
        have h5 : (4 * ((k : ℝ) + 1) + 1) ^ 4 = (4 * (k : ℝ) + 5) ^ 4 := by ring
        rw [h5]
        have h4' : (89 : ℝ) ^ 4 * (4 * (k : ℝ) + 5) ^ 4 ≤
            (89 : ℝ) ^ 4 * ((6 / 5) * (4 * (k : ℝ) + 1) ^ 4) := by linarith
        exact le_of_mul_le_mul_left h4' (by positivity)
      rw [Nat.cast_succ, pow_succ (6 / 5 : ℝ) k]
      nlinarith

/-- Sign-aware rational lower bound for the `m`-th term `a / m * q^m` on `[qlo, qhi]`. -/
def frickeTermLo (a : ℤ) (m : ℕ) (qlo qhi : ℚ) : ℚ :=
  if 0 ≤ a then (a : ℚ) / (m : ℚ) * qlo ^ m else (a : ℚ) / (m : ℚ) * qhi ^ m

/-- Sign-aware rational upper bound for the `m`-th term `a / m * q^m` on `[qlo, qhi]`. -/
def frickeTermHi (a : ℤ) (m : ℕ) (qlo qhi : ℚ) : ℚ :=
  if 0 ≤ a then (a : ℚ) / (m : ℚ) * qhi ^ m else (a : ℚ) / (m : ℚ) * qlo ^ m

/-- Rational lower partial sum `∑_{m=0}^{M-1} frickeTermLo (tab.getD m 0) m qlo qhi`. -/
def frickeSumLo (tab : List ℤ) (M : ℕ) (qlo qhi : ℚ) : ℚ :=
  ∑ m ∈ Finset.range M, frickeTermLo (tab.getD m 0) m qlo qhi

/-- Rational upper partial sum `∑_{m=0}^{M-1} frickeTermHi (tab.getD m 0) m qlo qhi`. -/
def frickeSumHi (tab : List ℤ) (M : ℕ) (qlo qhi : ℚ) : ℚ :=
  ∑ m ∈ Finset.range M, frickeTermHi (tab.getD m 0) m qlo qhi

private theorem qParam_pow_eq_fricke (t : ℝ) (m : ℕ) :
    Function.Periodic.qParam 1 (Complex.I * (t : ℂ)) ^ m =
      ((Real.exp (-(2 * π * t)) ^ m : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_pow, Complex.ofReal_exp]
  congr 1
  rw [Complex.ofReal_one, div_one]
  congr 1
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (2 * (π : ℂ) * (t : ℂ)) * hI

/-- **Universal Fricke-series interval bound for `L(f, 1).re`**:
given `qlo ≤ exp(-2π / √N) ≤ qhi` with `(6/5) * qhi < 1`, table agreement up to `M`, and box bound
`|cR m| ≤ C_abs * (4m + 1)⁴`, proves
`2 * (frickeSumLo tab M qlo qhi - err_tail) ≤ (L(f, 1)).re ≤ 2 * (frickeSumHi tab M qlo qhi + err_tail)`! -/
theorem L_re_bounds_of_fricke_table {N : ℕ} [NeZero N]
    (cusp : CuspForm (PrimeLevelBridge.Γ0N N) 2) (hfr : FrickeEigen cusp (-1))
    (cR : ℕ → ℝ) (hcR : ∀ m, (qExpansion 1 cusp).coeff m = (cR m : ℂ))
    (tab : List ℤ) (M : ℕ) (hM : 1 ≤ M) (htab : ∀ m < M, cR m = (tab.getD m 0 : ℝ))
    {C_abs : ℝ} (hC_nn : 0 ≤ C_abs) (hcR_le : ∀ m, |cR m| ≤ C_abs * (4 * (m : ℝ) + 1) ^ 4)
    {qlo qhi : ℚ} (hqlo_pos : (0 : ℚ) < qlo)
    (hq_lo : (qlo : ℝ) ≤ Real.exp (-(2 * π * (1 / √(N : ℝ)))))
    (hq_hi : Real.exp (-(2 * π * (1 / √(N : ℝ)))) ≤ (qhi : ℝ))
    (hqhi_lt : (6 / 5 : ℝ) * (qhi : ℝ) < 1)
    {err_tail : ℚ}
    (htail_le : C_abs * 1200000 * ((6 / 5 : ℝ) * (qhi : ℝ)) ^ M /
        (1 - (6 / 5 : ℝ) * (qhi : ℝ)) ≤ (err_tail : ℝ)) :
    2 * ((frickeSumLo tab M qlo qhi : ℝ) - (err_tail : ℝ)) ≤ (ModularForm.L two_pos cusp 1).re ∧
    (ModularForm.L two_pos cusp 1).re ≤ 2 * ((frickeSumHi tab M qlo qhi : ℝ) + (err_tail : ℝ)) := by
  set qN : ℝ := Real.exp (-(2 * π * (1 / √(N : ℝ))))
  have hq0 : 0 < qN := Real.exp_pos _
  have hqlo0 : (0 : ℝ) ≤ (qlo : ℝ) := by exact_mod_cast hqlo_pos.le
  have hsum : HasSum (fun m : ℕ ↦ cR m / m * qN ^ m)
      (eichler cusp (GenusOneBSD.frickeFixedPoint N)).re := by
    have hs := TauCeti.hasSum_eichlerIntegral (f := cusp) one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex cusp
        (TauCeti.one_mem_strictPeriods_Gamma0_map N))
      (ModularFormClass.holo cusp) (ModularFormClass.bdd_at_infty cusp) 1
      (GenusOneBSD.frickeFixedPoint N)
    have hre := ((Complex.hasSum_iff _ _).mp hs).1
    refine hre.congr_fun fun m ↦ ?_
    have h1 : (GenusOneBSD.frickeFixedPoint N : ℂ) = Complex.I * ((1 / √(N : ℝ) : ℝ) : ℂ) := by
      rw [GenusOneBSD.coe_frickeFixedPoint]; push_cast; ring
    have hq : Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint N : ℂ) ^ m =
        ((qN ^ m : ℝ) : ℂ) := by
      rw [h1, qParam_pow_eq_fricke]
    symm
    change (((1 : ℂ) / (m : ℂ)) ^ 1 * (qExpansion 1 cusp).coeff m *
      Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint N : ℂ) ^ m).re = _
    rw [pow_one, hcR m, hq]
    have hterm : (1 : ℂ) / (m : ℂ) * (cR m : ℂ) * ((qN ^ m : ℝ) : ℂ) =
        ((cR m / m * qN ^ m : ℝ) : ℂ) := by push_cast; ring
    rw [hterm, Complex.ofReal_re]
  have hL_eq : (ModularForm.L two_pos cusp 1).re =
      2 * (eichler cusp (GenusOneBSD.frickeFixedPoint N)).re := by
    have h := congrArg Complex.re (L_one_eq_two_mul_eichler cusp hfr)
    rw [h]; simp
  have hsplit : (eichler cusp (GenusOneBSD.frickeFixedPoint N)).re =
      (∑ m ∈ Finset.range M, cR m / m * qN ^ m) +
        ∑' i : ℕ, cR (i + M) / (i + M : ℕ) * qN ^ (i + M) := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add M]
  -- Partial sum bounds
  have hpart_lo : (frickeSumLo tab M qlo qhi : ℝ) ≤ ∑ m ∈ Finset.range M, cR m / m * qN ^ m := by
    rw [frickeSumLo, Rat.cast_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [htab m hm, frickeTermLo]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    split_ifs with ha
    · push_cast
      have haR : (0 : ℝ) ≤ (tab.getD m 0 : ℝ) / (m : ℝ) := div_nonneg (by exact_mod_cast ha) hm_nn
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqlo0 hq_lo m) haR
    · push_cast
      have haR : (tab.getD m 0 : ℝ) / (m : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_le.mp ha).le) hm_nn
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hq0.le hq_hi m) haR
  have hpart_hi : ∑ m ∈ Finset.range M, cR m / m * qN ^ m ≤ (frickeSumHi tab M qlo qhi : ℝ) := by
    rw [frickeSumHi, Rat.cast_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [htab m hm, frickeTermHi]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    split_ifs with ha
    · push_cast
      have haR : (0 : ℝ) ≤ (tab.getD m 0 : ℝ) / (m : ℝ) := div_nonneg (by exact_mod_cast ha) hm_nn
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hq_hi m) haR
    · push_cast
      have haR : (tab.getD m 0 : ℝ) / (m : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_le.mp ha).le) hm_nn
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hqlo0 hq_lo m) haR
  -- Geometric tail bound
  set r : ℝ := (6 / 5 : ℝ) * (qhi : ℝ)
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) (hq0.le.trans hq_hi)
  have htail : |∑' i : ℕ, cR (i + M) / (i + M : ℕ) * qN ^ (i + M)| ≤ (err_tail : ℝ) := by
    have e : (fun i : ℕ ↦ (C_abs * 1200000) * r ^ (i + M)) =
        fun i : ℕ ↦ ((C_abs * 1200000) * r ^ M) * r ^ i := by
      funext i; rw [pow_add]; ring
    have hg : Summable fun i : ℕ ↦ (C_abs * 1200000) * r ^ (i + M) := by
      rw [e]
      exact (summable_geometric_of_lt_one hr_nn hqhi_lt).mul_left _
    have hle : ∀ i : ℕ, ‖cR (i + M) / ((i + M : ℕ) : ℝ) * qN ^ (i + M)‖ ≤
        (C_abs * 1200000) * r ^ (i + M) := fun i ↦ by
      have hm1 : (1 : ℝ) ≤ ((i + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + M)
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((i + M : ℕ) : ℝ)),
        abs_of_nonneg (pow_nonneg hq0.le _)]
      have hdiv : |cR (i + M)| / ((i + M : ℕ) : ℝ) ≤ |cR (i + M)| :=
        div_le_self (abs_nonneg _) hm1
      have hbd : |cR (i + M)| ≤ (C_abs * 1200000) * (6 / 5 : ℝ) ^ (i + M) := by
        have h1 := hcR_le (i + M)
        have h2 := poly_le_geom_six_fifths (i + M)
        have h3 := mul_le_mul_of_nonneg_left h2 hC_nn
        linarith
      have hqpow : qN ^ (i + M) ≤ (qhi : ℝ) ^ (i + M) := pow_le_pow_left₀ hq0.le hq_hi _
      calc |cR (i + M)| / ((i + M : ℕ) : ℝ) * qN ^ (i + M)
          ≤ |cR (i + M)| * qN ^ (i + M) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ ((C_abs * 1200000) * (6 / 5 : ℝ) ^ (i + M)) * (qhi : ℝ) ^ (i + M) :=
            mul_le_mul hbd hqpow (by positivity) (by positivity)
        _ = (C_abs * 1200000) * r ^ (i + M) := by rw [mul_assoc, ← mul_pow]
    have hsum_g : ∑' i : ℕ, (C_abs * 1200000) * r ^ (i + M) =
        C_abs * 1200000 * r ^ M / (1 - r) := by
      rw [e, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hqhi_lt, div_eq_mul_inv]
    refine (?_ : |∑' i : ℕ, _| ≤ ∑' i : ℕ, (C_abs * 1200000) * r ^ (i + M)).trans
      (by rw [hsum_g]; exact htail_le)
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hg.hasSum hle
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp htail
  rw [hL_eq, hsplit]
  constructor <;> linarith

end LValueBounds

/-! ## 3. General real period lower bound (`Δ < 0`, two-interval estimate) -/

section RealPeriodBounds

private theorem lintegral_Ioi_inv_sqrt_mul_cube_shift {a s C : ℝ} (hs : s < a) (hC : 0 < C) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (√(C * (x - s) ^ 3))⁻¹ = ENNReal.ofReal (2 / √(C * (a - s))) := by
  have hshift : ∫⁻ x in Ioi a, ENNReal.ofReal (√(C * (x - s) ^ 3))⁻¹ =
      ∫⁻ u in Ioi (a - s), ENNReal.ofReal (√(C * u ^ 3))⁻¹ := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have h : (Ioi a).indicator (fun x ↦ ENNReal.ofReal (√(C * (x - s) ^ 3))⁻¹) =
        fun x ↦ (Ioi (a - s)).indicator (fun u ↦ ENNReal.ofReal (√(C * u ^ 3))⁻¹) (x - s) := by
      funext x
      simp only [indicator, mem_Ioi]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (by linarith)
      · exfalso; exact h1 (by linarith)
      · rfl
    rw [h, lintegral_sub_right_eq_self]
  rw [hshift]
  set d : ℝ := a - s
  have hd : 0 < d := sub_pos.mpr hs
  have hfn_eq : ∀ u ∈ Ioi d, (√(C * u ^ 3))⁻¹ = (√C)⁻¹ * u ^ (-3 / 2 : ℝ) := fun u hu ↦ by
    have hu0 : 0 < u := hd.trans hu
    rw [Real.sqrt_mul hC.le, mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu0.le, ← Real.rpow_neg hu0.le]
    congr 1; norm_num
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ (√C)⁻¹ * u ^ (-3 / 2 : ℝ)) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hd).const_mul _
  have hint_sqrt : IntegrableOn (fun u : ℝ ↦ (√(C * u ^ 3))⁻¹) (Ioi d) :=
    hint_rpow.congr_fun (fun u hu ↦ (hfn_eq u hu).symm) measurableSet_Ioi
  have hboch : ∫ u in Ioi d, (√(C * u ^ 3))⁻¹ = 2 / √(C * d) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfn_eq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hd]
    have hd_pow : d ^ (-3 / 2 + 1 : ℝ) = (√d)⁻¹ := by
      rw [show (-3 / 2 + 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hd.le,
        ← Real.sqrt_eq_rpow]
    rw [hd_pow, Real.sqrt_mul hC.le]
    have hsqC : √C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    have hsqd : √d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    field_simp; norm_num
  rw [← hboch]
  exact (ofReal_integral_eq_lintegral_ofReal hint_sqrt
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
      inv_nonneg.mpr (Real.sqrt_nonneg _))).symm

private theorem lintegral_Ioo_inv_sqrt_shift {a₁ a₂ M₁ : ℝ} (ha : a₁ ≤ a₂) (hM₁ : 0 < M₁) :
    ∫⁻ x in Ioo a₁ a₂, ENNReal.ofReal (√(M₁ * (x - a₁)))⁻¹ =
      ENNReal.ofReal (2 * √(a₂ - a₁) / √M₁) := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · simp
  have hshift : ∫⁻ x in Ioo a₁ a₂, ENNReal.ofReal (√(M₁ * (x - a₁)))⁻¹ =
      ∫⁻ u in Ioo 0 (a₂ - a₁), ENNReal.ofReal (√(M₁ * u))⁻¹ := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    have h : (Ioo a₁ a₂).indicator (fun x ↦ ENNReal.ofReal (√(M₁ * (x - a₁)))⁻¹) =
        fun x ↦ (Ioo 0 (a₂ - a₁)).indicator (fun u ↦ ENNReal.ofReal (√(M₁ * u))⁻¹) (x - a₁) := by
      funext x
      simp only [indicator, mem_Ioo]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨by linarith, by linarith⟩
      · exfalso; exact h1 ⟨by linarith, by linarith⟩
      · rfl
    rw [h, lintegral_sub_right_eq_self]
  rw [hshift, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  set d : ℝ := a₂ - a₁
  have hd : 0 < d := sub_pos.mpr hlt
  have hfn : ∀ u ∈ Ioc (0 : ℝ) d, (√(M₁ * u))⁻¹ = (√M₁)⁻¹ * u ^ (-(1 / 2) : ℝ) := fun u hu ↦ by
    rw [Real.sqrt_mul hM₁.le, mul_inv, Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
  have hii := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d)
    (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ (√M₁)⁻¹ * u ^ (-(1 / 2) : ℝ)) (Ioc 0 d) :=
    hii.1.const_mul _
  have hint_sqrt : IntegrableOn (fun u : ℝ ↦ (√(M₁ * u))⁻¹) (Ioc 0 d) :=
    hint_rpow.congr_fun (fun u hu ↦ (hfn u hu).symm) measurableSet_Ioc
  have hval : ∫ u in Ioc (0 : ℝ) d, (√(M₁ * u))⁻¹ = 2 * √d / √M₁ := by
    rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_const_mul,
      ← intervalIntegral.integral_of_le hd.le, integral_rpow (Or.inl (by norm_num))]
    have h0 : (0 : ℝ) ^ (-(1 / 2) + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have hd_pow : d ^ (-(1 / 2) + 1 : ℝ) = √d := by
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hd_pow, h0]
    have hsqM : √M₁ ≠ 0 := (Real.sqrt_pos.mpr hM₁).ne'
    field_simp [hsqM]; norm_num
  rw [← hval]
  exact (ofReal_integral_eq_lintegral_ofReal hint_sqrt
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦
      inv_nonneg.mpr (Real.sqrt_nonneg _))).symm

/-- **Universal real-period lower bound (`Δ < 0`)**:
splits `ω / 2 = ∫_e^∞ (4X³ − g₂X − g₃)^{-1/2} dX` over `Ioo a₁ a₂` and `Ioi a₂`
(taking `a₁ = a₂` recovers the single-tail bound with zero first term). -/
theorem minimalRealPeriod_ge_of_two_bounds (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0)
    {g₂ g₃ : ℝ} (hg₂ : (periodPair W).g₂ = (g₂ : ℂ)) (hg₃ : (periodPair W).g₃ = (g₃ : ℂ))
    {a₁ a₂ s M₁ M₂ B : ℝ} (ha : a₁ ≤ a₂) (hs : s < a₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hpos : ∀ X : ℝ, a₁ < X → 0 < 4 * X ^ 3 - g₂ * X - g₃)
    (h1 : ∀ X ∈ Ioo a₁ a₂, 4 * X ^ 3 - g₂ * X - g₃ ≤ M₁ * (X - a₁))
    (h2 : ∀ X ∈ Ioi a₂, 4 * X ^ 3 - g₂ * X - g₃ ≤ M₂ * (X - s) ^ 3)
    (hB : B ≤ 4 * √(a₂ - a₁) / √M₁ + 4 / √(M₂ * (a₂ - s))) :
    B ≤ W.minimalRealPeriod := by
  set ω : ℝ := (exists_isRealPeriod_periodLattice W).choose
  have hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω :=
    (exists_isRealPeriod_periodLattice W).choose_spec
  have hmin_eq : W.minimalRealPeriod = ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq W hΔ hω.1 hω.2.1 hω.2.2
  rw [hmin_eq]
  have hlat : (periodPair W).lattice = (W.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange W).choose_spec.1
  have hreal : ∀ z ∈ (periodPair W).lattice, z.im = 0 → ∃ n : ℤ, z = n * ω := by
    rw [hlat]; exact hω.2.2
  have hmem : (ω : ℂ) ∈ (periodPair W).lattice := by rw [hlat]; exact hω.2.1
  set e : ℝ := reP (periodPair W) (ω / 2)
  have hroot : 4 * e ^ 3 - g₂ * e - g₃ = 0 := cubic_reP_half _ hω.1 hreal hmem hg₂ hg₃
  have he_le : e ≤ a₁ := by
    by_contra hgt
    exact (hpos e (not_le.mp hgt)).ne' hroot
  have hint := setLIntegral_Ioi_inv_sqrt_cubic _ hω.1 hreal hmem hg₂ hg₃
  change ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ =
    ENNReal.ofReal (ω / 2) at hint
  have hdisj : Disjoint (Ioo a₁ a₂) (Ioi a₂) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [mem_Ioo] at hx1; rw [mem_Ioi] at hx2; linarith
  have hsub : Ioo a₁ a₂ ∪ Ioi a₂ ⊆ Ioi e :=
    Set.union_subset (fun x hx ↦ lt_of_le_of_lt he_le hx.1)
      (fun x hx ↦ lt_of_le_of_lt (he_le.trans ha) hx)
  have hmono1 : ∫⁻ X in Ioo a₁ a₂, ENNReal.ofReal (√(M₁ * (X - a₁)))⁻¹ ≤
      ∫⁻ X in Ioo a₁ a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ := by
    refine setLIntegral_mono' measurableSet_Ioo fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
    exact inv_anti₀ (Real.sqrt_pos.mpr (hpos X hX.1)) (Real.sqrt_le_sqrt (h1 X hX))
  have hmono2 : ∫⁻ X in Ioi a₂, ENNReal.ofReal (√(M₂ * (X - s) ^ 3))⁻¹ ≤
      ∫⁻ X in Ioi a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ := by
    refine setLIntegral_mono' measurableSet_Ioi fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
    exact inv_anti₀ (Real.sqrt_pos.mpr (hpos X (lt_of_le_of_lt ha hX)))
      (Real.sqrt_le_sqrt (h2 X hX))
  have hsum : ENNReal.ofReal (2 * √(a₂ - a₁) / √M₁ + 2 / √(M₂ * (a₂ - s))) ≤
      ENNReal.ofReal (ω / 2) := by
    calc ENNReal.ofReal (2 * √(a₂ - a₁) / √M₁ + 2 / √(M₂ * (a₂ - s)))
        = ENNReal.ofReal (2 * √(a₂ - a₁) / √M₁) + ENNReal.ofReal (2 / √(M₂ * (a₂ - s))) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
      _ = (∫⁻ X in Ioo a₁ a₂, ENNReal.ofReal (√(M₁ * (X - a₁)))⁻¹) +
          (∫⁻ X in Ioi a₂, ENNReal.ofReal (√(M₂ * (X - s) ^ 3))⁻¹) := by
            rw [lintegral_Ioo_inv_sqrt_shift ha hM₁, lintegral_Ioi_inv_sqrt_mul_cube_shift hs hM₂]
      _ ≤ (∫⁻ X in Ioo a₁ a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹) +
          (∫⁻ X in Ioi a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹) :=
            add_le_add hmono1 hmono2
      _ = ∫⁻ X in Ioo a₁ a₂ ∪ Ioi a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ :=
            (lintegral_union measurableSet_Ioi hdisj).symm
      _ ≤ ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ :=
            lintegral_mono_set hsub
      _ = ENNReal.ofReal (ω / 2) := hint
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith [hω.1] : 0 ≤ ω / 2)).mp hsum
  have h2 : 4 * √(a₂ - a₁) / √M₁ + 4 / √(M₂ * (a₂ - s)) =
      2 * (2 * √(a₂ - a₁) / √M₁ + 2 / √(M₂ * (a₂ - s))) := by ring
  linarith

end RealPeriodBounds

/-! ## 4. General `FrickeRelation` and `L(E, 1) = Ω / m` constructors -/

section FrickeAndCentralValue

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- **Manin relation for a `PeriodBridge`**: for any prime `p ∤ N` where `bridge.f` is a `T_p`-eigenform
with eigenvalue `a_p : ℤ`, `((1 + p - a_p : ℤ) : ℂ) * L(bridge.f, 1) ∈ Λ_W`. -/
theorem manin_mul_L_mem_periodLattice (bridge : PeriodBridge N W)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) (a_p : ℤ)
    (hT : heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res bridge.f) =
      (a_p : ℂ) • res bridge.f) :
    (((1 + (p : ℤ) - a_p : ℤ) : ℂ)) * ModularForm.L two_pos bridge.f 1 ∈
      (W.baseChange ℂ).periodLattice := by
  have h := manin_L_one_mem_omegaLattice bridge.f hp hpN hT
  have h' := bridge.omegaLattice_le h
  have e : (1 + (p : ℂ) - (a_p : ℂ)) = (((1 + (p : ℤ) - a_p : ℤ) : ℂ)) := by push_cast; ring
  rwa [e] at h'

/-- **Trivial-torsion `FrickeRelation` (`T₀ = 0`)**: when `L(f, 1) ∈ Λ_W`. -/
def frickeRelation_of_trivial_torsion (bridge : PeriodBridge N W)
    (hfr : FrickeEigen bridge.f (-1))
    (hL_mem : ModularForm.L two_pos bridge.f 1 ∈ (W.baseChange ℂ).periodLattice) :
    bridge.FrickeRelation (-1) :=
  FrickeRelation.ofFrickeEigen bridge hfr 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, nsmul_zero 1⟩)
    (by
      have hrat0 : ratPointC W 0 = 0 := by
        rw [ratPointC]
        exact Affine.Point.mapAlong_zero (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      rw [hrat0, GenusOneBSD.expCurve_eq_zero_iff]
      exact hL_mem)

@[simp] theorem frickeRelation_of_trivial_torsion_T₀ (bridge : PeriodBridge N W)
    (hfr : FrickeEigen bridge.f (-1))
    (hL_mem : ModularForm.L two_pos bridge.f 1 ∈ (W.baseChange ℂ).periodLattice) :
    (frickeRelation_of_trivial_torsion bridge hfr hL_mem).T₀ = 0 := rfl

/-- **`L(E, 1) = Ω(E)`** for a trivial-torsion curve with `Δ < 0` and `0 < L(f, 1).re < 2 Ω`. -/
theorem continuation_one_eq_minimalRealPeriod_of_trivial_torsion (bridge : PeriodBridge N W)
    (hfr : FrickeEigen bridge.f (-1))
    (hL_mem : ModularForm.L two_pos bridge.f 1 ∈ (W.baseChange ℂ).periodLattice)
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0)
    (hL_pos : 0 < (ModularForm.L two_pos bridge.f 1).re)
    (hL_lt : (ModularForm.L two_pos bridge.f 1).re < 2 * W.minimalRealPeriod)
    ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = (W.minimalRealPeriod : ℂ) := by
  rw [bridge.eqOn_L hF h₁]
  have h1 := (frickeRelation_of_trivial_torsion bridge hfr hL_mem).L_one_eq_minimalRealPeriod_div_of_lt
    hmin hΔ hL_pos (m := 1) (r := 2) (by simp) (fun k hk _ ↦ by omega) (by simpa using hL_lt)
  simpa using h1

/-- **`exp_W(L(f, 1)) = T₀`** for a curve with `Δ < 0`, a rational 2-torsion point `T₀ = (x₀, y₀)`,
`2 L(f, 1) ∈ Λ_W`, and `0 < L(f, 1).re < Ω(W)`. -/
theorem expCurve_L_eq_two_torsion (bridge : PeriodBridge N W)
    (hfr : FrickeEigen bridge.f (-1))
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0)
    (h2L : 2 * ModularForm.L two_pos bridge.f 1 ∈ (W.baseChange ℂ).periodLattice)
    (hL_pos : 0 < (ModularForm.L two_pos bridge.f 1).re)
    (hL_lt : (ModularForm.L two_pos bridge.f 1).re < W.minimalRealPeriod)
    {x₀ y₀ : ℚ} (hns₀ : W.toAffine.Nonsingular x₀ y₀)
    (hy₀ : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0)
    (hroot_uniq : ∀ X : ℝ,
      4 * X ^ 3 + (W.b₂ : ℝ) * X ^ 2 + 2 * (W.b₄ : ℝ) * X + (W.b₆ : ℝ) = 0 → X = (x₀ : ℝ)) :
    expCurve W (ModularForm.L two_pos bridge.f 1) = ratPointC W (.some x₀ y₀ hns₀) := by
  classical
  set L : ℂ := ModularForm.L two_pos bridge.f 1
  have hL_re : L = ((L.re : ℝ) : ℂ) :=
    EichlerFricke.L_one_eq_re bridge.f hfr bridge.coeff_im_eq_zero
  set ω : ℝ := (exists_isRealPeriod_periodLattice W).choose
  have hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω :=
    (exists_isRealPeriod_periodLattice W).choose_spec
  have hmin_eq : W.minimalRealPeriod = ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq W hΔ hω.1 hω.2.1 hω.2.2
  have hL_notMem : L ∉ (W.baseChange ℂ).periodLattice := by
    intro hmem
    rw [hL_re] at hmem
    obtain ⟨n, hn⟩ := hω.2.2 _ hmem (Complex.ofReal_im _)
    have hn' : L.re = n * ω := by exact_mod_cast hn
    have hω_gt : L.re < ω := by rwa [← hmin_eq]
    have ha : (0 : ℝ) < n := by by_contra h; nlinarith [not_lt.mp h, hω.1]
    have hb : (n : ℝ) < 1 := by by_contra h; nlinarith [not_lt.mp h, hω.1]
    have ha' : (0 : ℤ) < n := by exact_mod_cast ha
    have hb' : n < 1 := by exact_mod_cast hb
    omega
  have h2_zero : 2 • expCurve W L = 0 := by
    rw [← map_nsmul, GenusOneBSD.expCurve_eq_zero_iff]
    simpa [two_nsmul, two_mul] using h2L
  have hne : expCurve W L ≠ 0 := by
    rw [Ne, GenusOneBSD.expCurve_eq_zero_iff]; exact hL_notMem
  have hg₂ : (periodPair W).g₂ = (((W.c₄ : ℝ) / 12 : ℝ) : ℂ) := by
    rw [periodPair_g₂]; push_cast; rfl
  have hg₃ : (periodPair W).g₃ = (((W.c₆ : ℝ) / 216 : ℝ) : ℂ) := by
    rw [periodPair_g₃]; push_cast; rfl
  generalize hP : expCurve W L = P at h2_zero hne
  cases P with
  | zero => exact absurd rfl hne
  | some x y hns =>
    obtain ⟨-, hp, hp'⟩ := (expCurve_eq_some_iff W hns).mp hP
    rw [hL_re] at hp hp'
    rw [weierstrassP_ofReal _ hg₂ hg₃] at hp
    rw [derivWeierstrassP_ofReal _ hg₂ hg₃] at hp'
    set X : ℝ := (℘[periodPair W] (L.re : ℂ)).re - (W.b₂ : ℝ) / 12
    set Y : ℝ := ((℘'[periodPair W] (L.re : ℂ)).re - (W.a₁ : ℝ) * X - (W.a₃ : ℝ)) / 2
    have hx : x = (X : ℂ) := by simp only [X]; push_cast; linear_combination -hp
    have hy : y = (Y : ℂ) := by
      simp only [Y]; rw [hx] at hp'; push_cast; linear_combination -hp' / 2
    have hneg : y = (W.baseChange ℂ).toAffine.negY x y := by
      by_contra hny
      rw [two_nsmul, Affine.Point.add_self_of_Y_ne hny] at h2_zero
      exact Affine.Point.some_ne_zero _ h2_zero
    have h2Y : 2 * Y + (W.a₁ : ℝ) * X + (W.a₃ : ℝ) = 0 := by
      have h0 : 2 * y + (W.a₁ : ℂ) * x + (W.a₃ : ℂ) = 0 := by
        simp only [Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.toAffine,
          WeierstrassCurve.map, eq_ratCast] at hneg
        linear_combination hneg
      rw [hx, hy] at h0
      exact_mod_cast h0
    have heq : Y ^ 2 + (W.a₁ : ℝ) * X * Y + (W.a₃ : ℝ) * Y =
        X ^ 3 + (W.a₂ : ℝ) * X ^ 2 + (W.a₄ : ℝ) * X + (W.a₆ : ℝ) := by
      have h0 := hns.1
      rw [Affine.equation_iff] at h0
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.toAffine, WeierstrassCurve.map,
        eq_ratCast] at h0
      rw [hx, hy] at h0
      exact_mod_cast h0
    have hcub : 4 * X ^ 3 + (W.b₂ : ℝ) * X ^ 2 + 2 * (W.b₄ : ℝ) * X + (W.b₆ : ℝ) = 0 := by
      have hb2 : (W.b₂ : ℝ) = (W.a₁ : ℝ) ^ 2 + 4 * (W.a₂ : ℝ) := by
        rw [WeierstrassCurve.b₂]; push_cast; ring
      have hb4 : (W.b₄ : ℝ) = 2 * (W.a₄ : ℝ) + (W.a₁ : ℝ) * (W.a₃ : ℝ) := by
        rw [WeierstrassCurve.b₄]; push_cast; ring
      have hb6 : (W.b₆ : ℝ) = (W.a₃ : ℝ) ^ 2 + 4 * (W.a₆ : ℝ) := by
        rw [WeierstrassCurve.b₆]; push_cast; ring
      rw [hb2, hb4, hb6]
      linear_combination (2 * Y + (W.a₁ : ℝ) * X + (W.a₃ : ℝ)) * h2Y - 4 * heq
    have hX : X = (x₀ : ℝ) := hroot_uniq X hcub
    have hy₀R : 2 * (y₀ : ℝ) + (W.a₁ : ℝ) * (x₀ : ℝ) + (W.a₃ : ℝ) = 0 := by exact_mod_cast hy₀
    have hY : Y = (y₀ : ℝ) := by rw [hX] at h2Y; linarith
    have hxQ : x = (x₀ : ℂ) := by rw [hx, hX]; norm_cast
    have hyQ : y = (y₀ : ℂ) := by rw [hy, hY]; norm_cast
    subst hxQ hyQ
    rfl

/-- **2-torsion `FrickeRelation` (`T₀ = (x₀, y₀)` of order 2)**: for any curve with `Δ < 0`,
`2 L(f, 1) ∈ Λ_W`, and `0 < L(f, 1).re < Ω(W)`. -/
def frickeRelation_of_two_torsion (bridge : PeriodBridge N W)
    (hfr : FrickeEigen bridge.f (-1))
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0)
    (h2L : 2 * ModularForm.L two_pos bridge.f 1 ∈ (W.baseChange ℂ).periodLattice)
    (hL_pos : 0 < (ModularForm.L two_pos bridge.f 1).re)
    (hL_lt : (ModularForm.L two_pos bridge.f 1).re < W.minimalRealPeriod)
    {x₀ y₀ : ℚ} (hns₀ : W.toAffine.Nonsingular x₀ y₀)
    (hy₀ : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0)
    (hroot_uniq : ∀ X : ℝ,
      4 * X ^ 3 + (W.b₂ : ℝ) * X ^ 2 + 2 * (W.b₄ : ℝ) * X + (W.b₆ : ℝ) = 0 → X = (x₀ : ℝ)) :
    bridge.FrickeRelation (-1) :=
  FrickeRelation.ofFrickeEigen bridge hfr (.some x₀ y₀ hns₀)
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, by
      rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
      change y₀ = -y₀ - W.a₁ * x₀ - W.a₃; linear_combination hy₀⟩)
    (expCurve_L_eq_two_torsion bridge hfr hmin hΔ h2L hL_pos hL_lt hns₀ hy₀ hroot_uniq)

@[simp] theorem frickeRelation_of_two_torsion_T₀ (bridge : PeriodBridge N W)
    (hfr hmin hΔ h2L hL_pos hL_lt) {x₀ y₀ : ℚ} (hns₀ : W.toAffine.Nonsingular x₀ y₀)
    (hy₀ hroot_uniq) :
    (frickeRelation_of_two_torsion bridge hfr hmin hΔ h2L hL_pos hL_lt hns₀ hy₀ hroot_uniq).T₀ =
      .some x₀ y₀ hns₀ := rfl

/-- **`L(E, 1) = Ω(E) / 2`** for a 2-torsion curve with `Δ < 0`, `2 L(f, 1) ∈ Λ_W`, and
`0 < L(f, 1).re < Ω(W)`. -/
theorem continuation_one_eq_minimalRealPeriod_div_two_of_two_torsion (bridge : PeriodBridge N W)
    (hfr : FrickeEigen bridge.f (-1))
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0)
    (h2L : 2 * ModularForm.L two_pos bridge.f 1 ∈ (W.baseChange ℂ).periodLattice)
    (hL_pos : 0 < (ModularForm.L two_pos bridge.f 1).re)
    (hL_lt : (ModularForm.L two_pos bridge.f 1).re < W.minimalRealPeriod)
    {x₀ y₀ : ℚ} (hns₀ : W.toAffine.Nonsingular x₀ y₀)
    (hy₀ : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0)
    (hroot_uniq : ∀ X : ℝ,
      4 * X ^ 3 + (W.b₂ : ℝ) * X ^ 2 + 2 * (W.b₄ : ℝ) * X + (W.b₆ : ℝ) = 0 → X = (x₀ : ℝ))
    ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((W.minimalRealPeriod / 2 : ℝ) : ℂ) := by
  rw [bridge.eqOn_L hF h₁]
  have hord : addOrderOf (Affine.Point.some x₀ y₀ hns₀ : W.toAffine.Point) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact addOrderOf_eq_prime (by
      rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
      change y₀ = -y₀ - W.a₁ * x₀ - W.a₃; linear_combination hy₀) (Affine.Point.some_ne_zero _)
  exact (frickeRelation_of_two_torsion bridge hfr hmin hΔ h2L hL_pos hL_lt hns₀ hy₀
      hroot_uniq).L_one_eq_minimalRealPeriod_div_of_lt hmin hΔ hL_pos (m := 2) (r := 3) hord
    (fun k hk hcop ↦ by
      have hne2 : k ≠ 2 := by rintro rfl; rw [Nat.coprime_self] at hcop; omega
      omega)
    (by
      change (2 : ℝ) * (ModularForm.L two_pos bridge.f 1).re < 3 * W.minimalRealPeriod
      linarith)

end FrickeAndCentralValue

end TauTrack.HeegnerDenom.PrimeLevelBridge
