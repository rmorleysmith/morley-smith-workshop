/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.TwistFamily.JBounds
public import TauTrack.BSDLadder.Rank389Factor
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.Analysis.BoxIntegral.Basic
import all Mathlib.Analysis.MellinTransform
import all Mathlib.Basic.Real.Basic
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.L1
import all Mathlib.MeasureTheory.VectorMeasure.Integral
import all Mathlib.ModelTheory.Syntax
import all Mathlib.NumberTheory.Chebyshev
import all Mathlib.NumberTheory.Cyclotomic.Basic
import all Mathlib.Probability.Kernel.Disintegration.CDFToKernel
import all TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import all TauCeti.NumberTheory.ModularForms.Fricke.Normalized
import all TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.BSDLadder.Rank37Derivative
import all TauTrack.BSDLadder.Rank37Integrals
import all TauTrack.Manin.LevelN
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# `L′(F, 1) = 2x Σ aₘ J(m x)` for any weight-2 cusp form of root number `−1`, and a certificate

Let `Γ` be an arithmetic subgroup with `1` a strict period at `∞`, `F ∈ S₂(Γ)` with real
coefficients `aₘ`, and `N ≥ 1` with

  `F(−1/(Nz)) = N z² F(z)`  (`hfr`),

i.e. `F` is fixed by the normalised Fricke involution `W_N` (`F ∣₂ W_N = F`; TauCeti's
`normalizedFrickeOperatorCusp` eigenvalue `+1`), so that the root number of `L(F, s)` is `−1`.
With `ψ(t) = F(it/√N)` and `Λ_N(s) = ∫₀^∞ t^{s−1} ψ(t) dt` (TauCeti's `frickeCompletedL F N`, equal
to `N^{s/2} (2π)^{−s} Γ(s) L(F, s)`) this file proves, generalising `BSDLadder/Rank37Derivative.lean`
(level `37`, `Γ₀(37)`) to every such `F`:

* `psi_inv`: **`ψ(1/t) = −t² ψ(t)`**.
* `frickeCompletedL_one`: **`Λ_N(1) = 0`** (folding `(0, 1]` onto `[1, ∞)`).
* `hasDerivAt_frickeCompletedL_series`: if `|aₘ| ≤ C m²`, **`Λ_N′(1) = 2 Σ aₘ J(m x)`**,
  `x = 2π/√N`, `J(y) = ∫₁^∞ log t · e^{−yt} dt = E₁(y)/y`.
* `hasDerivAt_L_series`, `deriv_L_eq_series`: **`L′(F, 1) = 2x Σ aₘ J(m x)`** (the classical
  `2 Σ (aₘ/m) E₁(2πm/√N)`; Buhler–Gross–Zagier, Math. Comp. 44 (1985); Cremona, *Algorithms for
  modular elliptic curves*, §2.13, recalled).
* `series_pos_of_certificate`: **a rational certificate for `Σ aₘ J(m x) > 0`**: exact values of
  `aₘ` for `m ≤ M`, a lower bound `ℓ ≤ J(x)`, upper bounds for `J(m x)` at the `m ≤ M` with
  `aₘ < 0`, and enclosures `1/x ≤ u'`, `e^{−x} ≤ q' < 1`; the tail `m > M` is bounded by
  `|aₘ| ≤ C m²` and `J(y) ≤ e^{−y}/y²`.
* `deriv_L_ne_zero_of_certificate`: **`L′(F, 1) ≠ 0`** from such a certificate.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real MeasureTheory Set Filter Topology Asymptotics
open TauCeti

noncomputable section

namespace TauTrack.TwistFamily.DerivSeries

open TauTrack.BSDLadder.Rank37 (J J_nonneg J_le integrableOn_log_mul_exp log_mul_exp_nonneg
  continuousOn_resToImagAxis)

/-! ### Setup -/

section Setup

variable {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2) (N : ℕ) [NeZero N]

/-- The level as a positive natural number. -/
abbrev lvl : ℕ+ := ⟨N, NeZero.pos N⟩

/-- `x = 2π/√N`. -/
def xN : ℝ := 2 * π / Real.sqrt N

theorem sqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))

theorem xN_pos : 0 < xN N := div_pos (by positivity) (sqrtN_pos N)

/-- `ψ(t) = F(it/√N)`, extended by `0` for `t ≤ 0`. -/
def psi (t : ℝ) : ℂ := resToImagAxis (⇑F) (t / Real.sqrt N)

theorem frickeCompletedL_eq_mellin : CuspForm.frickeCompletedL F (lvl N) = mellin (psi F N) :=
  by rfl

theorem coe_frickeGL_smul' (z : ℍ) : ((frickeGL ℝ N • z : ℍ) : ℂ) = -1 / ((N : ℂ) * z) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [val_det_frickeGL]; exact_mod_cast NeZero.pos N)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, coe_frickeGL]

variable {F N} in
/-- **`ψ(1/t) = −t² ψ(t)`** for `t > 0`, from `F(−1/(Nz)) = N z² F(z)`. -/
theorem psi_inv (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    {t : ℝ} (ht : 0 < t) : psi F N t⁻¹ = -(t : ℂ) ^ 2 * psi F N t := by
  have hs := sqrtN_pos N
  have ht' : 0 < t / Real.sqrt N := div_pos ht hs
  have hti : 0 < t⁻¹ / Real.sqrt N := div_pos (inv_pos.2 ht) hs
  have hsC : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsq : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hpt : (⟨Complex.I * ((t⁻¹ / Real.sqrt N : ℝ) : ℂ), by simpa using hti⟩ : ℍ) =
      frickeGL ℝ N • (⟨Complex.I * ((t / Real.sqrt N : ℝ) : ℂ), by simpa using ht'⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    rw [coe_frickeGL_smul']
    have hden : (N : ℂ) * (Complex.I * ((t / Real.sqrt N : ℝ) : ℂ)) ≠ 0 := by
      push_cast
      exact mul_ne_zero hNC (mul_ne_zero Complex.I_ne_zero (div_ne_zero htC hsC))
    rw [eq_div_iff hden]
    push_cast
    rw [← hsq]
    field_simp
    rw [Complex.I_sq]
  rw [psi, psi, resToImagAxis_of_pos _ hti, resToImagAxis_of_pos _ ht', hpt, hfr]
  have e : (N : ℂ) * (Complex.I * ((t / Real.sqrt N : ℝ) : ℂ)) ^ 2 = -(t : ℂ) ^ 2 := by
    push_cast
    rw [mul_pow, div_pow, hsq, Complex.I_sq]
    field_simp
  rw [e]

/-! ### Continuity and growth of `ψ` -/

variable [Γ.IsArithmetic]

theorem psi_eq_of_pos {t : ℝ} (ht : 0 < t) :
    psi F N t = (ModularForm.weakFEPair (by norm_num : (0 : ℤ) < 2) F).f (t / Real.sqrt N) := by
  have ht' : 0 < t / Real.sqrt N := div_pos ht (sqrtN_pos N)
  rw [psi, resToImagAxis_of_pos _ ht', ModularForm.weakFEPair_f,
    ofComplex_apply_of_im_pos (by simpa using ht')]

omit [Γ.IsArithmetic] in
theorem continuousOn_psi : ContinuousOn (psi F N) (Ioi 0) := by
  have hs : ContinuousOn (fun t : ℝ ↦ t / Real.sqrt N) (Ioi 0) := by fun_prop
  exact (continuousOn_resToImagAxis F).comp hs fun t ht ↦ div_pos ht (sqrtN_pos N)

omit [Γ.IsArithmetic] in
theorem locallyIntegrableOn_psi : LocallyIntegrableOn (psi F N) (Ioi 0) :=
  (continuousOn_psi F N).locallyIntegrableOn measurableSet_Ioi

theorem tendsto_div_sqrtN_atTop : Tendsto (fun t : ℝ ↦ t / Real.sqrt N) atTop atTop :=
  tendsto_id.atTop_div_const (sqrtN_pos N)

theorem tendsto_div_sqrtN_nhdsGT :
    Tendsto (fun t : ℝ ↦ t / Real.sqrt N) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_id.div_const (Real.sqrt N)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht (sqrtN_pos N)

theorem psi_isBigO_atTop : psi F N =O[atTop] (· ^ (-(2 : ℝ))) := by
  have hP := (CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 2) F).hf_top (-2)
  have h1 := hP.comp_tendsto (tendsto_div_sqrtN_atTop N)
  have h2 : (fun t : ℝ ↦ (t / Real.sqrt N) ^ (-(2 : ℝ))) =O[atTop] (· ^ (-(2 : ℝ))) := by
    refine ((isBigO_refl (· ^ (-(2 : ℝ))) atTop).const_mul_left
      ((Real.sqrt N) ^ (-(2 : ℝ)))⁻¹).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.div_rpow ht.le (sqrtN_pos N).le, div_eq_inv_mul]
  refine (h1.trans h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, psi_eq_of_pos F N ht]

theorem psi_isBigO_nhdsGT : psi F N =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  have hP := (CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 2) F).hf_zero 0
  have h1 := hP.comp_tendsto (tendsto_div_sqrtN_nhdsGT N)
  refine h1.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Function.comp_apply, psi_eq_of_pos F N ht]
  · filter_upwards with t
    simp

/-! ### The value and the derivative at the centre -/

theorem integrableOn_psi : IntegrableOn (psi F N) (Ioi 0) := by
  have h : MellinConvergent (psi F N) 1 :=
    mellinConvergent_of_isBigO_rpow (a := 2) (b := 0) (locallyIntegrableOn_psi F N)
      (psi_isBigO_atTop F N) (by norm_num) (psi_isBigO_nhdsGT F N) (by norm_num)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

/-- **Mellin differentiation**: `Λ_N′(1) = ∫₀^∞ log t · ψ(t) dt`, the integral converging. -/
theorem hasDerivAt_mellin :
    MellinConvergent (fun t ↦ log t • psi F N t) 1 ∧
      HasDerivAt (mellin (psi F N)) (mellin (fun t ↦ log t • psi F N t) 1) 1 :=
  mellin_hasDerivAt_of_isBigO_rpow (a := 2) (b := 0) (locallyIntegrableOn_psi F N)
    (psi_isBigO_atTop F N) (by norm_num) (psi_isBigO_nhdsGT F N) (by norm_num)

theorem integrableOn_log_smul_psi : IntegrableOn (fun t : ℝ ↦ log t • psi F N t) (Ioi 0) := by
  have h := (hasDerivAt_mellin F N).1
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

theorem image_inv_Ioi_one : (fun x : ℝ ↦ x⁻¹) '' Ioi 1 = Ioo 0 1 := by
  rw [Set.image_inv_eq_inv, Set.inv_Ioi₀ one_pos, inv_one]

theorem hasDerivWithinAt_inv_Ioi_one :
    ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) (Ioi 1) x :=
  fun _ hx ↦ (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt

theorem injOn_inv_Ioi_one : InjOn (fun x : ℝ ↦ x⁻¹) (Ioi 1) := fun _ _ _ _ h ↦ inv_injective h

variable {F N}

omit [Γ.IsArithmetic] in
/-- Folding `(0, 1]` onto `[1, ∞)`: `∫₀¹ ψ(t) dt = −∫₁^∞ ψ(t) dt`. -/
theorem integral_Ioc_psi (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    ∫ t in Ioc (0 : ℝ) 1, psi F N t = -∫ t in Ioi (1 : ℝ), psi F N t := by
  rw [integral_Ioc_eq_integral_Ioo, ← image_inv_Ioi_one,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hasDerivWithinAt_inv_Ioi_one
      injOn_inv_Ioi_one, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  rw [psi_inv hfr hu0, abs_neg, abs_of_pos (by positivity)]
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-- **`Λ_N(1) = 0`**: the root number is `−1`. -/
theorem frickeCompletedL_one
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    CuspForm.frickeCompletedL F (lvl N) 1 = 0 := by
  rw [frickeCompletedL_eq_mellin, mellin]
  have e : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) • psi F N t =
      ∫ t in Ioi (0 : ℝ), psi F N t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  rw [e, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_psi F N).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_psi F N).mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_psi hfr, neg_add_cancel]

omit [Γ.IsArithmetic] in
/-- Folding: `∫₀¹ log t · ψ(t) dt = ∫₁^∞ log t · ψ(t) dt`. -/
theorem integral_Ioc_log_smul_psi
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    ∫ t in Ioc (0 : ℝ) 1, log t • psi F N t = ∫ t in Ioi (1 : ℝ), log t • psi F N t := by
  rw [integral_Ioc_eq_integral_Ioo, ← image_inv_Ioi_one,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hasDerivWithinAt_inv_Ioi_one
      injOn_inv_Ioi_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  rw [psi_inv hfr hu0, Real.log_inv, abs_neg, abs_of_pos (by positivity)]
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-- **`Λ_N′(1) = 2 ∫₁^∞ log t · ψ(t) dt`.** -/
theorem hasDerivAt_frickeCompletedL_integral
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    HasDerivAt (CuspForm.frickeCompletedL F (lvl N))
      (2 * ∫ t in Ioi (1 : ℝ), log t • psi F N t) 1 := by
  have h := (hasDerivAt_mellin F N).2
  have hm : mellin (fun t ↦ log t • psi F N t) 1 = ∫ t in Ioi (0 : ℝ), log t • psi F N t := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  rw [hm, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_log_smul_psi F N).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_log_smul_psi F N).mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_log_smul_psi hfr, ← two_mul] at h
  exact h

/-! ### The `q`-series on the axis and term-by-term integration -/

variable (N) in
/-- `q^m = e^{−m x t}` at `τ = it/√N`, `x = 2π/√N`. -/
theorem qParam_pow_eq (t : ℝ) (m : ℕ) :
    Function.Periodic.qParam 1 (Complex.I * ((t / Real.sqrt N : ℝ) : ℂ)) ^ m =
      ((Real.exp (-(m * xN N) * t) : ℝ) : ℂ) := by
  have hs : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrtN_pos N).ne'
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul, Complex.ofReal_exp, xN]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

variable {c : ℕ → ℝ}

/-- **`ψ(t) = Σ aₘ e^{−m x t}`** for `t > 0`. -/
theorem hasSum_psi (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ ((c m * Real.exp (-(m * xN N) * t) : ℝ) : ℂ)) (psi F N t) := by
  have ht' : 0 < t / Real.sqrt N := div_pos ht (sqrtN_pos N)
  have h := ModularForm.hasSum_qExpansion (f := F) one_pos h1
    ⟨Complex.I * ((t / Real.sqrt N : ℝ) : ℂ), by simpa using ht'⟩
  rw [psi, resToImagAxis_of_pos _ ht']
  convert h using 1
  funext m
  rw [hc, UpperHalfPlane.coe_mk, qParam_pow_eq N t m]
  push_cast
  ring

end Setup

/-! ### The series `Σ aₘ J(m x)` -/

section Series

variable {x : ℝ} {c : ℕ → ℝ} {C : ℝ}

theorem c_zero_of_bound (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) : c 0 = 0 := by
  have h := hb 0
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at h
  exact abs_nonpos_iff.1 h

theorem C_nonneg_of_bound (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) : 0 ≤ C := by
  have h := hb 1
  simp only [Nat.cast_one, one_pow, mul_one] at h
  exact (abs_nonneg _).trans h

/-- `|aₘ| J(m x) ≤ (C/x²) (e^{−x})^m`, from `J(y) ≤ e^{−y}/y²`. -/
theorem abs_c_mul_J_le (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (m : ℕ) :
    |c m| * J (m * x) ≤ C / x ^ 2 * exp (-x) ^ m := by
  have hC := C_nonneg_of_bound hb
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [c_zero_of_bound hb, abs_zero, zero_mul]
    positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hJ := J_le (mul_pos hm0 hx)
  have he : exp (-(m * x)) = exp (-x) ^ m := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  calc |c m| * J (m * x) ≤ C * (m : ℝ) ^ 2 * (exp (-(m * x)) / (m * x) ^ 2) :=
        mul_le_mul (hb m) hJ (J_nonneg _) (by positivity)
    _ = C / x ^ 2 * exp (-x) ^ m := by
        rw [he]
        field_simp

theorem summable_geom_bound (hx : 0 < x) :
    Summable fun m : ℕ ↦ C / x ^ 2 * exp (-x) ^ m :=
  (summable_geometric_of_lt_one (exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left _

/-- The terms `aₘ J(m x)` are absolutely summable. -/
theorem summable_c_mul_J (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    Summable fun m : ℕ ↦ c m * J (m * x) :=
  (summable_geom_bound hx).of_norm_bounded fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (J_nonneg _)]
    exact abs_c_mul_J_le hx hb m

/-- **The tail `m > M` is at least `−(C/x²) e^{−(M+1)x}/(1 − e^{−x})`.** -/
theorem tail_ge (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (M : ℕ) :
    -(C / x ^ 2 * exp (-x) ^ (M + 1) / (1 - exp (-x))) ≤
      ∑' i : ℕ, c (i + (M + 1)) * J (((i + (M + 1) : ℕ) : ℝ) * x) := by
  have hq0 : 0 ≤ exp (-x) := (exp_pos _).le
  have hq1 : exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg : Summable fun i : ℕ ↦ C / x ^ 2 * exp (-x) ^ (i + (M + 1)) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ C / x ^ 2 * exp (-x) ^ m) (M + 1)).2
      (summable_geom_bound hx)
  have hs : Summable fun i : ℕ ↦ c (i + (M + 1)) * J (((i + (M + 1) : ℕ) : ℝ) * x) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ c m * J (m * x)) (M + 1)).2 (summable_c_mul_J hx hb)
  have hle : ∀ i : ℕ, -(C / x ^ 2 * exp (-x) ^ (i + (M + 1))) ≤
      c (i + (M + 1)) * J (((i + (M + 1) : ℕ) : ℝ) * x) := fun i ↦ by
    have h1 := abs_c_mul_J_le hx hb (i + (M + 1))
    have h2 := neg_abs_le (c (i + (M + 1)) * J (((i + (M + 1) : ℕ) : ℝ) * x))
    rw [abs_mul, abs_of_nonneg (J_nonneg _)] at h2
    linarith
  have hsum : ∑' i : ℕ, C / x ^ 2 * exp (-x) ^ (i + (M + 1)) =
      C / x ^ 2 * exp (-x) ^ (M + 1) / (1 - exp (-x)) := by
    have e : (fun i : ℕ ↦ C / x ^ 2 * exp (-x) ^ (i + (M + 1))) =
        fun i : ℕ ↦ (C / x ^ 2 * exp (-x) ^ (M + 1)) * exp (-x) ^ i := by
      funext i
      ring
    rw [e, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    ring
  calc -(C / x ^ 2 * exp (-x) ^ (M + 1) / (1 - exp (-x)))
      = ∑' i : ℕ, -(C / x ^ 2 * exp (-x) ^ (i + (M + 1))) := by rw [tsum_neg, hsum]
    _ ≤ _ := hg.neg.tsum_le_tsum hle hs

/-- **A rational certificate for `Σ aₘ J(m x) > 0`.** The coefficients `aₘ`, `m ≤ M`, are the
entries of `v`; `ℓ ≤ J(x)`; for `2 ≤ m ≤ M` with `aₘ < 0`, `J(m x) ≤ Uₘ`; `1/x ≤ u'`,
`e^{−x} ≤ q' < 1`, `C ≤ C'`; and `C' u'² q'^{M+1}/(1 − q') − Σ_{2≤m≤M} min(aₘ, 0) Uₘ < ℓ`. -/
theorem series_pos_of_certificate (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (M : ℕ) (hM : 1 ≤ M) (v : List ℤ) (hv : ∀ m, m ≤ M → c m = v.getD m 0)
    (hv1 : v.getD 1 0 = 1)
    (ℓ : ℚ) (hℓ : (ℓ : ℝ) ≤ J x) (U : List ℚ)
    (hU : ∀ m, 2 ≤ m → m ≤ M → v.getD m 0 < 0 → J (m * x) ≤ U.getD m 0)
    (u' q' C' : ℚ) (hu' : x⁻¹ ≤ u') (hq' : exp (-x) ≤ q') (hq1 : q' < 1) (hC : C ≤ C')
    (hcert : C' * u' ^ 2 * q' ^ (M + 1) / (1 - q') -
      ∑ m ∈ Finset.Ico 2 (M + 1), (min (v.getD m 0 : ℚ) 0) * U.getD m 0 < ℓ) :
    0 < ∑' m : ℕ, c m * J (m * x) := by
  have hC0 := C_nonneg_of_bound hb
  rw [← (summable_c_mul_J hx hb).sum_add_tsum_nat_add (M + 1)]
  have htail := tail_ge hx hb M
  -- the finite part
  have hfin : (ℓ : ℝ) + ∑ m ∈ Finset.Ico 2 (M + 1), ((min (v.getD m 0 : ℚ) 0 : ℚ) : ℝ) *
      (U.getD m 0 : ℝ) ≤ ∑ m ∈ Finset.range (M + 1), c m * J (m * x) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ M + 1)]
    have h01 : ∑ m ∈ Finset.Ico 0 2, c m * J (m * x) = J x := by
      rw [← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_range_one,
        c_zero_of_bound hb, hv 1 hM, hv1]
      simp
    rw [h01]
    refine add_le_add hℓ (Finset.sum_le_sum fun m hm ↦ ?_)
    rw [Finset.mem_Ico] at hm
    rw [hv m (by omega)]
    rcases lt_or_ge (v.getD m 0) 0 with hneg | hnn
    · rw [min_eq_left (by exact_mod_cast hneg.le)]
      push_cast
      exact mul_le_mul_of_nonpos_left (hU m hm.1 (by omega) hneg) (by exact_mod_cast hneg.le)
    · rw [min_eq_right (by exact_mod_cast hnn)]
      push_cast
      rw [zero_mul]
      exact mul_nonneg (by exact_mod_cast hnn) (J_nonneg _)
  -- the tail bound in rational terms
  have hq0 : 0 ≤ exp (-x) := (exp_pos _).le
  have hq1' : exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq'1 : (q' : ℝ) < 1 := by exact_mod_cast hq1
  have hxinv : 0 < x⁻¹ := inv_pos.2 hx
  have htail' : C / x ^ 2 * exp (-x) ^ (M + 1) / (1 - exp (-x)) ≤
      (C' : ℝ) * u' ^ 2 * q' ^ (M + 1) / (1 - q') := by
    have e : C / x ^ 2 = C * x⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    rw [e]
    have hC'0 : (0 : ℝ) ≤ C' := hC0.trans hC
    have hxu : x⁻¹ ^ 2 ≤ (u' : ℝ) ^ 2 := pow_le_pow_left₀ hxinv.le hu' 2
    have hqq : exp (-x) ^ (M + 1) ≤ (q' : ℝ) ^ (M + 1) := pow_le_pow_left₀ hq0 hq' _
    have hnum : C * x⁻¹ ^ 2 * exp (-x) ^ (M + 1) ≤ (C' : ℝ) * u' ^ 2 * q' ^ (M + 1) :=
      mul_le_mul (mul_le_mul hC hxu (by positivity) hC'0) hqq (by positivity)
        (mul_nonneg hC'0 (sq_nonneg _))
    exact div_le_div₀ (mul_nonneg (mul_nonneg hC'0 (sq_nonneg _)) (pow_nonneg (hq0.trans hq') _))
      hnum (by linarith) (by linarith)
  have hcert' : (C' : ℝ) * u' ^ 2 * q' ^ (M + 1) / (1 - q') -
      ∑ m ∈ Finset.Ico 2 (M + 1), ((min (v.getD m 0 : ℚ) 0 : ℚ) : ℝ) * (U.getD m 0 : ℝ) <
        (ℓ : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hcert
    push_cast at this ⊢
    exact this
  linarith

end Series

/-! ### The derivative of `L(F, s)` at the centre -/

section Derivative

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : CuspForm Γ 2} {N : ℕ} [NeZero N]
  {c : ℕ → ℝ} {C : ℝ}

/-- The `m`-th term `aₘ log t e^{−m x t}` of `log t · ψ(t)`. -/
def term (c : ℕ → ℝ) (N : ℕ) [NeZero N] (m : ℕ) (t : ℝ) : ℝ :=
  c m * (log t * Real.exp (-(m * xN N) * t))

theorem log_smul_psi_eq_tsum (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) {t : ℝ} (ht : 0 < t) :
    log t • psi F N t = ∑' m, ((term c N m t : ℝ) : ℂ) := by
  rw [Complex.real_smul, ← ((hasSum_psi h1 hc ht).mul_left (log t : ℂ)).tsum_eq]
  congr 1
  funext m
  simp only [term]
  push_cast
  ring

theorem integrableOn_term (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (m : ℕ) :
    IntegrableOn (term c N m) (Ioi 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : term c N 0 = 0 := by
      funext t
      simp [term, c_zero_of_bound hb]
    rw [h0]
    exact integrableOn_zero
  · exact (integrableOn_log_mul_exp (mul_pos (Nat.cast_pos.2 hm) (xN_pos N))).const_mul (c m)

theorem integral_term (m : ℕ) : ∫ t in Ioi (1 : ℝ), term c N m t = c m * J (m * xN N) := by
  simp only [term]
  rw [integral_const_mul, BSDLadder.Rank37.J]

theorem integral_norm_term (m : ℕ) :
    ∫ t in Ioi (1 : ℝ), ‖((term c N m t : ℝ) : ℂ)‖ = |c m| * J (m * xN N) := by
  rw [BSDLadder.Rank37.J, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, term, abs_mul,
    abs_of_nonneg (log_mul_exp_nonneg _ ht)]

/-- **Term-by-term integration**: `∫₁^∞ log t · ψ(t) dt = Σ aₘ J(m x)`. -/
theorem integral_log_smul_psi (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    ∫ t in Ioi (1 : ℝ), log t • psi F N t = ((∑' m : ℕ, c m * J (m * xN N) : ℝ) : ℂ) := by
  have hF : ∀ m : ℕ, Integrable (fun t ↦ ((term c N m t : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    fun m ↦ (integrableOn_term hb m).ofReal
  have hsum : Summable fun m : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖((term c N m t : ℝ) : ℂ)‖ := by
    simp only [integral_norm_term]
    exact Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (J_nonneg _))
      (abs_c_mul_J_le (xN_pos N) hb) (summable_geom_bound (xN_pos N))
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ log_smul_psi_eq_tsum h1 hc (zero_lt_one.trans ht)),
    ← integral_tsum_of_summable_integral_norm hF hsum, Complex.ofReal_tsum]
  congr 1
  funext m
  rw [integral_complex_ofReal, integral_term]

/-- **`Λ_N′(1) = 2 Σ aₘ J(m x)`.** -/
theorem hasDerivAt_frickeCompletedL_series
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    HasDerivAt (CuspForm.frickeCompletedL F (lvl N))
      (2 * ((∑' m : ℕ, c m * J (m * xN N) : ℝ) : ℂ)) 1 := by
  have h := hasDerivAt_frickeCompletedL_integral hfr
  rwa [integral_log_smul_psi h1 hc hb] at h

/-- **`L′(F, 1) = 2x Σ aₘ J(m x)`**, `x = 2π/√N`. -/
theorem hasDerivAt_L_series
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    HasDerivAt (ModularForm.L two_pos F)
      ((2 * xN N * ∑' m : ℕ, c m * J (m * xN N) : ℝ) : ℂ) 1 := by
  have h := TauTrack.BSDLadder.Rank389.hasDerivAt_L_one_of_eq_zero F (lvl N) two_pos
    (frickeCompletedL_one hfr) (hasDerivAt_frickeCompletedL_series hfr h1 hc hb)
  rw [TauTrack.BSDLadder.Rank389.levelFactor_one (N := ((lvl N : ℕ+) : ℕ)) (PNat.ne_zero _)]
    at h
  convert h using 1
  simp only [xN, PNat.mk_coe]
  push_cast
  ring

theorem deriv_L_eq_series
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    deriv (ModularForm.L two_pos F) 1 = ((2 * xN N * ∑' m : ℕ, c m * J (m * xN N) : ℝ) : ℂ) :=
  (hasDerivAt_L_series hfr h1 hc hb).deriv

/-- **`L′(F, 1) ≠ 0` from a rational certificate** (`series_pos_of_certificate`). -/
theorem deriv_L_ne_zero_of_certificate
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (M : ℕ) (hM : 1 ≤ M) (v : List ℤ) (hv : ∀ m, m ≤ M → c m = v.getD m 0)
    (hv1 : v.getD 1 0 = 1) (ℓ : ℚ) (hℓ : (ℓ : ℝ) ≤ J (xN N)) (U : List ℚ)
    (hU : ∀ m, 2 ≤ m → m ≤ M → v.getD m 0 < 0 → J (m * xN N) ≤ U.getD m 0)
    (u' q' C' : ℚ) (hu' : (xN N)⁻¹ ≤ u') (hq' : exp (-xN N) ≤ q') (hq1 : q' < 1) (hC : C ≤ C')
    (hcert : C' * u' ^ 2 * q' ^ (M + 1) / (1 - q') -
      ∑ m ∈ Finset.Ico 2 (M + 1), (min (v.getD m 0 : ℚ) 0) * U.getD m 0 < ℓ) :
    deriv (ModularForm.L two_pos F) 1 ≠ 0 := by
  have hS := series_pos_of_certificate (xN_pos N) hb M hM v hv hv1 ℓ hℓ U hU u' q' C' hu' hq'
    hq1 hC hcert
  rw [deriv_L_eq_series hfr h1 hc hb]
  exact_mod_cast (mul_pos (mul_pos two_pos (xN_pos N)) hS).ne'

end Derivative

end TauTrack.TwistFamily.DerivSeries
