module

public import TauTrack.BSDLadder.Newform37
public import TauTrack.BSDLadder.Rank37Integrals
public import TauCeti.NumberTheory.ModularForms.LFunction.Order
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import Mathlib.Analysis.MellinTransform
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.Analysis.BoxIntegral.Basic
import all Mathlib.Analysis.MellinTransform
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.L1
import all Mathlib.MeasureTheory.VectorMeasure.Integral
import all Mathlib.NumberTheory.Chebyshev
import all Mathlib.NumberTheory.Cyclotomic.Basic
import all Mathlib.Probability.Kernel.Disintegration.CDFToKernel
import all TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import all TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import all TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.BSDLadder.Newform37
import all TauTrack.BSDLadder.Newform37Shells
import all TauTrack.S52.Cusp37
import Aesop.Search.Queue
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# `L′(f₃₇, 1) ≠ 0`: the analytic rank of `newform37` is one

Let `f = newform37` (`Newform37.lean`), `ψ(t) = f(it/√37)` and `Λ₃₇(s) = ∫₀^∞ t^{s−1} ψ(t) dt`
(TauCeti's `frickeCompletedL f 37`, which is `37^{s/2} (2π)^{−s} Γ(s) L(f, s)`).

* `psi_inv`: the Fricke sign `+1` (`frickeSign_newform37`) gives `ψ(1/t) = −t² ψ(t)`.
* `hasDerivAt_Λ37`: differentiating the Mellin transform under the integral and folding `(0, 1]`
  onto `[1, ∞)` by `t ↦ 1/t`, **`Λ₃₇′(1) = 2 ∫₁^∞ log t · ψ(t) dt`**.
* `hasSum_psi`, `integral_log_smul_psi`: `ψ(t) = Σ aₘ e^{−m x t}` with `x = 2π/√37`, and term by
  term **`∫₁^∞ log t · ψ(t) dt = S := Σ aₘ J(m x)`**, `J` as in `Rank37Integrals.lean`.
* `abs_c37_mul_J_le`: `|aₘ| J(m x) ≤ 648 (2/3)^m`, from the box bound `|aₘ| ≤ (2m + 1)⁴`
  (`Newform37Shells.lean`).
* `S37_pos`: **`S > 0`**: `J(x) ≥ 0.1664`, the terms `2 ≤ m ≤ 40` (coefficients from the theta
  series) total at most `0.09` in exact rational arithmetic (`finBoundQ`), the tail at most
  `0.0002`.
* `deriv_Λ37_ne_zero`, `Λ37_one`, `analyticOrderAt_Λ37`: `Λ₃₇(1) = 0` (root number `−1`) and
  `Λ₃₇′(1) = 2S ≠ 0`, so `Λ₃₇` has a simple zero at 1.
* `analyticOrderAt_L_newform37`, `deriv_L_newform37_ne_zero`, `analyticRank_newform37`:
  **`L(f, s)` has a simple zero at `s = 1`, `L′(f, 1) ≠ 0`, and the analytic rank is `1`.**

Classically `L′(f, 1) = 2xS` (the factor `√37/(2π)` of `Λ₃₇` at `s = 1`; not restated here), so
the bound corresponds to `L′(f, 1) > 0.15`; the value is `0.3059997738…` (calibration in
`scripts/numerics/l37_calibrate.py`, not asserted). This is the classical route to
`L′(E, 1)` in rank one (J. Buhler, B. Gross, D. Zagier, Math. Comp. 44 (1985); J. Cremona,
*Algorithms for modular elliptic curves*, §2.13, where the series is `2 Σ (aₙ/n) E₁(2πn/√N)`).

Lane D of the 8 Dec 2026 push.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real MeasureTheory Set Filter Topology Asymptotics
open TauCeti HeckeRing.GL2 CongruenceSubgroup
open scoped ModularForm

noncomputable section

namespace TauTrack.BSDLadder.Rank37

open TauTrack.BSDLadder.Newform37 TauTrack.S52

/-- The level `37` as a positive natural, in the form TauCeti's functional equation uses. -/
abbrev N37 : ℕ+ := (37 : ℕ).toPNat (NeZero.pos 37)

/-- The level-37 completed `L`-function `Λ₃₇(s) = 37^{s/2} (2π)^{−s} Γ(s) L(f, s)`. -/
abbrev Λ37 : ℂ → ℂ := CuspForm.frickeCompletedL newform37.toCuspForm N37

/-- `ψ(t) = f(it/√37)`, extended by `0` for `t ≤ 0`. -/
def psi (t : ℝ) : ℂ := resToImagAxis (⇑newform37.toCuspForm) (t / Real.sqrt (37 : ℕ))

theorem Λ37_eq_mellin : Λ37 = mellin psi := by rfl

theorem sqrt37_pos : 0 < Real.sqrt (37 : ℕ) := Real.sqrt_pos.2 (by norm_num)

/-! ### The functional equation on the imaginary axis -/

/-- With Fricke sign `+1` the form is invariant under `f ↦ f ∣₂ W₃₇`. -/
theorem slash_fricke_newform37 :
    (⇑newform37.toCuspForm ∣[(2 : ℤ)] frickeGL ℝ 37) = ⇑newform37.toCuspForm := by
  have h := coe_normalizedFrickeOperatorCusp (N := 37) 2 newform37.toCuspForm
  rw [newform37.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform37_χ,
    frickeSign_newform37, one_smul, atkinLehnerNormalizer_def, sub_self, zpow_zero,
    one_smul] at h
  exact h.symm

/-- **`ψ(1/t) = −t² ψ(t)`** for `t > 0`. -/
theorem psi_inv {t : ℝ} (ht : 0 < t) : psi t⁻¹ = -(t : ℂ) ^ 2 * psi t := by
  have h := UpperHalfPlane.resToImagAxis_slash_frickeGL (N := 37) (k := 2)
    (⇑newform37.toCuspForm) (t := t)
  rw [slash_fricke_newform37] at h
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [psi]
  rw [h, one_div, sub_self, zpow_zero, one_mul, zpow_neg, zpow_neg, zpow_two, zpow_two,
    Complex.I_mul_I]
  field_simp

/-! ### Continuity and growth of `ψ` -/

/-- `ψ(t) = φ(t/√37)` for `t > 0`, with `φ(t) = f(ofComplex(it))` Mathlib's restriction. -/
theorem psi_eq_of_pos {t : ℝ} (ht : 0 < t) :
    psi t = (ModularForm.weakFEPair (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm).f
      (t / Real.sqrt (37 : ℕ)) := by
  have ht' : 0 < t / Real.sqrt (37 : ℕ) := div_pos ht sqrt37_pos
  rw [psi, resToImagAxis_of_pos _ ht', ModularForm.weakFEPair_f,
    ofComplex_apply_of_im_pos (by simpa using ht')]

/-- The restriction of a cusp form to the imaginary axis is continuous on `t > 0` (stated
generically so that elaboration never unfolds `newform37`). -/
theorem continuousOn_resToImagAxis {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (F : CuspForm Γ k) :
    ContinuousOn (resToImagAxis ⇑F) (Ioi 0) := fun _ ht ↦
  (differentiableAt_resToImagAxis_of_mDiffAt (⇑F) ht
    (ModularFormClass.holo F _)).continuousAt.continuousWithinAt

theorem continuousOn_psi : ContinuousOn psi (Ioi 0) := by
  have hs : ContinuousOn (fun t : ℝ ↦ t / Real.sqrt (37 : ℕ)) (Ioi 0) := by fun_prop
  exact (continuousOn_resToImagAxis newform37.toCuspForm).comp hs
    fun t ht ↦ div_pos ht sqrt37_pos

theorem locallyIntegrableOn_psi : LocallyIntegrableOn psi (Ioi 0) :=
  continuousOn_psi.locallyIntegrableOn measurableSet_Ioi

theorem tendsto_div_sqrt37_atTop :
    Tendsto (fun t : ℝ ↦ t / Real.sqrt (37 : ℕ)) atTop atTop :=
  tendsto_id.atTop_div_const sqrt37_pos

theorem tendsto_div_sqrt37_nhdsGT :
    Tendsto (fun t : ℝ ↦ t / Real.sqrt (37 : ℕ)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_id.div_const (Real.sqrt (37 : ℕ))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht sqrt37_pos

theorem psi_isBigO_atTop : psi =O[atTop] (· ^ (-(2 : ℝ))) := by
  have hP := (CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 2)
    newform37.toCuspForm).hf_top (-2)
  have h1 := hP.comp_tendsto tendsto_div_sqrt37_atTop
  have h2 : (fun t : ℝ ↦ (t / Real.sqrt (37 : ℕ)) ^ (-(2 : ℝ))) =O[atTop]
      (· ^ (-(2 : ℝ))) := by
    refine ((isBigO_refl (· ^ (-(2 : ℝ))) atTop).const_mul_left
      ((Real.sqrt (37 : ℕ)) ^ (-(2 : ℝ)))⁻¹).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.div_rpow ht.le sqrt37_pos.le, div_eq_inv_mul]
  refine (h1.trans h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, psi_eq_of_pos ht]

theorem psi_isBigO_nhdsGT : psi =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  have hP := (CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 2)
    newform37.toCuspForm).hf_zero 0
  have h1 := hP.comp_tendsto tendsto_div_sqrt37_nhdsGT
  refine h1.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Function.comp_apply, psi_eq_of_pos ht]
  · filter_upwards with t
    simp

/-! ### The derivative at the centre -/

/-- **Mellin differentiation**: `Λ₃₇′(1) = ∫₀^∞ log t · ψ(t) dt`, the integral converging. -/
theorem hasDerivAt_Λ37_mellin :
    MellinConvergent (fun t ↦ log t • psi t) 1 ∧
      HasDerivAt Λ37 (mellin (fun t ↦ log t • psi t) 1) 1 :=
  mellin_hasDerivAt_of_isBigO_rpow (a := 2) (b := 0) locallyIntegrableOn_psi psi_isBigO_atTop
    (by norm_num) psi_isBigO_nhdsGT (by norm_num)

theorem integrableOn_log_smul_psi : IntegrableOn (fun t : ℝ ↦ log t • psi t) (Ioi 0) := by
  have h := hasDerivAt_Λ37_mellin.1
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

theorem mellin_log_smul_psi_one :
    mellin (fun t ↦ log t • psi t) 1 = ∫ t in Ioi (0 : ℝ), log t • psi t := by
  rw [mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp

/-- Folding `(0, 1]` onto `[1, ∞)`: `∫₀¹ log t · ψ(t) dt = ∫₁^∞ log t · ψ(t) dt`. -/
theorem integral_Ioc_log_smul_psi :
    ∫ t in Ioc (0 : ℝ) 1, log t • psi t = ∫ t in Ioi (1 : ℝ), log t • psi t := by
  have himg : (fun x : ℝ ↦ x⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [Set.image_inv_eq_inv, Set.inv_Ioi₀ one_pos, inv_one]
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(x ^ 2)⁻¹) (Ioi 1) x :=
    fun x hx ↦ (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x⁻¹) (Ioi 1) := fun x _ y _ h ↦ inv_injective h
  rw [integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  rw [psi_inv hu0, Real.log_inv, abs_neg, abs_of_pos (by positivity)]
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-- **`Λ₃₇′(1) = 2 ∫₁^∞ log t · ψ(t) dt`.** -/
theorem hasDerivAt_Λ37 :
    HasDerivAt Λ37 (2 * ∫ t in Ioi (1 : ℝ), log t • psi t) 1 := by
  have h := hasDerivAt_Λ37_mellin.2
  rw [mellin_log_smul_psi_one, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_log_smul_psi.mono_set Ioc_subset_Ioi_self)
      (integrableOn_log_smul_psi.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_log_smul_psi, ← two_mul] at h
  exact h

/-! ### The `q`-series on the axis -/

/-- The real coefficients `aₘ` of `f`. -/
def c37 (m : ℕ) : ℝ := ((qExpansion 1 cusp37a).coeff m).re

theorem coeff_eq_c37 (m : ℕ) : (qExpansion 1 cusp37a).coeff m = (c37 m : ℂ) := by
  obtain ⟨r, hr, -⟩ := qExpansion_cusp37a_coeff_eq_real m
  rw [c37, hr, Complex.ofReal_re]

theorem abs_c37_le (m : ℕ) : |c37 m| ≤ (2 * m + 1) ^ 4 := by
  obtain ⟨r, hr, hb⟩ := qExpansion_cusp37a_coeff_eq_real m
  rw [c37, hr, Complex.ofReal_re]
  exact hb

theorem c37_eq (m : ℕ) (hm : m < 41) : c37 m = (coeffs37.getD m 0 : ℤ) := by
  rw [c37, qExpansion_cusp37a_coeff_eq40 m hm, Complex.intCast_re]

theorem c37_zero : c37 0 = 0 := by
  rw [c37_eq 0 (by norm_num)]
  simp [coeffs37]

theorem c37_one : c37 1 = 1 := by
  rw [c37_eq 1 (by norm_num)]
  simp [coeffs37]

theorem sqrt_natCast_37 : Real.sqrt (37 : ℕ) = Real.sqrt 37 := by norm_num

/-- `q^m = e^{−m x t}` at `τ = it/√37`, `x = 2π/√37`. -/
theorem qParam_pow_eq (t : ℝ) (m : ℕ) :
    Function.Periodic.qParam 1 (Complex.I * ((t / Real.sqrt (37 : ℕ) : ℝ) : ℂ)) ^ m =
      ((Real.exp (-(m * xi) * t) : ℝ) : ℂ) := by
  have hs : (Real.sqrt 37 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 37)).ne'
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul, Complex.ofReal_exp, xi,
    sqrt_natCast_37]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`ψ(t) = Σ aₘ e^{−m x t}`** for `t > 0`. -/
theorem hasSum_psi {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ ((c37 m * Real.exp (-(m * xi) * t) : ℝ) : ℂ)) (psi t) := by
  have ht' : 0 < t / Real.sqrt (37 : ℕ) := div_pos ht sqrt37_pos
  have h := ModularForm.hasSum_qExpansion (f := cusp37a) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 37)
    ⟨Complex.I * ((t / Real.sqrt (37 : ℕ) : ℝ) : ℂ), by simpa using ht'⟩
  rw [psi, coe_newform37, resToImagAxis_of_pos _ ht']
  convert h using 1
  funext m
  rw [coeff_eq_c37, UpperHalfPlane.coe_mk, qParam_pow_eq t m]
  push_cast
  ring

/-- The `m`-th term `aₘ log t e^{−m x t}` of `log t · ψ(t)`. -/
def term (m : ℕ) (t : ℝ) : ℝ := c37 m * (log t * Real.exp (-(m * xi) * t))

theorem log_smul_psi_eq_tsum {t : ℝ} (ht : 0 < t) :
    log t • psi t = ∑' m, ((term m t : ℝ) : ℂ) := by
  rw [Complex.real_smul, ← ((hasSum_psi ht).mul_left (log t : ℂ)).tsum_eq]
  congr 1
  funext m
  simp only [term]
  push_cast
  ring

theorem integrableOn_term (m : ℕ) : IntegrableOn (term m) (Ioi 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : term 0 = 0 := by
      funext t
      simp [term, c37_zero]
    rw [h0]
    exact integrableOn_zero
  · exact (integrableOn_log_mul_exp (mul_pos (Nat.cast_pos.2 hm) xi_pos)).const_mul (c37 m)

theorem integral_term (m : ℕ) : ∫ t in Ioi (1 : ℝ), term m t = c37 m * J (m * xi) := by
  simp only [term]
  rw [integral_const_mul, J]

theorem integral_norm_term (m : ℕ) :
    ∫ t in Ioi (1 : ℝ), ‖((term m t : ℝ) : ℂ)‖ = |c37 m| * J (m * xi) := by
  rw [J, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, term, abs_mul,
    abs_of_nonneg (log_mul_exp_nonneg _ ht)]

/-! ### Bounds for the terms -/

/-- `J(m x) ≤ e^{−m}/m²` for `m ≥ 1`, since `x ≥ 1`. -/
theorem J_mul_xi_le (m : ℕ) (hm : 1 ≤ m) : J (m * xi) ≤ exp (-m) / (m : ℝ) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy : 0 < (m : ℝ) * xi := mul_pos (by linarith) xi_pos
  have hmx : (m : ℝ) ≤ m * xi := le_mul_of_one_le_right (by linarith) one_le_xi
  refine (J_le hy).trans (div_le_div₀ (exp_pos _).le (exp_le_exp.2 (by linarith))
    (by positivity) (pow_le_pow_left₀ (by linarith) hmx 2))

theorem exp_neg_half_le : exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
  have h := Real.add_one_le_exp (1 / 2 : ℝ)
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  linarith

/-- **`|aₘ| J(m x) ≤ 648 (2/3)^m`**: from `|aₘ| ≤ (2m + 1)⁴` (a box count) and `m² ≤ 8 e^{m/2}`. -/
theorem abs_c37_mul_J_le (m : ℕ) : |c37 m| * J (m * xi) ≤ 648 * (2 / 3 : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [c37_zero]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hJ := J_mul_xi_le m hm
  have hc : |c37 m| ≤ 81 * (m : ℝ) ^ 4 := by
    refine (abs_c37_le m).trans ?_
    have h3 : 2 * (m : ℝ) + 1 ≤ 3 * m := by linarith
    calc (2 * (m : ℝ) + 1) ^ 4 ≤ (3 * m) ^ 4 := pow_le_pow_left₀ (by positivity) h3 4
      _ = 81 * (m : ℝ) ^ 4 := by ring
  have hsq : (m : ℝ) ^ 2 ≤ 8 * exp (m / 2) := by
    have h := Real.pow_div_factorial_le_exp (m / 2) (by positivity) 2
    norm_num [Nat.factorial] at h
    linarith
  have he : exp ((m : ℝ) / 2) * exp (-m) = exp (-(1 / 2 : ℝ)) ^ m := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    ring
  calc |c37 m| * J (m * xi) ≤ 81 * (m : ℝ) ^ 4 * (exp (-m) / (m : ℝ) ^ 2) :=
        mul_le_mul hc hJ (J_nonneg _) (by positivity)
    _ = 81 * (m : ℝ) ^ 2 * exp (-m) := by field_simp
    _ ≤ 81 * (8 * exp (m / 2)) * exp (-m) := by gcongr
    _ = 648 * (exp ((m : ℝ) / 2) * exp (-m)) := by ring
    _ = 648 * exp (-(1 / 2 : ℝ)) ^ m := by rw [he]
    _ ≤ 648 * (2 / 3 : ℝ) ^ m := by gcongr; exact exp_neg_half_le

theorem summable_geom_bound : Summable fun m : ℕ ↦ 648 * (2 / 3 : ℝ) ^ m :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 648

/-- The terms `aₘ J(m x)` are absolutely summable. -/
theorem summable_c37_mul_J : Summable fun m : ℕ ↦ c37 m * J (m * xi) :=
  summable_geom_bound.of_norm_bounded fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (J_nonneg _)]
    exact abs_c37_mul_J_le m

/-- `S = Σ aₘ J(m x)`, so that `Λ₃₇′(1) = 2S`. -/
def S37 : ℝ := ∑' m : ℕ, c37 m * J (m * xi)

/-- **Term-by-term integration**: `∫₁^∞ log t · ψ(t) dt = Σ aₘ J(m x)`. -/
theorem integral_log_smul_psi : ∫ t in Ioi (1 : ℝ), log t • psi t = (S37 : ℂ) := by
  have hF : ∀ m : ℕ, Integrable (fun t ↦ ((term m t : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    fun m ↦ (integrableOn_term m).ofReal
  have hsum : Summable fun m : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖((term m t : ℝ) : ℂ)‖ := by
    simp only [integral_norm_term]
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (J_nonneg _))
      abs_c37_mul_J_le summable_geom_bound
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ log_smul_psi_eq_tsum (zero_lt_one.trans ht)),
    ← integral_tsum_of_summable_integral_norm hF hsum, S37, Complex.ofReal_tsum]
  congr 1
  funext m
  rw [integral_complex_ofReal, integral_term]

/-! ### The numerical bound `S > 0` -/

/-- `J(x) ≥ 0.1664`, from `J(y) ≥ e^{−y}/(y(y + 1))` and `1 ≤ x ≤ 1.04`. -/
theorem J_xi_ge : (0.1664 : ℝ) ≤ J xi := by
  have h1 : exp (-1.04) ≤ exp (-xi) := exp_le_exp.2 (by linarith [xi_le])
  have h2 : 0.36787944116 * 0.96 ≤ exp (-1.04 : ℝ) := by
    have e1 := Real.exp_neg_one_gt_d9
    have e2 := Real.add_one_le_exp (-0.04 : ℝ)
    have e : exp (-1.04 : ℝ) = exp (-1) * exp (-0.04) := by rw [← exp_add]; norm_num
    rw [e]
    nlinarith [exp_pos (-1 : ℝ), exp_pos (-0.04 : ℝ)]
  have h3 : xi * (xi + 1) ≤ 1.04 * 2.04 := by nlinarith [xi_le, one_le_xi]
  have h4 : 0 < xi * (xi + 1) := by nlinarith [one_le_xi]
  calc (0.1664 : ℝ) ≤ 0.36787944116 * 0.96 / (1.04 * 2.04) := by norm_num
    _ ≤ exp (-xi) / (xi * (xi + 1)) := div_le_div₀ (exp_pos _).le (h2.trans h1) h4 h3
    _ ≤ J xi := le_J xi_pos

/-- `aₘ J(m x) ≥ −|aₘ| (0.368)^m / m²` for `m ≥ 1`, from `e^{−1} < 0.368`. -/
theorem term_lower (m : ℕ) (hm : 1 ≤ m) :
    -(|c37 m| * ((46 / 125 : ℝ) ^ m / (m : ℝ) ^ 2)) ≤ c37 m * J (m * xi) := by
  have hJ0 := J_nonneg ((m : ℝ) * xi)
  have he : exp (-(m : ℝ)) ≤ (46 / 125 : ℝ) ^ m := by
    rw [show -(m : ℝ) = m * (-1) by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) m
  have hJ : J (m * xi) ≤ (46 / 125 : ℝ) ^ m / (m : ℝ) ^ 2 :=
    (J_mul_xi_le m hm).trans (div_le_div_of_nonneg_right he (by positivity))
  have h := neg_abs_le (c37 m * J (m * xi))
  rw [abs_mul, abs_of_nonneg hJ0] at h
  have := mul_le_mul_of_nonneg_left hJ (abs_nonneg (c37 m))
  linarith

/-- The finite sum `Σ_{m=2}^{40} |aₘ| (0.368)^m/m² ≤ 0.09`, in exact rational arithmetic. -/
theorem finBoundQ : ∑ i ∈ Finset.range 39, ((coeffs37.getD (i + 1 + 1) 0).natAbs : ℚ) *
    (46 / 125 : ℚ) ^ (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℚ) ^ 2 ≤ 9 / 100 := by
  decide +kernel

theorem finBoundR : ∑ i ∈ Finset.range 39, ((coeffs37.getD (i + 1 + 1) 0).natAbs : ℝ) *
    (46 / 125 : ℝ) ^ (i + 1 + 1) / ((i : ℝ) + 1 + 1) ^ 2 ≤ 9 / 100 := by
  have h := (Rat.cast_le (K := ℝ)).2 finBoundQ
  push_cast at h
  exact h

theorem finite_part_ge : -(9 / 100 : ℝ) ≤
    ∑ i ∈ Finset.range 39, c37 (i + 1 + 1) * J (((i + 1 + 1 : ℕ) : ℝ) * xi) := by
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ term_lower (i + 1 + 1) (by omega))
  rw [Finset.sum_neg_distrib, neg_le_neg_iff]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le finBoundR
  have hi' : i + 1 + 1 < 41 := by
    rw [Finset.mem_range] at hi
    omega
  rw [c37_eq _ hi', Nat.cast_natAbs, Int.cast_abs]
  push_cast
  ring

theorem tail_ge : -(1944 * (2 / 3 : ℝ) ^ 41) ≤
    ∑' i : ℕ, c37 (i + 41) * J (((i + 41 : ℕ) : ℝ) * xi) := by
  have hg : Summable fun i : ℕ ↦ 648 * (2 / 3 : ℝ) ^ (i + 41) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ 648 * (2 / 3 : ℝ) ^ m) 41).2 summable_geom_bound
  have hb : Summable fun i : ℕ ↦ c37 (i + 41) * J (((i + 41 : ℕ) : ℝ) * xi) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ c37 m * J (m * xi)) 41).2 summable_c37_mul_J
  have hle : ∀ i : ℕ, -(648 * (2 / 3 : ℝ) ^ (i + 41)) ≤
      c37 (i + 41) * J (((i + 41 : ℕ) : ℝ) * xi) := fun i ↦ by
    have h1 := abs_c37_mul_J_le (i + 41)
    have h2 := neg_abs_le (c37 (i + 41) * J (((i + 41 : ℕ) : ℝ) * xi))
    rw [abs_mul, abs_of_nonneg (J_nonneg _)] at h2
    linarith
  have hsum : ∑' i : ℕ, 648 * (2 / 3 : ℝ) ^ (i + 41) = 1944 * (2 / 3 : ℝ) ^ 41 := by
    have e : (fun i : ℕ ↦ 648 * (2 / 3 : ℝ) ^ (i + 41)) =
        fun i : ℕ ↦ (648 * (2 / 3 : ℝ) ^ 41) * (2 / 3 : ℝ) ^ i := by
      funext i
      ring
    rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc -(1944 * (2 / 3 : ℝ) ^ 41) = ∑' i : ℕ, -(648 * (2 / 3 : ℝ) ^ (i + 41)) := by
        rw [tsum_neg, hsum]
    _ ≤ _ := hg.neg.tsum_le_tsum hle hb

/-- **`S = Σ aₘ J(m x) > 0`** (indeed `S > 0.076`): `J(x) ≥ 0.1664` against `0.09` for
`2 ≤ m ≤ 40` and `0.0002` for the tail. -/
theorem S37_pos : 0 < S37 := by
  rw [S37, ← summable_c37_mul_J.sum_add_tsum_nat_add 41, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have h0 : c37 0 * J (((0 : ℕ) : ℝ) * xi) = 0 := by rw [c37_zero, zero_mul]
  have h1 : c37 (0 + 1) * J (((0 + 1 : ℕ) : ℝ) * xi) = J xi := by
    rw [zero_add, c37_one, Nat.cast_one, one_mul, one_mul]
  rw [h0, h1]
  have hf := finite_part_ge
  have ht := tail_ge
  have hJ := J_xi_ge
  have hnum : (1944 : ℝ) * (2 / 3) ^ 41 < 0.001 := by norm_num
  linarith

/-! ### The derivative and the analytic rank -/

/-- **`Λ₃₇′(1) = 2S`.** -/
theorem hasDerivAt_Λ37_S37 : HasDerivAt Λ37 (2 * (S37 : ℂ)) 1 := by
  have h := hasDerivAt_Λ37
  rwa [integral_log_smul_psi] at h

/-- **`Λ₃₇′(1) ≠ 0`.** -/
theorem deriv_Λ37_ne_zero : deriv Λ37 1 ≠ 0 := by
  rw [hasDerivAt_Λ37_S37.deriv]
  exact mul_ne_zero two_ne_zero (by exact_mod_cast S37_pos.ne')

/-- **`Λ₃₇(1) = 0`**, from the root number `−1`. -/
theorem Λ37_one : Λ37 1 = 0 := by
  have h := newform37.frickeCompletedL_sub_eq newform37_χ 1
  rw [frickeSign_newform37, show ((2 : ℤ) : ℂ) - 1 = 1 by norm_num, zpow_two,
    Complex.I_mul_I] at h
  linear_combination h / 2

/-- **`Λ₃₇` has a simple zero at `s = 1`.** -/
theorem analyticOrderAt_Λ37 : analyticOrderAt Λ37 1 = 1 :=
  AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    ((CuspForm.differentiable_frickeCompletedL _ _).analyticAt 1) Λ37_one deriv_Λ37_ne_zero

/-- **`L(f, s)` has a simple zero at `s = 1`.** -/
theorem analyticOrderAt_L_newform37 :
    analyticOrderAt (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm) 1 = 1 := by
  rw [← CuspForm.analyticOrderAt_frickeCompletedL_eq_L _ N37 _ (by norm_num)]
  exact analyticOrderAt_Λ37

/-- **`L′(f, 1) ≠ 0`.** -/
theorem deriv_L_newform37_ne_zero :
    deriv (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm) 1 ≠ 0 := by
  have hA := (CuspForm.differentiable_L (by norm_num : (0 : ℤ) < 2)
    newform37.toCuspForm).analyticAt (1 : ℂ)
  have hord := analyticOrderAt_L_newform37
  have hL1 : ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm 1 = 0 := by
    by_contra h
    have := hA.analyticOrderAt_eq_zero.2 h
    rw [hord] at this
    exact one_ne_zero this
  have h := hA.analyticOrderAt_deriv_add_one
  simp only [hL1, sub_zero] at h
  rw [hord] at h
  have h0 : analyticOrderAt (deriv (ModularForm.L (by norm_num : (0 : ℤ) < 2)
      newform37.toCuspForm)) 1 = 0 := by simpa using h
  exact hA.deriv.analyticOrderAt_eq_zero.1 h0

/-- **The analytic rank of `f = newform37` is exactly one.** -/
theorem analyticRank_newform37 : newform37.analyticRank (by norm_num : (0 : ℤ) < 2) = 1 := by
  rw [Newform.analyticRank_def, analyticOrderNatAt,
    show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num, analyticOrderAt_L_newform37]
  rfl

end TauTrack.BSDLadder.Rank37
