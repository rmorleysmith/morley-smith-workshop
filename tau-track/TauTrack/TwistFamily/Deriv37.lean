/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.TwistDeriv
import TauTrack.BSDLadder.EichlerShimura37

/-!
# `L′(f₃₇, 1) ≠ 0` from the general certificate

`f = newform37` (`Newform37.lean`) has Fricke sign `+1`, so `f(−1/(37z)) = 37 z² f(z)`
(`newform37_frickeGL_smul`). By modularity of 37a1 (`EichlerShimura37.modularity_E37Q`) its
coefficients are `aₘ(37a1)`, and Hasse's bound gives `|aₘ| ≤ m²` (`abs_LFunction_le_sq`). The
general certificate `DerivSeries.deriv_L_ne_zero_of_certificate` then needs only:

* `x = 2π/√37 ∈ (1.0329, 1.033)`, `1/x ≤ 0.9682`, `e^{−x} ∈ [0.3559, 0.356]`
  (`e^{−x} = (e^{−x/2})²`, Taylor with remainder at `x/2`);
* `J(x) ≥ 0.18721` (`J_x37_ge`, five dyadic chords of `log`; the value is `0.20102…`);
* `a₁ = 1`, `a₂ = −2`, with `J(2x) ≤ e^{−2x}/(2x)²` (tangent of `log` at `1`);
* `cert37`: the tail `Σ_{m ≥ 3} m² J(m x) ≤ u′² q′³/(1 − q′) ≤ 0.0656` and the term
  `2 J(2x) ≤ 0.0595` against `0.18721`.

Results, with the statements of `BSDLadder/Rank37Derivative.lean` under new names:

* `deriv_L_newform37_ne_zero_cert`: **`L′(f₃₇, 1) ≠ 0`**.
* `L_newform37_one_cert`: `L(f₃₇, 1) = 0` (root number `−1`, `DerivSeries.frickeCompletedL_one`).
* `analyticOrderAt_L_newform37_cert`, `analyticRank_newform37_cert`: **`L(f₃₇, s)` has a simple
  zero at `s = 1`; the analytic rank is `1`.**
* `deriv_L_newform37_eq_cert`: `L′(f₃₇, 1) = 2x Σ aₘ(37a1) J(m x)`.
-/

open UpperHalfPlane hiding I
open Real TauCeti ModularForm CongruenceSubgroup HeckeRing.GL2
open TauTrack.BSDLadder.Newform37
open TauTrack.BSDLadder.Rank37 (J)
open TauTrack.TwistFamily.DerivSeries

noncomputable section

namespace TauTrack.TwistFamily.Deriv37

/-! ### The Fricke relation and the coefficients -/

/-- **`f(−1/(37z)) = 37 z² f(z)`**: the Fricke sign of `newform37` is `+1`. -/
theorem newform37_frickeGL_smul (z : ℍ) :
    newform37.toCuspForm (frickeGL ℝ 37 • z) =
      ((37 : ℕ) : ℂ) * (z : ℂ) ^ 2 * newform37.toCuspForm z := by
  have h := coe_normalizedFrickeOperatorCusp (N := 37) 2 newform37.toCuspForm
  rw [newform37.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform37_χ,
    frickeSign_newform37, one_smul, atkinLehnerNormalizer_def, sub_self, zpow_zero,
    one_smul] at h
  have hz := congrFun h z
  have hdet : (0 : ℝ) < ((frickeGL ℝ 37).det : ℝ) := val_det_frickeGL_pos
  have hσ : UpperHalfPlane.σ (frickeGL ℝ 37) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ 37) z = ((37 : ℕ) : ℂ) * z := by
    simp [denom]
  have hz0 : (z : ℂ) ≠ 0 := ne_zero z
  rw [ModularForm.slash_apply, hσ, hden, val_det_frickeGL] at hz
  simp only [ContinuousAlgEquiv.refl_apply] at hz
  push_cast at hz
  rw [abs_of_nonneg (by positivity)] at hz
  field_simp at hz
  apply mul_right_cancel₀ (show ((37 : ℕ) : ℂ) ≠ 0 by norm_num)
  push_cast at hz ⊢
  linear_combination -hz

/-- `aₘ(37a1)`, as a real number. -/
def a37E (m : ℕ) : ℝ := (TauTrack.S51.E37Q.LFunction m : ℝ)

theorem coeff_newform37_eq (m : ℕ) :
    (qExpansion 1 newform37.toCuspForm).coeff m = (a37E m : ℂ) := by
  rw [← TauTrack.BSDLadder.EichlerShimura37.modularity_E37Q, a37E]
  push_cast
  rfl

theorem a37E_eq (m : ℕ) (hm : m ≤ 40) : a37E m = (coeffs37.getD m 0 : ℤ) := by
  have h := (TauTrack.BSDLadder.EichlerShimura37.modularity_E37Q m).trans
    (qExpansion_newform37_coeff_eq40 m (by omega))
  rw [a37E]
  exact_mod_cast h

/-! ### Enclosures of `x = 2π/√37`, `1/x`, `e^{−x}` -/

/-- `x = 2π/√37`. -/
noncomputable abbrev x37 : ℝ := xN 37

theorem x37_eq : x37 = 2 * π / Real.sqrt 37 := by
  rw [x37, xN]
  norm_num

theorem sqrt37_gt : (608276 / 100000 : ℝ) < Real.sqrt 37 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt37_lt : Real.sqrt 37 < 608277 / 100000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem x37_pos : 0 < x37 := xN_pos _

theorem x37_gt : (10329 / 10000 : ℝ) < x37 := by
  rw [x37_eq, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_gt_d6, sqrt37_lt]

theorem x37_lt : x37 < 1033 / 1000 := by
  rw [x37_eq, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_lt_d6, sqrt37_gt]

/-- Lower end of `1/x`. -/
def u37 : ℚ := 968 / 1000
/-- Upper end of `1/x`. -/
def u37' : ℚ := 9682 / 10000
/-- Lower end of `e^{−x}`. -/
def q37 : ℚ := 3559 / 10000
/-- Upper end of `e^{−x}`. -/
def q37' : ℚ := 356 / 1000

theorem inv_x37_ge : (u37 : ℝ) ≤ x37⁻¹ := by
  rw [le_inv_comm₀ (by norm_num [u37]) x37_pos]
  have := x37_lt
  norm_num [u37] at this ⊢
  linarith

theorem inv_x37_le : x37⁻¹ ≤ u37' := by
  rw [inv_le_comm₀ x37_pos (by norm_num [u37'])]
  have := x37_gt
  norm_num [u37'] at this ⊢
  linarith

theorem exp_neg_x37_ge : (q37 : ℝ) ≤ Real.exp (-x37) := by
  have h := Real.exp_bound (x := -(1033 / 2000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-(1033 / 2000 : ℝ)) * Real.exp (-(1033 / 2000 : ℝ)) ≤
      Real.exp (-x37) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by have := x37_lt; linarith)
  have h5 : (5966 / 10000 : ℝ) ≤ Real.exp (-(1033 / 2000 : ℝ)) := by linarith
  have h4 : ((q37 : ℚ) : ℝ) = 3559 / 10000 := by norm_num [q37]
  rw [h4]
  nlinarith

theorem exp_neg_x37_le : Real.exp (-x37) ≤ q37' := by
  have h := Real.exp_bound (x := -(10329 / 20000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-x37) ≤
      Real.exp (-(10329 / 20000 : ℝ)) * Real.exp (-(10329 / 20000 : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by have := x37_gt; linarith)
  have h5 : Real.exp (-(10329 / 20000 : ℝ)) ≤ 59664 / 100000 := by linarith
  have h6 := Real.exp_pos (-(10329 / 20000 : ℝ))
  have h4 : ((q37' : ℚ) : ℝ) = 356 / 1000 := by norm_num [q37']
  rw [h4]
  nlinarith

/-! ### Bounds for `J` and the certificate -/

/-- A lower bound for `log 2`. -/
def l2 : ℚ := 693147 / 1000000

theorem l2_le : (l2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num [l2] at this ⊢
  linarith

/-- The chord lower bound for `J(x)`, in exact arithmetic. -/
def ell37 : ℚ := l2 * ∑ k ∈ Finset.range 5, chordLow u37 u37' q37 q37' k

theorem chordLow37_nonneg : 0 ≤ ∑ k ∈ Finset.range 5, chordLow u37 u37' q37 q37' k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chordLow, u37, u37', q37, q37']
  norm_num

/-- **`J(x) ≥ 0.18721`** (`ell37 = 0.187211…`). -/
theorem J_x37_ge : (ell37 : ℝ) ≤ J x37 :=
  le_J_of_bounds x37_pos (by norm_num [u37]) inv_x37_ge inv_x37_le (by norm_num [q37])
    exp_neg_x37_ge exp_neg_x37_le l2_le chordLow37_nonneg

theorem A1_ge : Real.log ((1 : ℚ) : ℝ) - 1 + ((1 : ℚ) : ℝ)⁻¹ ≤ (0 : ℚ) := by
  norm_num

/-- The upper bound `U₂ ≥ J(2x)` (tangent of `log` at `1`). -/
def U37 : List ℚ :=
  [0, 0, q37' ^ 2 * (0 * u37' / ((2 : ℕ) : ℚ) + u37' ^ 2 / (1 * ((2 : ℕ) : ℚ) ^ 2))]

theorem J_mul_x37_le (m : ℕ) (h2 : 2 ≤ m) (hm : m ≤ 2) (_ : coeffs37.getD m 0 < 0) :
    J (m * x37) ≤ U37.getD m 0 := by
  interval_cases m
  exact J_mul_le_of_bounds x37_pos (by norm_num) inv_x37_le exp_neg_x37_le (by norm_num) A1_ge

/-- **The certificate**: tail `≤ 0.0656`, the term `m = 2` at most `0.0595`, against
`J(x) ≥ 0.18721`. -/
theorem cert37 : 1 * u37' ^ 2 * q37' ^ (2 + 1) / (1 - q37') -
    ∑ m ∈ Finset.Ico 2 (2 + 1), (min (coeffs37.getD m 0 : ℚ) 0) * U37.getD m 0 < ell37 := by
  simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
    coeffs37, U37, ell37, chordLow, u37, u37', q37, q37', l2]
  norm_num

/-! ### `L′(f₃₇, 1) ≠ 0`, the simple zero, and the analytic rank -/

/-- **`L′(f₃₇, 1) ≠ 0`** (the statement of `Rank37.deriv_L_newform37_ne_zero`). -/
theorem deriv_L_newform37_ne_zero_cert :
    deriv (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm) 1 ≠ 0 :=
  deriv_L_ne_zero_of_certificate newform37_frickeGL_smul (one_mem_strictPeriods_Gamma1_map 37)
    coeff_newform37_eq (abs_LFunction_le_sq TauTrack.S51.E37Q) 2 (by norm_num) coeffs37
    (fun m hm ↦ a37E_eq m (by omega)) (by decide) ell37 J_x37_ge U37 J_mul_x37_le u37' q37' 1
    inv_x37_le exp_neg_x37_le (by norm_num [q37']) (by norm_num) cert37

/-- **`L′(f₃₇, 1) = 2x Σ aₘ(37a1) J(m x)`**, `x = 2π/√37`. -/
theorem deriv_L_newform37_eq_cert :
    deriv (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm) 1 =
      ((2 * x37 * ∑' m : ℕ, a37E m * J (m * x37) : ℝ) : ℂ) :=
  deriv_L_eq_series newform37_frickeGL_smul (one_mem_strictPeriods_Gamma1_map 37)
    coeff_newform37_eq (abs_LFunction_le_sq TauTrack.S51.E37Q)

/-- `L(f₃₇, 1) = 0`: the root number is `−1`. -/
theorem L_newform37_one_cert :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm 1 = 0 := by
  rw [TauTrack.BSDLadder.Rank389.L_eq_mul_levelFactor _ (lvl 37) _ one_ne_zero,
    frickeCompletedL_one newform37_frickeGL_smul, zero_mul]

/-- **`L(f₃₇, s)` has a simple zero at `s = 1`** (the statement of
`Rank37.analyticOrderAt_L_newform37`). -/
theorem analyticOrderAt_L_newform37_cert :
    analyticOrderAt (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm) 1 = 1 := by
  have hA := (CuspForm.differentiable_L (by norm_num : (0 : ℤ) < 2)
    newform37.toCuspForm).analyticAt (1 : ℂ)
  have h := hA.analyticOrderAt_deriv_add_one
  simp only [L_newform37_one_cert, sub_zero] at h
  rw [← h, hA.deriv.analyticOrderAt_eq_zero.2 deriv_L_newform37_ne_zero_cert, zero_add]

/-- **The analytic rank of `newform37` is one** (the statement of
`Rank37.analyticRank_newform37`). -/
theorem analyticRank_newform37_cert :
    newform37.analyticRank (by norm_num : (0 : ℤ) < 2) = 1 := by
  rw [Newform.analyticRank_def, analyticOrderNatAt,
    show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num, analyticOrderAt_L_newform37_cert]
  rfl

end TauTrack.TwistFamily.Deriv37
