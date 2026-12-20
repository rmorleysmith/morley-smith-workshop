module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The integrals `J(y) = ∫₁^∞ log t · e^{−yt} dt` and two-sided bounds

The derivative at the centre of an `L`-function of root number `−1` is a rapidly convergent series
`Λ′(1) = 2 Σ aₙ J(n x)` (`Rank37Derivative.lean`), with `x = 2π/√N` and

`J(y) = ∫₁^∞ log t · e^{−yt} dt = E₁(y)/y`

(the exponential integral `E₁`, after an integration by parts; Cremona, *Algorithms for modular
elliptic curves*, §2.13, writes the series as `2 Σ (aₙ/n) E₁(2πn/√N)`). Lean needs only two crude
bounds, proved here by comparing integrands and the fundamental theorem of calculus on `[1, ∞)`:

* `J_le`: `J(y) ≤ e^{−y}/y²`, from `log t ≤ t − 1` and `∫₁^∞ (t − 1) e^{−yt} dt = e^{−y}/y²`
  (`integral_sub_one_mul_exp`).
* `le_J`: `e^{−y}/(y(y + 1)) ≤ J(y)`, from the antiderivative
  `G(t) = −e^{−yt} (log t / y + 1/(y(yt + 1)))`, whose derivative is
  `e^{−yt} (log t − 1/(yt(yt + 1)²)) ≤ e^{−yt} log t` (`hasDerivAt_lowerPrimitive`). These are the
  first convergents of the continued fraction of `E₁`.
* `integrableOn_log_mul_exp`, `J_nonneg`: the integrand is integrable and nonnegative on `(1, ∞)`.
* `one_le_xi`, `xi_le`: `1 ≤ 2π/√37 ≤ 1.04`.

Lane D of the 8 Dec 2026 push.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace TauTrack.BSDLadder.Rank37

/-- `J(y) = ∫₁^∞ log t · e^{−yt} dt`. -/
def J (y : ℝ) : ℝ := ∫ t in Ioi 1, log t * exp (-y * t)

/-! ### The comparison integral `∫₁^∞ (t − 1) e^{−yt} dt` -/

theorem hasDerivAt_exp_neg_mul (y t : ℝ) :
    HasDerivAt (fun t ↦ exp (-y * t)) (exp (-y * t) * (-y)) t := by
  have h := (hasDerivAt_id t).const_mul (-y)
  simp only [id, mul_one] at h
  exact (Real.hasDerivAt_exp _).comp t h

/-- The primitive of `(t − 1) e^{−yt}`. -/
def upperPrimitive (y t : ℝ) : ℝ := -exp (-y * t) * ((t - 1) / y + 1 / y ^ 2)

theorem hasDerivAt_upperPrimitive {y : ℝ} (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (upperPrimitive y) ((t - 1) * exp (-y * t)) t := by
  have h2 : HasDerivAt (fun t ↦ (t - 1) / y + 1 / y ^ 2) (1 / y) t :=
    (((hasDerivAt_id' t).sub_const 1).div_const y).add_const (1 / y ^ 2)
  have h := (hasDerivAt_exp_neg_mul y t).neg.mul h2
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · simp only [Pi.neg_apply]
    field_simp
    ring
  · simp [upperPrimitive]

theorem tendsto_mul_exp_neg_mul {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t ↦ (y * t) * exp (-y * t)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hy)
  refine h.congr fun t ↦ ?_
  simp [neg_mul]

theorem tendsto_exp_neg_mul {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t ↦ exp (-y * t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hy))

theorem tendsto_upperPrimitive {y : ℝ} (hy : 0 < y) :
    Tendsto (upperPrimitive y) atTop (𝓝 0) := by
  have h := (((tendsto_mul_exp_neg_mul hy).div_const (y ^ 2)).add
    ((tendsto_exp_neg_mul hy).mul_const (1 / y ^ 2 - 1 / y))).neg
  simp only [zero_div, zero_mul, add_zero, neg_zero] at h
  refine h.congr fun t ↦ ?_
  rw [upperPrimitive]
  field_simp
  ring

theorem sub_one_mul_exp_nonneg (y : ℝ) {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) :
    0 ≤ (t - 1) * exp (-y * t) :=
  mul_nonneg (by linarith [ht.out]) (exp_pos _).le

theorem integrableOn_sub_one_mul_exp {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t ↦ (t - 1) * exp (-y * t)) (Ioi 1) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_upperPrimitive hy.ne' 1).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_upperPrimitive hy.ne' t) (fun _ ht ↦ sub_one_mul_exp_nonneg y ht)
    (tendsto_upperPrimitive hy)

/-- **`∫₁^∞ (t − 1) e^{−yt} dt = e^{−y}/y²`.** -/
theorem integral_sub_one_mul_exp {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi 1, (t - 1) * exp (-y * t) = exp (-y) / y ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_upperPrimitive hy.ne' 1).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_upperPrimitive hy.ne' t) (fun _ ht ↦ sub_one_mul_exp_nonneg y ht)
    (tendsto_upperPrimitive hy), upperPrimitive]
  simp only [sub_self, zero_div, zero_add, mul_one]
  ring

/-! ### Integrability and the upper bound -/

theorem continuousOn_log_mul_exp (y : ℝ) :
    ContinuousOn (fun t ↦ log t * exp (-y * t)) (Ioi 1) := by
  refine ContinuousOn.mul ?_ (by fun_prop)
  exact continuousOn_log.mono fun t ht ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    exact (zero_lt_one.trans ht.out).ne'

theorem log_mul_exp_le {y t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) :
    log t * exp (-y * t) ≤ (t - 1) * exp (-y * t) :=
  mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (zero_lt_one.trans ht.out)) (exp_pos _).le

theorem log_mul_exp_nonneg (y : ℝ) {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) :
    0 ≤ log t * exp (-y * t) :=
  mul_nonneg (log_nonneg ht.out.le) (exp_pos _).le

theorem integrableOn_log_mul_exp {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t ↦ log t * exp (-y * t)) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_sub_one_mul_exp hy)
    ((continuousOn_log_mul_exp y).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (log_mul_exp_nonneg y ht)]
  exact log_mul_exp_le ht

theorem J_nonneg (y : ℝ) : 0 ≤ J y :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ log_mul_exp_nonneg y ht

/-- **`J(y) ≤ e^{−y}/y²`.** -/
theorem J_le {y : ℝ} (hy : 0 < y) : J y ≤ exp (-y) / y ^ 2 := by
  rw [J, ← integral_sub_one_mul_exp hy]
  exact setIntegral_mono_on (integrableOn_log_mul_exp hy) (integrableOn_sub_one_mul_exp hy)
    measurableSet_Ioi fun t ht ↦ log_mul_exp_le ht

/-! ### The lower bound -/

/-- The primitive `G(t) = −e^{−yt} (log t / y + 1/(y(yt + 1)))`. -/
def lowerPrimitive (y t : ℝ) : ℝ := -exp (-y * t) * (log t / y + (y * (y * t + 1))⁻¹)

/-- Its derivative `e^{−yt} (log t − 1/(yt(yt + 1)²))`. -/
def lowerDeriv (y t : ℝ) : ℝ :=
  log t * exp (-y * t) - exp (-y * t) / (y * t * (y * t + 1) ^ 2)

theorem hasDerivAt_lowerPrimitive {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lowerPrimitive y) (lowerDeriv y t) t := by
  have hyt : 0 < y * t + 1 := by positivity
  have h1 : HasDerivAt (fun t ↦ log t / y) (t⁻¹ / y) t := (hasDerivAt_log ht.ne').div_const y
  have hc : HasDerivAt (fun s ↦ y * (y * s + 1)) (y * y) t :=
    ((((hasDerivAt_id' t).const_mul y).add_const 1).const_mul y).congr_deriv (by ring)
  have h2 := hc.inv (by positivity)
  have h := (hasDerivAt_exp_neg_mul y t).neg.mul (h1.add h2)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · have hy0 := hy.ne'
    have ht0 := ht.ne'
    have hyt0 := hyt.ne'
    simp only [Pi.neg_apply, Pi.add_apply, Pi.inv_apply, lowerDeriv]
    field_simp
    ring
  · simp [lowerPrimitive]

theorem tendsto_lowerPrimitive {y : ℝ} (hy : 0 < y) :
    Tendsto (lowerPrimitive y) atTop (𝓝 0) := by
  -- `0 ≤ e^{−yt} log t ≤ (yt e^{−yt})/y` and `0 ≤ e^{−yt}/(y(yt + 1)) ≤ e^{−yt}/y` for `t ≥ 1`
  have hA : Tendsto (fun t ↦ exp (-y * t) * (log t / y)) atTop (𝓝 0) := by
    have hup := (tendsto_mul_exp_neg_mul hy).div_const (y ^ 2)
    rw [zero_div] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      exact mul_nonneg (exp_pos _).le (div_nonneg (log_nonneg ht) hy.le)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have hl : log t ≤ t := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      rw [show y * t * exp (-y * t) / y ^ 2 = exp (-y * t) * (t / y) by field_simp]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl hy.le) (exp_pos _).le
  have hB : Tendsto (fun t ↦ exp (-y * t) * (y * (y * t + 1))⁻¹) atTop (𝓝 0) := by
    have hup := (tendsto_exp_neg_mul hy).div_const y
    rw [zero_div] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have : 0 < y * (y * t + 1) := by positivity
      positivity
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have h0 : 0 ≤ y * y * t := by positivity
      have h1 : y ≤ y * (y * t + 1) := by linarith
      rw [div_eq_mul_inv (exp (-y * t)) y]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hy h1) (exp_pos _).le
  have h := (hA.add hB).neg
  simp only [add_zero, neg_zero] at h
  refine h.congr fun t ↦ ?_
  rw [lowerPrimitive]
  ring

/-- The correction term `e^{−yt}/(yt(yt + 1)²)` of `lowerDeriv`. -/
def lowerCorr (y t : ℝ) : ℝ := exp (-y * t) / (y * t * (y * t + 1) ^ 2)

theorem integrableOn_lowerCorr {y : ℝ} (hy : 0 < y) : IntegrableOn (lowerCorr y) (Ioi 1) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 1 hy).div_const y) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hn : Continuous fun t ↦ exp (-y * t) := by fun_prop
    have hd : Continuous fun t : ℝ ↦ y * t * (y * t + 1) ^ 2 := by fun_prop
    refine hn.continuousOn.div hd.continuousOn fun t ht ↦ ?_
    have : 0 < t := zero_lt_one.trans ht.out
    positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    have ht1 : 1 < t := ht.out
    have hpos : 0 < y * t * (y * t + 1) ^ 2 := by positivity
    rw [lowerCorr, Real.norm_of_nonneg (div_nonneg (exp_pos _).le hpos.le)]
    refine div_le_div_of_nonneg_left (exp_pos _).le hy ?_
    have h1 : y ≤ y * t := by nlinarith
    have h2 : 1 ≤ (y * t + 1) ^ 2 := by nlinarith
    nlinarith

theorem integrableOn_lowerDeriv {y : ℝ} (hy : 0 < y) : IntegrableOn (lowerDeriv y) (Ioi 1) := by
  have e : lowerDeriv y = (fun t ↦ log t * exp (-y * t)) - lowerCorr y := rfl
  rw [e]
  exact (integrableOn_log_mul_exp hy).sub (integrableOn_lowerCorr hy)

theorem lowerDeriv_le {y t : ℝ} (hy : 0 < y) (ht : t ∈ Ioi (1 : ℝ)) :
    lowerDeriv y t ≤ log t * exp (-y * t) := by
  have : 0 < t := zero_lt_one.trans ht.out
  have hpos : 0 < y * t * (y * t + 1) ^ 2 := by positivity
  rw [lowerDeriv]
  linarith [div_nonneg (exp_pos (-y * t)).le hpos.le]

/-- **`e^{−y}/(y(y + 1)) ≤ J(y)`.** -/
theorem le_J {y : ℝ} (hy : 0 < y) : exp (-y) / (y * (y + 1)) ≤ J y := by
  have hint : ∫ t in Ioi 1, lowerDeriv y t = exp (-y) / (y * (y + 1)) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto
      (hasDerivAt_lowerPrimitive hy one_pos).continuousAt.continuousWithinAt
      (fun t ht ↦ hasDerivAt_lowerPrimitive hy (zero_lt_one.trans ht.out))
      (integrableOn_lowerDeriv hy) (tendsto_lowerPrimitive hy), lowerPrimitive]
    simp only [log_one, zero_div, zero_add, mul_one]
    ring
  rw [← hint, J]
  exact setIntegral_mono_on (integrableOn_lowerDeriv hy) (integrableOn_log_mul_exp hy)
    measurableSet_Ioi fun t ht ↦ lowerDeriv_le hy ht

/-! ### The constant `x = 2π/√37` -/

/-- `x = 2π/√37`, the decay rate of `f(it/√37)`. -/
def xi : ℝ := 2 * π / sqrt 37

theorem sqrt37_bounds : 6.08 < sqrt 37 ∧ sqrt 37 < 6.09 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem xi_pos : 0 < xi := by
  rw [xi]
  have := sqrt37_bounds.1
  positivity

/-- `1 ≤ 2π/√37`. -/
theorem one_le_xi : 1 ≤ xi := by
  rw [xi, le_div_iff₀ (by linarith [sqrt37_bounds.1])]
  linarith [sqrt37_bounds.2, pi_gt_d2]

/-- `2π/√37 ≤ 1.04`. -/
theorem xi_le : xi ≤ 1.04 := by
  rw [xi, div_le_iff₀ (by linarith [sqrt37_bounds.1])]
  linarith [sqrt37_bounds.1, pi_lt_d4]

end TauTrack.BSDLadder.Rank37
