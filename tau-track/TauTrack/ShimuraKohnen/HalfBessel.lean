module

public import TauTrack.Zeros.BesselK
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The `v`-integral of the `D = −4` lift: `K_{m+1/2}` and the one-sign observation (CS-4, step 5)

After the `u`-integral, the `(n, j)`-term of the unfolded lift (`LiftDominate.shkLift_eq_strip'`)
needs, at the generating level in `s`, the integral
`∫₀^∞ v^{λ−3/2} e^{−4πj²v} e^{−π(yn/2 + is/(πy))²/v} e^{4ijs/y} dv`. With `w = yn/2 + is/(πy)`,
completing the square turns the integrand into `e^{−4πjw₀}` times `v^{λ−3/2} e^{−π(w − 2jv)²/v}`,
whose integral is `Ψ_{λ−1/2}(j, w)` below, and `∂_s^λ = (i/(πy))^λ ∂_w^λ`.

**`J_ν`.** `jInt` (`J_ν(a, b) = ∫₀^∞ v^{ν−1} e^{−av − b/v} dv`), `exp_neg_div_le`,
`integrableOn_jInt` (every real `ν`), `tendsto_rpow_mul_exp_zero`, `tendsto_rpow_mul_exp_atTop`,
**`jInt_rec`**: `a J_{ν+1} = ν J_ν + b J_{ν−1}` (integration by parts; the recurrence
`K_{ν+1} − K_{ν−1} = (2ν/x) K_ν` in integral form), `jInt_eq_mellin`, `half_const`,
`neg_half_const`, **`jInt_half`**, **`jInt_neg_half`**: `J_{±1/2}(a, b) = √(π/a), √(π/b)` times
`e^{−2√(ab)}` (from `Zeros/BesselK`: `mellin_exp_neg_add_div`, `besselK_one_half`, `besselK_neg`).

**`Ψ`.** `psiInt` (`Ψ_ν(c, w) = ∫₀^∞ v^{ν−1} e^{−π(w − 2cv)²/v} dv`), `psiInt_eq_jInt`
(`Ψ_ν(c, w) = e^{4πcw} J_ν(4πc², πw²)`), **`psiInt_neg`** (`Ψ_ν(−c, w) = e^{−8πcw} Ψ_ν(c, w)`),
`psiInt_rec`, `psiInt_half` (`Ψ_{1/2} = 1/(2c)`), `psiInt_neg_half` (`Ψ_{−1/2} = 1/w`); the reverse
Bessel polynomials `besselTheta` (`θ₀ = 1`, `θ₁ = X + 1`, `θ_{m+2} = (2m + 3)θ_{m+1} + X²θ_m`),
`natDegree_besselTheta_le`, and **`psiInt_closed`**: `Ψ_{m+1/2}(c, w) = θ_m(4πcw)/(2c (8πc²)^m)`
for `c, w > 0`, i.e. `K_{m+1/2}(x) = √(π/(2x)) e^{−x} θ_m(x)/x^m` in integral form.

**Derivatives.** `iteratedDeriv_eval_mul`, the operator `lOp` (`L = d/dX − 2`), `lOp_add`,
`lOp_C_mul`, `lOp_iterate_C_mul`, `lOp_iterate_add`, `lOp_X_mul`, `lOp_iterate_X_mul`,
`lOp_iterate_X_sq_mul`, `X_mul_derivative_X_pow`, `X_sq_mul_derivative_derivative_X_pow`,
`lOp_C_mul_X_pow_succ`, `X_mul_lOp_C_mul_X_pow`, `X_sq_mul_lOp_lOp_C_mul_X_pow`,
**`lOp_iterate_besselTheta`**: `L^{m+1} θ_m = (−2)^{m+1} Xᵐ`, i.e.
`(d/dX)^{m+1} (e^{−2X} θ_m(X)) = (−2)^{m+1} Xᵐ e^{−2X}`; `iteratedDeriv_exp_eval_mul`.

**The one-sign observation** (`λ = m + 1`):
* **`iteratedDeriv_psiInt_pos`**: for `c > 0`, `(d/dw)^λ Ψ_{λ−1/2}(c, w) = 0` (a polynomial of
  degree `λ − 1` in `w`): the `j > 0` terms do not reach `s^λ`;
* **`iteratedDeriv_psiInt_neg`**: for `c > 0`,
  `(d/dw)^λ Ψ_{λ−1/2}(−c, w) = 2π (−2)^λ (2πw)^{λ−1} e^{−8πcw}`: for `j = −c < 0`, `w₀ = yn/2`,
  together with `e^{−4πjw₀}` this is `2π (−2)^λ (πyn)^{λ−1} e^{−2π|j|ny}`, free of `|j|`.

Numerical check of the closed form, the recurrence and the exchanged `v`-integral:
`scripts/numerics/shk_vintegral.py`.

No named inputs. No novelty is claimed.

## Construction sheet: what is still missing in CS-4

5′. **Differentiation under the `v`-integral.** The smallest missing statement: for `λ ≥ 1`,
   `j ≠ 0` and `w₀ > 0`,
   `∫₀^∞ v^{λ−3/2} ∂_w^λ e^{−π(w − 2jv)²/v}|_{w₀} dv = (d/dw)^λ Ψ_{λ−1/2}(j, w)|_{w₀}`.
   It is true (the integrand is entire in `w` and dominated on `|w − w₀| < w₀/4` by
   `C v^{λ−3/2} e^{−πw₀²/(4v) − 4πj²v}`, by Cauchy's estimate on circles of radius `w₀/8`);
   numerical witness: part (d) of `shk_vintegral.py`. Proof route: `λ` applications of
   `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with complex `w`, measurability in `v` as in
   `LiftDominate.continuous_twKerTerm_zero_n`, then complex derivatives at the real point `w₀` equal
   the real derivatives of the restriction (`HasDerivAt.comp_ofReal`), and the chain rule
   `∂_s^λ f(w₀ + is/(πy))|₀ = (i/(πy))^λ f^{(λ)}(w₀)`.
4. **The `u`-integral.** `∫₀¹ G_z(u + iv) du = v^{λ+1/2} Σ_{n ≥ 1} Σ_{j ≠ 0} (−2iχ₋₄(n)) e(−jxn)
   c(4j²) e^{−4πjw₀} (−i/(πy))^λ ∂_w^λ e^{−π(w − 2jv)²/v}|_{w₀}`: exchange `Σ_n` with `∫₀¹`
   (majorant `norm_termDensity_zero_n_le` with `exists_norm_hMu0_le`, uniform in `u`), the
   termwise `j`-expansion of `twKerTerm` (`hasSum_iteratedDeriv_of_bound` with
   `twTerm_zero_n_tsum`), `h₀ = Σ_m c(4m) e(mτ)`, and `∫₀¹ e((m − j²)u) du = δ_{m,j²}`.
5. With 5′ and the exchange of `Σ_{n,j}` with `∫₀^∞ dv/v²`: only `j < 0` survives, and
   `Φ(z) = C_λ Σ_{n, J ≥ 1} χ₋₄(n) n^{λ−1} c(4J²) e(Jnz)` with `C_λ = −4i(2i)^λ` (by hand).
6. **The match.** `Σ_{n | N} χ₋₄(n) n^{λ−1} c(4N²/n²) = shimuraLift (λ + 1) c 4 N`
   (`twistAF` at `t = 4` is `χ₋₄(n) n^{k−2}`, and `4` is plus-fundamental); then `MDifferentiable`
   and the cusp condition from the `q`-expansion (template `CuspForm.discriminant`), and
   `shimuraLift_eq` for a Hecke eigenform.

Classical: Watson, *A Treatise on the Theory of Bessel Functions* (2nd ed. 1944), §3.71 (the
recurrences and `K_{n+1/2}` in closed form) `[memory]`; Krall and Frink, *Trans. AMS* 65 (1949)
and Grosswald, *Bessel Polynomials*, LNM 698 (1978) for the reverse Bessel polynomials `θ_n`
`[memory]`; Shintani, *Nagoya Math. J.* 58 (1975) and Niwa, *Nagoya Math. J.* 56 (1975) for this
`v`-integral in the theta lift `[memory]`.
-/

@[expose] public section

open Real Set Filter MeasureTheory Polynomial
open scoped Topology

namespace TauTrack.ShimuraKohnen

/-! ## The integrals `J_ν(a, b) = ∫₀^∞ v^{ν−1} e^{−av − b/v} dv` -/

/-- `J_ν(a, b) = ∫₀^∞ v^{ν−1} e^{−av − b/v} dv`. -/
noncomputable def jInt (ν a b : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (ν - 1) * Real.exp (-a * v - b / v)

/-- `e^{−b/v} ≤ (N!/bᴺ) vᴺ`. -/
theorem exp_neg_div_le {b v : ℝ} (hb : 0 < b) (hv : 0 < v) (N : ℕ) :
    Real.exp (-(b / v)) ≤ N.factorial / b ^ N * v ^ N := by
  have h := Real.pow_div_factorial_le_exp (x := b / v) (by positivity) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hE : 0 < Real.exp (b / v) := Real.exp_pos _
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hE]
  rw [div_le_iff₀ hf, div_pow] at h
  have hbN : 0 < b ^ N := pow_pos hb N
  have hvN : 0 < v ^ N := pow_pos hv N
  have e : N.factorial / b ^ N * v ^ N * Real.exp (b / v) =
      (N.factorial * Real.exp (b / v)) * (v ^ N / b ^ N) := by ring
  rw [e]
  have h2 : b ^ N / v ^ N * (v ^ N / b ^ N) = 1 := by field_simp
  calc (1 : ℝ) = b ^ N / v ^ N * (v ^ N / b ^ N) := h2.symm
    _ ≤ Real.exp (b / v) * N.factorial * (v ^ N / b ^ N) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = (N.factorial * Real.exp (b / v)) * (v ^ N / b ^ N) := by ring

/-- The integrand of `J_ν(a, b)` is integrable on `(0, ∞)` for `a, b > 0` and every real `ν`
(dominate `e^{−b/v}` by `N! (v/b)ᴺ`, then Euler's integral). -/
theorem integrableOn_jInt (ν : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun v ↦ v ^ (ν - 1) * Real.exp (-a * v - b / v)) (Ioi 0) := by
  set N : ℕ := ⌈-ν⌉₊ + 1 with hN
  have hνN : -1 < ν - 1 + N := by
    have := Nat.le_ceil (-ν)
    push_cast [hN]
    linarith
  have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ν - 1 + N) (b := a) hνN
    one_pos ha
  refine (hg.const_mul (N.factorial / b ^ N)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro v hv
    have hv0 : v ≠ 0 := (mem_Ioi.mp hv).ne'
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun v : ℝ ↦ v ^ (ν - 1)) v :=
      Real.continuousAt_rpow_const _ _ (Or.inl hv0)
    have h2 : ContinuousAt (fun v : ℝ ↦ Real.exp (-a * v - b / v)) v := by
      refine Real.continuous_exp.continuousAt.comp ?_
      exact (continuousAt_const.mul continuousAt_id).sub
        (continuousAt_const.div continuousAt_id hv0)
    exact h1.mul h2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv ↦ ?_)
    have hv' : 0 < v := hv
    have hpos : 0 ≤ v ^ (ν - 1) * Real.exp (-a * v - b / v) :=
      mul_nonneg (Real.rpow_nonneg hv'.le _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hpos]
    have he : Real.exp (-a * v - b / v) = Real.exp (-a * v ^ (1 : ℝ)) * Real.exp (-(b / v)) := by
      rw [Real.rpow_one, ← Real.exp_add]; ring_nf
    rw [he, Real.rpow_add_natCast hv'.ne']
    have hb' := exp_neg_div_le hb hv' N
    have h0 : 0 ≤ v ^ (ν - 1) * Real.exp (-a * v ^ (1 : ℝ)) := by positivity
    calc v ^ (ν - 1) * (Real.exp (-a * v ^ (1 : ℝ)) * Real.exp (-(b / v)))
        = v ^ (ν - 1) * Real.exp (-a * v ^ (1 : ℝ)) * Real.exp (-(b / v)) := by ring
      _ ≤ v ^ (ν - 1) * Real.exp (-a * v ^ (1 : ℝ)) * (N.factorial / b ^ N * v ^ N) :=
          mul_le_mul_of_nonneg_left hb' h0
      _ = N.factorial / b ^ N * (v ^ (ν - 1) * v ^ N * Real.exp (-a * v ^ (1 : ℝ))) := by ring

/-- `vᶿ e^{−av − b/v} → 0` at `0⁺`. -/
theorem tendsto_rpow_mul_exp_zero (θ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun v : ℝ ↦ v ^ θ * Real.exp (-a * v - b / v)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-θ) b hb).comp tendsto_inv_nhdsGT_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hv) _) (Real.exp_pos _).le
  · filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : 0 < v := hv
    simp only [Function.comp_apply]
    rw [Real.inv_rpow hv'.le, Real.rpow_neg hv'.le, inv_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hv'.le _)
    rw [Real.exp_le_exp]
    have : 0 ≤ a * v := by positivity
    have e : -b * v⁻¹ = -(b / v) := by ring
    rw [e]
    linarith

/-- `vᶿ e^{−av − b/v} → 0` at `∞`. -/
theorem tendsto_rpow_mul_exp_atTop (θ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun v : ℝ ↦ v ^ θ * Real.exp (-a * v - b / v)) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero θ a ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with v hv
    exact mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop 0] with v hv
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hv.le _)
    rw [Real.exp_le_exp]
    have : 0 ≤ b / v := by positivity
    linarith

/-- **The three-term recurrence** (integration by parts against `d/dv (v^ν e^{−av − b/v})`):
`a J_{ν+1} = ν J_ν + b J_{ν−1}`. -/
theorem jInt_rec (ν : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * jInt (ν + 1) a b = ν * jInt ν a b + b * jInt (ν - 1) a b := by
  set E : ℝ → ℝ := fun v ↦ Real.exp (-a * v - b / v) with hE
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun v : ℝ ↦ v ^ ν) (ν * x ^ (ν - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt E (E x * (-a + b * (x ^ 2)⁻¹)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have h1 : HasDerivAt (fun v : ℝ ↦ -a * v - b * v⁻¹) (-a * 1 - b * (-(x ^ 2)⁻¹)) x :=
      ((hasDerivAt_id x).const_mul (-a)).sub ((hasDerivAt_inv hx0).const_mul b)
    have h2 := h1.exp
    have e : E = fun v ↦ Real.exp (-a * v - b * v⁻¹) := by
      funext v; simp only [hE, div_eq_mul_inv]
    rw [e]
    convert h2 using 1
    beta_reduce
    ring
  have hI : ∀ θ : ℝ, IntegrableOn (fun v ↦ v ^ (θ - 1) * E v) (Ioi 0) :=
    fun θ ↦ integrableOn_jInt θ ha hb
  have huv' : IntegrableOn ((fun v : ℝ ↦ v ^ ν) * fun x ↦ E x * (-a + b * (x ^ 2)⁻¹)) (Ioi 0) := by
    have h := ((hI (ν + 1)).const_mul (-a)).add ((hI (ν - 1)).const_mul b)
    refine IntegrableOn.congr_fun h (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [show ν + 1 - 1 = ν by ring, show ν - 1 - 1 = ν - 2 by ring,
      Real.rpow_sub hx0, Real.rpow_two]
    field_simp
  have hu'v : IntegrableOn ((fun x : ℝ ↦ ν * x ^ (ν - 1)) * E) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((hI ν).const_mul ν) (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have h0 : Tendsto ((fun v : ℝ ↦ v ^ ν) * E) (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_mul_exp_zero ν ha hb
  have hinf : Tendsto ((fun v : ℝ ↦ v ^ ν) * E) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_atTop ν ha hb
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h0 hinf
  simp only [sub_self, zero_sub] at key
  -- unfold both sides into `J`'s
  have hL : ∫ x in Ioi (0 : ℝ), x ^ ν * (E x * (-a + b * (x ^ 2)⁻¹)) =
      -a * jInt (ν + 1) a b + b * jInt (ν - 1) a b := by
    unfold jInt
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hI (ν + 1)).const_mul (-a)) ((hI (ν - 1)).const_mul b)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    simp only [hE]
    rw [show ν + 1 - 1 = ν by ring, show ν - 1 - 1 = ν - 2 by ring,
      Real.rpow_sub hx0, Real.rpow_two]
    field_simp
  have hR : ∫ x in Ioi (0 : ℝ), ν * x ^ (ν - 1) * E x = ν * jInt ν a b := by
    unfold jInt
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [hE]
    ring
  rw [hL, hR] at key
  linarith

/-! ## `J_{±1/2}` from `K_{1/2}` -/

/-- `J_ν(a, b)` is the Mellin transform of `e^{−at − b/t}` at `ν`. -/
theorem jInt_eq_mellin (ν a b : ℝ) :
    ((jInt ν a b : ℝ) : ℂ) = mellin (fun t : ℝ ↦ ((Real.exp (-a * t - b / t) : ℝ) : ℂ)) ν := by
  unfold jInt mellin
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := le_of_lt ht
  simp only [smul_eq_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0]
  push_cast
  rfl

/-- `2 (b/a)^{1/4} √(π/(4√(ab))) = √(π/a)`. -/
theorem half_const {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * Real.sqrt (b / a) ^ (1 / 2 : ℝ) * Real.sqrt (π / (2 * (2 * Real.sqrt (a * b)))) =
      Real.sqrt (π / a) := by
  rw [← Real.sqrt_eq_rpow]
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_pos.mpr hb
  have hab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
  have hba : Real.sqrt (b / a) = Real.sqrt b / Real.sqrt a := Real.sqrt_div hb.le a
  have haa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have e1 : Real.sqrt (Real.sqrt (b / a)) * Real.sqrt (Real.sqrt (b / a)) = Real.sqrt (b / a) :=
    Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have e2 : Real.sqrt (π / (2 * (2 * Real.sqrt (a * b)))) *
      Real.sqrt (π / (2 * (2 * Real.sqrt (a * b)))) = π / (2 * (2 * Real.sqrt (a * b))) :=
    Real.mul_self_sqrt (by positivity)
  have e3 : ∀ X Y : ℝ, (2 * X * Y) * (2 * X * Y) = 4 * (X * X) * (Y * Y) := fun X Y ↦ by ring
  rw [e3, e1, e2, hab, hba]
  set sa := Real.sqrt a
  rw [← haa]
  field_simp
  norm_num

/-- `2 (b/a)^{−1/4} √(π/(4√(ab))) = √(π/b)`. -/
theorem neg_half_const {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * Real.sqrt (b / a) ^ (-(1 / 2) : ℝ) * Real.sqrt (π / (2 * (2 * Real.sqrt (a * b)))) =
      Real.sqrt (π / b) := by
  rw [Real.rpow_neg (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow]
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_pos.mpr hb
  have hab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
  have hba : Real.sqrt (b / a) = Real.sqrt b / Real.sqrt a := Real.sqrt_div hb.le a
  have hbb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  have hq : 0 < Real.sqrt (Real.sqrt (b / a)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have e1 : (Real.sqrt (Real.sqrt (b / a)))⁻¹ * (Real.sqrt (Real.sqrt (b / a)))⁻¹ =
      (Real.sqrt (b / a))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have e2 : Real.sqrt (π / (2 * (2 * Real.sqrt (a * b)))) *
      Real.sqrt (π / (2 * (2 * Real.sqrt (a * b)))) = π / (2 * (2 * Real.sqrt (a * b))) :=
    Real.mul_self_sqrt (by positivity)
  have e3 : ∀ X Y : ℝ, (2 * X * Y) * (2 * X * Y) = 4 * (X * X) * (Y * Y) := fun X Y ↦ by ring
  rw [e3, e1, e2, hab, hba]
  set sb := Real.sqrt b
  rw [← hbb]
  field_simp
  norm_num

/-- **`J_{1/2}(a, b) = √(π/a) e^{−2√(ab)}`** (`K_{1/2}` in closed form). -/
theorem jInt_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    jInt (1 / 2) a b = Real.sqrt (π / a) * Real.exp (-(2 * Real.sqrt (a * b))) := by
  have h := TauTrack.mellin_exp_neg_add_div ha hb (1 / 2 : ℂ)
  rw [TauTrack.besselK_one_half (by positivity)] at h
  have hc : ((Real.sqrt (b / a) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (b / a) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Real.sqrt_nonneg _)]; push_cast; rfl
  have hj : ((jInt (1 / 2) a b : ℝ) : ℂ) =
      mellin (fun t : ℝ ↦ ((Real.exp (-a * t - b / t) : ℝ) : ℂ)) (1 / 2 : ℂ) := by
    rw [jInt_eq_mellin]; congr 1; push_cast; ring
  rw [hc, ← hj] at h
  have h' : jInt (1 / 2) a b = 2 * Real.sqrt (b / a) ^ (1 / 2 : ℝ) *
      (Real.sqrt (π / (2 * (2 * Real.sqrt (a * b)))) * Real.exp (-(2 * Real.sqrt (a * b)))) := by
    exact_mod_cast h
  rw [h', ← half_const ha hb]
  ring

/-- **`J_{−1/2}(a, b) = √(π/b) e^{−2√(ab)}`** (`K_{−1/2} = K_{1/2}`). -/
theorem jInt_neg_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    jInt (-(1 / 2)) a b = Real.sqrt (π / b) * Real.exp (-(2 * Real.sqrt (a * b))) := by
  have h := TauTrack.mellin_exp_neg_add_div ha hb (-(1 / 2) : ℂ)
  rw [TauTrack.besselK_neg, TauTrack.besselK_one_half (by positivity)] at h
  have hc : ((Real.sqrt (b / a) : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) =
      ((Real.sqrt (b / a) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Real.sqrt_nonneg _)]; push_cast; rfl
  have hj : ((jInt (-(1 / 2)) a b : ℝ) : ℂ) =
      mellin (fun t : ℝ ↦ ((Real.exp (-a * t - b / t) : ℝ) : ℂ)) (-(1 / 2) : ℂ) := by
    rw [jInt_eq_mellin]; congr 1; push_cast; ring
  rw [hc, ← hj] at h
  have h' : jInt (-(1 / 2)) a b = 2 * Real.sqrt (b / a) ^ (-(1 / 2) : ℝ) *
      (Real.sqrt (π / (2 * (2 * Real.sqrt (a * b)))) * Real.exp (-(2 * Real.sqrt (a * b)))) := by
    exact_mod_cast h
  rw [h', ← neg_half_const ha hb]
  ring

/-! ## The generating `v`-integral `Ψ_ν(c, w) = ∫₀^∞ v^{ν−1} e^{−π(w − 2cv)²/v} dv` -/

/-- `Ψ_ν(c, w) = ∫₀^∞ v^{ν−1} e^{−π(w − 2cv)²/v} dv`; at `ν = λ − ½` this is the `v`-integral of
the `(n, j)`-term of the unfolded lift at the generating level (`c = j`, `w = yn/2 + is/(πy)`). -/
noncomputable def psiInt (ν c w : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (ν - 1) * Real.exp (-(π * (w - 2 * c * v) ^ 2 / v))

/-- Completing the square: `Ψ_ν(c, w) = e^{4πcw} J_ν(4πc², πw²)`. -/
theorem psiInt_eq_jInt (ν c w : ℝ) :
    psiInt ν c w = Real.exp (4 * π * c * w) * jInt ν (4 * π * c ^ 2) (π * w ^ 2) := by
  unfold psiInt jInt
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv0 : v ≠ 0 := (mem_Ioi.mp hv).ne'
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **The other sign**: `Ψ_ν(−c, w) = e^{−8πcw} Ψ_ν(c, w)` (`(w + 2cv)² = (w − 2cv)² + 8cwv`). -/
theorem psiInt_neg (ν c w : ℝ) :
    psiInt ν (-c) w = Real.exp (-(8 * π * c * w)) * psiInt ν c w := by
  unfold psiInt
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv0 : v ≠ 0 := (mem_Ioi.mp hv).ne'
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The recurrence for `Ψ`: `4πc² Ψ_{ν+1} = ν Ψ_ν + πw² Ψ_{ν−1}`. -/
theorem psiInt_rec (ν : ℝ) {c w : ℝ} (hc : c ≠ 0) (hw : w ≠ 0) :
    4 * π * c ^ 2 * psiInt (ν + 1) c w = ν * psiInt ν c w + π * w ^ 2 * psiInt (ν - 1) c w := by
  have h := jInt_rec ν (a := 4 * π * c ^ 2) (b := π * w ^ 2) (by positivity) (by positivity)
  rw [psiInt_eq_jInt, psiInt_eq_jInt, psiInt_eq_jInt]
  have e : 4 * π * c ^ 2 * (Real.exp (4 * π * c * w) * jInt (ν + 1) (4 * π * c ^ 2) (π * w ^ 2)) =
      Real.exp (4 * π * c * w) * (4 * π * c ^ 2 * jInt (ν + 1) (4 * π * c ^ 2) (π * w ^ 2)) := by
    ring
  rw [e, h]
  ring

theorem sqrt_four_pi_sq {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    Real.sqrt (4 * π * c ^ 2 * (π * w ^ 2)) = 2 * π * c * w := by
  rw [show 4 * π * c ^ 2 * (π * w ^ 2) = (2 * π * c * w) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- `Ψ_{1/2}(c, w) = 1/(2c)` for `c, w > 0`. -/
theorem psiInt_half {c w : ℝ} (hc : 0 < c) (hw : 0 < w) : psiInt (1 / 2) c w = 1 / (2 * c) := by
  rw [psiInt_eq_jInt, jInt_half (by positivity) (by positivity), sqrt_four_pi_sq hc hw]
  have hs : Real.sqrt (π / (4 * π * c ^ 2)) = 1 / (2 * c) := by
    rw [show π / (4 * π * c ^ 2) = (1 / (2 * c)) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hs, mul_left_comm, ← Real.exp_add]
  rw [show 4 * π * c * w + -(2 * (2 * π * c * w)) = 0 by ring, Real.exp_zero, mul_one]

/-- `Ψ_{−1/2}(c, w) = 1/w` for `c, w > 0`. -/
theorem psiInt_neg_half {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    psiInt (-(1 / 2)) c w = 1 / w := by
  rw [psiInt_eq_jInt, jInt_neg_half (by positivity) (by positivity), sqrt_four_pi_sq hc hw]
  have hs : Real.sqrt (π / (π * w ^ 2)) = 1 / w := by
    rw [show π / (π * w ^ 2) = (1 / w) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [hs, mul_left_comm, ← Real.exp_add]
  rw [show 4 * π * c * w + -(2 * (2 * π * c * w)) = 0 by ring, Real.exp_zero, mul_one]

/-! ## Reverse Bessel polynomials and the closed form of `Ψ_{m+1/2}` -/

/-- **The reverse Bessel polynomials** `θ₀ = 1`, `θ₁ = X + 1`,
`θ_{m+2} = (2m + 3) θ_{m+1} + X² θ_m`; `θ_m(X) = Σ_q (m+q)!/(q!(m−q)!) X^{m−q}/2^q`. -/
noncomputable def besselTheta : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + 1
  | (m + 2) => C (2 * (m : ℝ) + 3) * besselTheta (m + 1) + X ^ 2 * besselTheta m

theorem besselTheta_add_two (m : ℕ) : besselTheta (m + 2) =
    C (2 * (m : ℝ) + 3) * besselTheta (m + 1) + X ^ 2 * besselTheta m := rfl

theorem natDegree_besselTheta_le (m : ℕ) : (besselTheta m).natDegree ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [besselTheta]
    | 1, _ =>
      show (X + 1 : ℝ[X]).natDegree ≤ 1
      exact (natDegree_add_le _ _).trans (by simp)
    | (m + 2), ih =>
      rw [besselTheta_add_two]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans ((ih (m + 1) (by omega)).trans (by omega))
      · refine natDegree_mul_le.trans ?_
        have := ih m (by omega)
        have h2 := natDegree_X_pow_le (R := ℝ) 2
        omega

/-- **`Ψ_{m+1/2}` in closed form**: `Ψ_{m+1/2}(c, w) = θ_m(4πcw) / (2c (8πc²)^m)` for `c, w > 0`
(the recurrence `psiInt_rec` from `Ψ_{1/2} = 1/(2c)` and `Ψ_{−1/2} = 1/w`). -/
theorem psiInt_closed {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (m : ℕ) :
    psiInt ((m : ℝ) + 1 / 2) c w =
      (besselTheta m).eval (4 * π * c * w) / (2 * c * (8 * π * c ^ 2) ^ m) := by
  have hpi := Real.pi_pos
  have key : ∀ m : ℕ, (psiInt ((m : ℝ) + 1 / 2) c w =
      (besselTheta m).eval (4 * π * c * w) / (2 * c * (8 * π * c ^ 2) ^ m)) ∧
      (psiInt (((m + 1 : ℕ) : ℝ) + 1 / 2) c w =
      (besselTheta (m + 1)).eval (4 * π * c * w) / (2 * c * (8 * π * c ^ 2) ^ (m + 1))) := by
    intro m
    induction m with
    | zero =>
      have h0 : psiInt ((0 : ℕ) + 1 / 2 : ℝ) c w = 1 / (2 * c) := by
        rw [Nat.cast_zero, zero_add]; exact psiInt_half hc hw
      refine ⟨by rw [h0]; simp [besselTheta], ?_⟩
      have h := psiInt_rec (1 / 2) hc.ne' hw.ne'
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring, psiInt_half hc hw,
        psiInt_neg_half hc hw] at h
      rw [show (((0 + 1 : ℕ) : ℝ) + 1 / 2) = 1 / 2 + 1 by push_cast; ring]
      simp only [besselTheta, eval_add, eval_X, eval_one]
      have hc2 : 0 < 4 * π * c ^ 2 := by positivity
      field_simp
      field_simp at h
      nlinarith [h]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h := psiInt_rec (((m + 1 : ℕ) : ℝ) + 1 / 2) hc.ne' hw.ne'
      rw [show (((m + 1 : ℕ) : ℝ) + 1 / 2 - 1) = (m : ℝ) + 1 / 2 by push_cast; ring, ih.1, ih.2]
        at h
      rw [show (((m + 1 + 1 : ℕ) : ℝ) + 1 / 2) = ((m + 1 : ℕ) : ℝ) + 1 / 2 + 1 by push_cast; ring]
      rw [besselTheta_add_two, eval_add, eval_mul, eval_mul, eval_C, eval_pow, eval_X]
      have hc2 : 0 < 4 * π * c ^ 2 := by positivity
      have hP : 0 < (8 * π * c ^ 2) ^ m := by positivity
      apply mul_left_cancel₀ hc2.ne'
      rw [h]
      push_cast
      field_simp
      ring
  exact (key m).1

/-! ## Derivatives: the one-sign observation -/

/-- `∂ʷ^k p(κw) = κ^k p^{(k)}(κw)`. -/
theorem iteratedDeriv_eval_mul (κ : ℝ) (k : ℕ) : ∀ p : ℝ[X],
    iteratedDeriv k (fun w ↦ p.eval (κ * w)) =
      fun w ↦ κ ^ k * (derivative^[k] p).eval (κ * w) := by
  induction k with
  | zero => intro p; simp
  | succ k ih =>
    intro p
    rw [iteratedDeriv_succ']
    have hd : deriv (fun w ↦ p.eval (κ * w)) = fun w ↦ (C κ * derivative p).eval (κ * w) := by
      funext w
      have h : HasDerivAt (fun w ↦ p.eval (κ * w)) ((C κ * derivative p).eval (κ * w)) w :=
        ((Polynomial.hasDerivAt p (κ * w)).comp w ((hasDerivAt_id w).const_mul κ)).congr_deriv
          (by simp only [eval_mul, eval_C]; ring)
      exact h.deriv
    rw [hd, ih (C κ * derivative p)]
    funext w
    rw [Polynomial.iterate_derivative_C_mul, eval_mul, eval_C, Function.iterate_succ_apply]
    ring

/-- The operator `L = d/dX − 2` on polynomials (`d/dX (e^{−2X} p) = e^{−2X} L p`). -/
noncomputable def lOp (p : ℝ[X]) : ℝ[X] := derivative p - C 2 * p

theorem lOp_add (p q : ℝ[X]) : lOp (p + q) = lOp p + lOp q := by
  unfold lOp; rw [derivative_add]; ring

theorem lOp_C_mul (a : ℝ) (p : ℝ[X]) : lOp (C a * p) = C a * lOp p := by
  unfold lOp; rw [derivative_C_mul]; ring

theorem lOp_iterate_C_mul (a : ℝ) (k : ℕ) (p : ℝ[X]) :
    lOp^[k] (C a * p) = C a * lOp^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, lOp_C_mul, ih]

theorem lOp_iterate_add (k : ℕ) (p q : ℝ[X]) : lOp^[k] (p + q) = lOp^[k] p + lOp^[k] q := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, lOp_add, ih]

theorem lOp_X_mul (p : ℝ[X]) : lOp (X * p) = X * lOp p + p := by
  unfold lOp; rw [derivative_mul, derivative_X]; ring

theorem lOp_iterate_X_mul (k : ℕ) (p : ℝ[X]) :
    lOp^[k + 1] (X * p) = X * lOp^[k + 1] p + C ((k : ℝ) + 1) * lOp^[k] p := by
  induction k generalizing p with
  | zero => simp [lOp_X_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lOp_add, lOp_X_mul, lOp_C_mul,
      ← Function.iterate_succ_apply' lOp (k + 1), ← Function.iterate_succ_apply' lOp k]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
    ring

theorem lOp_iterate_X_sq_mul (k : ℕ) (p : ℝ[X]) :
    lOp^[k + 2] (X ^ 2 * p) = X ^ 2 * lOp^[k + 2] p + C (2 * ((k : ℝ) + 2)) * X * lOp^[k + 1] p +
      C (((k : ℝ) + 2) * ((k : ℝ) + 1)) * lOp^[k] p := by
  rw [sq, mul_assoc, lOp_iterate_X_mul (k + 1), lOp_iterate_X_mul (k + 1), lOp_iterate_X_mul k]
  rw [show k + 1 + 1 = k + 2 from rfl]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast, map_mul, map_ofNat]
  ring

/-- `X · (Xᵐ)′ = m Xᵐ`. -/
theorem X_mul_derivative_X_pow (m : ℕ) : X * derivative (X ^ m : ℝ[X]) = C (m : ℝ) * X ^ m := by
  rcases m with _ | m
  · simp
  · rw [derivative_X_pow]
    push_cast
    rw [pow_succ]
    ring

/-- `X² · (Xᵐ)″ = m(m − 1) Xᵐ`. -/
theorem X_sq_mul_derivative_derivative_X_pow (m : ℕ) :
    X ^ 2 * derivative (derivative (X ^ m : ℝ[X])) = C ((m : ℝ) * ((m : ℝ) - 1)) * X ^ m := by
  rcases m with _ | m
  · simp
  · rw [derivative_X_pow, derivative_C_mul, sq, mul_assoc, ← mul_assoc X (C _), mul_comm X (C _),
      mul_assoc, X_mul_derivative_X_pow]
    push_cast
    rw [pow_succ]
    simp only [map_mul, map_sub, map_add, map_one, map_natCast]
    ring

/-- `L(a X^{n+1}) = a ((n + 1) − 2X) Xⁿ`. -/
theorem lOp_C_mul_X_pow_succ (a : ℝ) (n : ℕ) :
    lOp (C a * X ^ (n + 1)) = C a * (C ((n : ℝ) + 1) - 2 * X) * X ^ n := by
  unfold lOp
  rw [derivative_C_mul, derivative_X_pow]
  push_cast
  simp only [map_add, map_one, map_natCast, map_ofNat]
  ring

/-- `X · L(a Xⁿ) = a (n − 2X) Xⁿ`. -/
theorem X_mul_lOp_C_mul_X_pow (a : ℝ) (n : ℕ) :
    X * lOp (C a * X ^ n) = C a * (C (n : ℝ) - 2 * X) * X ^ n := by
  have e1 := X_mul_derivative_X_pow n
  unfold lOp
  rw [derivative_C_mul]
  simp only [map_ofNat]
  linear_combination (C a) * e1

/-- `X² · L²(a Xⁿ) = a (n(n − 1) − 4nX + 4X²) Xⁿ`. -/
theorem X_sq_mul_lOp_lOp_C_mul_X_pow (a : ℝ) (n : ℕ) :
    X ^ 2 * lOp (lOp (C a * X ^ n)) =
      C a * (C ((n : ℝ) * ((n : ℝ) - 1)) - 4 * C (n : ℝ) * X + 4 * X ^ 2) * X ^ n := by
  have e1 := X_mul_derivative_X_pow n
  have e2 := X_sq_mul_derivative_derivative_X_pow n
  unfold lOp
  simp only [derivative_sub, derivative_C_mul]
  simp only [map_ofNat]
  linear_combination (C a) * e2 - 4 * C a * X * e1

/-- **The Bessel identity** `L^{m+1} θ_m = (−2)^{m+1} Xᵐ`, i.e.
`(d/dX)^{m+1} (e^{−2X} θ_m(X)) = (−2)^{m+1} Xᵐ e^{−2X}`. -/
theorem lOp_iterate_besselTheta (m : ℕ) :
    lOp^[m + 1] (besselTheta m) = C ((-2 : ℝ) ^ (m + 1)) * X ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [besselTheta, lOp]
    | 1, _ =>
      simp only [besselTheta, Function.iterate_succ_apply', Function.iterate_zero, id, lOp,
        derivative_add, derivative_X, derivative_one, derivative_sub, derivative_mul,
        derivative_C, derivative_zero]
      simp only [map_pow, map_neg, map_ofNat]
      ring
    | (m + 2), ih =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      rw [besselTheta_add_two, lOp_iterate_add, lOp_iterate_C_mul]
      rw [show m + 2 + 1 = (m + 1) + 2 by ring, lOp_iterate_X_sq_mul (m + 1)]
      rw [show (m + 1) + 2 = (m + 1 + 1) + 1 by ring, Function.iterate_succ_apply', h1]
      rw [show m + 1 + 1 + 1 = (m + 1) + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply', h0]
      rw [lOp_C_mul_X_pow_succ, X_sq_mul_lOp_lOp_C_mul_X_pow, mul_assoc (C _) X,
        X_mul_lOp_C_mul_X_pow]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast, map_mul, map_ofNat,
        map_pow, map_neg, map_sub]
      ring

/-- `∂ʷ^k (e^{−2κw} p(κw)) = κ^k e^{−2κw} (L^k p)(κw)`. -/
theorem iteratedDeriv_exp_eval_mul (κ : ℝ) (k : ℕ) : ∀ p : ℝ[X],
    iteratedDeriv k (fun w ↦ Real.exp (-(2 * κ * w)) * p.eval (κ * w)) =
      fun w ↦ κ ^ k * (Real.exp (-(2 * κ * w)) * (lOp^[k] p).eval (κ * w)) := by
  induction k with
  | zero => intro p; simp
  | succ k ih =>
    intro p
    rw [iteratedDeriv_succ']
    have hd : deriv (fun w ↦ Real.exp (-(2 * κ * w)) * p.eval (κ * w)) =
        fun w ↦ Real.exp (-(2 * κ * w)) * (C κ * lOp p).eval (κ * w) := by
      funext w
      have hp : HasDerivAt (fun w ↦ p.eval (κ * w)) ((derivative p).eval (κ * w) * κ) w :=
        ((Polynomial.hasDerivAt p (κ * w)).comp w ((hasDerivAt_id w).const_mul κ)).congr_deriv
          (by ring)
      have h0 := ((hasDerivAt_id' w).const_mul (-(2 * κ))).exp
      have he : HasDerivAt (fun w ↦ Real.exp (-(2 * κ * w)))
          (Real.exp (-(2 * κ * w)) * (-(2 * κ))) w :=
        (h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          simp only [neg_mul])).congr_deriv (by rw [neg_mul, mul_one])
      have h : HasDerivAt (fun w ↦ Real.exp (-(2 * κ * w)) * p.eval (κ * w))
          (Real.exp (-(2 * κ * w)) * (C κ * lOp p).eval (κ * w)) w :=
        (he.mul hp).congr_deriv (by unfold lOp; simp only [eval_mul, eval_C, eval_sub]; ring)
      exact h.deriv
    rw [hd, ih (C κ * lOp p)]
    funext w
    rw [lOp_iterate_C_mul, eval_mul, eval_C, ← Function.iterate_succ_apply lOp k p]
    ring

/-- **The one-sign observation, `c > 0`**: `w ↦ Ψ_{m+1/2}(c, w)` is a polynomial of degree `≤ m`
on `(0, ∞)`, so its `(m+1)`-st derivative vanishes. At `c = j > 0` this is the vanishing of the
`s^λ`-coefficient (`λ = m + 1`) of the `(n, j)`-term. -/
theorem iteratedDeriv_psiInt_pos {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (m : ℕ) :
    iteratedDeriv (m + 1) (fun w ↦ psiInt ((m : ℝ) + 1 / 2) c w) w = 0 := by
  set K : ℝ := 1 / (2 * c * (8 * π * c ^ 2) ^ m) with hK
  have heq : (fun w ↦ psiInt ((m : ℝ) + 1 / 2) c w) =ᶠ[𝓝 w]
      fun w ↦ (C K * besselTheta m).eval ((4 * π * c) * w) := by
    filter_upwards [Ioi_mem_nhds hw] with w' hw'
    rw [psiInt_closed hc hw' m, eval_mul, eval_C, hK]
    ring
  rw [heq.iteratedDeriv_eq, iteratedDeriv_eval_mul, Polynomial.iterate_derivative_eq_zero]
  · simp
  · exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_besselTheta_le m))
      (Nat.lt_succ_self m)

/-- **The one-sign observation, `c < 0`**: `Ψ_{m+1/2}(−c, w) = e^{−8πcw} Ψ_{m+1/2}(c, w)` and
`(d/dw)^{m+1} Ψ_{m+1/2}(−c, w) = 2π (−2)^{m+1} (2πw)ᵐ e^{−8πcw}` (`lOp_iterate_besselTheta`).
At `c = |j|`, `w = yn/2` the factor `e^{−8π|j|w}` times `e^{4π|j|w}` from completing the square
is `e^{−2π|j|ny}`, and the power `(πyn)^{λ−1}` carries no `j`. -/
theorem iteratedDeriv_psiInt_neg {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (m : ℕ) :
    iteratedDeriv (m + 1) (fun w ↦ psiInt ((m : ℝ) + 1 / 2) (-c) w) w =
      2 * π * (-2) ^ (m + 1) * (2 * π * w) ^ m * Real.exp (-(8 * π * c * w)) := by
  set K : ℝ := 1 / (2 * c * (8 * π * c ^ 2) ^ m) with hK
  have heq : (fun w ↦ psiInt ((m : ℝ) + 1 / 2) (-c) w) =ᶠ[𝓝 w]
      fun w ↦ Real.exp (-(2 * (4 * π * c) * w)) * (C K * besselTheta m).eval ((4 * π * c) * w) := by
    filter_upwards [Ioi_mem_nhds hw] with w' hw'
    rw [psiInt_neg, psiInt_closed hc hw' m, eval_mul, eval_C, hK,
      show 2 * (4 * π * c) * w' = 8 * π * c * w' by ring]
    ring
  rw [heq.iteratedDeriv_eq, iteratedDeriv_exp_eval_mul, lOp_iterate_C_mul,
    lOp_iterate_besselTheta]
  simp only [eval_mul, eval_C, eval_pow, eval_X, hK]
  rw [show 2 * (4 * π * c) * w = 8 * π * c * w by ring]
  have hpi := Real.pi_pos
  have h16 : (4 : ℝ) ^ (m * 2) = 2 ^ m * 8 ^ m := by
    rw [← mul_pow, mul_comm m 2, pow_mul]; norm_num
  field_simp
  linear_combination (π * π ^ (m * 2) * c * c ^ (m * 2) * w ^ m * 4) * h16

end TauTrack.ShimuraKohnen
