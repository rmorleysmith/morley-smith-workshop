module

public import TauTrack.Braiding.JacobiMul
public import TauTrack.S56.RamanujanSigma
public import TauTrack.Siegel.JacobiDimBound

/-!
# The heat operator of index `m` (S76)

For an expansion `f(τ, z) = Σ c(n, r) qⁿ ζʳ` (`c(n, r) = 0` for `n < 0`) with the `S`-law of
weight `k` and index `m ∈ ℂ`, `f(−1/τ, z/τ) = τᵏ e(mz²/τ) f(τ, z)`, the heat operator
`L_m = 8πim∂_τ − ∂_z²` multiplies `c(n, r)` by `−4π²(4mn − r²)` and breaks the `S`-law by
`4πim(2k − 1)/τ·f`. `E₂` has the matching defect, so `L_{k,m} = L_m + βE₂` with
`β = 2π²m(2k − 1)/3` raises the weight by two. Nothing here uses the elliptic law, integrality
of `m`, or a theta decomposition; the coefficients `c(n, r)` are arbitrary.

* `hasDerivAt_tsum_exp_local`, **`hasDerivAt_line`**: termwise derivatives of the expansion along
  every complex line `t ↦ (pt + p₀, at + b)`. Special cases: `∂_τ` (`hasDerivAt_tau`), `∂_z`
  (`hasDerivAt_z`), and `d/dt f(t, wt) = ∂_τ f + w∂_z f` (`hasDerivAt_along`). No joint
  holomorphy is used: the chain rule for `τ ↦ f(−1/τ, z/τ)` is replaced by differentiating
  `f(−1/t, w) = tᵏ e(mw²t) f(t, wt)` in `t` at fixed `w`.
* **`heat_S_law`**: `(L_m f)(−1/τ, z/τ) = τ^{k+2} e(mz²/τ)·(L_m f + 4πim(2k − 1)/τ·f)`.
* `E2c_S`: `E₂(−1/τ) = τ²E₂(τ) − 6iτ/π` on `ℂ` (Mathlib's `E2_slash_action`).
* `hasSum_heat`, `hasSum_E2_mul`: `heatOp m f` has coefficients `heatC m c`, and `E₂f` has
  coefficients `mulCoef cE2 c` (Cauchy product, `JacobiMul.hasSum_mulCoef`).
* **`modHeatOp_S`**, **`modHeat_mem`**: `L_{k,m}` maps the space `sLawCoeffs k m` of expansions
  with the `S`-law of weight `k`, index `m` into `sLawCoeffs (k + 2) m`, for all `k ∈ ℤ`, `m ∈ ℂ`.

Classical: Eichler–Zagier, *The theory of Jacobi forms* (1985), §3 (the heat operator `L_m` and
the modified operator with `E₂`) `[memory]`. No novelty is claimed.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Braiding.HeatIndex

open Siegel

/-! ## Termwise derivatives near a point -/

/-- **Local termwise derivative of `Σ aᵢ e^{wᵢ t}`**: it suffices that
`Σ ‖aᵢ‖ e^{Re(wᵢ t₀) + R‖wᵢ‖} < ∞` for one `R > 0`. Also returns the summability of the
derivative series. -/
theorem hasDerivAt_tsum_exp_local {ι : Type*} {a w : ι → ℂ} {t₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (h : Summable fun i ↦ ‖a i‖ * Real.exp ((w i * t₀).re + R * ‖w i‖)) :
    HasDerivAt (fun t ↦ ∑' i, a i * cexp (w i * t)) (∑' i, a i * w i * cexp (w i * t₀)) t₀ ∧
      Summable fun i ↦ a i * w i * cexp (w i * t₀) := by
  have hb : ∀ i, ∀ y ∈ Metric.ball t₀ (R / 2),
      ‖a i * w i * cexp (w i * y)‖ ≤ 2 / R * (‖a i‖ * Real.exp ((w i * t₀).re + R * ‖w i‖)) := by
    intro i y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (w i * y).re ≤ (w i * t₀).re + ‖w i‖ * (R / 2) := by
      have e : w i * y = w i * t₀ + w i * (y - t₀) := by ring
      rw [e, Complex.add_re]
      have := (Complex.re_le_norm (w i * (y - t₀))).trans_eq (norm_mul _ _)
      have h2 : ‖w i‖ * ‖y - t₀‖ ≤ ‖w i‖ * (R / 2) := by gcongr
      linarith
    have hw : ‖w i‖ ≤ 2 / R * Real.exp (‖w i‖ * (R / 2)) := by
      have := Real.add_one_le_exp (‖w i‖ * (R / 2))
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      have h0 := norm_nonneg (w i)
      linarith
    calc ‖a i‖ * ‖w i‖ * Real.exp (w i * y).re
        ≤ ‖a i‖ * (2 / R * Real.exp (‖w i‖ * (R / 2))) *
            Real.exp ((w i * t₀).re + ‖w i‖ * (R / 2)) := by gcongr
      _ = 2 / R * (‖a i‖ * Real.exp ((w i * t₀).re + R * ‖w i‖)) := by
          have e : ‖w i‖ * (R / 2) + ((w i * t₀).re + ‖w i‖ * (R / 2)) =
              (w i * t₀).re + R * ‖w i‖ := by ring
          rw [mul_assoc, mul_assoc, ← Real.exp_add, e]
          ring
  have hc : t₀ ∈ Metric.ball t₀ (R / 2) := Metric.mem_ball_self (by positivity)
  have hs0 : Summable fun i ↦ a i * cexp (w i * t₀) := by
    refine Summable.of_norm_bounded h fun i ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    gcongr
    have := mul_nonneg hR.le (norm_nonneg (w i))
    linarith
  refine ⟨hasDerivAt_tsum_of_isPreconnected (t := Metric.ball t₀ (R / 2)) (y₀ := t₀)
    (g := fun i y ↦ a i * cexp (w i * y)) (g' := fun i y ↦ a i * w i * cexp (w i * y))
    (u := fun i ↦ 2 / R * (‖a i‖ * Real.exp ((w i * t₀).re + R * ‖w i‖)))
    (h.mul_left (2 / R)) Metric.isOpen_ball
    (convex_ball t₀ (R / 2)).isPreconnected (fun i y _ ↦ ?_) hb hc hs0 hc,
    Summable.of_norm_bounded (h.mul_left (2 / R)) fun i ↦ hb i t₀ hc⟩
  have := (((hasDerivAt_id' y).const_mul (w i)).cexp).const_mul (a i)
  convert this using 1
  ring


/-! ## Expansions and their derivatives along complex lines -/

section Lines

variable {f : ℂ → ℂ → ℂ} {c : ℤ → ℤ → ℂ}

/-- The series `Σ c(n, r) e(nτ + rz)`. -/
noncomputable def ser (c : ℤ → ℤ → ℂ) (τ z : ℂ) : ℂ :=
  ∑' nr : ℤ × ℤ, c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))

/-- `∂_τ` on coefficients: `c(n, r) ↦ 2πin·c(n, r)`. -/
noncomputable def dTau (c : ℤ → ℤ → ℂ) (n r : ℤ) : ℂ := c n r * (2 * π * I * n)

/-- `∂_z` on coefficients: `c(n, r) ↦ 2πir·c(n, r)`. -/
noncomputable def dZ (c : ℤ → ℤ → ℂ) (n r : ℤ) : ℂ := c n r * (2 * π * I * r)

theorem dTau_neg (hneg : ∀ n r, n < 0 → c n r = 0) : ∀ n r, n < 0 → dTau c n r = 0 :=
  fun n r hn ↦ by rw [dTau, hneg n r hn, zero_mul]

theorem dZ_neg (hneg : ∀ n r, n < 0 → c n r = 0) : ∀ n r, n < 0 → dZ c n r = 0 :=
  fun n r hn ↦ by rw [dZ, hneg n r hn, zero_mul]

/-- **Derivative along a complex line `t ↦ (pt + p₀, at + b)`**, termwise:
`d/dt f(pt + p₀, at + b) = Σ c(n, r)·2πi(np + ra)·e(n(pt + p₀) + r(at + b))`, for an expansion
`f = Σ c(n, r) qⁿζʳ` with `c(n, r) = 0` for `n < 0`, at any `t₀` with `Im(pt₀ + p₀) > 0`. -/
theorem hasDerivAt_line (hneg : ∀ n r, n < 0 → c n r = 0)
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (p p₀ a b : ℂ) {t₀ : ℂ} (ht₀ : 0 < (p * t₀ + p₀).im) :
    HasDerivAt (fun t ↦ f (p * t + p₀) (a * t + b))
      (∑' nr : ℤ × ℤ, c nr.1 nr.2 * (2 * π * I * (nr.1 * p + nr.2 * a)) *
        cexp (2 * π * I * (nr.1 * (p * t₀ + p₀) + nr.2 * (a * t₀ + b)))) t₀ ∧
    Summable fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * (2 * π * I * (nr.1 * p + nr.2 * a)) *
        cexp (2 * π * I * (nr.1 * (p * t₀ + p₀) + nr.2 * (a * t₀ + b))) := by
  set A : ℤ × ℤ → ℂ := fun nr ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * p₀ + nr.2 * b))
    with hAdef
  set W : ℤ × ℤ → ℂ := fun nr ↦ 2 * π * I * (nr.1 * p + nr.2 * a) with hWdef
  have hterm : ∀ (nr : ℤ × ℤ) (t : ℂ),
      c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * (p * t + p₀) + nr.2 * (a * t + b))) =
        A nr * cexp (W nr * t) := by
    intro nr t
    simp only [hAdef, hWdef]
    rw [mul_assoc (c nr.1 nr.2), ← Complex.exp_add]
    congr 2
    ring
  have hterm' : ∀ (nr : ℤ × ℤ) (t : ℂ),
      c nr.1 nr.2 * (2 * π * I * (nr.1 * p + nr.2 * a)) *
        cexp (2 * π * I * (nr.1 * (p * t + p₀) + nr.2 * (a * t + b))) =
        A nr * W nr * cexp (W nr * t) := by
    intro nr t
    rw [mul_right_comm, hterm nr t]
    simp only [hWdef]
    ring
  set y : ℝ := (p * t₀ + p₀).im with hy
  set R : ℝ := y / (2 * (‖p‖ + 1)) with hR
  have hR0 : 0 < R := by positivity
  have hRp : R * ‖p‖ ≤ y / 2 := by
    rw [hR, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg p]
  set c' : ℝ := (a * t₀ + b).im with hc'
  have hτ1 : 0 < ((((y - R * ‖p‖ : ℝ)) : ℂ) * I).im := by simp; linarith
  have hsn : ∀ {τ : ℂ}, 0 < τ.im → ∀ z : ℂ, Summable fun nr : ℤ × ℤ ↦
      ‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * τ.im + nr.2 * z.im))) := fun hτ z ↦
    (summable_norm_iff.mpr (hexp _ hτ z).summable).congr fun nr ↦ by
      rw [norm_mul, norm_cexp_two_pi]
  have h1 := hsn hτ1 (((c' - R * ‖a‖ : ℝ) : ℂ) * I)
  have h2 := hsn hτ1 (((c' + R * ‖a‖ : ℝ) : ℂ) * I)
  have key : Summable fun nr ↦ ‖A nr‖ * Real.exp ((W nr * t₀).re + R * ‖W nr‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nr ↦ ?_) (h1.add h2)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one]
    by_cases hj : c nr.1 nr.2 = 0
    · simp only [hAdef, hj, zero_mul, norm_zero]
      positivity
    have hn : (0 : ℝ) ≤ nr.1 := by
      have : 0 ≤ nr.1 := by
        by_contra hn
        exact hj (hneg _ _ (lt_of_not_ge hn))
      exact_mod_cast this
    have hA : ‖A nr‖ = ‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * p₀.im + nr.2 * b.im))) := by
      simp only [hAdef]
      rw [norm_mul, norm_cexp_two_pi]
    have hWre : (W nr * t₀).re = -(2 * π * (nr.1 * (p * t₀).im + nr.2 * (a * t₀).im)) := by
      simp only [hWdef]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have hWn : ‖W nr‖ ≤ 2 * π * (nr.1 * ‖p‖ + |(nr.2 : ℝ)| * ‖a‖) := by
      simp only [hWdef]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast, abs_of_nonneg hn]
    have hyim : y = (p * t₀).im + p₀.im := by rw [hy, Complex.add_im]
    have hcim : c' = (a * t₀).im + b.im := by rw [hc', Complex.add_im]
    rw [hA, mul_assoc, ← Real.exp_add, hWre]
    set E : ℝ := -(2 * π * (nr.1 * (y - R * ‖p‖) + nr.2 * c')) +
      2 * π * R * ‖a‖ * |(nr.2 : ℝ)|
    have hE : -(2 * π * (nr.1 * p₀.im + nr.2 * b.im)) +
        (-(2 * π * (nr.1 * (p * t₀).im + nr.2 * (a * t₀).im)) + R * ‖W nr‖) ≤ E := by
      have := mul_le_mul_of_nonneg_left hWn hR0.le
      simp only [E, hcim, hyim]
      nlinarith
    calc ‖c nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.1 * p₀.im + nr.2 * b.im)) +
          (-(2 * π * (nr.1 * (p * t₀).im + nr.2 * (a * t₀).im)) + R * ‖W nr‖))
        ≤ ‖c nr.1 nr.2‖ * Real.exp E := by gcongr
      _ ≤ _ := by
        rw [← mul_add]
        gcongr
        rcases le_total 0 (nr.2 : ℝ) with hr | hr
        · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
          simp only [E, abs_of_nonneg hr]
          congr 1
          ring
        · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
          simp only [E, abs_of_nonpos hr]
          congr 1
          ring
  obtain ⟨hd, hs⟩ := hasDerivAt_tsum_exp_local hR0 key
  have hsum : (∑' nr : ℤ × ℤ, c nr.1 nr.2 * (2 * π * I * (nr.1 * p + nr.2 * a)) *
        cexp (2 * π * I * (nr.1 * (p * t₀ + p₀) + nr.2 * (a * t₀ + b)))) =
      ∑' nr, A nr * W nr * cexp (W nr * t₀) := tsum_congr fun nr ↦ hterm' nr t₀
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine hd.congr_of_eventuallyEq ?_
    have hcont : Continuous fun t : ℂ ↦ (p * t + p₀).im := by fun_prop
    filter_upwards [(hcont.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi).mem_nhds
      (show t₀ ∈ (fun t : ℂ ↦ (p * t + p₀).im) ⁻¹' Set.Ioi 0 from ht₀)] with t
      (ht : 0 < (p * t + p₀).im)
    rw [← (hexp _ ht (a * t + b)).tsum_eq]
    exact tsum_congr fun nr ↦ hterm nr t
  · exact hs.congr fun nr ↦ (hterm' nr t₀).symm

variable (hneg : ∀ n r, n < 0 → c n r = 0)
  (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
include hneg hexp

/-- The series with frequency weights `2πi(np + ra)` converges absolutely. -/
theorem summable_freq {τ : ℂ} (hτ : 0 < τ.im) (z p a : ℂ) :
    Summable fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * (2 * π * I * (nr.1 * p + nr.2 * a)) *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) := by
  have h := (hasDerivAt_line hneg hexp p τ a z (t₀ := 0) (by simpa using hτ)).2
  simp only [mul_zero, zero_add] at h
  exact h

theorem hasSum_dTau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ dTau c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (ser (dTau c) τ z) := by
  have h := summable_freq hneg hexp hτ z 1 0
  simp only [mul_one, mul_zero, add_zero] at h
  exact h.hasSum

theorem hasSum_dZ {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ dZ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (ser (dZ c) τ z) := by
  have h := summable_freq hneg hexp hτ z 0 1
  simp only [mul_one, mul_zero, zero_add] at h
  exact h.hasSum

/-- `∂_τ f = Σ 2πin·c(n, r) e(nτ + rz)`. -/
theorem hasDerivAt_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasDerivAt (fun t ↦ f t z) (ser (dTau c) τ z) τ := by
  have h := (hasDerivAt_line hneg hexp 1 0 0 z (t₀ := τ) (by simpa using hτ)).1
  simp only [one_mul, add_zero, zero_mul, zero_add, mul_one, mul_zero] at h
  exact h

/-- `∂_z f = Σ 2πir·c(n, r) e(nτ + rz)`. -/
theorem hasDerivAt_z {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasDerivAt (fun w ↦ f τ w) (ser (dZ c) τ z) z := by
  have h := (hasDerivAt_line hneg hexp 0 τ 1 0 (t₀ := z) (by simpa using hτ)).1
  simp only [one_mul, add_zero, zero_mul, zero_add, mul_one, mul_zero] at h
  exact h

/-- **The derivative along `z = wτ`**: `d/dt f(t, wt) = ∂_τ f + w ∂_z f`. -/
theorem hasDerivAt_along {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    HasDerivAt (fun t ↦ f t (w * t)) (ser (dTau c) τ (w * τ) + w * ser (dZ c) τ (w * τ)) τ := by
  have h := (hasDerivAt_line hneg hexp 1 0 w 0 (t₀ := τ) (by simpa using hτ)).1
  simp only [one_mul, add_zero, mul_one] at h
  convert h using 1
  rw [ser, ser, ← tsum_mul_left, ← (hasSum_dTau hneg hexp hτ _).summable.tsum_add
    ((hasSum_dZ hneg hexp hτ _).summable.mul_left w)]
  exact tsum_congr fun nr ↦ by simp only [dTau, dZ]; ring

end Lines

/-! ## The anomaly of the heat operator -/

section Anomaly

variable {f : ℂ → ℂ → ℂ} {c : ℤ → ℤ → ℂ} {k : ℤ} {m : ℂ}

theorem hasDerivAt_neg_one_div {τ : ℂ} (hτ0 : τ ≠ 0) :
    HasDerivAt (fun t : ℂ ↦ -1 / t) ((τ ^ 2)⁻¹) τ := by
  have h := (hasDerivAt_inv hτ0).neg
  rw [neg_neg] at h
  convert h using 1
  funext t
  show -1 / t = -t⁻¹
  rw [neg_div, one_div]

variable (hneg : ∀ n r, n < 0 → c n r = 0)
  (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
  (hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    f (-1 / τ) (z / τ) = τ ^ k * cexp (2 * π * I * m * (z ^ 2 / τ)) * f τ z)
include hneg hexp hS

/-- **The `τ`-derivative of the `S`-law of index `m`**, along `z = wτ`: from
`f(−1/t, w) = tᵏ e(mw²t) f(t, wt)`. -/
theorem S_law_dtau {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    ser (dTau c) (-1 / τ) w * (τ ^ 2)⁻¹ =
      (k * τ ^ (k - 1) * cexp (2 * π * I * m * (w ^ 2 * τ)) +
        τ ^ k * (cexp (2 * π * I * m * (w ^ 2 * τ)) * (2 * π * I * m * w ^ 2))) * f τ (w * τ) +
      τ ^ k * cexp (2 * π * I * m * (w ^ 2 * τ)) *
        (ser (dTau c) τ (w * τ) + w * ser (dZ c) τ (w * τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hL := (hasDerivAt_tau hneg hexp (im_neg_inv_pos hτ) w).comp τ
    (hasDerivAt_neg_one_div hτ0)
  have he : HasDerivAt (fun t : ℂ ↦ cexp (2 * π * I * m * (w ^ 2 * t)))
      (cexp (2 * π * I * m * (w ^ 2 * τ)) * (2 * π * I * m * w ^ 2)) τ := by
    have h1 := ((hasDerivAt_id τ).const_mul (w ^ 2)).const_mul (2 * π * I * m)
    simp only [id, mul_one] at h1
    exact h1.cexp
  have hR := ((hasDerivAt_zpow k τ (Or.inl hτ0)).mul he).mul (hasDerivAt_along hneg hexp hτ w)
  refine hL.unique (hR.congr_of_eventuallyEq ?_)
  filter_upwards [(Complex.continuous_im.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi).mem_nhds
    (show τ ∈ Complex.im ⁻¹' Set.Ioi 0 from hτ)] with t (ht : 0 < t.im)
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  have h := hS t ht (w * t)
  rw [mul_div_assoc, div_self ht0, mul_one,
    show (w * t) ^ 2 / t = w ^ 2 * t by field_simp] at h
  simp only [Function.comp_apply, Pi.mul_apply]
  rw [h]

omit hneg in
/-- **The second `z`-derivative of the `S`-law of index `m`**. -/
theorem S_law_dzz (hneg : ∀ n r, n < 0 → c n r = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ser (dZ (dZ c)) (-1 / τ) (z / τ) * (1 / τ) * (1 / τ) =
      τ ^ k * cexp (2 * π * I * m * (z ^ 2 / τ)) *
        ((2 * π * I * m * (2 * z / τ)) ^ 2 * f τ z + 2 * π * I * m * (2 / τ) * f τ z +
          2 * (2 * π * I * m * (2 * z / τ)) * ser (dZ c) τ z + ser (dZ (dZ c)) τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ' := im_neg_inv_pos hτ
  have hexpZ := fun τ (hτ : 0 < τ.im) z ↦ hasSum_dZ hneg hexp (τ := τ) hτ z
  have hnegZ := dZ_neg hneg
  set E : ℂ → ℂ := fun z ↦ cexp (2 * π * I * m * (z ^ 2 / τ)) with hE
  set g : ℂ → ℂ := fun z ↦ 2 * π * I * m * (2 * z / τ) with hg
  have hEd : ∀ z, HasDerivAt E (E z * g z) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℂ ↦ 2 * π * I * m * (z ^ 2 / τ))
        (2 * π * I * m * (2 * z / τ)) z := by
      have := ((hasDerivAt_pow 2 z).div_const τ).const_mul (2 * π * I * m)
      convert this using 1
      push_cast; ring
    exact h1.cexp
  have hgd : ∀ z, HasDerivAt g (2 * π * I * m * (2 / τ)) z := by
    intro z
    have := (((hasDerivAt_id z).const_mul 2).div_const τ).const_mul (2 * π * I * m)
    simp only [id, mul_one] at this
    exact this
  have hdiv : ∀ z, HasDerivAt (fun z : ℂ ↦ z / τ) (1 / τ) z := fun z ↦ by
    simpa using (hasDerivAt_id z).div_const τ
  have hfirst : ∀ z, ser (dZ c) (-1 / τ) (z / τ) * (1 / τ) =
      τ ^ k * (E z * g z * f τ z + E z * ser (dZ c) τ z) := by
    intro z
    have hL := (hasDerivAt_z hneg hexp hτ' (z / τ)).comp z (hdiv z)
    have hR := (((hEd z).mul (hasDerivAt_z hneg hexp hτ z))).const_mul (τ ^ k)
    have heq : ((fun w ↦ f (-1 / τ) w) ∘ fun z : ℂ ↦ z / τ) =
        fun z ↦ τ ^ k * (E z * f τ z) := by
      funext z
      simp only [Function.comp_apply, hS τ hτ z, hE]
      ring
    rw [heq] at hL
    exact hL.unique hR
  have hL := ((hasDerivAt_z hnegZ hexpZ hτ' (z / τ)).comp z (hdiv z)).mul_const (1 / τ)
  have hR := ((((hEd z).mul (hgd z)).mul (hasDerivAt_z hneg hexp hτ z)).add
    ((hEd z).mul (hasDerivAt_z hnegZ hexpZ hτ z))).const_mul (τ ^ k)
  have heq : (fun z ↦ ser (dZ c) (-1 / τ) (z / τ) * (1 / τ)) =
      fun z ↦ τ ^ k * (E z * g z * f τ z + E z * ser (dZ c) τ z) := funext hfirst
  have key := (heq ▸ hL).unique hR
  rw [key, Pi.mul_apply]
  simp only [hE, hg]
  ring

/-- **The anomaly of the heat operator** `L_m = 8πim∂_τ − ∂_z²`: for `f` with the `S`-law of
weight `k` and index `m`,
`(L_m f)(−1/τ, z/τ) = τ^{k+2} e(mz²/τ)·(L_m f(τ, z) + 4πim(2k − 1)/τ · f(τ, z))`. -/
theorem heat_S_law {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    8 * π * I * m * ser (dTau c) (-1 / τ) (z / τ) - ser (dZ (dZ c)) (-1 / τ) (z / τ) =
      τ ^ (k + 2) * cexp (2 * π * I * m * (z ^ 2 / τ)) *
        (8 * π * I * m * ser (dTau c) τ z - ser (dZ (dZ c)) τ z +
          4 * π * I * m * (2 * k - 1) / τ * f τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hA := S_law_dtau hneg hexp hS hτ (z / τ)
  rw [show z / τ * τ = z by field_simp, show (z / τ) ^ 2 * τ = z ^ 2 / τ by field_simp] at hA
  have hH := S_law_dzz hexp hS hneg hτ z
  have hT' : ser (dTau c) (-1 / τ) (z / τ) =
      τ ^ 2 * (ser (dTau c) (-1 / τ) (z / τ) * (τ ^ 2)⁻¹) := by
    field_simp
  have hH' : ser (dZ (dZ c)) (-1 / τ) (z / τ) =
      τ ^ 2 * (ser (dZ (dZ c)) (-1 / τ) (z / τ) * (1 / τ) * (1 / τ)) := by
    field_simp
  rw [hT', hH', hA, hH, zpow_add₀ hτ0, zpow_sub_one₀ hτ0]
  field_simp
  ring

end Anomaly

/-! ## `E₂` and the modified heat operator -/

section Eisenstein

/-- `E₂` as a function on `ℂ` (through `UpperHalfPlane.ofComplex`). -/
noncomputable def E2c (τ : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex τ)

/-- **`E₂(−1/τ) = τ²E₂(τ) − 6iτ/π`** (Mathlib's `E2_slash_action` at `S`, `ζ(2) = π²/6`; as the
corpus's `S73.ElevenFour.E2_S_smul`, here on `ℂ`). -/
theorem E2c_S {τ : ℂ} (hτ : 0 < τ.im) : E2c (-1 / τ) = τ ^ 2 * E2c τ - 6 * I * τ / π := by
  set u : UpperHalfPlane := ⟨τ, hτ⟩ with hudef
  have hu : UpperHalfPlane.ofComplex τ = u := UpperHalfPlane.ofComplex_apply_of_im_pos hτ
  have hSu : UpperHalfPlane.ofComplex (-1 / τ) = ModularGroup.S • u := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_neg_inv_pos hτ)]
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    simp [hudef, neg_div]
  unfold E2c
  rw [hSu, hu]
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) u
  rw [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, EisensteinSeries.D2_S,
    smul_eq_mul] at h
  have hd : UpperHalfPlane.denom ModularGroup.S u = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S, hudef]
  have hcoe : (u : ℂ) = τ := rfl
  rw [hd, hcoe, riemannZeta_two] at h
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : EisensteinSeries.E2 (ModularGroup.S • u) = τ ^ 2 *
      (EisensteinSeries.E2 u - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I / τ)) := by
    rw [← h, zpow_neg, zpow_two]
    field_simp
  rw [h2]
  field_simp

/-- `E₂ = Σ cE2(i) qⁱ` on `ℂ` (`S56.hasSum_E2`). -/
theorem hasSum_E2c {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun i : ℕ ↦ S56.cE2 i * cexp (2 * π * I * (i * τ))) (E2c τ) := by
  have h := S56.hasSum_E2 (UpperHalfPlane.ofComplex τ)
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ] at h
  unfold E2c
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  convert h using 2 with i
  rw [S56.qq, ← Complex.exp_natCast_mul]
  congr 1
  change cexp _ = cexp ((i : ℂ) * (2 * π * I * τ))
  ring_nf

end Eisenstein

/-! ## The modified heat operator -/

section Coefficients

variable {f : ℂ → ℂ → ℂ} {c : ℤ → ℤ → ℂ} {k : ℤ} {m : ℂ}

/-- **The heat operator** `L_m = 8πim∂_τ − ∂_z²`. -/
noncomputable def heatOp (m : ℂ) (f : ℂ → ℂ → ℂ) (τ z : ℂ) : ℂ :=
  8 * π * I * m * deriv (fun t ↦ f t z) τ - deriv (deriv (f τ)) z

/-- The constant `β = 2π²m(2k − 1)/3` of the modified heat operator. -/
noncomputable def heatBeta (k : ℤ) (m : ℂ) : ℂ := 2 * π ^ 2 * m * (2 * k - 1) / 3

/-- **The modified heat operator** `L_{k,m} = L_m + βE₂`. -/
noncomputable def modHeatOp (k : ℤ) (m : ℂ) (f : ℂ → ℂ → ℂ) (τ z : ℂ) : ℂ :=
  heatOp m f τ z + heatBeta k m * (E2c τ * f τ z)

/-- `L_m` on coefficients: `c(n, r) ↦ −4π²(4mn − r²)·c(n, r)`. -/
noncomputable def heatC (m : ℂ) (c : ℤ → ℤ → ℂ) (n r : ℤ) : ℂ :=
  -(4 * π ^ 2 * (4 * m * n - r ^ 2)) * c n r

/-- `L_{k,m}` on coefficients: `heatC m c + β·(E₂ ⋆ c)`. -/
noncomputable def modHeat (k : ℤ) (m : ℂ) (c : ℤ → ℤ → ℂ) : ℤ → ℤ → ℂ :=
  heatC m c + heatBeta k m • JacobiMul.mulCoef S56.cE2 c

theorem modHeat_neg (hneg : ∀ n r, n < 0 → c n r = 0) :
    ∀ n r, n < 0 → modHeat k m c n r = 0 := by
  intro n r hn
  simp only [modHeat, heatC, JacobiMul.mulCoef, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hneg n r hn, mul_zero, zero_add, show n.toNat = 0 by omega]
  simp [hneg n r hn]

variable (hneg : ∀ n r, n < 0 → c n r = 0)
  (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
include hneg hexp

theorem heatOp_eq {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    heatOp m f τ z = 8 * π * I * m * ser (dTau c) τ z - ser (dZ (dZ c)) τ z := by
  have h1 : deriv (f τ) = ser (dZ c) τ := funext fun w ↦ (hasDerivAt_z hneg hexp hτ w).deriv
  rw [heatOp, (hasDerivAt_tau hneg hexp hτ z).deriv, h1,
    (hasDerivAt_z (dZ_neg hneg) (fun τ hτ z ↦ hasSum_dZ hneg hexp hτ z) hτ z).deriv]

/-- **`L_m` on the expansion**: coefficients `heatC m c`. -/
theorem hasSum_heat {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ heatC m c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (heatOp m f τ z) := by
  rw [heatOp_eq hneg hexp hτ z]
  have hT := hasSum_dTau hneg hexp hτ z
  have hH := hasSum_dZ (dZ_neg hneg) (fun τ hτ z ↦ hasSum_dZ hneg hexp hτ z) hτ z
  convert (hT.mul_left (8 * π * I * m)).sub hH using 1
  funext nr
  simp only [heatC, dTau, dZ]
  ring_nf
  rw [I_sq]
  ring

/-- **`E₂·f` on the expansion**: coefficients `mulCoef cE2 c`. -/
theorem hasSum_E2_mul {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ JacobiMul.mulCoef S56.cE2 c nr.1 nr.2 *
        cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (E2c τ * f τ z) :=
  JacobiMul.hasSum_mulCoef hneg (hasSum_E2c hτ) (hexp τ hτ z)

/-- **`L_{k,m}` on the expansion**: coefficients `modHeat k m c`. -/
theorem hasSum_modHeat {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ modHeat k m c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (modHeatOp k m f τ z) := by
  rw [modHeatOp]
  convert (hasSum_heat hneg hexp hτ z).add
    ((hasSum_E2_mul hneg hexp hτ z).mul_left (heatBeta k m)) using 1
  funext nr
  simp only [modHeat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **`L_{k,m}` raises the weight by two**: the `E₂`-term cancels the anomaly
`4πim(2k − 1)/τ` of `L_m`, since `E₂(−1/τ) = τ²E₂(τ) − 6iτ/π` and `6β/π = 4πm(2k − 1)`. -/
theorem modHeatOp_S
    (hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ k * cexp (2 * π * I * m * (z ^ 2 / τ)) * f τ z)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    modHeatOp k m f (-1 / τ) (z / τ) =
      τ ^ (k + 2) * cexp (2 * π * I * m * (z ^ 2 / τ)) * modHeatOp k m f τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [modHeatOp, modHeatOp, heatOp_eq hneg hexp (im_neg_inv_pos hτ), heatOp_eq hneg hexp hτ,
    heat_S_law hneg hexp hS hτ z, E2c_S hτ, hS τ hτ z, zpow_add₀ hτ0]
  unfold heatBeta
  field_simp
  ring

end Coefficients

/-! ## The space of `S`-law expansions -/

/-- Coefficient functions `c(n, r)` (`c = 0` for `n < 0`) whose expansion converges on
`Im τ > 0` to a function with the `S`-law of weight `k` and index `m`. -/
noncomputable def sLawCoeffs (k : ℤ) (m : ℂ) : Submodule ℂ (ℤ → ℤ → ℂ) where
  carrier := {c | (∀ n r, n < 0 → c n r = 0) ∧ ∃ f : ℂ → ℂ → ℂ,
    (∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z)) ∧
    ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ k * cexp (2 * π * I * m * (z ^ 2 / τ)) * f τ z}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, 0, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  add_mem' := by
    rintro c c' ⟨hn, f, hf, hS⟩ ⟨hn', f', hf', hS'⟩
    refine ⟨fun n r h ↦ by simp [hn n r h, hn' n r h], f + f', fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
    · convert (hf τ hτ z).add (hf' τ hτ z) using 1
      funext nr
      simp only [Pi.add_apply]
      ring
    · simp only [Pi.add_apply, hS τ hτ z, hS' τ hτ z]
      ring
  smul_mem' := by
    rintro a c ⟨hn, f, hf, hS⟩
    refine ⟨fun n r h ↦ by simp [hn n r h], a • f, fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
    · convert (hf τ hτ z).mul_left a using 1
      funext nr
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, hS τ hτ z]
      ring

/-- **`L_{k,m}` maps `S`-law expansions of weight `k` to weight `k + 2`** (any index `m ∈ ℂ`). -/
theorem modHeat_mem {k : ℤ} {m : ℂ} {c : ℤ → ℤ → ℂ} (hc : c ∈ sLawCoeffs k m) :
    modHeat k m c ∈ sLawCoeffs (k + 2) m := by
  obtain ⟨hneg, f, hexp, hS⟩ := hc
  exact ⟨modHeat_neg hneg, modHeatOp k m f, fun τ hτ z ↦ hasSum_modHeat hneg hexp hτ z,
    fun τ hτ z ↦ modHeatOp_S hneg hexp hS hτ z⟩

end TauTrack.Braiding.HeatIndex
