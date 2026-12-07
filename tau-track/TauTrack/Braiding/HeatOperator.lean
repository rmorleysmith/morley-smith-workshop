import TauTrack.Braiding.JacobiFourOne
import TauTrack.S56.RamanujanSigma

/-!
# The heat operator and `E_{6,1}` (S76)

For an index-one expansion `f(τ, z) = Σ d(4n − r²) qⁿ ζʳ` with the `S`-law of weight `k`
(`JacobiFourOne.jacobiOneCoeffs k`), the heat operator `L = 8πi∂_τ − ∂_z²` multiplies
`c(n, r)` by `−4π²(4n − r²)` but breaks the `S`-law by a term `4πi(2k − 1)/τ·f`. Mathlib's
quasimodular `E₂` has exactly the matching defect, so `L + βE₂` with `β = 2π²(2k − 1)/3` raises
the weight by two. Applied to `E_{4,1}` (the `E₈` root line) it gives `E_{6,1}`.

* `hasDerivAt_tsum_exp_local`, **`hasDerivAt_affine`**: termwise derivatives of the expansion along
  every line `t ↦ (t, at + b)`. With `a = 0` this is `∂_τ f = jT` (`hasDerivAt_jT`); with `b = 0`
  it is `d/dt f(t, wt) = ∂_τ f + w∂_z f` (`hasDerivAt_along`). No joint holomorphy is used: the
  chain rule for `τ ↦ f(−1/τ, z/τ)` is replaced by differentiating `f(−1/t, w) = tᵏe(w²t)f(t, wt)`
  in `t` at fixed `w`.
* `S_law_dtau`, `S_law_dzz`: the `τ`-derivative and the second `z`-derivative of the `S`-law.
* **`heat_S_law`**: `(Lf)(−1/τ, z/τ) = τ^{k+2}e(z²/τ)·(Lf + 4πi(2k − 1)/τ·f)`. The `z²`-terms
  cancel between `8πi∂_τ` and `∂_z²`; that cancellation is why the index enters as `8πim`.
* `E2c_S`: `E₂(−1/τ) = τ²E₂(τ) − 6iτ/π` on `ℂ` (Mathlib's `E2_slash_action`).
* `hasSum_heat`, `hasSum_E2_mul`, `mulCoef_jc`: the operators on coefficients, `heatCoef d(N) =
  −4π²N·d(N)` and `jmul cE2 d(N) = Σᵢ cE2(i)·d(N − 4i)`.
* **`modHeatCoef_mem`**: `L_k = L + βE₂` maps `J_{k,1}` to `J_{k+2,1}`, for every weight `k ∈ ℤ`.
* **`eSixOne`**: `E_{6,1} = (3/(14π²))·L₄E_{4,1}`, with constant term `1` (`eSixOne_zero`) and
  coefficients `e₆(N) = −(6/7)N·e₄(N) + Σᵢ cE2(i)e₄(N − 4i)` (`eSixOne_apply`):
  `e₆ = 1, −88, −330, −4224, −7524, …` at `N = 0, 3, 4, 7, 8, …`, which is `−132·H(5, N)`
  (`scripts/numerics/e6_heat_operator_cohen.py`, exact, `N ≤ 16`).
* **`jacobiSixOne_eq`**: `J_{6,1} = ℂ·E_{6,1}`.
* **`finrank_jacobiOneCoeffs_even`**: `dim J_{k,1} = dim M_k + dim S_{k+2}` for **every** even
  `k ≥ 4`; `JacobiFourOne` had to exclude `k = 6`.

Classical: Eichler–Zagier, *The theory of Jacobi forms* (1985), §3 (the heat operator `L_m`, the
modified operator with `E₂`, Theorem 3.5) and §2 (`E_{k,1}` coefficients `H(k − 1, N)/ζ(3 − 2k)`,
Cohen) `[memory]`. No novelty is claimed.
-/

open Complex
open scoped Real

namespace TauTrack.Braiding.HeatOperator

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

/-! ## Derivatives of the expansion along affine lines -/

section Affine

variable {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}

theorem nonneg_of_jc_ne_zero (hneg : ∀ N < 0, d N = 0) {n r : ℤ} (h : jc d n r ≠ 0) : 0 ≤ n := by
  by_contra hn
  exact h (hneg _ (by nlinarith [sq_nonneg r]))

/-- **Derivative along `t ↦ (t, at + b)`**, termwise: `d/dt f(t, at + b) = Σ c(n, r)·2πi(n + ra)·
e(nt + r(at + b))`, for an index-one expansion `f = Σ d(4n − r²) qⁿ ζʳ` with `d(N) = 0` for
`N < 0`. With `a = 0` this is `∂_τ f`; with `b = 0` it is the derivative along `z = aτ`. -/
theorem hasDerivAt_affine (hneg : ∀ N < 0, d N = 0)
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    {t₀ : ℂ} (ht₀ : 0 < t₀.im) (a b : ℂ) :
    HasDerivAt (fun t ↦ f t (a * t + b))
      (∑' nr : ℤ × ℤ, jc d nr.1 nr.2 * (2 * π * I * (nr.1 + nr.2 * a)) *
        cexp (2 * π * I * (nr.1 * t₀ + nr.2 * (a * t₀ + b)))) t₀ ∧
    Summable fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * (2 * π * I * (nr.1 + nr.2 * a)) *
        cexp (2 * π * I * (nr.1 * t₀ + nr.2 * (a * t₀ + b))) := by
  set A : ℤ × ℤ → ℂ := fun nr ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.2 * b)) with hAdef
  set W : ℤ × ℤ → ℂ := fun nr ↦ 2 * π * I * (nr.1 + nr.2 * a) with hWdef
  have hterm : ∀ (nr : ℤ × ℤ) (t : ℂ),
      jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * t + nr.2 * (a * t + b))) =
        A nr * cexp (W nr * t) := by
    intro nr t
    simp only [hAdef, hWdef]
    rw [mul_assoc (jc d nr.1 nr.2), ← Complex.exp_add]
    congr 2
    ring
  have hterm' : ∀ (nr : ℤ × ℤ) (t : ℂ),
      jc d nr.1 nr.2 * (2 * π * I * (nr.1 + nr.2 * a)) *
        cexp (2 * π * I * (nr.1 * t + nr.2 * (a * t + b))) = A nr * W nr * cexp (W nr * t) := by
    intro nr t
    rw [mul_right_comm, hterm nr t]
    simp only [hWdef]
    ring
  set R : ℝ := t₀.im / 2 with hR
  have hR0 : 0 < R := by positivity
  set c : ℝ := (a * t₀ + b).im with hc
  have hτ1 : 0 < ((((t₀.im - R : ℝ)) : ℂ) * I).im := by simp [hR]; linarith
  have h1 := summable_norm_jc hexp hτ1 (((c - R * ‖a‖ : ℝ) : ℂ) * I)
  have h2 := summable_norm_jc hexp hτ1 (((c + R * ‖a‖ : ℝ) : ℂ) * I)
  have key : Summable fun nr ↦ ‖A nr‖ * Real.exp ((W nr * t₀).re + R * ‖W nr‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nr ↦ ?_) (h1.add h2)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one]
    by_cases hj : jc d nr.1 nr.2 = 0
    · simp only [hAdef, hj, zero_mul, norm_zero]
      positivity
    have hn : (0 : ℝ) ≤ nr.1 := by exact_mod_cast nonneg_of_jc_ne_zero hneg hj
    have hA : ‖A nr‖ = ‖jc d nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.2 * b.im))) := by
      simp only [hAdef]
      rw [norm_mul, Complex.norm_exp]
      congr 2
      simp [Complex.mul_re, Complex.mul_im]
    have hWre : (W nr * t₀).re = -(2 * π * (nr.1 * t₀.im + nr.2 * (a * t₀).im)) := by
      simp only [hWdef]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have hWn : ‖W nr‖ ≤ 2 * π * (nr.1 + |(nr.2 : ℝ)| * ‖a‖) := by
      simp only [hWdef]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast, abs_of_nonneg hn]
    have hcim : c = (a * t₀).im + b.im := by rw [hc, Complex.add_im]
    rw [hA, mul_assoc, ← Real.exp_add, hWre]
    set E : ℝ := -(2 * π * (nr.1 * (t₀.im - R) + nr.2 * c)) + 2 * π * R * ‖a‖ * |(nr.2 : ℝ)|
    have hE : -(2 * π * (nr.2 * b.im)) +
        (-(2 * π * (nr.1 * t₀.im + nr.2 * (a * t₀).im)) + R * ‖W nr‖) ≤ E := by
      have := mul_le_mul_of_nonneg_left hWn hR0.le
      simp only [E, hcim]
      nlinarith
    calc ‖jc d nr.1 nr.2‖ * Real.exp (-(2 * π * (nr.2 * b.im)) +
          (-(2 * π * (nr.1 * t₀.im + nr.2 * (a * t₀).im)) + R * ‖W nr‖))
        ≤ ‖jc d nr.1 nr.2‖ * Real.exp E := by gcongr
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
  have hsum : (∑' nr : ℤ × ℤ, jc d nr.1 nr.2 * (2 * π * I * (nr.1 + nr.2 * a)) *
        cexp (2 * π * I * (nr.1 * t₀ + nr.2 * (a * t₀ + b)))) =
      ∑' nr, A nr * W nr * cexp (W nr * t₀) := tsum_congr fun nr ↦ hterm' nr t₀
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(Complex.continuous_im.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi).mem_nhds
      (show t₀ ∈ Complex.im ⁻¹' Set.Ioi 0 from ht₀)] with t (ht : 0 < t.im)
    rw [← (hexp t ht (a * t + b)).tsum_eq]
    exact tsum_congr fun nr ↦ hterm nr t
  · exact hs.congr fun nr ↦ (hterm' nr t₀).symm

end Affine

/-! ## `∂_τ`, and the derivative along `z = wτ` -/

section Tau

variable {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}

/-- `∂_τ f = Σ c(n, r)·2πin·e(nτ + rz)`. -/
noncomputable def jT (d : ℤ → ℂ) (τ z : ℂ) : ℂ :=
  ∑' nr : ℤ × ℤ, jc d nr.1 nr.2 * (2 * π * I * nr.1) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))

variable (hneg : ∀ N < 0, d N = 0)
  (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
include hneg hexp

theorem hasDerivAt_jT {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasDerivAt (fun t ↦ f t z) (jT d τ z) τ := by
  have h := (hasDerivAt_affine hneg hexp hτ 0 z).1
  simp only [zero_mul, zero_add, mul_zero, add_zero] at h
  exact h

theorem summable_jT {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun nr : ℤ × ℤ ↦
      jc d nr.1 nr.2 * (2 * π * I * nr.1) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) := by
  have h := (hasDerivAt_affine hneg hexp hτ 0 z).2
  simp only [zero_mul, zero_add, mul_zero, add_zero] at h
  exact h

omit hneg hexp in
theorem jG_term (τ z : ℂ) (nr : ℤ × ℤ) :
    jA d τ nr * jW nr * cexp (jW nr * z) =
      jc d nr.1 nr.2 * (2 * π * I * nr.2) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) := by
  unfold jA jW
  rw [show 2 * π * I * (nr.1 * τ + nr.2 * z) = 2 * π * I * (nr.1 * τ) + 2 * π * I * nr.2 * z by
    ring, Complex.exp_add]
  ring

omit hneg in
theorem summable_jG {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun nr : ℤ × ℤ ↦
      jc d nr.1 nr.2 * (2 * π * I * nr.2) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) :=
  (summable_of_expSummable (expSummable_jA hexp hτ).mul_w z).congr fun nr ↦ jG_term τ z nr

omit hneg hexp in
theorem jG_eq {τ : ℂ} (z : ℂ) :
    jG d τ z = ∑' nr : ℤ × ℤ,
      jc d nr.1 nr.2 * (2 * π * I * nr.2) * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) :=
  tsum_congr fun nr ↦ jG_term τ z nr

/-- **The derivative along `z = wτ`**: `d/dt f(t, wt) = ∂_τ f + w ∂_z f`. -/
theorem hasDerivAt_along {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    HasDerivAt (fun t ↦ f t (w * t)) (jT d τ (w * τ) + w * jG d τ (w * τ)) τ := by
  have h := (hasDerivAt_affine hneg hexp hτ w 0).1
  simp only [add_zero] at h
  convert h using 1
  rw [jT, jG_eq, ← tsum_mul_left, ← (summable_jT hneg hexp hτ _).tsum_add
    ((summable_jG hexp hτ _).mul_left w)]
  exact tsum_congr fun nr ↦ by ring

end Tau

/-! ## The anomaly of the heat operator -/

section Anomaly

variable {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ} {k : ℤ}

theorem hasDerivAt_neg_one_div {τ : ℂ} (hτ0 : τ ≠ 0) :
    HasDerivAt (fun t : ℂ ↦ -1 / t) ((τ ^ 2)⁻¹) τ := by
  have h := (hasDerivAt_inv hτ0).neg
  rw [neg_neg] at h
  convert h using 1
  funext t
  show -1 / t = -t⁻¹
  rw [neg_div, one_div]

variable (hneg : ∀ N < 0, d N = 0)
  (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
  (hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    f (-1 / τ) (z / τ) = τ ^ k * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z)
include hneg hexp hS

/-- **The `τ`-derivative of the `S`-law**, along `z = wτ`: from
`f(−1/t, w) = tᵏ e(w²t) f(t, wt)`. -/
theorem S_law_dtau {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jT d (-1 / τ) w * (τ ^ 2)⁻¹ =
      (k * τ ^ (k - 1) * cexp (2 * π * I * (w ^ 2 * τ)) +
        τ ^ k * (cexp (2 * π * I * (w ^ 2 * τ)) * (2 * π * I * w ^ 2))) * f τ (w * τ) +
      τ ^ k * cexp (2 * π * I * (w ^ 2 * τ)) * (jT d τ (w * τ) + w * jG d τ (w * τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hL := (hasDerivAt_jT hneg hexp (im_neg_inv_pos hτ) w).comp τ (hasDerivAt_neg_one_div hτ0)
  have he : HasDerivAt (fun t : ℂ ↦ cexp (2 * π * I * (w ^ 2 * t)))
      (cexp (2 * π * I * (w ^ 2 * τ)) * (2 * π * I * w ^ 2)) τ := by
    have h1 := ((hasDerivAt_id τ).const_mul (w ^ 2)).const_mul (2 * π * I)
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
/-- **The second `z`-derivative of the `S`-law**. -/
theorem S_law_dzz {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jH d (-1 / τ) (z / τ) * (1 / τ) * (1 / τ) =
      τ ^ k * cexp (2 * π * I * (z ^ 2 / τ)) *
        ((2 * π * I * (2 * z / τ)) ^ 2 * f τ z + 2 * π * I * (2 / τ) * f τ z +
          2 * (2 * π * I * (2 * z / τ)) * jG d τ z + jH d τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ' := im_neg_inv_pos hτ
  set E : ℂ → ℂ := fun z ↦ cexp (2 * π * I * (z ^ 2 / τ)) with hE
  set c : ℂ → ℂ := fun z ↦ 2 * π * I * (2 * z / τ) with hc
  have hEd : ∀ z, HasDerivAt E (E z * c z) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℂ ↦ 2 * π * I * (z ^ 2 / τ)) (2 * π * I * (2 * z / τ)) z := by
      have := ((hasDerivAt_pow 2 z).div_const τ).const_mul (2 * π * I)
      convert this using 1
      push_cast; ring
    exact h1.cexp
  have hcd : ∀ z, HasDerivAt c (2 * π * I * (2 / τ)) z := by
    intro z
    have := (((hasDerivAt_id z).const_mul 2).div_const τ).const_mul (2 * π * I)
    simp only [id, mul_one] at this
    exact this
  have hdiv : ∀ z, HasDerivAt (fun z : ℂ ↦ z / τ) (1 / τ) z := fun z ↦ by
    simpa using (hasDerivAt_id z).div_const τ
  have hfirst : ∀ z, jG d (-1 / τ) (z / τ) * (1 / τ) =
      τ ^ k * (E z * c z * f τ z + E z * jG d τ z) := by
    intro z
    have hL := (hasDerivAt_f hexp hτ' (z / τ)).comp z (hdiv z)
    have hR := (((hEd z).mul (hasDerivAt_f hexp hτ z))).const_mul (τ ^ k)
    have heq : (f (-1 / τ) ∘ fun z : ℂ ↦ z / τ) = fun z ↦ τ ^ k * (E z * f τ z) := by
      funext z
      simp only [Function.comp_apply, hS τ hτ z, hE]
      ring
    rw [heq] at hL
    exact hL.unique hR
  have hL := ((hasDerivAt_jG hexp hτ' (z / τ)).comp z (hdiv z)).mul_const (1 / τ)
  have hR := ((((hEd z).mul (hcd z)).mul (hasDerivAt_f hexp hτ z)).add
    ((hEd z).mul (hasDerivAt_jG hexp hτ z))).const_mul (τ ^ k)
  have heq : (fun z ↦ jG d (-1 / τ) (z / τ) * (1 / τ)) =
      fun z ↦ τ ^ k * (E z * c z * f τ z + E z * jG d τ z) := funext hfirst
  have key := (heq ▸ hL).unique hR
  rw [key, Pi.mul_apply]
  simp only [hE, hc]
  ring

/-- **The anomaly of the heat operator** `L = 8πi∂_τ − ∂_z²` (index one): for `f` with the `S`-law
of weight `k`,
`(Lf)(−1/τ, z/τ) = τ^{k+2} e(z²/τ)·(Lf(τ, z) + 4πi(2k − 1)/τ · f(τ, z))`. -/
theorem heat_S_law {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    8 * π * I * jT d (-1 / τ) (z / τ) - jH d (-1 / τ) (z / τ) =
      τ ^ (k + 2) * cexp (2 * π * I * (z ^ 2 / τ)) *
        (8 * π * I * jT d τ z - jH d τ z + 4 * π * I * (2 * k - 1) / τ * f τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hA := S_law_dtau hneg hexp hS hτ (z / τ)
  rw [show z / τ * τ = z by field_simp, show (z / τ) ^ 2 * τ = z ^ 2 / τ by field_simp] at hA
  have hH := S_law_dzz hexp hS hτ z
  have hT' : jT d (-1 / τ) (z / τ) = τ ^ 2 * (jT d (-1 / τ) (z / τ) * (τ ^ 2)⁻¹) := by
    field_simp
  have hH' : jH d (-1 / τ) (z / τ) = τ ^ 2 * (jH d (-1 / τ) (z / τ) * (1 / τ) * (1 / τ)) := by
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

/-! ## The modified heat operator on coefficient functions -/

section Coefficients

variable {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}

/-- The heat operator on discriminant functions: `L = 8πi∂_τ − ∂_z²` multiplies
`c(n, r) = d(4n − r²)` by `−4π²(4n − r²)`. -/
noncomputable def heatCoef (d : ℤ → ℂ) (N : ℤ) : ℂ := -(4 * π ^ 2 * N) * d N

/-- Multiplication by `Σ aᵢqⁱ` on discriminant functions: `N ↦ Σᵢ aᵢ d(N − 4i)`. -/
noncomputable def jmul (a : ℕ → ℂ) (d : ℤ → ℂ) (N : ℤ) : ℂ :=
  ∑ i ∈ Finset.range (N.toNat + 1), a i * d (N - 4 * i)

/-- `JacobiMul.mulCoef` (the product of `Σ aᵢqⁱ` with `Σ c(n, r)qⁿζʳ`) on discriminant
functions. -/
theorem mulCoef_jc (hneg : ∀ N < 0, d N = 0) (a : ℕ → ℂ) (n r : ℤ) :
    JacobiMul.mulCoef a (fun n r ↦ jc d n r) n r = jc (jmul a d) n r := by
  unfold JacobiMul.mulCoef jc jmul
  have hg : ∀ i ∈ Finset.range (n.toNat + 1),
      a i * d (4 * (n - i) - r ^ 2) = a i * d (4 * n - r ^ 2 - 4 * i) := fun i _ ↦ by
    congr 2; ring
  rw [Finset.sum_congr rfl hg]
  have hr := sq_nonneg r
  set g : ℕ → ℂ := fun i ↦ a i * d (4 * n - r ^ 2 - 4 * i)
  have e1 := Finset.sum_subset (f := g)
    (Finset.range_subset_range.mpr
      (show n.toNat + 1 ≤ n.toNat + (4 * n - r ^ 2).toNat + 1 by omega)) fun i _ hni ↦ by
        rw [Finset.mem_range, not_lt] at hni
        simp only [g]
        rw [hneg _ (by omega), mul_zero]
  have e2 := Finset.sum_subset (f := g)
    (Finset.range_subset_range.mpr
      (show (4 * n - r ^ 2).toNat + 1 ≤ n.toNat + (4 * n - r ^ 2).toNat + 1 by omega))
      fun i _ hni ↦ by
        rw [Finset.mem_range, not_lt] at hni
        simp only [g]
        rw [hneg _ (by omega), mul_zero]
  exact e1.trans e2.symm

theorem jmul_neg (hneg : ∀ N < 0, d N = 0) (a : ℕ → ℂ) {N : ℤ} (hN : N < 0) :
    jmul a d N = 0 := by
  unfold jmul
  rw [show N.toNat = 0 by omega]
  simp [hneg N hN]

theorem discSupported_jmul (h4 : DiscSupported d) (a : ℕ → ℂ) : DiscSupported (jmul a d) := by
  intro N hN
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [h4 _ (by omega), mul_zero]

theorem jmul_zero (a : ℕ → ℂ) (d : ℤ → ℂ) : jmul a d 0 = a 0 * d 0 := by
  simp [jmul]

variable (hneg : ∀ N < 0, d N = 0)
  (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
include hneg hexp

/-- **`L = 8πi∂_τ − ∂_z²` on the expansion**: coefficients `heatCoef d`. -/
theorem hasSum_heat {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ jc (heatCoef d) nr.1 nr.2 *
        cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (8 * π * I * jT d τ z - jH d τ z) := by
  have hT : HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * (2 * π * I * nr.1) *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (jT d τ z) := (summable_jT hneg hexp hτ z).hasSum
  have hH : HasSum (fun nr : ℤ × ℤ ↦ jA d τ nr * jW nr * jW nr * cexp (jW nr * z)) (jH d τ z) :=
    (summable_of_expSummable (expSummable_jA hexp hτ).mul_w.mul_w z).hasSum
  convert (hT.mul_left (8 * π * I)).sub hH using 1
  funext nr
  unfold jA jW
  unfold jc heatCoef
  rw [show 2 * π * I * (nr.1 * τ + nr.2 * z) = 2 * π * I * (nr.1 * τ) + 2 * π * I * nr.2 * z by
    ring, Complex.exp_add]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **`E₂·f` on the expansion**: coefficients `jmul cE2 d`. -/
theorem hasSum_E2_mul {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ jc (jmul S56.cE2 d) nr.1 nr.2 *
        cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (E2c τ * f τ z) := by
  have h := JacobiMul.hasSum_mulCoef (c := fun n r ↦ jc d n r)
    (fun n r hn ↦ hneg _ (by nlinarith [sq_nonneg r])) (hasSum_E2c hτ) (hexp τ hτ z)
  simpa only [mulCoef_jc hneg] using h

end Coefficients

/-- The constant `β = 2π²(2k − 1)/3` of the modified heat operator `L + βE₂` (index one). -/
noncomputable def heatBeta (k : ℤ) : ℂ := 2 * π ^ 2 * (2 * k - 1) / 3

/-- **The modified heat operator** `L_k = 8πi∂_τ − ∂_z² + βE₂` on discriminant functions. -/
noncomputable def modHeatCoef (k : ℤ) (d : ℤ → ℂ) : ℤ → ℂ :=
  heatCoef d + heatBeta k • jmul S56.cE2 d

theorem modHeatCoef_zero (k : ℤ) (d : ℤ → ℂ) : modHeatCoef k d 0 = heatBeta k * d 0 := by
  simp [modHeatCoef, heatCoef, jmul_zero, S56.cE2]

/-- **`L_k` maps `J_{k,1}` to `J_{k+2,1}`**: the `E₂`-correction cancels the anomaly
`4πi(2k − 1)/τ` of the heat operator, since `E₂(−1/τ) = τ²E₂(τ) − 6iτ/π` and
`6β/π = 4π(2k − 1)`. -/
theorem modHeatCoef_mem {k : ℤ} {d : ℤ → ℂ} (hd : d ∈ JacobiFourOne.jacobiOneCoeffs k) :
    modHeatCoef k d ∈ JacobiFourOne.jacobiOneCoeffs (k + 2) := by
  obtain ⟨hneg, h4, f, hexp, hS⟩ := hd
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_,
    fun τ z ↦ 8 * π * I * jT d τ z - jH d τ z + heatBeta k * (E2c τ * f τ z),
    fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
  · simp [modHeatCoef, heatCoef, hneg N hN, jmul_neg hneg _ hN]
  · simp [modHeatCoef, heatCoef, h4 N hN, discSupported_jmul h4 _ N hN]
  · convert (hasSum_heat hneg hexp hτ z).add ((hasSum_E2_mul hneg hexp hτ z).mul_left (heatBeta k))
      using 1
    funext nr
    simp only [jc, modHeatCoef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    beta_reduce
    rw [heat_S_law hneg hexp hS hτ z, E2c_S hτ, hS τ hτ z, zpow_add₀ hτ0]
    unfold heatBeta
    field_simp
    ring

/-! ## `E_{6,1}` and `dim J_{k,1}` for every even `k ≥ 4` -/

section SixOne

open LatticeJacobi JacobiFourOne

/-- The discriminant function of `E_{4,1}` (the `E₈` root line; `JacobiFourOne`). -/
noncomputable def eFourOne : ℤ → ℂ :=
  indexOneC fun n r ↦ (lineCoef e8 exists_root_e8.choose n r : ℂ)

theorem eFourOne_mem : eFourOne ∈ jacobiOneCoeffs 4 := by
  obtain ⟨hα, h2⟩ := exists_root_e8.choose_spec
  exact indexOneC_mem_jacobiOneCoeffs (e8LineJacobi hα (m := 1) (by rw [h2]; norm_num))
    fun τ hτ z ↦ hasSum_e8Line hα hτ z

theorem eFourOne_zero : eFourOne 0 = 1 := by
  rw [eFourOne, JacobiMul.indexOneC_zero, lineCoef_e8_zero_zero exists_root_e8.choose_spec.1]
  simp

/-- **`E_{6,1} = (3/(14π²))·(L + (14π²/3)E₂)E_{4,1}`**, on discriminant functions. -/
noncomputable def eSixOne : ℤ → ℂ := (3 / (14 * π ^ 2) : ℂ) • modHeatCoef 4 eFourOne

theorem eSixOne_mem : eSixOne ∈ jacobiOneCoeffs 6 := by
  have h := modHeatCoef_mem eFourOne_mem
  rw [show (4 : ℤ) + 2 = 6 by norm_num] at h
  exact (jacobiOneCoeffs 6).smul_mem _ h

theorem eSixOne_zero : eSixOne 0 = 1 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [eSixOne, Pi.smul_apply, modHeatCoef_zero, eFourOne_zero, heatBeta, smul_eq_mul]
  field_simp
  norm_num

/-- **The coefficients of `E_{6,1}`**: `e₆(N) = −(6/7)·N·e₄(N) + Σᵢ cE2(i)·e₄(N − 4i)`, with
`E₂ = Σ cE2(i)qⁱ = 1 − 24Σσ(i)qⁱ`. -/
theorem eSixOne_apply (N : ℤ) :
    eSixOne N = -(6 / 7 * N) * eFourOne N + jmul S56.cE2 eFourOne N := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [eSixOne, modHeatCoef, heatCoef, heatBeta, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

/-- **`J_{6,1} = ℂ·E_{6,1}`**: `dim M₆ + dim S₈ = 1`. -/
theorem jacobiSixOne_eq {d : ℤ → ℂ} (hd : d ∈ jacobiOneCoeffs 6) : d = d 0 • eSixOne := by
  have hc := sub_smul_mem_jacobiCuspCoeffs hd eSixOne_mem eSixOne_zero
  have : FiniteDimensional ℂ (jacobiCuspCoeffs 6) :=
    inferInstanceAs (FiniteDimensional ℂ (jacobiCuspCoeffs ((6 : ℕ) : ℤ)))
  have h0 : Module.finrank ℂ (jacobiCuspCoeffs 6) = 0 := finrank_jacobiCuspCoeffs (k := 6) ⟨3, rfl⟩
  rw [Submodule.finrank_eq_zero] at h0
  rw [h0, Submodule.mem_bot] at hc
  exact (sub_eq_zero.mp hc)

/-- **`dim J_{k,1} = dim M_k + dim S_{k+2}`** for every even `k ≥ 4` (Eichler–Zagier, Theorem
3.5 `[memory]`); `JacobiFourOne.finrank_jacobiOneCoeffs` had `k ≠ 6`, and `E_{6,1}` fills it. -/
theorem finrank_jacobiOneCoeffs_even {k : ℕ} (hk : Even k) (h4 : 4 ≤ k) :
    Module.finrank ℂ (jacobiOneCoeffs k) = levelOneDimM k + levelOneDimS (k + 2) := by
  by_cases h6 : k = 6
  · subst h6
    have hm : eSixOne ∈ jacobiOneCoeffs ((6 : ℕ) : ℤ) := eSixOne_mem
    rw [LinearEquiv.finrank_eq (splitEquiv hm eSixOne_zero), Module.finrank_prod,
      Module.finrank_self, finrank_jacobiCuspCoeffs hk]
    rfl
  · exact finrank_jacobiOneCoeffs hk h4 h6

end SixOne

end TauTrack.Braiding.HeatOperator
