/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.KCert

/-!
# The kernel `K₃(y) = ∫₁^∞ log³ t · e^{−yt} dt` of the third derivative

For a weight-2 cusp form of root number `−1` whose `L`-function has a double zero at the centre,
`Λ_N‴(1) = 2 Σ aₘ K₃(m x)`, `x = 2π/√N` (`ThirdDeriv.lean`). This file treats `K₃` as
`BSDLadder/Rank389Integrals.lean` and `RankTwoTwist/KCert.lean` treat
`K(y) = ∫₁^∞ log² t · e^{−yt} dt`. Integration by parts gives the closed form

  `∫ₐ^b (α + βt)³ e^{−yt} dt = e^{−ya} Q(a) − e^{−yb} Q(b)`,
  `Q(t) = ℓ³/y + 3βℓ²/y² + 6β²ℓ/y³ + 6β³/y⁴`,  `ℓ = α + βt`

(`integral_cub_mul_exp_interval`; on `[a, ∞)` when `α + βt ≥ 0` there,
`integral_Ioi_cub_mul_exp`).

* `K3_le_tangent`, `K3_le_crude`: **the tangent bound** `K₃(y) ≤ e^{−y} Q(1)` with
  `α = log a − 1`, `β = 1/a`, from `0 ≤ log t ≤ log a − 1 + t/a`; at `a = 1`,
  **`K₃(y) ≤ 6 e^{−y}/y⁴`**.
* `summable_c_mul_K3`, `tailK3_ge`: for coefficients `|aₘ| ≤ C m²`, the series `Σ aₘ K₃(m x)`
  converges absolutely, and **the tail `m > M` is at least
  `−(6C/x⁴) e^{−(M+1)x}/((M + 1)²(1 − e^{−x}))`**.

Classically `K₃(y) = (6/y)·G₃(y)` with `G₃(y) = ½ ∫₁^∞ e^{−yt} log² t dt/t` the function of
J. Buhler, B. Gross and D. Zagier (Math. Comp. 44 (1985)) and of J. Cremona (*Algorithms for
modular elliptic curves*, §2.13), by one integration by parts.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open TauTrack.BSDLadder.Rank389 (tendsto_pow_mul_exp_neg_mul)
open TauTrack.TwistFamily.DerivSeries (c_zero_of_bound C_nonneg_of_bound)

noncomputable section

namespace TauTrack.RankThree

/-- `K₃(y) = ∫₁^∞ log³ t · e^{−yt} dt`. -/
def K3 (y : ℝ) : ℝ := ∫ t in Ioi 1, log t ^ 3 * exp (-y * t)

/-! ### The closed form for `(α + βt)³ e^{−yt}` -/

/-- `Q(t) = ℓ³/y + 3βℓ²/y² + 6β²ℓ/y³ + 6β³/y⁴`, `ℓ = α + βt`. -/
def cubQ (α β y t : ℝ) : ℝ :=
  (α + β * t) ^ 3 / y + 3 * β * (α + β * t) ^ 2 / y ^ 2 + 6 * β ^ 2 * (α + β * t) / y ^ 3 +
    6 * β ^ 3 / y ^ 4

/-- The primitive `−e^{−yt} Q(t)` of `(α + βt)³ e^{−yt}`. -/
def cubPrimitive (α β y t : ℝ) : ℝ := -exp (-y * t) * cubQ α β y t

theorem hasDerivAt_cubPrimitive (α β : ℝ) {y : ℝ} (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (cubPrimitive α β y) ((α + β * t) ^ 3 * exp (-y * t)) t := by
  have hg : HasDerivAt (fun t ↦ α + β * t) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add α
  have hQ : HasDerivAt (cubQ α β y)
      ((3 : ℕ) * (α + β * t) ^ (3 - 1) * β / y +
        3 * β * ((2 : ℕ) * (α + β * t) ^ (2 - 1) * β) / y ^ 2 + 6 * β ^ 2 * β / y ^ 3) t := by
    have h := ((((hg.pow 3).div_const y).add (((hg.pow 2).const_mul (3 * β)).div_const (y ^ 2))).add
      ((hg.const_mul (6 * β ^ 2)).div_const (y ^ 3))).add_const (6 * β ^ 3 / y ^ 4)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [cubQ, Pi.add_apply, Pi.pow_apply]
  have h := (TauTrack.BSDLadder.Rank37.hasDerivAt_exp_neg_mul y t).neg.mul hQ
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · simp only [cubQ, Pi.neg_apply]
    field_simp
    push_cast
    ring
  · simp [cubPrimitive]

theorem tendsto_cubPrimitive (α β : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (cubPrimitive α β y) atTop (𝓝 0) := by
  have h3 := (tendsto_pow_mul_exp_neg_mul 3 hy).mul_const (β ^ 3 / y ^ 4)
  have h2 := (tendsto_pow_mul_exp_neg_mul 2 hy).mul_const
    (3 * α * β ^ 2 / y ^ 3 + 3 * β ^ 3 / y ^ 4)
  have h1 := (tendsto_pow_mul_exp_neg_mul 1 hy).mul_const
    (3 * α ^ 2 * β / y ^ 2 + 6 * α * β ^ 2 / y ^ 3 + 6 * β ^ 3 / y ^ 4)
  have h0 := (tendsto_pow_mul_exp_neg_mul 0 hy).mul_const
    (α ^ 3 / y + 3 * β * α ^ 2 / y ^ 2 + 6 * β ^ 2 * α / y ^ 3 + 6 * β ^ 3 / y ^ 4)
  have h := (((h3.add h2).add h1).add h0).neg
  simp only [zero_mul, add_zero, neg_zero] at h
  refine h.congr fun t ↦ ?_
  simp only [cubPrimitive, cubQ]
  field_simp
  ring

/-- **`∫ₐᵇ (α + βt)³ e^{−yt} dt = e^{−ya} Q(a) − e^{−yb} Q(b)`.** -/
theorem integral_cub_mul_exp_interval (α β : ℝ) {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    ∫ t in a..b, (α + β * t) ^ 3 * exp (-y * t) =
      exp (-y * a) * cubQ α β y a - exp (-y * b) * cubQ α β y b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_cubPrimitive α β hy.ne' t) ((by fun_prop : Continuous fun t : ℝ ↦
      (α + β * t) ^ 3 * exp (-y * t)).intervalIntegrable a b), cubPrimitive, cubPrimitive]
  ring

theorem cub_mul_exp_nonneg {α β y a t : ℝ} (hnn : ∀ s, a < s → 0 ≤ α + β * s) (ht : a < t) :
    0 ≤ (α + β * t) ^ 3 * exp (-y * t) :=
  mul_nonneg (pow_nonneg (hnn t ht) 3) (exp_pos _).le

theorem integrableOn_cub_mul_exp {α β y a : ℝ} (hy : 0 < y)
    (hnn : ∀ t, a < t → 0 ≤ α + β * t) :
    IntegrableOn (fun t ↦ (α + β * t) ^ 3 * exp (-y * t)) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_cubPrimitive α β hy.ne' a).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_cubPrimitive α β hy.ne' t) (fun _ ht ↦ cub_mul_exp_nonneg hnn ht)
    (tendsto_cubPrimitive α β hy)

/-- **`∫ₐ^∞ (α + βt)³ e^{−yt} dt = e^{−ya} Q(a)`** when `α + βt ≥ 0` on `(a, ∞)`. -/
theorem integral_Ioi_cub_mul_exp {α β y a : ℝ} (hy : 0 < y) (hnn : ∀ t, a < t → 0 ≤ α + β * t) :
    ∫ t in Ioi a, (α + β * t) ^ 3 * exp (-y * t) = exp (-y * a) * cubQ α β y a := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_cubPrimitive α β hy.ne' a).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_cubPrimitive α β hy.ne' t) (fun _ ht ↦ cub_mul_exp_nonneg hnn ht)
    (tendsto_cubPrimitive α β hy), cubPrimitive]
  ring

/-! ### The kernel -/

theorem log_cube_mul_exp_nonneg (y : ℝ) {t : ℝ} (ht : 1 ≤ t) : 0 ≤ log t ^ 3 * exp (-y * t) :=
  mul_nonneg (pow_nonneg (log_nonneg ht) 3) (exp_pos _).le

theorem continuousOn_log_cube_mul_exp (y : ℝ) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ContinuousOn (fun t ↦ log t ^ 3 * exp (-y * t)) s := by
  refine ContinuousOn.mul ((continuousOn_log.mono fun t ht ↦ ?_).pow 3) (by fun_prop)
  simp only [mem_compl_iff, mem_singleton_iff]
  exact (hs ht).out.ne'

theorem intervalIntegrable_log_cube_mul_exp (y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t ↦ log t ^ 3 * exp (-y * t)) volume a b := by
  refine (continuousOn_log_cube_mul_exp y fun t ht ↦ ?_).intervalIntegrable
  rcases ht with ⟨h1, -⟩
  exact lt_of_lt_of_le (lt_min ha hb) h1

/-- **The tangent comparison**: `0 ≤ log t ≤ log a − 1 + t/a` for `t ≥ 1`, `a > 0`, cubed. -/
theorem log_cube_le_tangent {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    log t ^ 3 ≤ (log a - 1 + a⁻¹ * t) ^ 3 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h := log_le_sub_one_of_pos (div_pos ht0 ha)
  rw [log_div ht0.ne' ha.ne'] at h
  have h0 : 0 ≤ log t := log_nonneg ht
  exact pow_le_pow_left₀ h0 (by rw [inv_mul_eq_div]; linarith) 3

theorem tangent_nonneg {a t : ℝ} (ha : 0 < a) (ht : 1 < t) : 0 ≤ log a - 1 + a⁻¹ * t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have h := log_le_sub_one_of_pos (div_pos ht0 ha)
  rw [log_div ht0.ne' ha.ne'] at h
  have h0 : 0 ≤ log t := log_nonneg ht.le
  rw [inv_mul_eq_div]
  linarith

theorem integrableOn_K3 {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t ↦ log t ^ 3 * exp (-y * t)) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_cub_mul_exp hy (α := log 1 - 1) (β := (1 : ℝ)⁻¹)
      fun t ht ↦ tangent_nonneg one_pos ht)
    ((continuousOn_log_cube_mul_exp y fun t ht ↦ zero_lt_one.trans ht.out).aestronglyMeasurable
      measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (log_cube_mul_exp_nonneg y ht.out.le)]
  exact mul_le_mul_of_nonneg_right (log_cube_le_tangent one_pos ht.out.le) (exp_pos _).le

theorem K3_nonneg (y : ℝ) : 0 ≤ K3 y :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ log_cube_mul_exp_nonneg y (le_of_lt ht)

/-- **The tangent bound**: `K₃(y) ≤ e^{−y} Q(1)` with `α = log a − 1`, `β = 1/a`. -/
theorem K3_le_tangent {y a : ℝ} (hy : 0 < y) (ha : 0 < a) :
    K3 y ≤ exp (-y) * cubQ (log a - 1) a⁻¹ y 1 := by
  have hnn : ∀ t, (1 : ℝ) < t → 0 ≤ log a - 1 + a⁻¹ * t := fun t ht ↦ tangent_nonneg ha ht
  rw [show -y = -y * 1 by ring, ← integral_Ioi_cub_mul_exp hy hnn, K3]
  exact setIntegral_mono_on (integrableOn_K3 hy) (integrableOn_cub_mul_exp hy hnn)
    measurableSet_Ioi fun t ht ↦
      mul_le_mul_of_nonneg_right (log_cube_le_tangent ha ht.out.le) (exp_pos _).le

/-- **`K₃(y) ≤ 6 e^{−y}/y⁴`** (the tangent at `a = 1`, i.e. `log t ≤ t − 1`). -/
theorem K3_le_crude {y : ℝ} (hy : 0 < y) : K3 y ≤ 6 * exp (-y) / y ^ 4 := by
  refine (K3_le_tangent hy one_pos).trans_eq ?_
  simp only [cubQ, log_one, inv_one]
  ring

/-! ### The series `Σ aₘ K₃(m x)` -/

variable {x : ℝ} {c : ℕ → ℝ} {C : ℝ}

/-- `|aₘ| K₃(m x) ≤ (6C/x⁴) (e^{−x})^m / m²` for `m ≥ 1`. -/
theorem abs_c_mul_K3_le_div (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) {m : ℕ}
    (hm : 1 ≤ m) : |c m| * K3 (m * x) ≤ 6 * C / x ^ 4 * exp (-x) ^ m / (m : ℝ) ^ 2 := by
  have hC := C_nonneg_of_bound hb
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK := K3_le_crude (mul_pos hm0 hx)
  have he : exp (-(m * x)) = exp (-x) ^ m := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  calc |c m| * K3 (m * x) ≤ C * (m : ℝ) ^ 2 * (6 * exp (-(m * x)) / (m * x) ^ 4) :=
        mul_le_mul (hb m) hK (K3_nonneg _) (by positivity)
    _ = 6 * C / x ^ 4 * exp (-x) ^ m / (m : ℝ) ^ 2 := by
        rw [he]
        field_simp

/-- `|aₘ| K₃(m x) ≤ (6C/x⁴) (e^{−x})^m` for every `m`. -/
theorem abs_c_mul_K3_le (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (m : ℕ) :
    |c m| * K3 (m * x) ≤ 6 * C / x ^ 4 * exp (-x) ^ m := by
  have hC := C_nonneg_of_bound hb
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [c_zero_of_bound hb, abs_zero, zero_mul]
    positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
  exact (abs_c_mul_K3_le_div hx hb hm).trans (div_le_self (by positivity) hm1)

theorem summable_geomK3 (hx : 0 < x) :
    Summable fun m : ℕ ↦ 6 * C / x ^ 4 * exp (-x) ^ m :=
  (summable_geometric_of_lt_one (exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left _

/-- The terms `aₘ K₃(m x)` are absolutely summable. -/
theorem summable_c_mul_K3 (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    Summable fun m : ℕ ↦ c m * K3 (m * x) :=
  (summable_geomK3 hx).of_norm_bounded fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K3_nonneg _)]
    exact abs_c_mul_K3_le hx hb m

/-- **The tail `m > M` is at least `−(6C/x⁴) e^{−(M+1)x}/((M + 1)²(1 − e^{−x}))`.** -/
theorem tailK3_ge (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (M : ℕ) :
    -(6 * C / x ^ 4 * exp (-x) ^ (M + 1) / (((M : ℝ) + 1) ^ 2 * (1 - exp (-x)))) ≤
      ∑' i : ℕ, c (i + (M + 1)) * K3 (((i + (M + 1) : ℕ) : ℝ) * x) := by
  have hC := C_nonneg_of_bound hb
  have hq0 : 0 ≤ exp (-x) := (exp_pos _).le
  have hq1 : exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hM0 : (0 : ℝ) < M + 1 := by positivity
  set g : ℕ → ℝ := fun i ↦ 6 * C / x ^ 4 / ((M : ℝ) + 1) ^ 2 * exp (-x) ^ (M + 1) * exp (-x) ^ i
  have hg : Summable g := (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hs : Summable fun i : ℕ ↦ c (i + (M + 1)) * K3 (((i + (M + 1) : ℕ) : ℝ) * x) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ c m * K3 (m * x)) (M + 1)).2 (summable_c_mul_K3 hx hb)
  have hle : ∀ i : ℕ, -g i ≤ c (i + (M + 1)) * K3 (((i + (M + 1) : ℕ) : ℝ) * x) := fun i ↦ by
    have h1 := abs_c_mul_K3_le_div hx hb (m := i + (M + 1)) (by omega)
    have h2 := neg_abs_le (c (i + (M + 1)) * K3 (((i + (M + 1) : ℕ) : ℝ) * x))
    rw [abs_mul, abs_of_nonneg (K3_nonneg _)] at h2
    have h3 : 6 * C / x ^ 4 * exp (-x) ^ (i + (M + 1)) / (((i + (M + 1) : ℕ) : ℝ)) ^ 2 ≤ g i := by
      simp only [g]
      have hiM : (((M : ℝ) + 1) ^ 2)⁻¹ ≥ ((((i + (M + 1) : ℕ) : ℝ)) ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        apply pow_le_pow_left₀ hM0.le
        push_cast
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hP : 0 ≤ 6 * C / x ^ 4 * (exp (-x) ^ i * exp (-x) ^ (M + 1)) := by positivity
      rw [pow_add, div_eq_mul_inv, div_eq_mul_inv (6 * C / x ^ 4)]
      calc 6 * C / x ^ 4 * (exp (-x) ^ i * exp (-x) ^ (M + 1)) *
            ((((i + (M + 1) : ℕ) : ℝ)) ^ 2)⁻¹
          ≤ 6 * C / x ^ 4 * (exp (-x) ^ i * exp (-x) ^ (M + 1)) * (((M : ℝ) + 1) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hiM hP
        _ = _ := by ring
    linarith
  have hsum : ∑' i : ℕ, g i =
      6 * C / x ^ 4 * exp (-x) ^ (M + 1) / (((M : ℝ) + 1) ^ 2 * (1 - exp (-x))) := by
    simp only [g]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have : (1 : ℝ) - exp (-x) ≠ 0 := by linarith
    field_simp
  calc -(6 * C / x ^ 4 * exp (-x) ^ (M + 1) / (((M : ℝ) + 1) ^ 2 * (1 - exp (-x))))
      = ∑' i : ℕ, -g i := by rw [tsum_neg, hsum]
    _ ≤ _ := hg.neg.tsum_le_tsum hle hs

end TauTrack.RankThree
