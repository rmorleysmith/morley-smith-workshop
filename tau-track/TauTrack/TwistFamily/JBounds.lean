/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDLadder.Rank389Integrals

/-!
# Two-sided bounds for `J(y) = ∫₁^∞ log t · e^{−yt} dt` at small `y`

`J(y) = E₁(y)/y` is the kernel of the derivative series `Λ′(1) = 2 Σ aₙ J(n x)`, `x = 2π/√N`
(`BSDLadder/Rank37Integrals.lean`). For the levels `1088` and `1216` of the twists by `χ₋₈` the
argument `x ≈ 0.19` is small, and the crude bounds `e^{−y}/(y(y+1)) ≤ J(y) ≤ e^{−y}/y²` are too far
apart. This file compares `log` with its tangents and chords, as `Rank389Integrals.lean` does for
`log²`, using the closed form

  `∫ₐᵇ (α + βt) e^{−yt} dt = e^{−ya} Q(a) − e^{−yb} Q(b)`,  `Q(t) = (α + βt)/y + β/y²`.

* `J_le_tangent`: **for every `a > 0`, `J(y) ≤ e^{−y} ((log a − 1 + 1/a)/y + 1/(a y²))`** (the
  tangent `log t ≤ log a − 1 + t/a`; `a = 1 + 1/y` gives the classical `E₁(y) ≤ e^{−y} log(1 + 1/y)`).
* `le_J_chords`: **`J(y)` is at least the sum of the five chord pieces on `[2ᵏ, 2ᵏ⁺¹]`,
  `k = 0, …, 4`**, each in closed form, involving `log 2` only.
* `J_mul_le_of_bounds`, `le_J_of_bounds`: the same bounds in terms of rational enclosures
  `u ≤ 1/x ≤ u'`, `q ≤ e^{−x} ≤ q'`, `ℓ ≤ log 2 ≤ ℓ'`, ready for exact arithmetic.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open TauTrack.BSDLadder.Rank37 TauTrack.BSDLadder.Rank389

noncomputable section

namespace TauTrack.TwistFamily

/-! ### The closed form for `(α + βt) e^{−yt}` -/

/-- `Q(t) = (α + βt)/y + β/y²`. -/
def linQ (α β y t : ℝ) : ℝ := (α + β * t) / y + β / y ^ 2

/-- The primitive `−e^{−yt} Q(t)` of `(α + βt) e^{−yt}`. -/
def linPrimitive (α β y t : ℝ) : ℝ := -exp (-y * t) * linQ α β y t

theorem hasDerivAt_linPrimitive (α β : ℝ) {y : ℝ} (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (linPrimitive α β y) ((α + β * t) * exp (-y * t)) t := by
  have hg : HasDerivAt (fun t ↦ α + β * t) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add α
  have hQ : HasDerivAt (linQ α β y) (β / y) t := by
    have h := (hg.div_const y).add_const (β / y ^ 2)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [linQ]
  have h := (hasDerivAt_exp_neg_mul y t).neg.mul hQ
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · simp only [linQ, Pi.neg_apply]
    field_simp
    ring
  · simp [linPrimitive]

theorem tendsto_linPrimitive (α β : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (linPrimitive α β y) atTop (𝓝 0) := by
  have h := (((tendsto_pow_mul_exp_neg_mul 1 hy).mul_const (β / y ^ 2)).add
    ((tendsto_pow_mul_exp_neg_mul 0 hy).mul_const (α / y + β / y ^ 2))).neg
  simp only [zero_mul, add_zero, neg_zero] at h
  refine h.congr fun t ↦ ?_
  simp only [linPrimitive, linQ]
  field_simp
  ring

/-- **`∫ₐᵇ (α + βt) e^{−yt} dt = e^{−ya} Q(a) − e^{−yb} Q(b)`.** -/
theorem integral_lin_mul_exp_interval (α β : ℝ) {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    ∫ t in a..b, (α + β * t) * exp (-y * t) =
      exp (-y * a) * linQ α β y a - exp (-y * b) * linQ α β y b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_linPrimitive α β hy.ne' t) ((by fun_prop : Continuous fun t : ℝ ↦
      (α + β * t) * exp (-y * t)).intervalIntegrable a b), linPrimitive, linPrimitive]
  ring

/-! ### The tangent bound -/

/-- **The tangent comparison**: `0 ≤ log t ≤ log a − 1 + t/a` for `t ≥ 1`, `a > 0`. -/
theorem log_le_tangent {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    log t ≤ log a - 1 + a⁻¹ * t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h := log_le_sub_one_of_pos (div_pos ht0 ha)
  rw [log_div ht0.ne' ha.ne'] at h
  rw [inv_mul_eq_div]
  linarith

theorem tangent_mul_exp_nonneg {a y t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    0 ≤ (log a - 1 + a⁻¹ * t) * exp (-y * t) :=
  mul_nonneg ((log_nonneg ht).trans (log_le_tangent ha ht)) (exp_pos _).le

theorem integrableOn_tangent_mul_exp {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    IntegrableOn (fun t ↦ (log a - 1 + a⁻¹ * t) * exp (-y * t)) (Ioi 1) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_linPrimitive _ _ hy.ne' 1).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_linPrimitive _ _ hy.ne' t)
    (fun _ ht ↦ tangent_mul_exp_nonneg ha (le_of_lt ht)) (tendsto_linPrimitive _ _ hy)

/-- **The tangent bound**: `J(y) ≤ e^{−y} Q(1)` with `α = log a − 1`, `β = 1/a`, i.e.
`J(y) ≤ e^{−y} ((log a − 1 + 1/a)/y + 1/(a y²))`. -/
theorem J_le_tangent {y a : ℝ} (hy : 0 < y) (ha : 0 < a) :
    J y ≤ exp (-y) * ((log a - 1 + a⁻¹) / y + a⁻¹ / y ^ 2) := by
  have hint : ∫ t in Ioi 1, (log a - 1 + a⁻¹ * t) * exp (-y * t) =
      exp (-y) * ((log a - 1 + a⁻¹) / y + a⁻¹ / y ^ 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg
      (hasDerivAt_linPrimitive _ _ hy.ne' 1).continuousAt.continuousWithinAt
      (fun t _ ↦ hasDerivAt_linPrimitive _ _ hy.ne' t)
      (fun _ ht ↦ tangent_mul_exp_nonneg ha (le_of_lt ht)) (tendsto_linPrimitive _ _ hy),
      linPrimitive, linQ]
    ring_nf
  rw [← hint, J]
  exact setIntegral_mono_on (integrableOn_log_mul_exp hy) (integrableOn_tangent_mul_exp ha hy)
    measurableSet_Ioi fun t ht ↦
      mul_le_mul_of_nonneg_right (log_le_tangent ha (le_of_lt ht)) (exp_pos _).le

/-! ### The chord bound -/

/-- One chord piece: `∫_c^{2c} (log c − log 2 + (log 2/c) t) e^{−yt} dt` in closed form. -/
def chordPieceJ (y c : ℝ) : ℝ :=
  exp (-y * c) * linQ (log c - log 2) (log 2 / c) y c -
    exp (-y * (2 * c)) * linQ (log c - log 2) (log 2 / c) y (2 * c)

theorem continuousOn_log_mul_exp' (y : ℝ) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ContinuousOn (fun t ↦ log t * exp (-y * t)) s := by
  refine ContinuousOn.mul (continuousOn_log.mono fun t ht ↦ ?_) (by fun_prop)
  simp only [mem_compl_iff, mem_singleton_iff]
  exact (hs ht).out.ne'

theorem intervalIntegrable_log_mul_exp (y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t ↦ log t * exp (-y * t)) volume a b := by
  refine (continuousOn_log_mul_exp' y fun t ht ↦ ?_).intervalIntegrable
  rcases ht with ⟨h1, -⟩
  exact lt_of_lt_of_le (lt_min ha hb) h1

/-- **The chord piece is at most `∫_c^{2c} log t · e^{−yt} dt`** for `c > 0`. -/
theorem chordPieceJ_le {y c : ℝ} (hy : 0 < y) (hc0 : 0 < c) :
    chordPieceJ y c ≤ ∫ t in c..(2 * c), log t * exp (-y * t) := by
  rw [chordPieceJ, ← integral_lin_mul_exp_interval _ _ hy]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (log c - log 2 + log 2 / c * t) * exp (-y * t)).intervalIntegrable c (2 * c))
    (intervalIntegrable_log_mul_exp y hc0 (by linarith)) fun t ht ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hch := log_ge_chord hc0 ht.1 ht.2
  have : log c - log 2 + log 2 / c * t = log c + (t / c - 1) * log 2 := by
    field_simp
    ring
  linarith

/-- **The chord lower bound**: `J(y)` is at least the five chord pieces on `[1, 32]`. -/
theorem le_J_chords {y : ℝ} (hy : 0 < y) :
    chordPieceJ y 1 + chordPieceJ y 2 + chordPieceJ y 4 + chordPieceJ y 8 + chordPieceJ y 16 ≤
      J y := by
  have i0 := intervalIntegrable_log_mul_exp y (a := 1) (b := 2) (by norm_num) (by norm_num)
  have i1 := intervalIntegrable_log_mul_exp y (a := 2) (b := 4) (by norm_num) (by norm_num)
  have i2 := intervalIntegrable_log_mul_exp y (a := 4) (b := 8) (by norm_num) (by norm_num)
  have i3 := intervalIntegrable_log_mul_exp y (a := 8) (b := 16) (by norm_num) (by norm_num)
  have i4 := intervalIntegrable_log_mul_exp y (a := 16) (b := 32) (by norm_num) (by norm_num)
  have hsplit : ∫ t in (1 : ℝ)..32, log t * exp (-y * t) =
      (∫ t in (1 : ℝ)..2, log t * exp (-y * t)) + (∫ t in (2 : ℝ)..4, log t * exp (-y * t)) +
        (∫ t in (4 : ℝ)..8, log t * exp (-y * t)) + (∫ t in (8 : ℝ)..16, log t * exp (-y * t)) +
          ∫ t in (16 : ℝ)..32, log t * exp (-y * t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals i0 i1,
      intervalIntegral.integral_add_adjacent_intervals (i0.trans i1) i2,
      intervalIntegral.integral_add_adjacent_intervals ((i0.trans i1).trans i2) i3,
      intervalIntegral.integral_add_adjacent_intervals (((i0.trans i1).trans i2).trans i3) i4]
  have hsub : ∫ t in (1 : ℝ)..32, log t * exp (-y * t) ≤ J y := by
    rw [intervalIntegral.integral_of_le (by norm_num), J, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_set (integrableOn_log_mul_exp hy)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦
        log_mul_exp_nonneg y ht)) (Eventually.of_forall fun t ht ↦ ?_)
    exact (show (1 : ℝ) < t from ht.1 : t ∈ Ioi (1 : ℝ))
  have p0 := chordPieceJ_le hy (c := 1) (by norm_num)
  have p1 := chordPieceJ_le hy (c := 2) (by norm_num)
  have p2 := chordPieceJ_le hy (c := 4) (by norm_num)
  have p3 := chordPieceJ_le hy (c := 8) (by norm_num)
  have p4 := chordPieceJ_le hy (c := 16) (by norm_num)
  rw [show (2 : ℝ) * 1 = 2 by norm_num] at p0
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at p1
  rw [show (2 : ℝ) * 4 = 8 by norm_num] at p2
  rw [show (2 : ℝ) * 8 = 16 by norm_num] at p3
  rw [show (2 : ℝ) * 16 = 32 by norm_num] at p4
  linarith

/-! ### The bounds in terms of rational enclosures -/

/-- The chord piece on `[2ᵏ, 2ᵏ⁺¹]` is `log 2 · (q^{2ᵏ}(k u + u²/2ᵏ) − q^{2ᵏ⁺¹}((k + 1) u + u²/2ᵏ))`
with `u = 1/y`, `q = e^{−y}`. -/
theorem chordPieceJ_two_pow {y : ℝ} (hy : 0 < y) (k : ℕ) :
    chordPieceJ y (2 ^ k) = log 2 * (exp (-y) ^ (2 ^ k) * (k * y⁻¹ + y⁻¹ ^ 2 / 2 ^ k) -
      exp (-y) ^ (2 ^ (k + 1)) * ((k + 1) * y⁻¹ + y⁻¹ ^ 2 / 2 ^ k)) := by
  have he (n : ℕ) : exp (-y * (n : ℝ)) = exp (-y) ^ n := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h1 : exp (-y * (2 : ℝ) ^ k) = exp (-y) ^ (2 ^ k) := by
    rw [← he]
    push_cast
    rfl
  have h2 : exp (-y * (2 * (2 : ℝ) ^ k)) = exp (-y) ^ (2 ^ (k + 1)) := by
    rw [← he]
    push_cast
    ring_nf
  rw [chordPieceJ, h1, h2, linQ, linQ, Real.log_pow]
  field_simp
  ring

/-- The lower end of the chord piece on `[2ᵏ, 2ᵏ⁺¹]` from enclosures `u ≤ 1/y ≤ u'` and
`q ≤ e^{−y} ≤ q'`. -/
def chordLow (u u' q q' : ℚ) (k : ℕ) : ℚ :=
  q ^ (2 ^ k) * (k * u + u ^ 2 / 2 ^ k) - q' ^ (2 ^ (k + 1)) * ((k + 1) * u' + u' ^ 2 / 2 ^ k)

theorem chordLow_le {y : ℝ} (hy : 0 < y) {u u' q q' : ℚ} (hu0 : 0 ≤ u) (hu : (u : ℝ) ≤ y⁻¹)
    (hu' : y⁻¹ ≤ u') (hq0 : 0 ≤ q) (hq : (q : ℝ) ≤ exp (-y)) (hq' : exp (-y) ≤ q') (k : ℕ) :
    (chordLow u u' q q' k : ℝ) ≤ exp (-y) ^ (2 ^ k) * (k * y⁻¹ + y⁻¹ ^ 2 / 2 ^ k) -
      exp (-y) ^ (2 ^ (k + 1)) * ((k + 1) * y⁻¹ + y⁻¹ ^ 2 / 2 ^ k) := by
  have hu0' : (0 : ℝ) ≤ u := by exact_mod_cast hu0
  have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have hq'0 : (0 : ℝ) ≤ q' := (exp_pos _).le.trans hq'
  rw [chordLow]
  push_cast
  gcongr

/-- **The chord lower bound in exact arithmetic**: with `u ≤ 1/y ≤ u'`, `q ≤ e^{−y} ≤ q'`,
`ℓ ≤ log 2` and `Σₖ chordLow ≥ 0`, `J(y) ≥ ℓ Σ_{k<5} chordLow k`. -/
theorem le_J_of_bounds {y : ℝ} (hy : 0 < y) {u u' q q' ℓ : ℚ} (hu0 : 0 ≤ u)
    (hu : (u : ℝ) ≤ y⁻¹) (hu' : y⁻¹ ≤ u') (hq0 : 0 ≤ q) (hq : (q : ℝ) ≤ exp (-y))
    (hq' : exp (-y) ≤ q') (hℓ : (ℓ : ℝ) ≤ log 2)
    (hpos : 0 ≤ ∑ k ∈ Finset.range 5, chordLow u u' q q' k) :
    ((ℓ * ∑ k ∈ Finset.range 5, chordLow u u' q q' k : ℚ) : ℝ) ≤ J y := by
  refine le_trans ?_ (le_J_chords hy)
  have e : chordPieceJ y 1 + chordPieceJ y 2 + chordPieceJ y 4 + chordPieceJ y 8 +
      chordPieceJ y 16 = ∑ k ∈ Finset.range 5, chordPieceJ y (2 ^ k) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [e]
  simp_rw [chordPieceJ_two_pow hy]
  rw [← Finset.mul_sum]
  have hS : (0 : ℝ) ≤ ∑ k ∈ Finset.range 5, (chordLow u u' q q' k : ℝ) := by exact_mod_cast hpos
  push_cast
  calc (ℓ : ℝ) * ∑ k ∈ Finset.range 5, (chordLow u u' q q' k : ℝ)
      ≤ log 2 * ∑ k ∈ Finset.range 5, (chordLow u u' q q' k : ℝ) :=
        mul_le_mul_of_nonneg_right hℓ hS
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ chordLow_le hy hu0 hu hu' hq0 hq hq' k)
        (log_nonneg one_le_two)

/-- **The tangent bound in exact arithmetic**: for `m ≥ 1`, `a > 0` and `A ≥ log a − 1 + 1/a`,
with `1/y ≤ u'` and `e^{−y} ≤ q'`, `J(m y) ≤ q'^m (A u'/m + u'²/(a m²))`. -/
theorem J_mul_le_of_bounds {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 1 ≤ m) {u' q' a A : ℚ}
    (hu' : y⁻¹ ≤ u') (hq' : exp (-y) ≤ q') (ha : 0 < a)
    (hA : log a - 1 + (a : ℝ)⁻¹ ≤ A) :
    J (m * y) ≤ ((q' ^ m * (A * u' / m + u' ^ 2 / (a * m ^ 2)) : ℚ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hmy : 0 < (m : ℝ) * y := mul_pos hm0 hy
  have hB : 0 ≤ log a - 1 + (a : ℝ)⁻¹ := by
    have := Real.one_sub_inv_le_log_of_pos ha0
    linarith
  have hyinv : 0 ≤ y⁻¹ := (inv_pos.2 hy).le
  refine (J_le_tangent hmy ha0).trans ?_
  have he : exp (-(m * y)) = exp (-y) ^ m := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have e1 : (log a - 1 + (a : ℝ)⁻¹) / (m * y) = (log a - 1 + (a : ℝ)⁻¹) * y⁻¹ / m := by
    field_simp
  have e2 : (a : ℝ)⁻¹ / (m * y) ^ 2 = y⁻¹ ^ 2 / (a * m ^ 2) := by
    field_simp
  have hq'0 : (0 : ℝ) ≤ q' := (exp_pos _).le.trans hq'
  have hA0 : (0 : ℝ) ≤ A := hB.trans hA
  rw [he, e1, e2]
  push_cast
  gcongr

end TauTrack.TwistFamily
