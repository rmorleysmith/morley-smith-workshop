module

public import TauTrack.BSDLadder.Rank37Integrals
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The kernel `K(y) = ∫₁^∞ log² t · e^{−yt} dt` of the second derivative, with closed-form bounds

For a weight-2 newform `f` of level `N` with root number `+1`, `Λ_N″(1) = 2 Σ aₙ K(n x)` with
`x = 2π/√N` (`Rank389Mellin.lean`). This file bounds `K` above and below by integrals of
`(α + βt)² e^{−yt}`, which have the closed form

  `∫ₐ^∞ (α + βt)² e^{−yt} dt = e^{−ya} Q(a)`,  `Q(t) = (α+βt)²/y + 2β(α+βt)/y² + 2β²/y³`

(`integral_Ioi_sq_mul_exp`; on a bounded interval `integral_sq_mul_exp_interval`).

* `K_le_tangent`: **the tangent bound.** For every `a > 0`, `log t ≤ log a − 1 + t/a`, so
  `K(y) ≤ e^{−y} Q(1)` with `α = log a − 1`, `β = 1/a`.
* `K_le_crude`: the case `a = 1`: **`K(y) ≤ 2 e^{−y}/y³`**.
* `log_ge_chord`, `chordPiece_le`: **the chord bound.** `log` is concave, so on `[c, 2c]` it lies
  above its chord `log c + (t/c − 1) log 2`.
* `le_K_chords`: **`K(y)` is at least the sum of the three chord pieces on `[2, 4]`, `[4, 8]`,
  `[8, 16]`**, each in closed form.

The comparison of `log` with its tangents and chords is classical; the closed forms are
integration by parts. Lane D of the 8 Dec 2026 push (round 2).
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace TauTrack.BSDLadder.Rank389

open TauTrack.BSDLadder.Rank37

/-- `K(y) = ∫₁^∞ log² t · e^{−yt} dt`. -/
def K (y : ℝ) : ℝ := ∫ t in Ioi 1, log t ^ 2 * exp (-y * t)

/-! ### The closed form for `(α + βt)² e^{−yt}` -/

/-- `Q(t) = (α+βt)²/y + 2β(α+βt)/y² + 2β²/y³`. -/
def sqQ (α β y t : ℝ) : ℝ :=
  (α + β * t) ^ 2 / y + 2 * β * (α + β * t) / y ^ 2 + 2 * β ^ 2 / y ^ 3

/-- The primitive `−e^{−yt} Q(t)` of `(α + βt)² e^{−yt}`. -/
def sqPrimitive (α β y t : ℝ) : ℝ := -exp (-y * t) * sqQ α β y t

theorem hasDerivAt_sqPrimitive (α β : ℝ) {y : ℝ} (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (sqPrimitive α β y) ((α + β * t) ^ 2 * exp (-y * t)) t := by
  have hg : HasDerivAt (fun t ↦ α + β * t) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add α
  have hQ : HasDerivAt (sqQ α β y)
      ((2 : ℕ) * (α + β * t) ^ (2 - 1) * β / y + 2 * β * β / y ^ 2) t := by
    have h := (((hg.pow 2).div_const y).add ((hg.const_mul (2 * β)).div_const (y ^ 2))).add_const
      (2 * β ^ 2 / y ^ 3)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [sqQ, Pi.add_apply, Pi.pow_apply]
  have h := (hasDerivAt_exp_neg_mul y t).neg.mul hQ
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · simp only [sqQ, Pi.neg_apply]
    field_simp
    push_cast
    ring
  · simp [sqPrimitive]

theorem tendsto_pow_mul_exp_neg_mul (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t ↦ (y * t) ^ n * exp (-y * t)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hy)
  refine h.congr fun t ↦ ?_
  simp [neg_mul]

theorem tendsto_sqPrimitive (α β : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (sqPrimitive α β y) atTop (𝓝 0) := by
  have h := ((((tendsto_pow_mul_exp_neg_mul 2 hy).mul_const (β ^ 2 / y ^ 3)).add
    ((tendsto_pow_mul_exp_neg_mul 1 hy).mul_const
      (2 * α * β / y ^ 2 + 2 * β ^ 2 / y ^ 3))).add
    ((tendsto_pow_mul_exp_neg_mul 0 hy).mul_const
      (α ^ 2 / y + 2 * β * α / y ^ 2 + 2 * β ^ 2 / y ^ 3))).neg
  simp only [zero_mul, add_zero, neg_zero] at h
  refine h.congr fun t ↦ ?_
  simp only [sqPrimitive, sqQ]
  field_simp
  ring

theorem sq_mul_exp_nonneg (α β y t : ℝ) : 0 ≤ (α + β * t) ^ 2 * exp (-y * t) :=
  mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem integrableOn_sq_mul_exp (α β : ℝ) {y : ℝ} (hy : 0 < y) (a : ℝ) :
    IntegrableOn (fun t ↦ (α + β * t) ^ 2 * exp (-y * t)) (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_sqPrimitive α β hy.ne' a).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_sqPrimitive α β hy.ne' t) (fun t _ ↦ sq_mul_exp_nonneg α β y t)
    (tendsto_sqPrimitive α β hy)

/-- **`∫ₐ^∞ (α + βt)² e^{−yt} dt = e^{−ya} Q(a)`.** -/
theorem integral_Ioi_sq_mul_exp (α β : ℝ) {y : ℝ} (hy : 0 < y) (a : ℝ) :
    ∫ t in Ioi a, (α + β * t) ^ 2 * exp (-y * t) = exp (-y * a) * sqQ α β y a := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_sqPrimitive α β hy.ne' a).continuousAt.continuousWithinAt
    (fun t _ ↦ hasDerivAt_sqPrimitive α β hy.ne' t) (fun t _ ↦ sq_mul_exp_nonneg α β y t)
    (tendsto_sqPrimitive α β hy), sqPrimitive]
  ring

/-- **`∫ₐᵇ (α + βt)² e^{−yt} dt = e^{−ya} Q(a) − e^{−yb} Q(b)`.** -/
theorem integral_sq_mul_exp_interval (α β : ℝ) {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    ∫ t in a..b, (α + β * t) ^ 2 * exp (-y * t) =
      exp (-y * a) * sqQ α β y a - exp (-y * b) * sqQ α β y b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_sqPrimitive α β hy.ne' t) ((by fun_prop : Continuous fun t : ℝ ↦
      (α + β * t) ^ 2 * exp (-y * t)).intervalIntegrable a b), sqPrimitive, sqPrimitive]
  ring

/-! ### Integrability of the kernel and the tangent bound -/

theorem log_sq_mul_exp_nonneg (y t : ℝ) : 0 ≤ log t ^ 2 * exp (-y * t) :=
  mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem continuousOn_log_sq_mul_exp (y : ℝ) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    ContinuousOn (fun t ↦ log t ^ 2 * exp (-y * t)) s := by
  refine ContinuousOn.mul ((continuousOn_log.mono fun t ht ↦ ?_).pow 2) (by fun_prop)
  simp only [mem_compl_iff, mem_singleton_iff]
  exact (hs ht).out.ne'

/-- **The tangent comparison**: `0 ≤ log t ≤ log a − 1 + t/a` for `t ≥ 1`, `a > 0`. -/
theorem log_sq_le_tangent {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    log t ^ 2 ≤ (log a - 1 + a⁻¹ * t) ^ 2 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h := log_le_sub_one_of_pos (div_pos ht0 ha)
  rw [log_div ht0.ne' ha.ne'] at h
  have h0 : 0 ≤ log t := log_nonneg ht
  exact pow_le_pow_left₀ h0 (by rw [inv_mul_eq_div]; linarith) 2

theorem integrableOn_K {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t ↦ log t ^ 2 * exp (-y * t)) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_sq_mul_exp (log 1 - 1) (1 : ℝ)⁻¹ hy 1)
    ((continuousOn_log_sq_mul_exp y fun t ht ↦ zero_lt_one.trans ht.out).aestronglyMeasurable
      measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (log_sq_mul_exp_nonneg y t)]
  exact mul_le_mul_of_nonneg_right (log_sq_le_tangent one_pos ht.out.le) (exp_pos _).le

theorem K_nonneg (y : ℝ) : 0 ≤ K y :=
  setIntegral_nonneg measurableSet_Ioi fun t _ ↦ log_sq_mul_exp_nonneg y t

/-- **The tangent bound**: `K(y) ≤ e^{−y} Q(1)` with `α = log a − 1`, `β = 1/a`. -/
theorem K_le_tangent {y a : ℝ} (hy : 0 < y) (ha : 0 < a) :
    K y ≤ exp (-y) * sqQ (log a - 1) a⁻¹ y 1 := by
  rw [show -y = -y * 1 by ring, ← integral_Ioi_sq_mul_exp _ _ hy 1, K]
  exact setIntegral_mono_on (integrableOn_K hy) (integrableOn_sq_mul_exp _ _ hy 1)
    measurableSet_Ioi fun t ht ↦
      mul_le_mul_of_nonneg_right (log_sq_le_tangent ha ht.out.le) (exp_pos _).le

/-- **`K(y) ≤ 2 e^{−y}/y³`** (the tangent at `a = 1`, i.e. `log t ≤ t − 1`). -/
theorem K_le_crude {y : ℝ} (hy : 0 < y) : K y ≤ 2 * exp (-y) / y ^ 3 := by
  refine (K_le_tangent hy one_pos).trans_eq ?_
  simp only [sqQ, log_one, inv_one]
  ring

/-! ### The chord bound -/

/-- **`log` lies above its chord on `[c, 2c]`**: `log c + (t/c − 1) log 2 ≤ log t`. -/
theorem log_ge_chord {c t : ℝ} (hc : 0 < c) (h1 : c ≤ t) (h2 : t ≤ 2 * c) :
    log c + (t / c - 1) * log 2 ≤ log t := by
  set u := t / c with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hc]; linarith
  have hu2 : u ≤ 2 := by rw [hu, div_le_iff₀ hc]; linarith
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show 0 ≤ 2 - u by linarith) (show 0 ≤ u - 1 by linarith)
    (by ring : (2 - u) + (u - 1) = 1)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add] at hconc
  have hlog : log t = log c + log u := by
    rw [hu, log_div (by linarith) hc.ne']
    ring
  rw [hlog]
  have : (2 - u) * 1 + (u - 1) * 2 = u := by ring
  rw [this] at hconc
  linarith

/-- One chord piece: `∫_c^{2c} (log c − log 2 + (log 2/c) t)² e^{−yt} dt` in closed form. -/
def chordPiece (y c : ℝ) : ℝ :=
  exp (-y * c) * sqQ (log c - log 2) (log 2 / c) y c -
    exp (-y * (2 * c)) * sqQ (log c - log 2) (log 2 / c) y (2 * c)

theorem intervalIntegrable_log_sq_mul_exp (y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t ↦ log t ^ 2 * exp (-y * t)) volume a b := by
  refine (continuousOn_log_sq_mul_exp y fun t ht ↦ ?_).intervalIntegrable
  rcases ht with ⟨h1, -⟩
  exact lt_of_lt_of_le (lt_min ha hb) h1

/-- **The chord piece is at most `∫_c^{2c} log² t · e^{−yt} dt`** for `c ≥ 1`. -/
theorem chordPiece_le {y c : ℝ} (hy : 0 < y) (hc : 1 ≤ c) :
    chordPiece y c ≤ ∫ t in c..(2 * c), log t ^ 2 * exp (-y * t) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  rw [chordPiece, ← integral_sq_mul_exp_interval _ _ hy]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (log c - log 2 + log 2 / c * t) ^ 2 * exp (-y * t)).intervalIntegrable c (2 * c))
    (intervalIntegrable_log_sq_mul_exp y hc0 (by linarith)) fun t ht ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hch := log_ge_chord hc0 ht.1 ht.2
  have hnn : 0 ≤ log c - log 2 + log 2 / c * t := by
    have h1 : 0 ≤ log c := log_nonneg hc
    have h2 : 0 ≤ (t / c - 1) * log 2 :=
      mul_nonneg (by rw [sub_nonneg, le_div_iff₀ hc0]; linarith [ht.1]) (log_nonneg one_le_two)
    have : log c - log 2 + log 2 / c * t = log c + (t / c - 1) * log 2 := by
      field_simp
      ring
    linarith
  refine pow_le_pow_left₀ hnn ?_ 2
  have : log c - log 2 + log 2 / c * t = log c + (t / c - 1) * log 2 := by
    field_simp
    ring
  linarith

/-- **The chord lower bound**: `K(y)` is at least the three chord pieces on `[2, 16]`. -/
theorem le_K_chords {y : ℝ} (hy : 0 < y) :
    chordPiece y 2 + chordPiece y 4 + chordPiece y 8 ≤ K y := by
  have i1 := intervalIntegrable_log_sq_mul_exp y (a := 2) (b := 4) (by norm_num) (by norm_num)
  have i2 := intervalIntegrable_log_sq_mul_exp y (a := 4) (b := 8) (by norm_num) (by norm_num)
  have i3 := intervalIntegrable_log_sq_mul_exp y (a := 8) (b := 16) (by norm_num) (by norm_num)
  have hsplit : ∫ t in (2 : ℝ)..16, log t ^ 2 * exp (-y * t) =
      (∫ t in (2 : ℝ)..4, log t ^ 2 * exp (-y * t)) +
        (∫ t in (4 : ℝ)..8, log t ^ 2 * exp (-y * t)) +
          ∫ t in (8 : ℝ)..16, log t ^ 2 * exp (-y * t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
  have hsub : ∫ t in (2 : ℝ)..16, log t ^ 2 * exp (-y * t) ≤ K y := by
    rw [intervalIntegral.integral_of_le (by norm_num), K]
    refine setIntegral_mono_set (integrableOn_K hy)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ ↦
        log_sq_mul_exp_nonneg y t)) (Eventually.of_forall fun t ht ↦ ?_)
    exact (show (1 : ℝ) < t from by linarith [ht.1] : t ∈ Ioi (1 : ℝ))
  have p1 := chordPiece_le hy (c := 2) (by norm_num)
  have p2 := chordPiece_le hy (c := 4) (by norm_num)
  have p3 := chordPiece_le hy (c := 8) (by norm_num)
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at p1
  rw [show (2 : ℝ) * 4 = 8 by norm_num] at p2
  rw [show (2 : ℝ) * 8 = 16 by norm_num] at p3
  linarith

end TauTrack.BSDLadder.Rank389
