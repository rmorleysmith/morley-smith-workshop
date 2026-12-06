import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# S73 §10.5 (L5): log-periodic poles of a discretely self-similar profile

A shell chain `a_j(τ)` (`j ∈ ℤ`, `τ = T − t` the time left before a blow-up) is *discretely
self-similar* (a travelling wave in `log τ`) when

  `a_j(τ) = λ^{−yj} U(ρ^j τ)`,   `ρ = λ^{1−y}`.

* `shellMoment_dss_div`: every moment `M_σ(τ) = ∑ λ^{2σj} a_j(τ)²` then obeys
  `M_σ(τ/ρ) = λ^{2(σ−y)} M_σ(τ) = ρ^α M_σ(τ)`, `α = 2(σ − y)/(1 − y)` (`rpow_alpha`):
  `M_σ(τ) = τ^{−α} P(log τ)` with `P` periodic of period `log ρ`.
* `mellin_lower`: for any `f` with `f(τ/ρ) = ρ^α f(τ)` on `(0, 1]`, the Mellin transform of
  `f` on `(0, 1]` is `Q(w) / (1 − ρ^{α−w})`, where `Q` is the Mellin transform over one period
  `(1/ρ, 1]`; `differentiable_mellin_period`: `Q` is entire.
* `cpow_eq_one_iff_line`: the denominator vanishes exactly on the vertical line
  `w ∈ α + (2πi / log ρ) ℤ`; `tendsto_residue`: the residue there is `Q(w_k) / log ρ`.
* `mellinConvergent_lower_of_le`: the Mellin integral converges for `Re w > a` when
  `‖f(τ)‖ ≤ C τ^{−a}`; `dsiWitness`: the hypotheses are met by `τ^{−α} cos(2π log τ / log ρ)`.

The dyadic model's blow-up has this form numerically (`scripts/numerics/s73_log_periodic.py`,
`λ = 2`: `ρ = 1.5654101…`, `y = 0.3534593…`), and the residues measured from the moments match
`Q(w_k) / log ρ` computed from one shell's history.
-/

namespace TauTrack.S73.LogPeriodic

open Complex Set Filter Topology MeasureTheory Asymptotics

/-! ### Discretely self-similar shell chains -/

/-- The shell moment `M_σ(τ) = ∑_{j ∈ ℤ} λ^{2σj} a_j(τ)²` of a two-sided shell chain. -/
noncomputable def shellMoment (lam σ : ℝ) (a : ℤ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∑' j : ℤ, lam ^ (2 * σ * j) * a j τ ^ 2

/-- The discretely self-similar chain `a_j(τ) = λ^{−yj} U(λ^{(1−y)j} τ)`. -/
noncomputable def dssChain (lam y : ℝ) (U : ℝ → ℝ) (j : ℤ) (τ : ℝ) : ℝ :=
  lam ^ (-y * j) * U (lam ^ ((1 - y) * j) * τ)

/-- One step of the travelling wave: shell `j + 1` at time `τ/ρ` is shell `j` at time `τ`,
scaled by `λ^{−y}`. -/
theorem dssChain_succ {lam : ℝ} (hlam : 0 < lam) (y : ℝ) (U : ℝ → ℝ) (j : ℤ) (τ : ℝ) :
    dssChain lam y U (j + 1) (τ / lam ^ (1 - y)) = lam ^ (-y) * dssChain lam y U j τ := by
  unfold dssChain
  have h1 : lam ^ ((1 - y) * ((j + 1 : ℤ) : ℝ)) * (τ / lam ^ (1 - y)) =
      lam ^ ((1 - y) * (j : ℝ)) * τ := by
    rw [mul_div_assoc', div_eq_iff (Real.rpow_pos_of_pos hlam _).ne', mul_right_comm,
      ← Real.rpow_add hlam]
    push_cast; ring_nf
  rw [h1]
  have h2 : lam ^ (-y * ((j + 1 : ℤ) : ℝ)) = lam ^ (-y) * lam ^ (-y * (j : ℝ)) := by
    rw [← Real.rpow_add hlam]; push_cast; ring_nf
  rw [h2]; ring

/-- **The moments of a discretely self-similar chain are log-periodic**:
`M_σ(τ/ρ) = λ^{2(σ−y)} M_σ(τ)`, `ρ = λ^{1−y}`. -/
theorem shellMoment_dss_div {lam : ℝ} (hlam : 0 < lam) (σ y : ℝ) (U : ℝ → ℝ) (τ : ℝ) :
    shellMoment lam σ (dssChain lam y U) (τ / lam ^ (1 - y)) =
      lam ^ (2 * (σ - y)) * shellMoment lam σ (dssChain lam y U) τ := by
  unfold shellMoment
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [Equiv.coe_addRight]
  rw [dssChain_succ hlam, mul_pow]
  have h : lam ^ (2 * σ * ((j + 1 : ℤ) : ℝ)) * (lam ^ (-y)) ^ 2 =
      lam ^ (2 * (σ - y)) * lam ^ (2 * σ * (j : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam,
      ← Real.rpow_add hlam]
    push_cast; ring_nf
  linear_combination (dssChain lam y U j τ ^ 2) * h

/-- The exponent: `ρ^α = λ^{2(σ−y)}` for `ρ = λ^{1−y}` and `α = 2(σ − y)/(1 − y)`. -/
theorem rpow_alpha {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) {y : ℝ} (hy : y ≠ 1) :
    (lam ^ (1 - y)) ^ (2 * (σ - y) / (1 - y)) = lam ^ (2 * (σ - y)) := by
  rw [← Real.rpow_mul hlam.le]
  congr 1
  field_simp [sub_ne_zero.2 hy.symm]

/-! ### The Mellin transform of a discretely scale-invariant function -/

/-- `f` on `(0, 1]`: its Mellin transform sees only `τ → 0`. -/
noncomputable def lower (f : ℝ → ℂ) : ℝ → ℂ := (Ioc 0 1).indicator f

/-- `f` on one period `(1/ρ, 1]`. -/
noncomputable def period (ρ : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := (Ioc ρ⁻¹ 1).indicator f

variable {f : ℝ → ℂ} {ρ : ℝ} {α w : ℂ}

lemma lower_split (hρ : 1 < ρ) :
    lower f = (Ioc 0 ρ⁻¹).indicator (lower f) + period ρ f := by
  have hi : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hp : 0 < ρ⁻¹ := inv_pos.2 (by linarith)
  funext t
  simp only [lower, period, Pi.add_apply, indicator, mem_Ioc]
  by_cases h1 : 0 < t <;> by_cases h2 : t ≤ ρ⁻¹ <;> by_cases h3 : t ≤ 1 <;>
    simp [h1, h2, h3]; linarith

lemma period_eq (hρ : 1 < ρ) : period ρ f = (Ioc ρ⁻¹ 1).indicator (lower f) := by
  have hp : 0 < ρ⁻¹ := inv_pos.2 (by linarith)
  unfold period lower
  rw [indicator_indicator]
  congr 1
  ext t
  simp only [mem_inter_iff, mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, hp.trans h1, h2⟩
  · rintro ⟨h, -⟩; exact h

/-- Below one period, the scale law moves `f` up one period. -/
lemma low_eq (hρ : 1 < ρ) (hf : ∀ τ ∈ Ioc (0 : ℝ) 1, f (τ / ρ) = (ρ : ℂ) ^ α * f τ) :
    (Ioc 0 ρ⁻¹).indicator (lower f) = fun t => (ρ : ℂ) ^ α • lower f (ρ * t) := by
  have hρ0 : 0 < ρ := by linarith
  have hi : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  funext t
  by_cases ht : t ∈ Ioc 0 ρ⁻¹
  · have h1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hi.le⟩
    have h2 : ρ * t ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨mul_pos hρ0 ht.1, ?_⟩
      calc ρ * t ≤ ρ * ρ⁻¹ := mul_le_mul_of_nonneg_left ht.2 hρ0.le
        _ = 1 := mul_inv_cancel₀ hρ0.ne'
    have h3 := hf (ρ * t) h2
    rw [mul_div_cancel_left₀ _ hρ0.ne'] at h3
    simp only [lower, indicator_of_mem ht, indicator_of_mem h1, indicator_of_mem h2, smul_eq_mul]
    exact h3
  · rw [indicator_of_notMem ht]
    have h2 : ρ * t ∉ Ioc (0 : ℝ) 1 := by
      rintro ⟨h1, h2⟩
      refine ht ⟨pos_of_mul_pos_right h1 hρ0.le, ?_⟩
      calc t = ρ⁻¹ * (ρ * t) := by field_simp
        _ ≤ ρ⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hρ0.le)
        _ = ρ⁻¹ := mul_one _
    simp [lower, indicator_of_notMem h2]

lemma mellinConvergent_indicator {S : Set ℝ} (hS : MeasurableSet S) {g : ℝ → ℂ}
    (hg : MellinConvergent g w) : MellinConvergent (S.indicator g) w := by
  have : (fun t : ℝ => (t : ℂ) ^ (w - 1) • S.indicator g t) =
      S.indicator (fun t : ℝ => (t : ℂ) ^ (w - 1) • g t) := by
    funext t
    by_cases h : t ∈ S <;> simp [h]
  unfold MellinConvergent
  rw [this]
  exact hg.indicator hS

/-- **The Mellin transform of a discretely scale-invariant function.** If `f(τ/ρ) = ρ^α f(τ)`
on `(0, 1]`, then `(1 − ρ^{α−w}) · ∫₀¹ τ^{w−1} f(τ) dτ = ∫_{1/ρ}^1 τ^{w−1} f(τ) dτ`
wherever the left integral converges. -/
theorem mellin_lower (hρ : 1 < ρ) (hf : ∀ τ ∈ Ioc (0 : ℝ) 1, f (τ / ρ) = (ρ : ℂ) ^ α * f τ)
    (hw : MellinConvergent (lower f) w) :
    (1 - (ρ : ℂ) ^ (α - w)) * mellin (lower f) w = mellin (period ρ f) w := by
  have hρ0 : 0 < ρ := by linarith
  have hlow : MellinConvergent ((Ioc 0 ρ⁻¹).indicator (lower f)) w :=
    mellinConvergent_indicator measurableSet_Ioc hw
  have hper : MellinConvergent (period ρ f) w := by
    rw [period_eq hρ]; exact mellinConvergent_indicator measurableSet_Ioc hw
  have hsum : mellin (lower f) w =
      mellin ((Ioc 0 ρ⁻¹).indicator (lower f)) w + mellin (period ρ f) w := by
    conv_lhs => rw [lower_split hρ]
    unfold mellin
    rw [← integral_add hlow hper]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [mul_add]
  have hscale : mellin ((Ioc 0 ρ⁻¹).indicator (lower f)) w =
      (ρ : ℂ) ^ (α - w) * mellin (lower f) w := by
    rw [low_eq hρ hf, mellin_const_smul, mellin_comp_mul_left _ _ hρ0, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.2 hρ0.ne'), sub_eq_add_neg]
  linear_combination hsum + hscale

/-- The Mellin integral over `(0, 1]` converges for `Re w > a` when `‖f(τ)‖ ≤ C τ^{−a}`. -/
theorem mellinConvergent_lower_of_le {C a : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 1)))
    (hb : ∀ τ ∈ Ioc (0 : ℝ) 1, ‖f τ‖ ≤ C * τ ^ (-a)) (hw : a < w.re) :
    MellinConvergent (lower f) w := by
  have h1 : (fun t : ℝ => (t : ℂ) ^ (w - 1) • lower f t) =
      (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (w - 1) • f t) := by
    funext t
    by_cases h : t ∈ Ioc (0 : ℝ) 1 <;> simp [lower, h]
  unfold MellinConvergent
  rw [h1]
  refine Integrable.integrableOn ?_
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (w.re - 1 - a)) (Ioc 0 1) := by
    refine Integrable.const_mul ?_ C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine hint.mono' ?_ ?_
  · refine AEStronglyMeasurable.smul (f := fun t : ℝ => (t : ℂ) ^ (w - 1)) ?_ hm
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
    exact fun t ht => (continuousAt_ofReal_cpow_const _ _
      (Or.inr (ne_of_gt ht.1))).continuousWithinAt
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht.1]
    have := hb t ht
    calc t ^ (w - 1).re * ‖f t‖ ≤ t ^ (w - 1).re * (C * t ^ (-a)) :=
          mul_le_mul_of_nonneg_left this (Real.rpow_nonneg ht.1.le _)
      _ = C * t ^ (w.re - 1 - a) := by
          rw [sub_re, one_re, mul_left_comm, ← Real.rpow_add ht.1]; ring_nf

/-! ### The numerator is entire -/

/-- `Q(w) = ∫_{1/ρ}^1 τ^{w−1} f(τ) dτ` is entire: one period is a compact piece of `(0, ∞)`. -/
theorem differentiable_mellin_period (hρ : 1 < ρ) (hf : IntegrableOn f (Ioc ρ⁻¹ 1)) :
    Differentiable ℂ (mellin (period ρ f)) := by
  have hp : 0 < ρ⁻¹ := inv_pos.2 (by linarith)
  intro s
  have hloc : LocallyIntegrableOn (period ρ f) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hf).locallyIntegrable.locallyIntegrableOn _
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) hloc ?_
    (by linarith) ?_ (by linarith)
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [period, indicator_of_notMem (fun h : t ∈ Ioc ρ⁻¹ 1 => absurd h.2 (not_le.2 ht))]
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT hp] with t ht
    simp [period, indicator_of_notMem (fun h : t ∈ Ioc ρ⁻¹ 1 => absurd h.1 (not_lt.2 ht.2.le))]

/-! ### The vertical line of poles and its residues -/

/-- `ρ^z = 1` exactly for `z ∈ (2πi / log ρ) ℤ`. -/
theorem cpow_eq_one_iff (hρ : 1 < ρ) (z : ℂ) :
    (ρ : ℂ) ^ z = 1 ↔ ∃ k : ℤ, z = 2 * Real.pi * I * k / Real.log ρ := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hlog : (Real.log ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos hρ).ne'
  rw [cpow_def_of_ne_zero hρ0, exp_eq_one_iff, ← ofReal_log (by linarith)]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [eq_div_iff hlog]; linear_combination hk
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    field_simp

/-- **The pole line.** `1 − ρ^{α−w} = 0` exactly for `w ∈ α + (2πi / log ρ) ℤ`. -/
theorem cpow_eq_one_iff_line (hρ : 1 < ρ) (α w : ℂ) :
    (ρ : ℂ) ^ (α - w) = 1 ↔ ∃ k : ℤ, w = α + 2 * Real.pi * I * k / Real.log ρ := by
  rw [cpow_eq_one_iff hρ]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    push_cast
    linear_combination (-1 : ℂ) * hk + 0 * (neg_div (Real.log ρ : ℂ) (2 * Real.pi * I * k))
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    push_cast; ring

/-- The `k`-th point of the pole line. -/
noncomputable def linePoint (ρ : ℝ) (α : ℂ) (k : ℤ) : ℂ := α + 2 * Real.pi * I * k / Real.log ρ

lemma cpow_linePoint (hρ : 1 < ρ) (α : ℂ) (k : ℤ) : (ρ : ℂ) ^ (α - linePoint ρ α k) = 1 :=
  (cpow_eq_one_iff_line hρ α _).2 ⟨k, rfl⟩

/-- The denominator `h(w) = 1 − ρ^{α−w}` has derivative `log ρ` at every point of the line. -/
lemma hasDerivAt_denom (hρ : 1 < ρ) (α : ℂ) (k : ℤ) :
    HasDerivAt (fun w : ℂ => 1 - (ρ : ℂ) ^ (α - w)) (Real.log ρ) (linePoint ρ α k) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have h := ((hasDerivAt_id (linePoint ρ α k)).const_sub α).const_cpow (c := (ρ : ℂ))
    (Or.inl hρ0)
  refine (h.const_sub 1).congr_deriv ?_
  simp only [id]
  rw [cpow_linePoint hρ, ofReal_log (by linarith)]
  ring

/-- **The residues.** At `w_k = α + 2πik / log ρ` the continuation `Q(w)/(1 − ρ^{α−w})` has
residue `Q(w_k) / log ρ`, for any `Q` continuous at `w_k` (here `Q` = the Mellin transform over
one period, `differentiable_mellin_period`). -/
theorem tendsto_residue (hρ : 1 < ρ) (α : ℂ) (k : ℤ) {Q : ℂ → ℂ}
    (hQ : ContinuousAt Q (linePoint ρ α k)) :
    Tendsto (fun w => (w - linePoint ρ α k) * (Q w / (1 - (ρ : ℂ) ^ (α - w))))
      (𝓝[≠] (linePoint ρ α k)) (𝓝 (Q (linePoint ρ α k) / Real.log ρ)) := by
  set wk := linePoint ρ α k
  have hlog : (Real.log ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos hρ).ne'
  have hs := (hasDerivAt_denom hρ α k).tendsto_slope
  have hinv := hs.inv₀ hlog
  have hQ' : Tendsto Q (𝓝[≠] wk) (𝓝 (Q wk)) := hQ.tendsto.mono_left nhdsWithin_le_nhds
  refine (hQ'.mul hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have h0 : (1 : ℂ) - (ρ : ℂ) ^ (α - wk) = 0 := by rw [cpow_linePoint hρ]; ring
  rw [slope_def_field, h0, sub_zero, inv_div]
  ring

/-! ### A witness -/

/-- `f(τ) = τ^{−α} cos(2π log τ / log ρ)` (real `α`): discretely, not continuously, scale
invariant, and bounded by `τ^{−α}`. -/
noncomputable def dsiWitness (ρ α : ℝ) (τ : ℝ) : ℂ :=
  ((τ ^ (-α) * Real.cos (2 * Real.pi * Real.log τ / Real.log ρ) : ℝ) : ℂ)

theorem dsiWitness_scale (hρ : 1 < ρ) (α : ℝ) :
    ∀ τ ∈ Ioc (0 : ℝ) 1, dsiWitness ρ α (τ / ρ) = (ρ : ℂ) ^ (α : ℂ) * dsiWitness ρ α τ := by
  intro τ hτ
  have hρ0 : 0 < ρ := by linarith
  have hlog : Real.log ρ ≠ 0 := (Real.log_pos hρ).ne'
  unfold dsiWitness
  rw [← ofReal_cpow hρ0.le, ← ofReal_mul]
  congr 1
  rw [Real.div_rpow hτ.1.le hρ0.le, Real.log_div hτ.1.ne' hρ0.ne', Real.rpow_neg hρ0.le,
    div_inv_eq_mul]
  have : 2 * Real.pi * (Real.log τ - Real.log ρ) / Real.log ρ =
      2 * Real.pi * Real.log τ / Real.log ρ - 2 * Real.pi := by
    field_simp
  rw [this, Real.cos_sub_two_pi]
  ring

theorem dsiWitness_le (ρ α : ℝ) :
    ∀ τ ∈ Ioc (0 : ℝ) 1, ‖dsiWitness ρ α τ‖ ≤ 1 * τ ^ (-α) := by
  intro τ hτ
  rw [dsiWitness, norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hτ.1 _), one_mul]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hτ.1 _).le (Real.abs_cos_le_one _)

theorem dsiWitness_convergent (ρ α : ℝ) {w : ℂ} (hw : α < w.re) :
    MellinConvergent (lower (dsiWitness ρ α)) w := by
  refine mellinConvergent_lower_of_le ?_ (dsiWitness_le ρ α) hw
  refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
  intro t ht
  refine (continuous_ofReal.continuousAt.comp ?_).continuousWithinAt
  refine ContinuousAt.mul (Real.continuousAt_rpow_const _ _ (Or.inl ht.1.ne')) ?_
  exact Real.continuous_cos.continuousAt.comp
    (((continuousAt_const.mul (Real.continuousAt_log ht.1.ne')).div_const _))

/-- The witness meets every hypothesis of `mellin_lower`. -/
theorem mellin_lower_witness (hρ : 1 < ρ) (α : ℝ) {w : ℂ} (hw : α < w.re) :
    (1 - (ρ : ℂ) ^ ((α : ℂ) - w)) * mellin (lower (dsiWitness ρ α)) w =
      mellin (period ρ (dsiWitness ρ α)) w :=
  mellin_lower hρ (dsiWitness_scale hρ α) (dsiWitness_convergent ρ α hw)

/-! ### The moments of a self-similar chain -/

/-- The moment of a discretely self-similar chain obeys the scale law of `mellin_lower` with
`ρ = λ^{1−y}` and `α = 2(σ − y)/(1 − y)`. -/
theorem dss_scale_law {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) {y : ℝ} (hy : y ≠ 1) (U : ℝ → ℝ)
    (τ : ℝ) :
    ((shellMoment lam σ (dssChain lam y U) (τ / lam ^ (1 - y)) : ℝ) : ℂ) =
      ((lam ^ (1 - y) : ℝ) : ℂ) ^ (((2 * (σ - y) / (1 - y) : ℝ)) : ℂ) *
        ((shellMoment lam σ (dssChain lam y U) τ : ℝ) : ℂ) := by
  rw [shellMoment_dss_div hlam, ← ofReal_cpow (Real.rpow_pos_of_pos hlam _).le,
    rpow_alpha hlam σ hy, ofReal_mul]

/-- **L5 for a shell chain.** If the moment `M_σ(T − τ)` of a discretely self-similar chain
converges in the Mellin sense at `w`, then `(1 − ρ^{α−w}) ∫₀¹ τ^{w−1} M_σ dτ` is the integral
over one period: the Mellin transform continues with poles only on
`α + 2πik / ((1 − y) log λ)`. -/
theorem mellin_lower_dss {lam : ℝ} (hlam : 1 < lam) (σ : ℝ) {y : ℝ} (hy : y < 1)
    (U : ℝ → ℝ) {w : ℂ}
    (hw : MellinConvergent (lower fun τ => (shellMoment lam σ (dssChain lam y U) τ : ℂ)) w) :
    (1 - ((lam ^ (1 - y) : ℝ) : ℂ) ^ (((2 * (σ - y) / (1 - y) : ℝ) : ℂ) - w)) *
        mellin (lower fun τ => (shellMoment lam σ (dssChain lam y U) τ : ℂ)) w =
      mellin (period (lam ^ (1 - y)) fun τ => (shellMoment lam σ (dssChain lam y U) τ : ℂ)) w :=
  mellin_lower (Real.one_lt_rpow hlam (by linarith))
    (fun τ _ => dss_scale_law (by linarith) σ hy.ne U τ) hw

/-- The spacing of the line: `log ρ = (1 − y) log λ`. -/
theorem log_rho (lam y : ℝ) (hlam : 0 < lam) : Real.log (lam ^ (1 - y)) = (1 - y) * Real.log lam :=
  Real.log_rpow hlam _

end TauTrack.S73.LogPeriodic
