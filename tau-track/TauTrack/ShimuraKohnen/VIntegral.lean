module

public import TauTrack.ShimuraKohnen.HalfBessel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Differentiation under the `v`-integral (round 8: CS-4, step 5′)

`HalfBessel.lean` proved the closed form of `Ψ_{m+1/2}(c, w) = ∫₀^∞ v^{m−1/2} e^{−π(w − 2cv)²/v} dv`
and the one-sign observation for its real `w`-derivatives. Here the `λ`-fold `s`-derivative of the
`(n, j)`-kernel is moved under the `v`-integral and identified with those derivatives.

**Holomorphic families.** For `F(a, ·)` entire with `|F(a, ζ)| ≤ b(a)` on a closed ball and
`b` integrable, `norm_iteratedDeriv_le_of_closedBall` (Cauchy estimates),
`integrable_iteratedDeriv`,
`hasDerivAt_integral_iteratedDeriv` (Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`)
and **`iteratedDeriv_integral`**: `∂^k ∫ F(a, ζ) dμ = ∫ ∂^k F(a, ζ) dμ` on the half ball;
`differentiableOn_integral`. **`ofReal_iteratedDeriv`**: an entire function real on `ℝ` has, at
real points, the real derivatives of its restriction.

**`Ψ` for complex `w`.** `psiF`, `psiC`, `psiC_ofReal`, `norm_psiF_le` (on `|ζ − w₀| ≤ w₀/4` the
integrand is bounded by `v^{ν−1}` times the `e^{−c/v}`-absorbed Gaussian),
`differentiableOn_psiC` and **`iteratedDeriv_psiC`**: `∂^k Ψ_ν(c, ·) = ∫ ∂^k_ζ` of the integrand.

**Closed forms on the disc.** `gPosC`, `gNegC` (entire continuations of the closed forms),
`eqOn_ball_of_real` (identity theorem), `psiC_eqOn_pos`, `psiC_eqOn_neg`, and the one-sign
observation in complex form: **`iteratedDeriv_psiC_pos`** (`∂^{m+1}Ψ_{m+1/2}(c, ·)|_{w₀} = 0`
for `c > 0`) and **`iteratedDeriv_psiC_neg`**.

**The kernel.** `gaussW`, `dKer` (the `s^λ`-coefficient of the `(n, j)`-kernel), **`dKer_eq`**
(chain rule from `s` to `w = w₀ + is/(πy)`, by completing the square), `vKer` (its `v`-integral
against `v^{λ−3/2} e^{−4πj²v}`), **`vKer_eq`**, **`vKer_pos`** (`V = 0` for `j > 0`),
**`vKer_neg`** and **`vKer_neg_half`**: at `w₀ = yn/2`,
`V_{m+1}(y, yn/2, −J) = (−2i)^{m+1} (2/y) n^m e^{−2πJny}`. The constant is checked numerically,
without float assertions, by part (d) of `scripts/numerics/shk_vintegral.py`.

No named inputs. No novelty is claimed.

Classical: Cauchy's estimates and the identity theorem; differentiation under the integral sign
(Lebesgue's dominated convergence); the integral is a half-integral-order Bessel `K` integral
(Watson, *A Treatise on the Theory of Bessel Functions*, §3.71) with the Bessel polynomials of
Krall–Frink (1949) and Grosswald (1978) `[memory]`.
-/

@[expose] public section

open Complex Set Filter MeasureTheory Metric Polynomial
open scoped Topology Real

namespace TauTrack.ShimuraKohnen

/-! ## Holomorphic families under the integral sign -/

section HolFamily

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ → ℂ}

theorem differentiable_iteratedDeriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (k : ℕ) : Differentiable ℂ (iteratedDeriv k f) :=
  (hf.contDiff (n := ((k + 1 : ℕ) : WithTop ℕ∞))).differentiable_iteratedDeriv k
    (by exact_mod_cast Nat.lt_succ_self k)

/-- The iterated derivatives of a family of entire functions measurable in the parameter are
measurable in the parameter (each is a limit of difference quotients). -/
theorem aestronglyMeasurable_iteratedDeriv (hF : ∀ a, Differentiable ℂ (F a))
    (hm : ∀ w, AEStronglyMeasurable (fun a ↦ F a w) μ) (k : ℕ) (w : ℂ) :
    AEStronglyMeasurable (fun a ↦ iteratedDeriv k (F a) w) μ := by
  induction k generalizing w with
  | zero => simpa using hm w
  | succ k ih =>
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (m : ℕ) a ↦ (1 / ((m : ℂ) + 1))⁻¹ •
        (iteratedDeriv k (F a) (w + 1 / ((m : ℂ) + 1)) - iteratedDeriv k (F a) w))
      (fun m ↦ ?_) (Eventually.of_forall fun a ↦ ?_)
    · exact ((ih _).sub (ih _)).const_smul ((1 / ((m : ℂ) + 1))⁻¹)
    · rw [iteratedDeriv_succ]
      have h := ((differentiable_iteratedDeriv_of_differentiable (hF a) k) w).hasDerivAt
      have hseq : Tendsto (fun m : ℕ ↦ 1 / ((m : ℂ) + 1)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun m ↦ ?_⟩
        simp only [mem_compl_iff, mem_singleton_iff, one_div, inv_eq_zero]
        exact_mod_cast Nat.succ_ne_zero m
      exact h.tendsto_slope_zero.comp hseq

/-- Cauchy's estimate on the half-ball. -/
theorem norm_iteratedDeriv_le_of_closedBall {f : ℂ → ℂ} (hf : Differentiable ℂ f) {s₀ w : ℂ}
    {R C : ℝ} (hR : 0 < R) (hw : w ∈ ball s₀ (R / 2)) (hC : ∀ z ∈ closedBall s₀ R, ‖f z‖ ≤ C)
    (k : ℕ) : ‖iteratedDeriv k f w‖ ≤ k.factorial * C / (R / 2) ^ k := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (half_pos hR)
    hf.diffContOnCl fun z hz ↦ hC z ?_
  rw [mem_closedBall]
  have h1 : dist z w = R / 2 := mem_sphere.mp hz
  have h2 : dist w s₀ < R / 2 := mem_ball.mp hw
  linarith [dist_triangle z w s₀]

variable (hF : ∀ a, Differentiable ℂ (F a)) (hm : ∀ w, AEStronglyMeasurable (fun a ↦ F a w) μ)
  {u : α → ℝ} (hu : Integrable u μ) {s₀ : ℂ} {R : ℝ} (hR : 0 < R)
  (hb : ∀ᵐ a ∂μ, ∀ w ∈ closedBall s₀ R, ‖F a w‖ ≤ u a)
include hF hm hu hR hb

theorem integrable_iteratedDeriv (k : ℕ) {w : ℂ} (hw : w ∈ ball s₀ (R / 2)) :
    Integrable (fun a ↦ iteratedDeriv k (F a) w) μ := by
  refine ((hu.const_mul (k.factorial : ℝ)).div_const ((R / 2) ^ k)).mono'
    (aestronglyMeasurable_iteratedDeriv hF hm k w) (hb.mono fun a ha ↦ ?_)
  simpa [mul_div_assoc] using norm_iteratedDeriv_le_of_closedBall (hF a) hR hw ha k

/-- **One derivative under the integral sign**, at every order. -/
theorem hasDerivAt_integral_iteratedDeriv (k : ℕ) {w : ℂ} (hw : w ∈ ball s₀ (R / 2)) :
    HasDerivAt (fun x ↦ ∫ a, iteratedDeriv k (F a) x ∂μ)
      (∫ a, iteratedDeriv (k + 1) (F a) w ∂μ) w := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds hw)
    (Eventually.of_forall fun x ↦ aestronglyMeasurable_iteratedDeriv hF hm k x)
    (integrable_iteratedDeriv hF hm hu hR hb k hw)
    (F' := fun x a ↦ iteratedDeriv (k + 1) (F a) x)
    (aestronglyMeasurable_iteratedDeriv hF hm (k + 1) w)
    (bound := fun a ↦ ((k + 1).factorial : ℝ) * u a / (R / 2) ^ (k + 1)) ?_
    ((hu.const_mul _).div_const _) ?_).2
  · filter_upwards [hb] with a ha x hx
    exact norm_iteratedDeriv_le_of_closedBall (hF a) hR hx ha (k + 1)
  · refine Eventually.of_forall fun a x _ ↦ ?_
    rw [iteratedDeriv_succ]
    exact ((differentiable_iteratedDeriv_of_differentiable (hF a) k) x).hasDerivAt

/-- **Iterated derivatives under the integral sign** for a family of entire functions dominated
on a closed disc by an integrable function: on the half-disc,
`∂^k ∫ F(a, ·) dμ = ∫ ∂^k F(a, ·) dμ` (the integral analogue of
`LiftUnfold.hasSum_iteratedDeriv_of_bound`). -/
theorem iteratedDeriv_integral (k : ℕ) {w : ℂ} (hw : w ∈ ball s₀ (R / 2)) :
    iteratedDeriv k (fun x ↦ ∫ a, F a x ∂μ) w = ∫ a, iteratedDeriv k (F a) w ∂μ := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun x ↦ ∫ a, F a x ∂μ) =ᶠ[𝓝 w]
        fun x ↦ ∫ a, iteratedDeriv k (F a) x ∂μ := by
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx
      exact ih hx
    rw [heq.deriv_eq]
    exact (hasDerivAt_integral_iteratedDeriv hF hm hu hR hb k hw).deriv

theorem differentiableOn_integral :
    DifferentiableOn ℂ (fun x ↦ ∫ a, F a x ∂μ) (ball s₀ (R / 2)) := fun w hw ↦ by
  have h := hasDerivAt_integral_iteratedDeriv hF hm hu hR hb 0 hw
  simp only [iteratedDeriv_zero] at h
  exact h.differentiableAt.differentiableWithinAt

end HolFamily

/-! ## Complex derivatives at real points -/

/-- If an entire function `G` is real on the real line, with restriction `g`, then its complex
derivatives at real points are the real derivatives of `g`. -/
theorem ofReal_iteratedDeriv {G : ℂ → ℂ} (hG : Differentiable ℂ G) {g : ℝ → ℝ}
    (h : ∀ x : ℝ, (g x : ℂ) = G x) (k : ℕ) (x : ℝ) :
    ((iteratedDeriv k g x : ℝ) : ℂ) = iteratedDeriv k G x := by
  induction k generalizing G g with
  | zero => simpa using h x
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hdG : Differentiable ℂ (deriv G) := by
      simpa [iteratedDeriv_one] using differentiable_iteratedDeriv_of_differentiable hG 1
    refine ih hdG fun t ↦ ?_
    have h1 : HasDerivAt (fun y : ℝ ↦ (G y).re) (deriv G t).re t :=
      (hG t).hasDerivAt.real_of_complex
    have hg : (fun y : ℝ ↦ (G y).re) = g := funext fun y ↦ by rw [← h y, ofReal_re]
    rw [hg] at h1
    have h2 : HasDerivAt (fun y : ℝ ↦ G y) (deriv G t) t := (hG t).hasDerivAt.comp_ofReal
    have h3 : HasDerivAt (fun y : ℝ ↦ G y) ((deriv G t).re : ℂ) t := by
      have := h1.ofReal_comp
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      exact (h y).symm
    rw [h1.deriv]
    exact h3.unique h2

/-! ## `Ψ` for complex `w` -/

/-- The integrand of `Ψ_ν(c, ζ)`: `v^{ν−1} e^{−π(ζ − 2cv)²/v}`, for complex `ζ`. -/
noncomputable def psiF (ν c v : ℝ) (ζ : ℂ) : ℂ :=
  ((v ^ (ν - 1) : ℝ) : ℂ) * cexp (-(π * (ζ - 2 * c * v) ^ 2 / v))

/-- `Ψ_ν(c, ζ) = ∫₀^∞ v^{ν−1} e^{−π(ζ − 2cv)²/v} dv` for complex `ζ` (`HalfBessel.psiInt` on the
real line, `psiC_ofReal`). -/
noncomputable def psiC (ν c : ℝ) (ζ : ℂ) : ℂ := ∫ v in Ioi (0 : ℝ), psiF ν c v ζ

theorem differentiable_psiF (ν c v : ℝ) : Differentiable ℂ (psiF ν c v) := by
  unfold psiF; fun_prop

theorem measurable_psiF (ν c : ℝ) (ζ : ℂ) : Measurable fun v ↦ psiF ν c v ζ := by
  unfold psiF; fun_prop

theorem psiC_ofReal (ν c t : ℝ) : psiC ν c (t : ℂ) = ((psiInt ν c t : ℝ) : ℂ) := by
  unfold psiC psiInt psiF
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  push_cast
  rfl

theorem re_psiF_exponent (c v : ℝ) (ζ : ℂ) :
    (-(π * (ζ - 2 * c * v) ^ 2 / v) : ℂ).re = -(π / v * ((ζ.re - 2 * c * v) ^ 2 - ζ.im ^ 2)) := by
  rw [show (-(π * (ζ - 2 * c * v) ^ 2 / v) : ℂ) = ((-(π / v) : ℝ) : ℂ) * (ζ - 2 * c * v) ^ 2 by
    push_cast; ring, Complex.re_ofReal_mul]
  simp [sq]

/-- **The domination**: on `|ζ − w₀| ≤ w₀/4`,
`|v^{ν−1} e^{−π(ζ − 2cv)²/v}| ≤ e^{5π|c|w₀} v^{ν−1} e^{−4πc²v − (πw₀²/2)/v}`
(`Re ζ² ≥ w₀²/2` and `|Re ζ| ≤ 5w₀/4`). -/
theorem norm_psiF_le {ν c w₀ v : ℝ} (hw₀ : 0 < w₀) (hv : 0 < v) {ζ : ℂ}
    (hζ : ζ ∈ closedBall (w₀ : ℂ) (w₀ / 4)) :
    ‖psiF ν c v ζ‖ ≤ Real.exp (5 * π * |c| * w₀) *
      (v ^ (ν - 1) * Real.exp (-(4 * π * c ^ 2) * v - π * w₀ ^ 2 / 2 / v)) := by
  unfold psiF
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hv.le _),
    Complex.norm_exp, re_psiF_exponent, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hv.le _)
  have hd : ‖ζ - w₀‖ ≤ w₀ / 4 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hζ
  have hre : |ζ.re - w₀| ≤ w₀ / 4 := by
    have := Complex.abs_re_le_norm (ζ - w₀); simp at this; linarith
  have him : |ζ.im| ≤ w₀ / 4 := by
    have := Complex.abs_im_le_norm (ζ - w₀); simp at this; linarith
  obtain ⟨hr1, hr2⟩ := abs_le.mp hre
  have hi2 : ζ.im ^ 2 ≤ (w₀ / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  have hac : ζ.re * c ≤ 5 * w₀ / 4 * |c| := by
    calc ζ.re * c ≤ ζ.re * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by linarith)
      _ ≤ 5 * w₀ / 4 * |c| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c)
  have key : w₀ ^ 2 / 2 - 5 * |c| * w₀ * v + 4 * c ^ 2 * v ^ 2 ≤
      (ζ.re - 2 * c * v) ^ 2 - ζ.im ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hac hv.le]
  have hpv : 0 < π / v := div_pos Real.pi_pos hv
  have e : 5 * π * |c| * w₀ + (-(4 * π * c ^ 2) * v - π * w₀ ^ 2 / 2 / v) =
      -(π / v * (w₀ ^ 2 / 2 - 5 * |c| * w₀ * v + 4 * c ^ 2 * v ^ 2)) := by
    field_simp; ring
  rw [e, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left key hpv.le

theorem integrableOn_psi_bound (ν : ℝ) {c w₀ : ℝ} (hc : c ≠ 0) (hw₀ : 0 < w₀) :
    IntegrableOn (fun v ↦ Real.exp (5 * π * |c| * w₀) *
      (v ^ (ν - 1) * Real.exp (-(4 * π * c ^ 2) * v - π * w₀ ^ 2 / 2 / v))) (Ioi 0) :=
  (integrableOn_jInt ν (by positivity) (by positivity)).const_mul _

theorem ae_norm_psiF_le (ν : ℝ) (c : ℝ) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ζ ∈ closedBall (w₀ : ℂ) (w₀ / 4),
      ‖psiF ν c v ζ‖ ≤ Real.exp (5 * π * |c| * w₀) *
        (v ^ (ν - 1) * Real.exp (-(4 * π * c ^ 2) * v - π * w₀ ^ 2 / 2 / v)) :=
  (ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun _ hv _ hζ ↦ norm_psiF_le hw₀ hv hζ)

/-- `Ψ_ν(c, ·)` is holomorphic on the disc `|ζ − w₀| < w₀/8`. -/
theorem differentiableOn_psiC (ν : ℝ) {c w₀ : ℝ} (hc : c ≠ 0) (hw₀ : 0 < w₀) :
    DifferentiableOn ℂ (psiC ν c) (ball (w₀ : ℂ) (w₀ / 4 / 2)) :=
  differentiableOn_integral (fun v ↦ differentiable_psiF ν c v)
    (fun ζ ↦ (measurable_psiF ν c ζ).aestronglyMeasurable) (integrableOn_psi_bound ν hc hw₀)
    (by positivity) (ae_norm_psiF_le ν c hw₀)

/-- **Differentiation under the `v`-integral** (the construction sheet's 5′):
`∂_w^k Ψ_ν(c, w)|_{w₀} = ∫₀^∞ ∂_w^k (v^{ν−1} e^{−π(w − 2cv)²/v})|_{w₀} dv`. -/
theorem iteratedDeriv_psiC (ν : ℝ) {c w₀ : ℝ} (hc : c ≠ 0) (hw₀ : 0 < w₀) (k : ℕ) :
    iteratedDeriv k (psiC ν c) w₀ = ∫ v in Ioi (0 : ℝ), iteratedDeriv k (psiF ν c v) w₀ :=
  iteratedDeriv_integral (fun v ↦ differentiable_psiF ν c v)
    (fun ζ ↦ (measurable_psiF ν c ζ).aestronglyMeasurable) (integrableOn_psi_bound ν hc hw₀)
    (by positivity) (ae_norm_psiF_le ν c hw₀) k (mem_ball_self (by positivity))

/-! ## The closed forms, continued to the disc -/

/-- `θ_m(4πcx)/(2c(8πc²)^m)`, the closed form of `Ψ_{m+1/2}(c, x)` for `c, x > 0`. -/
noncomputable def gPos (m : ℕ) (c x : ℝ) : ℝ :=
  (besselTheta m).eval (4 * π * c * x) / (2 * c * (8 * π * c ^ 2) ^ m)

/-- The entire continuation of `gPos`. -/
noncomputable def gPosC (m : ℕ) (c : ℝ) (ζ : ℂ) : ℂ :=
  aeval (((4 * π * c : ℝ) : ℂ) * ζ) (besselTheta m) / ((2 * c * (8 * π * c ^ 2) ^ m : ℝ) : ℂ)

/-- `e^{−8πcx} θ_m(4πcx)/(2c(8πc²)^m)`, the closed form of `Ψ_{m+1/2}(−c, x)`. -/
noncomputable def gNeg (m : ℕ) (c x : ℝ) : ℝ := Real.exp (-(8 * π * c * x)) * gPos m c x

noncomputable def gNegC (m : ℕ) (c : ℝ) (ζ : ℂ) : ℂ :=
  cexp (-(((8 * π * c : ℝ) : ℂ) * ζ)) * gPosC m c ζ

theorem gPos_ofReal (m : ℕ) (c x : ℝ) : ((gPos m c x : ℝ) : ℂ) = gPosC m c x := by
  unfold gPos gPosC
  rw [show ((4 * π * c : ℝ) : ℂ) * (x : ℂ) = algebraMap ℝ ℂ (4 * π * c * x) by
    simp [Complex.ofReal_mul], aeval_algebraMap_apply_eq_algebraMap_eval]
  push_cast
  rfl

theorem gNeg_ofReal (m : ℕ) (c x : ℝ) : ((gNeg m c x : ℝ) : ℂ) = gNegC m c x := by
  unfold gNeg gNegC
  rw [Complex.ofReal_mul, gPos_ofReal]
  push_cast
  rfl

theorem differentiable_gPosC (m : ℕ) (c : ℝ) : Differentiable ℂ (gPosC m c) := by
  have h1 : Differentiable ℂ fun ζ : ℂ ↦ aeval ζ (besselTheta m) :=
    (besselTheta m).differentiable_aeval
  have h2 : Differentiable ℂ fun ζ : ℂ ↦ ((4 * π * c : ℝ) : ℂ) * ζ :=
    differentiable_id.const_mul _
  exact (h1.comp h2).div_const _

theorem differentiable_gNegC (m : ℕ) (c : ℝ) : Differentiable ℂ (gNegC m c) := by
  unfold gNegC
  exact ((differentiable_id.const_mul _).neg.cexp).mul (differentiable_gPosC m c)

theorem tendsto_ofReal_nhdsNE (w₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] w₀) (𝓝[≠] (w₀ : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht ↦ by
      simpa [Complex.ofReal_inj] using ht⟩

/-- The identity theorem on the disc: an analytic function on `|ζ − w₀| < w₀/8` that agrees with
an entire one at the real points `t > 0` agrees with it on the disc. -/
theorem eqOn_ball_of_real {f g : ℂ → ℂ} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hf : DifferentiableOn ℂ f (ball (w₀ : ℂ) (w₀ / 4 / 2))) (hg : Differentiable ℂ g)
    (hfg : ∀ t : ℝ, 0 < t → f t = g t) : EqOn f g (ball (w₀ : ℂ) (w₀ / 4 / 2)) := by
  refine (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
    (mem_ball_self (by positivity)) ?_
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] w₀, f (t : ℂ) = g (t : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hw₀)] with t ht
    exact hfg t ht
  exact (tendsto_ofReal_nhdsNE w₀).frequently_map _ (fun _ h ↦ h) hev.frequently

theorem psiC_eqOn_pos {c w₀ : ℝ} (hc : 0 < c) (hw₀ : 0 < w₀) (m : ℕ) :
    EqOn (psiC ((m : ℝ) + 1 / 2) c) (gPosC m c) (ball (w₀ : ℂ) (w₀ / 4 / 2)) :=
  eqOn_ball_of_real hw₀ (differentiableOn_psiC _ hc.ne' hw₀) (differentiable_gPosC m c)
    fun t ht ↦ by rw [psiC_ofReal, psiInt_closed hc ht m, ← gPos_ofReal]; rfl

theorem psiC_eqOn_neg {c w₀ : ℝ} (hc : 0 < c) (hw₀ : 0 < w₀) (m : ℕ) :
    EqOn (psiC ((m : ℝ) + 1 / 2) (-c)) (gNegC m c) (ball (w₀ : ℂ) (w₀ / 4 / 2)) :=
  eqOn_ball_of_real hw₀ (differentiableOn_psiC _ (neg_ne_zero.mpr hc.ne') hw₀)
    (differentiable_gNegC m c) fun t ht ↦ by
      rw [psiC_ofReal, psiInt_neg, psiInt_closed hc ht m, ← gNeg_ofReal]; rfl

/-- **The one-sign observation, complex form, `c > 0`**: `∂^{m+1} Ψ_{m+1/2}(c, ·)|_{w₀} = 0`. -/
theorem iteratedDeriv_psiC_pos {c w₀ : ℝ} (hc : 0 < c) (hw₀ : 0 < w₀) (m : ℕ) :
    iteratedDeriv (m + 1) (psiC ((m : ℝ) + 1 / 2) c) w₀ = 0 := by
  have h1 : psiC ((m : ℝ) + 1 / 2) c =ᶠ[𝓝 (w₀ : ℂ)] gPosC m c :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
      (psiC_eqOn_pos hc hw₀ m)
  have h2 : gPos m c =ᶠ[𝓝 w₀] fun w ↦ psiInt ((m : ℝ) + 1 / 2) c w := by
    filter_upwards [Ioi_mem_nhds hw₀] with t ht
    rw [psiInt_closed hc ht m]; rfl
  rw [h1.iteratedDeriv_eq, ← ofReal_iteratedDeriv (differentiable_gPosC m c) (gPos_ofReal m c),
    h2.iteratedDeriv_eq, iteratedDeriv_psiInt_pos hc hw₀ m, Complex.ofReal_zero]

/-- **The one-sign observation, complex form, `c < 0`**:
`∂^{m+1} Ψ_{m+1/2}(−c, ·)|_{w₀} = 2π(−2)^{m+1}(2πw₀)^m e^{−8πcw₀}`. -/
theorem iteratedDeriv_psiC_neg {c w₀ : ℝ} (hc : 0 < c) (hw₀ : 0 < w₀) (m : ℕ) :
    iteratedDeriv (m + 1) (psiC ((m : ℝ) + 1 / 2) (-c)) w₀ =
      ((2 * π * (-2) ^ (m + 1) * (2 * π * w₀) ^ m * Real.exp (-(8 * π * c * w₀)) : ℝ) : ℂ) := by
  have h1 : psiC ((m : ℝ) + 1 / 2) (-c) =ᶠ[𝓝 (w₀ : ℂ)] gNegC m c :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
      (psiC_eqOn_neg hc hw₀ m)
  have h2 : gNeg m c =ᶠ[𝓝 w₀] fun w ↦ psiInt ((m : ℝ) + 1 / 2) (-c) w := by
    filter_upwards [Ioi_mem_nhds hw₀] with t ht
    rw [psiInt_neg, psiInt_closed hc ht m]; rfl
  rw [h1.iteratedDeriv_eq, ← ofReal_iteratedDeriv (differentiable_gNegC m c) (gNeg_ofReal m c),
    h2.iteratedDeriv_eq, iteratedDeriv_psiInt_neg hc hw₀ m]

/-! ## The `s^λ`-kernel and its `v`-integral -/

/-- The Gaussian `e^{−π(ζ − 2jv)²/v}`. -/
noncomputable def gaussW (j v : ℝ) (ζ : ℂ) : ℂ := cexp (-(π * (ζ - 2 * j * v) ^ 2 / v))

theorem psiF_eq (ν c v : ℝ) : psiF ν c v = fun ζ ↦ ((v ^ (ν - 1) : ℝ) : ℂ) * gaussW c v ζ := rfl

/-- `D_λ(y, w₀, j; v) = ∂_s^λ exp(−π(w₀ + is/(πy))²/v + 4ijs/y)|_{s = 0}`: the `s`-part of the
`(n, j)`-term of the kernel (`w₀ = yn/2`), without the factors `e(jxn) e(j²τ)`. -/
noncomputable def dKer (lam : ℕ) (y w₀ j v : ℝ) : ℂ :=
  iteratedDeriv lam
    (fun s : ℂ ↦ cexp (-(π * (w₀ + I * s / (π * y)) ^ 2 / v) + 4 * I * j * s / y)) 0

/-- **The chain rule from `s` to `w`**: with `w = w₀ + is/(πy)`,
`D_λ = e^{4πj²v − 4πjw₀} (i/(πy))^λ ∂_w^λ e^{−π(w − 2jv)²/v}|_{w₀}` (completing the square). -/
theorem dKer_eq {y v : ℝ} (hy : y ≠ 0) (hv : v ≠ 0) (lam : ℕ) (w₀ j : ℝ) :
    dKer lam y w₀ j v = cexp (4 * π * j ^ 2 * v - 4 * π * j * w₀) * (I / (π * y)) ^ lam *
      iteratedDeriv lam (gaussW j v) w₀ := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv
  have hfun : (fun s : ℂ ↦ cexp (-(π * (w₀ + I * s / (π * y)) ^ 2 / v) + 4 * I * j * s / y)) =
      fun s ↦ cexp (4 * π * j ^ 2 * v - 4 * π * j * w₀) *
        (fun t ↦ gaussW j v (t + w₀)) (I / (π * y) * s) := by
    funext s
    simp only [gaussW]
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring_nf
  have hc : ContDiff ℂ lam (fun t ↦ gaussW j v (t + w₀)) := by unfold gaussW; fun_prop
  have h1 := congrFun (iteratedDeriv_comp_const_mul hc (I / (π * y))) 0
  have h2 := congrFun (iteratedDeriv_comp_add_const lam (gaussW j v) (w₀ : ℂ)) (I / (π * y) * 0)
  rw [mul_zero, zero_add] at h2
  rw [mul_zero] at h1
  unfold dKer
  rw [hfun, iteratedDeriv_const_mul_field, h1, h2]
  ring

/-- `V_λ(y, w₀, j) = ∫₀^∞ v^{λ−3/2} e^{−4πj²v} D_λ(y, w₀, j; v) dv`, the `v`-integral of the
`(n, j)`-term after the `u`-integral (the measure `dv/v²` against `v^{λ+1/2}`). -/
noncomputable def vKer (lam : ℕ) (y w₀ j : ℝ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), ((v ^ ((lam : ℝ) - 3 / 2) * Real.exp (-(4 * π * j ^ 2 * v)) : ℝ) : ℂ) *
    dKer lam y w₀ j v

/-- **The `v`-integral through `Ψ`**:
`V_{m+1} = e^{−4πjw₀} (i/(πy))^{m+1} ∂^{m+1}Ψ_{m+1/2}(j, ·)|_{w₀}`
(`dKer_eq`, then differentiation under the integral sign, `iteratedDeriv_psiC`). -/
theorem vKer_eq {y w₀ j : ℝ} (hy : 0 < y) (hw₀ : 0 < w₀) (hj : j ≠ 0) (m : ℕ) :
    vKer (m + 1) y w₀ j = cexp (-(4 * π * j * w₀)) * (I / (π * y)) ^ (m + 1) *
      iteratedDeriv (m + 1) (psiC ((m : ℝ) + 1 / 2) j) w₀ := by
  rw [iteratedDeriv_psiC _ hj hw₀, ← integral_const_mul]
  unfold vKer
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv0 : v ≠ 0 := (mem_Ioi.mp hv).ne'
  rw [dKer_eq hy.ne' hv0, psiF_eq, iteratedDeriv_const_mul_field]
  have hexp : (((m + 1 : ℕ) : ℝ) - 3 / 2) = (m : ℝ) + 1 / 2 - 1 := by push_cast; ring
  rw [hexp]
  have hE : ((Real.exp (-(4 * π * j ^ 2 * v)) : ℝ) : ℂ) *
      cexp (4 * π * j ^ 2 * v - 4 * π * j * w₀) = cexp (-(4 * π * j * w₀)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Complex.ofReal_mul]
  linear_combination (((v ^ ((m : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) * (I / (π * y)) ^ (m + 1) *
    iteratedDeriv (m + 1) (gaussW j v) w₀) * hE

/-- **The `j > 0` terms vanish**: `V_λ(y, w₀, j) = 0` for `j > 0`. -/
theorem vKer_pos {y w₀ j : ℝ} (hy : 0 < y) (hw₀ : 0 < w₀) (hj : 0 < j) (m : ℕ) :
    vKer (m + 1) y w₀ j = 0 := by
  rw [vKer_eq hy hw₀ hj.ne' m, iteratedDeriv_psiC_pos hj hw₀ m, mul_zero]

/-- **The `j < 0` terms**: for `J > 0`,
`V_{m+1}(y, w₀, −J) = (i/(πy))^{m+1} 2π(−2)^{m+1} (2πw₀)^m e^{−4πJw₀}`. -/
theorem vKer_neg {y w₀ J : ℝ} (hy : 0 < y) (hw₀ : 0 < w₀) (hJ : 0 < J) (m : ℕ) :
    vKer (m + 1) y w₀ (-J) = (I / (π * y)) ^ (m + 1) *
      ((2 * π * (-2) ^ (m + 1) * (2 * π * w₀) ^ m * Real.exp (-(4 * π * J * w₀)) : ℝ) : ℂ) := by
  rw [vKer_eq hy hw₀ (neg_ne_zero.mpr hJ.ne') m, iteratedDeriv_psiC_neg hJ hw₀ m]
  have hE : cexp (-(4 * π * ((-J : ℝ) : ℂ) * w₀)) * ((Real.exp (-(8 * π * J * w₀)) : ℝ) : ℂ) =
      ((Real.exp (-(4 * π * J * w₀)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  push_cast at hE ⊢
  linear_combination ((I / (π * y)) ^ (m + 1) * (2 * π * (-2) ^ (m + 1) * (2 * π * w₀) ^ m)) * hE

/-- **The `j < 0` terms at `w₀ = yn/2`**: `V_{m+1}(y, yn/2, −J) = (−2i)^{m+1} (2/y) nᵐ e^{−2πJny}`;
the power of `J` has cancelled. -/
theorem vKer_neg_half {y n J : ℝ} (hy : 0 < y) (hn : 0 < n) (hJ : 0 < J) (m : ℕ) :
    vKer (m + 1) y (y * n / 2) (-J) =
      (-2 * I) ^ (m + 1) * (2 / y) * n ^ m * Real.exp (-(2 * π * J * n * y)) := by
  rw [vKer_neg hy (by positivity) hJ m]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have he : Real.exp (-(4 * π * J * (y * n / 2))) = Real.exp (-(2 * π * J * n * y)) := by
    congr 1; ring
  rw [he]
  push_cast
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, pow_succ (π : ℂ), pow_succ (y : ℂ), div_pow,
    mul_pow]
  field_simp

end TauTrack.ShimuraKohnen
