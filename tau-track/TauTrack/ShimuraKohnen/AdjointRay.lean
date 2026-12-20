module

public import TauTrack.ShimuraKohnen.AdjointUnfold
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# Stage (d3) of Kohnen–Zagier at `D = −4`, part one: the ray integral of `ΔE₆ ⊗ χ₋₄`

Round 12, item 1 (d3). `F = twistF = ΔE₆ ⊗ χ₋₄ ∈ S₁₈(Γ₁(16))` (`TwistCentral`).

**Decay.** **`exists_norm_le_exp_of_le_im`**: on `Γ₁(N)`, `k = 2n + 2`, for every `A > 0`,
`|F(τ)| ≤ C e^{−2π Im τ}` on `Im τ ≥ A` (the `q`-expansion with `Σ |bⱼ| e^{−2πAj} < ∞`).
`twistF_fricke` (`F(−1/(16z)) = −(4z)^{18} F(z)`, S75's `TwistFricke` with `χ₋₄(−1) = −1`),
`norm_twistF_eq_fricke`, `im_frickeGL_smul`: decay at the cusp `0`.

**The ray integral** `rayF w = Φ(w) = ∫₀^∞ y⁸ w⁹ F(yw) dy`. **`exists_ray_bound`**: on the disc
`|w − w₀| < Im w₀/2`, `|y⁸ w⁹ F(yw)| ≤ R⁹C(y⁸ e^{−2πδy} + K y¹⁰ 1_{y ≤ Y})` (Fricke for `y ≤ Y`,
`xᴺe^{−εx} ≤ N!/εᴺ`). **`analyticOnNhd_rayF`** (TauCeti's
`analyticOnNhd_integral_of_dominated`), **`rayF_ofReal_mul_I`** (`Φ(sI) = Φ(I)`, `y ↦ y/s`),
**`rayF_eq_rayF_I`**: `Φ` is constant on `ℍ` (identity theorem on the convex half-plane). This
is the rotation of the Mellin contour of round 11's sheet, done without termwise integration.

**The value.** `mellin_axisN_twistF` (`Λ₁₆(9, F) = 4⁹ ∫₀^∞ y⁸ F(iy) dy`), `integral_ray_I`,
**`rayF_eq`**: `Φ(w) = i⁹ · 8!/(2π)⁹ · L(ΔE₆ ⊗ χ₋₄, 9)` for every `w ∈ ℍ`
(`TwistCentral.L_center_eq` at `n = 8`, `N = 16`).

No named inputs. No novelty is claimed.

**Links reached.** The Mellin transform along any ray `y(t + i)` equals the one along `iℝ₊`:
Hecke's integral representation of the central value, with the Fricke law supplying decay in
sectors at `0`; with `TwistCentral` it makes `L(ΔE₆ ⊗ χ₋₄, 9)` the value of a holomorphic
function constant on `ℍ`.

Sources: Hecke, *Math. Ann.* 112 (1936); Kohnen–Zagier, *Invent. Math.* 64 (1981), §II
`[memory]`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen

open TauCeti TauCeti.Multiquadratic CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open TauTrack.S75.TwistFricke (chiD coe_frickeGL_smul)

/-! ## Exponential decay at `∞` from the `q`-expansion -/

section QBound

variable {N : ℕ} [NeZero N] {k : ℤ} (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)

/-- **`|F(τ)| ≤ C_A e^{−2π Im τ}` on `Im τ ≥ A`**, for every `A > 0` (Hecke's bound makes
`Σ |bⱼ| e^{−2πAj}` converge). -/
theorem exists_norm_le_exp_of_le_im {n : ℕ} (hk : k = 2 * n + 2) {A : ℝ} (hA : 0 < A) :
    ∃ C, 0 ≤ C ∧ ∀ τ : ℍ, A ≤ τ.im → ‖F τ‖ ≤ C * Real.exp (-(2 * π * τ.im)) := by
  have hS := summable_norm_coeff_mul_exp F hk (by positivity : 0 < 2 * π * A)
  set S := ∑' j : ℕ, ‖(qExpansion 1 F).coeff j‖ * Real.exp (-(2 * π * A) * j)
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨Real.exp (2 * π * A) * S, by positivity, fun τ hτ ↦ ?_⟩
  have h := ModularForm.hasSum_qExpansion (f := F) one_pos (one_mem_strictPeriods_Gamma1_map N) τ
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-(2 * π * τ.im)) := by
    rw [Function.Periodic.norm_qParam]
    congr 1
    simp only [UpperHalfPlane.coe_im, div_one]
    ring
  have hb : ∀ j : ℕ, ‖(qExpansion 1 F).coeff j • Function.Periodic.qParam 1 (τ : ℂ) ^ j‖ ≤
      Real.exp (-(2 * π * τ.im)) * (Real.exp (2 * π * A) *
        (‖(qExpansion 1 F).coeff j‖ * Real.exp (-(2 * π * A) * j))) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [qExpansion_coeff_zero_cusp F]
    · rw [norm_smul, norm_pow, hq, ← Real.exp_natCast_mul]
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have he : Real.exp (j * -(2 * π * τ.im)) ≤
          Real.exp (-(2 * π * τ.im)) * (Real.exp (2 * π * A) * Real.exp (-(2 * π * A) * j)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hπ := Real.pi_pos
        nlinarith [mul_nonneg (mul_nonneg hπ.le (sub_nonneg.2 hj1)) (sub_nonneg.2 hτ)]
      calc ‖(qExpansion 1 F).coeff j‖ * Real.exp (j * -(2 * π * τ.im))
          ≤ ‖(qExpansion 1 F).coeff j‖ * (Real.exp (-(2 * π * τ.im)) *
              (Real.exp (2 * π * A) * Real.exp (-(2 * π * A) * j))) := by gcongr
        _ = _ := by ring
  have hs2 : Summable fun j : ℕ ↦ Real.exp (-(2 * π * τ.im)) * (Real.exp (2 * π * A) *
      (‖(qExpansion 1 F).coeff j‖ * Real.exp (-(2 * π * A) * j))) :=
    (hS.mul_left _).mul_left _
  have hs1 : Summable fun j : ℕ ↦
      ‖(qExpansion 1 F).coeff j • Function.Periodic.qParam 1 (τ : ℂ) ^ j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hs2
  rw [← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs1).trans ((Summable.tsum_le_tsum hb hs1 hs2).trans ?_)
  rw [tsum_mul_left, tsum_mul_left]
  exact le_of_eq (by ring)

end QBound

/-! ## The twist `F = ΔE₆ ⊗ χ₋₄` near the cusps `∞` and `0` -/

section TwistBounds

/-- `F = ΔE₆ ⊗ χ₋₄ ∈ S₁₈(Γ₁(16))`. -/
noncomputable abbrev twistF := twistOne chiNeg4 deltaE6

theorem natAbs_neg_four_cast : (((-4 : ℤ).natAbs : ℕ) : ℂ) = 4 := by norm_num

theorem frickeGL_smul_frickeGL_smul (L : ℕ) [NeZero L] (w : ℍ) :
    frickeGL ℝ L • (frickeGL ℝ L • w) = w := by
  apply UpperHalfPlane.ext
  rw [coe_frickeGL_smul, coe_frickeGL_smul]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hw : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  field_simp

/-- **Fricke for the twist**: `F(−1/(16z)) = −(4z)^{18} F(z)` (`χ₋₄(−1) = −1`). -/
theorem twistF_fricke (z : ℍ) :
    twistF (frickeGL ℝ ((-4 : ℤ).natAbs ^ 2) • z) = -((4 : ℂ) * z) ^ 18 * twistF z := by
  have h := twistOne_fricke_apply (ψ := chiNeg4) (isPrimitive_fundamentalDiscriminantCharCast
    isFundamentalDiscr_neg_four) (fundamentalDiscriminantCharCast_isQuadratic
    isFundamentalDiscr_neg_four) deltaE6 z
  have hm : chiNeg4 (-1) = -1 := by
    rw [chiNeg4, chiD_neg_one]
    norm_num
  rw [natAbs_neg_four_cast, hm] at h
  rw [h]
  ring

theorem coe_fricke_sixteen (w : ℍ) :
    ((frickeGL ℝ ((-4 : ℤ).natAbs ^ 2) • w : ℍ) : ℂ) = -1 / (16 * (w : ℂ)) := by
  rw [coe_frickeGL_smul]
  norm_num

/-- **Decay at `0`**: `|F(w)| = |4w|^{−18} |F(−1/(16w))|`. -/
theorem norm_twistF_eq_fricke (w : ℍ) :
    ‖twistF w‖ = (4 * ‖(w : ℂ)‖)⁻¹ ^ 18 *
      ‖twistF (frickeGL ℝ ((-4 : ℤ).natAbs ^ 2) • w)‖ := by
  have hw : w = frickeGL ℝ ((-4 : ℤ).natAbs ^ 2) • (frickeGL ℝ ((-4 : ℤ).natAbs ^ 2) • w) :=
    (frickeGL_smul_frickeGL_smul _ w).symm
  have hw0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  have hn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  conv_lhs => rw [hw, twistF_fricke]
  rw [norm_mul, norm_neg, norm_pow, norm_mul, coe_fricke_sixteen, norm_div, norm_neg, norm_one,
    norm_mul]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
  rw [h4, h16]
  field_simp
  norm_num

/-- `Im(−1/(16w)) = Im w/(16|w|²)`. -/
theorem im_frickeGL_smul (w : ℍ) :
    (frickeGL ℝ ((-4 : ℤ).natAbs ^ 2) • w).im = w.im / (16 * ‖(w : ℂ)‖ ^ 2) := by
  rw [← UpperHalfPlane.coe_im, coe_fricke_sixteen]
  have hw0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  have hn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  rw [div_im, Complex.normSq_eq_norm_sq]
  simp only [neg_re, neg_im, one_re, one_im, mul_re, mul_im]
  norm_num
  field_simp

end TwistBounds

/-! ## The ray integral `Φ(w) = ∫₀^∞ y⁸ w⁹ F(yw) dy` is holomorphic and constant on `ℍ` -/

section Ray

/-- `F` on `ℂ` (Mathlib's `ofComplex`; only `Im w > 0` matters). -/
noncomputable def twistFC (w : ℂ) : ℂ := twistF (ofComplex w)

theorem differentiableOn_twistFC : DifferentiableOn ℂ twistFC {w | 0 < w.im} := by
  have h : DifferentiableOn ℂ (fun w ↦ twistF (ofComplex w)) {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo _)
  exact h

/-- **The ray integral** `Φ(w) = ∫₀^∞ y⁸ w⁹ F(yw) dy`. -/
noncomputable def rayF (w : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ 8 * w ^ 9 * twistFC (y * w)

theorem im_ofReal_mul_pos {y : ℝ} (hy : 0 < y) {w : ℂ} (hw : 0 < w.im) :
    0 < ((y : ℂ) * w).im := by
  rw [Complex.im_ofReal_mul]
  exact mul_pos hy hw

theorem continuousOn_ray {w : ℂ} (hw : 0 < w.im) :
    ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ 8 * w ^ 9 * twistFC (y * w)) (Ioi 0) := by
  have h0 : Continuous fun y : ℝ ↦ (y : ℂ) * w := by fun_prop
  have hm : MapsTo (fun y : ℝ ↦ (y : ℂ) * w) (Ioi 0) {w : ℂ | 0 < w.im} :=
    fun y hy ↦ im_ofReal_mul_pos hy hw
  have hc : ContinuousOn twistFC {w : ℂ | 0 < w.im} := differentiableOn_twistFC.continuousOn
  have h1 : ContinuousOn (fun y : ℝ ↦ twistFC (y * w)) (Ioi 0) :=
    hc.comp h0.continuousOn hm
  have h2 : Continuous fun y : ℝ ↦ (y : ℂ) ^ 8 * w ^ 9 :=
    (continuous_ofReal.pow 8).mul continuous_const
  exact h2.continuousOn.mul h1

/-- `y⁸ e^{−cy}` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ y ^ 8 * Real.exp (-(c * y))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 8) (b := c) (by norm_num)
    (by norm_num) hc
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Domination near `w₀`**: on the disc `|w − w₀| < Im w₀/2`, `|y⁸ w⁹ F(yw)|` is bounded by
an integrable function of `y`: `e^{−2πδy}` at `∞` and, through Fricke, `y¹⁰` near `0`. -/
theorem exists_ray_bound {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧ ∀ y ∈ Ioi (0 : ℝ),
      ∀ w ∈ Metric.ball w₀ (w₀.im / 2), ‖(y : ℂ) ^ 8 * w ^ 9 * twistFC (y * w)‖ ≤ bound y := by
  set δ := w₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set R := ‖w₀‖ + δ with hR
  have hR0 : 0 < R := by positivity
  set A := δ / (4 * R) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_exp_of_le_im twistF (n := 8) (by norm_num) hA0
  set ε := π * δ / (8 * R ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  set Y := 1 / (4 * R) with hY
  set K := (4 * δ)⁻¹ ^ 18 * ((20 : ℕ).factorial / ε ^ 20) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun y ↦ R ^ 9 * C * (y ^ 8 * Real.exp (-(2 * π * δ * y)) +
    K * (Iic Y).indicator (fun y ↦ y ^ 10) y), ?_, ?_⟩
  · have h1 : IntegrableOn (fun y : ℝ ↦ y ^ 8 * Real.exp (-(2 * π * δ * y))) (Ioi 0) :=
      integrableOn_pow_mul_exp_neg (by positivity)
    have hI : IntegrableOn (fun y : ℝ ↦ y ^ 10) (Icc 0 Y) :=
      (continuous_pow 10).integrableOn_Icc
    have h2 : IntegrableOn ((Iic Y).indicator fun y : ℝ ↦ y ^ 10) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic]
      exact hI.mono_set fun y hy ↦ ⟨hy.2.le, hy.1⟩
    exact (h1.add (h2.const_mul K)).const_mul (R ^ 9 * C)
  · intro y hy w hw
    dsimp only
    have hy0 : 0 < y := hy
    have hd : ‖w - w₀‖ < δ := by rwa [Metric.mem_ball, Complex.dist_eq] at hw
    have hwim : δ < w.im := by
      have h1 := (abs_le.mp (Complex.abs_im_le_norm (w - w₀))).1
      rw [sub_im] at h1
      linarith
    have hwR : ‖w‖ < R := by
      have := norm_sub_norm_le w w₀
      linarith
    have hwn : δ < ‖w‖ := hwim.trans_le (Complex.im_le_norm w)
    have hwim' : δ ≤ w.im := hwim.le
    have hwR' : ‖w‖ ≤ R := hwR.le
    have hwn0 : ‖w‖ ≠ 0 := (hδ0.trans hwn).ne'
    have him : 0 < ((y : ℂ) * w).im := im_ofReal_mul_pos hy0 (hδ0.trans hwim)
    have hFC : twistFC ((y : ℂ) * w) = twistF ⟨(y : ℂ) * w, him⟩ := by
      rw [twistFC, ofComplex_apply_of_im_pos him]
    set τ : ℍ := ⟨(y : ℂ) * w, him⟩ with hτ
    have hτim : τ.im = y * w.im := by
      rw [hτ, ← UpperHalfPlane.coe_im]
      exact Complex.im_ofReal_mul y w
    have hτn : ‖(τ : ℂ)‖ = y * ‖w‖ := by
      rw [hτ, UpperHalfPlane.coe_mk, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    rw [hFC, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hy0.le]
    have hind0 : 0 ≤ (Iic Y).indicator (fun y : ℝ ↦ y ^ 10) y :=
      Set.indicator_nonneg (fun y _ ↦ by positivity) y
    rcases le_or_gt Y y with hYy | hyY
    · have hAτ : A ≤ τ.im := by
        rw [hτim]
        calc A = Y * δ := by rw [hA, hY]; field_simp
          _ ≤ y * w.im := mul_le_mul hYy hwim' hδ0.le hy0.le
      have hF := hC τ hAτ
      have he : Real.exp (-(2 * π * τ.im)) ≤ Real.exp (-(2 * π * δ * y)) := by
        rw [Real.exp_le_exp, hτim]
        have := mul_le_mul_of_nonneg_left hwim' hy0.le
        nlinarith [Real.pi_pos]
      calc y ^ 8 * ‖w‖ ^ 9 * ‖twistF τ‖
          ≤ y ^ 8 * R ^ 9 * (C * Real.exp (-(2 * π * δ * y))) := by
            gcongr
            exact hF.trans (by gcongr)
        _ = R ^ 9 * C * (y ^ 8 * Real.exp (-(2 * π * δ * y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hK0 hind0))
            (by positivity)
    · have hyR : y * (4 * R) < 1 := by
        have h := hyY
        rw [hY, lt_div_iff₀ (by positivity)] at h
        exact h
      have hz : δ / (16 * y * R ^ 2) ≤ (frickeGL ℝ ((-4 : ℤ).natAbs ^ 2) • τ).im := by
        rw [im_frickeGL_smul, hτim, hτn,
          show y * w.im / (16 * (y * ‖w‖) ^ 2) = w.im / (16 * y * ‖w‖ ^ 2) by
            field_simp]
        have hwim0 : 0 ≤ w.im := hδ0.le.trans hwim'
        gcongr
      have hAz : A ≤ (frickeGL ℝ ((-4 : ℤ).natAbs ^ 2) • τ).im := by
        refine le_trans ?_ hz
        have h16 : 16 * y * R ^ 2 ≤ 4 * R := by
          nlinarith [mul_lt_mul_of_pos_left hyR (by positivity : (0 : ℝ) < 4 * R)]
        exact div_le_div_of_nonneg_left hδ0.le (by positivity) h16
      have hF' := hC _ hAz
      have h4 : (4 * ‖(τ : ℂ)‖)⁻¹ ≤ (4 * (y * δ))⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        rw [hτn]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn.le hy0.le) (by norm_num)
      have hFτ : ‖twistF τ‖ ≤ (4 * (y * δ))⁻¹ ^ 18 * (C * Real.exp (-(ε * y⁻¹))) := by
        rw [norm_twistF_eq_fricke τ]
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) h4 18) (hF'.trans ?_)
          (norm_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC0
        calc ε * y⁻¹ = 2 * π * (δ / (16 * y * R ^ 2)) := by
              rw [hε]
              field_simp
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
      have hE : Real.exp (-(ε * y⁻¹)) ≤ ((20 : ℕ).factorial / ε ^ 20) * y ^ 20 := by
        have h := pow_mul_exp_neg_le 20 hε0 (inv_nonneg.mpr hy0.le)
        calc Real.exp (-(ε * y⁻¹)) = (y⁻¹ ^ 20 * Real.exp (-(ε * y⁻¹))) * y ^ 20 := by
              rw [inv_pow]
              field_simp
          _ ≤ _ := by gcongr
      have hind : (Iic Y).indicator (fun y : ℝ ↦ y ^ 10) y = y ^ 10 :=
        Set.indicator_of_mem (mem_Iic.mpr hyY.le) _
      calc y ^ 8 * ‖w‖ ^ 9 * ‖twistF τ‖
          ≤ y ^ 8 * R ^ 9 * ((4 * (y * δ))⁻¹ ^ 18 *
              (C * (((20 : ℕ).factorial / ε ^ 20) * y ^ 20))) := by
            gcongr
            exact hFτ.trans (by gcongr)
        _ = R ^ 9 * C * (K * y ^ 10) := by
            rw [hK]
            field_simp
        _ ≤ _ := by
            rw [hind]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
              (by positivity)

/-- **`Φ` is holomorphic on `ℍ`** (holomorphy under the integral sign, `TauCeti`'s
`analyticOnNhd_integral_of_dominated`, with the bound `exists_ray_bound`). -/
theorem analyticOnNhd_rayF : AnalyticOnNhd ℂ rayF {w : ℂ | 0 < w.im} := by
  have hs : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h := TauCeti.analyticOnNhd_integral_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w (y : ℝ) ↦ (y : ℂ) ^ 8 * w ^ 9 * twistFC (y * w)) hs
    (fun w hw ↦ (continuousOn_ray hw).aestronglyMeasurable measurableSet_Ioi)
    (fun w₀ hw₀ ↦ by
      obtain ⟨b, hbi, hb⟩ := exists_ray_bound hw₀
      refine ⟨Metric.ball w₀ (w₀.im / 2), Metric.ball_mem_nhds _ (by
        have : 0 < w₀.im := hw₀
        positivity), b, hbi, ?_⟩
      exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun y hy w hw ↦ hb y hy w hw))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ by
      have h1 : DifferentiableOn ℂ (fun w : ℂ ↦ twistFC ((y : ℂ) * w)) {w : ℂ | 0 < w.im} :=
        DifferentiableOn.comp (g := twistFC) (f := fun w : ℂ ↦ (y : ℂ) * w)
          differentiableOn_twistFC ((differentiable_id.const_mul _).differentiableOn)
          fun w hw ↦ im_ofReal_mul_pos hy hw
      have h2 : Differentiable ℂ fun w : ℂ ↦ (y : ℂ) ^ 8 * w ^ 9 :=
        (differentiable_const _).mul (differentiable_pow 9)
      exact h2.differentiableOn.mul h1))
  exact h

/-- **Scaling**: `Φ(sI) = Φ(I)` for `s > 0` (substitute `y ↦ y/s`). -/
theorem rayF_ofReal_mul_I {s : ℝ} (hs : 0 < s) : rayF ((s : ℂ) * I) = rayF I := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ ↦ (u : ℂ) ^ 8 * I ^ 9 * twistFC (u * I)) 0 hs
  rw [mul_zero] at h
  have hc : ∀ y : ℝ, (y : ℂ) ^ 8 * ((s : ℂ) * I) ^ 9 * twistFC (y * ((s : ℂ) * I)) =
      (s : ℂ) * (((s * y : ℝ) : ℂ) ^ 8 * I ^ 9 * twistFC (((s * y : ℝ) : ℂ) * I)) := by
    intro y
    rw [show (y : ℂ) * ((s : ℂ) * I) = ((s * y : ℝ) : ℂ) * I by push_cast; ring, ofReal_mul]
    ring
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  unfold rayF
  simp_rw [hc]
  rw [integral_const_mul, h, Complex.real_smul, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hs0,
    one_mul]

/-- **`Φ` is constant on `ℍ`** (identity theorem on the connected half-plane: `Φ = Φ(I)` on the
ray `iℝ₊`, which accumulates at `I`). -/
theorem rayF_eq_rayF_I {w : ℂ} (hw : 0 < w.im) : rayF w = rayF I := by
  have hU : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hI : I ∈ {w : ℂ | 0 < w.im} := by simp
  have hT : Tendsto (fun s : ℝ ↦ (s : ℂ) * I) (𝓝[≠] 1) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun s : ℝ ↦ (s : ℂ) * I) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * I)) :=
        ((continuous_ofReal.mul continuous_const).tendsto 1)
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs h
      apply hs
      have h' : (s : ℂ) * I = 1 * I := by simpa using h
      exact_mod_cast mul_right_cancel₀ I_ne_zero h'
  have hfreq : ∃ᶠ z in 𝓝[≠] I, rayF z = (fun _ ↦ rayF I) z :=
    hT.frequently ((eventually_nhdsWithin_of_eventually_nhds
      ((lt_mem_nhds one_pos).mono fun s hs ↦ rayF_ofReal_mul_I hs)).frequently)
  exact analyticOnNhd_rayF.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hU hI
    hfreq hw

end Ray

/-! ## The value `Φ(I) = i⁹ · 8!/(2π)⁹ · L(F, 9)` -/

section Value

theorem sqrt_sixteen : Real.sqrt ((((-4 : ℤ).natAbs ^ 2 : ℕ)) : ℝ) = 4 := by
  rw [show ((((-4 : ℤ).natAbs ^ 2 : ℕ)) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem resToImagAxis_twistF {u : ℝ} (hu : 0 < u) :
    resToImagAxis (⇑twistF) u = twistFC ((u : ℂ) * I) := by
  rw [resToImagAxis_of_pos _ hu, twistFC, ofComplex_apply_of_im_pos (by simpa using hu)]
  exact congrArg _ (UpperHalfPlane.ext (mul_comm _ _))

/-- `Λ₁₆(9, F) = 4⁹ ∫₀^∞ y⁸ F(iy) dy` (Mellin transform on the axis, `t = 4y`). -/
theorem mellin_axisN_twistF :
    mellin (axisN twistF) ((8 : ℕ) + 1) =
      4 ^ 9 * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ 8 * twistFC (u * I) := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ ↦ (u : ℂ) ^ 8 * twistFC (u * I)) 0
    (b := 4⁻¹) (by norm_num)
  rw [mul_zero, inv_inv] at h
  have he : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (((8 : ℕ) : ℂ) + 1 - 1) • axisN twistF t =
      4 ^ 8 * (((4⁻¹ * t : ℝ) : ℂ) ^ 8 * twistFC (((4⁻¹ * t : ℝ) : ℂ) * I)) := by
    intro t ht
    have ht' : (0 : ℝ) < t / 4 := by
      have : (0 : ℝ) < t := ht
      positivity
    rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul, axisN, sqrt_sixteen,
      resToImagAxis_twistF ht', div_eq_inv_mul]
    push_cast
    ring
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, h,
    Complex.real_smul]
  push_cast
  ring

/-- **`∫₀^∞ y⁸ F(iy) dy = 8!/(2π)⁹ · L(F, 9)`** (`L_center_eq` at `n = 8`, `N = 16`). -/
theorem integral_ray_I :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ 8 * twistFC (u * I) =
      ((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 * ModularForm.L eighteen_pos twistF 9 := by
  have hL := L_center_eq twistF eighteen_pos 8
  rw [natCast_sq_cpow_half, frickeCompletedL_eq_mellin_axisN, mellin_axisN_twistF,
    natAbs_neg_four_cast] at hL
  generalize (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ 8 * twistFC (u * I)) = X at hL ⊢
  rw [show (9 : ℂ) = ((8 : ℕ) : ℂ) + 1 by norm_num, hL]
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hfac : ((8 : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast (8 : ℕ).factorial_ne_zero
  field_simp
  ring

/-- **`Φ(w) = i⁹ · 8!/(2π)⁹ · L(ΔE₆ ⊗ χ₋₄, 9)` for every `w ∈ ℍ`.** -/
theorem rayF_eq {w : ℂ} (hw : 0 < w.im) :
    rayF w = I ^ 9 * (((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 *
      ModularForm.L eighteen_pos twistF 9) := by
  rw [rayF_eq_rayF_I hw, ← integral_ray_I, rayF, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by ring)

end Value

end TauTrack.ShimuraKohnen
