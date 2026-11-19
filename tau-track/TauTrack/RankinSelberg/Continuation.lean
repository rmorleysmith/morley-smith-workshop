module

public import TauTrack.RankinSelberg.Residue
public import TauTrack.Zeros.EisensteinFE
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Tactic

/-!
# The continuation of the Rankin–Selberg series

For a level-one cusp form `f = ∑ aₙ qⁿ` of weight `k > 0`, with `w(z) = |f(z)|² yᵏ`,
`P = ∫_𝒟 w dμ = ⟨f, f⟩` and `Θ_z(t) = ∑_{(c, d)} e^{−πt|cz + d|²/y}` the theta function of S27,

`Φ(t) = ∫_𝒟 w(z) (Θ_z(t) − 1) dμ`

satisfies `Φ(1/t) = tΦ(t) + (t − 1)P` and decays faster than any power of `t`. So `Φ + P` is a
pair for Mathlib's abstract functional equation (`rsFEPair`; weight `1`, root number `1`,
constant terms `P`), and its completed `L`-function `Λ_RS` is meromorphic with
`Λ_RS(1 − s) = Λ_RS(s)` and simple poles at `0, 1` only. For real `σ > 1`,

`Λ_RS(σ) = π^{−σ} Γ(σ) ζ(2σ) · 2 Γ(s) (4π)^{−s} ∑ |aₙ|² n^{−s}`,  `s = σ + k − 1`

(`rsΛ_ofReal`), which continues `∑ |aₙ|² n^{−s}` to the complex plane.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, the continuation).
-/

@[expose] public section

open Complex MeasureTheory Set ModularGroup Filter Topology EisensteinSeries Asymptotics
open UpperHalfPlane hiding I
open scoped ENNReal MatrixGroups ModularForm Real

namespace TauTrack.RankinSelberg

variable {k : ℤ}

/-! ## Moments of `|f|² yᵏ` on the fundamental domain -/

/-- `y^σ ≤ E(z, σ)`: the term of the pair `(0, 1)`. -/
theorem im_rpow_le_coprimeEisenstein {σ : ℝ} (hσ : 1 < σ) (z : ℍ) :
    z.im ^ σ ≤ coprimeEisenstein σ z := by
  have hmem : (![0, 1] : Fin 2 → ℤ) ∈ gammaSet 1 1 0 := by
    rw [gammaSet_one_mem_iff]
    simp
  have hsum : Summable fun x : gammaSet 1 1 0 ↦ epsteinTerm σ z x :=
    (summable_epsteinTerm hσ z).subtype _
  have := hsum.le_tsum ⟨_, hmem⟩ fun j _ ↦ epsteinTerm_nonneg _ _ _
  refine le_trans (le_of_eq ?_) this
  simp [epsteinTerm]

theorem continuous_norm_sq_mul (f : CuspForm 𝒮ℒ k) :
    Continuous fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k :=
  ((ModularFormClass.continuous f).norm.pow 2).mul
    (UpperHalfPlane.continuous_im.zpow₀ k fun z ↦ Or.inl z.im_ne_zero)

theorem norm_sq_mul_nonneg (f : CuspForm 𝒮ℒ k) (z : ℍ) : 0 ≤ ‖f z‖ ^ 2 * z.im ^ k :=
  mul_nonneg (sq_nonneg _) (zpow_nonneg z.im_pos.le _)

/-- **Moments**: `∫_𝒟 |f|² yᵏ y^σ dμ < ∞` for `σ > 1` (bounded by the Rankin–Selberg integral). -/
theorem integrableOn_mul_im_rpow (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k * z.im ^ σ) fdo := by
  have hfin : ∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * ENNReal.ofReal (z.im ^ σ) ≠ ∞ :=
    ne_top_of_le_ne_top (lintegral_ne_top_of_one_lt hk f hσ)
      (lintegral_mono fun z ↦ by gcongr; exact im_rpow_le_coprimeEisenstein hσ z)
  have hm : Measurable fun z : ℍ ↦
      ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * ENNReal.ofReal (z.im ^ σ) :=
    (ENNReal.measurable_ofReal.comp (continuous_norm_sq_mul f).measurable).mul
      (ENNReal.measurable_ofReal.comp
        (UpperHalfPlane.continuous_im.measurable.pow_const σ))
  refine (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).congr
    (Eventually.of_forall fun z ↦ ?_)
  simp only
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_sq_mul_nonneg f z),
    ENNReal.toReal_ofReal (Real.rpow_nonneg z.im_pos.le _)]

/-! ## The theta function on the fundamental domain -/

/-- `Θ_z(1) − 1 ≤ (2/π²) E*(z, 2)`. -/
theorem epsteinTheta_one_sub_one_le (z : ℍ) :
    epsteinTheta z 1 - 1 ≤ 2 / π ^ 2 * realEisenstein 2 z := by
  have h1 := hasSum_epsteinTheta_sub_one z one_pos
  have h2 := (hasSum_realEisenstein (by norm_num : (1 : ℝ) < 2) z).mul_left (2 / π ^ 2)
  refine hasSum_le (fun x ↦ ?_) h1 h2
  have h := epsteinTheta_term_le z one_pos x
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte, zero_mul]
    exact mul_nonneg (by positivity) (epsteinTerm_nonneg _ _ _)
  · simp only [hx, ↓reduceIte, one_mul, zero_add, mul_one] at h ⊢
    exact h

/-- **Theta bound on `𝒟`**: there are `A ≥ 0`, `c > 0` with `Θ_z(t) − 1 ≤ A y² e^{−c(t − 1)/y}` for
`z ∈ 𝒟`, `t ≥ 1`. -/
theorem exists_epsteinTheta_sub_one_le_fd :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ z ∈ fd, ∀ t : ℝ, 1 ≤ t →
      epsteinTheta z t - 1 ≤ A * z.im ^ 2 * Real.exp (-(c * (t - 1) / z.im)) := by
  have hr := r₀_pos
  refine ⟨2 / π ^ 2 * (2 / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I, π * r₀ ^ 2, ?_,
    by positivity, fun z hz t ht ↦ ?_⟩
  · have : 0 ≤ realEisenstein 2 UpperHalfPlane.I := tsum_nonneg fun _ ↦ epsteinTerm_nonneg _ _ _
    positivity
  have hy := z.im_pos
  have h1 := epsteinTheta_sub_one_le z ht
  have hexp : Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) ≤
      Real.exp (-(π * r₀ ^ 2 * (t - 1) / z.im)) := by
    apply Real.exp_le_exp.mpr
    have hrr : r₀ ^ 2 ≤ r z ^ 2 := pow_le_pow_left₀ hr.le (r₀_le_r hz) 2
    have ht1 : 0 ≤ t - 1 := by linarith
    have : π * r₀ ^ 2 * (t - 1) / z.im ≤ π * (r z ^ 2 / z.im) * (t - 1) := by
      rw [show π * (r z ^ 2 / z.im) * (t - 1) = π * r z ^ 2 * (t - 1) / z.im by ring]
      gcongr
    linarith
  have hθ1 : epsteinTheta z 1 - 1 ≤ 2 / π ^ 2 * (2 / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I * z.im ^ 2 := by
    refine (epsteinTheta_one_sub_one_le z).trans ?_
    have h2 := realEisenstein_le_I (by norm_num : (1 : ℝ) < 2) hz
    rw [Real.rpow_two] at h2
    calc 2 / π ^ 2 * realEisenstein 2 z
        ≤ 2 / π ^ 2 * ((2 * z.im / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I) := by gcongr
      _ = 2 / π ^ 2 * (2 / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I * z.im ^ 2 := by ring
  have hθ0 := epsteinTheta_sub_one_nonneg z one_pos
  calc epsteinTheta z t - 1
      ≤ Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) * (epsteinTheta z 1 - 1) := h1
    _ ≤ Real.exp (-(π * r₀ ^ 2 * (t - 1) / z.im)) *
        (2 / π ^ 2 * (2 / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I * z.im ^ 2) :=
        mul_le_mul hexp hθ1 hθ0 (Real.exp_pos _).le
    _ = _ := by ring

theorem continuous_epsteinForm (x : Fin 2 → ℤ) : Continuous fun z : ℍ ↦ epsteinForm z x := by
  unfold epsteinForm
  exact (((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).norm.pow 2).div
    UpperHalfPlane.continuous_im fun z ↦ z.im_ne_zero

/-- `(t, z) ↦ Θ_z(t)` is measurable. -/
theorem measurable_epsteinTheta_uncurry :
    Measurable fun p : ℝ × ℍ ↦ epsteinTheta p.2 p.1 := by
  unfold epsteinTheta
  refine Measurable.tsum fun x ↦ ?_
  exact (Real.continuous_exp.comp ((continuous_const.mul
    ((continuous_epsteinForm x).comp continuous_snd)).mul continuous_fst)).measurable

/-- `Θ_z` is antitone in `t > 0`. -/
theorem epsteinTheta_anti (z : ℍ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    epsteinTheta z t ≤ epsteinTheta z s := by
  unfold epsteinTheta
  refine (summable_epsteinTheta_term z (hs.trans_le hst)).tsum_le_tsum (fun x ↦ ?_)
    (summable_epsteinTheta_term z hs)
  apply Real.exp_le_exp.mpr
  have := epsteinForm_nonneg z x
  have := Real.pi_pos
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (epsteinForm_nonneg z x)) (sub_nonneg.mpr hst)]

/-! ## The Rankin–Selberg theta function `Φ` -/

/-- `Φ(t) = ∫_𝒟 |f|² yᵏ (Θ_z(t) − 1) dμ`. -/
noncomputable def rsTheta (f : CuspForm 𝒮ℒ k) (t : ℝ) : ℝ :=
  ∫ z in fdo, ‖f z‖ ^ 2 * z.im ^ k * (epsteinTheta z t - 1)

/-- `P = ∫_𝒟 |f|² yᵏ dμ` (`= ⟨f, f⟩`, `toReal_lintegral_fdo_eq`). -/
noncomputable def rsNorm (f : CuspForm 𝒮ℒ k) : ℝ := ∫ z in fdo, ‖f z‖ ^ 2 * z.im ^ k

theorem rsNorm_eq (f : CuspForm 𝒮ℒ k) : rsNorm f = (peterssonInner k fd f f).re := by
  rw [rsNorm, ← toReal_lintegral_fdo_eq, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (norm_sq_mul_nonneg f)) (continuous_norm_sq_mul f).aestronglyMeasurable]

theorem measurable_epsteinTheta (t : ℝ) : Measurable fun z : ℍ ↦ epsteinTheta z t := by
  unfold epsteinTheta
  exact Measurable.tsum fun x ↦ (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_epsteinForm x)).mul continuous_const)).measurable

theorem integrableOn_rsTheta_of_one_le (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k * (epsteinTheta z t - 1)) fdo := by
  obtain ⟨A, c, hA, hc, hθ⟩ := exists_epsteinTheta_sub_one_le_fd
  have hI := (integrableOn_mul_im_rpow hk f (by norm_num : (1 : ℝ) < 2)).const_mul A
  refine hI.mono' (((continuous_norm_sq_mul f).measurable.mul
    ((measurable_epsteinTheta t).sub measurable_const)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' isOpen_fdo.measurableSet).mpr (Eventually.of_forall fun z hz ↦ ?_)
  have h0 := epsteinTheta_sub_one_nonneg z (one_pos.trans_le ht)
  have hw := norm_sq_mul_nonneg f z
  rw [Real.norm_of_nonneg (mul_nonneg hw h0), Real.rpow_two]
  have hb := hθ z (fdo_subset_fd hz) t ht
  have he : Real.exp (-(c * (t - 1) / z.im)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    have := z.im_pos
    have : 0 ≤ t - 1 := by linarith
    positivity
  calc ‖f z‖ ^ 2 * z.im ^ k * (epsteinTheta z t - 1)
      ≤ ‖f z‖ ^ 2 * z.im ^ k * (A * z.im ^ 2 * Real.exp (-(c * (t - 1) / z.im))) :=
        mul_le_mul_of_nonneg_left hb hw
    _ ≤ ‖f z‖ ^ 2 * z.im ^ k * (A * z.im ^ 2 * 1) := by gcongr
    _ = A * (‖f z‖ ^ 2 * z.im ^ k * z.im ^ 2) := by ring

/-- `Θ_z(t) − 1 = (Θ_z(1/t) − 1)/t + (1/t − 1)`. -/
theorem epsteinTheta_sub_one_eq_inv (z : ℍ) {t : ℝ} (ht : 0 < t) :
    epsteinTheta z t - 1 = (1 / t) * (epsteinTheta z (1 / t) - 1) + (1 / t - 1) := by
  have h := epsteinTheta_inv z (one_div_pos.mpr ht)
  rw [one_div_one_div] at h
  rw [h]
  field_simp
  ring

theorem integrableOn_rsTheta (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun z : ℍ ↦ ‖f z‖ ^ 2 * z.im ^ k * (epsteinTheta z t - 1)) fdo := by
  rcases le_total 1 t with h1 | h1
  · exact integrableOn_rsTheta_of_one_le hk f h1
  have h1' : 1 ≤ 1 / t := by rw [le_div_iff₀ ht, one_mul]; exact h1
  have h := ((integrableOn_rsTheta_of_one_le hk f h1').const_mul (1 / t)).add
    ((integrableOn_norm_sq_mul_fdo f).const_mul (1 / t - 1))
  refine IntegrableOn.congr_fun h (fun z _ ↦ ?_) isOpen_fdo.measurableSet
  simp only [Pi.add_apply]
  rw [epsteinTheta_sub_one_eq_inv z ht]
  ring

/-- **The functional equation of `Φ`**: `Φ(1/t) = tΦ(t) + (t − 1)P`. -/
theorem rsTheta_inv (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {t : ℝ} (ht : 0 < t) :
    rsTheta f (1 / t) = t * rsTheta f t + (t - 1) * rsNorm f := by
  rw [rsTheta, rsTheta, rsNorm, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_rsTheta hk f ht).const_mul t)
      ((integrableOn_norm_sq_mul_fdo f).const_mul (t - 1))]
  refine setIntegral_congr_fun isOpen_fdo.measurableSet fun z _ ↦ ?_
  rw [epsteinTheta_inv z ht]
  ring

theorem rsTheta_nonneg (f : CuspForm 𝒮ℒ k) {t : ℝ} (ht : 0 < t) : 0 ≤ rsTheta f t :=
  setIntegral_nonneg isOpen_fdo.measurableSet fun z _ ↦
    mul_nonneg (norm_sq_mul_nonneg f z) (epsteinTheta_sub_one_nonneg z ht)

theorem rsTheta_anti (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    rsTheta f t ≤ rsTheta f s :=
  setIntegral_mono_on (integrableOn_rsTheta hk f (hs.trans_le hst)) (integrableOn_rsTheta hk f hs)
    isOpen_fdo.measurableSet fun z _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [epsteinTheta_anti z hs hst]) (norm_sq_mul_nonneg f z)

/-! ## Decay of `Φ` -/

/-- `e^{−u} ≤ n!/uⁿ` for `u > 0`. -/
theorem exp_neg_le_factorial_div {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.exp (-u) ≤ n.factorial / u ^ n := by
  have h := Real.pow_div_factorial_le_exp u hu.le n
  rw [div_le_iff₀ (by positivity)] at h
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity), one_mul,
    mul_comm]
  exact h

/-- **`Φ(t) = O(t^{−n})`**: for each `n` there is `K` with `Φ(t) ≤ K t^{−n}` for `t ≥ 2`. -/
theorem exists_rsTheta_le (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (n : ℕ) :
    ∃ K : ℝ, ∀ t : ℝ, 2 ≤ t → rsTheta f t ≤ K * t ^ (-(n : ℝ)) := by
  obtain ⟨A, c, hA, hc, hθ⟩ := exists_epsteinTheta_sub_one_le_fd
  have hσ : (1 : ℝ) < n + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  set M := ∫ z in fdo, ‖f z‖ ^ 2 * z.im ^ k * z.im ^ ((n : ℝ) + 2)
  have hM : 0 ≤ M := setIntegral_nonneg isOpen_fdo.measurableSet fun z _ ↦
    mul_nonneg (norm_sq_mul_nonneg f z) (Real.rpow_nonneg z.im_pos.le _)
  refine ⟨A * n.factorial * (2 / c) ^ n * M, fun t ht ↦ ?_⟩
  have ht1 : 0 < t - 1 := by linarith
  have hct : 0 < c * (t - 1) := mul_pos hc ht1
  have hpt : ∀ z ∈ fdo, ‖f z‖ ^ 2 * z.im ^ k * (epsteinTheta z t - 1) ≤
      A * n.factorial / (c * (t - 1)) ^ n * (‖f z‖ ^ 2 * z.im ^ k * z.im ^ ((n : ℝ) + 2)) := by
    intro z hz
    have hy := z.im_pos
    have hw := norm_sq_mul_nonneg f z
    have hb := hθ z (fdo_subset_fd hz) t (by linarith)
    have hexp : Real.exp (-(c * (t - 1) / z.im)) ≤ n.factorial * z.im ^ n / (c * (t - 1)) ^ n := by
      refine (exp_neg_le_factorial_div (by positivity) n).trans (le_of_eq ?_)
      rw [div_pow]
      field_simp
    have hrp : z.im ^ ((n : ℝ) + 2) = z.im ^ n * z.im ^ 2 := by
      rw [Real.rpow_add hy, Real.rpow_natCast, Real.rpow_two]
    calc ‖f z‖ ^ 2 * z.im ^ k * (epsteinTheta z t - 1)
        ≤ ‖f z‖ ^ 2 * z.im ^ k * (A * z.im ^ 2 * Real.exp (-(c * (t - 1) / z.im))) :=
          mul_le_mul_of_nonneg_left hb hw
      _ ≤ ‖f z‖ ^ 2 * z.im ^ k * (A * z.im ^ 2 * (n.factorial * z.im ^ n / (c * (t - 1)) ^ n)) := by
          gcongr
      _ = A * n.factorial / (c * (t - 1)) ^ n * (‖f z‖ ^ 2 * z.im ^ k * z.im ^ ((n : ℝ) + 2)) := by
          rw [hrp]
          field_simp
  have hint := setIntegral_mono_on (integrableOn_rsTheta hk f (by linarith))
    ((integrableOn_mul_im_rpow hk f hσ).const_mul (A * n.factorial / (c * (t - 1)) ^ n))
    isOpen_fdo.measurableSet hpt
  rw [integral_const_mul] at hint
  refine hint.trans ?_
  have htn : 0 < t ^ n := by positivity
  have hfac : (0 : ℝ) ≤ A * n.factorial := by positivity
  have h2 : (c * t / 2) ^ n ≤ (c * (t - 1)) ^ n := by
    gcongr
    nlinarith
  have hkey : A * n.factorial / (c * (t - 1)) ^ n ≤ A * n.factorial * (2 / c) ^ n * t ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
    calc A * n.factorial / (c * (t - 1)) ^ n ≤ A * n.factorial / (c * t / 2) ^ n :=
          div_le_div_of_nonneg_left hfac (by positivity) h2
      _ = A * n.factorial * (2 / c) ^ n * (t ^ n)⁻¹ := by
          rw [div_pow, div_pow, mul_pow]
          field_simp
  calc A * n.factorial / (c * (t - 1)) ^ n * M
      ≤ A * n.factorial * (2 / c) ^ n * t ^ (-(n : ℝ)) * M := mul_le_mul_of_nonneg_right hkey hM
    _ = A * n.factorial * (2 / c) ^ n * M * t ^ (-(n : ℝ)) := by ring

/-- **`Φ` decays faster than any power**: `Φ(t) = O(tᵉ)` as `t → ∞` for every real `e`. -/
theorem isBigO_rsTheta (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (e : ℝ) :
    (fun t : ℝ ↦ (rsTheta f t : ℂ)) =O[atTop] (· ^ e) := by
  obtain ⟨K, hK⟩ := exists_rsTheta_le hk f (Nat.ceil (-e))
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 2] with t ht
  have ht0 : 0 < t := by linarith
  rw [Complex.norm_real, Real.norm_of_nonneg (rsTheta_nonneg f ht0),
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  refine (hK t ht).trans ?_
  have hK0 : 0 ≤ K := by
    have h1 := (rsTheta_nonneg f ht0).trans (hK t ht)
    have h2 : 0 < t ^ (-(Nat.ceil (-e) : ℝ)) := Real.rpow_pos_of_pos ht0 _
    exact nonneg_of_mul_nonneg_left h1 h2
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) hK0
  have := Nat.le_ceil (-e)
  linarith

/-! ## The functional-equation pair and the completed Rankin–Selberg function -/

theorem locallyIntegrableOn_rsTheta (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    LocallyIntegrableOn (fun t : ℝ ↦ ((rsTheta f t + rsNorm f : ℝ) : ℂ)) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hKc
  have hanti : AntitoneOn (fun t ↦ rsTheta f t + rsNorm f) K := fun s hs t _ hst ↦ by
    simp only
    linarith [rsTheta_anti hk f (hK hs) hst]
  exact Integrable.ofReal (hanti.integrableOn_isCompact hKc)

/-- **The Rankin–Selberg pair**: `Φ + P` with itself, weight `1`, root number `1`, constant
terms `P = ⟨f, f⟩`. -/
noncomputable def rsFEPair (hk : 0 < k) (f : CuspForm 𝒮ℒ k) : WeakFEPair ℂ where
  f := fun t ↦ ((rsTheta f t + rsNorm f : ℝ) : ℂ)
  g := fun t ↦ ((rsTheta f t + rsNorm f : ℝ) : ℂ)
  k := 1
  ε := 1
  f₀ := (rsNorm f : ℂ)
  g₀ := (rsNorm f : ℂ)
  hf_int := locallyIntegrableOn_rsTheta hk f
  hg_int := locallyIntegrableOn_rsTheta hk f
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun x hx ↦ by
    have hx' : (0 : ℝ) < x := hx
    rw [rsTheta_inv hk f hx', Real.rpow_one, smul_eq_mul]
    push_cast
    ring
  hf_top := fun r ↦ (isBigO_rsTheta hk f r).congr' (Eventually.of_forall fun t ↦ by simp)
    EventuallyEq.rfl
  hg_top := fun r ↦ (isBigO_rsTheta hk f r).congr' (Eventually.of_forall fun t ↦ by simp)
    EventuallyEq.rfl

/-- **The completed Rankin–Selberg function** `Λ_RS(s)`, meromorphic on `ℂ`. -/
noncomputable def rsΛ (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ := (rsFEPair hk f).Λ s

/-- `Λ_RS(s) + P/s + P/(1 − s)`, entire. -/
noncomputable def rsΛ₀ (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ := (rsFEPair hk f).Λ₀ s

theorem rsFEPair_symm (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    (rsFEPair hk f).symm = rsFEPair hk f := by
  unfold WeakFEPair.symm rsFEPair
  congr 1
  exact inv_one

/-- **The functional equation** `Λ_RS(1 − s) = Λ_RS(s)`. -/
theorem rsΛ_one_sub (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    rsΛ hk f (1 - s) = rsΛ hk f s := by
  have h := (rsFEPair hk f).functional_equation s
  have hk1 : (rsFEPair hk f).k = 1 := rfl
  have hε : (rsFEPair hk f).ε = 1 := rfl
  rw [rsFEPair_symm, hk1, hε, one_smul, Complex.ofReal_one] at h
  exact h

theorem differentiable_rsΛ₀ (hk : 0 < k) (f : CuspForm 𝒮ℒ k) : Differentiable ℂ (rsΛ₀ hk f) :=
  (rsFEPair hk f).differentiable_Λ₀

theorem rsΛ_eq_sub (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    rsΛ hk f s = rsΛ₀ hk f s - rsNorm f / s - rsNorm f / (1 - s) := by
  change (rsFEPair hk f).Λ₀ s - (1 / s) • (rsNorm f : ℂ) -
    ((1 : ℂ) / (((1 : ℝ) : ℂ) - s)) • (rsNorm f : ℂ) = _
  simp only [smul_eq_mul, Complex.ofReal_one, rsΛ₀]
  ring

/-- `Λ_RS` is holomorphic away from `s = 0, 1`. -/
theorem differentiableAt_rsΛ (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) : DifferentiableAt ℂ (rsΛ hk f) s :=
  (rsFEPair hk f).differentiableAt_Λ (Or.inl hs0) (Or.inl (by simpa [rsFEPair] using hs1))

/-- **The residue at `s = 1` is `P = ⟨f, f⟩`.** -/
theorem tendsto_rsΛ_residue_one (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    Tendsto (fun s : ℂ ↦ (s - 1) * rsΛ hk f s) (𝓝[≠] 1) (𝓝 (rsNorm f : ℂ)) := by
  have h := (rsFEPair hk f).Λ_residue_k
  have hk1 : (rsFEPair hk f).k = 1 := rfl
  have hε : (rsFEPair hk f).ε = 1 := rfl
  have hg : (rsFEPair hk f).g₀ = (rsNorm f : ℂ) := rfl
  rw [hk1, hε, hg, Complex.ofReal_one, one_smul] at h
  exact h

/-- The residue at `s = 0` is `−P`. -/
theorem tendsto_rsΛ_residue_zero (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    Tendsto (fun s : ℂ ↦ s * rsΛ hk f s) (𝓝[≠] 0) (𝓝 (-(rsNorm f : ℂ))) :=
  (rsFEPair hk f).Λ_residue_zero

/-! ## The Mellin transform of `Φ` -/

/-- **S27's Mellin transform, in `ℝ≥0∞`**: `∫₀^∞ t^{σ−1}(Θ_z(t) − 1) dt = π^{−σ}Γ(σ)E*(z, σ)`. -/
theorem lintegral_rpow_mul_epsteinTheta (z : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * (epsteinTheta z t - 1)) =
      ENNReal.ofReal (π ^ (-σ) * Real.Gamma σ * realEisenstein σ z) := by
  set g : (Fin 2 → ℤ) → ℝ → ℝ := fun x t ↦
    t ^ (σ - 1) * ((if x = 0 then 0 else 1) * Real.exp (-π * epsteinForm z x * t)) with hg
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * (epsteinTheta z t - 1)) =
      ∑' x, ENNReal.ofReal (g x t) := by
    intro t ht
    have h := (hasSum_epsteinTheta_sub_one z ht).mul_left (t ^ (σ - 1))
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ h.summable]
    intro x
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
      (mul_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le)
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_tsum]
  swap
  · intro x
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    exact (measurable_id.pow_const _).mul (measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
  have hterm : ∀ x : Fin 2 → ℤ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g x t) =
      ENNReal.ofReal (π ^ (-σ) * Real.Gamma σ * epsteinTerm σ z x) := by
    intro x
    by_cases hx : x = 0
    · simp [hg, hx, epsteinTerm_zero_vec (by linarith : σ ≠ 0)]
    · have hq := epsteinForm_pos z hx
      have h := lintegral_rpow_mul_exp (a := σ) (r := π * epsteinForm z x) (c := 1)
        (by linarith) (by positivity) zero_le_one
      have e1 : ∀ t : ℝ, g x t = 1 * (t ^ (σ - 1) * Real.exp (-(π * epsteinForm z x * t))) := by
        intro t
        simp only [hg, hx, ↓reduceIte, one_mul]
        ring_nf
      simp_rw [e1, h]
      congr 1
      rw [epsteinTerm_eq_rpow, one_div, Real.inv_rpow (by positivity),
        Real.mul_rpow Real.pi_pos.le hq.le, Real.rpow_neg Real.pi_pos.le,
        Real.rpow_neg hq.le, mul_inv]
      ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (by positivity) (epsteinTerm_nonneg _ _ _))
    ((summable_epsteinTerm hσ z).mul_left _), tsum_mul_left]
  rfl

/-- **Tonelli**: `∫₀^∞ t^{σ−1} Φ(t) dt = ∫_𝒟 |f|² yᵏ π^{−σ}Γ(σ)E*(z, σ) dμ` (in `ℝ≥0∞`). -/
theorem lintegral_rpow_mul_rsTheta (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * rsTheta f t) =
      ∫⁻ z in fdo, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) *
        ENNReal.ofReal (π ^ (-σ) * Real.Gamma σ * realEisenstein σ z) := by
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * rsTheta f t) =
      ∫⁻ z in fdo, ENNReal.ofReal
        (t ^ (σ - 1) * (‖f z‖ ^ 2 * z.im ^ k * (epsteinTheta z t - 1))) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), rsTheta,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_rsTheta hk f ht0)
        (ae_of_all _ fun z ↦ mul_nonneg (norm_sq_mul_nonneg f z)
          (epsteinTheta_sub_one_nonneg z ht0)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun isOpen_fdo.measurableSet fun z _ ↦ ?_
    rw [← lintegral_rpow_mul_epsteinTheta z hσ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← ENNReal.ofReal_mul (norm_sq_mul_nonneg f z)]
    congr 1
    ring
  · refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    exact (measurable_fst.pow_const _).mul (((continuous_norm_sq_mul f).measurable.comp
      measurable_snd).mul (measurable_epsteinTheta_uncurry.sub measurable_const))

/-- **`Λ_RS` at real `σ > 1`**: `Λ_RS(σ) = π^{−σ}Γ(σ)ζ(2σ) · 2Γ(s)(4π)^{−s} ∑ |aₙ|² n^{−s}`,
`s = σ + k − 1`. -/
theorem rsΛ_ofReal (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {σ : ℝ} (hσ : 1 < σ) :
    rsΛ hk f σ = ((π ^ (-σ) * Real.Gamma σ * (∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))) *
      (2 * gammaFactor (σ + k - 1) *
        ∑' n : ℕ, ‖(qExpansion 1 f).coeff n‖ ^ 2 * (n : ℝ) ^ (-(σ + k - 1))) : ℝ) : ℂ) := by
  have hM := (rsFEPair hk f).hasMellin (s := (σ : ℂ))
    (by show (1 : ℝ) < (σ : ℂ).re; simpa using hσ)
  have hfeq : (fun t ↦ (rsFEPair hk f).f t - (rsFEPair hk f).f₀) =
      fun t ↦ ((rsTheta f t : ℝ) : ℂ) := by
    funext t
    simp [rsFEPair]
  rw [hfeq] at hM
  set G : ℝ → ℝ := fun t ↦ t ^ (σ - 1) * rsTheta f t with hG
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • ((rsTheta f t : ℝ) : ℂ))
      (fun t ↦ ((G t : ℝ) : ℂ)) (Ioi 0) := by
    intro t ht
    simp only [hG, smul_eq_mul]
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (le_of_lt ht), ← ofReal_mul]
  have hGint : IntegrableOn G (Ioi 0) := by
    have h2 := IntegrableOn.congr_fun hM.1 hcongr measurableSet_Ioi
    refine (h2.re).congr (Eventually.of_forall fun t ↦ ?_)
    simp
  have hG0 : 0 ≤ ∫ t in Ioi 0, G t := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (rsTheta_nonneg f ht)
  rw [rsΛ, ← hM.2, mellin, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_complex_ofReal]
  congr 1
  rw [← ENNReal.toReal_ofReal hG0, ofReal_integral_eq_lintegral_ofReal hGint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (rsTheta_nonneg f ht))),
    lintegral_rpow_mul_rsTheta hk f hσ]
  have hζ0 : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ)) :=
    tsum_nonneg fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hc0 : 0 ≤ π ^ (-σ) * Real.Gamma σ * ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
      (Real.Gamma_nonneg_of_nonneg (by linarith))) hζ0
  have hpt : ∀ z : ℍ, ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) *
      ENNReal.ofReal (π ^ (-σ) * Real.Gamma σ * realEisenstein σ z) =
      ENNReal.ofReal (π ^ (-σ) * Real.Gamma σ * ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))) *
        (ENNReal.ofReal (‖f z‖ ^ 2 * z.im ^ k) * ENNReal.ofReal (coprimeEisenstein σ z)) := by
    intro z
    rw [realEisenstein_eq_tsum_mul_coprimeEisenstein hσ z,
      show π ^ (-σ) * Real.Gamma σ * ((∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))) * coprimeEisenstein σ z) =
        (π ^ (-σ) * Real.Gamma σ * ∑' n : ℕ, (n : ℝ) ^ (-(2 * σ))) * coprimeEisenstein σ z by ring,
      ENNReal.ofReal_mul hc0]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc0, toReal_lintegral_eq hk f hσ]

end TauTrack.RankinSelberg
