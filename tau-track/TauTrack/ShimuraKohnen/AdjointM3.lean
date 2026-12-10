import TauTrack.ShimuraKohnen.AdjointD
import TauTrack.ShimuraKohnen.KDatumMinusThree
import TauTrack.ShimuraKohnen.AdjointUnfold
import TauTrack.ShimuraKohnen.AdjointValue
import TauTrack.ShimuraKohnen.LiftZeroM3

/-!
# Level-9 adjoint Fourier coefficient at `D = −3`: `∫₀¹ (Φ*_{-3} ΔE₆)₁(u + iv) e(−3u/4) du`

Mirrors `AdjointFourier.lean`, `AdjointUnfold.lean`, `AdjointRay.lean`, and `AdjointValue.lean`
at `D = −3` (`kdM3`, `t = 3`, `μ = 1`, level `9 = (−3)²`).

* **(d1) The `u`-integral.** `discrim_mod_twelve_nine` (`wM3 1 Q ≠ 0 ⇒ Δ(Q) ≡ 9 (mod 12)`),
  `termDM3`, `integral_kerTermM3_u` (only `Δ(Q) = 9` survives against `e(−3u/4)`), and
  **`adjFourierM3_eq`**.
* **(d2) The orbits of discriminant `9`.** `wM3_one_smul`, `termDM3_smul`, `integrandDM3_smul`,
  `nineForm c := [0, 3, c]`, `orbitDM3Equiv : PSL₂(ℤ) × Fin 3 ≃ {Q : BQF // Q.discrim = 9}`
  (TauCeti's `Split.Classes`), `unfoldDM3`, and **`integral_fdo_nine_eq`**.
* **(d3) Ray integral for `ΔE₆ ⊗ χ₋₃` at level `9`.** `isFundamentalDiscr_neg_three`,
  `chiNeg3`, `twistF3 := twistOne chiNeg3 deltaE6`, `twistF3_fricke`, `norm_twistF3_eq_fricke`,
  `im_frickeGL_nine_smul`, `rayF3`, `exists_ray3_bound`, `analyticOnNhd_rayF3`,
  `rayF3_eq_rayF3_I`, `mellin_axisN_twistF3`, `integral_ray3_I`, and **`rayF3_eq`**:
  `rayF3 w = i⁹ · 8!/(2π)⁹ · L(ΔE₆ ⊗ χ₋₃, 9)`.
* **(d3) Birch at `D = −3` and the Gaussian.** `shear_integrandDM3`, `sum_chiNeg3`,
  `gaussSum_chiNeg3` (`g(χ₋₃) = i√3`), `twistF3_eq_birchOne`, `sum_leg3_deltaE6`
  (`Σ_{c mod 3} χ₋₃(c) f(w − c/3) = −i√3 F(w)`), `integral_unfoldDM3_deltaE6`,
  `sqrt_mul_integral_unfoldDM3`, and **`adjFourierM3_deltaE6`**:
  `∫₀¹ (Φ*_{-3} ΔE₆)₁(u + iv) e(−3u/4) du = (3/2)⁹ · 8!/π⁹ · L(ΔE₆ ⊗ χ₋₃, 9) · e^{−3πv/2}`.

No named inputs. No novelty is claimed.
-/

open Complex Filter Topology MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm ComplexConjugate

namespace TauTrack.ShimuraKohnen.MinusThree

open TauCeti TauCeti.Multiquadratic CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open TauCeti.BinaryQuadraticForm (smul_a smul_b smul_c discrim_smul splitTriangularForm)
open TauTrack.S75.TwistFricke (chiD coe_frickeGL_smul)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauTrack.Haberland (toC toC_apply planeIntegrand setIntegral_upperHalfPlane
  integrableOn_upperHalfPlane_iff)

/-! ## Stage (d1): the `u`-integral keeps the forms of discriminant `9` -/

theorem ptUV_div3_re (u : ℝ) {v : ℝ} (hv : 0 < v) :
    (((ptUV u hv : ℍ) : ℂ) / 3).re = u / 3 := by
  rw [coe_ptUV, Complex.div_ofNat_re]; simp

theorem ptUV_div3_im (u : ℝ) {v : ℝ} (hv : 0 < v) :
    (((ptUV u hv : ℍ) : ℂ) / 3).im = v / 3 := by
  rw [coe_ptUV, Complex.div_ofNat_im]; simp

/-- The `u = 0` term of the `e(3τ/4)`-coefficient of `(Φ*_{-3} f)₁` at height `v`. -/
noncomputable def termDM3 (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) : ℂ :=
  (wM3 1 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp 0 (v / 3) z.re z.im 0 Q.a Q.b Q.c))

/-- `wM3 1 Q ≠ 0` forces `Δ(Q) ≡ 9 (mod 12)`. -/
theorem discrim_mod_twelve_nine {a b c : ℤ} (h : wM3 1 a b c ≠ 0) :
    ∃ m : ℤ, b ^ 2 - 4 * a * c = 12 * m + 9 := by
  unfold wM3 at h
  by_cases h1 : (b ^ 2 - 4 * a * c) % 3 = 0 ∧ (-((b ^ 2 - 4 * a * c) / 3)) % 4 = 1
  · refine ⟨(b ^ 2 - 4 * a * c - 9) / 12, ?_⟩
    omega
  · rw [ite_eq_right h1] at h
    exact absurd rfl h

theorem sgExp_u3 (u v x y : ℝ) (a b c : ℤ) :
    sgExp (u / 3) v x y 0 a b c =
      sgExp 0 v x y 0 a b c + 2 * π * I * u * (((b : ℂ) ^ 2 - 4 * a * c) / 12) := by
  unfold sgExp
  push_cast
  ring

/-- **The `u`-integral of one `D = −3` kernel term against `e(−3u/4)`**:
only `Δ(Q) = 9` survives. -/
theorem integral_kerTermM3_u (lam : ℕ) {v : ℝ} (hv : 0 < v) (z : ℍ) (Q : BQF) :
    ∫ u in Ico (0 : ℝ) 1, (wM3 1 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / 3).re (((ptUV u hv : ℍ) : ℂ) / 3).im z.re z.im 0
        Q.a Q.b Q.c)) * cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) =
      if Q.discrim = 9 then termDM3 lam v Q z else 0 := by
  simp only [ptUV_div3_re, ptUV_div3_im]
  by_cases hW : wM3 1 Q.a Q.b Q.c = 0
  · simp [hW, termDM3]
  obtain ⟨m, hm⟩ := discrim_mod_twelve_nine hW
  have hmc : ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) = 12 * m + 9 := by exact_mod_cast hm
  have hpt : ∀ u : ℝ, (wM3 1 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (u / 3) (v / 3) z.re z.im 0 Q.a Q.b Q.c)) *
      cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) =
      termDM3 lam v Q z * cexp (2 * π * I * (m : ℂ) * u) := by
    intro u
    rw [sgExp_u3, termDM3, Complex.exp_add]
    have e : cexp (2 * π * I * u * (((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / 12)) *
        cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) = cexp (2 * π * I * (m : ℂ) * u) := by
      rw [← Complex.exp_add, hmc]
      congr 1
      ring
    rw [← e]
    ring
  simp only [hpt]
  rw [integral_const_mul, TauTrack.Siegel.integral_Ico_exp_int]
  have hd : Q.discrim = 9 ↔ m = 0 := by
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    constructor <;> intro h <;> nlinarith [h, hm]
  by_cases h9 : Q.discrim = 9
  · rw [ite_eq_left h9, ite_eq_left (hd.mp h9), mul_one]
  · rw [ite_eq_right h9, ite_eq_right (fun h ↦ h9 (hd.mpr h)), mul_zero]

/-- **Stage (d1) at `D = −3`**: for `v > 0`,
`∫₀¹ (Φ*_{-3} f)₁(u + iv) e(−3u/4) du = √v ∫_{𝒟ᵒ} (Σ_{Δ(Q) = 9} termDM3(Q, z)) f(z) y^{2λ} dμ`. -/
theorem adjFourierM3_eq {lam : ℕ} {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1, kdM3.adjMu lam 1 f (ptUV u hv) *
        cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) =
      (Real.sqrt v : ℂ) * ∫ z in ModularGroup.fdo,
        (∑' Q : BQF, if Q.discrim = 9 then termDM3 lam v Q z else 0) * f z *
          ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hmeas := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk f
  have hv3 : 0 < v / 3 := by positivity
  have ht3 : ((kdM3.t : ℕ) : ℂ) = 3 := by norm_num [kdM3, twistM3]
  have hτ3 : ∀ u : ℝ, v / 3 ≤ (((ptUV u hv : ℍ) : ℂ) / kdM3.t).im := fun u ↦ by
    rw [ht3, ptUV_div3_im]
  have hnE : ∀ u : ℝ, ‖cexp (-(2 * π * I * (3 * (u : ℂ) / 4)))‖ = 1 := fun u ↦ by
    rw [Complex.norm_exp]
    have : (-(2 * π * I * (3 * (u : ℂ) / 4))).re = 0 := by
      have e : -(2 * π * I * (3 * (u : ℂ) / 4)) = (((-(3 * π * u / 2) : ℝ) : ℂ)) * I := by
        push_cast; ring
      rw [e]; simp
    rw [this, Real.exp_zero]
  set F : ℝ → ℍ → ℂ := fun u z ↦ kdM3.twKerVD lam 1 (ptUV u hv) z * f z *
    ((z.im ^ (2 * lam) : ℝ) : ℂ) * cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hK : Continuous fun p : ℝ × ℍ ↦ kdM3.twKerVD lam 1 (ptUV p.1 hv) p.2 := by
      have := (kdM3.continuous_twKerVD_prod lam 1).comp
        (((continuous_ptUV hv).comp continuous_fst).prodMk (continuous_snd (X := ℝ) (Y := ℍ)))
      exact this
    have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
    have he : Continuous fun u : ℝ ↦ cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) := by fun_prop
    exact ((hK.mul ((continuous_cuspForm f).comp continuous_snd)).mul
      (hw.comp continuous_snd)).mul (he.comp continuous_fst)
  set K₁ := (lam.factorial : ℝ) * Real.exp (4 / (π * (v / 3))) *
    (12 + 488 / (π * (v / 3))) ^ 3 * Cf * ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))
  have hFb : ∀ u : ℝ, ∀ z ∈ ModularGroup.fdo, ‖F u z‖ ≤ Real.sqrt v * K₁ := by
    intro u z hz
    obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
    have hK := kdM3.norm_twKerD_le_kerCv lam 1 hv3 (hτ3 u) hx hy
    have hb := kerCv_mul_norm_le f lam hv3 hCf0 hCf hy
    have hy0 := z.im_pos
    simp only [hF]
    rw [norm_mul, norm_mul, norm_mul, hnE, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    unfold KDatum.twKerVD
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), coe_ptUV_im]
    have hs := Real.sqrt_nonneg v
    calc Real.sqrt v * ‖kdM3.twKerD lam 1 (↑(ptUV u hv)) z‖ * ‖f z‖ * z.im ^ (2 * lam)
        ≤ Real.sqrt v * kerCv (v / 3) lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
      _ = Real.sqrt v * (kerCv (v / 3) lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
      _ ≤ Real.sqrt v * K₁ := by gcongr
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict ModularGroup.fdo)) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable (Real.sqrt v * K₁) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod hmeas)] with p hp
    exact hFb p.1 p.2 hp.2
  have hL : ∀ u : ℝ, kdM3.adjMu lam 1 f (ptUV u hv) *
      cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) = ∫ z in ModularGroup.fdo, F u z :=
    fun u ↦ (integral_mul_const _ _).symm
  simp only [hL]
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  set T : BQF → ℝ → ℂ := fun Q u ↦ (wM3 1 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / 3).re (((ptUV u hv : ℍ) : ℂ) / 3).im z.re z.im 0
      Q.a Q.b Q.c)) * cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) with hT
  have hFT : ∀ u, F u z = ((Real.sqrt v : ℂ) * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))) *
      ∑' Q : BQF, T Q u := by
    intro u
    simp only [hF, hT]
    rw [tsum_mul_right]
    have ht := kdM3.twKerD_eq_tsum (ptUV u hv).im_pos z lam 1
    rw [ht3] at ht
    have hW : kdM3.W = wM3 := rfl
    rw [hW] at ht
    rw [← ht]
    unfold KDatum.twKerVD
    rw [coe_ptUV_im]
    ring
  set M := 14 + 5 * z.im ^ 2
  have hMK : majK z ≤ M := majK_le hx hy
  have hδ : 0 < π * (v / 3) / (4 * M) := by positivity
  set maj : BQF → ℝ := fun Q ↦ (lam.factorial : ℝ) *
    (Real.exp ((0 + 1) ^ 2 / (π * (v / 3) * (1 / 2) ^ 2)) *
      Real.exp (-(π * (v / 3) / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)))
    with hmaj
  have hmajs : Summable maj := ((summable_gauss3 hδ).mul_left _).mul_left _
  have hTb : ∀ Q u, ‖T Q u‖ ≤ maj Q := by
    intro Q u
    simp only [hT]
    rw [norm_mul, hnE, mul_one, norm_mul]
    have hW : ‖(wM3 1 Q.a Q.b Q.c : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_wM3_le 1 Q.a Q.b Q.c
    have hb := norm_qz_pow_mul_le (τ := ((ptUV u hv : ℍ) : ℂ) / 3) (z := z) (w := 0) (S := 0)
      hv3 (by norm_num : (0 : ℝ) < 1 / 2) ⟨by rw [ptUV_div3_im], hy, hMK, by simp⟩ lam Q
    exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have hTc : ∀ Q, Continuous (T Q) := by
    intro Q
    have h1 := (kdM3.continuous_kerTerm lam 1 Q).comp
      ((continuous_ptUV hv).prodMk (continuous_const (y := z)))
    have h1' : Continuous fun u : ℝ ↦ (wM3 1 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / 3).re (((ptUV u hv : ℍ) : ℂ) / 3).im z.re z.im 0
          Q.a Q.b Q.c)) := by
      simpa [Function.comp_def, ht3, show kdM3.W = wM3 from rfl] using h1
    have he : Continuous fun u : ℝ ↦ cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) := by fun_prop
    exact h1'.mul he
  have hTi : ∀ Q, Integrable (T Q) (volume.restrict (Ico (0 : ℝ) 1)) := fun Q ↦
    ((hTc Q).integrableOn_Icc (a := 0) (b := 1)).mono_set Ico_subset_Icc_self
  have hTs : Summable fun Q ↦ ∫ u in Ico (0 : ℝ) 1, ‖T Q u‖ := by
    refine Summable.of_nonneg_of_le (fun Q ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun Q ↦ ?_) hmajs
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico (0 : ℝ) 1)
      (f := fun u ↦ ‖T Q u‖) (C := maj Q) (by simp) fun u _ ↦ by
        rw [norm_norm]; exact hTb Q u
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
    simpa using h
  simp only [hFT]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hTi hTs]
  simp only [hT, integral_kerTermM3_u]
  ring

/-! ## Stage (d2): the forms of discriminant `9` and the unfolding -/

theorem wM3_one_smul (γ : SL(2, ℤ)) (Q : BQF) :
    wM3 1 (γ • Q).a (γ • Q).b (γ • Q).c = wM3 1 Q.a Q.b Q.c := by
  have hg : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  induction hg using Subgroup.closure_induction generalizing Q with
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [S_smul_form]
      exact wM3_formS 1 (Or.inr rfl) Q.a Q.b Q.c
    · rw [T_smul_form]
      have h := wM3_formT 1 (Or.inr rfl) Q.a (Q.b - 2 * Q.a) (Q.a - Q.b + Q.c)
      rw [show 2 * Q.a + (Q.b - 2 * Q.a) = Q.b by ring,
        show Q.a + (Q.b - 2 * Q.a) + (Q.a - Q.b + Q.c) = Q.c by ring] at h
      exact h.symm
  | one => rw [one_smul]
  | mul g h _ _ ihg ihh => rw [mul_smul, ihg, ihh]
  | inv g _ ihg =>
    have := ihg (g⁻¹ • Q)
    rw [smul_inv_smul] at this
    exact this.symm

theorem termDM3_eq (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) :
    termDM3 lam v Q z = (wM3 1 Q.a Q.b Q.c : ℂ) * ((evalC Q z / (z.im : ℂ) ^ 2) ^ lam *
      cexp (((-(π * (v / 3) * (Q.discrim + 2 * hypR Q z ^ 2) / 2)) : ℝ) : ℂ)) := by
  rw [termDM3, qz_eq_evalC]
  congr 3
  rw [sgExp, hypR, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  push_cast
  field_simp
  ring

theorem termDM3_smul (lam : ℕ) (v : ℝ) (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) :
    termDM3 lam v (γ • Q) (γ • z) = conj (jF γ z) ^ (2 * lam) * termDM3 lam v Q z := by
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have he : evalC (γ • Q) (γ • z : ℍ) = evalC Q z / jF γ z ^ 2 := by
    rw [← evalC_smul γ z Q, mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]
  have hq : evalC (γ • Q) (γ • z : ℍ) / (((γ • z : ℍ).im : ℝ) : ℂ) ^ 2 =
      conj (jF γ z) ^ 2 * (evalC Q z / (z.im : ℂ) ^ 2) := by
    rw [he, im_smul_eq]
    field_simp
  rw [termDM3_eq, termDM3_eq, wM3_one_smul, discrim_smul, hypR_smul, hq, mul_pow, ← pow_mul,
    mul_comm 2 lam]
  ring

noncomputable def integrandDM3 (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (Q : BQF) (z : ℍ) : ℂ :=
  termDM3 lam v Q z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)

theorem integrandDM3_smul {lam : ℕ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (v : ℝ)
    (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) :
    integrandDM3 lam v f (γ • Q) (γ • z) = integrandDM3 lam v f Q z := by
  subst hk
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hp : jF γ z ^ ((2 : ℤ) * lam) = jF γ z ^ (2 * lam) := by
    rw [show ((2 : ℤ) * lam) = ((2 * lam : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [integrandDM3, integrandDM3, termDM3_smul, cuspForm_smul, hp]
  have hI : ((((γ • z : ℍ).im ^ (2 * lam) : ℝ)) : ℂ) =
      ((z.im ^ (2 * lam) : ℝ) : ℂ) / (jF γ z * conj (jF γ z)) ^ (2 * lam) := by
    push_cast
    rw [im_smul_eq, div_pow]
  rw [hI]
  field_simp
  rw [mul_pow]
  ring

/-- `[0, 3, c] = Y(3X + cY)`. -/
def nineForm (c : ℤ) : BQF := ⟨0, 3, c⟩

theorem nineForm_eq (c : ℤ) : nineForm c = splitTriangularForm 3 c := rfl

theorem discrim_nineForm (c : ℤ) : (nineForm c).discrim = 9 := by
  rw [nineForm_eq, TauCeti.BinaryQuadraticForm.discrim_splitTriangularForm]
  norm_num

noncomputable def orbitDM3 (p : PSL(2, ℤ) × Fin 3) : BQF :=
  (p.1.out : SL(2, ℤ))⁻¹ • nineForm (p.2 : ℕ)

theorem discrim_orbitDM3 (p : PSL(2, ℤ) × Fin 3) : (orbitDM3 p).discrim = 9 := by
  rw [orbitDM3, discrim_smul, discrim_nineForm]

theorem orbitDM3_injective : Function.Injective orbitDM3 := by
  rintro ⟨g, c⟩ ⟨g', c'⟩ h
  simp only [orbitDM3] at h
  have h1 : (g'.out * g.out⁻¹) • nineForm (c : ℕ) = nineForm (c' : ℕ) := by
    rw [mul_smul, h, smul_inv_smul]
  have hdvd := (TauCeti.BinaryQuadraticForm.exists_smul_splitTriangularForm_eq_iff 3 _ _).mp
    ⟨_, h1⟩
  have hcc : c = c' := by
    have hc := c.isLt
    have hc' := c'.isLt
    apply Fin.ext
    omega
  subst hcc
  have h2 := (TauCeti.BinaryQuadraticForm.smul_splitTriangularForm_eq_self_iff
    (by norm_num : (3 : ℤ) ≠ 0) _).mp h1
  have hc : g.out⁻¹ * g'.out ∈ Subgroup.center SL(2, ℤ) := by
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    rcases h2 with h2 | h2
    · left
      rw [mul_inv_eq_one] at h2
      rw [h2, inv_mul_cancel]
    · right
      have : g'.out = -g.out := by
        rw [mul_inv_eq_iff_eq_mul] at h2
        rw [h2, neg_mul, one_mul]
      rw [this, mul_neg, inv_mul_cancel]
  have hgg : g = g' := by
    rw [← QuotientGroup.out_eq' g, ← QuotientGroup.out_eq' g']
    exact QuotientGroup.eq.mpr hc
  rw [hgg]

theorem orbitDM3_surjective {Q : BQF} (hQ : Q.discrim = 9) : ∃ p, orbitDM3 p = Q := by
  obtain ⟨γ, c, hc0, hc3, hγ⟩ :=
    TauCeti.BinaryQuadraticForm.exists_smul_eq_splitTriangularForm_of_discrim_eq_sq Q
      (s := 3) (by norm_num) (by rw [hQ]; norm_num)
  have hc3' : c < 3 := by simpa using hc3
  refine ⟨((γ : PSL(2, ℤ)), ⟨c.toNat, by omega⟩), ?_⟩
  obtain ⟨z, hz, hout⟩ : ∃ z ∈ Subgroup.center SL(2, ℤ),
      ((γ : PSL(2, ℤ)).out : SL(2, ℤ)) = γ * z := by
    have h := QuotientGroup.mk_out_eq_mul (Subgroup.center SL(2, ℤ)) γ
    obtain ⟨⟨z, hz⟩, hz'⟩ := h
    exact ⟨z, hz, hz'⟩
  simp only [orbitDM3]
  have hcn : (((c.toNat : ℕ) : ℤ)) = c := Int.toNat_of_nonneg hc0
  rw [hout, hcn, nineForm_eq, ← hγ,
    mul_inv_rev, mul_smul, inv_smul_smul, center_smul_form (Subgroup.inv_mem _ hz)]

noncomputable def orbitDM3Equiv : PSL(2, ℤ) × Fin 3 ≃ {Q : BQF // Q.discrim = 9} :=
  Equiv.ofBijective (fun p ↦ ⟨orbitDM3 p, discrim_orbitDM3 p⟩)
    ⟨fun _ _ h ↦ orbitDM3_injective (congrArg Subtype.val h),
      fun Q ↦ (orbitDM3_surjective Q.2).imp fun _ hp ↦ Subtype.ext hp⟩

theorem tsum_nine_eq (φ : BQF → ℂ) :
    ∑' Q : BQF, (if Q.discrim = 9 then φ Q else 0) =
      ∑' p : PSL(2, ℤ) × Fin 3, φ (orbitDM3 p) := by
  have h1 : ∑' Q : BQF, (if Q.discrim = 9 then φ Q else 0) =
      ∑' Q : {Q : BQF // Q.discrim = 9}, φ Q := by
    rw [show (∑' Q : {Q : BQF // Q.discrim = 9}, φ Q) =
      ∑' Q : ({Q : BQF | Q.discrim = 9} : Set BQF), φ Q from rfl, tsum_subtype]
    exact tsum_congr fun Q ↦ by simp [Set.indicator_apply]
  rw [h1, ← orbitDM3Equiv.tsum_eq]
  rfl

theorem tsum_orbitDM3_le (φ : BQF → ENNReal) :
    ∑' p : PSL(2, ℤ) × Fin 3, φ (orbitDM3 p) ≤ ∑' Q : BQF, φ Q :=
  tsum_comp_le_tsum_of_injective orbitDM3_injective φ

theorem norm_termDM3_le (lam : ℕ) {v : ℝ} (hv : 0 < v) {z : ℍ} {y₀ M : ℝ} (hy₀ : 0 < y₀)
    (hy : y₀ ≤ z.im) (hM : majK z ≤ M) (Q : BQF) :
    ‖termDM3 lam v Q z‖ ≤ lam.factorial * (Real.exp ((0 + 1) ^ 2 / (π * (v / 3) * y₀ ^ 2)) *
      Real.exp (-(π * (v / 3) / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
  have hv3 : 0 < v / 3 := by positivity
  have hb := norm_qz_pow_mul_le (τ := ((v / 3 : ℝ) : ℂ) * I) (z := z) (w := 0) (S := 0) hv3 hy₀
    ⟨by simp, hy, hM, by simp⟩ lam Q
  have hre : (((v / 3 : ℝ) : ℂ) * I).re = 0 := by simp
  have him : (((v / 3 : ℝ) : ℂ) * I).im = v / 3 := by simp
  rw [hre, him] at hb
  have hW : ‖(wM3 1 Q.a Q.b Q.c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast abs_wM3_le 1 Q.a Q.b Q.c
  rw [termDM3, norm_mul]
  exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

theorem summable_norm_termDM3 (lam : ℕ) {v : ℝ} (hv : 0 < v) (z : ℍ) :
    Summable fun Q : BQF ↦ ‖termDM3 lam v Q z‖ := by
  have hM := majK_pos z
  have hδ : 0 < π * (v / 3) / (4 * majK z) := by positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_termDM3_le lam hv z.im_pos le_rfl le_rfl)
    (((summable_gauss3 hδ).mul_left _).mul_left _)

theorem tsum_norm_termDM3_le (lam : ℕ) {v : ℝ} (hv : 0 < v) {z : ℍ} (hx : |z.re| ≤ 1 / 2)
    (hy : 1 / 2 ≤ z.im) : ∑' Q : BQF, ‖termDM3 lam v Q z‖ ≤ kerCv (v / 3) lam z.im := by
  set M := 14 + 5 * z.im ^ 2
  have hM : 0 < M := by positivity
  have hv3 : 0 < v / 3 := by positivity
  have hδ : 0 < π * (v / 3) / (4 * M) := by positivity
  have hmaj := norm_termDM3_le lam hv (by norm_num : (0 : ℝ) < 1 / 2) hy (majK_le hx hy) (M := M)
  refine (Summable.tsum_le_tsum hmaj (summable_norm_termDM3 lam hv z)
    (((summable_gauss3 hδ).mul_left _).mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_mul_left]
  have hg := tsum_gauss3_le hδ
  unfold kerCv
  have e1 : (0 + 1) ^ 2 / (π * (v / 3) * (1 / 2) ^ 2) = 4 / (π * (v / 3)) := by
    field_simp; norm_num
  have e2 : 2 / (π * (v / 3) / (4 * M)) = 8 * M / (π * (v / 3)) := by field_simp; ring
  rw [e1]
  rw [e2] at hg
  gcongr

theorem continuous_termDM3 (lam : ℕ) {v : ℝ} (hv : 0 < v) (Q : BQF) :
    Continuous fun z : ℍ ↦ termDM3 lam v Q z := by
  have ht3 : ((kdM3.t : ℕ) : ℂ) = 3 := by norm_num [kdM3, twistM3]
  have h := (kdM3.continuous_kerTerm lam 1 Q).comp
    ((continuous_const (y := ptUV 0 hv)).prodMk (continuous_id (X := ℍ)))
  convert h using 1
  funext z
  simp only [Function.comp_apply, termDM3, ht3, show kdM3.W = wM3 from rfl, ptUV_div3_re,
    ptUV_div3_im, zero_div, id_eq]

theorem continuous_integrandDM3 (lam : ℕ) {v : ℝ} (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k)
    (Q : BQF) : Continuous fun z : ℍ ↦ integrandDM3 lam v f Q z := by
  have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
  exact ((continuous_termDM3 lam hv Q).mul (continuous_cuspForm f)).mul hw

/-- The unfolded integrand at `D = −3`: `Σ_{c mod 3} termDM3([0, 3, c], z) f(z) y^{2λ}`. -/
noncomputable def unfoldDM3 (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ c : Fin 3, integrandDM3 lam v f (nineForm (c : ℕ)) z

theorem integrandDM3_psl_smul {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k)
    (g : PSL(2, ℤ)) (c : Fin 3) (z : ℍ) :
    integrandDM3 lam v f (nineForm (c : ℕ)) (g • z) = integrandDM3 lam v f (orbitDM3 (g, c)) z := by
  rw [psl_smul_eq_out, orbitDM3]
  conv_lhs => rw [← smul_inv_smul (g.out : SL(2, ℤ)) (nineForm (c : ℕ))]
  exact integrandDM3_smul hk f v _ _ z

theorem integrandDM3_eq {lam : ℕ} {v : ℝ} (f : ℍ → ℂ) (Q : BQF) (z : ℍ) :
    integrandDM3 lam v f Q z = termDM3 lam v Q z * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
  rw [integrandDM3, mul_assoc]

theorem tsum_unfoldDM3_smul {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k)
    (hv : 0 < v) (z : ℍ) : ∑' g : PSL(2, ℤ), unfoldDM3 lam v f (g • z) =
      (∑' Q : BQF, if Q.discrim = 9 then termDM3 lam v Q z else 0) * f z *
        ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hs : Summable fun p : PSL(2, ℤ) × Fin 3 ↦ integrandDM3 lam v f (orbitDM3 p) z := by
    simp only [integrandDM3_eq]
    exact (((summable_norm_termDM3 lam hv z).of_norm).comp_injective orbitDM3_injective).mul_right _
  simp only [unfoldDM3, integrandDM3_psl_smul hk f]
  have h1 : ∑' g : PSL(2, ℤ), ∑ c : Fin 3, integrandDM3 lam v f (orbitDM3 (g, c)) z =
      ∑' p : PSL(2, ℤ) × Fin 3, integrandDM3 lam v f (orbitDM3 p) z := by
    rw [hs.tsum_prod' fun g ↦ (hs.comp_injective (Prod.mk_right_injective g))]
    exact tsum_congr fun g ↦ (tsum_fintype _).symm
  rw [h1, mul_assoc, tsum_nine_eq]
  simp only [integrandDM3_eq]
  rw [tsum_mul_right]

theorem tsum_enorm_integrandDM3_le {lam : ℕ} {v : ℝ} {k : ℤ} (f : CuspForm 𝒮ℒ k) (hv : 0 < v)
    {Cf : ℝ} (hCf0 : 0 ≤ Cf)
    (hCf : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ Cf * Real.exp (-(2 * π * z.im)))
    {z : ℍ} (hz : z ∈ ModularGroup.fdo) :
    ∑' Q : BQF, ‖integrandDM3 lam v f Q z‖ₑ ≤ ENNReal.ofReal
      (lam.factorial * Real.exp (4 / (π * (v / 3))) * (12 + 488 / (π * (v / 3))) ^ 3 * Cf *
        ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hy0 := z.im_pos
  have hs := summable_norm_termDM3 lam hv z
  have hnorm : ∀ Q, ‖integrandDM3 lam v f Q z‖ =
      ‖termDM3 lam v Q z‖ * (‖f z‖ * z.im ^ (2 * lam)) := fun Q ↦ by
    rw [integrandDM3_eq, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hs' : Summable fun Q ↦ ‖integrandDM3 lam v f Q z‖ := by
    simp only [hnorm]; exact hs.mul_right _
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs']
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hnorm]
  rw [tsum_mul_right]
  have h1 := tsum_norm_termDM3_le lam hv hx hy
  have h2 := kerCv_mul_norm_le f lam (by positivity : 0 < v / 3) hCf0 hCf hy
  calc (∑' Q : BQF, ‖termDM3 lam v Q z‖) * (‖f z‖ * z.im ^ (2 * lam))
      ≤ kerCv (v / 3) lam z.im * (‖f z‖ * z.im ^ (2 * lam)) := by gcongr
    _ = kerCv (v / 3) lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by ring
    _ ≤ _ := h2

theorem lintegral_unfoldDM3_lt_top {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    ∫⁻ z, ∑ c : Fin 3, ‖integrandDM3 lam v f (nineForm (c : ℕ)) z‖ₑ < ⊤ := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk0 f
  have hmeas : ∀ Q, Measurable fun z ↦ ‖integrandDM3 lam v f Q z‖ₑ := fun Q ↦
    (continuous_integrandDM3 lam hv f Q).measurable.eNorm
  rw [ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum'']
  simp only [integrandDM3_psl_smul hk f]
  rw [← lintegral_tsum fun g ↦ (Finset.measurable_sum _ fun c _ ↦
    (hmeas (orbitDM3 (g, c)))).aemeasurable]
  have hpt : ∀ z ∈ ModularGroup.fdo, ∑' g : PSL(2, ℤ), ∑ c : Fin 3,
      ‖integrandDM3 lam v f (orbitDM3 (g, c)) z‖ₑ ≤ ENNReal.ofReal
        (lam.factorial * Real.exp (4 / (π * (v / 3))) * (12 + 488 / (π * (v / 3))) ^ 3 * Cf *
          ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
    intro z hz
    have e : ∑' g : PSL(2, ℤ), ∑ c : Fin 3, ‖integrandDM3 lam v f (orbitDM3 (g, c)) z‖ₑ =
        ∑' p : PSL(2, ℤ) × Fin 3, ‖integrandDM3 lam v f (orbitDM3 p) z‖ₑ := by
      rw [tsum_prod']
      exact tsum_congr fun g ↦ (tsum_fintype _).symm
    rw [e]
    exact (tsum_orbitDM3_le fun Q ↦ ‖integrandDM3 lam v f Q z‖ₑ).trans
      (tsum_enorm_integrandDM3_le f hv hCf0 hCf hz)
  refine (setLIntegral_mono' ModularGroup.isOpen_fdo.measurableSet hpt).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_fdo_ne_top.lt_top

theorem continuous_unfoldDM3 {lam : ℕ} {v : ℝ} (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    Continuous (unfoldDM3 lam v f) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_integrandDM3 lam hv f _

theorem integrable_integrandDM3 {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) (c : Fin 3) :
    Integrable (integrandDM3 lam v f (nineForm (c : ℕ))) := by
  refine ⟨(continuous_integrandDM3 lam hv f _).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) (lintegral_unfoldDM3_lt_top hk hk0 f hv)
  exact Finset.single_le_sum (f := fun c : Fin 3 ↦ ‖integrandDM3 lam v f (nineForm (c : ℕ)) z‖ₑ)
    (fun _ _ ↦ zero_le) (Finset.mem_univ c)

theorem integrable_unfoldDM3 {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) : Integrable (unfoldDM3 lam v f) :=
  integrable_finsetSum _ fun c _ ↦ integrable_integrandDM3 hk hk0 f hv c

/-- **Stage (d2) at `D = −3`, the unfolding**:
`∫_{𝒟ᵒ} Σ_{Δ(Q) = 9} termDM3 f y^{2λ} = ∫_ℍ unfoldDM3`. -/
theorem integral_fdo_nine_eq {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    ∫ z in ModularGroup.fdo, (∑' Q : BQF, if Q.discrim = 9 then termDM3 lam v Q z else 0) * f z *
        ((z.im ^ (2 * lam) : ℝ) : ℂ) = ∫ z, unfoldDM3 lam v f z := by
  have hint := integrable_unfoldDM3 hk hk0 f hv
  have hcont := continuous_unfoldDM3 (lam := lam) hv f
  rw [ModularGroup.isFundamentalDomain_fdo.integral_eq_tsum'' _ hint]
  have hfin : ∑' g : PSL(2, ℤ), ∫⁻ z in ModularGroup.fdo, ‖unfoldDM3 lam v f (g • z)‖ₑ ≠ ⊤ := by
    rw [← ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum'' fun z ↦ ‖unfoldDM3 lam v f z‖ₑ]
    exact hint.2.ne
  rw [← integral_tsum (f := fun g z ↦ unfoldDM3 lam v f (g • z))
    (fun g ↦ (hcont.measurable.comp (measurable_const_smul g)).aestronglyMeasurable) hfin]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ ?_
  exact (tsum_unfoldDM3_smul hk f hv z).symm

/-! ## Stage (d3), part one: the ray integral of `ΔE₆ ⊗ χ₋₃` at level `9` -/

/-- `−3` is a fundamental discriminant (`−3 ≡ 1 mod 4`, squarefree). -/
theorem isFundamentalDiscr_neg_three : Int.IsFundamentalDiscr (-3) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by decide, ?_⟩)
  exact Int.squarefree_natAbs.mp Nat.prime_three.squarefree

instance neZero_natAbs_neg_three : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩

/-- `χ₋₃`, the quadratic Dirichlet character of `ℚ(√−3)`, at level `3`. -/
noncomputable abbrev chiNeg3 : DirichletCharacter ℂ (-3 : ℤ).natAbs :=
  chiD isFundamentalDiscr_neg_three

/-- `F = ΔE₆ ⊗ χ₋₃ ∈ S₁₈(Γ₁(9))`. -/
noncomputable abbrev twistF3 := twistOne chiNeg3 deltaE6

theorem natAbs_neg_three_cast : (((-3 : ℤ).natAbs : ℕ) : ℂ) = 3 := by norm_num

theorem chiNeg3_neg_one : chiNeg3 (-1) = -1 := by
  rw [chiNeg3, chiD_neg_one]
  norm_num

theorem twistF3_fricke (z : ℍ) :
    twistF3 (frickeGL ℝ ((-3 : ℤ).natAbs ^ 2) • z) = -((3 : ℂ) * z) ^ 18 * twistF3 z := by
  have h := twistOne_fricke_apply (ψ := chiNeg3) (isPrimitive_fundamentalDiscriminantCharCast
    isFundamentalDiscr_neg_three) (fundamentalDiscriminantCharCast_isQuadratic
    isFundamentalDiscr_neg_three) deltaE6 z
  rw [natAbs_neg_three_cast, chiNeg3_neg_one] at h
  rw [h]
  ring

theorem coe_fricke_nine (w : ℍ) :
    ((frickeGL ℝ ((-3 : ℤ).natAbs ^ 2) • w : ℍ) : ℂ) = -1 / (9 * (w : ℂ)) := by
  rw [coe_frickeGL_smul]
  norm_num

theorem norm_twistF3_eq_fricke (w : ℍ) :
    ‖twistF3 w‖ = (3 * ‖(w : ℂ)‖)⁻¹ ^ 18 *
      ‖twistF3 (frickeGL ℝ ((-3 : ℤ).natAbs ^ 2) • w)‖ := by
  have hw : w = frickeGL ℝ ((-3 : ℤ).natAbs ^ 2) • (frickeGL ℝ ((-3 : ℤ).natAbs ^ 2) • w) :=
    (frickeGL_smul_frickeGL_smul _ w).symm
  have hw0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  have hn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  conv_lhs => rw [hw, twistF3_fricke]
  rw [norm_mul, norm_neg, norm_pow, norm_mul, coe_fricke_nine, norm_div, norm_neg, norm_one,
    norm_mul]
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num
  rw [h3, h9]
  field_simp
  norm_num

theorem im_frickeGL_nine_smul (w : ℍ) :
    (frickeGL ℝ ((-3 : ℤ).natAbs ^ 2) • w).im = w.im / (9 * ‖(w : ℂ)‖ ^ 2) := by
  rw [← UpperHalfPlane.coe_im, coe_fricke_nine]
  have hw0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  have hn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  rw [div_im, Complex.normSq_eq_norm_sq]
  simp only [neg_re, neg_im, one_re, one_im, mul_re, mul_im]
  norm_num
  field_simp

noncomputable def twistFC3 (w : ℂ) : ℂ := twistF3 (ofComplex w)

theorem differentiableOn_twistFC3 : DifferentiableOn ℂ twistFC3 {w | 0 < w.im} :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo _)

noncomputable def rayF3 (w : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ 8 * w ^ 9 * twistFC3 (y * w)

theorem continuousOn_ray3 {w : ℂ} (hw : 0 < w.im) :
    ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ 8 * w ^ 9 * twistFC3 (y * w)) (Ioi 0) := by
  have h0 : Continuous fun y : ℝ ↦ (y : ℂ) * w := by fun_prop
  have hm : MapsTo (fun y : ℝ ↦ (y : ℂ) * w) (Ioi 0) {w : ℂ | 0 < w.im} :=
    fun y hy ↦ im_ofReal_mul_pos hy hw
  have hc : ContinuousOn twistFC3 {w : ℂ | 0 < w.im} := differentiableOn_twistFC3.continuousOn
  have h1 : ContinuousOn (fun y : ℝ ↦ twistFC3 (y * w)) (Ioi 0) := hc.comp h0.continuousOn hm
  have h2 : Continuous fun y : ℝ ↦ (y : ℂ) ^ 8 * w ^ 9 :=
    (continuous_ofReal.pow 8).mul continuous_const
  exact h2.continuousOn.mul h1

theorem exists_ray3_bound {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧ ∀ y ∈ Ioi (0 : ℝ),
      ∀ w ∈ Metric.ball w₀ (w₀.im / 2), ‖(y : ℂ) ^ 8 * w ^ 9 * twistFC3 (y * w)‖ ≤ bound y := by
  set δ := w₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set R := ‖w₀‖ + δ with hR
  have hR0 : 0 < R := by positivity
  set A := δ / (3 * R) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_exp_of_le_im twistF3 (n := 8) (by norm_num) hA0
  set ε := 2 * π * δ / (9 * R ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  set Y := 1 / (3 * R) with hY
  set K := (3 * δ)⁻¹ ^ 18 * ((20 : ℕ).factorial / ε ^ 20) with hK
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
    have hwn0 : 0 < ‖w‖ := hδ0.trans hwn
    have him : 0 < ((y : ℂ) * w).im := im_ofReal_mul_pos hy0 (hδ0.trans hwim)
    have hFC : twistFC3 ((y : ℂ) * w) = twistF3 ⟨(y : ℂ) * w, him⟩ := by
      rw [twistFC3, ofComplex_apply_of_im_pos him]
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
      calc y ^ 8 * ‖w‖ ^ 9 * ‖twistF3 τ‖
          ≤ y ^ 8 * R ^ 9 * (C * Real.exp (-(2 * π * δ * y))) := by
            gcongr
            exact hF.trans (by gcongr)
        _ = R ^ 9 * C * (y ^ 8 * Real.exp (-(2 * π * δ * y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hK0 hind0))
            (by positivity)
    · have hyR : y * (3 * R) < 1 := by
        have h := hyY
        rw [hY, lt_div_iff₀ (by positivity)] at h
        exact h
      have hz : δ / (9 * y * R ^ 2) ≤ (frickeGL ℝ ((-3 : ℤ).natAbs ^ 2) • τ).im := by
        rw [im_frickeGL_nine_smul, hτim, hτn,
          show y * w.im / (9 * (y * ‖w‖) ^ 2) = w.im / (9 * y * ‖w‖ ^ 2) by field_simp]
        have hwim0 : 0 ≤ w.im := hδ0.le.trans hwim'
        gcongr
      have hAz : A ≤ (frickeGL ℝ ((-3 : ℤ).natAbs ^ 2) • τ).im := by
        refine le_trans ?_ hz
        have h9 : 9 * y * R ^ 2 ≤ 3 * R := by
          nlinarith [mul_lt_mul_of_pos_left hyR (by positivity : (0 : ℝ) < 3 * R)]
        exact div_le_div_of_nonneg_left hδ0.le (by positivity) h9
      have hF' := hC _ hAz
      have h3 : (3 * ‖(τ : ℂ)‖)⁻¹ ≤ (3 * (y * δ))⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        rw [hτn]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn.le hy0.le) (by norm_num)
      have hFτ : ‖twistF3 τ‖ ≤ (3 * (y * δ))⁻¹ ^ 18 * (C * Real.exp (-(ε * y⁻¹))) := by
        rw [norm_twistF3_eq_fricke τ]
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) h3 18) (hF'.trans ?_)
          (norm_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC0
        calc ε * y⁻¹ = 2 * π * (δ / (9 * y * R ^ 2)) := by
              rw [hε]
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
      have hE : Real.exp (-(ε * y⁻¹)) ≤ ((20 : ℕ).factorial / ε ^ 20) * y ^ 20 := by
        have h := pow_mul_exp_neg_le 20 hε0 (inv_nonneg.mpr hy0.le)
        calc Real.exp (-(ε * y⁻¹)) = (y⁻¹ ^ 20 * Real.exp (-(ε * y⁻¹))) * y ^ 20 := by
              rw [inv_pow]
              field_simp
          _ ≤ _ := by gcongr
      have hind : (Iic Y).indicator (fun y : ℝ ↦ y ^ 10) y = y ^ 10 :=
        Set.indicator_of_mem (mem_Iic.mpr hyY.le) _
      calc y ^ 8 * ‖w‖ ^ 9 * ‖twistF3 τ‖
          ≤ y ^ 8 * R ^ 9 * ((3 * (y * δ))⁻¹ ^ 18 *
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

theorem analyticOnNhd_rayF3 : AnalyticOnNhd ℂ rayF3 {w : ℂ | 0 < w.im} := by
  have hs : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  exact TauCeti.analyticOnNhd_integral_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w (y : ℝ) ↦ (y : ℂ) ^ 8 * w ^ 9 * twistFC3 (y * w)) hs
    (fun w hw ↦ (continuousOn_ray3 hw).aestronglyMeasurable measurableSet_Ioi)
    (fun w₀ hw₀ ↦ by
      obtain ⟨b, hbi, hb⟩ := exists_ray3_bound hw₀
      refine ⟨Metric.ball w₀ (w₀.im / 2), Metric.ball_mem_nhds _ (by
        have : 0 < w₀.im := hw₀; positivity), b, hbi, ?_⟩
      exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun y hy w hw ↦ hb y hy w hw))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ by
      have h1 : DifferentiableOn ℂ (fun w : ℂ ↦ twistFC3 ((y : ℂ) * w)) {w : ℂ | 0 < w.im} :=
        DifferentiableOn.comp (g := twistFC3) (f := fun w : ℂ ↦ (y : ℂ) * w)
          differentiableOn_twistFC3 ((differentiable_id.const_mul _).differentiableOn)
          fun w hw ↦ im_ofReal_mul_pos hy hw
      have h2 : Differentiable ℂ fun w : ℂ ↦ (y : ℂ) ^ 8 * w ^ 9 :=
        (differentiable_const _).mul (differentiable_pow 9)
      exact h2.differentiableOn.mul h1))

theorem rayF3_ofReal_mul_I {s : ℝ} (hs : 0 < s) : rayF3 ((s : ℂ) * I) = rayF3 I := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ ↦ (u : ℂ) ^ 8 * I ^ 9 * twistFC3 (u * I)) 0 hs
  rw [mul_zero] at h
  have hc : ∀ y : ℝ, (y : ℂ) ^ 8 * ((s : ℂ) * I) ^ 9 * twistFC3 (y * ((s : ℂ) * I)) =
      (s : ℂ) * (((s * y : ℝ) : ℂ) ^ 8 * I ^ 9 * twistFC3 (((s * y : ℝ) : ℂ) * I)) := by
    intro y
    rw [show (y : ℂ) * ((s : ℂ) * I) = ((s * y : ℝ) : ℂ) * I by push_cast; ring, ofReal_mul]
    ring
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  unfold rayF3
  simp_rw [hc]
  rw [integral_const_mul, h, Complex.real_smul, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hs0,
    one_mul]

theorem rayF3_eq_rayF3_I {w : ℂ} (hw : 0 < w.im) : rayF3 w = rayF3 I := by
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
  have hfreq : ∃ᶠ z in 𝓝[≠] I, rayF3 z = (fun _ ↦ rayF3 I) z :=
    hT.frequently ((eventually_nhdsWithin_of_eventually_nhds
      ((lt_mem_nhds one_pos).mono fun s hs ↦ rayF3_ofReal_mul_I hs)).frequently)
  exact analyticOnNhd_rayF3.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hU hI
    hfreq hw

theorem sqrt_nine : Real.sqrt ((((-3 : ℤ).natAbs ^ 2 : ℕ)) : ℝ) = 3 := by
  rw [show ((((-3 : ℤ).natAbs ^ 2 : ℕ)) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem resToImagAxis_twistF3 {u : ℝ} (hu : 0 < u) :
    resToImagAxis (⇑twistF3) u = twistFC3 ((u : ℂ) * I) := by
  rw [resToImagAxis_of_pos _ hu, twistFC3, ofComplex_apply_of_im_pos (by simpa using hu)]
  exact congrArg _ (UpperHalfPlane.ext (mul_comm _ _))

theorem mellin_axisN_twistF3 :
    mellin (axisN twistF3) ((8 : ℕ) + 1) =
      3 ^ 9 * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ 8 * twistFC3 (u * I) := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ ↦ (u : ℂ) ^ 8 * twistFC3 (u * I)) 0
    (b := 3⁻¹) (by norm_num)
  rw [mul_zero, inv_inv] at h
  have he : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (((8 : ℕ) : ℂ) + 1 - 1) • axisN twistF3 t =
      3 ^ 8 * (((3⁻¹ * t : ℝ) : ℂ) ^ 8 * twistFC3 (((3⁻¹ * t : ℝ) : ℂ) * I)) := by
    intro t ht
    have ht' : (0 : ℝ) < t / 3 := by
      have : (0 : ℝ) < t := ht
      positivity
    rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul, axisN, sqrt_nine,
      resToImagAxis_twistF3 ht', div_eq_inv_mul]
    push_cast
    ring
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, h,
    Complex.real_smul]
  push_cast
  ring

theorem integral_ray3_I :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ 8 * twistFC3 (u * I) =
      ((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 * ModularForm.L eighteen_pos twistF3 9 := by
  have hL := L_center_eq twistF3 eighteen_pos 8
  rw [natCast_sq_cpow_half, frickeCompletedL_eq_mellin_axisN, mellin_axisN_twistF3,
    natAbs_neg_three_cast] at hL
  generalize (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ 8 * twistFC3 (u * I)) = X at hL ⊢
  rw [show (9 : ℂ) = ((8 : ℕ) : ℂ) + 1 by norm_num, hL]
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hfac : ((8 : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast (8 : ℕ).factorial_ne_zero
  field_simp
  ring

/-- **`rayF3 w = i⁹ · 8!/(2π)⁹ · L(ΔE₆ ⊗ χ₋₃, 9)` for every `w ∈ ℍ`.** -/
theorem rayF3_eq {w : ℂ} (hw : 0 < w.im) :
    rayF3 w = I ^ 9 * (((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 *
      ModularForm.L eighteen_pos twistF3 9) := by
  rw [rayF3_eq_rayF3_I hw, ← integral_ray3_I, rayF3, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by ring)

/-! ## Stage (d3), part two: shear, Birch at `D = −3`, and the Gaussian -/

theorem wM3_nine (c : ℤ) : wM3 1 0 3 c = leg3 c := by
  unfold wM3
  norm_num

theorem qz_nine (t y : ℝ) (hy : 0 < y) (c : ℤ) :
    qz (y * t - c / 3) y 0 3 c = 3 * ((t : ℂ) + I) / y := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [qz]
  push_cast
  field_simp
  ring

theorem sgExp_nine (v t y : ℝ) (hy : 0 < y) (c : ℤ) :
    sgExp 0 (v / 3) (y * t - c / 3) y 0 0 3 c =
      ((-(3 * π * v / 2) + -(3 * π * v) * t ^ 2 : ℝ) : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [sgExp]
  push_cast
  field_simp
  ring

theorem toC_shearY3 (t y : ℝ) (c : ℤ) :
    toC (shearY (-((c : ℝ) / 3)) (t, y)) = (y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 3 := by
  rw [toC_apply]
  simp only [shearY]
  push_cast
  ring

theorem coe_sub_third (t y : ℝ) (c : ℤ) :
    (y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 3 = ((y * t - c / 3 : ℝ) : ℂ) + y * I := by
  push_cast
  ring

/-- **The sheared term** for `[0, 3, c]`:
`y · ρ(yt − c/3, y) = 3⁹ e^{−3πv/2} e^{−3πvt²} y⁸ (t + i)⁹ · χ₋₃(c) f(y(t + i) − c/3)`. -/
theorem shear_integrandDM3 (f : ℍ → ℂ) (v : ℝ) {t y : ℝ} (hy : 0 < y) (c : ℤ) :
    (y : ℂ) * planeIntegrand (integrandDM3 9 v f (nineForm c))
      (shearY (-((c : ℝ) / 3)) (t, y)) =
      (3 ^ 9 * (Real.exp (-(3 * π * v / 2)) : ℂ) * (Real.exp (-(3 * π * v) * t ^ 2) : ℂ) *
        ((y : ℂ) ^ 8 * ((t : ℂ) + I) ^ 9)) *
      ((leg3 c : ℂ) * f (ofComplex ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 3))) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hwim : 0 < ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 3).im := by
    rw [coe_sub_third]
    simpa using hy
  have hre : (ofComplex ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 3)).re = y * t - c / 3 := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 3).re = _
    rw [coe_sub_third]
    simp
  have him : (ofComplex ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 3)).im = y := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((t : ℂ) + I) - (c : ℂ) / 3).im = _
    rw [coe_sub_third]
    simp
  rw [planeIntegrand, toC_shearY3, integrandDM3, termDM3,
    show (nineForm c).a = 0 from rfl, show (nineForm c).b = 3 from rfl,
    show (nineForm c).c = c from rfl, wM3_nine, hre, him, qz_nine t y hy c,
    sgExp_nine v t y hy c, ← ofReal_exp, Real.exp_add]
  simp only [shearY]
  push_cast
  field_simp

theorem sum_chiNeg3 (h : ZMod (-3 : ℤ).natAbs → ℂ) :
    ∑ a, chiNeg3 a * h a = h 1 - h (-1) := by
  have h0 : chiNeg3 0 = 0 := MulChar.map_nonunit chiNeg3 (by decide)
  have h2 : (2 : ZMod (-3 : ℤ).natAbs) = -1 := by decide
  have hu : (Finset.univ : Finset (ZMod (-3 : ℤ).natAbs)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h0, map_one, h2, chiNeg3_neg_one]
  ring

/-- **The Gauss sum of `χ₋₃`**: `g(χ₋₃) = ω − ω⁻¹ = i√3`. -/
theorem gaussSum_chiNeg3 : _root_.gaussSum chiNeg3 ZMod.stdAddChar = r3 * I := by
  rw [_root_.gaussSum, sum_chiNeg3, AddChar.map_neg_eq_inv]
  have h1 : ZMod.stdAddChar (1 : ZMod (-3 : ℤ).natAbs) = om := by
    have h := ZMod.stdAddChar_coe (N := (-3 : ℤ).natAbs) 1
    rw [Int.cast_one, Int.cast_one, natAbs_neg_three_cast] at h
    rw [h, om]
    congr 1
    ring
  have hinv : om⁻¹ = (-1 - r3 * I) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [om_eq]
    have hsq : r3 ^ 2 = 3 := sqrt3_sq
    linear_combination (-(1 / 4 : ℂ) * I ^ 2) * hsq - (3 / 4 : ℂ) * I_sq
  rw [h1, hinv, om_eq]
  ring

theorem twistF3_eq_birchOne (τ : ℍ) :
    twistF3 τ = -(r3 * I / 3) * birchOne chiNeg3 deltaE6 τ := by
  rw [twistOne_apply (ψ := chiNeg3) (isPrimitive_fundamentalDiscriminantCharCast
    isFundamentalDiscr_neg_three) (fundamentalDiscriminantCharCast_isQuadratic
    isFundamentalDiscr_neg_three) deltaE6 τ, gaussSum_chiNeg3, chiNeg3_neg_one,
    natAbs_neg_three_cast]
  ring

theorem birchOne_chiNeg3 (f : ℍ → ℂ) (τ : ℍ) :
    birchOne chiNeg3 f τ = f ((1 / 3 : ℝ) +ᵥ τ) - f ((2 / 3 : ℝ) +ᵥ τ) := by
  rw [birchOne, sum_chiNeg3 (fun a ↦ f (((a.val : ℝ) / ((-3 : ℤ).natAbs : ℝ)) +ᵥ τ))]
  have h1 : (1 : ZMod (-3 : ℤ).natAbs).val = 1 := by decide
  have h2 : (-1 : ZMod (-3 : ℤ).natAbs).val = 2 := by decide
  have h3 : (((-3 : ℤ).natAbs : ℕ) : ℝ) = 3 := by norm_num
  simp only [h1, h2, h3, Nat.cast_one, Nat.cast_ofNat]

/-- **Birch's identity at `D = −3`**:
`Σ_{c mod 3} χ₋₃(c) f(w − c/3) = −i√3 (f ⊗ χ₋₃)(w)` for `f = ΔE₆`. -/
theorem sum_leg3_deltaE6 {w : ℂ} (hw : 0 < w.im) :
    ∑ c : Fin 3, (leg3 ((c : ℕ) : ℤ) : ℂ) * deltaE6 (ofComplex (w - (((c : ℕ) : ℤ) : ℂ) / 3)) =
      -(r3 * I) * twistFC3 w := by
  rw [Fin.sum_univ_three]
  have v0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have e0 : leg3 0 = 0 := by decide
  have e1 : leg3 1 = 1 := by decide
  have e2 : leg3 2 = -1 := by decide
  simp only [v0, v1, v2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, e0, e1, e2,
    Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, zero_add,
    neg_one_mul]
  rw [show w - 1 / 3 = w - ((1 / 3 : ℝ) : ℂ) by push_cast; ring,
    show w - 2 / 3 = w - ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
    deltaE6_ofComplex_sub hw, deltaE6_ofComplex_sub hw, twistFC3, ofComplex_apply_of_im_pos hw,
    twistF3_eq_birchOne, birchOne_chiNeg3]
  have hsq : r3 ^ 2 = 3 := sqrt3_sq
  norm_num
  set D := deltaE6 ((2 / 3 : ℝ) +ᵥ (⟨w, hw⟩ : ℍ)) - deltaE6 ((1 / 3 : ℝ) +ᵥ (⟨w, hw⟩ : ℍ))
  linear_combination (D / 3 * I ^ 2) * hsq + D * I_sq

noncomputable def gaussRay3 (v : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (-(3 * π * v) * p.1 ^ 2) : ℂ) *
    ((p.2 : ℂ) ^ 8 * ((p.1 : ℂ) + I) ^ 9 * twistFC3 (p.2 * ((p.1 : ℂ) + I)))

theorem sum_shear3_eq (v : ℝ) {t y : ℝ} (hy : 0 < y) :
    ∑ c : Fin 3, (y : ℂ) * planeIntegrand (integrandDM3 9 v deltaE6 (nineForm (c : ℕ)))
      (shearY (-((((c : ℕ) : ℤ) : ℝ) / 3)) (t, y)) =
    (3 ^ 9 * (Real.exp (-(3 * π * v / 2)) : ℂ) * -(r3 * I)) * gaussRay3 v (t, y) := by
  rw [Finset.sum_congr rfl fun (c : Fin 3) _ ↦
      shear_integrandDM3 deltaE6 v (t := t) hy ((c : ℕ) : ℤ),
    ← Finset.mul_sum, sum_leg3_deltaE6 (w := (y : ℂ) * ((t : ℂ) + I)) (by simpa using hy),
    gaussRay3]
  ring

theorem integral_unfoldDM3_deltaE6 {v : ℝ} (hv : 0 < v) :
    ∫ z, unfoldDM3 9 v deltaE6 z =
      (3 ^ 9 * (Real.exp (-(3 * π * v / 2)) : ℂ) * -(r3 * I)) *
        ((Real.sqrt (π / (3 * π * v)) : ℂ) * (I ^ 9 * (((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 *
          ModularForm.L eighteen_pos twistF3 9))) := by
  have hk : (((2 * 8 + 2 : ℕ) : ℤ)) = 2 * ((9 : ℕ) : ℤ) := by norm_num
  have hk0 : (0 : ℤ) ≤ ((2 * 8 + 2 : ℕ) : ℤ) := by positivity
  set K : ℂ := 3 ^ 9 * (Real.exp (-(3 * π * v / 2)) : ℂ) * -(r3 * I) with hK
  have hK0 : K ≠ 0 := by
    rw [hK]
    have : (Real.exp (-(3 * π * v / 2)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) this)
      (neg_ne_zero.mpr (mul_ne_zero r3_ne_zero I_ne_zero))
  have hP : ∀ c : Fin 3, IntegrableOn
      (planeIntegrand (integrandDM3 9 v deltaE6 (nineForm (c : ℕ)))) upperPlane := by
    intro c
    have h := (integrable_integrandDM3 hk hk0 deltaE6 hv c).integrableOn (s := univ)
    rw [integrableOn_upperHalfPlane_iff _ MeasurableSet.univ, toC_preimage_univ] at h
    exact h
  have hS : ∀ c : Fin 3, IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) *
      planeIntegrand (integrandDM3 9 v deltaE6 (nineForm (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / 3)) p)) upperPlane :=
    fun c ↦ (integrableOn_shearY_iff _ _).1 (hP c)
  have h1 : ∫ z, unfoldDM3 9 v deltaE6 z = ∑ c : Fin 3, ∫ p in upperPlane, (p.2 : ℂ) *
      planeIntegrand (integrandDM3 9 v deltaE6 (nineForm (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / 3)) p) := by
    rw [← setIntegral_univ, setIntegral_upperHalfPlane _ MeasurableSet.univ, toC_preimage_univ]
    have hfun : planeIntegrand (unfoldDM3 9 v deltaE6) = fun p ↦
        ∑ c : Fin 3, planeIntegrand (integrandDM3 9 v deltaE6 (nineForm (c : ℕ))) p := by
      funext p
      simp only [planeIntegrand, unfoldDM3, Finset.mul_sum]
    rw [hfun, integral_finsetSum _ fun c _ ↦ hP c]
    exact Finset.sum_congr rfl fun c _ ↦ integral_shearY _ _
  have hsum : IntegrableOn (fun p : ℝ × ℝ ↦ ∑ c : Fin 3, (p.2 : ℂ) *
      planeIntegrand (integrandDM3 9 v deltaE6 (nineForm (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / 3)) p)) upperPlane :=
    integrable_finsetSum _ fun c _ ↦ hS c
  have heq : ∀ p ∈ upperPlane, (∑ c : Fin 3, (p.2 : ℂ) *
      planeIntegrand (integrandDM3 9 v deltaE6 (nineForm (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / 3)) p)) = K * gaussRay3 v p := by
    rintro ⟨t, y⟩ hp
    exact sum_shear3_eq v hp.2
  have hG : IntegrableOn (gaussRay3 v) upperPlane := by
    refine IntegrableOn.congr_fun (Integrable.const_mul hsum K⁻¹) (fun p hp ↦ ?_)
      measurableSet_upperPlane
    rw [heq p hp, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
  rw [h1, ← integral_finsetSum _ fun c _ ↦ hS c,
    setIntegral_congr_fun measurableSet_upperPlane heq, integral_const_mul]
  congr 1
  have hμ : (volume : Measure (ℝ × ℝ)).restrict upperPlane =
      (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hG' : Integrable (gaussRay3 v) ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    rw [← hμ]
    exact hG
  have hin : ∀ t : ℝ, ∫ y in Ioi (0 : ℝ), gaussRay3 v (t, y) =
      (Real.exp (-(3 * π * v) * t ^ 2) : ℂ) * (I ^ 9 * (((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 *
        ModularForm.L eighteen_pos twistF3 9)) := by
    intro t
    simp only [gaussRay3]
    rw [integral_const_mul]
    change _ * rayF3 ((t : ℂ) + I) = _
    rw [rayF3_eq (by simp)]
  rw [show ∫ p in upperPlane, gaussRay3 v p =
      ∫ p, gaussRay3 v p ∂((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) by rw [← hμ],
    integral_prod _ hG']
  simp_rw [hin]
  rw [integral_mul_const, integral_complex_ofReal, integral_gaussian]

/-- **The constant `b₃`**: `√v · ∫_ℍ unfoldDM3 = (3/2)⁹ · 8!/π⁹ · L(ΔE₆ ⊗ χ₋₃, 9) · e^{−3πv/2}`. -/
theorem sqrt_mul_integral_unfoldDM3 {v : ℝ} (hv : 0 < v) :
    (Real.sqrt v : ℂ) * ∫ z, unfoldDM3 9 v deltaE6 z =
      (3 / 2 : ℂ) ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
        ModularForm.L eighteen_pos twistF3 9 * Real.exp (-(3 * π * v / 2)) := by
  rw [integral_unfoldDM3_deltaE6 hv]
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt v * Real.sqrt (π / (3 * π * v)) = 1 / Real.sqrt 3 := by
    rw [← Real.sqrt_mul hv.le, show v * (π / (3 * π * v)) = (1 / Real.sqrt 3) ^ 2 by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      field_simp, Real.sqrt_sq (by positivity)]
  have hsqC : (Real.sqrt v : ℂ) * (Real.sqrt (π / (3 * π * v)) : ℂ) = 1 / r3 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) hsq
    push_cast at h
    exact h
  have hr3 : r3 ≠ 0 := r3_ne_zero
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI9 : I ^ 9 = I := by
    rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, pow_succ, pow_mul, I_sq]
    norm_num
  rw [hI9]
  set E : ℂ := (Real.exp (-(3 * π * v / 2)) : ℂ)
  set L : ℂ := ModularForm.L eighteen_pos twistF3 9
  have hcancel : (Real.sqrt v : ℂ) * (-(r3 * I)) * (Real.sqrt (π / (3 * π * v)) : ℂ) * I = 1 := by
    calc (Real.sqrt v : ℂ) * (-(r3 * I)) * (Real.sqrt (π / (3 * π * v)) : ℂ) * I
        = -(r3 * ((Real.sqrt v : ℂ) * (Real.sqrt (π / (3 * π * v)) : ℂ)) * I ^ 2) := by ring
      _ = -(r3 * (1 / r3) * (-1)) := by rw [hsqC, I_sq]
      _ = 1 := by field_simp
  calc (Real.sqrt v : ℂ) * ((3 ^ 9 * E * -(r3 * I)) *
        ((Real.sqrt (π / (3 * π * v)) : ℂ) * (I * (((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9 * L))))
      = ((Real.sqrt v : ℂ) * (-(r3 * I)) * (Real.sqrt (π / (3 * π * v)) : ℂ) * I) *
          (3 ^ 9 * (((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9) * L * E) := by ring
    _ = 3 ^ 9 * (((8 : ℕ).factorial : ℂ) / (2 * π) ^ 9) * L * E := by rw [hcancel, one_mul]
    _ = (3 / 2 : ℂ) ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 * L * E := by
        rw [div_pow, mul_pow]; field_simp

/-- **Stage (d) at `D = −3`**: for `v > 0`,
`∫₀¹ (Φ*_{-3} ΔE₆)₁(u + iv) e(−3u/4) du = (3/2)⁹ · 8!/π⁹ · L(ΔE₆ ⊗ χ₋₃, 9) · e^{−3πv/2}`. -/
theorem adjFourierM3_deltaE6 {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1, kdM3.adjMu 9 1 deltaE6 (ptUV u hv) *
        cexp (-(2 * π * I * (3 * (u : ℂ) / 4))) =
      (3 / 2 : ℂ) ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
        ModularForm.L eighteen_pos twistF3 9 * Real.exp (-(3 * π * v / 2)) := by
  rw [adjFourierM3_eq (lam := 9) (by positivity) deltaE6 hv,
    integral_fdo_nine_eq (lam := 9) (by norm_num) (by positivity) deltaE6 hv,
    sqrt_mul_integral_unfoldDM3 hv]

end TauTrack.ShimuraKohnen.MinusThree
