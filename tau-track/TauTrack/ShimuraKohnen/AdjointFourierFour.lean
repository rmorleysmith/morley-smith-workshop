import TauTrack.ShimuraKohnen.KohnenZagierWeight24

/-!
# The fourth Fourier coefficient of the adjoint Shimura lift `Φ₁*`

For a level-one cusp form `f` of weight `2λ = 2n + 2` that is an eigenform of `T₂` with eigenvalue
`a`, the coefficient of `e(τ)` in the `μ = 0` component of `Φ₁* f` is
`(a − 2^{λ−1})` times the coefficient of `e(τ/4)` in the `μ = 1` component:

`∫₀¹ (Φ₁* f)₀(u + iv) e(−u) du = (a − 2ⁿ) · i^{n+1} 2^{−(n+1)} (n!/π^{n+1}) L(f, n + 1) e^{−2πv}`.

The proof follows the three stages of the `D`-th coefficient of `Φ_D*`
(`AdjointPosAllD.lean`, Part 2), now for the forms of discriminant `4` in the kernel of
`D = 1`:

* **(d1)** the `u`-integral keeps the forms `Q` with `Δ(Q) = 4` (`adjFourierFour_eq`);
* **(d2)** these are the two orbits `PSL₂(ℤ) · [0, 2, c]`, `c ∈ {0, 1}`, with trivial stabiliser,
  and the integral over the fundamental domain unfolds to `ℍ` (`integral_fdo_discrim_four_eq`);
* **(d3)** the shear `z ↦ z − c/2` turns the two terms into `f(w) + f(w − 1/2)`, which for a
  `T₂`-eigenform is `2a f(2w) − 2^{2λ} f(4w)` (`cuspForm_add_shift_half`); a ray integral of
  `f(Nw)` is `N^{−λ}` times that of `f`, and the latter is the central value `L(f, λ)`.

The result discharges `Weight24.AdjointFourierFour`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen.AdjointFourierFour

open UpperHalfPlane hiding I
open TauCeti TauCeti.Multiquadratic CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open TauCeti.BinaryQuadraticForm (smul_a smul_b smul_c discrim_smul splitTriangularForm
  discrim_splitTriangularForm)
open TauTrack.S75.TwistFricke (chiD coe_frickeGL_smul)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauTrack.Haberland (toC toC_apply planeIntegrand setIntegral_upperHalfPlane
  integrableOn_upperHalfPlane_iff)
open TauTrack.ShimuraKohnen TauTrack.ShimuraKohnen.TwistPosAllD
open TauTrack.ShimuraKohnen.AdjointPosAllD

open private norm_twKerDPos_le_kerCv continuous_kerTermPos continuous_twKerVDPos_ptUV
  continuous_kerTermPos_ptUV wPosAllD_smul orbitAllD_injective_pos tsum_discrim_sq_eq_pos
  tsum_orbitAllD_le_pos exists_rayFD_bound_pos from TauTrack.ShimuraKohnen.AdjointPosAllD

/-- The kernel datum of `D = 1`. -/
noncomputable abbrev T1 : KDatumPos := kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one

/-! ### Stage (d1): the `u`-integral keeps the forms of discriminant `4` -/

/-- The term of the form `Q` in the fourth Fourier coefficient. -/
noncomputable def termFour (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) : ℂ :=
  (T1.W 0 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp 0 v z.re z.im 0 Q.a Q.b Q.c))

theorem sgExp_u (u v x y : ℝ) (a b c : ℤ) :
    sgExp u v x y 0 a b c =
      sgExp 0 v x y 0 a b c + 2 * π * I * u * (((b : ℂ) ^ 2 - 4 * a * c) / 4) := by
  have h := sgExp_u_div (t := 1) one_ne_zero u v x y a b c
  rw [Nat.cast_one, div_one, Nat.cast_one, mul_one] at h
  exact h

theorem integral_kerTermFour_u (lam : ℕ) {v : ℝ} (hv : 0 < v) (z : ℍ) (Q : BQF) :
    ∫ u in Ico (0 : ℝ) 1,
        (T1.W 0 Q.a Q.b Q.c : ℂ) *
          (qz z.re z.im Q.a Q.b Q.c ^ lam *
            cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / ((1 : ℕ) : ℂ)).re
              (((ptUV u hv : ℍ) : ℂ) / ((1 : ℕ) : ℂ)).im z.re z.im 0 Q.a Q.b Q.c)) *
          cexp (-(2 * π * I * (u : ℂ))) =
      if Q.discrim = (2 : ℤ) ^ 2 then termFour lam v Q z else 0 := by
  simp only [ptUV_div_natCast_re, ptUV_div_natCast_im]
  simp only [Nat.cast_one, div_one]
  have hWdef := kdDPos_one_W 0 Q.a Q.b Q.c
  by_cases h4 : (4 : ℤ) ∣ Q.b ^ 2 - 4 * Q.a * Q.c - 0
  · have hW : T1.W 0 Q.a Q.b Q.c = 1 := by
      rw [hWdef, ite_eq_left ⟨Or.inl rfl, h4⟩]
    obtain ⟨m, hm⟩ := h4
    have hmc : ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) = 4 * (m : ℂ) := by
      have h := congrArg (Int.cast : ℤ → ℂ) hm
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_zero,
        sub_zero] using h
    have hpt : ∀ u : ℝ,
        (T1.W 0 Q.a Q.b Q.c : ℂ) *
          (qz z.re z.im Q.a Q.b Q.c ^ lam *
            cexp (sgExp u v z.re z.im 0 Q.a Q.b Q.c)) *
          cexp (-(2 * π * I * (u : ℂ))) =
        termFour lam v Q z * cexp (2 * π * I * ((m - 1 : ℤ) : ℂ) * u) := by
      intro u
      rw [sgExp_u, termFour, Complex.exp_add]
      have e : cexp (2 * π * I * u * (((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / 4)) *
          cexp (-(2 * π * I * (u : ℂ))) = cexp (2 * π * I * ((m - 1 : ℤ) : ℂ) * u) := by
        rw [← Complex.exp_add, hmc]
        congr 1
        push_cast
        ring
      rw [← e]
      ring
    simp only [hpt]
    rw [integral_const_mul, TauTrack.Siegel.integral_Ico_exp_int]
    have hd : Q.discrim = (2 : ℤ) ^ 2 ↔ m - 1 = 0 := by
      rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
      constructor <;> intro h <;> omega
    by_cases hDsq : Q.discrim = (2 : ℤ) ^ 2
    · rw [ite_eq_left hDsq, ite_eq_left (hd.mp hDsq), mul_one]
    · rw [ite_eq_right hDsq, ite_eq_right (fun h ↦ hDsq (hd.mpr h)), mul_zero]
  · have hW : T1.W 0 Q.a Q.b Q.c = 0 := by
      rw [hWdef, ite_eq_right (fun h ↦ h4 h.2)]
    have hne : ¬ Q.discrim = (2 : ℤ) ^ 2 := by
      rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
      intro h
      exact h4 ⟨1, by omega⟩
    rw [ite_eq_right hne]
    simp [hW]

/-- **Stage (d1)**. -/
theorem adjFourierFour_eq {lam : ℕ} {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1,
        T1.adjMuPos lam 0 f (ptUV u hv) *
          cexp (-(2 * π * I * ((u : ℂ)))) =
      (Real.sqrt v : ℂ) * ∫ z in ModularGroup.fdo,
        (∑' Q : BQF, if Q.discrim = (2 : ℤ) ^ 2 then termFour lam v Q z else 0) *
          f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hmeas := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk f
  have hvt : 0 < v := hv
  have hτt : ∀ u : ℝ, v ≤ (((ptUV u hv : ℍ) : ℂ) / T1.t).im :=
    fun u ↦ by rw [kdDPos_one_t, ptUV_div_natCast_im, Nat.cast_one, div_one]
  have hnE : ∀ u : ℝ,
      ‖cexp (-(2 * π * I * ((u : ℂ))))‖ = 1 := fun u ↦ by
    rw [Complex.norm_exp]
    have : (-(2 * π * I * ((u : ℂ)))).re = 0 := by
      have e : -(2 * π * I * ((u : ℂ))) =
          (((-(2 * π * u) : ℝ) : ℂ)) * I := by
        push_cast; ring
      rw [e]; simp
    rw [this, Real.exp_zero]
  set F : ℝ → ℍ → ℂ := fun u z ↦
    T1.twKerVDPos lam 0 (ptUV u hv) z * f z *
      ((z.im ^ (2 * lam) : ℝ) : ℂ) * cexp (-(2 * π * I * ((u : ℂ)))) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hK := continuous_twKerVDPos_ptUV T1 lam 0 hv
    have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
    have he : Continuous fun u : ℝ ↦
        cexp (-(2 * π * I * ((u : ℂ)))) := by fun_prop
    exact ((hK.mul ((continuous_cuspForm f).comp continuous_snd)).mul
      (hw.comp continuous_snd)).mul (he.comp continuous_fst)
  set K₁ := (lam.factorial : ℝ) * Real.exp (4 / (π * v)) *
    (12 + 488 / (π * v)) ^ 3 * Cf *
    ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))
  have hFb : ∀ u : ℝ, ∀ z ∈ ModularGroup.fdo, ‖F u z‖ ≤ Real.sqrt v * K₁ := by
    intro u z hz
    obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
    have hK := norm_twKerDPos_le_kerCv T1 lam 0 hvt (hτt u) hx hy
    have hb := kerCv_mul_norm_le f lam hvt hCf0 hCf hy
    have hy0 := z.im_pos
    simp only [hF]
    rw [norm_mul, norm_mul, norm_mul, hnE, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    unfold KDatumPos.twKerVDPos
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), coe_ptUV_im]
    have hs := Real.sqrt_nonneg v
    calc Real.sqrt v * ‖T1.twKerDPos lam 0 (↑(ptUV u hv)) z‖ *
          ‖f z‖ * z.im ^ (2 * lam)
        ≤ Real.sqrt v * kerCv v lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
      _ = Real.sqrt v * (kerCv v lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
      _ ≤ Real.sqrt v * K₁ := by gcongr
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict ModularGroup.fdo)) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable (Real.sqrt v * K₁) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod hmeas)] with p hp
    exact hFb p.1 p.2 hp.2
  have hL : ∀ u : ℝ, T1.adjMuPos lam 0 f (ptUV u hv) *
      cexp (-(2 * π * I * ((u : ℂ)))) =
      ∫ z in ModularGroup.fdo, F u z :=
    fun u ↦ (integral_mul_const _ _).symm
  simp only [hL]
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  set T : BQF → ℝ → ℂ := fun Q u ↦
    (T1.W 0 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / ((1 : ℕ) : ℂ)).re
        (((ptUV u hv : ℍ) : ℂ) / ((1 : ℕ) : ℂ)).im z.re z.im 0 Q.a Q.b Q.c)) *
      cexp (-(2 * π * I * ((u : ℂ)))) with hT
  have hFT : ∀ u, F u z = ((Real.sqrt v : ℂ) * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))) *
      ∑' Q : BQF, T Q u := by
    intro u
    simp only [hF, hT]
    rw [tsum_mul_right]
    have ht := T1.twKerDPos_eq_tsum (ptUV u hv).im_pos z lam 0
    rw [kdDPos_one_t] at ht
    rw [← ht]
    unfold KDatumPos.twKerVDPos
    rw [coe_ptUV_im]
    ring
  set M := 14 + 5 * z.im ^ 2
  have hMK : majK z ≤ M := majK_le hx hy
  have hδ : 0 < π * v / (4 * M) := by positivity
  set maj : BQF → ℝ := fun Q ↦ (lam.factorial : ℝ) *
    (Real.exp ((0 + 1) ^ 2 / (π * v * (1 / 2) ^ 2)) *
      Real.exp (-(π * v / (4 * M)) *
        ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) with hmaj
  have hmajs : Summable maj := ((summable_gauss3 hδ).mul_left _).mul_left _
  have hTb : ∀ Q u, ‖T Q u‖ ≤ maj Q := by
    intro Q u
    simp only [hT]
    rw [norm_mul, hnE, mul_one, norm_mul]
    have hW : ‖(T1.W 0 Q.a Q.b Q.c : ℂ)‖ ≤ 1 :=
      T1.norm_W_le _ _ _ _
    have hb := norm_qz_pow_mul_le (τ := ((ptUV u hv : ℍ) : ℂ) / ((1 : ℕ) : ℂ)) (z := z) (w := 0)
      (S := 0) hvt (by norm_num : (0 : ℝ) < 1 / 2)
      ⟨by rw [ptUV_div_natCast_im, Nat.cast_one, div_one], hy, hMK, by simp⟩ lam Q
    exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have hTc : ∀ Q, Continuous (T Q) := by
    intro Q
    have h1 := continuous_kerTermPos_ptUV T1 lam 0 hv z Q
    rw [kdDPos_one_t] at h1
    have he : Continuous fun u : ℝ ↦
        cexp (-(2 * π * I * ((u : ℂ)))) := by fun_prop
    exact h1.mul he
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
  simp only [hT, integral_kerTermFour_u]
  ring

/-! ### Stage (d2): the forms of discriminant `4` and the unfolding -/

theorem orbitTwo_injective : Function.Injective (orbitAllD 2) :=
  orbitAllD_injective_pos (D := 2) (by norm_num)

theorem tsum_discrim_four_eq (φ : BQF → ℂ) :
    ∑' Q : BQF, (if Q.discrim = (2 : ℤ) ^ 2 then φ Q else 0) =
      ∑' p : PSL(2, ℤ) × Fin (2 : ℤ).natAbs, φ (orbitAllD 2 p) :=
  tsum_discrim_sq_eq_pos (D := 2) (by norm_num) φ

theorem tsum_orbitTwo_le (φ : BQF → ENNReal) :
    ∑' p : PSL(2, ℤ) × Fin (2 : ℤ).natAbs, φ (orbitAllD 2 p) ≤ ∑' Q : BQF, φ Q :=
  tsum_orbitAllD_le_pos (D := 2) (by norm_num) φ

theorem wFour_smul (γ : SL(2, ℤ)) (Q : BQF) :
    T1.W 0 (γ • Q).a (γ • Q).b (γ • Q).c = T1.W 0 Q.a Q.b Q.c :=
  wPosAllD_smul Int.isFundamentalDiscr_one zero_lt_one 0 γ Q

theorem termFour_eq (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) :
    termFour lam v Q z =
      (T1.W 0 Q.a Q.b Q.c : ℂ) *
        ((evalC Q z / (z.im : ℂ) ^ 2) ^ lam *
          cexp (((-(π * v * (Q.discrim + 2 * hypR Q z ^ 2) / 2)) : ℝ) : ℂ)) := by
  rw [termFour, qz_eq_evalC]
  congr 3
  rw [sgExp, hypR, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  push_cast
  field_simp
  ring

theorem termFour_smul (lam : ℕ) (v : ℝ) (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) :
    termFour lam v (γ • Q) (γ • z) =
      conj (jF γ z) ^ (2 * lam) * termFour lam v Q z := by
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have he : evalC (γ • Q) (γ • z : ℍ) = evalC Q z / jF γ z ^ 2 := by
    rw [← evalC_smul γ z Q, mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]
  have hq : evalC (γ • Q) (γ • z : ℍ) / (((γ • z : ℍ).im : ℝ) : ℂ) ^ 2 =
      conj (jF γ z) ^ 2 * (evalC Q z / (z.im : ℂ) ^ 2) := by
    rw [he, im_smul_eq]
    field_simp
  rw [termFour_eq, termFour_eq, wFour_smul, discrim_smul, hypR_smul, hq, mul_pow,
    ← pow_mul, mul_comm 2 lam]
  ring

noncomputable def integrandFour (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (Q : BQF) (z : ℍ) : ℂ :=
  termFour lam v Q z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)

theorem integrandFour_smul {lam : ℕ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (v : ℝ)
    (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) :
    integrandFour lam v f (γ • Q) (γ • z) =
      integrandFour lam v f Q z := by
  subst hk
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hp : jF γ z ^ ((2 : ℤ) * lam) = jF γ z ^ (2 * lam) := by
    rw [show ((2 : ℤ) * lam) = ((2 * lam : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [integrandFour, integrandFour, termFour_smul, cuspForm_smul, hp]
  have hI : ((((γ • z : ℍ).im ^ (2 * lam) : ℝ)) : ℂ) =
      ((z.im ^ (2 * lam) : ℝ) : ℂ) / (jF γ z * conj (jF γ z)) ^ (2 * lam) := by
    push_cast
    rw [im_smul_eq, div_pow]
  rw [hI]
  field_simp
  rw [mul_pow]
  ring

theorem norm_termFour_le (lam : ℕ) {v : ℝ} (hv : 0 < v) {z : ℍ} {y₀ M : ℝ} (hy₀ : 0 < y₀)
    (hy : y₀ ≤ z.im) (hM : majK z ≤ M) (Q : BQF) :
    ‖termFour lam v Q z‖ ≤ lam.factorial *
      (Real.exp ((0 + 1) ^ 2 / (π * v * y₀ ^ 2)) *
        Real.exp (-(π * v / (4 * M)) *
          ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
  have hvt : 0 < v := hv
  have hb := norm_qz_pow_mul_le (τ := ((v : ℝ) : ℂ) * I) (z := z) (w := 0) (S := 0)
    hvt hy₀ ⟨by simp, hy, hM, by simp⟩ lam Q
  have hre : (((v : ℝ) : ℂ) * I).re = 0 := by simp
  have him : (((v : ℝ) : ℂ) * I).im = v := by simp
  rw [hre, him] at hb
  have hW : ‖(T1.W 0 Q.a Q.b Q.c : ℂ)‖ ≤ 1 :=
    T1.norm_W_le _ _ _ _
  rw [termFour, norm_mul]
  exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

theorem summable_norm_termFour (lam : ℕ) {v : ℝ} (hv : 0 < v) (z : ℍ) :
    Summable fun Q : BQF ↦ ‖termFour lam v Q z‖ := by
  have hM := majK_pos z
  have hδ : 0 < π * v / (4 * majK z) := by positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_termFour_le lam hv z.im_pos le_rfl le_rfl)
    (((summable_gauss3 hδ).mul_left _).mul_left _)

theorem tsum_norm_termFour_le (lam : ℕ) {v : ℝ} (hv : 0 < v) {z : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) :
    ∑' Q : BQF, ‖termFour lam v Q z‖ ≤ kerCv v lam z.im := by
  set M := 14 + 5 * z.im ^ 2
  have hM : 0 < M := by positivity
  have hvt : 0 < v := hv
  have hδ : 0 < π * v / (4 * M) := by positivity
  have hmaj := norm_termFour_le lam hv (by norm_num : (0 : ℝ) < 1 / 2) hy
    (majK_le hx hy) (M := M)
  refine (Summable.tsum_le_tsum hmaj (summable_norm_termFour lam hv z)
    (((summable_gauss3 hδ).mul_left _).mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_mul_left]
  have hg := tsum_gauss3_le hδ
  unfold kerCv
  have e1 : (0 + 1) ^ 2 / (π * v * (1 / 2) ^ 2) = 4 / (π * v) := by
    field_simp; norm_num
  have e2 : 2 / (π * v / (4 * M)) = 8 * M / (π * v) := by
    field_simp; ring
  rw [e1]
  rw [e2] at hg
  gcongr

theorem continuous_termFour (lam : ℕ) {v : ℝ} (hv : 0 < v) (Q : BQF) :
    Continuous fun z : ℍ ↦ termFour lam v Q z := by
  have h := (continuous_kerTermPos T1 lam 0 Q).comp
    ((continuous_const (y := ptUV 0 hv)).prodMk (continuous_id (X := ℍ)))
  convert h using 1
  funext z
  simp only [Function.comp_apply, termFour, kdDPos_one_t, ptUV_div_natCast_re,
    ptUV_div_natCast_im, id_eq]
  simp only [Nat.cast_one, div_one, zero_div]

theorem continuous_integrandFour (lam : ℕ) {v : ℝ} (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k) (Q : BQF) :
    Continuous fun z : ℍ ↦ integrandFour lam v f Q z := by
  have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
  exact ((continuous_termFour lam hv Q).mul (continuous_cuspForm f)).mul hw

noncomputable def unfoldFour (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ c : Fin (2 : ℤ).natAbs,
    integrandFour lam v f (splitTriangularForm ((2 : ℤ).natAbs : ℤ) (c : ℕ)) z

theorem integrandFour_psl_smul {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k)
    (g : PSL(2, ℤ)) (c : Fin (2 : ℤ).natAbs) (z : ℍ) :
    integrandFour lam v f (splitTriangularForm ((2 : ℤ).natAbs : ℤ) (c : ℕ)) (g • z) =
      integrandFour lam v f (orbitAllD 2 (g, c)) z := by
  rw [psl_smul_eq_out, orbitAllD]
  conv_lhs =>
    rw [← smul_inv_smul (g.out : SL(2, ℤ)) (splitTriangularForm ((2 : ℤ).natAbs : ℤ) (c : ℕ))]
  exact integrandFour_smul hk f v _ _ z

theorem integrandFour_eq {lam : ℕ} {v : ℝ} (f : ℍ → ℂ) (Q : BQF) (z : ℍ) :
    integrandFour lam v f Q z =
      termFour lam v Q z * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
  rw [integrandFour, mul_assoc]

theorem tsum_unfoldFour_smul {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (hv : 0 < v)
    (z : ℍ) :
    ∑' g : PSL(2, ℤ), unfoldFour lam v f (g • z) =
      (∑' Q : BQF, if Q.discrim = (2 : ℤ) ^ 2 then termFour lam v Q z else 0) *
        f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hs : Summable fun p : PSL(2, ℤ) × Fin (2 : ℤ).natAbs ↦
      integrandFour lam v f (orbitAllD 2 p) z := by
    simp only [integrandFour_eq]
    exact (((summable_norm_termFour lam hv z).of_norm).comp_injective
      (orbitTwo_injective)).mul_right _
  simp only [unfoldFour, integrandFour_psl_smul hk f]
  have h1 : ∑' g : PSL(2, ℤ), ∑ c : Fin (2 : ℤ).natAbs,
        integrandFour lam v f (orbitAllD 2 (g, c)) z =
      ∑' p : PSL(2, ℤ) × Fin (2 : ℤ).natAbs,
        integrandFour lam v f (orbitAllD 2 p) z := by
    rw [hs.tsum_prod' fun g ↦ (hs.comp_injective (Prod.mk_right_injective g))]
    exact tsum_congr fun g ↦ (tsum_fintype _).symm
  rw [h1, mul_assoc, tsum_discrim_four_eq]
  simp only [integrandFour_eq]
  rw [tsum_mul_right]

theorem tsum_enorm_integrandFour_le {lam : ℕ} {v : ℝ} {k : ℤ} (f : CuspForm 𝒮ℒ k) (hv : 0 < v)
    {Cf : ℝ} (hCf0 : 0 ≤ Cf)
    (hCf : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ Cf * Real.exp (-(2 * π * z.im)))
    {z : ℍ} (hz : z ∈ ModularGroup.fdo) :
    ∑' Q : BQF, ‖integrandFour lam v f Q z‖ₑ ≤ ENNReal.ofReal
      (lam.factorial * Real.exp (4 / (π * v)) *
        (12 + 488 / (π * v)) ^ 3 * Cf *
        ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hy0 := z.im_pos
  have hvt : 0 < v := hv
  have hs := summable_norm_termFour lam hv z
  have hnorm : ∀ Q, ‖integrandFour lam v f Q z‖ =
      ‖termFour lam v Q z‖ * (‖f z‖ * z.im ^ (2 * lam)) := fun Q ↦ by
    rw [integrandFour_eq, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hs' : Summable fun Q ↦ ‖integrandFour lam v f Q z‖ := by
    simp only [hnorm]; exact hs.mul_right _
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs']
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hnorm]
  rw [tsum_mul_right]
  have h1 := tsum_norm_termFour_le lam hv hx hy
  have h2 := kerCv_mul_norm_le f lam hvt hCf0 hCf hy
  calc (∑' Q : BQF, ‖termFour lam v Q z‖) * (‖f z‖ * z.im ^ (2 * lam))
      ≤ kerCv v lam z.im * (‖f z‖ * z.im ^ (2 * lam)) := by gcongr
    _ = kerCv v lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by ring
    _ ≤ _ := h2

theorem lintegral_unfoldFour_lt_top {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    ∫⁻ z, ∑ c : Fin (2 : ℤ).natAbs,
      ‖integrandFour lam v f
        (splitTriangularForm ((2 : ℤ).natAbs : ℤ) (c : ℕ)) z‖ₑ < ⊤ := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk0 f
  have hmeas : ∀ Q, Measurable fun z ↦ ‖integrandFour lam v f Q z‖ₑ := fun Q ↦
    (continuous_integrandFour lam hv f Q).measurable.eNorm
  rw [ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum'']
  simp only [integrandFour_psl_smul hk f]
  rw [← lintegral_tsum fun g ↦ (Finset.measurable_sum _ fun c _ ↦
    (hmeas (orbitAllD 2 (g, c)))).aemeasurable]
  have hpt : ∀ z ∈ ModularGroup.fdo, ∑' g : PSL(2, ℤ), ∑ c : Fin (2 : ℤ).natAbs,
      ‖integrandFour lam v f (orbitAllD 2 (g, c)) z‖ₑ ≤ ENNReal.ofReal
        (lam.factorial * Real.exp (4 / (π * v)) *
          (12 + 488 / (π * v)) ^ 3 * Cf *
          ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
    intro z hz
    have e : ∑' g : PSL(2, ℤ), ∑ c : Fin (2 : ℤ).natAbs,
          ‖integrandFour lam v f (orbitAllD 2 (g, c)) z‖ₑ =
        ∑' p : PSL(2, ℤ) × Fin (2 : ℤ).natAbs,
          ‖integrandFour lam v f (orbitAllD 2 p) z‖ₑ := by
      rw [tsum_prod']
      exact tsum_congr fun g ↦ (tsum_fintype _).symm
    rw [e]
    exact (tsum_orbitTwo_le fun Q ↦ ‖integrandFour lam v f Q z‖ₑ).trans
      (tsum_enorm_integrandFour_le f hv hCf0 hCf hz)
  refine (setLIntegral_mono' ModularGroup.isOpen_fdo.measurableSet hpt).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_fdo_ne_top.lt_top

theorem continuous_unfoldFour {lam : ℕ} {v : ℝ} (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    Continuous (unfoldFour lam v f) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_integrandFour lam hv f _

theorem integrable_integrandFour {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) (c : Fin (2 : ℤ).natAbs) :
    Integrable (integrandFour lam v f
      (splitTriangularForm ((2 : ℤ).natAbs : ℤ) (c : ℕ))) := by
  refine ⟨(continuous_integrandFour lam hv f _).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_)
    (lintegral_unfoldFour_lt_top hk hk0 f hv)
  exact Finset.single_le_sum
    (f := fun c : Fin (2 : ℤ).natAbs ↦
      ‖integrandFour lam v f (splitTriangularForm ((2 : ℤ).natAbs : ℤ) (c : ℕ)) z‖ₑ)
    (fun _ _ ↦ zero_le) (Finset.mem_univ c)

theorem integrable_unfoldFour {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    Integrable (unfoldFour lam v f) :=
  integrable_finsetSum _ fun c _ ↦ integrable_integrandFour hk hk0 f hv c

/-- **Stage (d2) for every fundamental `D > 0` (including `D = 1`)**:
`∫_{𝒟ᵒ} Σ_{Δ(Q) = D²} termFour f y^{2λ} = ∫_ℍ unfoldFour`. -/
theorem integral_fdo_discrim_four_eq {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    ∫ z in ModularGroup.fdo,
        (∑' Q : BQF, if Q.discrim = (2 : ℤ) ^ 2 then termFour lam v Q z else 0) *
          f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
      ∫ z, unfoldFour lam v f z := by
  have hint := integrable_unfoldFour hk hk0 f hv
  have hcont := continuous_unfoldFour (lam := lam) hv f
  rw [ModularGroup.isFundamentalDomain_fdo.integral_eq_tsum'' _ hint]
  have hfin : ∑' g : PSL(2, ℤ),
      ∫⁻ z in ModularGroup.fdo, ‖unfoldFour lam v f (g • z)‖ₑ ≠ ⊤ := by
    rw [← ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum''
      fun z ↦ ‖unfoldFour lam v f z‖ₑ]
    exact hint.2.ne
  rw [← integral_tsum (f := fun g z ↦ unfoldFour lam v f (g • z))
    (fun g ↦ (hcont.measurable.comp (measurable_const_smul g)).aestronglyMeasurable) hfin]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ ?_
  exact (tsum_unfoldFour_smul hk f hv z).symm

end TauTrack.ShimuraKohnen.AdjointFourierFour
