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
  simp only [Nat.cast_one, div_one]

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

/-! ### Stage (d3a): the `T₂`-relation `f(w) + f(w − 1/2) = 2a f(2w) − 2^{2λ} f(4w)` -/

/-- The `q`-expansion of a level-one cusp form at a point of `ℂ` with positive imaginary part. -/
theorem hasSum_cuspForm_exp {k : ℤ} (f : CuspForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 f).coeff m * cexp (2 * π * I * z) ^ m)
      (f (ofComplex z)) := by
  have h := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL ⟨z, hz⟩
  rw [ofComplex_apply_of_im_pos hz]
  convert h using 2 with m
  simp [Function.Periodic.qParam]

/-- **The even coefficients of a `T₂`-eigenform**: `a(2m) = a · a(m)` for odd `m`. -/
theorem coeff_two_mul_odd {k : ℤ} (f : CuspForm 𝒮ℒ k) (a : ℂ)
    (hf : heckeTCuspLevelOne k 2 f = a • f) (j : ℕ) :
    (qExpansion 1 f).coeff (2 * (2 * j + 1)) = a * (qExpansion 1 f).coeff (2 * j + 1) := by
  have h := qExpansion_coeff_heckeTCuspLevelOne k 2 f (2 * j + 1)
  rw [hf] at h
  have hl : (qExpansion 1 (⇑(a • f))).coeff (2 * j + 1) =
      a * (qExpansion 1 f).coeff (2 * j + 1) :=
    (Weight24.coeffₗ k (2 * j + 1)).map_smul a f
  have hg : (2 * j + 1).gcd 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]
    simp [Nat.add_mod]
  rw [hl, hg, Nat.divisors_one, Finset.sum_singleton] at h
  rw [h]
  simp [mul_comm]

/-- **The even coefficients of a `T₂`-eigenform**: `a(4j) = a · a(2j) − 2^{k−1} a(j)`. -/
theorem coeff_two_mul_even {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (a : ℂ)
    (hf : heckeTCuspLevelOne ((2 * n + 2 : ℕ) : ℤ) 2 f = a • f) (j : ℕ) :
    (qExpansion 1 f).coeff (2 * (2 * j)) =
      a * (qExpansion 1 f).coeff (2 * j) - 2 ^ (2 * n + 1) * (qExpansion 1 f).coeff j := by
  have h := qExpansion_coeff_heckeTCuspLevelOne ((2 * n + 2 : ℕ) : ℤ) 2 f (2 * j)
  rw [hf] at h
  have hl : (qExpansion 1 (⇑(a • f))).coeff (2 * j) = a * (qExpansion 1 f).coeff (2 * j) :=
    (Weight24.coeffₗ ((2 * n + 2 : ℕ) : ℤ) (2 * j)).map_smul a f
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : (qExpansion 1 f).coeff 0 = 0 :=
      CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
    simp [h0]
  have hg : (2 * j).gcd 2 = 2 := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_eq_left (dvd_mul_right 2 j)
  have hd : (2 : ℕ).divisors = {1, 2} := by decide
  have hk : (((2 * n + 2 : ℕ) : ℤ)) - 1 = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hl, hg, hd, Finset.sum_pair (by decide), hk] at h
  have e1 : 2 * j * 2 / 1 ^ 2 = 2 * (2 * j) := by rw [one_pow, Nat.div_one]; ring
  have e2 : 2 * j * 2 / 2 ^ 2 = j := by
    rw [show 2 * j * 2 = j * 2 ^ 2 by ring]
    exact Nat.mul_div_cancel _ (by norm_num)
  rw [e1, e2, zpow_natCast, zpow_natCast] at h
  push_cast at h
  rw [one_pow, one_mul] at h
  linear_combination -h

/-- **The `T₂`-relation on values**: for a `T₂`-eigenform `f` of weight `2n + 2` with eigenvalue
`a`, `f(w) + f(w − 1/2) = 2a f(2w) − 2^{2n+2} f(4w)`. -/
theorem cuspForm_add_shift_half {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (a : ℂ)
    (hf : heckeTCuspLevelOne ((2 * n + 2 : ℕ) : ℤ) 2 f = a • f) {w : ℂ} (hw : 0 < w.im) :
    f (ofComplex w) + f (ofComplex (w - 1 / 2)) =
      2 * a * f (ofComplex (2 * w)) - 2 ^ (2 * n + 2) * f (ofComplex (4 * w)) := by
  set A : ℕ → ℂ := fun m ↦ (qExpansion 1 f).coeff m with hA
  set q : ℂ := cexp (2 * π * I * w) with hq
  have hw2 : 0 < (w - 1 / 2).im := by simpa using hw
  have hw3 : 0 < (2 * w).im := by simpa using hw
  have hw4 : 0 < (4 * w).im := by simpa using hw
  have h1 : HasSum (fun m ↦ A m * q ^ m) (f (ofComplex w)) := hasSum_cuspForm_exp f hw
  have h2 : HasSum (fun m ↦ A m * (-q) ^ m) (f (ofComplex (w - 1 / 2))) := by
    have h := hasSum_cuspForm_exp f hw2
    have e : cexp (2 * π * I * (w - 1 / 2)) = -q := by
      rw [show 2 * π * I * (w - 1 / 2) = 2 * π * I * w + -(π * I) by ring, Complex.exp_add,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      rw [hq]; ring
    rwa [e] at h
  have h3 : HasSum (fun m ↦ A m * (q ^ 2) ^ m) (f (ofComplex (2 * w))) := by
    have h := hasSum_cuspForm_exp f hw3
    have e : cexp (2 * π * I * (2 * w)) = q ^ 2 := by
      rw [hq, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rwa [e] at h
  have h4 : HasSum (fun m ↦ A m * (q ^ 4) ^ m) (f (ofComplex (4 * w))) := by
    have h := hasSum_cuspForm_exp f hw4
    have e : cexp (2 * π * I * (4 * w)) = q ^ 4 := by
      rw [hq, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rwa [e] at h
  -- the defect of the eigen-relation, summed by parity
  have hG : HasSum (fun m ↦ 2 * A (2 * m) * (q ^ 2) ^ m - 2 * a * (A m * (q ^ 2) ^ m))
      (-(2 ^ (2 * n + 2)) * f (ofComplex (4 * w)) + 0) := by
    refine HasSum.even_add_odd ?_ ?_
    · refine (h4.mul_left (-(2 ^ (2 * n + 2)))).congr_fun fun j ↦ ?_
      simp only [hA]
      rw [coeff_two_mul_even f a hf j]
      ring
    · refine hasSum_zero.congr_fun fun j ↦ ?_
      simp only [hA]
      rw [coeff_two_mul_odd f a hf j]
      ring
  have hE : HasSum (fun m ↦ 2 * A (2 * m) * (q ^ 2) ^ m)
      (-(2 ^ (2 * n + 2)) * f (ofComplex (4 * w)) + 0 + 2 * a * f (ofComplex (2 * w))) := by
    refine (hG.add (h3.mul_left (2 * a))).congr_fun fun m ↦ ?_
    ring
  have hsum : HasSum (fun m ↦ A m * q ^ m + A m * (-q) ^ m)
      (-(2 ^ (2 * n + 2)) * f (ofComplex (4 * w)) + 0 + 2 * a * f (ofComplex (2 * w)) + 0) := by
    refine HasSum.even_add_odd ?_ ?_
    · refine hE.congr_fun fun m ↦ ?_
      rw [Even.neg_pow (even_two_mul m), pow_mul]
      ring
    · refine hasSum_zero.congr_fun fun m ↦ ?_
      rw [Odd.neg_pow (odd_two_mul_add_one m)]
      ring
  have := (h1.add h2).unique hsum
  rw [this]
  ring

/-! ### Stage (d3b): the shear and the ray integrals -/

theorem shear_integrandFour (n : ℕ) (f : ℍ → ℂ) (v : ℝ) {s y : ℝ} (hy : 0 < y) (c : ℤ) :
    (y : ℂ) * planeIntegrand
        (integrandFour (n + 1) v f (splitTriangularForm ((2 : ℕ) : ℤ) c))
        (shearY (-((c : ℝ) / (2 : ℕ))) (s, y)) =
      ((2 : ℂ) ^ (n + 1) * (Real.exp (-(2 * π * v)) : ℂ) *
        (Real.exp (-(4 * π * v) * s ^ 2) : ℂ) *
        ((y : ℂ) ^ n * ((s : ℂ) + I) ^ (n + 1))) *
        f (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / (2 : ℕ))) := by
  have htne : (2 : ℕ) ≠ 0 := two_ne_zero
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hwim : 0 < ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / (2 : ℕ)).im := by
    rw [coe_sub_div]
    simpa using hy
  have hre : (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / (2 : ℕ))).re =
      y * s - c / (2 : ℕ) := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / (2 : ℕ)).re = _
    rw [coe_sub_div]
    simp
  have him : (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / (2 : ℕ))).im = y := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / (2 : ℕ)).im = _
    rw [coe_sub_div]
    simp
  have hW : T1.W 0 0 ((2 : ℕ) : ℤ) c = 1 := by
    rw [kdDPos_one_W, ite_eq_left]
    exact ⟨Or.inl rfl, ⟨1, by norm_num⟩⟩
  have hsg : sgExp 0 v (y * s - c / (2 : ℕ)) y 0 0 ((2 : ℕ) : ℤ) c =
      ((-(2 * π * v) + -(4 * π * v) * s ^ 2 : ℝ) : ℂ) := by
    have h := sgExp_split (t := 2) htne (2 * v) s y hy c
    rw [show (2 * v) / ((2 : ℕ) : ℝ) = v by push_cast; ring] at h
    rw [h]
    congr 1
    push_cast
    ring
  rw [planeIntegrand, toC_shearY_div, integrandFour, termFour,
    show (splitTriangularForm ((2 : ℕ) : ℤ) c).a = 0 from rfl,
    show (splitTriangularForm ((2 : ℕ) : ℤ) c).b = ((2 : ℕ) : ℤ) from rfl,
    show (splitTriangularForm ((2 : ℕ) : ℤ) c).c = c from rfl,
    hW, hre, him, qz_split htne s y hy c, hsg, ← ofReal_exp, Real.exp_add]
  simp only [shearY]
  push_cast
  rw [div_pow, mul_pow]
  have hypow : (y : ℂ) ^ (2 * (n + 1)) = (y : ℂ) ^ (n + 1) * ((y : ℂ) ^ n * (y : ℂ)) := by
    rw [← pow_succ, ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by ring]
  rw [hypow]
  field_simp


/-- The ray integrand of `f` along `θ`. -/
noncomputable def rayG {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (θ : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ n * θ ^ (n + 1) * f (ofComplex (y * θ))

theorem rayG_eq {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (θ : ℂ) (y : ℝ) :
    haveI : NeZero (1 : ℤ).natAbs := ⟨by decide⟩
    (y : ℂ) ^ n * θ ^ (n + 1) * twistFCAllD Int.isFundamentalDiscr_one f (y * θ) = rayG f θ y := by
  rw [rayG, twistFCAllD, twistOne_chiD_one_apply]

theorem integrableOn_rayG {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) {θ : ℂ}
    (hθ : 0 < θ.im) : IntegrableOn (rayG f θ) (Ioi 0) := by
  have : NeZero (1 : ℤ).natAbs := ⟨by decide⟩
  obtain ⟨b, hbi, hb⟩ := exists_rayFD_bound_pos Int.isFundamentalDiscr_one zero_lt_one f hθ
  have hc := continuousOn_rayFD Int.isFundamentalDiscr_one f hθ
  refine Integrable.mono' hbi ?_ ?_
  · exact (hc.aestronglyMeasurable measurableSet_Ioi).congr
      (Eventually.of_forall fun y ↦ rayG_eq f θ y)
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ by
      rw [← rayG_eq]
      exact hb y hy θ (Metric.mem_ball_self (half_pos hθ)))

/-- **The ray integral of a level-one cusp form is its central value.** -/
theorem integral_rayG {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) {θ : ℂ} (hθ : 0 < θ.im) :
    ∫ y in Ioi (0 : ℝ), rayG f θ y =
      I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) *
        ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ)) f ((n : ℂ) + 1)) := by
  have : NeZero (1 : ℤ).natAbs := ⟨by decide⟩
  have h := rayFD_eq_pos Int.isFundamentalDiscr_one zero_lt_one f hθ
  rw [L_twistOne_chiD_one] at h
  rw [← h, rayFD]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (rayG_eq f θ y).symm

theorem rayG_scaled {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (θ : ℂ) {N : ℝ}
    (hN : 0 < N) (y : ℝ) :
    (y : ℂ) ^ n * θ ^ (n + 1) * f (ofComplex ((N : ℂ) * ((y : ℂ) * θ))) =
      ((N : ℂ) ^ n)⁻¹ * rayG f θ (N * y) := by
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN.ne'
  rw [rayG]
  push_cast
  rw [mul_pow, mul_assoc (N : ℂ)]
  field_simp

theorem integrableOn_rayG_scaled {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) {θ : ℂ}
    (hθ : 0 < θ.im) {N : ℝ} (hN : 0 < N) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ n * θ ^ (n + 1) * f (ofComplex ((N : ℂ) * ((y : ℂ) * θ))))
      (Ioi 0) := by
  have h0 : IntegrableOn (rayG f θ) (Ioi (N * 0)) := by
    rw [mul_zero]; exact integrableOn_rayG f hθ
  have h := ((integrableOn_Ioi_comp_mul_left_iff (rayG f θ) 0 hN).mpr h0).const_mul
    (((N : ℂ) ^ n)⁻¹)
  exact h.congr (Eventually.of_forall fun y ↦ (rayG_scaled f θ hN y).symm)

theorem integral_rayG_scaled {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) {θ : ℂ}
    {N : ℝ} (hN : 0 < N) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ n * θ ^ (n + 1) * f (ofComplex ((N : ℂ) * ((y : ℂ) * θ))) =
      ((N : ℂ) ^ (n + 1))⁻¹ * ∫ y in Ioi (0 : ℝ), rayG f θ y := by
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN.ne'
  have h := integral_comp_mul_left_Ioi (rayG f θ) 0 hN
  rw [mul_zero] at h
  simp only [rayG_scaled f θ hN]
  rw [integral_const_mul, h, Complex.real_smul]
  push_cast
  field_simp
  ring

/-! ### Stage (d3c): the integral over `ℍ` and the headline -/

/-- The two sheared terms, after the `T₂`-relation. -/
noncomputable def gaussFour {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (a : ℂ) (v : ℝ)
    (p : ℝ × ℝ) : ℂ :=
  (Real.exp (-(4 * π * v) * p.1 ^ 2) : ℂ) *
    (2 * a * ((p.2 : ℂ) ^ n * ((p.1 : ℂ) + I) ^ (n + 1) *
        f (ofComplex (((2 : ℝ) : ℂ) * ((p.2 : ℂ) * ((p.1 : ℂ) + I))))) -
      2 ^ (2 * n + 2) * ((p.2 : ℂ) ^ n * ((p.1 : ℂ) + I) ^ (n + 1) *
        f (ofComplex (((4 : ℝ) : ℂ) * ((p.2 : ℂ) * ((p.1 : ℂ) + I))))))

theorem unfoldFour_eq (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (z : ℍ) :
    unfoldFour lam v f z =
      integrandFour lam v f (splitTriangularForm ((2 : ℕ) : ℤ) (0 : ℤ)) z +
        integrandFour lam v f (splitTriangularForm ((2 : ℕ) : ℤ) (1 : ℤ)) z :=
  Fin.sum_univ_two
    (fun c : Fin 2 ↦ integrandFour lam v f (splitTriangularForm ((2 : ℕ) : ℤ) ((c : ℕ) : ℤ)) z)

theorem integral_unfoldFour_cuspForm {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (a : ℂ)
    (hf : heckeTCuspLevelOne ((2 * n + 2 : ℕ) : ℤ) 2 f = a • f) {v : ℝ} (hv : 0 < v) :
    ∫ z, unfoldFour (n + 1) v f z =
      ((2 : ℂ) ^ (n + 1) * (Real.exp (-(2 * π * v)) : ℂ)) *
        ((Real.sqrt (π / (4 * π * v)) : ℂ) *
          ((2 * a * ((2 : ℂ) ^ (n + 1))⁻¹ - 2 ^ (2 * n + 2) * ((4 : ℂ) ^ (n + 1))⁻¹) *
            (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) *
              ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ)) f
                ((n : ℂ) + 1))))) := by
  have hk : (((2 * n + 2 : ℕ) : ℤ)) = 2 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hk0 : (0 : ℤ) ≤ ((2 * n + 2 : ℕ) : ℤ) := by positivity
  set K : ℂ := (2 : ℂ) ^ (n + 1) * (Real.exp (-(2 * π * v)) : ℂ) with hK
  have hK0 : K ≠ 0 := by
    rw [hK]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  set Q : ℤ → BQF := fun c ↦ splitTriangularForm ((2 : ℕ) : ℤ) c with hQ
  have hI : ∀ c : Fin 2, Integrable (integrandFour (n + 1) v f (Q ((c : ℕ) : ℤ))) := fun c ↦
    integrable_integrandFour hk hk0 f hv c
  have hI0 : Integrable (integrandFour (n + 1) v f (Q 0)) := hI 0
  have hI1 : Integrable (integrandFour (n + 1) v f (Q 1)) := hI 1
  have hP : ∀ c : ℤ, Integrable (integrandFour (n + 1) v f (Q c)) →
      IntegrableOn (planeIntegrand (integrandFour (n + 1) v f (Q c))) upperPlane := by
    intro c hc
    have h := hc.integrableOn (s := univ)
    rw [integrableOn_upperHalfPlane_iff _ MeasurableSet.univ, toC_preimage_univ] at h
    exact h
  set S : ℤ → ℝ × ℝ → ℂ := fun c p ↦ (p.2 : ℂ) *
    planeIntegrand (integrandFour (n + 1) v f (Q c)) (shearY (-((c : ℝ) / (2 : ℕ))) p) with hSdef
  have hS : ∀ c : ℤ, Integrable (integrandFour (n + 1) v f (Q c)) →
      IntegrableOn (S c) upperPlane := fun c hc ↦ (integrableOn_shearY_iff _ _).1 (hP c hc)
  have hint : ∀ c : ℤ, Integrable (integrandFour (n + 1) v f (Q c)) →
      ∫ z, integrandFour (n + 1) v f (Q c) z = ∫ p in upperPlane, S c p := by
    intro c hc
    rw [← setIntegral_univ, setIntegral_upperHalfPlane _ MeasurableSet.univ, toC_preimage_univ]
    exact integral_shearY _ _
  have heq : ∀ p ∈ upperPlane, S 0 p + S 1 p = K * gaussFour f a v p := by
    rintro ⟨s, y⟩ hp
    have hy : 0 < y := hp.2
    have hwim : 0 < ((y : ℂ) * ((s : ℂ) + I)).im := by simpa using hy
    have hrel := cuspForm_add_shift_half f a hf hwim
    simp only [hSdef, hQ]
    rw [shear_integrandFour n f v hy 0, shear_integrandFour n f v hy 1, ← mul_add]
    simp only [Int.cast_zero, zero_div, sub_zero, Int.cast_one, Nat.cast_ofNat]
    rw [hrel, gaussFour, hK]
    push_cast
    ring
  have hsum : IntegrableOn (fun p ↦ S 0 p + S 1 p) upperPlane := (hS 0 hI0).add (hS 1 hI1)
  have hG : IntegrableOn (gaussFour f a v) upperPlane := by
    refine IntegrableOn.congr_fun (Integrable.const_mul hsum K⁻¹) (fun p hp ↦ ?_)
      measurableSet_upperPlane
    rw [heq p hp, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
  have h1 : ∫ z, unfoldFour (n + 1) v f z = ∫ p in upperPlane, (S 0 p + S 1 p) := by
    simp only [unfoldFour_eq]
    rw [integral_add hI0 hI1, hint 0 hI0, hint 1 hI1, ← integral_add (hS 0 hI0) (hS 1 hI1)]
  rw [h1, setIntegral_congr_fun measurableSet_upperPlane heq, integral_const_mul]
  congr 1
  have hμ : (volume : Measure (ℝ × ℝ)).restrict upperPlane =
      (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hG' : Integrable (gaussFour f a v)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    rw [← hμ]
    exact hG
  have hin : ∀ s : ℝ, ∫ y in Ioi (0 : ℝ), gaussFour f a v (s, y) =
      (Real.exp (-(4 * π * v) * s ^ 2) : ℂ) *
        ((2 * a * ((2 : ℂ) ^ (n + 1))⁻¹ - 2 ^ (2 * n + 2) * ((4 : ℂ) ^ (n + 1))⁻¹) *
          (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) *
            ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ)) f
              ((n : ℂ) + 1)))) := by
    intro s
    have hθ : 0 < ((s : ℂ) + I).im := by simp
    simp only [gaussFour]
    rw [integral_const_mul, integral_sub
      ((integrableOn_rayG_scaled f hθ (N := 2) two_pos).const_mul _)
      ((integrableOn_rayG_scaled f hθ (N := 4) four_pos).const_mul _),
      integral_const_mul, integral_const_mul, integral_rayG_scaled f two_pos,
      integral_rayG_scaled f four_pos, integral_rayG f hθ]
    push_cast
    ring
  rw [show ∫ p in upperPlane, gaussFour f a v p =
      ∫ p, gaussFour f a v p ∂((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) by
        rw [← hμ],
    integral_prod _ hG']
  simp_rw [hin]
  rw [integral_mul_const, integral_complex_ofReal, integral_gaussian]

/-- **The fourth Fourier coefficient of `Φ₁* f` for a `T₂`-eigenform** (`λ = n + 1`). -/
theorem adjFourierFour_cuspForm_nat {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (a : ℂ)
    (hf : heckeTCuspLevelOne ((2 * n + 2 : ℕ) : ℤ) 2 f = a • f) {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1, T1.adjMuPos (n + 1) 0 f (ptUV u hv) * cexp (-(2 * π * I * (u : ℂ))) =
      (a - 2 ^ n) * (I ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) * (n.factorial : ℂ) / (π : ℂ) ^ (n + 1) *
        ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ)) f ((n : ℂ) + 1)) *
        Real.exp (-(2 * π * v)) := by
  rw [adjFourierFour_eq (lam := n + 1) (by positivity) f hv,
    integral_fdo_discrim_four_eq (lam := n + 1) (by push_cast; ring) (by positivity) f hv,
    integral_unfoldFour_cuspForm f a hf hv]
  have hsq : Real.sqrt v * Real.sqrt (π / (4 * π * v)) = 1 / 2 := by
    rw [← Real.sqrt_mul hv.le, show v * (π / (4 * π * v)) = (1 / 2) ^ 2 by
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp
      norm_num, Real.sqrt_sq (by norm_num)]
  have hsqC : (Real.sqrt v : ℂ) * (Real.sqrt (π / (4 * π * v)) : ℂ) = 1 / 2 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) hsq
    push_cast at h
    exact h
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set E : ℂ := (Real.exp (-(2 * π * v)) : ℂ)
  set L : ℂ := ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ)) f ((n : ℂ) + 1)
  have h4 : ((4 : ℂ) ^ (n + 1))⁻¹ = ((2 : ℂ) ^ (n + 1))⁻¹ * ((2 : ℂ) ^ (n + 1))⁻¹ := by
    rw [← mul_inv, ← mul_pow]; norm_num
  have h2 : (2 : ℂ) ^ (2 * n + 2) = 2 ^ (n + 1) * 2 ^ (n + 1) := by
    rw [← pow_add]; congr 1; ring
  have h2n : (2 : ℂ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have h20 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  calc (Real.sqrt v : ℂ) * ((2 : ℂ) ^ (n + 1) * E *
        ((Real.sqrt (π / (4 * π * v)) : ℂ) *
          ((2 * a * ((2 : ℂ) ^ (n + 1))⁻¹ - 2 ^ (2 * n + 2) * ((4 : ℂ) ^ (n + 1))⁻¹) *
            (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) * L)))))
      = ((Real.sqrt v : ℂ) * (Real.sqrt (π / (4 * π * v)) : ℂ)) *
          ((2 : ℂ) ^ (n + 1) *
            (2 * a * ((2 : ℂ) ^ (n + 1))⁻¹ - 2 ^ (2 * n + 2) * ((4 : ℂ) ^ (n + 1))⁻¹)) *
          (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) * L)) * E := by ring
    _ = (a - 2 ^ n) * (I ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) * (n.factorial : ℂ) /
          (π : ℂ) ^ (n + 1) * L) * E := by
        rw [hsqC, h4, h2, h2n, mul_pow, div_pow, one_pow]
        field_simp


/-- Weight-flexible form of `adjFourierFour_cuspForm_nat` (`k = 2n + 2`). -/
theorem adjFourierFour_cuspForm_gen {n k : ℕ} (hk : k = 2 * n + 2) (f : CuspForm 𝒮ℒ (k : ℤ))
    (a : ℂ) (hf : heckeTCuspLevelOne (k : ℤ) 2 f = a • f) {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1, T1.adjMuPos (n + 1) 0 f (ptUV u hv) * cexp (-(2 * π * I * (u : ℂ))) =
      (a - 2 ^ n) * (I ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) * (n.factorial : ℂ) / (π : ℂ) ^ (n + 1) *
        ModularForm.L (by omega : (0 : ℤ) < (k : ℤ)) f ((n : ℂ) + 1)) *
        Real.exp (-(2 * π * v)) := by
  subst hk
  exact adjFourierFour_cuspForm_nat f a hf hv

/-- **The fourth Fourier coefficient of the adjoint lift** (`λ = 2j`, weight `4j`): for a
`T₂`-eigenform `f` with eigenvalue `a`,
`∫₀¹ (Φ₁* f)₀(u + iv) e(−u) du = (a − 2^{2j−1}) · bAdjPos j 1 f · e^{−2πv}`. -/
theorem adjointFourierFour (j : ℕ) (hj : 1 ≤ j) : Weight24.AdjointFourierFour j hj := by
  intro f a hf v hv
  rw [← MeasureTheory.integral_Ico_eq_integral_Ioo]
  have h := adjFourierFour_cuspForm_gen (n := 2 * j - 1) (k := 2 * (2 * j)) (by omega) f a hf hv
  have h2j : 2 * j - 1 + 1 = 2 * j := by omega
  have h2jC : ((2 * j - 1 : ℕ) : ℂ) + 1 = ((2 * j : ℕ) : ℂ) := by exact_mod_cast h2j
  have hI : I ^ (2 * j) = (-1 : ℂ) ^ j := by rw [pow_mul, I_sq]
  rw [h2j, h2jC, hI] at h
  rw [bAdjPos_one]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · ring

end TauTrack.ShimuraKohnen.AdjointFourierFour

/-! ### Kohnen–Zagier for the two eigenforms of weight `24`, without hypotheses -/

namespace TauTrack.ShimuraKohnen.Weight24

open UpperHalfPlane hiding I
open TauCeti HeckeRing.GL2 ModularForm
open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.ShimuraKohnen.PoincarePos
open TauTrack.ShimuraKohnen.TwistPosAllD TauTrack.ShimuraKohnen.AdjointPosAllD
open TauTrack.ShimuraKohnen.Averaged
open TauTrack.ShimuraKohnen.AdjointFourierFour (adjointFourierFour)

/-- **The two Kohnen forms of weight `25/2` are orthogonal** for the Petersson product. -/
theorem kohnenForm_orthogonal {f f' : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)} (h : f ≠ f') :
    plusInnerPos (kohnenForm f) (kohnenForm f') = 0 :=
  plusInnerPos_kohnenForm_eq_zero (adjointFourierFour 6 (by norm_num)) h

/-- **Kohnen–Zagier at `D = 1` in a space of dimension two.**  For each of the two normalised
Hecke eigenforms `f` of weight `24` and its Kohnen form `g ∈ S⁺_{25/2}` (normalised by
`c_g(1) = 1`): `1/⟨g, g⟩ = (11!/π¹²) · L(f, 12)/⟨f, f⟩`. -/
theorem kohnenZagier_weight24_at_one (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    (1 : ℂ) / (plusPetPosNorm (kohnenForm f) : ℂ) =
      (((2 * 6 - 1).factorial : ℂ) / (π : ℂ) ^ (2 * 6)) *
        ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ)) (nf f)
          ((2 * 6 : ℕ) : ℂ) / (petOne (nf f) : ℂ) :=
  kohnenZagier_weight24_one (adjointFourierFour 6 (by norm_num)) f

/-- **The central value `L(f, 12)` is positive for both eigenforms of weight `24`.** -/
theorem L_weight24_central_value_pos (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    0 < (ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ)) (nf f)
      ((2 * 6 : ℕ) : ℂ)).re :=
  L_weight24_central_pos (adjointFourierFour 6 (by norm_num)) f

/-- **Kohnen–Zagier in dimension two at a fundamental discriminant `D > 0`.**  If the Kohnen
forms of the two eigenforms of weight `24` satisfy Kohnen's relation at `D`,
`c(4D) + χ_D(2) 2¹¹ c(D) = a(2) c(D)` (two identities between explicit coefficients), then for
each of the two eigenforms `f` with Kohnen form `g`:
`|c_g(D)|²/⟨g, g⟩ = (11!/π¹²) D^{23/2} L(f ⊗ χ_D, 12)/⟨f, f⟩`. -/
theorem kohnenZagier_weight24_of_relation {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (hrel : ∀ f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ),
      (kohnenForm f).coeff (D.natAbs * 2 ^ 2) +
          ((fundamentalDiscriminantChar D hD (2 : ZMod D.natAbs) : ℤ) : ℂ) * 2 ^ 11 *
            (kohnenForm f).coeff D.natAbs =
        a2 f * (kohnenForm f).coeff D.natAbs)
    (f : Newform 1 ((2 * (2 * 6) : ℕ) : ℤ)) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ((‖(kohnenForm f).coeff D.natAbs‖ : ℂ) ^ 2) / (plusPetPosNorm (kohnenForm f) : ℂ) =
      (((2 * 6 - 1).factorial : ℂ) / (π : ℂ) ^ (2 * 6)) *
        (((D.natAbs : ℝ) ^ (((2 * 6 : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < ((2 * (2 * 6) : ℕ) : ℤ))
          (twistOne (chiD hD) (nf f)) ((2 * 6 : ℕ) : ℂ) / (petOne (nf f) : ℂ) :=
  kohnenZagier_weight24 (adjointFourierFour 6 (by norm_num)) hD hDpos
    (fun f' ↦ shkLinPos_kohnenForm_of_relation hD hDpos f' (hrel f')) f

end TauTrack.ShimuraKohnen.Weight24
