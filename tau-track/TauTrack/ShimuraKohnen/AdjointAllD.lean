module

public import TauTrack.ShimuraKohnen.GaussAllD
public import TauTrack.ShimuraKohnen.AdjointD
public import TauTrack.ShimuraKohnen.AdjointUnfold
public import TauTrack.ShimuraKohnen.AdjointValue
import all TauCeti.NumberTheory.BinaryQuadraticForm.Split.Classes

/-!
# Level-`D²` adjoint Fourier coefficient for all negative fundamental discriminants `D < 0`

Phase D of uniform Kohnen–Zagier (`docs/CS-KZ-GENERAL-D.md`), mirroring `AdjointM3.lean`,
uniformly for every negative fundamental discriminant `D < 0` (`hD : Int.IsFundamentalDiscr D`,
`hDneg : D < 0`) and generically for every weight `2n + 2` (`lam = n + 1`) and every level-one
cusp form `f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)`, together with the specialization at
`n = 8, f = deltaE6`:

* **(d1) The `u`-integral.** `discrim_mod_four_natAbs`
  (`W_{μ_D}(Q) ≠ 0 ⇒ 4|D| ∣ Δ(Q) − |D|²`),
  `termAllD`, `integral_kerTermAllD_u` (only `Δ(Q) = |D|²` survives against `e(−|D|u/4)`), and
  **`adjFourierAllD_eq`**.
* **(d2) The orbits of discriminant `|D|²`.** `wAllD_smul` (from `binaryFormGenusChar_smul` and
  `discrim_smul`), `termAllD_smul`, `integrandAllD_smul`,
  `orbitAllDEquiv : PSL₂(ℤ) × Fin |D| ≃ {Q : BQF // Q.discrim = |D|²}` (TauCeti's
  `Split.Classes`), `unfoldAllD`, and **`integral_fdo_discrim_sq_eq`**.
* **(d3a) Ray integral for `f ⊗ χ_D` at level `D²`.** `twistOne_chiD_fricke`,
  `norm_twistOne_chiD_eq_fricke`, `im_frickeGL_Dsq_smul`, `rayFD`, `exists_rayFD_bound`,
  `analyticOnNhd_rayFD`, `rayFD_eq_rayFD_I`, `mellin_axisN_twistOne`, `integral_rayFD_I`, and
  **`rayFD_eq`**: `rayFD hD f w = i^{n+1} · n!/(2π)^{n+1} · L(f ⊗ χ_D, n + 1)`.
* **(d3b) Birch, shear, and the Gaussian.** `shear_integrandAllD`, `sum_chiD_cuspForm`
  (`Σ_{c mod |D|} χ_D(c) f(w − c/|D|) = −i√|D| · (f ⊗ χ_D)(w)`),
  `integral_unfoldAllD_cuspForm`, `sqrt_mul_integral_unfoldAllD`,
  **`adjFourierAllD_cuspForm`**, and **`adjFourierAllD_deltaE6`**.

No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm ComplexConjugate

namespace TauTrack.ShimuraKohnen

open TauCeti TauCeti.Multiquadratic CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open TauCeti.BinaryQuadraticForm (smul_a smul_b smul_c discrim_smul splitTriangularForm
  discrim_splitTriangularForm)
open TauTrack.S75.TwistFricke (chiD coe_frickeGL_smul)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauTrack.Haberland (toC toC_apply planeIntegrand setIntegral_upperHalfPlane
  integrableOn_upperHalfPlane_iff)

/-! ## Basic positivity for negative fundamental discriminants -/

private theorem natAbs_pos_of_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    0 < D.natAbs := by
  have := three_le_natAbs_of_neg hD hDneg
  omega

theorem neZero_natAbs_of_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    NeZero D.natAbs :=
  ⟨(natAbs_pos_of_neg hD hDneg).ne'⟩

/-! ## Stage (d1): the `u`-integral keeps the forms of discriminant `|D|²` -/

theorem ptUV_div_natCast_re (t : ℕ) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    (((ptUV u hv : ℍ) : ℂ) / (t : ℂ)).re = u / t := by
  rw [coe_ptUV, Complex.div_natCast_re]
  simp

theorem ptUV_div_natCast_im (t : ℕ) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    (((ptUV u hv : ℍ) : ℂ) / (t : ℂ)).im = v / t := by
  rw [coe_ptUV, Complex.div_natCast_im]
  simp

/-- The `u = 0` term of the `e(|D|τ/4)`-coefficient of `(Φ*_D f)_{μ_D}` at height `v`. -/
noncomputable def termAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) : ℂ :=
  ((kdD D hD hDneg).W (muD D) Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp 0 (v / D.natAbs) z.re z.im 0 Q.a Q.b Q.c))

/-- `(kdD D hD hDneg).W (muD D) Q ≠ 0` forces `Δ(Q) ≡ |D|² (mod 4|D|)`. -/
theorem discrim_mod_four_natAbs {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {a b c : ℤ} (h : (kdD D hD hDneg).W (muD D) a b c ≠ 0) :
    ∃ m : ℤ, b ^ 2 - 4 * a * c = 4 * (D.natAbs : ℤ) * m + (D.natAbs : ℤ) ^ 2 := by
  obtain ⟨m₁, hm₁⟩ := (kdD D hD hDneg).supp (muD D) a b c h
  rw [kdD_t] at hm₁
  have hdvd₁ : ((4 * D.natAbs : ℕ) : ℤ) ∣
      (b ^ 2 - 4 * a * c) + (D.natAbs : ℤ) * muD D := by
    refine ⟨-m₁, ?_⟩
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linear_combination hm₁
  have hdvd₂ := dvd_four_t_sq_add_muD hD hDneg
  obtain ⟨m, hm⟩ := dvd_sub hdvd₁ hdvd₂
  refine ⟨m, ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat] at hm
  linear_combination hm

theorem sgExp_u_div {t : ℕ} (ht : t ≠ 0) (u v x y : ℝ) (a b c : ℤ) :
    sgExp (u / t) v x y 0 a b c =
      sgExp 0 v x y 0 a b c +
        2 * π * I * u * (((b : ℂ) ^ 2 - 4 * a * c) / (4 * (t : ℂ))) := by
  have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  unfold sgExp
  push_cast
  field_simp
  ring

/-- **The `u`-integral of one `kdD` kernel term against `e(−|D|u/4)`**:
only `Δ(Q) = |D|²` survives. -/
theorem integral_kerTermAllD_u {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) (z : ℍ) (Q : BQF) :
    ∫ u in Ico (0 : ℝ) 1,
        ((kdD D hD hDneg).W (muD D) Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
          cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / D.natAbs).re
            (((ptUV u hv : ℍ) : ℂ) / D.natAbs).im z.re z.im 0 Q.a Q.b Q.c)) *
          cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) =
      if Q.discrim = (D.natAbs : ℤ) ^ 2 then termAllD hD hDneg lam v Q z else 0 := by
  have htpos : 0 < D.natAbs := natAbs_pos_of_neg hD hDneg
  have htne : D.natAbs ≠ 0 := htpos.ne'
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htne
  simp only [ptUV_div_natCast_re, ptUV_div_natCast_im]
  by_cases hW : (kdD D hD hDneg).W (muD D) Q.a Q.b Q.c = 0
  · simp [hW, termAllD]
  obtain ⟨m, hm⟩ := discrim_mod_four_natAbs hD hDneg hW
  have hmc : ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) =
      4 * (D.natAbs : ℂ) * m + (D.natAbs : ℂ) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ℂ) hm
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_add,
      Int.cast_natCast] using h
  have hpt : ∀ u : ℝ,
      ((kdD D hD hDneg).W (muD D) Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp (u / D.natAbs) (v / D.natAbs) z.re z.im 0 Q.a Q.b Q.c)) *
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) =
      termAllD hD hDneg lam v Q z * cexp (2 * π * I * (m : ℂ) * u) := by
    intro u
    rw [sgExp_u_div htne, termAllD, Complex.exp_add]
    have e : cexp (2 * π * I * u * (((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / (4 * (D.natAbs : ℂ)))) *
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) =
        cexp (2 * π * I * (m : ℂ) * u) := by
      rw [← Complex.exp_add, hmc]
      congr 1
      field_simp
      ring
    rw [← e]
    ring
  simp only [hpt]
  rw [integral_const_mul, TauTrack.Siegel.integral_Ico_exp_int]
  have hd : Q.discrim = (D.natAbs : ℤ) ^ 2 ↔ m = 0 := by
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    have htZ : (0 : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast htpos
    constructor <;> intro h <;> nlinarith [h, hm, htZ]
  by_cases hDsq : Q.discrim = (D.natAbs : ℤ) ^ 2
  · rw [ite_eq_left hDsq, ite_eq_left (hd.mp hDsq), mul_one]
  · rw [ite_eq_right hDsq, ite_eq_right (fun h ↦ hDsq (hd.mpr h)), mul_zero]

theorem continuous_twKerVD_ptUV (T : KDatum) (lam : ℕ) (μ : ℤ) {v : ℝ} (hv : 0 < v) :
    Continuous fun p : ℝ × ℍ ↦ T.twKerVD lam μ (ptUV p.1 hv) p.2 := by
  have h := (T.continuous_twKerVD_prod lam μ).comp
    (((continuous_ptUV hv).comp continuous_fst).prodMk (continuous_snd (X := ℝ) (Y := ℍ)))
  exact h

theorem continuous_kerTerm_ptUV (T : KDatum) (lam : ℕ) (μ : ℤ) {v : ℝ} (hv : 0 < v)
    (z : ℍ) (Q : BQF) :
    Continuous fun u : ℝ ↦ (T.W μ Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / T.t).re
        (((ptUV u hv : ℍ) : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)) := by
  have h := (T.continuous_kerTerm lam μ Q).comp
    ((continuous_ptUV hv).prodMk (continuous_const (y := z)))
  exact h

/-- **Stage (d1) for every fundamental `D < 0`**: for `v > 0`,
`∫₀¹ (Φ*_D f)_{μ_D}(u + iv) e(−|D|u/4) du =
  √v ∫_{𝒟ᵒ} (Σ_{Δ(Q) = D²} termAllD) f(z) y^{2λ} dμ`. -/
theorem adjFourierAllD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1, (kdD D hD hDneg).adjMu lam (muD D) f (ptUV u hv) *
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) =
      (Real.sqrt v : ℂ) * ∫ z in ModularGroup.fdo,
        (∑' Q : BQF, if Q.discrim = (D.natAbs : ℤ) ^ 2 then termAllD hD hDneg lam v Q z
          else 0) * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hmeas := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk f
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hvt : 0 < v / D.natAbs := div_pos hv htpos
  have hτt : ∀ u : ℝ, v / D.natAbs ≤ (((ptUV u hv : ℍ) : ℂ) / (kdD D hD hDneg).t).im :=
    fun u ↦ by rw [kdD_t, ptUV_div_natCast_im]
  have hnE : ∀ u : ℝ,
      ‖cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4)))‖ = 1 := fun u ↦ by
    rw [Complex.norm_exp]
    have : (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))).re = 0 := by
      have e : -(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4)) =
          (((-(π * (D.natAbs : ℝ) * u / 2) : ℝ) : ℂ)) * I := by
        push_cast; ring
      rw [e]; simp
    rw [this, Real.exp_zero]
  set F : ℝ → ℍ → ℂ := fun u z ↦
    (kdD D hD hDneg).twKerVD lam (muD D) (ptUV u hv) z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) *
      cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hK := continuous_twKerVD_ptUV (kdD D hD hDneg) lam (muD D) hv
    have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
    have he : Continuous fun u : ℝ ↦
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) := by fun_prop
    exact ((hK.mul ((continuous_cuspForm f).comp continuous_snd)).mul
      (hw.comp continuous_snd)).mul (he.comp continuous_fst)
  set K₁ := (lam.factorial : ℝ) * Real.exp (4 / (π * (v / D.natAbs))) *
    (12 + 488 / (π * (v / D.natAbs))) ^ 3 * Cf *
    ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))
  have hFb : ∀ u : ℝ, ∀ z ∈ ModularGroup.fdo, ‖F u z‖ ≤ Real.sqrt v * K₁ := by
    intro u z hz
    obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
    have hK := (kdD D hD hDneg).norm_twKerD_le_kerCv lam (muD D) hvt (hτt u) hx hy
    have hb := kerCv_mul_norm_le f lam hvt hCf0 hCf hy
    have hy0 := z.im_pos
    simp only [hF]
    rw [norm_mul, norm_mul, norm_mul, hnE, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    unfold KDatum.twKerVD
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), coe_ptUV_im]
    have hs := Real.sqrt_nonneg v
    calc Real.sqrt v * ‖(kdD D hD hDneg).twKerD lam (muD D) (↑(ptUV u hv)) z‖ * ‖f z‖ *
          z.im ^ (2 * lam)
        ≤ Real.sqrt v * kerCv (v / D.natAbs) lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
      _ = Real.sqrt v * (kerCv (v / D.natAbs) lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
      _ ≤ Real.sqrt v * K₁ := by gcongr
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict ModularGroup.fdo)) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable (Real.sqrt v * K₁) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod hmeas)] with p hp
    exact hFb p.1 p.2 hp.2
  have hL : ∀ u : ℝ, (kdD D hD hDneg).adjMu lam (muD D) f (ptUV u hv) *
      cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) =
      ∫ z in ModularGroup.fdo, F u z :=
    fun u ↦ (integral_mul_const _ _).symm
  simp only [hL]
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  set T : BQF → ℝ → ℂ := fun Q u ↦
    ((kdD D hD hDneg).W (muD D) Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / D.natAbs).re
        (((ptUV u hv : ℍ) : ℂ) / D.natAbs).im z.re z.im 0 Q.a Q.b Q.c)) *
      cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) with hT
  have hFT : ∀ u, F u z = ((Real.sqrt v : ℂ) * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))) *
      ∑' Q : BQF, T Q u := by
    intro u
    simp only [hF, hT]
    rw [tsum_mul_right]
    have ht := (kdD D hD hDneg).twKerD_eq_tsum (ptUV u hv).im_pos z lam (muD D)
    rw [kdD_t] at ht
    rw [← ht]
    unfold KDatum.twKerVD
    rw [coe_ptUV_im]
    ring
  set M := 14 + 5 * z.im ^ 2
  have hMK : majK z ≤ M := majK_le hx hy
  have hδ : 0 < π * (v / D.natAbs) / (4 * M) := by positivity
  set maj : BQF → ℝ := fun Q ↦ (lam.factorial : ℝ) *
    (Real.exp ((0 + 1) ^ 2 / (π * (v / D.natAbs) * (1 / 2) ^ 2)) *
      Real.exp (-(π * (v / D.natAbs) / (4 * M)) *
        ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) with hmaj
  have hmajs : Summable maj := ((summable_gauss3 hδ).mul_left _).mul_left _
  have hTb : ∀ Q u, ‖T Q u‖ ≤ maj Q := by
    intro Q u
    simp only [hT]
    rw [norm_mul, hnE, mul_one, norm_mul]
    have hW : ‖((kdD D hD hDneg).W (muD D) Q.a Q.b Q.c : ℂ)‖ ≤ 1 :=
      (kdD D hD hDneg).norm_W_le _ _ _ _
    have hb := norm_qz_pow_mul_le (τ := ((ptUV u hv : ℍ) : ℂ) / D.natAbs) (z := z) (w := 0)
      (S := 0) hvt (by norm_num : (0 : ℝ) < 1 / 2)
      ⟨by rw [ptUV_div_natCast_im], hy, hMK, by simp⟩ lam Q
    exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have hTc : ∀ Q, Continuous (T Q) := by
    intro Q
    have h1 := continuous_kerTerm_ptUV (kdD D hD hDneg) lam (muD D) hv z Q
    rw [kdD_t] at h1
    have he : Continuous fun u : ℝ ↦
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) := by fun_prop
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
  simp only [hT, integral_kerTermAllD_u]
  ring

/-! ## Stage (d2): the forms of discriminant `|D|²` and the unfolding -/

/-- `(kdD D hD hDneg).W` is `SL₂(ℤ)`-invariant on binary quadratic forms. -/
theorem wAllD_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (μ : ℤ) (γ : SL(2, ℤ)) (Q : BQF) :
    (kdD D hD hDneg).W μ (γ • Q).a (γ • Q).b (γ • Q).c =
      (kdD D hD hDneg).W μ Q.a Q.b Q.c := by
  change (negFundData hD hDneg).wOfData μ (γ • Q).a (γ • Q).b (γ • Q).c =
    (negFundData hD hDneg).wOfData μ Q.a Q.b Q.c
  unfold NegFundData.wOfData
  have hdisc : (γ • Q).b ^ 2 - 4 * (γ • Q).a * (γ • Q).c = Q.b ^ 2 - 4 * Q.a * Q.c := by
    have h := discrim_smul γ Q
    simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using h
  rw [hdisc]
  split_ifs
  · exact binaryFormGenusChar_smul (negFundData hD hDneg).s γ Q
  · rfl

theorem termAllD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) :
    termAllD hD hDneg lam v Q z =
      ((kdD D hD hDneg).W (muD D) Q.a Q.b Q.c : ℂ) * ((evalC Q z / (z.im : ℂ) ^ 2) ^ lam *
        cexp (((-(π * (v / D.natAbs) * (Q.discrim + 2 * hypR Q z ^ 2) / 2)) : ℝ) : ℂ)) := by
  rw [termAllD, qz_eq_evalC]
  congr 3
  rw [sgExp, hypR, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  push_cast
  field_simp
  ring

theorem termAllD_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) (v : ℝ) (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) :
    termAllD hD hDneg lam v (γ • Q) (γ • z) =
      conj (jF γ z) ^ (2 * lam) * termAllD hD hDneg lam v Q z := by
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have he : evalC (γ • Q) (γ • z : ℍ) = evalC Q z / jF γ z ^ 2 := by
    rw [← evalC_smul γ z Q, mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]
  have hq : evalC (γ • Q) (γ • z : ℍ) / (((γ • z : ℍ).im : ℝ) : ℂ) ^ 2 =
      conj (jF γ z) ^ 2 * (evalC Q z / (z.im : ℂ) ^ 2) := by
    rw [he, im_smul_eq]
    field_simp
  rw [termAllD_eq, termAllD_eq, wAllD_smul, discrim_smul, hypR_smul, hq, mul_pow, ← pow_mul,
    mul_comm 2 lam]
  ring

noncomputable def integrandAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (Q : BQF) (z : ℍ) : ℂ :=
  termAllD hD hDneg lam v Q z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)

theorem integrandAllD_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (v : ℝ)
    (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) :
    integrandAllD hD hDneg lam v f (γ • Q) (γ • z) = integrandAllD hD hDneg lam v f Q z := by
  subst hk
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hp : jF γ z ^ ((2 : ℤ) * lam) = jF γ z ^ (2 * lam) := by
    rw [show ((2 : ℤ) * lam) = ((2 * lam : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [integrandAllD, integrandAllD, termAllD_smul, cuspForm_smul, hp]
  have hI : ((((γ • z : ℍ).im ^ (2 * lam) : ℝ)) : ℂ) =
      ((z.im ^ (2 * lam) : ℝ) : ℂ) / (jF γ z * conj (jF γ z)) ^ (2 * lam) := by
    push_cast
    rw [im_smul_eq, div_pow]
  rw [hI]
  field_simp
  rw [mul_pow]
  ring

/-- The orbit map `(g, c) ↦ g⁻¹ · [0, |D|, c]` on `PSL₂(ℤ) × Fin |D|`. -/
noncomputable def orbitAllD (D : ℤ) (p : PSL(2, ℤ) × Fin D.natAbs) : BQF :=
  (p.1.out : SL(2, ℤ))⁻¹ • splitTriangularForm (D.natAbs : ℤ) (p.2 : ℕ)

theorem discrim_orbitAllD (D : ℤ) (p : PSL(2, ℤ) × Fin D.natAbs) :
    (orbitAllD D p).discrim = (D.natAbs : ℤ) ^ 2 := by
  rw [orbitAllD, discrim_smul, discrim_splitTriangularForm]

theorem orbitAllD_injective {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    Function.Injective (orbitAllD D) := by
  have htpos : (0 : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  rintro ⟨g, c⟩ ⟨g', c'⟩ h
  simp only [orbitAllD] at h
  have h1 : (g'.out * g.out⁻¹) • splitTriangularForm (D.natAbs : ℤ) (c : ℕ) =
      splitTriangularForm (D.natAbs : ℤ) (c' : ℕ) := by
    rw [mul_smul, h, smul_inv_smul]
  have hdvd := (TauCeti.BinaryQuadraticForm.exists_smul_splitTriangularForm_eq_iff
    (D.natAbs : ℤ) _ _).mp ⟨_, h1⟩
  have hcc : c = c' := by
    obtain ⟨m, hm⟩ := hdvd
    have hc : ((c : ℕ) : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast c.isLt
    have hc' : ((c' : ℕ) : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast c'.isLt
    have hm1 : m < 1 := by nlinarith
    have hm2 : -1 < m := by nlinarith
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    apply Fin.ext
    omega
  subst hcc
  have h2 := (TauCeti.BinaryQuadraticForm.smul_splitTriangularForm_eq_self_iff
    htpos.ne' _).mp h1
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

theorem orbitAllD_surjective {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {Q : BQF} (hQ : Q.discrim = (D.natAbs : ℤ) ^ 2) :
    ∃ p, orbitAllD D p = Q := by
  have htpos : (0 : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  obtain ⟨γ, c, hc0, hcD, hγ⟩ :=
    TauCeti.BinaryQuadraticForm.exists_smul_eq_splitTriangularForm_of_discrim_eq_sq Q
      (s := (D.natAbs : ℤ)) htpos.ne' hQ
  have hcD' : c < (D.natAbs : ℤ) := by simpa [abs_of_pos htpos] using hcD
  refine ⟨((γ : PSL(2, ℤ)), ⟨c.toNat, by omega⟩), ?_⟩
  obtain ⟨z, hz, hout⟩ : ∃ z ∈ Subgroup.center SL(2, ℤ),
      ((γ : PSL(2, ℤ)).out : SL(2, ℤ)) = γ * z := by
    have h := QuotientGroup.mk_out_eq_mul (Subgroup.center SL(2, ℤ)) γ
    obtain ⟨⟨z, hz⟩, hz'⟩ := h
    exact ⟨z, hz, hz'⟩
  simp only [orbitAllD]
  have hcn : (((c.toNat : ℕ) : ℤ)) = c := Int.toNat_of_nonneg hc0
  rw [hout, hcn, ← hγ,
    mul_inv_rev, mul_smul, inv_smul_smul, center_smul_form (Subgroup.inv_mem _ hz)]

/-- **The classes of discriminant `|D|²`**: `PSL₂(ℤ) × Fin |D| ≃ {Q : Δ(Q) = |D|²}`. -/
noncomputable def orbitAllDEquiv {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    PSL(2, ℤ) × Fin D.natAbs ≃ {Q : BQF // Q.discrim = (D.natAbs : ℤ) ^ 2} :=
  Equiv.ofBijective (fun p ↦ ⟨orbitAllD D p, discrim_orbitAllD D p⟩)
    ⟨fun _ _ h ↦ orbitAllD_injective hD hDneg (congrArg Subtype.val h),
      fun Q ↦ (orbitAllD_surjective hD hDneg Q.2).imp fun _ hp ↦ Subtype.ext hp⟩

theorem tsum_discrim_sq_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (φ : BQF → ℂ) :
    ∑' Q : BQF, (if Q.discrim = (D.natAbs : ℤ) ^ 2 then φ Q else 0) =
      ∑' p : PSL(2, ℤ) × Fin D.natAbs, φ (orbitAllD D p) := by
  have h1 : ∑' Q : BQF, (if Q.discrim = (D.natAbs : ℤ) ^ 2 then φ Q else 0) =
      ∑' Q : {Q : BQF // Q.discrim = (D.natAbs : ℤ) ^ 2}, φ Q := by
    rw [show (∑' Q : {Q : BQF // Q.discrim = (D.natAbs : ℤ) ^ 2}, φ Q) =
      ∑' Q : ({Q : BQF | Q.discrim = (D.natAbs : ℤ) ^ 2} : Set BQF), φ Q from rfl,
      tsum_subtype]
    exact tsum_congr fun Q ↦ by simp [Set.indicator_apply]
  rw [h1, ← (orbitAllDEquiv hD hDneg).tsum_eq]
  rfl

theorem tsum_orbitAllD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (φ : BQF → ENNReal) :
    ∑' p : PSL(2, ℤ) × Fin D.natAbs, φ (orbitAllD D p) ≤ ∑' Q : BQF, φ Q :=
  tsum_comp_le_tsum_of_injective (orbitAllD_injective hD hDneg) φ

theorem norm_termAllD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) {z : ℍ} {y₀ M : ℝ} (hy₀ : 0 < y₀)
    (hy : y₀ ≤ z.im) (hM : majK z ≤ M) (Q : BQF) :
    ‖termAllD hD hDneg lam v Q z‖ ≤ lam.factorial *
      (Real.exp ((0 + 1) ^ 2 / (π * (v / D.natAbs) * y₀ ^ 2)) *
        Real.exp (-(π * (v / D.natAbs) / (4 * M)) *
          ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hvt : 0 < v / D.natAbs := div_pos hv htpos
  have hb := norm_qz_pow_mul_le (τ := ((v / D.natAbs : ℝ) : ℂ) * I) (z := z) (w := 0) (S := 0)
    hvt hy₀ ⟨by simp, hy, hM, by simp⟩ lam Q
  have hre : (((v / D.natAbs : ℝ) : ℂ) * I).re = 0 := by simp
  have him : (((v / D.natAbs : ℝ) : ℂ) * I).im = v / D.natAbs := by simp
  rw [hre, him] at hb
  have hW : ‖((kdD D hD hDneg).W (muD D) Q.a Q.b Q.c : ℂ)‖ ≤ 1 :=
    (kdD D hD hDneg).norm_W_le _ _ _ _
  rw [termAllD, norm_mul]
  exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

theorem summable_norm_termAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) (z : ℍ) :
    Summable fun Q : BQF ↦ ‖termAllD hD hDneg lam v Q z‖ := by
  have hM := majK_pos z
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hδ : 0 < π * (v / D.natAbs) / (4 * majK z) := by positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_termAllD_le hD hDneg lam hv z.im_pos le_rfl le_rfl)
    (((summable_gauss3 hδ).mul_left _).mul_left _)

theorem tsum_norm_termAllD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) {z : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) :
    ∑' Q : BQF, ‖termAllD hD hDneg lam v Q z‖ ≤ kerCv (v / D.natAbs) lam z.im := by
  set M := 14 + 5 * z.im ^ 2
  have hM : 0 < M := by positivity
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hvt : 0 < v / D.natAbs := div_pos hv htpos
  have hδ : 0 < π * (v / D.natAbs) / (4 * M) := by positivity
  have hmaj := norm_termAllD_le hD hDneg lam hv (by norm_num : (0 : ℝ) < 1 / 2) hy
    (majK_le hx hy) (M := M)
  refine (Summable.tsum_le_tsum hmaj (summable_norm_termAllD hD hDneg lam hv z)
    (((summable_gauss3 hδ).mul_left _).mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_mul_left]
  have hg := tsum_gauss3_le hδ
  unfold kerCv
  have e1 : (0 + 1) ^ 2 / (π * (v / D.natAbs) * (1 / 2) ^ 2) = 4 / (π * (v / D.natAbs)) := by
    field_simp; norm_num
  have e2 : 2 / (π * (v / D.natAbs) / (4 * M)) = 8 * M / (π * (v / D.natAbs)) := by
    field_simp; ring
  rw [e1]
  rw [e2] at hg
  gcongr

theorem continuous_termAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) (Q : BQF) :
    Continuous fun z : ℍ ↦ termAllD hD hDneg lam v Q z := by
  have h := ((kdD D hD hDneg).continuous_kerTerm lam (muD D) Q).comp
    ((continuous_const (y := ptUV 0 hv)).prodMk (continuous_id (X := ℍ)))
  convert h using 1
  funext z
  simp only [Function.comp_apply, termAllD, kdD_t, ptUV_div_natCast_re, ptUV_div_natCast_im,
    zero_div, id_eq]

theorem continuous_integrandAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k) (Q : BQF) :
    Continuous fun z : ℍ ↦ integrandAllD hD hDneg lam v f Q z := by
  have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
  exact ((continuous_termAllD hD hDneg lam hv Q).mul (continuous_cuspForm f)).mul hw

/-- The unfolded integrand at fundamental `D < 0`:
`Σ_{c mod |D|} termAllD([0, |D|, c], z) f(z) y^{2λ}`. -/
noncomputable def unfoldAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ c : Fin D.natAbs,
    integrandAllD hD hDneg lam v f (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)) z

theorem integrandAllD_psl_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k)
    (g : PSL(2, ℤ)) (c : Fin D.natAbs) (z : ℍ) :
    integrandAllD hD hDneg lam v f (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)) (g • z) =
      integrandAllD hD hDneg lam v f (orbitAllD D (g, c)) z := by
  rw [psl_smul_eq_out, orbitAllD]
  conv_lhs =>
    rw [← smul_inv_smul (g.out : SL(2, ℤ)) (splitTriangularForm (D.natAbs : ℤ) (c : ℕ))]
  exact integrandAllD_smul hD hDneg hk f v _ _ z

theorem integrandAllD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {v : ℝ} (f : ℍ → ℂ) (Q : BQF) (z : ℍ) :
    integrandAllD hD hDneg lam v f Q z =
      termAllD hD hDneg lam v Q z * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
  rw [integrandAllD, mul_assoc]

theorem tsum_unfoldAllD_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (hv : 0 < v)
    (z : ℍ) :
    ∑' g : PSL(2, ℤ), unfoldAllD hD hDneg lam v f (g • z) =
      (∑' Q : BQF, if Q.discrim = (D.natAbs : ℤ) ^ 2 then termAllD hD hDneg lam v Q z else 0) *
        f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hs : Summable fun p : PSL(2, ℤ) × Fin D.natAbs ↦
      integrandAllD hD hDneg lam v f (orbitAllD D p) z := by
    simp only [integrandAllD_eq]
    exact (((summable_norm_termAllD hD hDneg lam hv z).of_norm).comp_injective
      (orbitAllD_injective hD hDneg)).mul_right _
  simp only [unfoldAllD, integrandAllD_psl_smul hD hDneg hk f]
  have h1 : ∑' g : PSL(2, ℤ), ∑ c : Fin D.natAbs,
        integrandAllD hD hDneg lam v f (orbitAllD D (g, c)) z =
      ∑' p : PSL(2, ℤ) × Fin D.natAbs,
        integrandAllD hD hDneg lam v f (orbitAllD D p) z := by
    rw [hs.tsum_prod' fun g ↦ (hs.comp_injective (Prod.mk_right_injective g))]
    exact tsum_congr fun g ↦ (tsum_fintype _).symm
  rw [h1, mul_assoc, tsum_discrim_sq_eq hD hDneg]
  simp only [integrandAllD_eq]
  rw [tsum_mul_right]

theorem tsum_enorm_integrandAllD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {v : ℝ} {k : ℤ} (f : CuspForm 𝒮ℒ k) (hv : 0 < v)
    {Cf : ℝ} (hCf0 : 0 ≤ Cf)
    (hCf : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ Cf * Real.exp (-(2 * π * z.im)))
    {z : ℍ} (hz : z ∈ ModularGroup.fdo) :
    ∑' Q : BQF, ‖integrandAllD hD hDneg lam v f Q z‖ₑ ≤ ENNReal.ofReal
      (lam.factorial * Real.exp (4 / (π * (v / D.natAbs))) *
        (12 + 488 / (π * (v / D.natAbs))) ^ 3 * Cf *
        ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hy0 := z.im_pos
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hvt : 0 < v / D.natAbs := div_pos hv htpos
  have hs := summable_norm_termAllD hD hDneg lam hv z
  have hnorm : ∀ Q, ‖integrandAllD hD hDneg lam v f Q z‖ =
      ‖termAllD hD hDneg lam v Q z‖ * (‖f z‖ * z.im ^ (2 * lam)) := fun Q ↦ by
    rw [integrandAllD_eq, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hs' : Summable fun Q ↦ ‖integrandAllD hD hDneg lam v f Q z‖ := by
    simp only [hnorm]; exact hs.mul_right _
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs']
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hnorm]
  rw [tsum_mul_right]
  have h1 := tsum_norm_termAllD_le hD hDneg lam hv hx hy
  have h2 := kerCv_mul_norm_le f lam hvt hCf0 hCf hy
  calc (∑' Q : BQF, ‖termAllD hD hDneg lam v Q z‖) * (‖f z‖ * z.im ^ (2 * lam))
      ≤ kerCv (v / D.natAbs) lam z.im * (‖f z‖ * z.im ^ (2 * lam)) := by gcongr
    _ = kerCv (v / D.natAbs) lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by ring
    _ ≤ _ := h2

theorem lintegral_unfoldAllD_lt_top {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    ∫⁻ z, ∑ c : Fin D.natAbs,
      ‖integrandAllD hD hDneg lam v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)) z‖ₑ < ⊤ := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk0 f
  have hmeas : ∀ Q, Measurable fun z ↦ ‖integrandAllD hD hDneg lam v f Q z‖ₑ := fun Q ↦
    (continuous_integrandAllD hD hDneg lam hv f Q).measurable.eNorm
  rw [ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum'']
  simp only [integrandAllD_psl_smul hD hDneg hk f]
  rw [← lintegral_tsum fun g ↦ (Finset.measurable_sum _ fun c _ ↦
    (hmeas (orbitAllD D (g, c)))).aemeasurable]
  have hpt : ∀ z ∈ ModularGroup.fdo, ∑' g : PSL(2, ℤ), ∑ c : Fin D.natAbs,
      ‖integrandAllD hD hDneg lam v f (orbitAllD D (g, c)) z‖ₑ ≤ ENNReal.ofReal
        (lam.factorial * Real.exp (4 / (π * (v / D.natAbs))) *
          (12 + 488 / (π * (v / D.natAbs))) ^ 3 * Cf *
          ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
    intro z hz
    have e : ∑' g : PSL(2, ℤ), ∑ c : Fin D.natAbs,
          ‖integrandAllD hD hDneg lam v f (orbitAllD D (g, c)) z‖ₑ =
        ∑' p : PSL(2, ℤ) × Fin D.natAbs,
          ‖integrandAllD hD hDneg lam v f (orbitAllD D p) z‖ₑ := by
      rw [tsum_prod']
      exact tsum_congr fun g ↦ (tsum_fintype _).symm
    rw [e]
    exact (tsum_orbitAllD_le hD hDneg fun Q ↦ ‖integrandAllD hD hDneg lam v f Q z‖ₑ).trans
      (tsum_enorm_integrandAllD_le hD hDneg f hv hCf0 hCf hz)
  refine (setLIntegral_mono' ModularGroup.isOpen_fdo.measurableSet hpt).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_fdo_ne_top.lt_top

theorem continuous_unfoldAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {v : ℝ} (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    Continuous (unfoldAllD hD hDneg lam v f) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_integrandAllD hD hDneg lam hv f _

theorem integrable_integrandAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) (c : Fin D.natAbs) :
    Integrable (integrandAllD hD hDneg lam v f
      (splitTriangularForm (D.natAbs : ℤ) (c : ℕ))) := by
  refine ⟨(continuous_integrandAllD hD hDneg lam hv f _).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_)
    (lintegral_unfoldAllD_lt_top hD hDneg hk hk0 f hv)
  exact Finset.single_le_sum
    (f := fun c : Fin D.natAbs ↦
      ‖integrandAllD hD hDneg lam v f (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)) z‖ₑ)
    (fun _ _ ↦ zero_le) (Finset.mem_univ c)

theorem integrable_unfoldAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    Integrable (unfoldAllD hD hDneg lam v f) :=
  integrable_finsetSum _ fun c _ ↦ integrable_integrandAllD hD hDneg hk hk0 f hv c

/-- **Stage (d2) for every fundamental `D < 0`, the unfolding**:
`∫_{𝒟ᵒ} Σ_{Δ(Q) = D²} termAllD f y^{2λ} = ∫_ℍ unfoldAllD`. -/
theorem integral_fdo_discrim_sq_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    ∫ z in ModularGroup.fdo,
        (∑' Q : BQF, if Q.discrim = (D.natAbs : ℤ) ^ 2 then termAllD hD hDneg lam v Q z
          else 0) * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
      ∫ z, unfoldAllD hD hDneg lam v f z := by
  have hint := integrable_unfoldAllD hD hDneg hk hk0 f hv
  have hcont := continuous_unfoldAllD hD hDneg (lam := lam) hv f
  rw [ModularGroup.isFundamentalDomain_fdo.integral_eq_tsum'' _ hint]
  have hfin : ∑' g : PSL(2, ℤ),
      ∫⁻ z in ModularGroup.fdo, ‖unfoldAllD hD hDneg lam v f (g • z)‖ₑ ≠ ⊤ := by
    rw [← ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum''
      fun z ↦ ‖unfoldAllD hD hDneg lam v f z‖ₑ]
    exact hint.2.ne
  rw [← integral_tsum (f := fun g z ↦ unfoldAllD hD hDneg lam v f (g • z))
    (fun g ↦ (hcont.measurable.comp (measurable_const_smul g)).aestronglyMeasurable) hfin]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ ?_
  exact (tsum_unfoldAllD_smul hD hDneg hk f hv z).symm

/-! ## Stage (d3a): the ray integral of `f ⊗ χ_D` at level `D²` -/

theorem chiD_neg_one_of_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] : chiD hD (-1) = -1 := by
  rw [chiD_neg_one, Int.sign_eq_neg_one_of_neg hDneg, Int.cast_neg, Int.cast_one]

theorem twistOne_chiD_fricke {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    twistOne (chiD hD) f (frickeGL ℝ (D.natAbs ^ 2) • z) =
      -((D.natAbs : ℂ) * z) ^ k * twistOne (chiD hD) f z := by
  have h := twistOne_fricke_apply (ψ := chiD hD) (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) f z
  rw [chiD_neg_one_of_neg hD hDneg] at h
  rw [h]
  ring

theorem coe_fricke_Dsq (D : ℤ) [NeZero D.natAbs] (w : ℍ) :
    ((frickeGL ℝ (D.natAbs ^ 2) • w : ℍ) : ℂ) =
      -1 / ((D.natAbs : ℂ) ^ 2 * (w : ℂ)) := by
  rw [coe_frickeGL_smul]
  push_cast
  rfl

theorem norm_twistOne_chiD_eq_fricke {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) (w : ℍ) :
    ‖twistOne (chiD hD) f w‖ = ((D.natAbs : ℝ) * ‖(w : ℂ)‖)⁻¹ ^ k *
      ‖twistOne (chiD hD) f (frickeGL ℝ (D.natAbs ^ 2) • w)‖ := by
  have hw : w = frickeGL ℝ (D.natAbs ^ 2) • (frickeGL ℝ (D.natAbs ^ 2) • w) :=
    (frickeGL_smul_frickeGL_smul _ w).symm
  have hw0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  have hn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  have ht0 : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  conv_lhs => rw [hw, twistOne_chiD_fricke hD hDneg f]
  rw [norm_mul, norm_neg, norm_pow, norm_mul, coe_fricke_Dsq, norm_div, norm_neg, norm_one,
    norm_mul, norm_pow, Complex.norm_natCast]
  congr 1
  congr 1
  field_simp

theorem im_frickeGL_Dsq_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] (w : ℍ) :
    (frickeGL ℝ (D.natAbs ^ 2) • w).im =
      w.im / ((D.natAbs : ℝ) ^ 2 * ‖(w : ℂ)‖ ^ 2) := by
  rw [← UpperHalfPlane.coe_im, coe_fricke_Dsq]
  have hw0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  have hn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  have ht0 : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hD2 : ((D.natAbs : ℂ) ^ 2) = ((((D.natAbs : ℝ) ^ 2 : ℝ)) : ℂ) := by push_cast; ring
  rw [hD2, div_im, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  simp only [neg_re, neg_im, one_re, one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp
  simp only [zero_mul, neg_zero, zero_sub, neg_neg, UpperHalfPlane.coe_im]

/-- `(f ⊗ χ_D)` viewed as a function on `ℂ` via `ofComplex`. -/
noncomputable def twistFCAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs]
    {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) (w : ℂ) : ℂ :=
  twistOne (chiD hD) f (ofComplex w)

theorem differentiableOn_twistFCAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs]
    {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) :
    DifferentiableOn ℂ (twistFCAllD hD f) {w | 0 < w.im} :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo _)

/-- The ray integral `Φ(w) = ∫₀^∞ yⁿ w^{n+1} (f ⊗ χ_D)(yw) dy` at level `D²`. -/
noncomputable def rayFD {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs]
    {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (w : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ n * w ^ (n + 1) * twistFCAllD hD f (y * w)

theorem continuousOn_rayFD {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs]
    {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ n * w ^ (n + 1) * twistFCAllD hD f (y * w))
      (Ioi 0) := by
  have h0 : Continuous fun y : ℝ ↦ (y : ℂ) * w := by fun_prop
  have hm : MapsTo (fun y : ℝ ↦ (y : ℂ) * w) (Ioi 0) {w : ℂ | 0 < w.im} :=
    fun y hy ↦ im_ofReal_mul_pos hy hw
  have hc : ContinuousOn (twistFCAllD hD f) {w : ℂ | 0 < w.im} :=
    (differentiableOn_twistFCAllD hD f).continuousOn
  have h1 : ContinuousOn (fun y : ℝ ↦ twistFCAllD hD f (y * w)) (Ioi 0) :=
    hc.comp h0.continuousOn hm
  have h2 : Continuous fun y : ℝ ↦ (y : ℂ) ^ n * w ^ (n + 1) :=
    (continuous_ofReal.pow n).mul continuous_const
  exact h2.continuousOn.mul h1

theorem integrableOn_pow_mul_exp_neg_nat (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-(c * y))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := c)
    (by have := n.cast_nonneg (α := ℝ); linarith) one_pos hc
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_one, Real.rpow_natCast, neg_mul]

theorem exists_rayFD_bound {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧ ∀ y ∈ Ioi (0 : ℝ),
      ∀ w ∈ Metric.ball w₀ (w₀.im / 2),
        ‖(y : ℂ) ^ n * w ^ (n + 1) * twistFCAllD hD f (y * w)‖ ≤ bound y := by
  set t : ℝ := (D.natAbs : ℝ) with ht
  have ht0 : 0 < t := Nat.cast_pos.mpr (natAbs_pos_of_neg hD hDneg)
  set δ := w₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set R := ‖w₀‖ + δ with hR
  have hR0 : 0 < R := by positivity
  set A := δ / (t * R) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_exp_of_le_im (twistOne (chiD hD) f) (n := n)
    (by push_cast; ring) hA0
  set ε := 2 * π * δ / (t ^ 2 * R ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  set Y := 1 / (t * R) with hY
  set K := (t * δ)⁻¹ ^ (2 * n + 2) * ((n + 2).factorial / ε ^ (n + 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun y ↦ R ^ (n + 1) * C * (y ^ n * Real.exp (-(2 * π * δ * y)) +
    K * (Iic Y).indicator (fun _ : ℝ ↦ (1 : ℝ)) y), ?_, ?_⟩
  · have h1 : IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-(2 * π * δ * y))) (Ioi 0) :=
      integrableOn_pow_mul_exp_neg_nat n (by positivity)
    have hI : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 Y) :=
      continuous_const.integrableOn_Icc
    have h2 : IntegrableOn ((Iic Y).indicator fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic]
      exact hI.mono_set fun y hy ↦ ⟨hy.2.le, hy.1⟩
    exact (h1.add (h2.const_mul K)).const_mul (R ^ (n + 1) * C)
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
    have hFC : twistFCAllD hD f ((y : ℂ) * w) =
        twistOne (chiD hD) f ⟨(y : ℂ) * w, him⟩ := by
      rw [twistFCAllD, ofComplex_apply_of_im_pos him]
    set τ : ℍ := ⟨(y : ℂ) * w, him⟩ with hτ
    have hτim : τ.im = y * w.im := by
      rw [hτ, ← UpperHalfPlane.coe_im]
      exact Complex.im_ofReal_mul y w
    have hτn : ‖(τ : ℂ)‖ = y * ‖w‖ := by
      rw [hτ, UpperHalfPlane.coe_mk, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    rw [hFC, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hy0.le]
    have hind0 : 0 ≤ (Iic Y).indicator (fun _ : ℝ ↦ (1 : ℝ)) y :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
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
      calc y ^ n * ‖w‖ ^ (n + 1) * ‖twistOne (chiD hD) f τ‖
          ≤ y ^ n * R ^ (n + 1) * (C * Real.exp (-(2 * π * δ * y))) := by
            gcongr
            exact hF.trans (by gcongr)
        _ = R ^ (n + 1) * C * (y ^ n * Real.exp (-(2 * π * δ * y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hK0 hind0))
            (by positivity)
    · have hyR : y * (t * R) < 1 := by
        have h := hyY
        rw [hY, lt_div_iff₀ (by positivity)] at h
        exact h
      have hz : δ / (t ^ 2 * y * R ^ 2) ≤ (frickeGL ℝ (D.natAbs ^ 2) • τ).im := by
        rw [im_frickeGL_Dsq_smul hD hDneg, ← ht, hτim, hτn,
          show y * w.im / (t ^ 2 * (y * ‖w‖) ^ 2) = w.im / (t ^ 2 * y * ‖w‖ ^ 2) by
            field_simp]
        have hwim0 : 0 ≤ w.im := hδ0.le.trans hwim'
        gcongr
      have hAz : A ≤ (frickeGL ℝ (D.natAbs ^ 2) • τ).im := by
        refine le_trans ?_ hz
        have ht2 : t ^ 2 * y * R ^ 2 ≤ t * R := by
          have := mul_lt_mul_of_pos_left hyR (by positivity : (0 : ℝ) < t * R)
          nlinarith
        exact div_le_div_of_nonneg_left hδ0.le (by positivity) ht2
      have hF' := hC _ hAz
      have ht_le : (t * ‖(τ : ℂ)‖)⁻¹ ≤ (t * (y * δ))⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        rw [hτn]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn.le hy0.le) ht0.le
      have hFτ : ‖twistOne (chiD hD) f τ‖ ≤
          (t * (y * δ))⁻¹ ^ (2 * n + 2) * (C * Real.exp (-(ε * y⁻¹))) := by
        rw [norm_twistOne_chiD_eq_fricke hD hDneg f τ, ← ht]
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) ht_le (2 * n + 2)) (hF'.trans ?_)
          (norm_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC0
        calc ε * y⁻¹ = 2 * π * (δ / (t ^ 2 * y * R ^ 2)) := by
              rw [hε]
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
      have hE : Real.exp (-(ε * y⁻¹)) ≤
          ((n + 2).factorial / ε ^ (n + 2)) * y ^ (n + 2) := by
        have h := pow_mul_exp_neg_le (n + 2) hε0 (inv_nonneg.mpr hy0.le)
        calc Real.exp (-(ε * y⁻¹)) =
              (y⁻¹ ^ (n + 2) * Real.exp (-(ε * y⁻¹))) * y ^ (n + 2) := by
              rw [inv_pow]
              field_simp
          _ ≤ _ := by gcongr
      have hind : (Iic Y).indicator (fun _ : ℝ ↦ (1 : ℝ)) y = 1 :=
        Set.indicator_of_mem (mem_Iic.mpr hyY.le) _
      have hycancel : y ^ n * (t * (y * δ))⁻¹ ^ (2 * n + 2) * y ^ (n + 2) =
          (t * δ)⁻¹ ^ (2 * n + 2) := by
        have hinv : (t * (y * δ))⁻¹ ^ (2 * n + 2) =
            (t * δ)⁻¹ ^ (2 * n + 2) * y⁻¹ ^ (2 * n + 2) := by
          rw [show t * (y * δ) = (t * δ) * y by ring, mul_inv, mul_pow]
        rw [hinv]
        have hy2 : y ^ n * y ^ (n + 2) = y ^ (2 * n + 2) := by
          rw [← pow_add, show n + (n + 2) = 2 * n + 2 by ring]
        calc y ^ n * ((t * δ)⁻¹ ^ (2 * n + 2) * y⁻¹ ^ (2 * n + 2)) * y ^ (n + 2)
            = (t * δ)⁻¹ ^ (2 * n + 2) *
                ((y ^ n * y ^ (n + 2)) * y⁻¹ ^ (2 * n + 2)) := by ring
          _ = (t * δ)⁻¹ ^ (2 * n + 2) * ((y * y⁻¹) ^ (2 * n + 2)) := by rw [hy2, ← mul_pow]
          _ = (t * δ)⁻¹ ^ (2 * n + 2) := by rw [mul_inv_cancel₀ hy0.ne', one_pow, mul_one]
      calc y ^ n * ‖w‖ ^ (n + 1) * ‖twistOne (chiD hD) f τ‖
          ≤ y ^ n * R ^ (n + 1) * ((t * (y * δ))⁻¹ ^ (2 * n + 2) *
              (C * (((n + 2).factorial / ε ^ (n + 2)) * y ^ (n + 2)))) := by
            gcongr
            exact hFτ.trans (by gcongr)
        _ = R ^ (n + 1) * C * ((y ^ n * (t * (y * δ))⁻¹ ^ (2 * n + 2) * y ^ (n + 2)) *
              ((n + 2).factorial / ε ^ (n + 2))) := by ring
        _ = R ^ (n + 1) * C * (K * 1) := by rw [hycancel, hK, mul_one]
        _ ≤ _ := by
            rw [hind]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
              (by positivity)

theorem analyticOnNhd_rayFD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) :
    AnalyticOnNhd ℂ (rayFD hD f) {w : ℂ | 0 < w.im} := by
  have hs : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  exact TauCeti.analyticOnNhd_integral_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w (y : ℝ) ↦ (y : ℂ) ^ n * w ^ (n + 1) * twistFCAllD hD f (y * w)) hs
    (fun w hw ↦ (continuousOn_rayFD hD f hw).aestronglyMeasurable measurableSet_Ioi)
    (fun w₀ hw₀ ↦ by
      obtain ⟨b, hbi, hb⟩ := exists_rayFD_bound hD hDneg f hw₀
      refine ⟨Metric.ball w₀ (w₀.im / 2), Metric.ball_mem_nhds _ (by
        have : 0 < w₀.im := hw₀; positivity), b, hbi, ?_⟩
      exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun y hy w hw ↦ hb y hy w hw))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ by
      have h1 : DifferentiableOn ℂ (fun w : ℂ ↦ twistFCAllD hD f ((y : ℂ) * w))
          {w : ℂ | 0 < w.im} :=
        DifferentiableOn.comp (g := twistFCAllD hD f) (f := fun w : ℂ ↦ (y : ℂ) * w)
          (differentiableOn_twistFCAllD hD f) ((differentiable_id.const_mul _).differentiableOn)
          fun w hw ↦ im_ofReal_mul_pos hy hw
      have h2 : Differentiable ℂ fun w : ℂ ↦ (y : ℂ) ^ n * w ^ (n + 1) :=
        (differentiable_const _).mul (differentiable_pow (n + 1))
      exact h2.differentiableOn.mul h1))

theorem rayFD_ofReal_mul_I {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs]
    {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) {s : ℝ} (hs : 0 < s) :
    rayFD hD f ((s : ℂ) * I) = rayFD hD f I := by
  have h := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (u : ℂ) ^ n * I ^ (n + 1) * twistFCAllD hD f (u * I)) 0 hs
  rw [mul_zero] at h
  have hc : ∀ y : ℝ, (y : ℂ) ^ n * ((s : ℂ) * I) ^ (n + 1) *
        twistFCAllD hD f (y * ((s : ℂ) * I)) =
      (s : ℂ) * (((s * y : ℝ) : ℂ) ^ n * I ^ (n + 1) *
        twistFCAllD hD f (((s * y : ℝ) : ℂ) * I)) := by
    intro y
    rw [show (y : ℂ) * ((s : ℂ) * I) = ((s * y : ℝ) : ℂ) * I by push_cast; ring, ofReal_mul,
      mul_pow, mul_pow, pow_succ]
    ring
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  unfold rayFD
  simp_rw [hc]
  rw [integral_const_mul, h, Complex.real_smul, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hs0,
    one_mul]

theorem rayFD_eq_rayFD_I {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {w : ℂ} (hw : 0 < w.im) : rayFD hD f w = rayFD hD f I := by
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
  have hfreq : ∃ᶠ z in 𝓝[≠] I, rayFD hD f z = (fun _ ↦ rayFD hD f I) z :=
    hT.frequently ((eventually_nhdsWithin_of_eventually_nhds
      ((lt_mem_nhds one_pos).mono fun s hs ↦ rayFD_ofReal_mul_I hD f hs)).frequently)
  exact (analyticOnNhd_rayFD hD hDneg f).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hU hI hfreq hw

theorem sqrt_natAbs_sq (D : ℤ) : Real.sqrt (((D.natAbs ^ 2 : ℕ) : ℝ)) = (D.natAbs : ℝ) := by
  push_cast
  exact Real.sqrt_sq (Nat.cast_nonneg D.natAbs)

theorem resToImagAxis_twistOne {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs]
    {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) {u : ℝ} (hu : 0 < u) :
    resToImagAxis (⇑(twistOne (chiD hD) f)) u = twistFCAllD hD f ((u : ℂ) * I) := by
  rw [resToImagAxis_of_pos _ hu, twistFCAllD, ofComplex_apply_of_im_pos (by simpa using hu)]
  exact congrArg _ (UpperHalfPlane.ext (mul_comm _ _))

theorem mellin_axisN_twistOne {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) :
    mellin (axisN (twistOne (chiD hD) f)) ((n : ℂ) + 1) =
      (D.natAbs : ℂ) ^ (n + 1) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ n * twistFCAllD hD f (u * I) := by
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (natAbs_pos_of_neg hD hDneg).ne'
  have h := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (u : ℂ) ^ n * twistFCAllD hD f (u * I)) 0 (b := (D.natAbs : ℝ)⁻¹)
    (inv_pos.mpr htpos)
  rw [mul_zero, inv_inv] at h
  have he : ∀ t ∈ Ioi (0 : ℝ),
      (t : ℂ) ^ (((n : ℂ) + 1) - 1) • axisN (twistOne (chiD hD) f) t =
      (D.natAbs : ℂ) ^ n * ((((D.natAbs : ℝ)⁻¹ * t : ℝ) : ℂ) ^ n *
        twistFCAllD hD f ((((D.natAbs : ℝ)⁻¹ * t : ℝ) : ℂ) * I)) := by
    intro t ht
    have ht' : (0 : ℝ) < t / D.natAbs := div_pos ht htpos
    rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul, axisN, sqrt_natAbs_sq,
      resToImagAxis_twistOne hD f ht', div_eq_inv_mul]
    push_cast
    rw [mul_pow, inv_pow]
    field_simp
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, h,
    Complex.real_smul]
  push_cast
  rw [pow_succ]
  ring

theorem integral_rayFD_I {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ n * twistFCAllD hD f (u * I) =
      (n.factorial : ℂ) / (2 * π) ^ (n + 1) *
        ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((n : ℂ) + 1) := by
  have hk : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ) := by positivity
  have hL := L_center_eq (twistOne (chiD hD) f) hk n
  rw [natCast_sq_cpow_half, frickeCompletedL_eq_mellin_axisN,
    mellin_axisN_twistOne hD hDneg f] at hL
  generalize (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ n * twistFCAllD hD f (u * I)) = X at hL ⊢
  rw [hL]
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (natAbs_pos_of_neg hD hDneg).ne'
  field_simp

/-- **`rayFD hD f w = i^{n+1} · n!/(2π)^{n+1} · L(f ⊗ χ_D, n + 1)` for every `w ∈ ℍ`.** -/
theorem rayFD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {w : ℂ} (hw : 0 < w.im) :
    rayFD hD f w = I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) *
      ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
        (twistOne (chiD hD) f) ((n : ℂ) + 1)) := by
  rw [rayFD_eq_rayFD_I hD hDneg f hw, ← integral_rayFD_I hD hDneg f, rayFD,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by ring)

/-! ## Stage (d3b): shear, Birch for all `D < 0`, and the Gaussian -/

theorem qz_split {t : ℕ} (ht : t ≠ 0) (s y : ℝ) (hy : 0 < y) (c : ℤ) :
    qz (y * s - c / t) y 0 t c = (t : ℂ) * ((s : ℂ) + I) / y := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  rw [qz]
  push_cast
  field_simp
  ring

theorem sgExp_split {t : ℕ} (ht : t ≠ 0) (v s y : ℝ) (hy : 0 < y) (c : ℤ) :
    sgExp 0 (v / t) (y * s - c / t) y 0 0 t c =
      ((-(π * (t : ℝ) * v / 2) + -(π * (t : ℝ) * v) * s ^ 2 : ℝ) : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  rw [sgExp]
  push_cast
  field_simp
  ring

theorem toC_shearY_div (t : ℕ) (s y : ℝ) (c : ℤ) :
    toC (shearY (-((c : ℝ) / t)) (s, y)) = (y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / t := by
  rw [toC_apply]
  simp only [shearY]
  push_cast
  ring

theorem coe_sub_div (t : ℕ) (s y : ℝ) (c : ℤ) :
    (y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / t = ((y * s - c / t : ℝ) : ℂ) + y * I := by
  push_cast
  ring

/-- **The sheared term** for `[0, |D|, c]` at weight `2n + 2` (`lam = n + 1`). -/
theorem shear_integrandAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (n : ℕ) (f : ℍ → ℂ) (v : ℝ) {s y : ℝ} (hy : 0 < y) (c : ℤ) :
    (y : ℂ) * planeIntegrand
        (integrandAllD hD hDneg (n + 1) v f (splitTriangularForm (D.natAbs : ℤ) c))
        (shearY (-((c : ℝ) / D.natAbs)) (s, y)) =
      ((D.natAbs : ℂ) ^ (n + 1) * (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) *
        (Real.exp (-(π * (D.natAbs : ℝ) * v) * s ^ 2) : ℂ) *
        ((y : ℂ) ^ n * ((s : ℂ) + I) ^ (n + 1))) *
      ((fundamentalDiscriminantChar D hD c : ℂ) *
        f (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs))) := by
  have htne : D.natAbs ≠ 0 := (natAbs_pos_of_neg hD hDneg).ne'
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hwim : 0 < ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs).im := by
    rw [coe_sub_div]
    simpa using hy
  have hre : (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs)).re =
      y * s - c / D.natAbs := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs).re = _
    rw [coe_sub_div]
    simp
  have him : (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs)).im = y := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs).im = _
    rw [coe_sub_div]
    simp
  rw [planeIntegrand, toC_shearY_div, integrandAllD, termAllD,
    show (splitTriangularForm (D.natAbs : ℤ) c).a = 0 from rfl,
    show (splitTriangularForm (D.natAbs : ℤ) c).b = (D.natAbs : ℤ) from rfl,
    show (splitTriangularForm (D.natAbs : ℤ) c).c = c from rfl,
    kdD_W_splitTriangularForm hD hDneg c, hre, him, qz_split htne s y hy c,
    sgExp_split htne v s y hy c, ← ofReal_exp, Real.exp_add]
  simp only [shearY]
  push_cast
  rw [div_pow, mul_pow]
  have hypow : (y : ℂ) ^ (2 * (n + 1)) = (y : ℂ) ^ (n + 1) * ((y : ℂ) ^ n * (y : ℂ)) := by
    rw [← pow_succ, ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by ring]
  rw [hypow]
  field_simp

/-- Level one: `f(w − a) = f(w + 1 − a)`. -/
theorem cuspForm_ofComplex_sub {k : ℤ} (f : CuspForm 𝒮ℒ k) {w : ℂ} (hw : 0 < w.im)
    (a : ℝ) :
    f (ofComplex (w - a)) = f ((1 - a) +ᵥ (⟨w, hw⟩ : ℍ)) := by
  have hw' : 0 < (w - a).im := by simpa using hw
  rw [ofComplex_apply_of_im_pos hw', ← SlashInvariantForm.vAdd_apply_of_mem_strictPeriods
    f ⟨w - a, hw'⟩ one_mem_strictPeriods_SL]
  refine congrArg _ (UpperHalfPlane.ext ?_)
  rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd]
  change ((1 : ℝ) : ℂ) + (w - a) = ((1 - a : ℝ) : ℂ) + w
  push_cast
  ring

theorem cuspForm_ofComplex_sub_div_eq_vadd {r : ℕ} [NeZero r] {k : ℤ} (f : CuspForm 𝒮ℒ k)
    {w : ℂ} (hw : 0 < w.im) (c : Fin r) :
    f (ofComplex (w - ((c : ℕ) : ℂ) / r)) =
      f ((((-((c : ℕ) : ZMod r)).val : ℝ) / r) +ᵥ (⟨w, hw⟩ : ℍ)) := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  by_cases hc0 : (c : ℕ) = 0
  · simp only [hc0, Nat.cast_zero, zero_div, sub_zero, neg_zero, ZMod.val_zero,
      ofComplex_apply_of_im_pos hw, zero_vadd]
  · have hval : (-((c : ℕ) : ZMod r)).val = r - (c : ℕ) := by
      have hsub : r - (c : ℕ) < r := Nat.sub_lt (NeZero.pos r) (Nat.pos_of_ne_zero hc0)
      have hcast : (((r - (c : ℕ) : ℕ) : ZMod r)) = -((c : ℕ) : ZMod r) := by
        rw [Nat.cast_sub c.isLt.le, ZMod.natCast_self, zero_sub]
      rw [← hcast, ZMod.val_natCast_of_lt hsub]
    rw [hval, show (w - ((c : ℕ) : ℂ) / r) = w - ((((c : ℕ) : ℝ) / r : ℝ) : ℂ) by
        push_cast; ring,
      cuspForm_ofComplex_sub f hw]
    congr 2
    rw [Nat.cast_sub c.isLt.le, sub_div, div_self hr]

theorem twistOne_chiD_eq_birchOne {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) (τ : ℍ) :
    twistOne (chiD hD) f τ =
      -(((Real.sqrt D.natAbs : ℝ) : ℂ) * I / (D.natAbs : ℂ)) * birchOne (chiD hD) f τ := by
  rw [twistOne_apply (ψ := chiD hD) (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) f τ,
    gaussSum_chiD hD hDneg, chiD_neg_one_of_neg hD hDneg]
  ring

/-- **Birch's identity for every negative fundamental discriminant `D < 0` and level-one `f`**:
`Σ_{c mod |D|} χ_D(c) f(w − c/|D|) = −i√|D| · (f ⊗ χ_D)(w)`. -/
theorem sum_chiD_cuspForm {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ∑ c : Fin D.natAbs, (fundamentalDiscriminantChar D hD (c : ℕ) : ℂ) *
        f (ofComplex (w - ((c : ℕ) : ℂ) / D.natAbs)) =
      -((Real.sqrt D.natAbs : ℝ) : ℂ) * I * twistOne (chiD hD) f ⟨w, hw⟩ := by
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (natAbs_pos_of_neg hD hDneg).ne'
  have hsq : ((Real.sqrt D.natAbs : ℝ) : ℂ) ^ 2 = (D.natAbs : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt htpos.le, ofReal_natCast]
  have hbirch : ∑ c : Fin D.natAbs, (fundamentalDiscriminantChar D hD (c : ℕ) : ℂ) *
      f (ofComplex (w - ((c : ℕ) : ℂ) / D.natAbs)) = -birchOne (chiD hD) f ⟨w, hw⟩ := by
    rw [birchOne, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun (c : Fin D.natAbs) _ ↦ -((c : ℕ) : ZMod D.natAbs))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ _ c₂ _ h ↦ by
        have h' : ((c₁ : ℕ) : ZMod D.natAbs) = ((c₂ : ℕ) : ZMod D.natAbs) := neg_inj.mp h
        have hv := congrArg ZMod.val h'
        rw [ZMod.val_natCast_of_lt c₁.isLt, ZMod.val_natCast_of_lt c₂.isLt] at hv
        exact Fin.ext hv)
      (fun a _ ↦ ⟨⟨(-a).val, ZMod.val_lt (-a)⟩, Finset.mem_univ _, by
        simp only [ZMod.natCast_zmod_val, neg_neg]⟩)
      (fun c _ ↦ ?_)
    rw [cuspForm_ofComplex_sub_div_eq_vadd f hw c]
    have hchi : (fundamentalDiscriminantChar D hD (c : ℕ) : ℂ) =
        -(chiD hD (-((c : ℕ) : ZMod D.natAbs))) := by
      have h1 : (fundamentalDiscriminantChar D hD (c : ℕ) : ℂ) =
          chiD hD ((c : ℕ) : ZMod D.natAbs) := by
        simp [chiD, fundamentalDiscriminantCharCast_apply]
      have h2 : chiD hD (-((c : ℕ) : ZMod D.natAbs)) =
          -chiD hD ((c : ℕ) : ZMod D.natAbs) := by
        rw [neg_eq_neg_one_mul, map_mul, chiD_neg_one_of_neg hD hDneg, neg_one_mul]
      rw [h1, h2, neg_neg]
    rw [hchi, neg_mul]
  rw [hbirch, twistOne_chiD_eq_birchOne hD hDneg f]
  set B := birchOne (chiD hD) f ⟨w, hw⟩
  calc -B = -((D.natAbs : ℂ) / (D.natAbs : ℂ)) * B := by rw [div_self htC, neg_one_mul]
    _ = ((Real.sqrt D.natAbs : ℝ) : ℂ) ^ 2 * I ^ 2 / (D.natAbs : ℂ) * B := by
        rw [hsq, I_sq]; ring
    _ = -((Real.sqrt D.natAbs : ℝ) : ℂ) * I *
        (-(((Real.sqrt D.natAbs : ℝ) : ℂ) * I / (D.natAbs : ℂ)) * B) := by ring

/-- The Gaussian weight times the ray integrand at level `D²`. -/
noncomputable def gaussRayAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs]
    {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) (v : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (-(π * (D.natAbs : ℝ) * v) * p.1 ^ 2) : ℂ) *
    ((p.2 : ℂ) ^ n * ((p.1 : ℂ) + I) ^ (n + 1) * twistFCAllD hD f (p.2 * ((p.1 : ℂ) + I)))

theorem sum_shearAllD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    (v : ℝ) {s y : ℝ} (hy : 0 < y) :
    ∑ c : Fin D.natAbs, (y : ℂ) * planeIntegrand
        (integrandAllD hD hDneg (n + 1) v f (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) (s, y)) =
      ((D.natAbs : ℂ) ^ (n + 1) * (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) *
        (-((Real.sqrt D.natAbs : ℝ) : ℂ) * I)) * gaussRayAllD hD f v (s, y) := by
  have hwim : 0 < ((y : ℂ) * ((s : ℂ) + I)).im := by simpa using hy
  rw [Finset.sum_congr rfl fun (c : Fin D.natAbs) _ ↦
      shear_integrandAllD hD hDneg n f v (s := s) hy ((c : ℕ) : ℤ),
    ← Finset.mul_sum]
  have hsum : ∑ c : Fin D.natAbs, (fundamentalDiscriminantChar D hD (((c : ℕ) : ℤ)) : ℂ) *
      f (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (((c : ℕ) : ℤ) : ℂ) / D.natAbs)) =
      -((Real.sqrt D.natAbs : ℝ) : ℂ) * I * twistFCAllD hD f ((y : ℂ) * ((s : ℂ) + I)) := by
    have h := sum_chiD_cuspForm hD hDneg f hwim
    rw [twistFCAllD, ofComplex_apply_of_im_pos hwim]
    simpa only [Int.cast_natCast] using h
  rw [hsum, gaussRayAllD]
  ring

theorem integral_unfoldAllD_cuspForm {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {v : ℝ} (hv : 0 < v) :
    ∫ z, unfoldAllD hD hDneg (n + 1) v f z =
      ((D.natAbs : ℂ) ^ (n + 1) * (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) *
        (-((Real.sqrt D.natAbs : ℝ) : ℂ) * I)) *
      ((Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ) *
        (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) *
          ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
            (twistOne (chiD hD) f) ((n : ℂ) + 1)))) := by
  have hk : (((2 * n + 2 : ℕ) : ℤ)) = 2 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hk0 : (0 : ℤ) ≤ ((2 * n + 2 : ℕ) : ℤ) := by positivity
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (natAbs_pos_of_neg hD hDneg).ne'
  have hsq0 : ((Real.sqrt D.natAbs : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr htpos).ne'
  set K : ℂ := (D.natAbs : ℂ) ^ (n + 1) * (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) *
    (-((Real.sqrt D.natAbs : ℝ) : ℂ) * I) with hK
  have hK0 : K ≠ 0 := by
    rw [hK]
    have : (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ htC) this)
      (mul_ne_zero (neg_ne_zero.mpr hsq0) I_ne_zero)
  have hP : ∀ c : Fin D.natAbs, IntegrableOn
      (planeIntegrand (integrandAllD hD hDneg (n + 1) v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))) upperPlane := by
    intro c
    have h := (integrable_integrandAllD hD hDneg hk hk0 f hv c).integrableOn (s := univ)
    rw [integrableOn_upperHalfPlane_iff _ MeasurableSet.univ, toC_preimage_univ] at h
    exact h
  have hS : ∀ c : Fin D.natAbs, IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) *
      planeIntegrand (integrandAllD hD hDneg (n + 1) v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) p)) upperPlane :=
    fun c ↦ (integrableOn_shearY_iff _ _).1 (hP c)
  have h1 : ∫ z, unfoldAllD hD hDneg (n + 1) v f z =
      ∑ c : Fin D.natAbs, ∫ p in upperPlane, (p.2 : ℂ) *
        planeIntegrand (integrandAllD hD hDneg (n + 1) v f
          (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
          (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) p) := by
    rw [← setIntegral_univ, setIntegral_upperHalfPlane _ MeasurableSet.univ, toC_preimage_univ]
    have hfun : planeIntegrand (unfoldAllD hD hDneg (n + 1) v f) = fun p ↦
        ∑ c : Fin D.natAbs, planeIntegrand (integrandAllD hD hDneg (n + 1) v f
          (splitTriangularForm (D.natAbs : ℤ) (c : ℕ))) p := by
      funext p
      simp only [planeIntegrand, unfoldAllD, Finset.mul_sum]
    rw [hfun, integral_finsetSum _ fun c _ ↦ hP c]
    exact Finset.sum_congr rfl fun c _ ↦ integral_shearY _ _
  have hsum : IntegrableOn (fun p : ℝ × ℝ ↦ ∑ c : Fin D.natAbs, (p.2 : ℂ) *
      planeIntegrand (integrandAllD hD hDneg (n + 1) v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) p)) upperPlane :=
    integrable_finsetSum _ fun c _ ↦ hS c
  have heq : ∀ p ∈ upperPlane, (∑ c : Fin D.natAbs, (p.2 : ℂ) *
      planeIntegrand (integrandAllD hD hDneg (n + 1) v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) p)) = K * gaussRayAllD hD f v p := by
    rintro ⟨s, y⟩ hp
    exact sum_shearAllD_eq hD hDneg f v hp.2
  have hG : IntegrableOn (gaussRayAllD hD f v) upperPlane := by
    refine IntegrableOn.congr_fun (Integrable.const_mul hsum K⁻¹) (fun p hp ↦ ?_)
      measurableSet_upperPlane
    rw [heq p hp, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
  rw [h1, ← integral_finsetSum _ fun c _ ↦ hS c,
    setIntegral_congr_fun measurableSet_upperPlane heq, integral_const_mul]
  congr 1
  have hμ : (volume : Measure (ℝ × ℝ)).restrict upperPlane =
      (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hG' : Integrable (gaussRayAllD hD f v)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    rw [← hμ]
    exact hG
  have hin : ∀ s : ℝ, ∫ y in Ioi (0 : ℝ), gaussRayAllD hD f v (s, y) =
      (Real.exp (-(π * (D.natAbs : ℝ) * v) * s ^ 2) : ℂ) *
        (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) *
          ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
            (twistOne (chiD hD) f) ((n : ℂ) + 1))) := by
    intro s
    simp only [gaussRayAllD]
    rw [integral_const_mul]
    change _ * rayFD hD f ((s : ℂ) + I) = _
    rw [rayFD_eq hD hDneg f (by simp)]
  rw [show ∫ p in upperPlane, gaussRayAllD hD f v p =
      ∫ p, gaussRayAllD hD f v p ∂((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) by
        rw [← hμ],
    integral_prod _ hG']
  simp_rw [hin]
  rw [integral_mul_const, integral_complex_ofReal, integral_gaussian]

theorem sqrt_mul_integral_unfoldAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {v : ℝ} (hv : 0 < v) :
    (Real.sqrt v : ℂ) * ∫ z, unfoldAllD hD hDneg (n + 1) v f z =
      (-I) * I ^ (n + 1) * ((D.natAbs : ℂ) / 2) ^ (n + 1) * (n.factorial : ℂ) /
        (π : ℂ) ^ (n + 1) *
        ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((n : ℂ) + 1) *
        Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) := by
  rw [integral_unfoldAllD_cuspForm hD hDneg f hv]
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_neg hD hDneg
  have hsqpos : (0 : ℝ) < Real.sqrt D.natAbs := Real.sqrt_pos.mpr htpos
  have hsq : Real.sqrt v * Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) =
      1 / Real.sqrt D.natAbs := by
    rw [← Real.sqrt_mul hv.le,
      show v * (π / (π * (D.natAbs : ℝ) * v)) = (1 / Real.sqrt D.natAbs) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt htpos.le]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        field_simp,
      Real.sqrt_sq (by positivity)]
  have hsqC : (Real.sqrt v : ℂ) * (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ) =
      1 / ((Real.sqrt D.natAbs : ℝ) : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) hsq
    push_cast at h
    exact h
  have hsqC0 : ((Real.sqrt D.natAbs : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsqpos.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set E : ℂ := (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ)
  set L : ℂ := ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
    (twistOne (chiD hD) f) ((n : ℂ) + 1)
  have hcancel : (Real.sqrt v : ℂ) * (-((Real.sqrt D.natAbs : ℝ) : ℂ) * I) *
      (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ) = -I := by
    calc (Real.sqrt v : ℂ) * (-((Real.sqrt D.natAbs : ℝ) : ℂ) * I) *
          (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ)
        = -(((Real.sqrt D.natAbs : ℝ) : ℂ) *
            ((Real.sqrt v : ℂ) * (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ)) * I) := by
          ring
      _ = -(((Real.sqrt D.natAbs : ℝ) : ℂ) * (1 / ((Real.sqrt D.natAbs : ℝ) : ℂ)) * I) := by
          rw [hsqC]
      _ = -I := by field_simp
  calc (Real.sqrt v : ℂ) * (((D.natAbs : ℂ) ^ (n + 1) * E *
        (-((Real.sqrt D.natAbs : ℝ) : ℂ) * I)) *
        ((Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ) *
          (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) * L))))
      = ((Real.sqrt v : ℂ) * (-((Real.sqrt D.natAbs : ℝ) : ℂ) * I) *
          (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ)) *
          (I ^ (n + 1) * ((D.natAbs : ℂ) ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1))) *
            L * E) := by ring
    _ = (-I) * (I ^ (n + 1) *
          ((D.natAbs : ℂ) ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1))) * L * E) := by
        rw [hcancel]
    _ = (-I) * I ^ (n + 1) * ((D.natAbs : ℂ) / 2) ^ (n + 1) * (n.factorial : ℂ) /
          (π : ℂ) ^ (n + 1) * L * E := by
        rw [div_pow, mul_pow]
        field_simp

/-- **Stage (d) for every negative fundamental discriminant `D < 0` and every level-one cusp form
`f ∈ S_{2n+2}(SL₂(ℤ))`**:
`∫₀¹ (Φ*_D f)_{μ_D}(u + iv) e(−|D|u/4) du =
  (−i) i^{n+1} (|D|/2)^{n+1} (n!/π^{n+1}) L(f ⊗ χ_D, n + 1) e^{−π|D|v/2}`. -/
theorem adjFourierAllD_cuspForm {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1, (kdD D hD hDneg).adjMu (n + 1) (muD D) f (ptUV u hv) *
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * u / 4))) =
      (-I) * I ^ (n + 1) * ((D.natAbs : ℂ) / 2) ^ (n + 1) * (n.factorial : ℂ) /
        (π : ℂ) ^ (n + 1) *
        ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((n : ℂ) + 1) *
        Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) := by
  rw [adjFourierAllD_eq hD hDneg (lam := n + 1) (by positivity) f hv,
    integral_fdo_discrim_sq_eq hD hDneg (lam := n + 1) (by push_cast; ring) (by positivity) f hv,
    sqrt_mul_integral_unfoldAllD hD hDneg f hv]

/-- **Stage (d) specialized to `n = 8`, `f = ΔE₆`**: for every negative fundamental discriminant
`D < 0` and every `v > 0`,
`∫₀¹ (Φ*_D ΔE₆)_{μ_D}(u + iv) e(−|D|u/4) du =
  (|D|/2)⁹ · 8!/π⁹ · L(ΔE₆ ⊗ χ_D, 9) · e^{−π|D|v/2}`. -/
theorem adjFourierAllD_deltaE6 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    [NeZero D.natAbs] {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1, (kdD D hD hDneg).adjMu 9 (muD D) deltaE6 (ptUV u hv) *
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * u / 4))) =
      ((D.natAbs : ℂ) / 2) ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
        ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 *
        Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) := by
  have h := adjFourierAllD_cuspForm hD hDneg (n := 8) deltaE6 hv
  have hI9 : (-I) * I ^ (8 + 1) = (1 : ℂ) := by
    rw [show (8 + 1 : ℕ) = 2 * 4 + 1 by norm_num, pow_succ, pow_mul, I_sq]
    norm_num
  rw [hI9, one_mul, show ((8 : ℕ) : ℂ) + 1 = 9 by norm_num] at h
  exact h

end TauTrack.ShimuraKohnen
