module

public import TauTrack.ShimuraKohnen.LiftAdjoint

/-!
# Stage (d1) of Kohnen–Zagier at `D = −4`: the `u`-integral of the adjoint

Round 12, item 1 (d1). For `f ∈ S_k(SL₂(ℤ))`, `k ≥ 0`, and `v > 0`, the first Fourier
coefficient of the component `(Φ*f)₀ = adjMu λ 0 f` (`LiftAdjoint`) at height `v`:

**`adjFourier_eq`**: `∫₀¹ (Φ*f)₀(u + iv) e(−u) du =
√v ∫_{𝒟ᵒ} (Σ_{Δ(Q) = 16} termD λ v Q z) f(z) y^{2λ} dμ(z)`,
with `termD λ v Q z = W₀(Q) Q_z^λ e^{−π(v/4)(Δ + 2 Q_z²)/2}` (`termD`).

Fubini on `[0, 1) × 𝒟ᵒ` with the majorant `kerCv` (**`norm_twKer_le_kerCv`**: the kernel bound
of `LiftAdjoint.norm_twKer_le_kerC` for `Im τ/4 ≥ v₀`, any `v₀ > 0`; `kerCv_mul_norm_le` against
`|f| y^{2λ}`), then the orthogonality of `e(nu/4)` on `[0, 1)` (**`integral_kerTerm_u`**: only
`Δ(Q) = 16` survives; `discrim_mod_sixteen`: `W₀(Q) ≠ 0` forces `16 ∣ Δ`). Also `ptUV`
(`u + iv ∈ ℍ`) and `Countable BQF`.

No named inputs. No novelty is claimed.

**Links reached.** The kernel majorant of `KernelConvergence`/`TwistPoisson`, already uniform on
`𝒟` in round 11, also carries the Fourier coefficients of `Φ*f`: the Fourier–Jacobi side of the
Shintani–Kohnen adjoint (Kohnen–Zagier §II) at the coefficient `D = 4`.

Sources: Kohnen–Zagier, *Invent. Math.* 64 (1981), §II; Zagier, *Invent. Math.* 30 (1975)
`[memory]`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## The kernel constant at any height -/

section KernelV

/-- The kernel constant on `Im τ ≥ 4v₀`, `|Re z| ≤ ½`, `Im z ≥ ½` (`kerC = kerCv (1/8)`). -/
noncomputable def kerCv (v₀ : ℝ) (lam : ℕ) (y : ℝ) : ℝ :=
  lam.factorial * (Real.exp (4 / (π * v₀)) * (3 + 8 * (14 + 5 * y ^ 2) / (π * v₀)) ^ 3)

theorem norm_twKer_le_kerCv (lam : ℕ) (μ : ℤ) {v₀ : ℝ} (hv₀ : 0 < v₀) {τ : ℂ} {z : ℍ}
    (hτ : v₀ ≤ (τ / 4).im) (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) :
    ‖twKer lam μ τ z‖ ≤ kerCv v₀ lam z.im := by
  set M := 14 + 5 * z.im ^ 2 with hMdef
  have hM : 0 < M := by positivity
  have h := norm_twKer_le (v₀ := v₀) (y₀ := 1 / 2) (M := M) (τ := τ) (z := z) hv₀
    (by norm_num) hM hτ hy (majK_le hx hy) lam μ
  refine h.trans ?_
  unfold kerCv
  have hδ : 0 < π * v₀ / (4 * M) := by positivity
  have hg := tsum_gauss3_le hδ
  have e1 : 1 / (π * v₀ * (1 / 2) ^ 2) = 4 / (π * v₀) := by field_simp; norm_num
  have e2 : 2 / (π * v₀ / (4 * M)) = 8 * M / (π * v₀) := by field_simp; ring
  rw [e1]
  rw [e2] at hg
  gcongr

theorem kerCv_le (lam : ℕ) {v₀ : ℝ} (hv₀ : 0 < v₀) {y : ℝ} (hy : 1 / 2 ≤ y) :
    kerCv v₀ lam y ≤
      lam.factorial * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * y ^ 6 := by
  have hy2 : 1 / 4 ≤ y ^ 2 := by nlinarith
  have hp : 0 < π * v₀ := by positivity
  have hb : 3 + 8 * (14 + 5 * y ^ 2) / (π * v₀) ≤ (12 + 488 / (π * v₀)) * y ^ 2 := by
    have h1 : 8 * (14 + 5 * y ^ 2) / (π * v₀) ≤ 488 / (π * v₀) * y ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
      nlinarith
    nlinarith
  have h0 : 0 ≤ 3 + 8 * (14 + 5 * y ^ 2) / (π * v₀) := by positivity
  have hc := pow_le_pow_left₀ h0 hb 3
  unfold kerCv
  rw [show lam.factorial * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * y ^ 6 =
    lam.factorial * (Real.exp (4 / (π * v₀)) * ((12 + 488 / (π * v₀)) * y ^ 2) ^ 3) by ring]
  gcongr

theorem kerCv_mul_norm_le {k : ℤ} (f : CuspForm 𝒮ℒ k) (lam : ℕ) {v₀ : ℝ} (hv₀ : 0 < v₀)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-(2 * π * z.im))) {z : ℍ}
    (hy : 1 / 2 ≤ z.im) :
    kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam) ≤
      lam.factorial * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * C *
        ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6)) := by
  have hy0 := z.im_pos
  have hK := kerCv_le lam hv₀ hy
  have hf := hC z hy
  have hK0 : 0 ≤ kerCv v₀ lam z.im := by unfold kerCv; positivity
  have hE := pow_mul_exp_neg_le (2 * lam + 6) (ε := 2 * π) (x := z.im) (by positivity) hy0.le
  set K₀ := (lam.factorial : ℝ) * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3
  have hK₀ : 0 ≤ K₀ := by positivity
  calc kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam)
      ≤ (K₀ * z.im ^ 6) * (C * Real.exp (-(2 * π * z.im))) * z.im ^ (2 * lam) := by
        gcongr
    _ = K₀ * C * (z.im ^ (2 * lam + 6) * Real.exp (-(2 * π * z.im))) := by ring
    _ ≤ K₀ * C * ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6)) := by gcongr

end KernelV

/-! ## Stage (d1): the `u`-integral keeps the forms of discriminant `16` -/

instance : Countable BQF := (TauCeti.BinaryQuadraticForm.equivProd (R := ℤ)).injective.countable

section Fourier

/-- `τ = u + iv ∈ ℍ`. -/
def ptUV (u : ℝ) {v : ℝ} (hv : 0 < v) : ℍ := ⟨(u : ℂ) + v * I, by simpa using hv⟩

theorem coe_ptUV (u : ℝ) {v : ℝ} (hv : 0 < v) : ((ptUV u hv : ℍ) : ℂ) = u + v * I := rfl

theorem ptUV_div_re (u : ℝ) {v : ℝ} (hv : 0 < v) : (((ptUV u hv : ℍ) : ℂ) / 4).re = u / 4 := by
  rw [coe_ptUV, Complex.div_ofNat_re]; simp

theorem ptUV_div_im (u : ℝ) {v : ℝ} (hv : 0 < v) : (((ptUV u hv : ℍ) : ℂ) / 4).im = v / 4 := by
  rw [coe_ptUV, Complex.div_ofNat_im]; simp

theorem coe_ptUV_im (u : ℝ) {v : ℝ} (hv : 0 < v) : ((ptUV u hv : ℍ) : ℂ).im = v := by
  rw [coe_ptUV]; simp

theorem ptUV_im (u : ℝ) {v : ℝ} (hv : 0 < v) : (ptUV u hv).im = v := coe_ptUV_im u hv

theorem continuous_ptUV {v : ℝ} (hv : 0 < v) : Continuous fun u : ℝ ↦ ptUV u hv :=
  continuous_induced_rng.2 (by
    change Continuous fun u : ℝ ↦ (u : ℂ) + v * I
    fun_prop)

/-- The term of the `e(τ)`-coefficient of `(Φ*f)₀`: `W₀(Q) q_z(Q)^λ e^{−πv(Δ + 2Q_z²)/8}`,
the `u = 0` value of the kernel term at height `v`. -/
noncomputable def termD (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) : ℂ :=
  (wM4 0 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp 0 (v / 4) z.re z.im 0 Q.a Q.b Q.c))

/-- `W₀(Q) ≠ 0` forces `16 ∣ Δ(Q)`. -/
theorem discrim_mod_sixteen {a b c : ℤ} (h : wM4 0 a b c ≠ 0) :
    ∃ m : ℤ, b ^ 2 - 4 * a * c = 16 * m := by
  unfold wM4 at h
  by_cases h1 : b % 2 = 0 ∧ (a * c - (b / 2) ^ 2) % 4 = 0
  · obtain ⟨hb, hac⟩ := h1
    obtain ⟨t, ht⟩ : ∃ t, a * c - (b / 2) ^ 2 = 4 * t := ⟨(a * c - (b / 2) ^ 2) / 4, by omega⟩
    have hb2 : b = 2 * (b / 2) := by omega
    refine ⟨-t, ?_⟩
    rw [hb2]
    nlinarith [ht]
  · rw [ite_eq_right h1] at h
    exact absurd rfl h

theorem sgExp_u (u v x y : ℝ) (a b c : ℤ) :
    sgExp (u / 4) v x y 0 a b c =
      sgExp 0 v x y 0 a b c + 2 * π * I * u * (((b : ℂ) ^ 2 - 4 * a * c) / 16) := by
  unfold sgExp
  push_cast
  ring

/-- **The `u`-integral of one kernel term** against `e(−u)`: the term survives only at
discriminant `16` (orthogonality, `S62.integral_Ico_exp_int`). -/
theorem integral_kerTerm_u (lam : ℕ) {v : ℝ} (hv : 0 < v) (z : ℍ) (Q : BQF) :
    ∫ u in Set.Ico (0 : ℝ) 1, (wM4 0 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / 4).re (((ptUV u hv : ℍ) : ℂ) / 4).im z.re z.im 0
        Q.a Q.b Q.c)) * cexp (-(2 * π * I * u)) =
      if Q.discrim = 16 then termD lam v Q z else 0 := by
  simp only [ptUV_div_re, ptUV_div_im]
  by_cases hW : wM4 0 Q.a Q.b Q.c = 0
  · simp [hW, termD]
  obtain ⟨m, hm⟩ := discrim_mod_sixteen hW
  have hmc : ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) = 16 * m := by exact_mod_cast hm
  have hpt : ∀ u : ℝ, (wM4 0 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (u / 4) (v / 4) z.re z.im 0 Q.a Q.b Q.c)) * cexp (-(2 * π * I * u)) =
      termD lam v Q z * cexp (2 * π * I * ((m - 1 : ℤ) : ℂ) * u) := by
    intro u
    rw [sgExp_u, termD, Complex.exp_add]
    have e : cexp (2 * π * I * u * (((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / 16)) *
        cexp (-(2 * π * I * u)) = cexp (2 * π * I * ((m - 1 : ℤ) : ℂ) * u) := by
      rw [← Complex.exp_add, hmc]
      congr 1
      push_cast
      ring
    rw [← e]
    ring
  simp only [hpt]
  rw [integral_const_mul, TauTrack.Siegel.integral_Ico_exp_int]
  have hd : Q.discrim = 16 ↔ m - 1 = 0 := by
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    constructor <;> intro h <;> nlinarith [h, hm]
  by_cases h16 : Q.discrim = 16
  · rw [ite_eq_left h16, ite_eq_left (hd.mp h16), mul_one]
  · rw [ite_eq_right h16, ite_eq_right (fun h ↦ h16 (hd.mpr h)), mul_zero]

variable {lam : ℕ}

/-- **Stage (d1), the `u`-integral**: for `v > 0`,
`∫₀¹ (Φ*f)₀(u + iv) e(−u) du = √v ∫_{𝒟ᵒ} (Σ_{Δ(Q) = 16} termD(Q, z)) f(z) y^{2λ} dμ(z)`.
Fubini on `[0, 1) × 𝒟ᵒ` (the kernel bound `norm_twKer_le_kerCv` at height `v/4` and the decay of
`f`), the series `twKer_eq_tsum` integrated termwise in `u` (majorant `norm_qz_pow_mul_le`), and
`integral_kerTerm_u`. -/
theorem adjFourier_eq {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) {v : ℝ} (hv : 0 < v) :
    ∫ u in Set.Ico (0 : ℝ) 1, adjMu lam 0 f (ptUV u hv) * cexp (-(2 * π * I * u)) =
      (Real.sqrt v : ℂ) * ∫ z in ModularGroup.fdo,
        (∑' Q : BQF, if Q.discrim = 16 then termD lam v Q z else 0) * f z *
          ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hmeas := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk f
  have hv4 : 0 < v / 4 := by positivity
  have hτ4 : ∀ u : ℝ, v / 4 ≤ (((ptUV u hv : ℍ) : ℂ) / 4).im := fun u ↦ by rw [ptUV_div_im]
  have hnE : ∀ u : ℝ, ‖cexp (-(2 * π * I * u))‖ = 1 := fun u ↦ by
    rw [Complex.norm_exp]; simp
  set F : ℝ → ℍ → ℂ := fun u z ↦ twKerV lam 0 (ptUV u hv) z * f z *
    ((z.im ^ (2 * lam) : ℝ) : ℂ) * cexp (-(2 * π * I * u)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hK : Continuous fun p : ℝ × ℍ ↦ twKerV lam 0 (ptUV p.1 hv) p.2 := by
      have := (continuous_twKerV_prod lam 0).comp
        (((continuous_ptUV hv).comp continuous_fst).prodMk (continuous_snd (X := ℝ) (Y := ℍ)))
      exact this
    have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
    have he : Continuous fun u : ℝ ↦ cexp (-(2 * π * I * u)) := by fun_prop
    exact ((hK.mul ((continuous_cuspForm f).comp continuous_snd)).mul
      (hw.comp continuous_snd)).mul (he.comp continuous_fst)
  set K₁ := (lam.factorial : ℝ) * Real.exp (4 / (π * (v / 4))) *
    (12 + 488 / (π * (v / 4))) ^ 3 * Cf * ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))
  have hFb : ∀ u : ℝ, ∀ z ∈ ModularGroup.fdo, ‖F u z‖ ≤ Real.sqrt v * K₁ := by
    intro u z hz
    obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
    have hK := norm_twKer_le_kerCv lam 0 hv4 (hτ4 u) hx hy
    have hb := kerCv_mul_norm_le f lam hv4 hCf0 hCf hy
    have hy0 := z.im_pos
    simp only [hF]
    rw [norm_mul, norm_mul, norm_mul, hnE, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    unfold twKerV
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), coe_ptUV_im]
    have hs := Real.sqrt_nonneg v
    calc Real.sqrt v * ‖twKer lam 0 (↑(ptUV u hv)) z‖ * ‖f z‖ * z.im ^ (2 * lam)
        ≤ Real.sqrt v * kerCv (v / 4) lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
      _ = Real.sqrt v * (kerCv (v / 4) lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
      _ ≤ Real.sqrt v * K₁ := by gcongr
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict ModularGroup.fdo)) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable (Real.sqrt v * K₁) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod hmeas)] with p hp
    exact hFb p.1 p.2 hp.2
  have hL : ∀ u : ℝ, adjMu lam 0 f (ptUV u hv) * cexp (-(2 * π * I * u)) =
      ∫ z in ModularGroup.fdo, F u z := fun u ↦ (integral_mul_const _ _).symm
  simp only [hL]
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  -- the `u`-integral at fixed `z`
  set T : BQF → ℝ → ℂ := fun Q u ↦ (wM4 0 Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / 4).re (((ptUV u hv : ℍ) : ℂ) / 4).im z.re z.im 0
      Q.a Q.b Q.c)) * cexp (-(2 * π * I * u)) with hT
  have hFT : ∀ u, F u z = ((Real.sqrt v : ℂ) * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))) *
      ∑' Q : BQF, T Q u := by
    intro u
    simp only [hF, hT]
    rw [tsum_mul_right, ← twKer_eq_tsum (ptUV u hv).im_pos z lam 0]
    unfold twKerV
    rw [coe_ptUV_im]
    ring
  set M := 14 + 5 * z.im ^ 2
  have hMK : majK z ≤ M := majK_le hx hy
  have hδ : 0 < π * (v / 4) / (4 * M) := by positivity
  set maj : BQF → ℝ := fun Q ↦ (lam.factorial : ℝ) *
    (Real.exp ((0 + 1) ^ 2 / (π * (v / 4) * (1 / 2) ^ 2)) *
      Real.exp (-(π * (v / 4) / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)))
    with hmaj
  have hmajs : Summable maj := ((summable_gauss3 hδ).mul_left _).mul_left _
  have hTb : ∀ Q u, ‖T Q u‖ ≤ maj Q := by
    intro Q u
    simp only [hT]
    rw [norm_mul, hnE, mul_one, norm_mul]
    have hW : ‖(wM4 0 Q.a Q.b Q.c : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_wM4_le 0 Q.a Q.b Q.c
    have hb := norm_qz_pow_mul_le (τ := ((ptUV u hv : ℍ) : ℂ) / 4) (z := z) (w := 0) (S := 0)
      hv4 (by norm_num : (0 : ℝ) < 1 / 2) ⟨hτ4 u, hy, hMK, by simp⟩ lam Q
    exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have hTc : ∀ Q, Continuous (T Q) := by
    intro Q
    have h1 := (continuous_kerTerm lam 0 Q).comp
      ((continuous_ptUV hv).prodMk (continuous_const (y := z)))
    have he : Continuous fun u : ℝ ↦ cexp (-(2 * π * I * u)) := by fun_prop
    exact h1.mul he
  have hTi : ∀ Q, Integrable (T Q) (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun Q ↦
    ((hTc Q).integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self
  have hTs : Summable fun Q ↦ ∫ u in Set.Ico (0 : ℝ) 1, ‖T Q u‖ := by
    refine Summable.of_nonneg_of_le (fun Q ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun Q ↦ ?_) hmajs
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (0 : ℝ) 1)
      (f := fun u ↦ ‖T Q u‖) (C := maj Q) (by simp) fun u _ ↦ by
        rw [norm_norm]; exact hTb Q u
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
    simpa using h
  simp only [hFT]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hTi hTs]
  simp only [hT, integral_kerTerm_u]
  ring

end Fourier

end TauTrack.ShimuraKohnen
