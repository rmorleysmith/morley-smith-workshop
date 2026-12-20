module

public import TauTrack.ShimuraKohnen.PoincareSeedN

/-!
# Round 15, phase A: `⟨P_N, Y⟩ = κ_N c̄_Y(N)` and `P_N = β_N h`

Throughout `N = 4n − r² ≥ 3` and `μ ≡ r (mod 2)`; `Y_μ` is `compY r Y₀ Y₁`.

**The unfolded function.** `uFN Y n r = (v^{19/2}/2) e(Nτ/4) Ȳ_μ`; `eN_mul_conj_add_one`
(`T`-invariance: `e(N/4) = e(−r²/4)` matches the `T`-law of `Y_μ`), `hasSum_uFN` (the pair sum
is `W = (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁)`, `PoincareSeedN.hasSum_pjN_components`), `tsum_uFN`,
`exists_norm_uFN_le` (`|F| ≤ K v² e^{−πv}`, using `N ≥ 3`), **`integral_strip_uFN_eq_fdo`**.

**The strip integral.** If `∫₀¹ Y_μ(x + iy) e(−Nx/4) dx = c e^{−πNy/2}`, then
`∫_{strip} F = c̄ κ_N/2` and **`integral_fdo_uWN`**:
`∫_{𝒟ᵒ} (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁) dμ = κ_N c̄`, `κ_N = Γ(17/2)/(πN)^{17/2}` (`kappaN`;
`kappaN_four`: `κ₄ = κ` of round 14). `integral_qser_fourier` and `integral_compY_fourier` give
`c = c_H(N)` for a plus cusp form `H`.

**`β_N`.** `plusInner_pjPlusN`: `⟨P_N, H⟩ = 2·4^{−19/2} κ_N c̄_H(N)`; **`pjPlusN_eq_smul`**:
`P_N = β_N h` with `β_N ⟨h, h⟩ = 2·4^{−19/2} κ_N c̄_h(N)`; `pjPlusN_beta_eq_zero_iff`:
`β_N = 0 ⟺ c_h(N) = 0`.

No named inputs. No novelty is claimed.

**Links reached.** Petersson's coefficient formula `⟨P_N, g⟩ ∝ Γ(k − 1)(πN)^{1−k} c̄_g(N)` in
weight `k = 19/2` on Kohnen's plus space, for every discriminant `N ≥ 3`; round 14's
`plusInner_pjPlus` is `N = 4`.

Sources: Petersson (1932) `[memory]`; Kohnen, *Math. Ann.* 271 (1985), §§1–2 `[memory]`;
Eichler–Zagier (1985), Thm. 2.3 `[memory]`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Interval MatrixGroups UpperHalfPlane

namespace TauTrack.ShimuraKohnen

open TauTrack.RankinSelberg (Pairs pairLift strip GammaInf cosetOfPair measurableSet_strip pt
  im_pt coe_pt)
open TauTrack.Siegel (jmob jden JLaw QSummable qser hasSum_qser)
open TauTrack.Siegel.PlusSpace

/-! ## `T`-invariance -/

theorem norm_eN (N : ℤ) (τ : ℂ) : ‖eN N τ‖ = Real.exp (-(π * N * τ.im / 2)) := by
  rw [eN, Complex.norm_exp]
  congr 1
  have e : 2 * π * I * ((N : ℂ) * τ / 4) = ((π * N / 2 : ℝ) : ℂ) * I * τ := by
    push_cast
    ring
  rw [e]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- **`e(Nτ/4) Ȳ_μ(τ)` has period `1`**: `e(N/4) = e(−r²/4)` is `1` for `r` even and `−i` for
`r` odd, against `Y₀(τ + 1) = Y₀(τ)`, `Y₁(τ + 1) = −iY₁(τ)`. -/
theorem eN_mul_conj_add_one {Y0 Y1 : ℂ → ℂ} (h : PlusLaws Y0 Y1) (n r : ℤ) (τ : ℂ) :
    eN (4 * n - r ^ 2) (τ + 1) * conj (compY r Y0 Y1 (τ + 1)) =
      eN (4 * n - r ^ 2) τ * conj (compY r Y0 Y1 τ) := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have he : Even (k + k) := ⟨k, rfl⟩
    have hc : ∀ τ, compY (k + k) Y0 Y1 τ = Y0 τ := fun τ ↦ by simp only [compY, he, ↓reduceIte]
    have hE : eN (4 * n - (k + k) ^ 2) (τ + 1) = eN (4 * n - (k + k) ^ 2) τ := by
      unfold eN
      have e : 2 * π * I * (((4 * n - (k + k) ^ 2 : ℤ) : ℂ) * (τ + 1) / 4) =
          2 * π * I * (((4 * n - (k + k) ^ 2 : ℤ) : ℂ) * τ / 4) +
            ((n - k ^ 2 : ℤ) : ℂ) * (2 * π * I) := by
        push_cast
        ring
      rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hc, hc, h.T0, hE]
  · have hne : ¬Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    have hc : ∀ τ, compY (2 * k + 1) Y0 Y1 τ = Y1 τ := fun τ ↦ by
      simp only [compY, hne, ↓reduceIte]
    set A := cexp (2 * π * I * (((4 * n - (2 * k + 1) ^ 2 : ℤ) : ℂ) * τ / 4))
    have hE : eN (4 * n - (2 * k + 1) ^ 2) (τ + 1) = A * -I := by
      unfold eN
      have e : 2 * π * I * (((4 * n - (2 * k + 1) ^ 2 : ℤ) : ℂ) * (τ + 1) / 4) =
          2 * π * I * (((4 * n - (2 * k + 1) ^ 2 : ℤ) : ℂ) * τ / 4) +
            ((n - k ^ 2 - k : ℤ) : ℂ) * (2 * π * I) + -π / 2 * I := by
        push_cast
        ring
      rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_neg_pi_div_two_mul_I]
    have hE0 : eN (4 * n - (2 * k + 1) ^ 2) τ = A := rfl
    rw [hc, hc, h.T1, map_mul, map_neg, Complex.conj_I, hE, hE0]
    linear_combination (-(A * conj (Y1 τ))) * I_sq

/-! ## The unfolded function for `P_{(n,r)}` -/

section Unfold

variable (Y : PlusPair) (n r : ℤ)

/-- `F(τ) = (v^{19/2}/2) e(Nτ/4) \overline{Y_μ(τ)}`. -/
noncomputable def uFN (τ : ℍ) : ℂ :=
  (wv τ.im : ℂ) * (eN (4 * n - r ^ 2) τ * conj (compY r Y.Y0 Y.Y1 τ))

/-- `W(τ) = (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁)(τ)`, `P = P_{(n,r)}`. -/
noncomputable def uWN (hN : 3 ≤ 4 * n - r ^ 2) (τ : ℍ) : ℂ :=
  (wv τ.im : ℂ) * ((pjPlusN n r hN).hMu0 τ * conj (Y.Y0 τ) +
    (pjPlusN n r hN).hMu1 τ * conj (Y.Y1 τ))

theorem uFN_vadd (m : ℤ) (z : ℍ) : uFN Y n r ((m : ℝ) +ᵥ z) = uFN Y n r z := by
  have hc : (((m : ℝ) +ᵥ z : ℍ) : ℂ) = z + m := by
    rw [UpperHalfPlane.coe_vadd]; push_cast; ring
  have him : ((m : ℝ) +ᵥ z : ℍ).im = z.im := by
    rw [← UpperHalfPlane.coe_im, hc]; simp
  have hP : Function.Periodic
      (fun τ : ℂ ↦ eN (4 * n - r ^ 2) τ * conj (compY r Y.Y0 Y.Y1 τ)) 1 :=
    fun τ ↦ eN_mul_conj_add_one Y.laws n r τ
  have h := hP.int_mul m (z : ℂ)
  simp only [mul_one] at h
  unfold uFN
  rw [him, hc, h]

/-- **The pair sum of `F` is `W`.** -/
theorem hasSum_uFN (hN : 3 ≤ 4 * n - r ^ 2) (z : ℍ) :
    HasSum (fun v : Pairs ↦ uFN Y n r (pairLift v • z)) (uWN Y n r hN z) := by
  have h := hasSum_pjN_components Y.laws.jLaw (psiY_elliptic Y.Y0 Y.Y1)
    (fun _ hτ ↦ continuous_psiY Y.Y0 Y.Y1 hτ) n r hN z.im_pos
  convert h using 2 with v
  · unfold uFN
    rw [← UpperHalfPlane.coe_im, coe_smul_eq_jmob]
  · rfl

/-- **Over the cosets of `Γ∞`**: `Σ_{q} F(q⁻¹z) = W(z)/2`. -/
theorem tsum_uFN (hN : 3 ≤ 4 * n - r ^ 2) (z : ℍ) :
    ∑' q : PSL(2, ℤ) ⧸ GammaInf, uFN Y n r ((q.out : PSL(2, ℤ))⁻¹ • z) = uWN Y n r hN z / 2 := by
  have h := hasSum_uFN Y n r hN z
  have hs : Summable fun v : Pairs ↦ uFN Y n r (((cosetOfPair v).out : PSL(2, ℤ))⁻¹ • z) := by
    simp only [out_inv_smul_cosetOfPair (uFN_vadd Y n r)]
    exact h.summable
  have e := tsum_cosetOfPair_complex (fun q ↦ uFN Y n r ((q.out : PSL(2, ℤ))⁻¹ • z)) hs
  simp only [out_inv_smul_cosetOfPair (uFN_vadd Y n r)] at e
  rw [h.tsum_eq] at e
  rw [e]
  ring

variable {Y n r}

theorem continuous_uFN (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) :
    Continuous (uFN Y n r) := by
  have hi := UpperHalfPlane.continuous_im
  have hcoe := UpperHalfPlane.continuous_coe
  have hw : Continuous fun τ : ℍ ↦ wv τ.im := by
    unfold wv
    exact (hi.pow 10).div (continuous_const.mul (Real.continuous_sqrt.comp hi)) fun τ ↦
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr τ.im_pos).ne'
  unfold uFN eN
  fun_prop

/-- **`F` is dominated by `K v² e^{−πv}`** for `N ≥ 3`. -/
theorem exists_norm_uFN_le (hN : 3 ≤ 4 * n - r ^ 2) : ∃ K, 0 ≤ K ∧ ∀ τ : ℍ,
    ‖uFN Y n r τ‖ ≤ K * (τ.im ^ 2 * Real.exp (-(π * τ.im))) := by
  obtain ⟨P, hP⟩ := Y.bdd
  have hP0 : 0 ≤ P := (nY_nonneg _ _ UpperHalfPlane.I).trans (hP _)
  set B : ℝ := 1 + (6 : ℕ).factorial / π ^ 6 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨Real.sqrt (P * B / 4), Real.sqrt_nonneg _, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set s := v ^ ((19 : ℝ) / 2) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hv.le _
  have hp := hP τ
  unfold nY at hp
  set Nm := ‖compY r Y.Y0 Y.Y1 τ‖ with hNm
  have h2 : Nm ^ 2 * s ≤ P := by
    have h0 : 0 ≤ ‖Y.Y0 τ‖ ^ 2 * s := by positivity
    have h1 : 0 ≤ ‖Y.Y1 τ‖ ^ 2 * s := by positivity
    rw [hNm]
    unfold compY
    split_ifs <;> nlinarith
  set E := Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * v / 2)) with hEdef
  set e := Real.exp (-(π * v)) with hedef
  have hnorm : ‖uFN Y n r τ‖ = s / 2 * E * Nm := by
    unfold uFN
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wv_nonneg _), wv_eq hv,
      Complex.norm_conj, norm_eN, UpperHalfPlane.coe_im]
    rw [hs, hEdef, hNm, hvdef]
    ring
  have hsplit : s = v ^ 4 * v ^ ((11 : ℝ) / 2) := by
    rw [hs, show (19 : ℝ) / 2 = ((4 : ℕ) : ℝ) + 11 / 2 by norm_num, Real.rpow_add hv,
      Real.rpow_natCast]
  have hN' : (3 : ℝ) ≤ ((4 * n - r ^ 2 : ℤ) : ℝ) := by exact_mod_cast hN
  have hE2 : E ^ 2 ≤ e * e ^ 2 := by
    have h1 : E ^ 2 = Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * v)) := by
      rw [hEdef, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h2 : e * e ^ 2 = Real.exp (-(3 * π * v)) := by
      rw [hedef, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2, Real.exp_le_exp]
    have hpv : 0 < π * v := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hN' hpv.le]
  have h6 : v ^ 6 * e ≤ (6 : ℕ).factorial / π ^ 6 :=
    pow_mul_exp_neg_le 6 Real.pi_pos hv.le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hcore : (1 + v ^ 6) * e ≤ B := by rw [add_mul, one_mul]; linarith
  have hr := rpow_eleven_half_le hv
  have hsE : s * E ^ 2 ≤ v ^ 4 * B * e ^ 2 := by
    rw [hsplit]
    calc v ^ 4 * v ^ ((11 : ℝ) / 2) * E ^ 2
        ≤ v ^ 4 * (1 + v ^ 6) * (e * e ^ 2) := by gcongr
      _ = v ^ 4 * ((1 + v ^ 6) * e) * e ^ 2 := by ring
      _ ≤ v ^ 4 * B * e ^ 2 := by gcongr
  have hsq : ‖uFN Y n r τ‖ ^ 2 ≤ (Real.sqrt (P * B / 4) * (v ^ 2 * e)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm]
    have hsE0 : 0 ≤ s * E ^ 2 := by positivity
    calc (s / 2 * E * Nm) ^ 2 = (Nm ^ 2 * s) * (s * E ^ 2) / 4 := by ring
      _ ≤ P * (v ^ 4 * B * e ^ 2) / 4 := by gcongr
      _ = P * B / 4 * (v ^ 2 * e) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

theorem lintegral_strip_uFN_ne_top (hN : 3 ≤ 4 * n - r ^ 2) :
    ∫⁻ τ in strip, ‖uFN Y n r τ‖ₑ ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_uFN_le hN
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 Real.pi_pos)
    (lintegral_mono fun τ ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK τ)

theorem integrableOn_uFN (hN : 3 ≤ 4 * n - r ^ 2)
    (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) : IntegrableOn (uFN Y n r) strip :=
  ⟨(continuous_uFN hc).measurable.aestronglyMeasurable,
    lt_top_iff_ne_top.mpr (lintegral_strip_uFN_ne_top hN)⟩

/-- **The `SL₂(ℤ)` unfolding**: `∫_{strip} F dμ = ∫_{𝒟ᵒ} W/2 dμ`. -/
theorem integral_strip_uFN_eq_fdo (hN : 3 ≤ 4 * n - r ^ 2)
    (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) :
    ∫ τ in strip, uFN Y n r τ = ∫ τ in ModularGroup.fdo, uWN Y n r hN τ / 2 := by
  rw [integral_strip_eq_fdo_tsum (continuous_uFN hc).measurable (uFN_vadd Y n r)
    (lintegral_strip_uFN_ne_top hN)]
  exact setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ tsum_uFN Y n r hN z

/-! ## The strip integral -/

theorem uFN_pt (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uFN Y n r (pt x hy) =
      ((wv y * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) : ℝ) : ℂ) *
        conj (compY r Y.Y0 Y.Y1 (x + y * I) *
          cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4)))) := by
  unfold uFN eN
  rw [im_pt, coe_pt]
  set N : ℤ := 4 * n - r ^ 2
  have e1 : 2 * π * I * ((N : ℂ) * ((x : ℂ) + y * I) / 4) =
      2 * π * I * ((N : ℂ) * x / 4) + ((-(π * (N : ℝ) * y / 2)) : ℝ) := by
    push_cast
    linear_combination (π * (N : ℂ) * y / 2) * I_sq
  have e2 : conj (cexp (-(2 * π * I * ((N : ℂ) * x / 4)))) =
      cexp (2 * π * I * ((N : ℂ) * x / 4)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  rw [e1, Complex.exp_add, map_mul, e2, ← Complex.ofReal_exp]
  push_cast
  ring

theorem integral_Ico_uFN (c : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, compY r Y.Y0 Y.Y1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      c * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2))) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ico (0 : ℝ) 1, uFN Y n r (pt x hy) =
      ((wv y * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y)) : ℝ) : ℂ) * conj c := by
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ uFN_pt x hy), integral_const_mul,
    integral_conj, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    hF y hy, map_mul, Complex.conj_ofReal]
  have e : Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y)) =
      Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) *
        Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  push_cast
  ring

/-- The constant `κ_N = Γ(17/2)/(πN)^{17/2}`. -/
noncomputable def kappaN (N : ℝ) : ℝ := (1 / (π * N)) ^ ((17 : ℝ) / 2) * Real.Gamma ((17 : ℝ) / 2)

theorem kappaN_pos {N : ℝ} (hN : 0 < N) : 0 < kappaN N :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by norm_num))

/-- `κ₄` is round 14's `κ = Γ(17/2)/(4π)^{17/2}`. -/
theorem kappaN_four : kappaN 4 = kappaJ := by
  rw [kappaN, kappaJ, mul_comm π]

/-- **The strip integral**: `∫_{strip} F dμ = c̄ κ_N/2`. -/
theorem integral_strip_uFN (hN : 3 ≤ 4 * n - r ^ 2)
    (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) (c : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, compY r Y.Y0 Y.Y1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      c * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2))) :
    ∫ τ in strip, uFN Y n r τ =
      conj c * ((kappaN ((4 * n - r ^ 2 : ℤ) : ℝ) / 2 : ℝ) : ℂ) := by
  rw [integral_strip_iterated _ (integrableOn_uFN hN hc)]
  have hin : ∀ y ∈ Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
      TauTrack.Haberland.planeIntegrand (uFN Y n r) (x, y) =
      ((y ^ ((17 : ℝ) / 2 - 1) * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y)) / 2 : ℝ) : ℂ) *
        conj c := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ planeIntegrand_pt _ x hy'),
      integral_const_mul, integral_Ico_uFN c hF hy', ← mul_assoc]
    congr 1
    rw [wv_eq hy', ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    have hs : y ^ ((19 : ℝ) / 2) = y ^ 2 * y ^ ((17 : ℝ) / 2 - 1) := by
      rw [show (19 : ℝ) / 2 = ((2 : ℕ) : ℝ) + ((17 : ℝ) / 2 - 1) by norm_num, Real.rpow_add hy',
        Real.rpow_natCast]
    rw [hs]
    field_simp
  have hpos : 0 < π * ((4 * n - r ^ 2 : ℤ) : ℝ) := by
    have : (3 : ℝ) ≤ ((4 * n - r ^ 2 : ℤ) : ℝ) := by exact_mod_cast hN
    positivity
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_mul_const, integral_complex_ofReal,
    integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hpos, kappaN]
  ring

/-- **The unfolded pairing**: `∫_{𝒟ᵒ} (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁) dμ = κ_N c̄` when the
`e(Nτ/4)`-coefficient of `Y_μ` is `c`. -/
theorem integral_fdo_uWN (hN : 3 ≤ 4 * n - r ^ 2)
    (hc : Continuous fun τ : ℍ ↦ compY r Y.Y0 Y.Y1 τ) (c : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, compY r Y.Y0 Y.Y1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      c * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2))) :
    ∫ τ in ModularGroup.fdo, uWN Y n r hN τ =
      conj c * (kappaN ((4 * n - r ^ 2 : ℤ) : ℝ) : ℂ) := by
  have h := integral_strip_uFN_eq_fdo hN hc
  rw [integral_strip_uFN hN hc c hF, integral_div] at h
  rw [eq_div_iff two_ne_zero] at h
  rw [← h]
  push_cast
  ring

end Unfold

/-! ## The `e(Nτ/4)`-coefficient of a `q`-series -/

/-- **`∫₀¹ Σ_M b(M) e(M(x + iy)/4) e(−Nx/4) dx = b(N) e^{−πNy/2}`** when `b` is supported on
`M ≡ N (mod 4)`. -/
theorem integral_qser_fourier {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ M ≤ 0, b M = 0) {N : ℤ}
    (hsupp : ∀ M, b M ≠ 0 → (4 : ℤ) ∣ M - N) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, qser b (((x : ℂ) + y * I) / 4) * cexp (-(2 * π * I * ((N : ℂ) * x / 4))) =
      b N * Real.exp (-(π * (N : ℝ) * y / 2)) := by
  have hτ : ∀ x : ℝ, 0 < (((x : ℂ) + y * I) / 4).im := fun x ↦ by
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im]
    simp
    positivity
  have hval : ∀ M : ℤ, ∫ x in (0 : ℝ)..1, b M * cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
      cexp (-(2 * π * I * ((N : ℂ) * x / 4))) =
      if M = N then b N * Real.exp (-(π * (N : ℝ) * y / 2)) else 0 := by
    intro M
    by_cases hbM : b M = 0
    · simp only [hbM, zero_mul, intervalIntegral.integral_zero]
      split_ifs with h
      · subst h; rw [hbM, zero_mul]
      · rfl
    obtain ⟨k, hk⟩ := hsupp M hbM
    have hM : (M : ℂ) = N + 4 * k := by
      have : M = N + 4 * k := by omega
      rw [this]; push_cast; ring
    have hF : ∀ x : ℝ, b M * cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
        cexp (-(2 * π * I * ((N : ℂ) * x / 4))) =
        (b M * cexp (2 * π * I * (M * (y * I / 4)))) * cexp (2 * π * I * k * x) := by
      intro x
      rw [mul_assoc (b M), ← Complex.exp_add, mul_assoc (b M), ← Complex.exp_add, hM]
      congr 2
      ring
    simp_rw [hF]
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
    by_cases hk0 : k = 0
    · subst hk0
      have hMN : M = N := by omega
      subst hMN
      simp only [↓reduceIte, mul_one]
      congr 1
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      linear_combination (π * (M : ℂ) * y / 2) * I_sq
    · have hMN : M ≠ N := fun h ↦ hk0 (by omega)
      simp only [hk0, hMN, ↓reduceIte, mul_zero]
  have hsum : Summable fun M : ℤ ↦ ‖b M‖ * Real.exp (-(2 * π * M * (y / 4))) :=
    hb (y / 4) (by positivity)
  have hnorm : ∀ (M : ℤ) (x : ℝ), ‖b M * cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
      cexp (-(2 * π * I * ((N : ℂ) * x / 4)))‖ = ‖b M‖ * Real.exp (-(2 * π * M * (y / 4))) := by
    intro M x
    rw [norm_mul, norm_mul, TauTrack.Siegel.norm_cexp_qn]
    have h1 : ‖cexp (-(2 * π * I * ((N : ℂ) * x / 4)))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [h1, mul_one]
    congr 2
    simp
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (M : ℤ) (x : ℝ) ↦ b M * cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
      cexp (-(2 * π * I * ((N : ℂ) * x / 4))))
    (f := fun x : ℝ ↦ qser b (((x : ℂ) + y * I) / 4) * cexp (-(2 * π * I * ((N : ℂ) * x / 4))))
    (a := 0) (b := 1) (μ := volume) (fun M _ ↦ ‖b M‖ * Real.exp (-(2 * π * M * (y / 4))))
    (fun M ↦ ?_) ?_ ?_ ?_ ?_
  · simp only [hval] at h
    exact h.unique (hasSum_ite_eq N _)
  · exact (by fun_prop : Continuous fun x : ℝ ↦ b M *
      cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
        cexp (-(2 * π * I * ((N : ℂ) * x / 4)))).aestronglyMeasurable
  · intro M
    exact Eventually.of_forall fun x _ ↦ (hnorm M x).le
  · exact Eventually.of_forall fun _ _ ↦ hsum
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x _ ↦ (hasSum_qser hb hb0 (hτ x)).mul_right _

theorem emod_four_disc (n r : ℤ) :
    (4 * n - r ^ 2) % 4 = if Even r then 0 else 3 := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have he : Even (k + k) := ⟨k, rfl⟩
    simp only [he, ↓reduceIte]
    rw [show 4 * n - (k + k) ^ 2 = 4 * (n - k ^ 2) by ring]
    omega
  · have hne : ¬Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [hne, ↓reduceIte]
    rw [show 4 * n - (2 * k + 1) ^ 2 = 4 * (n - k ^ 2 - k - 1) + 3 by ring]
    omega

/-- **The `e(Nτ/4)`-coefficient of `H_μ`**:
`∫₀¹ H_μ(x + iy) e(−Nx/4) dx = c_H(N) e^{−πNy/2}`, `N = 4n − r²`, `μ ≡ r (2)`. -/
theorem integral_compY_fourier (H : PlusCuspForm (((9 : ℕ) : ℤ) + 1)) (n r : ℤ) {y : ℝ}
    (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, compY r H.hMu0 H.hMu1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      H.coeff (4 * n - r ^ 2) * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) := by
  have hmod := emod_four_disc n r
  have key : ∀ ρ : ℤ, (4 * n - r ^ 2) % 4 = ρ →
      ∫ x in (0 : ℝ)..1, qser (resPart H.coeff ρ) (((x : ℂ) + y * I) / 4) *
        cexp (-(2 * π * I * (((4 * n - r ^ 2 : ℤ) : ℂ) * x / 4))) =
      H.coeff (4 * n - r ^ 2) * Real.exp (-(π * ((4 * n - r ^ 2 : ℤ) : ℝ) * y / 2)) := by
    intro ρ hρ
    have h := integral_qser_fourier (qsummable_resPart H.qsummable ρ)
      (resPart_nonpos H.coeff_nonpos ρ) (N := 4 * n - r ^ 2)
      (fun M hM ↦ by have := resPart_ne_zero hM; omega) hy
    rw [h]
    congr 1
    unfold resPart
    simp only [hρ, ↓reduceIte]
  rcases Int.even_or_odd r with he | ho
  · have hc : ∀ τ, compY r H.hMu0 H.hMu1 τ = qser (resPart H.coeff 0) (τ / 4) := fun τ ↦ by
      simp only [compY, he, ↓reduceIte]
      rfl
    simp only [hc]
    exact key 0 (by rw [hmod]; simp [he])
  · have hne : ¬Even r := Int.not_even_iff_odd.mpr ho
    have hc : ∀ τ, compY r H.hMu0 H.hMu1 τ = qser (resPart H.coeff 3) (τ / 4) := fun τ ↦ by
      simp only [compY, hne, ↓reduceIte]
      rfl
    simp only [hc]
    exact key 3 (by rw [hmod]; simp [hne])

/-! ## `⟨P_N, H⟩` and `β_N` -/

section Plus

variable (n r : ℤ) (hN : 3 ≤ 4 * n - r ^ 2) (H : PlusCuspForm (((9 : ℕ) : ℤ) + 1))

theorem continuous_compY_plus : Continuous fun τ : ℍ ↦ compY r H.hMu0 H.hMu1 τ := by
  unfold compY
  split_ifs
  · exact continuous_hMu0 H
  · exact continuous_hMu1 H

theorem uWN_eq (τ : ℍ) : uWN (PlusPair.ofPlus H) n r hN τ =
    ((pjPlusN n r hN).hMu0 τ * conj (H.hMu0 τ) + (pjPlusN n r hN).hMu1 τ * conj (H.hMu1 τ)) *
      ((τ.im ^ ((19 : ℝ) / 2) : ℝ) : ℂ) / 2 := by
  unfold uWN
  dsimp only [PlusPair.ofPlus]
  rw [wv_eq τ.im_pos]
  push_cast
  ring

/-- **The Poincaré series reproduces the `N`-th coefficient**:
`⟨P_N, H⟩ = 2·4^{−19/2} κ_N c̄_H(N)` for every plus cusp form `H`. -/
theorem plusInner_pjPlusN :
    plusInner (pjPlusN n r hN) H =
      ((2 * (4 : ℝ) ^ (-((19 : ℝ) / 2)) * kappaN ((4 * n - r ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) *
        conj (H.coeff (4 * n - r ^ 2)) := by
  have h := integral_fdo_uWN (Y := PlusPair.ofPlus H) hN (continuous_compY_plus r H)
    (H.coeff (4 * n - r ^ 2)) (fun _ hy ↦ integral_compY_fourier H n r hy)
  simp only [uWN_eq] at h
  rw [integral_div, div_eq_iff two_ne_zero] at h
  unfold plusInner
  rw [h]
  push_cast
  ring

/-- **`P_N = β_N h`** with `β_N ⟨h, h⟩ = 2·4^{−19/2} κ_N c̄_h(N)` (`S⁺_{19/2} = ℂh`). -/
theorem pjPlusN_eq_smul : ∃ β : ℂ,
    (∀ τ : ℂ, (pjPlusN n r hN).hMu0 τ = β * hTen.hMu0 τ ∧
      (pjPlusN n r hN).hMu1 τ = β * hTen.hMu1 τ) ∧
    β * (plusPet hTen : ℂ) =
      ((2 * (4 : ℝ) ^ (-((19 : ℝ) / 2)) * kappaN ((4 * n - r ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) *
        conj (hTen.coeff (4 * n - r ^ 2)) := by
  obtain ⟨c, -, hc⟩ := exists_hMu_eq_smul_hTen (pjPlusN n r hN)
  refine ⟨c, hc, ?_⟩
  have hI : ∫ τ in ModularGroup.fdo, ((pjPlusN n r hN).hMu0 τ * conj (hTen.hMu0 τ) +
      (pjPlusN n r hN).hMu1 τ * conj (hTen.hMu1 τ)) * ((τ.im ^ ((19 : ℝ) / 2) : ℝ) : ℂ) =
      c * ∫ τ in ModularGroup.fdo, (hTen.hMu0 τ * conj (hTen.hMu0 τ) +
        hTen.hMu1 τ * conj (hTen.hMu1 τ)) * ((τ.im ^ ((19 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
    rw [(hc τ).1, (hc τ).2]
    ring
  have h2 : plusInner (pjPlusN n r hN) hTen = c * plusInner hTen hTen := by
    unfold plusInner
    rw [hI]
    ring
  rw [← plusInner_self, ← h2, plusInner_pjPlusN]

include hN in
/-- **`β_N = 0` exactly when `c_h(N) = 0`.** -/
theorem pjPlusN_beta_eq_zero_iff {β : ℂ}
    (hβ : β * (plusPet hTen : ℂ) =
      ((2 * (4 : ℝ) ^ (-((19 : ℝ) / 2)) * kappaN ((4 * n - r ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) *
        conj (hTen.coeff (4 * n - r ^ 2))) :
    β = 0 ↔ hTen.coeff (4 * n - r ^ 2) = 0 := by
  have hN' : (0 : ℝ) < ((4 * n - r ^ 2 : ℤ) : ℝ) := by
    have : (3 : ℝ) ≤ ((4 * n - r ^ 2 : ℤ) : ℝ) := by exact_mod_cast hN
    linarith
  have hk : ((2 * (4 : ℝ) ^ (-((19 : ℝ) / 2)) * kappaN ((4 * n - r ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by
      have := kappaN_pos hN'
      have : 0 < (4 : ℝ) ^ (-((19 : ℝ) / 2)) := Real.rpow_pos_of_pos (by norm_num) _
      positivity)
  have hP : (plusPet hTen : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr plusPet_hTen_pos.ne'
  constructor
  · intro h0
    rw [h0, zero_mul] at hβ
    have := (mul_eq_zero.mp hβ.symm).resolve_left hk
    simpa using this
  · intro h0
    rw [h0, map_zero, mul_zero] at hβ
    exact (mul_eq_zero.mp hβ).resolve_right hP

end Plus

end TauTrack.ShimuraKohnen
