import TauTrack.ShimuraKohnen.PoincarePairing
import TauTrack.ShimuraKohnen.AdjointDecay
import TauTrack.ShimuraKohnen.AdjointValue

/-!
# Round 14, steps (p6)–(p7): Kohnen–Zagier at `D = −4` with no hypothesis

**The adjoint as a pair.** `adjC μ τ = ∫_{𝒟ᵒ} √v K_μ(τ, z) ΔE₆(z) y^{18} dμ(z)` on `ℂ`
(`adjC_coe`: it is `adjMu 9 μ ΔE₆` on `ℍ`); `integrableOn_adjC` (every `τ ∈ ℍ`, via `kerCv`);
`adjC_T`, `adjC_S` (`twKerV_T`, `twKerV_S` under the integral, `τ⁹√τ = √τ^{19}`),
`plusLaws_adjC`; `continuous_adjC` (dominated convergence); `isBigO_nY_adjC`
(`(|A₀|² + |A₁|²) v^{19/2} = O(1)` at `i∞`, from `exists_norm_adjMu_le_exp` of `AdjointDecay`);
`adjPair : PlusPair`.

**(p7).** `adjPair_fourier` (the `e(τ)`-coefficient of `A₀` is
`b = 2⁹·8!/π⁹ · L(ΔE₆ ⊗ χ₋₄, 9)`, `adjFourier_deltaE6`) and **`integral_fdo_uW_adj`**:
`∫_{𝒟ᵒ} (v^{19/2}/2)(P₀Ā₀ + P₁Ā₁) dμ = κ b̄`.

**`kohnenZagierMinusFour`**: `KohnenZagierMinusFour` holds, i.e.
`c(4)²/⟨h, h⟩ = 8!/π⁹ · 2^{17} · L(ΔE₆ ⊗ χ₋₄, 9)/⟨ΔE₆, ΔE₆⟩`. Stage (c) (`lift_adjoint`,
`Φh = −4096 ΔE₆`), (p6) (`pjPlus_eq_betaJ`: `P₄ = βh`) and (p7). The holomorphy of `Φ*(ΔE₆)`
(the hypothesis `G` of `kohnenZagierMinusFour_of_adjoint`) is not used: pairing with `P₄` needs
only the laws, continuity, boundedness and the `e(τ)`-coefficient of the adjoint.

No named inputs. No novelty is claimed.

**Links reached.** Kohnen–Zagier's formula `c(|D|)²/⟨g, g⟩ = (k − 1)!/π^k · |D|^{k−½} ·
L(f, D, k)/⟨f, f⟩` at `k = 9`, `D = −4`, for the weight-`18` eigenform `ΔE₆` (Kohnen–Zagier
1981, Thm. 1 `[memory]`), reached here by pairing the Shintani adjoint with the Poincaré series
`P₄`, which spans `S⁺_{19/2}`, instead of proving the adjoint holomorphic.

Sources: W. Kohnen, D. Zagier, *Values of L-series of modular forms at the center of the critical
strip*, Invent. Math. 64 (1981) `[memory]`; W. Kohnen, Math. Ann. 271 (1985) `[memory]`;
T. Shintani, Nagoya Math. J. 58 (1975) `[memory]`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate MatrixGroups UpperHalfPlane ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel (csqrt_sq')
open TauTrack.Siegel.PlusSpace

/-! ## The adjoint `Φ*(ΔE₆)` on all of `ℂ` -/

/-- `∫_{𝒟ᵒ} √v K_μ(τ, z) ΔE₆(z) y^{18} dμ(z)` for every `τ ∈ ℂ`; on `ℍ` it is `(Φ*ΔE₆)_μ`. -/
noncomputable def adjC (μ : ℤ) (τ : ℂ) : ℂ :=
  ∫ z in ModularGroup.fdo, twKerV 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ)

theorem adjC_coe (μ : ℤ) (τ : ℍ) : adjC μ τ = adjMu 9 μ deltaE6 τ := rfl

/-- The `z`-integrand of `Φ*(ΔE₆)` without `√v` is bounded on `𝒟ᵒ`, uniformly on
`Im τ ≥ 4v₀` (`kerCv_mul_norm_le`). -/
theorem exists_adjC_integrand_bound {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ B, 0 ≤ B ∧ ∀ (μ : ℤ) (τ : ℂ), v₀ ≤ (τ / 4).im → ∀ z ∈ ModularGroup.fdo,
      ‖twKer 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ)‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cuspForm_le_exp (by norm_num) deltaE6
  refine ⟨(Nat.factorial 9 : ℝ) * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * C *
    ((Nat.factorial (2 * 9 + 6) : ℝ) / (2 * π) ^ (2 * 9 + 6)), by positivity,
    fun μ τ hτ z hz ↦ ?_⟩
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hK := norm_twKer_le_kerCv 9 μ hv₀ hτ hx hy
  have hb := kerCv_mul_norm_le deltaE6 9 hv₀ hC0 hC hy
  have hy0 := z.im_pos
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖twKer 9 μ τ z‖ * ‖deltaE6 z‖ * z.im ^ (2 * 9)
      ≤ kerCv v₀ 9 z.im * ‖deltaE6 z‖ * z.im ^ (2 * 9) := by gcongr
    _ ≤ _ := hb

theorem twKerV_eq_sqrt_mul (μ : ℤ) (τ : ℂ) (z : ℍ) :
    twKerV 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ) =
      (Real.sqrt τ.im : ℂ) * (twKer 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ)) := by
  unfold twKerV
  ring

theorem continuous_twKerV_left (μ : ℤ) (z : ℍ) : Continuous fun τ : ℍ ↦ twKerV 9 μ τ z := by
  have h := (continuous_twKerV_prod 9 μ).comp
    ((continuous_id (X := ℍ)).prodMk (continuous_const (X := ℍ) (y := z)))
  exact h

/-- The integrand of `Φ*(ΔE₆)` is integrable over `𝒟ᵒ` for every `τ ∈ ℍ`. -/
theorem integrableOn_adjC (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    IntegrableOn (fun z ↦ twKerV 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ))
      ModularGroup.fdo volume := by
  obtain ⟨B, hB0, hB⟩ := exists_adjC_integrand_bound (v₀ := τ.im / 4) (by positivity)
  have hcont : Continuous fun z : ℍ ↦ twKerV 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ) :=
    (((continuous_twKerV_prod 9 μ).comp
      ((continuous_const (y := (⟨τ, hτ⟩ : ℍ))).prodMk continuous_id)).mul
      (continuous_cuspForm deltaE6)).mul
      (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _))
  refine Measure.integrableOn_of_bounded (M := Real.sqrt τ.im * B) volume_fdo_ne_top
    hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
    (Eventually.of_forall fun z hz ↦ ?_)
  have h := hB μ τ (by rw [Complex.div_ofNat_im]) z hz
  rw [twKerV_eq_sqrt_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-! ## The laws of `Φ*(ΔE₆)` -/

/-- **The `T`-law**: `A_μ(τ + 1) = e(−μ/4) A_μ(τ)` (`twKerV_T` under the integral). -/
theorem adjC_T (μ : ℤ) (τ : ℂ) : adjC μ (τ + 1) = cexp (-(π * I * μ / 2)) * adjC μ τ := by
  unfold adjC
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [twKerV_T]
  ring

/-- **The `S`-law**: `A_μ(−1/τ) = √τ^{19} (1 + i)/2 (A₀ + (1 − 2μ) A₁)(τ)` (`twKerV_S` under the
integral, `τ⁹ √τ = √τ^{19}`). -/
theorem adjC_S (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    adjC μ (-1 / τ) = Complex.sqrt τ ^ (19 : ℤ) * ((1 + I) / 2) *
      (adjC 0 τ + (1 - 2 * (μ : ℂ)) * adjC 1 τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hs0 : Complex.sqrt τ ≠ 0 := fun h ↦ hτ0 (by rw [← csqrt_sq' hτ0, h]; ring)
  have hpow : Complex.sqrt τ ^ (19 : ℤ) = τ ^ 9 * Complex.sqrt τ := by
    rw [show (19 : ℤ) = ((18 : ℕ) : ℤ) + 1 by norm_num, zpow_add₀ hs0, zpow_natCast, zpow_one,
      show 18 = 2 * 9 by norm_num, pow_mul, csqrt_sq' hτ0]
  have i0 := integrableOn_adjC 0 hτ
  have i1 := integrableOn_adjC 1 hτ
  have e : ∀ z : ℍ, twKerV 9 μ (-1 / τ) z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ) =
      Complex.sqrt τ ^ (19 : ℤ) * ((1 + I) / 2) *
        (twKerV 9 0 τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ) +
          (1 - 2 * (μ : ℂ)) * (twKerV 9 1 τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ))) := by
    intro z
    rw [twKerV_S hτ z 9 μ hμ, hpow]
    ring
  unfold adjC
  simp only [e]
  rw [integral_const_mul, integral_add i0 (i1.const_mul _), integral_const_mul]

theorem plusLaws_adjC : PlusLaws (adjC 0) (adjC 1) where
  S0 τ hτ := by
    rw [adjC_S 0 (.inl rfl) hτ]
    push_cast
    ring
  S1 τ hτ := by
    rw [adjC_S 1 (.inr rfl) hτ]
    push_cast
    ring
  T0 τ := by
    rw [adjC_T]
    simp
  T1 τ := by
    rw [adjC_T, show -(π * I * ((1 : ℤ) : ℂ) / 2) = -π / 2 * I by push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I]

/-! ## Continuity and boundedness -/

/-- **`A_μ` is continuous on `ℍ`** (dominated convergence: on `Im τ ∈ (v₀/2, 2v₀)` the integrand
is bounded by `√(2v₀)` times the constant of `exists_adjC_integrand_bound`). -/
theorem continuous_adjC (μ : ℤ) : Continuous fun τ : ℍ ↦ adjC μ τ := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  have hv := τ₀.im_pos
  obtain ⟨B, hB0, hB⟩ := exists_adjC_integrand_bound (v₀ := τ₀.im / 8) (by positivity)
  have hU : {τ : ℍ | τ₀.im / 2 < τ.im ∧ τ.im < 2 * τ₀.im} ∈ 𝓝 τ₀ :=
    ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
      (isOpen_lt UpperHalfPlane.continuous_im continuous_const)).mem_nhds
      ⟨show τ₀.im / 2 < τ₀.im by linarith, show τ₀.im < 2 * τ₀.im by linarith⟩
  have hmeas : MeasurableSet ModularGroup.fdo := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  show ContinuousAt (fun τ : ℍ ↦ ∫ z in ModularGroup.fdo,
    twKerV 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ)) τ₀
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.sqrt (2 * τ₀.im) * B) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun τ ↦ (integrableOn_adjC μ τ.im_pos).aestronglyMeasurable
  · filter_upwards [hU] with τ hτ
    refine (ae_restrict_iff' hmeas).mpr (Eventually.of_forall fun z hz ↦ ?_)
    have h := hB μ τ (by rw [Complex.div_ofNat_im, UpperHalfPlane.coe_im]; linarith [hτ.1]) z hz
    rw [twKerV_eq_sqrt_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (by rw [UpperHalfPlane.coe_im]; linarith [hτ.2])) h
      (norm_nonneg _) (Real.sqrt_nonneg _)
  · exact Eventually.of_forall fun z ↦
      (((continuous_twKerV_left μ z).mul continuous_const).mul continuous_const).continuousAt

theorem continuous_nY_adjC : Continuous (nY (adjC 0) (adjC 1)) := by
  unfold nY
  exact (((continuous_adjC 0).norm.pow 2).add ((continuous_adjC 1).norm.pow 2)).mul
    (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ .inl τ.im_ne_zero)

/-- **`(|A₀|² + |A₁|²) v^{19/2}` is `O(1)` at `i∞`**: on `v ≥ 1` it is at most
`(D₀² + D₁²) e^{π/4} v^{11} e^{−πv/4}` (`exists_norm_adjMu_le_exp`). -/
theorem isBigO_nY_adjC :
    nY (adjC 0) (adjC 1) =O[UpperHalfPlane.atImInfty] fun τ ↦ τ.im ^ (0 : ℝ) := by
  obtain ⟨D0, hD0, h0⟩ := exists_norm_adjMu_le_exp 9 (by norm_num) 0 (by norm_num) deltaE6
  obtain ⟨D1, hD1, h1⟩ := exists_norm_adjMu_le_exp 9 (by norm_num) 1 (by norm_num) deltaE6
  refine Asymptotics.IsBigO.of_bound
    ((D0 ^ 2 + D1 ^ 2) * Real.exp (π / 4) * ((Nat.factorial 11 : ℝ) / (π / 4) ^ 11)) ?_
  have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun z hz ↦ hz⟩
  filter_upwards [hev] with τ hτ
  have hv0 : 0 < τ.im := τ.im_pos
  have a0 : ‖adjC 0 τ‖ ≤ D0 * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / 8))) := h0 τ hτ
  have a1 : ‖adjC 1 τ‖ ≤ D1 * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / 8))) := h1 τ hτ
  have hsq : (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / 8))) ^ 2 =
      τ.im * (Real.exp (π / 4) * Real.exp (-(π / 4 * τ.im))) := by
    rw [mul_pow, Real.sq_sqrt hv0.le, sq, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hE : 0 ≤ τ.im * (Real.exp (π / 4) * Real.exp (-(π / 4 * τ.im))) := by positivity
  have b0 : ‖adjC 0 τ‖ ^ 2 ≤ D0 ^ 2 * (τ.im * (Real.exp (π / 4) * Real.exp (-(π / 4 * τ.im)))) := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) a0 2
  have b1 : ‖adjC 1 τ‖ ^ 2 ≤ D1 ^ 2 * (τ.im * (Real.exp (π / 4) * Real.exp (-(π / 4 * τ.im)))) := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) a1 2
  have hr : τ.im ^ ((19 : ℝ) / 2) ≤ τ.im ^ 10 := by
    have := Real.rpow_le_rpow_of_exponent_le hτ (show (19 : ℝ) / 2 ≤ ((10 : ℕ) : ℝ) by norm_num)
    rwa [Real.rpow_natCast] at this
  have hs0 : 0 ≤ τ.im ^ ((19 : ℝ) / 2) := Real.rpow_nonneg hv0.le _
  have hp := pow_mul_exp_neg_le 11 (ε := π / 4) (x := τ.im) (by positivity) hv0.le
  rw [Real.rpow_zero, norm_one, mul_one, Real.norm_of_nonneg (nY_nonneg _ _ τ)]
  unfold nY
  calc (‖adjC 0 τ‖ ^ 2 + ‖adjC 1 τ‖ ^ 2) * τ.im ^ ((19 : ℝ) / 2)
      ≤ (D0 ^ 2 * (τ.im * (Real.exp (π / 4) * Real.exp (-(π / 4 * τ.im)))) +
          D1 ^ 2 * (τ.im * (Real.exp (π / 4) * Real.exp (-(π / 4 * τ.im))))) * τ.im ^ 10 :=
        mul_le_mul (add_le_add b0 b1) hr hs0
          (add_nonneg (mul_nonneg (sq_nonneg _) hE) (mul_nonneg (sq_nonneg _) hE))
    _ = (D0 ^ 2 + D1 ^ 2) * Real.exp (π / 4) * (τ.im ^ 11 * Real.exp (-(π / 4 * τ.im))) := by
        ring
    _ ≤ (D0 ^ 2 + D1 ^ 2) * Real.exp (π / 4) * ((Nat.factorial 11 : ℝ) / (π / 4) ^ 11) :=
        mul_le_mul_of_nonneg_left hp (by positivity)

/-- **`Φ*(ΔE₆)` as a pair with the laws of a plus form**: the laws (`plusLaws_adjC`),
continuity, and `(|A₀|² + |A₁|²) v^{19/2}` bounded (invariant, continuous, `O(1)` at `i∞`). -/
noncomputable def adjPair : PlusPair where
  Y0 := adjC 0
  Y1 := adjC 1
  laws := plusLaws_adjC
  cont0 := continuous_adjC 0
  bdd := plusLaws_adjC.exists_bound continuous_nY_adjC isBigO_nY_adjC

/-! ## (p7): the Poincaré series against `Φ*(ΔE₆)` -/

/-- `b = 2⁹·8!/π⁹ · L(ΔE₆ ⊗ χ₋₄, 9)`. -/
noncomputable def bAdj : ℂ :=
  2 ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
    ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9

/-- The `e(τ)`-coefficient of `A₀` is `b` (`adjFourier_deltaE6`). -/
theorem adjPair_fourier {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, adjPair.Y0 (x + y * I) * cexp (-(2 * π * I * x)) =
      bAdj * Real.exp (-(2 * π * y)) := by
  have h := adjFourier_deltaE6 hy
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at h
  exact h

/-- **(p7)**: `∫_{𝒟ᵒ} (v^{19/2}/2)(P₀Ā₀ + P₁Ā₁) dμ = κ b̄` for `A = Φ*(ΔE₆)`. -/
theorem integral_fdo_uW_adj :
    ∫ τ in ModularGroup.fdo, uW adjPair τ = conj bAdj * (kappaJ : ℂ) :=
  integral_fdo_uW adjPair bAdj fun _ hy ↦ adjPair_fourier hy

/-! ## Kohnen–Zagier at `D = −4` -/

theorem four_rpow_nineteen_half : (4 : ℝ) ^ ((19 : ℝ) / 2) = 2 ^ 19 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * (19 / 2) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **`KohnenZagierMinusFour`**, with no hypothesis. Stage (c) (`lift_adjoint` with
`Φh = −4096 ΔE₆`) gives `−4096⟨f, f⟩ = ∫ (h₀Ā₀ + h₁Ā₁) v^{19/2}`; (p6) `P₄ = βh`
(`pjPlus_eq_betaJ`) and (p7) (`integral_fdo_uW_adj`) give
`(β/2) ∫ (h₀Ā₀ + h₁Ā₁) v^{19/2} = κ b̄`; `β = −4κ/(2^{19}⟨h, h⟩)` and `b` is real
(`L_deltaE6_chiNeg4_nine_pos`). -/
theorem kohnenZagierMinusFour : KohnenZagierMinusFour := by
  have h7 := integral_fdo_uW_adj
  have hadj := lift_adjoint (lam := 9) hTen (k := ((2 * 8 + 2 : ℕ) : ℤ)) (by norm_num) deltaE6
  have hu : ∀ τ : ℍ, uW adjPair τ = ((betaJ / 2 : ℝ) : ℂ) *
      ((hTen.hMu0 τ * conj (adjMu 9 0 deltaE6 τ) + hTen.hMu1 τ * conj (adjMu 9 1 deltaE6 τ)) *
        ((τ.im ^ (((9 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    intro τ
    obtain ⟨e0, e1⟩ := pjPlus_eq_betaJ.2 τ
    have a0 : adjPair.Y0 τ = adjMu 9 0 deltaE6 τ := rfl
    have a1 : adjPair.Y1 τ = adjMu 9 1 deltaE6 τ := rfl
    unfold uW
    rw [e0, e1, a0, a1, wv_eq τ.im_pos, show ((9 : ℕ) : ℝ) + 1 / 2 = (19 : ℝ) / 2 by norm_num]
    push_cast
    ring
  rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet (fun τ _ ↦ hu τ),
    integral_const_mul, ← hadj] at h7
  have hl : ∀ z : ℍ, shkLift hTen z * (conj (deltaE6 z) * ((z.im ^ (2 * 9) : ℝ) : ℂ)) =
      -4096 * ((Complex.normSq (deltaE6 z) * z.im ^ (((2 * 8 + 2 : ℕ) : ℤ)) : ℝ) : ℂ) := by
    intro z
    have hz : z.im ^ (((2 * 8 + 2 : ℕ) : ℤ)) = z.im ^ (2 * 9) := by
      rw [zpow_natCast]
    rw [shkLift_hTen_eq, hz]
    push_cast
    rw [← Complex.mul_conj]
    ring
  simp only [hl] at h7
  rw [integral_const_mul, integral_complex_ofReal] at h7
  change ((betaJ / 2 : ℝ) : ℂ) * (-4096 * ((petOne deltaE6 : ℝ) : ℂ)) =
    conj bAdj * (kappaJ : ℂ) at h7
  -- `b` is real
  obtain ⟨hLre, hLim⟩ := L_deltaE6_chiNeg4_nine_pos
  have hLc : conj (ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9) =
      ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9 :=
    Complex.conj_eq_iff_im.mpr hLim
  have hbc : conj bAdj = bAdj := by
    unfold bAdj
    simp only [map_mul, map_div₀, map_pow, hLc, Complex.conj_ofReal, map_natCast, map_ofNat]
  -- `κ = −β 2^{19} ⟨h, h⟩/4`
  have hPh0 : plusPet hTen ≠ 0 := plusPet_hTen_pos.ne'
  have hk : (kappaJ : ℂ) = -((betaJ : ℂ) * 2 ^ 19 * (plusPet hTen : ℂ)) / 4 := by
    have hb : betaJ * (2 ^ 19 * plusPet hTen) = -4 * kappaJ := by
      unfold betaJ
      rw [four_rpow_nineteen_half]
      field_simp
    have hb' : (betaJ : ℂ) * (2 ^ 19 * (plusPet hTen : ℂ)) = -4 * (kappaJ : ℂ) := by
      exact_mod_cast hb
    linear_combination (1 / 4 : ℂ) * hb'
  rw [hbc, hk] at h7
  have hb0 : (betaJ : ℂ) ≠ 0 := by exact_mod_cast betaJ_ne_zero
  have key : 2048 * ((petOne deltaE6 : ℝ) : ℂ) = bAdj * 2 ^ 17 * (plusPet hTen : ℂ) := by
    push_cast at h7
    apply mul_left_cancel₀ hb0
    linear_combination (-1 : ℂ) * h7
  have hPh : ((plusPet hTen : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hPh0
  have hPf : ((petOne deltaE6 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast petOne_deltaE6_pos.ne'
  unfold bAdj at key
  unfold KohnenZagierMinusFour
  rw [hTen_coeff_four, div_eq_div_iff hPh hPf]
  linear_combination (1 / 512 : ℂ) * key

end TauTrack.ShimuraKohnen
