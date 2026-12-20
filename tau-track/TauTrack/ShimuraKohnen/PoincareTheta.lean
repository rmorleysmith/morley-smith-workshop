module

public import TauTrack.ShimuraKohnen.PoincareUnfold
public import TauTrack.Siegel.PlusSpaceConverse

/-!
# Round 14, step (p5): theta orthogonality on the fibre and the components of `P^J`

**The thetas.** `thT r τ z = e(r²τ/4 + rz)`, `thZ μ = Σ_{r ≡ μ (2)} thT r` (`hasSum_thZ`), with
`thZ 0 = θ₀`, `thZ 1 = θ₁` (`thZ_zero`, `thZ_one`).

**The `a`-integral as a sum over `ℤ × ℤ`.** `integral_exp_int` (`∫₀¹ e(ka) da = δ_{k,0}`, from
Mathlib's `integral_exp_mul_complex`), `hasSum_fourier_thZ`, `hasSum_integral_thZ_conj`;
`integral_thZ_off`: the cross terms `θ₀θ̄₁` integrate to `0`.

**Gaussian tiling.** `tsum_integral_unit_eq` (Mathlib's `isAddFundamentalDomain_Ioc` with
`integral_eq_tsum'`), `integral_gauss_shift` (`integral_gaussian`),
`integral_tsum_gauss` (`∫₀¹ Σ_n e^{−c(n + b + s)²} db = √(π/c)`), `integral_diag_density`.

**`fib_theta_pair`**: for `φ = h₀θ₀ + h₁θ₁`, `ψ = g₀θ₀ + g₁θ₁` at fixed `τ`,
`∫_{ℂ/Λ_τ} φψ̄ v¹⁰ e^{−4πy²/v} = v¹⁰/(2√v) · (h₀ḡ₀ + h₁ḡ₁)`.

**The components of `P^J`.** `psiY Y₀ Y₁ = Y₀θ₀ + Y₁θ₁`, `fib_jdens_psiY`, `pjFun_eq_psiY`
(`P^J = P₀θ₀ + P₁θ₁`), `seed_eq_psiY`; with `hasSum_fib_pjFun` of `PoincareUnfold`,
**`hasSum_pj_components`**: for every pair `(Y₀, Y₁)` whose `ψ_Y` has the modular law of weight
`10`, index `1`, the elliptic law and continuity,
`Σ_{(c,d)} (Im γτ)^{19/2}/2 · e(γτ) Ȳ₀(γτ) = (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁)(τ)`;
`hasSum_pj_plus` for plus cusp forms (`psiY_plus`).

No named inputs. No novelty is claimed.

**Links reached.** The theta decomposition is an isometry up to `1/(2√v)`: the Petersson product
of index-one Jacobi forms is the vector-valued product of their theta components
(Eichler–Zagier, Thm. 5.3 `[memory]`). Through it the unfolding of the Jacobi Poincaré series
becomes the unfolding of a vector-valued Poincaré series of weight `19/2`.

Sources: Eichler–Zagier, *The theory of Jacobi forms* (1985), §5 `[memory]`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Interval

namespace TauTrack.ShimuraKohnen

/-! ## The theta functions `θ_{1,μ}` term by term -/

section ThetaTerms

/-- `e(r²τ/4 + rz)`. -/
noncomputable def thT (r : ℤ) (τ z : ℂ) : ℂ := cexp (2 * π * I * ((r : ℂ) ^ 2 * τ / 4 + r * z))

/-- `θ_{1,μ}(τ, z) = Σ_{r ≡ μ (2)} e(r²τ/4 + rz)`, written through `ϑ(2z + μτ, 2τ)`. -/
noncomputable def thZ (μ : ℤ) (τ z : ℂ) : ℂ :=
  cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / 4 + μ * z)) * jacobiTheta₂ (2 * z + μ * τ) (2 * τ)

theorem thT_eq (μ n : ℤ) (τ z : ℂ) : thT (2 * n + μ) τ z =
    cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / 4 + μ * z)) *
      jacobiTheta₂_term n (2 * z + μ * τ) (2 * τ) := by
  rw [thT, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hasSum_thZ (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun n : ℤ ↦ thT (2 * n + μ) τ z) (thZ μ τ z) := by
  have h2 : 0 < (2 * τ).im := by simp [hτ]
  simp_rw [thT_eq]
  exact (hasSum_jacobiTheta₂_term _ h2).mul_left _

theorem thZ_zero : thZ 0 = Siegel.PlusSpace.thetaMu0 := by
  funext τ z
  simp [thZ, Siegel.PlusSpace.thetaMu0]

theorem thZ_one : thZ 1 = Siegel.PlusSpace.thetaMu1 := by
  funext τ z
  simp [thZ, Siegel.PlusSpace.thetaMu1]

theorem continuous_thZ (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) : Continuous (thZ μ τ) := by
  have h2 : 0 < (2 * τ).im := by simp [hτ]
  have hθ : Continuous fun z : ℂ ↦ jacobiTheta₂ (2 * z + μ * τ) (2 * τ) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (differentiableAt_jacobiTheta₂_fst _ h2).continuousAt.comp
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (continuous_const.add (continuous_const.mul continuous_id)))).mul hθ

/-- The coefficient `e(r²τ/4 + rbτ)` of `e(ra)` in `θ(τ, a + bτ)`. -/
noncomputable def cT (r : ℤ) (τ : ℂ) (b : ℝ) : ℂ := thT r τ (b * τ)

theorem thT_add (r : ℤ) (τ : ℂ) (a b : ℝ) :
    thT r τ (a + b * τ) = cexp (2 * π * I * r * a) * cT r τ b := by
  rw [cT, thT, thT, ← Complex.exp_add]
  congr 1
  ring

theorem norm_exp_real (k : ℝ) : ‖cexp (2 * π * I * k)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem integral_exp_int (k : ℤ) :
    ∫ a in (0 : ℝ)..1, cexp (2 * π * I * k * a) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (2 * π * I * k : ℂ) ≠ 0 := by
      simp [hk, Real.pi_ne_zero, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, show 2 * π * I * (k : ℂ) = k * (2 * π * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

theorem summable_norm_cT (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (b : ℝ) :
    Summable fun n : ℤ ↦ ‖cT (2 * n + μ) τ b‖ :=
  summable_norm_iff.mpr (hasSum_thZ μ hτ (b * τ)).summable

end ThetaTerms

/-! ## The `a`-integral: orthogonality of `θ_{1,0}` and `θ_{1,1}` on each horizontal segment -/

section AIntegral

/-- **The `r`-th Fourier coefficient in `a` of `θ_{1,μ}(τ, a + bτ)`**, as a series. -/
theorem hasSum_fourier_thZ (μ r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (b : ℝ) :
    HasSum (fun n : ℤ ↦ cT (2 * n + μ) τ b * (if 2 * n + μ - r = 0 then 1 else 0))
      (∫ a in (0 : ℝ)..1, thZ μ τ (a + b * τ) * cexp (-(2 * π * I * r * a))) := by
  have hF : ∀ (n : ℤ) (a : ℝ), thT (2 * n + μ) τ (a + b * τ) * cexp (-(2 * π * I * r * a)) =
      cT (2 * n + μ) τ b * cexp (2 * π * I * ((2 * n + μ - r : ℤ) : ℂ) * a) := by
    intro n a
    rw [thT_add, mul_comm (cexp _) (cT _ _ _), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hval : ∀ n : ℤ, ∫ a in (0 : ℝ)..1, thT (2 * n + μ) τ (a + b * τ) *
      cexp (-(2 * π * I * r * a)) = cT (2 * n + μ) τ b * (if 2 * n + μ - r = 0 then 1 else 0) := by
    intro n
    simp_rw [hF n]
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (n : ℤ) (a : ℝ) ↦ thT (2 * n + μ) τ (a + b * τ) * cexp (-(2 * π * I * r * a)))
    (f := fun a : ℝ ↦ thZ μ τ (a + b * τ) * cexp (-(2 * π * I * r * a)))
    (a := 0) (b := 1) (μ := volume) (fun n _ ↦ ‖cT (2 * n + μ) τ b‖) (fun n ↦ ?_) ?_ ?_ ?_ ?_
  · simpa only [hval] using h
  · simp_rw [hF n]
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun a _ ↦ ?_
    rw [hF n, norm_mul]
    have h2 : ‖cexp (2 * π * I * ((2 * n + μ - r : ℤ) : ℂ) * (a : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [h2, mul_one]
  · exact Eventually.of_forall fun _ _ ↦ summable_norm_cT μ hτ b
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun a _ ↦ (hasSum_thZ μ hτ _).mul_right _

theorem hasSum_ite_two (μ ν n : ℤ) (c : ℤ → ℂ) (hμν : μ = ν) :
    HasSum (fun n' : ℤ ↦ c (2 * n' + μ) * (if 2 * n' + μ - (2 * n + ν) = 0 then 1 else 0))
      (c (2 * n + ν)) := by
  subst hμν
  have e : (fun n' : ℤ ↦ c (2 * n' + μ) * (if 2 * n' + μ - (2 * n + μ) = 0 then 1 else 0)) =
      fun n' ↦ if n' = n then c (2 * n + μ) else 0 := by
    funext n'
    by_cases h : n' = n
    · subst h; simp
    · have : 2 * n' + μ - (2 * n + μ) ≠ 0 := by omega
      simp only [this, h, ↓reduceIte, mul_zero]
  rw [e]
  exact hasSum_ite_eq n _

/-- **`∫₀¹ θ_{1,μ} θ̄_{1,ν}(τ, a + bτ) da`** as a series in the coefficients of `θ_{1,ν}`. -/
theorem hasSum_integral_thZ_conj (μ ν : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (b : ℝ) :
    HasSum (fun n : ℤ ↦ conj (cT (2 * n + ν) τ b) *
        ∫ a in (0 : ℝ)..1, thZ μ τ (a + b * τ) * cexp (-(2 * π * I * (2 * n + ν : ℤ) * a)))
      (∫ a in (0 : ℝ)..1, thZ μ τ (a + b * τ) * conj (thZ ν τ (a + b * τ))) := by
  have hcμ : Continuous fun a : ℝ ↦ thZ μ τ (a + b * τ) :=
    (continuous_thZ μ hτ).comp (Complex.continuous_ofReal.add continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcμ.continuousOn
  have hF : ∀ (n : ℤ) (a : ℝ), thZ μ τ (a + b * τ) * conj (thT (2 * n + ν) τ (a + b * τ)) =
      conj (cT (2 * n + ν) τ b) *
        (thZ μ τ (a + b * τ) * cexp (-(2 * π * I * (2 * n + ν : ℤ) * a))) := by
    intro n a
    rw [thT_add, map_mul, ← Complex.exp_conj]
    have : conj (2 * π * I * ((2 * n + ν : ℤ) : ℂ) * (a : ℂ)) =
        -(2 * π * I * ((2 * n + ν : ℤ) : ℂ) * a) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      ring
    rw [this]
    ring
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (n : ℤ) (a : ℝ) ↦ thZ μ τ (a + b * τ) * conj (thT (2 * n + ν) τ (a + b * τ)))
    (f := fun a : ℝ ↦ thZ μ τ (a + b * τ) * conj (thZ ν τ (a + b * τ)))
    (a := 0) (b := 1) (μ := volume) (fun n _ ↦ M * ‖cT (2 * n + ν) τ b‖) (fun n ↦ ?_) ?_ ?_ ?_ ?_
  · simp_rw [hF] at h
    simpa only [intervalIntegral.integral_const_mul] using h
  · simp_rw [hF n]
    exact (continuous_const.mul (hcμ.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal).neg))).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun a ha ↦ ?_
    rw [uIoc_of_le zero_le_one] at ha
    rw [hF n, norm_mul, norm_mul, Complex.norm_conj, mul_comm]
    have h1 := hM a (Ioc_subset_Icc_self ha)
    have h2 : ‖cexp (-(2 * π * I * ((2 * n + ν : ℤ) : ℂ) * (a : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [h2, mul_one]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · exact Eventually.of_forall fun _ _ ↦ (summable_norm_cT ν hτ b).mul_left M
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun a _ ↦
      ((Complex.hasSum_conj'.mpr (hasSum_thZ ν hτ _))).mul_left _

/-- **Diagonal**: `∫₀¹ |θ_{1,μ}(τ, a + bτ)|² da = Σ_n |e((2n+μ)²τ/4 + (2n+μ)bτ)|²`. -/
theorem hasSum_integral_thZ_diag (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (b : ℝ) :
    HasSum (fun n : ℤ ↦ conj (cT (2 * n + μ) τ b) * cT (2 * n + μ) τ b)
      (∫ a in (0 : ℝ)..1, thZ μ τ (a + b * τ) * conj (thZ μ τ (a + b * τ))) := by
  have h := hasSum_integral_thZ_conj μ μ hτ b
  convert h using 2 with n
  congr 1
  have h2 := hasSum_fourier_thZ μ (2 * n + μ) hτ b
  exact ((hasSum_ite_two μ μ n (fun r ↦ cT r τ b) rfl).unique h2)

/-- **Off the diagonal**: `∫₀¹ θ_{1,μ} θ̄_{1,ν}(τ, a + bτ) da = 0` for `μ ≢ ν (2)`. -/
theorem integral_thZ_off (μ ν : ℤ) (hμν : (μ - ν) % 2 = 1) {τ : ℂ} (hτ : 0 < τ.im) (b : ℝ) :
    ∫ a in (0 : ℝ)..1, thZ μ τ (a + b * τ) * conj (thZ ν τ (a + b * τ)) = 0 := by
  have h := hasSum_integral_thZ_conj μ ν hτ b
  refine (h.unique ?_)
  have hz : ∀ n : ℤ, ∫ a in (0 : ℝ)..1, thZ μ τ (a + b * τ) *
      cexp (-(2 * π * I * (2 * n + ν : ℤ) * a)) = 0 := by
    intro n
    have h2 := hasSum_fourier_thZ μ (2 * n + ν) hτ b
    refine (h2.unique ?_)
    have e : (fun n' : ℤ ↦ cT (2 * n' + μ) τ b *
        (if 2 * n' + μ - (2 * n + ν) = 0 then 1 else 0)) = fun _ ↦ 0 := by
      funext n'
      have : 2 * n' + μ - (2 * n + ν) ≠ 0 := by omega
      simp [this]
    rw [e]
    exact hasSum_zero
  simp_rw [hz, mul_zero]
  exact hasSum_zero

end AIntegral

/-! ## The `b`-integral: Gaussian tiling of the line -/

section BIntegral

/-- `|e(r²τ/4 + rbτ)|² = e^{−πv(r² + 4rb)}`. -/
theorem conj_cT_mul (r : ℤ) (τ : ℂ) (b : ℝ) :
    conj (cT r τ b) * cT r τ b =
      ((Real.exp (-(π * τ.im * ((r : ℝ) ^ 2 + 4 * r * b))) : ℝ) : ℂ) := by
  have e : cT r τ b = cexp (-(2 * π * I * (-((r : ℂ) ^ 2 * τ / 4 + r * (b * τ))))) := by
    rw [cT, thT]
    congr 1
    ring
  rw [mul_comm, e, cexp_mul_conj]
  congr 2
  simp [Complex.mul_im, Complex.mul_re, pow_two]
  ring

/-- **Tiling the line by unit intervals.** -/
theorem tsum_integral_unit_eq {g : ℝ → ℝ} (hg : Integrable g) :
    ∑' n : ℤ, ∫ b in (0 : ℝ)..1, g (n + b) = ∫ t, g t := by
  have h := (isAddFundamentalDomain_Ioc (one_pos : (0 : ℝ) < 1) 0).integral_eq_tsum' g hg
  set e : ℤ ≃ AddSubgroup.zmultiples (1 : ℝ) :=
    (Equiv.neg ℤ).trans (AddSubgroup.zmultiplesEquivInt (one_ne_zero : (1 : ℝ) ≠ 0)).symm.toEquiv
  rw [h, ← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  have hc : ((-(e n) : AddSubgroup.zmultiples (1 : ℝ)) : ℝ) = n := by
    simp [e, AddSubgroup.coe_zmultiplesEquivInt_symm_apply]
  show g (n + x) = g ((-(e n) : AddSubgroup.zmultiples (1 : ℝ)) +ᵥ x)
  rw [AddSubgroup.vadd_def, vadd_eq_add, hc]

theorem integral_gauss_shift (c s : ℝ) :
    ∫ t, Real.exp (-c * (t + s) ^ 2) = Real.sqrt (π / c) := by
  rw [integral_add_right_eq_self (fun t ↦ Real.exp (-c * t ^ 2)) s, integral_gaussian]

theorem gauss_unit_bound {c : ℝ} (hc : 0 < c) (x b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
    Real.exp (-c * (x + b) ^ 2) ≤ Real.exp c * Real.exp (-((c / 2) * x ^ 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (x + b) ^ 2 ≥ x ^ 2 / 2 - 1 := by nlinarith [sq_nonneg (x + 2 * b), hb.1, hb.2]
  nlinarith

/-- **`∫₀¹ Σ_n e^{−c(n + b + s)²} db = √(π/c)`.** -/
theorem integral_tsum_gauss {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ b in (0 : ℝ)..1, ∑' n : ℤ, Real.exp (-c * ((n : ℝ) + b + s) ^ 2) = Real.sqrt (π / c) := by
  have hu := (summable_tsum_exp_shift_le (by positivity : 0 < c / 2) s).1
  have hI : ∀ {t : ℝ}, t ∈ Ι (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  have hb : ∀ (n : ℤ) (b : ℝ), b ∈ Icc (0 : ℝ) 1 → Real.exp (-c * ((n : ℝ) + b + s) ^ 2) ≤
      Real.exp c * Real.exp (-((c / 2) * ((n : ℝ) + s) ^ 2)) := fun n b hb' ↦ by
    have := gauss_unit_bound hc ((n : ℝ) + s) b hb'
    rwa [show (n : ℝ) + b + s = (n : ℝ) + s + b by ring]
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (n : ℤ) (b : ℝ) ↦ Real.exp (-c * ((n : ℝ) + b + s) ^ 2))
    (f := fun b ↦ ∑' n : ℤ, Real.exp (-c * ((n : ℝ) + b + s) ^ 2))
    (a := 0) (b := 1) (μ := volume)
    (fun n _ ↦ Real.exp c * Real.exp (-((c / 2) * ((n : ℝ) + s) ^ 2)))
    (fun n ↦ (by fun_prop : Continuous fun b : ℝ ↦
      Real.exp (-c * ((n : ℝ) + b + s) ^ 2)).aestronglyMeasurable)
    ?_ ?_ ?_ ?_
  · have hv : ∑' n : ℤ, ∫ b in (0 : ℝ)..1, Real.exp (-c * ((n : ℝ) + b + s) ^ 2) =
        Real.sqrt (π / c) := by
      rw [← integral_gauss_shift c s]
      exact tsum_integral_unit_eq (g := fun t ↦ Real.exp (-c * (t + s) ^ 2))
        ((integrable_exp_neg_mul_sq hc).comp_add_right s)
    rw [← hv]
    exact h.tsum_eq.symm
  · intro n
    refine Eventually.of_forall fun b hb' ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hb n b (hI hb')
  · exact Eventually.of_forall fun _ _ ↦ hu.mul_left _
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun b hb' ↦ ?_
    exact (Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ hb n b (hI hb'))
      (hu.mul_left _)).hasSum

end BIntegral

/-! ## Theta orthogonality on the fibre -/

section Orthogonality

theorem continuousOn_tsum_gauss {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ContinuousOn (fun b : ℝ ↦ ∑' n : ℤ, Real.exp (-c * ((n : ℝ) + b + s) ^ 2)) (Icc 0 1) := by
  have hu := (summable_tsum_exp_shift_le (by positivity : 0 < c / 2) s).1
  refine continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun b : ℝ ↦
    Real.exp (-c * ((n : ℝ) + b + s) ^ 2)).continuousOn) (hu.mul_left (Real.exp c)) ?_
  intro n b hb
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have := gauss_unit_bound hc ((n : ℝ) + s) b hb
  rwa [show (n : ℝ) + b + s = (n : ℝ) + s + b by ring]

theorem sqrt_pi_div (v : ℝ) (hv : 0 < v) :
    Real.sqrt (π / (4 * π * v)) = 1 / (2 * Real.sqrt v) := by
  rw [show π / (4 * π * v) = 1 / (2 ^ 2 * v) by field_simp; norm_num,
    Real.sqrt_div' _ (by positivity),
    Real.sqrt_one, Real.sqrt_mul' _ hv.le, Real.sqrt_sq (by norm_num)]

/-- The diagonal `b`-density: `e^{−4πb²v} Σ_n |e((2n+μ)²τ/4 + (2n+μ)bτ)|²`. -/
theorem diag_density (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (b : ℝ) :
    ((τ.im ^ 10 * Real.exp (-(4 * π * (b * τ.im) ^ 2 / τ.im)) : ℝ) : ℂ) *
        ∫ a in (0 : ℝ)..1, thZ μ τ (a + b * τ) * conj (thZ μ τ (a + b * τ)) =
      ((τ.im ^ 10 * ∑' n : ℤ,
        Real.exp (-(4 * π * τ.im) * ((n : ℝ) + b + μ / 2) ^ 2) : ℝ) : ℂ) := by
  have hv : 0 < τ.im := hτ
  rw [← (hasSum_integral_thZ_diag μ hτ b).tsum_eq]
  simp_rw [conj_cT_mul]
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, mul_assoc, ← tsum_mul_left]
  congr 2
  refine tsum_congr fun n ↦ ?_
  rw [← Real.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem integral_diag_density (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ b in (0 : ℝ)..1, ((τ.im ^ 10 * ∑' n : ℤ,
        Real.exp (-(4 * π * τ.im) * ((n : ℝ) + b + μ / 2) ^ 2) : ℝ) : ℂ) =
      ((τ.im ^ 10 / (2 * Real.sqrt τ.im) : ℝ) : ℂ) := by
  have hv : 0 < τ.im := hτ
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_tsum_gauss (by positivity) _, sqrt_pi_div _ hv]
  congr 1
  ring

theorem intervalIntegrable_diag (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    IntervalIntegrable (fun b : ℝ ↦ ((τ.im ^ 10 * ∑' n : ℤ,
        Real.exp (-(4 * π * τ.im) * ((n : ℝ) + b + μ / 2) ^ 2) : ℝ) : ℂ)) volume 0 1 := by
  have hv : 0 < τ.im := hτ
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul (continuousOn_tsum_gauss (by positivity) _))

/-- **Theta orthogonality on the fibre** (Eichler–Zagier, Thm. 5.3 `[memory]`): for
`φ = h₀θ₀ + h₁θ₁`, `ψ = g₀θ₀ + g₁θ₁` at a fixed `τ`,
`∫_{ℂ/Λ_τ} φ ψ̄ v¹⁰ e^{−4πy²/v} = v¹⁰/(2√v) · (h₀ḡ₀ + h₁ḡ₁)` in the coordinates `a + bτ`. -/
theorem fib_theta_pair {τ : ℂ} (hτ : 0 < τ.im) (h0 h1 g0 g1 : ℂ) :
    fib (fun w ↦ (h0 * thZ 0 τ w + h1 * thZ 1 τ w) * conj (g0 * thZ 0 τ w + g1 * thZ 1 τ w) *
        ((τ.im ^ 10 * Real.exp (-(4 * π * w.im ^ 2 / τ.im)) : ℝ) : ℂ)) τ =
      ((τ.im ^ 10 / (2 * Real.sqrt τ.im) : ℝ) : ℂ) * (h0 * conj g0 + h1 * conj g1) := by
  have hc : ∀ (μ : ℤ) (b : ℝ), Continuous fun a : ℝ ↦ thZ μ τ (a + b * τ) := fun μ b ↦
    (continuous_thZ μ hτ).comp (Complex.continuous_ofReal.add continuous_const)
  have hP : ∀ (μ ν : ℤ) (b : ℝ), IntervalIntegrable
      (fun a : ℝ ↦ thZ μ τ (a + b * τ) * conj (thZ ν τ (a + b * τ))) volume 0 1 :=
    fun μ ν b ↦ ((hc μ b).mul (Complex.continuous_conj.comp (hc ν b))).intervalIntegrable _ _
  have him : ∀ a b : ℝ, ((a : ℂ) + b * τ).im = b * τ.im := fun a b ↦ by simp
  have h01 := integral_thZ_off 0 1 (by norm_num) hτ
  have h10 := integral_thZ_off 1 0 (by norm_num) hτ
  have inner : ∀ b : ℝ, ∫ a in (0 : ℝ)..1,
      (h0 * thZ 0 τ (a + b * τ) + h1 * thZ 1 τ (a + b * τ)) *
        conj (g0 * thZ 0 τ (a + b * τ) + g1 * thZ 1 τ (a + b * τ)) *
        ((τ.im ^ 10 * Real.exp (-(4 * π * ((a : ℂ) + b * τ).im ^ 2 / τ.im)) : ℝ) : ℂ) =
      h0 * conj g0 * ((τ.im ^ 10 * ∑' n : ℤ,
          Real.exp (-(4 * π * τ.im) * ((n : ℝ) + b + (0 : ℤ) / 2) ^ 2) : ℝ) : ℂ) +
        h1 * conj g1 * ((τ.im ^ 10 * ∑' n : ℤ,
          Real.exp (-(4 * π * τ.im) * ((n : ℝ) + b + (1 : ℤ) / 2) ^ 2) : ℝ) : ℂ) := by
    intro b
    set R : ℂ := ((τ.im ^ 10 * Real.exp (-(4 * π * (b * τ.im) ^ 2 / τ.im)) : ℝ) : ℂ)
    have e : ∀ a : ℝ, (h0 * thZ 0 τ (a + b * τ) + h1 * thZ 1 τ (a + b * τ)) *
        conj (g0 * thZ 0 τ (a + b * τ) + g1 * thZ 1 τ (a + b * τ)) *
        ((τ.im ^ 10 * Real.exp (-(4 * π * ((a : ℂ) + b * τ).im ^ 2 / τ.im)) : ℝ) : ℂ) =
        R * (h0 * conj g0 * (thZ 0 τ (a + b * τ) * conj (thZ 0 τ (a + b * τ))) +
          h0 * conj g1 * (thZ 0 τ (a + b * τ) * conj (thZ 1 τ (a + b * τ))) +
          h1 * conj g0 * (thZ 1 τ (a + b * τ) * conj (thZ 0 τ (a + b * τ))) +
          h1 * conj g1 * (thZ 1 τ (a + b * τ) * conj (thZ 1 τ (a + b * τ)))) := by
      intro a
      rw [him]
      simp only [map_add, map_mul]
      ring
    simp_rw [e]
    have iA := (hP 0 0 b).const_mul (h0 * conj g0)
    have iB := (hP 0 1 b).const_mul (h0 * conj g1)
    have iC := (hP 1 0 b).const_mul (h1 * conj g0)
    have iD := (hP 1 1 b).const_mul (h1 * conj g1)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((iA.add iB).add iC) iD,
      intervalIntegral.integral_add (iA.add iB) iC, intervalIntegral.integral_add iA iB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h01, h10,
      ← diag_density 0 hτ b, ← diag_density 1 hτ b]
    ring
  unfold fib
  simp_rw [inner]
  rw [intervalIntegral.integral_add ((intervalIntegrable_diag 0 hτ).const_mul _)
      ((intervalIntegrable_diag 1 hτ).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_diag_density 0 hτ, integral_diag_density 1 hτ]
  ring

end Orthogonality

/-! ## The fibre unfolding in components -/

section Components

open TauTrack.RankinSelberg (Pairs pairLift)
open scoped MatrixGroups
open TauTrack.Siegel (JLaw JacobiForm det_SL2 jmob jden im_jmob_pos)
open TauTrack.Siegel.PlusSpace

/-- `Ψ_Y = Y₀ θ_{1,0} + Y₁ θ_{1,1}`. -/
noncomputable def psiY (Y0 Y1 : ℂ → ℂ) (τ z : ℂ) : ℂ := Y0 τ * thZ 0 τ z + Y1 τ * thZ 1 τ z

theorem fib_jdens_psiY {X0 X1 Y0 Y1 : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im) :
    fib (jdens (psiY X0 X1) (psiY Y0 Y1) τ) τ =
      ((τ.im ^ 10 / (2 * Real.sqrt τ.im) : ℝ) : ℂ) * (X0 τ * conj (Y0 τ) + X1 τ * conj (Y1 τ)) :=
  fib_theta_pair hτ _ _ _ _

theorem jdens_congr_left {φ φ' ψ : ℂ → ℂ → ℂ} {τ : ℂ} (h : ∀ z, φ τ z = φ' τ z) :
    jdens φ ψ τ = jdens φ' ψ τ := by
  funext z
  simp only [jdens, h z]

/-- `P^J = P₀ θ_{1,0} + P₁ θ_{1,1}` on `ℍ × ℂ`, with `P_μ` the components of `P₄`. -/
theorem pjFun_eq_psiY {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    pjFun τ z = psiY pjPlus.hMu0 pjPlus.hMu1 τ z := by
  have h := toJacobiForm_toPlusCuspForm (m := 5) nine_hkm (by norm_num) indexOneC_pj_nonpos
    pjJacobi (fun _ hτ z ↦ hasSum_jc_pj hτ z) hτ z
  rw [← pjJacobi_toFun, ← h, psiY, thZ_zero, thZ_one]
  rfl

theorem seed_eq_psiY (τ z : ℂ) :
    seed τ z = psiY (fun τ ↦ cexp (2 * π * I * τ)) (fun _ ↦ 0) τ z := by
  rw [psiY, thZ_zero, seed_eq, zero_mul, add_zero]
  rfl

/-- A Jacobi form of weight `10`, index `1` satisfies `JLaw` at every `γ`. -/
theorem jLaw_of_jacobiForm (φ : JacobiForm 10 1) (g : SL(2, ℤ)) : JLaw 10 1 φ.toFun g := by
  intro τ hτ z
  exact φ.modular (g 0 0) (g 0 1) (g 1 0) (g 1 1) (det_SL2 g) τ hτ z

theorem elliptic_of_jacobiForm (φ : JacobiForm 10 1) (l n : ℤ) (τ z : ℂ) :
    φ.toFun τ (z + l * τ + n) = cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * φ.toFun τ z := by
  rw [φ.elliptic l n τ z]
  push_cast
  ring_nf

theorem continuous_of_jacobiForm (φ : JacobiForm 10 1) {τ : ℂ} (hτ : 0 < τ.im) :
    Continuous (φ.toFun τ) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (φ.holo (τ, z) hτ).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

variable {Y0 Y1 : ℂ → ℂ} (hΨ : ∀ g : SL(2, ℤ), JLaw 10 1 (psiY Y0 Y1) g)
  (hΨe : ∀ (l n : ℤ) (τ z : ℂ), psiY Y0 Y1 τ (z + l * τ + n) =
    cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * psiY Y0 Y1 τ z)
  (hΨc : ∀ τ : ℂ, 0 < τ.im → Continuous (psiY Y0 Y1 τ))

include hΨ hΨe hΨc in
/-- **The unfolding identity on `ℍ`** (from the fibre): for `Ψ_Y` Jacobi-invariant,
`(v^{19/2}/2) Σ_μ P_μ Ȳ_μ (τ) = Σ_{(c,d)} [(v^{19/2}/2) e(τ) Ȳ₀](γτ)`. -/
theorem hasSum_pj_components {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun v : Pairs ↦ (((jmob (pairLift v) τ).im ^ 10 /
        (2 * Real.sqrt (jmob (pairLift v) τ).im) : ℝ) : ℂ) *
        (cexp (2 * π * I * jmob (pairLift v) τ) * conj (Y0 (jmob (pairLift v) τ))))
      (((τ.im ^ 10 / (2 * Real.sqrt τ.im) : ℝ) : ℂ) *
        (pjPlus.hMu0 τ * conj (Y0 τ) + pjPlus.hMu1 τ * conj (Y1 τ))) := by
  have h := hasSum_fib_pjFun hΨ hΨe hΨc hτ
  rw [jdens_congr_left (fun z ↦ pjFun_eq_psiY hτ z), fib_jdens_psiY hτ] at h
  convert h using 2 with v
  have hτ' := im_jmob_pos (pairLift v) hτ
  rw [jdens_congr_left (fun z ↦ seed_eq_psiY _ z), fib_jdens_psiY hτ']
  simp

/-- `Ψ_H = H₀ θ_{1,0} + H₁ θ_{1,1}` is the Jacobi form attached to a plus cusp form `H`. -/
theorem psiY_plus (H : PlusCuspForm (((9 : ℕ) : ℤ) + 1)) :
    psiY H.hMu0 H.hMu1 = (H.toJacobiForm ShimuraKohnen.even_nine_add_one).toFun := by
  funext τ z
  rw [PlusCuspForm.toJacobiForm_toFun, psiY, thZ_zero, thZ_one]
  rfl

/-- **The unfolding identity for a plus cusp form `H` of weight `19/2`**:
`(v^{19/2}/2)(P₀H̄₀ + P₁H̄₁)(τ) = Σ_{(c,d)} [(v^{19/2}/2) e(τ) H̄₀](γτ)`. -/
theorem hasSum_pj_plus (H : PlusCuspForm (((9 : ℕ) : ℤ) + 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun v : Pairs ↦ (((jmob (pairLift v) τ).im ^ 10 /
        (2 * Real.sqrt (jmob (pairLift v) τ).im) : ℝ) : ℂ) *
        (cexp (2 * π * I * jmob (pairLift v) τ) * conj (H.hMu0 (jmob (pairLift v) τ))))
      (((τ.im ^ 10 / (2 * Real.sqrt τ.im) : ℝ) : ℂ) *
        (pjPlus.hMu0 τ * conj (H.hMu0 τ) + pjPlus.hMu1 τ * conj (H.hMu1 τ))) := by
  have e := psiY_plus H
  refine hasSum_pj_components (fun g ↦ ?_) (fun l n τ z ↦ ?_) (fun τ hτ ↦ ?_) hτ
  · rw [e]; exact jLaw_of_jacobiForm _ g
  · rw [e]; exact elliptic_of_jacobiForm _ l n τ z
  · rw [e]; exact continuous_of_jacobiForm _ hτ

end Components

end TauTrack.ShimuraKohnen
