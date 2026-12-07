import TauTrack.Braiding.SemionMonodromy

/-!
# The Mathur–Mukhi–Sen family, and `E₈` at `c = 8` (S76 §1aa)

`SemionMonodromy.lean` treated the equation `ϑ₂ϑ₀y = (5/576)E₄y` (`c = 1`). This file treats
the whole family `ϑ₂ϑ₀y = λE₄y` and then its member `c = 8`, `λ = 1/6`.

* **The family as an ODE** (`deriv_deriv_of_solvesMMS`, `wr_eq_mul_eta_pow`): for every `λ`,
  `y″ = (2πi/6)E₂y′ + (2πi)²λE₄y`, and the Wronskian of two solutions is `w·η⁴`.
* **The indicial roots** (`indicial_eq`): for `λ = c(c + 4)/576` the exponents `q^x` allowed at
  `i∞` are `x₀ = −c/24` and `x₁ = (c + 4)/24`; `x₀ + x₁ = 1/6`, the exponent of `η⁴`.
* **The `T`-eigenvalue law** (`wr_add_one`, `wr_eq_zero_of_eigen`): if `y₁, y₂` are
  `T`-eigenfunctions with eigenvalues `ε₁, ε₂`, then `W(τ + 1) = ε₁ε₂W(τ)`; since
  `η⁴(τ + 1) = e(1/6)η⁴(τ)`, either `ε₁ε₂ = e(1/6)` or `W ≡ 0`.
* **Dependence** (`eq_smul_of_wr_eq_zero`): `W ≡ 0` on `ℍ` and `y₁ ≢ 0` give `y₂ = c·y₁` on
  `ℍ` (a ball where `y₁ ≠ 0`, then the identity theorem).
* **`E₈`** (`solvesMMS_e8Char`, `e8Char_add_one`, `e8Char_neg_one_div`, `e8Char_cube`,
  `eq_smul_e8Char`, `eigen_eq_neg_one`): `χ = E₄/η⁸` (`= θ_{E₈}/η⁸`, `e8Char_eq_theta`) solves
  `ϑ₂ϑ₀χ = (1/6)E₄χ`, has `χ(τ + 1) = e(−1/3)χ(τ)` and `χ(−1/τ) = χ(τ)`, and
  `χ³ = E₄³/η²⁴` (Klein's `j`). Its `T`-eigenline is `ℂχ`; any solution that is a
  `T`-eigenfunction and not a multiple of `χ` has eigenvalue `−1 = e(1/2)`, the exponent
  `x₁ = 1/2`. (That second solution, `q^{1/2}(1 + (228/11)q + …)`, is not integral:
  `scripts/numerics/mms_family_check.py`.)
-/

open Complex ModularForm
open scoped Real Topology MatrixGroups

namespace TauTrack.Braiding.MMSFamily

open Siegel HeatFourteen SerreHeat HeatIndex SemionTheta SemionMonodromy

/-! ## The family as an ODE, and Abel's identity -/

/-- `y` is holomorphic on `ℍ` and solves `ϑ₂ϑ₀y = λE₄y` there. -/
def SolvesMMS (lam : ℂ) (y : ℂ → ℂ) : Prop :=
  (∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ y σ) ∧
    ∀ σ : ℂ, 0 < σ.im → serreC 2 (serreC 0 y) σ = lam * e4C σ * y σ

/-- The semion equation is the member `c = 1`, `λ = 5/576 = 1·5/576`. -/
theorem solvesSemion_iff_solvesMMS {y : ℂ → ℂ} : SolvesSemion y ↔ SolvesMMS (5 / 576) y :=
  Iff.rfl

/-- **The equation as an ODE**: `y″ = (2πi/6)E₂y′ + (2πi)²λE₄y`. -/
theorem deriv_deriv_of_solvesMMS {lam : ℂ} {y : ℂ → ℂ} (hy : SolvesMMS lam y) {τ : ℂ}
    (hτ : 0 < τ.im) :
    deriv (deriv y) τ = 2 * π * I / 6 * E2c τ * deriv y τ +
      (2 * π * I) ^ 2 * lam * e4C τ * y τ := by
  have h := hy.2 τ hτ
  rw [serreC_zero, serreC, deriv_const_mul_field'] at h
  have hinv : (2 * π * I) * (2 * π * I)⁻¹ = 1 := mul_inv_cancel₀ twoPiI_ne_zero
  linear_combination (2 * π * I) ^ 2 * h -
    ((1 + (2 * π * I) * (2 * π * I)⁻¹) * deriv (deriv y) τ -
      2 * π * I / 6 * E2c τ * deriv y τ) * hinv

/-- The Wronskian of two solutions satisfies `W′ = (2πi/6)E₂W`, whatever `λ` is. -/
theorem hasDerivAt_wr {lam : ℂ} {y₁ y₂ : ℂ → ℂ} (h₁ : SolvesMMS lam y₁)
    (h₂ : SolvesMMS lam y₂) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (wr y₁ y₂) (2 * π * I / 6 * E2c τ * wr y₁ y₂ τ) τ := by
  have h := ((h₁.1 τ hτ).hasDerivAt.mul (hasDerivAt_deriv h₂.1 hτ)).sub
    ((h₂.1 τ hτ).hasDerivAt.mul (hasDerivAt_deriv h₁.1 hτ))
  rw [deriv_deriv_of_solvesMMS h₁ hτ, deriv_deriv_of_solvesMMS h₂ hτ] at h
  convert h using 1
  case e'_8 => rfl
  case e'_9 =>
    rw [wr]
    ring

/-- **Abel's identity for the family**: the Wronskian of two solutions is `w·η⁴`. -/
theorem wr_eq_mul_eta_pow {lam : ℂ} {y₁ y₂ : ℂ → ℂ} (h₁ : SolvesMMS lam y₁)
    (h₂ : SolvesMMS lam y₂) : ∃ w : ℂ, ∀ σ : ℂ, 0 < σ.im → wr y₁ y₂ σ = w * η σ ^ 4 := by
  have hU : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : ∀ σ : ℂ, 0 < σ.im → HasDerivAt (fun t ↦ wr y₁ y₂ t / η t ^ 4) 0 σ := by
    intro σ hσ
    have hE : HasDerivAt (fun t ↦ η t ^ 4)
        ((4 : ℕ) * η σ ^ (4 - 1) * (π * I / 12 * E2c σ * η σ)) σ := (hasDerivAt_eta hσ).pow 4
    have hne : η σ ^ 4 ≠ 0 := pow_ne_zero 4 (eta_ne_zero hσ)
    convert (hasDerivAt_wr h₁ h₂ hσ).div hE hne using 1
    field_simp
    ring
  obtain ⟨w, hw⟩ := hU.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun σ hσ ↦ (hd σ hσ).differentiableAt.differentiableWithinAt)
    (fun σ hσ ↦ (hd σ hσ).deriv)
  refine ⟨w, fun σ hσ ↦ ?_⟩
  have := hw σ hσ
  have hne : η σ ^ 4 ≠ 0 := pow_ne_zero 4 (eta_ne_zero hσ)
  rw [div_eq_iff hne] at this
  exact this

/-- **The indicial roots**: for `λ = c(c + 4)/576`, `x² − x/6 − λ = (x + c/24)(x − (c + 4)/24)`;
the roots `−c/24` and `(c + 4)/24` add to `1/6`, the exponent of `η⁴ = q^{1/6}(1 − …)`. -/
theorem indicial_eq (c x : ℂ) :
    x ^ 2 - x / 6 - c * (c + 4) / 576 = (x - -c / 24) * (x - (c + 4) / 24) := by
  ring

theorem indicial_sum (c : ℂ) : -c / 24 + (c + 4) / 24 = 1 / 6 := by
  ring

/-! ## `T`-eigenfunctions -/

/-- The derivative of a `T`-eigenfunction is one, with the same eigenvalue. -/
theorem deriv_add_one {y : ℂ → ℂ} {ε : ℂ} (hT : ∀ σ : ℂ, 0 < σ.im → y (σ + 1) = ε * y σ)
    {τ : ℂ} (hτ : 0 < τ.im) : deriv y (τ + 1) = ε * deriv y τ := by
  rw [← deriv_comp_add_const, deriv_eq_of_eqOn (g := fun σ ↦ ε * y σ) hτ hT,
    deriv_const_mul_field']

/-- **`W(τ + 1) = ε₁ε₂W(τ)`** for `T`-eigenfunctions with eigenvalues `ε₁, ε₂`. -/
theorem wr_add_one {y₁ y₂ : ℂ → ℂ} {ε₁ ε₂ : ℂ}
    (hT₁ : ∀ σ : ℂ, 0 < σ.im → y₁ (σ + 1) = ε₁ * y₁ σ)
    (hT₂ : ∀ σ : ℂ, 0 < σ.im → y₂ (σ + 1) = ε₂ * y₂ σ) {τ : ℂ} (hτ : 0 < τ.im) :
    wr y₁ y₂ (τ + 1) = ε₁ * ε₂ * wr y₁ y₂ τ := by
  rw [wr, wr, hT₁ τ hτ, hT₂ τ hτ, deriv_add_one hT₁ hτ, deriv_add_one hT₂ hτ]
  ring

/-- `η⁴(τ + 1) = e(1/6)η⁴(τ)`. -/
theorem eta_pow_four_add_one (τ : ℂ) :
    η (τ + 1) ^ 4 = cexp (2 * π * I / 6) * η τ ^ 4 := by
  rw [TauCeti.ModularForm.eta_add_one, mul_pow, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- **The eigenvalue law**: two solutions that are `T`-eigenfunctions with `ε₁ε₂ ≠ e(1/6)`
have zero Wronskian on `ℍ`. -/
theorem wr_eq_zero_of_eigen {lam : ℂ} {y₁ y₂ : ℂ → ℂ} (h₁ : SolvesMMS lam y₁)
    (h₂ : SolvesMMS lam y₂) {ε₁ ε₂ : ℂ} (hT₁ : ∀ σ : ℂ, 0 < σ.im → y₁ (σ + 1) = ε₁ * y₁ σ)
    (hT₂ : ∀ σ : ℂ, 0 < σ.im → y₂ (σ + 1) = ε₂ * y₂ σ)
    (hε : ε₁ * ε₂ ≠ cexp (2 * π * I / 6)) : ∀ σ : ℂ, 0 < σ.im → wr y₁ y₂ σ = 0 := by
  obtain ⟨w, hw⟩ := wr_eq_mul_eta_pow h₁ h₂
  have hI : (0 : ℝ) < (I : ℂ).im := by simp
  have h := wr_add_one hT₁ hT₂ hI
  have hI1 : 0 < (I + 1).im := by simp
  rw [hw _ hI1, hw _ hI, eta_pow_four_add_one] at h
  have h' : w * (cexp (2 * π * I / 6) - ε₁ * ε₂) * η I ^ 4 = 0 := by linear_combination h
  have hw0 : w = 0 := by
    rcases mul_eq_zero.mp h' with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact h0
      · exact absurd (sub_eq_zero.mp h0).symm hε
    · exact absurd h0 (pow_ne_zero 4 (eta_ne_zero hI))
  intro σ hσ
  rw [hw σ hσ, hw0, zero_mul]

/-! ## Dependence -/

/-- **`W ≡ 0` forces proportionality**: if `y₁, y₂` are holomorphic on `ℍ` with zero Wronskian
there and `y₁(σ₀) ≠ 0` at one point, then `y₂ = c·y₁` on `ℍ`. -/
theorem eq_smul_of_wr_eq_zero {y₁ y₂ : ℂ → ℂ}
    (h₁ : ∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ y₁ σ)
    (h₂ : ∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ y₂ σ)
    (hW : ∀ σ : ℂ, 0 < σ.im → wr y₁ y₂ σ = 0) {σ₀ : ℂ} (hσ₀ : 0 < σ₀.im) (hne : y₁ σ₀ ≠ 0) :
    ∃ c : ℂ, ∀ σ : ℂ, 0 < σ.im → y₂ σ = c * y₁ σ := by
  set U : Set ℂ := {t : ℂ | 0 < t.im} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hc₁ : ContinuousOn y₁ U := fun t ht ↦ (h₁ t ht).continuousAt.continuousWithinAt
  have hV : IsOpen (U ∩ y₁ ⁻¹' {0}ᶜ) := hc₁.isOpen_inter_preimage hU isOpen_compl_singleton
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV σ₀ ⟨hσ₀, hne⟩
  -- on the ball, `y₂/y₁` has derivative `W/y₁² = 0`
  have hd : ∀ t ∈ Metric.ball σ₀ r, HasDerivAt (fun s ↦ y₂ s / y₁ s) 0 t := by
    intro t ht
    obtain ⟨htU, ht0⟩ := hball ht
    have ht0' : y₁ t ≠ 0 := ht0
    convert (h₂ t htU).hasDerivAt.div (h₁ t htU).hasDerivAt ht0' using 1
    have := hW t htU
    rw [wr] at this
    field_simp
    linear_combination -this
  obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball σ₀ r).isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv)
  refine ⟨c, fun σ hσ ↦ ?_⟩
  -- the identity theorem for `y₂ − c·y₁`
  have hf : AnalyticOnNhd ℂ (fun s ↦ y₂ s - c * y₁ s) U := by
    refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) hU
    exact ((h₂ t ht).sub ((h₁ t ht).const_mul c)).differentiableWithinAt
  have hev : (fun s ↦ y₂ s - c * y₁ s) =ᶠ[𝓝 σ₀] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with t ht
    have h0 : y₁ t ≠ 0 := (hball ht).2
    have := hc t ht
    rw [div_eq_iff h0] at this
    simp [this]
  have := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hσ₀ hev hσ
  simpa [sub_eq_zero] using this

/-- **The eigenline lemma**: two solutions with the same `T`-eigenvalue `ε`, `ε² ≠ e(1/6)`, are
proportional (given that the first one is not identically zero). -/
theorem eq_smul_of_eigen {lam : ℂ} {y₁ y₂ : ℂ → ℂ} (h₁ : SolvesMMS lam y₁)
    (h₂ : SolvesMMS lam y₂) {ε : ℂ} (hT₁ : ∀ σ : ℂ, 0 < σ.im → y₁ (σ + 1) = ε * y₁ σ)
    (hT₂ : ∀ σ : ℂ, 0 < σ.im → y₂ (σ + 1) = ε * y₂ σ) (hε : ε * ε ≠ cexp (2 * π * I / 6))
    {σ₀ : ℂ} (hσ₀ : 0 < σ₀.im) (hne : y₁ σ₀ ≠ 0) :
    ∃ c : ℂ, ∀ σ : ℂ, 0 < σ.im → y₂ σ = c * y₁ σ :=
  eq_smul_of_wr_eq_zero h₁.1 h₂.1 (wr_eq_zero_of_eigen h₁ h₂ hT₁ hT₂ hε) hσ₀ hne

/-! ## `E₈`: the member `c = 8` -/

/-- The `E₈` character `χ = E₄/η⁸ = q^{−1/3}(1 + 248q + 4124q² + …)`. -/
noncomputable def e8Char (τ : ℂ) : ℂ := e4C τ / η τ ^ 8

open LatticeJacobi in
/-- `χ = θ_{E₈}/η⁸`: the theta series of `E₈` at `z = 0` is `E₄` (`JacobiFourOne`). -/
theorem e8Char_eq_theta {τ : ℂ} (hτ : 0 < τ.im) :
    e8Char τ = fjCoeff (thetaModularForm (n := Fin 2) isEven_e8 isUnimodular_e8
      JacobiFourOne.finrank_e8Space_eq) 0 τ 0 / η τ ^ 8 := by
  rw [e8Char, JacobiFourOne.fjCoeff_zero_thetaE8 hτ, e4C_of_im_pos hτ]

theorem differentiableAt_e8Char {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ e8Char τ :=
  (differentiableAt_e4C hτ).div (differentiableAt_eta_pow 8 hτ)
    (pow_ne_zero 8 (eta_ne_zero hτ))

theorem e4C_eq_eta_mul {σ : ℂ} (hσ : 0 < σ.im) : e4C σ = η σ ^ 8 * e8Char σ := by
  have hne : η σ ≠ 0 := eta_ne_zero hσ
  rw [e8Char]
  field_simp

/-- `ϑ₀χ = −E₆/(3η⁸)`, from Ramanujan's `ϑ₄E₄ = −E₆/3`. -/
theorem serreC_zero_e8Char {σ : ℂ} (hσ : 0 < σ.im) :
    η σ ^ 8 * serreC 0 e8Char σ = -(1 / 3) * HeatSixteen.e6C σ := by
  have h := serreC_eta_pow_mul 8 0 hσ (differentiableAt_e8Char hσ)
  rw [show (0 : ℂ) + ((8 : ℕ) : ℂ) / 2 = 4 by norm_num] at h
  have h4 : serreC 4 e4C σ = 1 * serreC 4 (fun t ↦ η t ^ 8 * e8Char t) σ :=
    serreC_congr_smul 4 1 (fun t ht ↦ by rw [one_mul, e4C_eq_eta_mul ht]) hσ
  rw [← h, ← HeatSixteen.serreC_e4C hσ, h4, one_mul]

/-- **`χ = E₄/η⁸` solves the `c = 8` equation** `ϑ₂ϑ₀χ = (1/6)E₄χ`: with `ϑ₆ϑ₄E₄ = E₄²/6`. -/
theorem solvesMMS_e8Char : SolvesMMS (1 / 6) e8Char := by
  refine ⟨fun σ hσ ↦ differentiableAt_e8Char hσ, fun σ hσ ↦ ?_⟩
  have hd : ∀ t : ℂ, 0 < t.im → DifferentiableAt ℂ (serreC 0 e8Char) t :=
    fun t ht ↦ differentiableAt_serreC 0 (fun s hs ↦ differentiableAt_e8Char hs) ht
  have h := serreC_eta_pow_mul 8 2 hσ (hd σ hσ)
  rw [show (2 : ℂ) + ((8 : ℕ) : ℂ) / 2 = 6 by norm_num] at h
  have h6 : serreC 6 (fun t ↦ η t ^ 8 * serreC 0 e8Char t) σ =
      -(1 / 3) * serreC 6 HeatSixteen.e6C σ :=
    serreC_congr_smul 6 (-(1 / 3)) (fun t ht ↦ serreC_zero_e8Char ht) hσ
  rw [HeatSixteen.serreC_e6C hσ, h] at h6
  have hne : η σ ^ 8 ≠ 0 := pow_ne_zero 8 (eta_ne_zero hσ)
  rw [e4C_eq_eta_mul hσ] at h6
  apply mul_left_cancel₀ hne
  rw [h6, e4C_eq_eta_mul hσ]
  ring

/-- `E₄(τ + 1) = E₄(τ)`. -/
theorem e4C_add_one (τ : ℂ) : e4C (τ + 1) = e4C τ := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex (E₄ : ModularForm 𝒮ℒ 4)
    one_mem_strictPeriods_SL τ
  simpa [Function.comp, e4C] using hp

/-- `E₄(−1/τ) = τ⁴E₄(τ)` (TauCeti's `comp_ofComplex_S_transform`). -/
theorem e4C_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) : e4C (-1 / τ) = τ ^ 4 * e4C τ := by
  have hS : ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨ModularGroup.S, rfl⟩
  have h4 := TauCeti.ModularForm.comp_ofComplex_S_transform (E₄ : ModularForm 𝒮ℒ 4) hS hτ
  simpa [Function.comp, e4C] using h4

/-- **`T` on the `E₈` character**: `χ(τ + 1) = e(−1/3)χ(τ)`. -/
theorem e8Char_add_one (τ : ℂ) : e8Char (τ + 1) = cexp (-(2 * π * I / 3)) * e8Char τ := by
  rw [e8Char, e8Char, e4C_add_one, TauCeti.ModularForm.eta_add_one, mul_pow,
    ← Complex.exp_natCast_mul,
    show -(2 * π * I / 3) = -(((8 : ℕ) : ℂ) * (π * I / 12)) by push_cast; ring, Complex.exp_neg]
  field_simp

/-- **`S` on the `E₈` character**: `χ(−1/τ) = χ(τ)`. -/
theorem e8Char_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) : e8Char (-1 / τ) = e8Char τ := by
  have hη : η (-1 / τ) ^ 8 = τ ^ 4 * η τ ^ 8 := by
    rw [show η (-1 / τ) ^ 8 = (η (-1 / τ) ^ 2) ^ 4 by ring,
      TauCeti.ModularForm.eta_neg_one_div_sq hτ]
    have hI4 : (-I) ^ 4 = (1 : ℂ) := by
      rw [neg_pow, I_pow_four]
      norm_num
    linear_combination τ ^ 4 * η τ ^ 8 * hI4
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [e8Char, e8Char, e4C_neg_one_div hτ, hη, mul_div_mul_left _ _ (pow_ne_zero 4 hτ0)]

/-- **`χ³ = E₄³/η²⁴`**, Klein's `j = E₄³/Δ` with `Δ = η²⁴`. -/
theorem e8Char_cube (τ : ℂ) : e8Char τ ^ 3 = e4C τ ^ 3 / η τ ^ 24 := by
  rw [e8Char, div_pow, ← pow_mul]

/-- `e(−1/3)² ≠ e(1/6)`: the exponents `−2/3` and `1/6` differ mod `1`. -/
theorem eigen_e8_ne :
    cexp (-(2 * π * I / 3)) * cexp (-(2 * π * I / 3)) ≠ cexp (2 * π * I / 6) := by
  rw [← Complex.exp_add]
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h1 : ((n : ℂ) * 6 + 5) * (2 * π * I) = 0 := by linear_combination -6 * hn
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have h3 : ((n * 6 + 5 : ℤ) : ℂ) = 0 := by push_cast; exact h2
    have h4 : n * 6 + 5 = 0 := by exact_mod_cast h3
    omega
  · exact twoPiI_ne_zero h2

/-- `E₄` does not vanish identically on `ℍ`. -/
theorem exists_e4C_ne_zero : ∃ σ : ℂ, 0 < σ.im ∧ e4C σ ≠ 0 := by
  by_contra h
  push Not at h
  apply EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by decide)
  ext z
  have := h z z.im_pos
  rw [e4C_of_im_pos z.im_pos] at this
  simpa using this

/-- **The `E₈` eigenline**: a solution of the `c = 8` equation with `y(τ + 1) = e(−1/3)y(τ)`
is a multiple of `χ = E₄/η⁸`. -/
theorem eq_smul_e8Char {y : ℂ → ℂ} (hy : SolvesMMS (1 / 6) y)
    (hT : ∀ σ : ℂ, 0 < σ.im → y (σ + 1) = cexp (-(2 * π * I / 3)) * y σ) :
    ∃ c : ℂ, ∀ σ : ℂ, 0 < σ.im → y σ = c * e8Char σ := by
  obtain ⟨σ₀, hσ₀, hne⟩ := exists_e4C_ne_zero
  have hχ : e8Char σ₀ ≠ 0 := div_ne_zero hne (pow_ne_zero 8 (eta_ne_zero hσ₀))
  exact eq_smul_of_eigen solvesMMS_e8Char hy (fun σ _ ↦ e8Char_add_one σ) hT eigen_e8_ne hσ₀ hχ

/-- **The other exponent is `1/2`**: a solution of the `c = 8` equation that is a
`T`-eigenfunction, `y(τ + 1) = εy(τ)`, and not a multiple of `χ`, has `ε = −1 = e(1/2)`. -/
theorem eigen_eq_neg_one {y : ℂ → ℂ} (hy : SolvesMMS (1 / 6) y) {ε : ℂ}
    (hT : ∀ σ : ℂ, 0 < σ.im → y (σ + 1) = ε * y σ)
    (hind : ¬ ∃ c : ℂ, ∀ σ : ℂ, 0 < σ.im → y σ = c * e8Char σ) : ε = -1 := by
  obtain ⟨σ₀, hσ₀, hne⟩ := exists_e4C_ne_zero
  have hχ : e8Char σ₀ ≠ 0 := div_ne_zero hne (pow_ne_zero 8 (eta_ne_zero hσ₀))
  by_contra hε
  apply hind
  refine eq_smul_of_wr_eq_zero solvesMMS_e8Char.1 hy.1 (wr_eq_zero_of_eigen solvesMMS_e8Char hy
    (fun σ _ ↦ e8Char_add_one σ) hT fun h ↦ hε ?_) hσ₀ hχ
  -- `e(−1/3)ε = e(1/6)` gives `ε = e(1/2) = −1`
  have h1 : ε = cexp (2 * π * I / 6) * cexp (2 * π * I / 3) := by
    have := congrArg (· * cexp (2 * π * I / 3)) h
    rw [← this, mul_comm (cexp _) ε, mul_assoc, ← Complex.exp_add,
      show -(2 * π * I / 3) + 2 * π * I / 3 = 0 by ring, Complex.exp_zero, mul_one]
  rw [h1, ← Complex.exp_add, show 2 * π * I / 6 + 2 * π * I / 3 = π * I by ring,
    Complex.exp_pi_mul_I]

end TauTrack.Braiding.MMSFamily
