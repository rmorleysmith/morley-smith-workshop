module

public import TauTrack.Braiding.HeatSixteen

/-!
# The monodromy of the semion equation (S76 §1z)

`SemionTheta.lean` proved that the semion characters `χ_μ = θ_{1,μ}/η` solve the
Mathur–Mukhi–Sen equation `ϑ₂ϑ₀χ = (5/576)E₄χ`. This file proves that they span its solutions
and computes how `SL₂(ℤ)` acts on them.

* **The equation as an ODE** (`deriv_deriv_of_solves`): `y″ = (2πi/6)E₂y′ + (2πi)²(5/576)E₄y`.
* **Abel's identity** (`wr_eq_mul_eta_pow`): the Wronskian `W(y₁, y₂) = y₁y₂′ − y₂y₁′` of two
  solutions satisfies `W′ = (2πi/6)E₂W = (η⁴)′/η⁴·W`, so `W = w·η⁴` for a constant `w`.
* **The characters' Wronskian** (`wr_semionChar`, `nW_eq`, `wr_semionChar_eq_pi`):
  `W(χ₀, χ₁) = (2πi/24)·N/η³⁸` with `N = h¹⁰₁h¹²₀ − h¹⁰₀h¹²₁` built from the theta components of
  `φ_{10,1}` and `φ_{12,1}`. Abel makes `N/η⁴²` constant; the `q^{7/4}` coefficient of `N` is
  `1·10 − (−2)·1 = 12` (`nCoef_seven`) and that of `η⁴²` is `1`, so `N = 12η⁴²` and
  `W(χ₀, χ₁) = πi·η⁴`.
* **The solution space** (`solvesSemion_iff`, `semionChar_independent`): the solutions
  holomorphic on `ℍ` are exactly `αχ₀ + βχ₁`, with `α, β` unique.
* **The monodromy** (`semionChar_zero_add_one`, `semionChar_one_add_one`,
  `semionChar_neg_one_div`): `T = diag(e(−1/24), e(5/24))` and `S = (1/√2)[[1, 1], [1, −1]]`,
  the modular data of the semion (`SU(2)₁`, `c = 1`). A solution with `T`-eigenvalue `e(−1/24)`
  is a multiple of `χ₀` (`eq_smul_semionChar_zero`), and likewise for `χ₁`.
-/

@[expose] public section

open Complex ModularForm
open scoped Real

namespace TauTrack.Braiding.SemionMonodromy

open Siegel Siegel.PlusSpace HeatTenTwelve HeatFourteen TauTrack.Hub.CodeTheta Metaplectic
  SerreHeat HeatIndex SemionTheta

/-! ## The equation as an ODE, and Abel's identity -/

/-- `y` is holomorphic on `ℍ` and solves the semion equation `ϑ₂ϑ₀y = (5/576)E₄y` there. -/
def SolvesSemion (y : ℂ → ℂ) : Prop :=
  (∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ y σ) ∧
    ∀ σ : ℂ, 0 < σ.im → serreC 2 (serreC 0 y) σ = 5 / 576 * e4C σ * y σ

/-- The Wronskian `W(f, g) = f g′ − g f′`. -/
noncomputable def wr (f g : ℂ → ℂ) (τ : ℂ) : ℂ := f τ * deriv g τ - g τ * deriv f τ

theorem serreC_zero (y : ℂ → ℂ) : serreC 0 y = fun σ ↦ (2 * π * I)⁻¹ * deriv y σ := by
  funext σ
  simp [serreC]

theorem twoPiI_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp [hπ, I_ne_zero]

/-- On `ℍ` the derivative of a holomorphic function has a derivative. -/
theorem hasDerivAt_deriv {y : ℂ → ℂ} (hy : ∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ y σ)
    {τ : ℂ} (hτ : 0 < τ.im) : HasDerivAt (deriv y) (deriv (deriv y) τ) τ := by
  have hU : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  have hfd : DifferentiableOn ℂ y {t : ℂ | 0 < t.im} :=
    fun t ht ↦ (hy t ht).differentiableWithinAt
  exact (((hfd.deriv hU) τ hτ).differentiableAt (hU.mem_nhds hτ)).hasDerivAt

/-- **The semion equation as an ODE**: `y″ = (2πi/6)E₂y′ + (2πi)²(5/576)E₄y`. -/
theorem deriv_deriv_of_solves {y : ℂ → ℂ} (hy : SolvesSemion y) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (deriv y) τ = 2 * π * I / 6 * E2c τ * deriv y τ +
      (2 * π * I) ^ 2 * (5 / 576) * e4C τ * y τ := by
  have h := hy.2 τ hτ
  rw [serreC_zero, serreC, deriv_const_mul_field'] at h
  have hc := twoPiI_ne_zero
  field_simp at h
  linear_combination h / 6912

/-- The Wronskian of two solutions satisfies `W′ = (2πi/6)E₂W`. -/
theorem hasDerivAt_wr {y₁ y₂ : ℂ → ℂ} (h₁ : SolvesSemion y₁) (h₂ : SolvesSemion y₂) {τ : ℂ}
    (hτ : 0 < τ.im) : HasDerivAt (wr y₁ y₂) (2 * π * I / 6 * E2c τ * wr y₁ y₂ τ) τ := by
  have h := ((h₁.1 τ hτ).hasDerivAt.mul (hasDerivAt_deriv h₂.1 hτ)).sub
    ((h₂.1 τ hτ).hasDerivAt.mul (hasDerivAt_deriv h₁.1 hτ))
  rw [deriv_deriv_of_solves h₁ hτ, deriv_deriv_of_solves h₂ hτ] at h
  convert h using 1
  case e'_8 => rfl
  case e'_9 =>
    rw [wr]
    ring

/-- **Abel's identity**: the Wronskian of two solutions is a constant multiple of `η⁴`, since
`(η⁴)′ = (πi/3)E₂η⁴` has the same logarithmic derivative. -/
theorem wr_eq_mul_eta_pow {y₁ y₂ : ℂ → ℂ} (h₁ : SolvesSemion y₁) (h₂ : SolvesSemion y₂) :
    ∃ w : ℂ, ∀ σ : ℂ, 0 < σ.im → wr y₁ y₂ σ = w * η σ ^ 4 := by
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

/-! ## The Wronskian of the characters -/

theorem wr_congr {f₁ f₂ g₁ g₂ : ℂ → ℂ} (h₁ : ∀ σ : ℂ, 0 < σ.im → f₁ σ = g₁ σ)
    (h₂ : ∀ σ : ℂ, 0 < σ.im → f₂ σ = g₂ σ) {τ : ℂ} (hτ : 0 < τ.im) :
    wr f₁ f₂ τ = wr g₁ g₂ τ := by
  rw [wr, wr, deriv_eq_of_eqOn hτ h₁, deriv_eq_of_eqOn hτ h₂, h₁ τ hτ, h₂ τ hτ]

/-- `W(gf₁, gf₂) = g²W(f₁, f₂)`. -/
theorem wr_mul_left {g f₁ f₂ : ℂ → ℂ} {τ : ℂ} (hg : DifferentiableAt ℂ g τ)
    (h₁ : DifferentiableAt ℂ f₁ τ) (h₂ : DifferentiableAt ℂ f₂ τ) :
    wr (fun σ ↦ g σ * f₁ σ) (fun σ ↦ g σ * f₂ σ) τ = g τ ^ 2 * wr f₁ f₂ τ := by
  rw [wr, wr, deriv_fun_mul hg h₁, deriv_fun_mul hg h₂]
  ring

/-- `h′ = 2πi(ϑ_{19/2}h + (19/24)E₂h)` with `ϑ_{19/2}h^{(10)}_μ = −(1/24)h^{(12)}_μ`. -/
theorem deriv_compTen (μ : ZMod (2 * 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (compTen.comp μ) τ =
      2 * π * I * (-(1 / 24) * compTwelve.comp μ τ + 19 / 24 * E2c τ * compTen.comp μ τ) := by
  have h := serreC_compTen μ hτ
  rw [serreC] at h
  have hinv : (2 * π * I) * (2 * π * I)⁻¹ = 1 := mul_inv_cancel₀ twoPiI_ne_zero
  linear_combination (2 * π * I) * h - deriv (compTen.comp μ) τ * hinv

theorem semionChar_zero_eq {σ : ℂ} (hσ : 0 < σ.im) :
    semionChar 0 σ = (η σ ^ 19)⁻¹ * compTen.comp 1 σ := by
  have hne : η σ ≠ 0 := eta_ne_zero hσ
  rw [semionChar, compTen_one hσ]
  field_simp

theorem semionChar_one_eq {σ : ℂ} (hσ : 0 < σ.im) :
    semionChar 1 σ = (η σ ^ 19)⁻¹ * -compTen.comp 0 σ := by
  have hne : η σ ≠ 0 := eta_ne_zero hσ
  rw [semionChar, compTen_zero hσ]
  field_simp

/-- `N = h¹⁰₁h¹²₀ − h¹⁰₀h¹²₁`, from the theta components of `φ_{10,1}` and `φ_{12,1}`. -/
noncomputable def nW (τ : ℂ) : ℂ :=
  compTen.comp 1 τ * compTwelve.comp 0 τ - compTen.comp 0 τ * compTwelve.comp 1 τ

/-- **`W(χ₀, χ₁) = (2πi/24)·N/η³⁸`.** -/
theorem wr_semionChar {τ : ℂ} (hτ : 0 < τ.im) :
    wr (semionChar 0) (semionChar 1) τ = 2 * π * I / 24 * nW τ / η τ ^ 38 := by
  rw [wr_congr (fun σ hσ ↦ semionChar_zero_eq hσ) (fun σ hσ ↦ semionChar_one_eq hσ) hτ]
  have hg : DifferentiableAt ℂ (fun σ ↦ (η σ ^ 19)⁻¹) τ :=
    (differentiableAt_eta_pow 19 hτ).inv (pow_ne_zero _ (eta_ne_zero hτ))
  have h := wr_mul_left (f₂ := fun σ ↦ -compTen.comp 0 σ) hg
    (compTen.differentiableAt_comp 1 hτ) (compTen.differentiableAt_comp 0 hτ).neg
  rw [h, wr, deriv.fun_neg, deriv_compTen 1 hτ, deriv_compTen 0 hτ, nW]
  have hne : η τ ≠ 0 := eta_ne_zero hτ
  field_simp
  ring

/-! ## `N ≢ 0`: its `q^{7/4}` coefficient is `12` -/

theorem b_compTwelve_disc (μ : ZMod (2 * 1)) (D : ℤ) :
    compTwelve.b μ D =
      if (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 then phiTwelveC0 D else 0 :=
  b_ofJacobi_disc hasSum_jc_phiTwelveC0 cusp_phiTwelveC0 ⟨6, by norm_num⟩ μ D

/-- A `q`-series without terms of non-positive index, summed over `ℕ`. -/
theorem hasSum_qser_nat {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0) {x : ℂ}
    (hx : 0 < x.im) :
    HasSum (fun i : ℕ ↦ b i * cexp (2 * π * I * (i * (((1 : ℕ) : ℂ) * x)))) (qser b x) := by
  have h := hasSum_qser hb hb0 hx
  rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff] at h
  · convert h using 2 with i
    simp
  · intro n hn
    have hn0 : n < 0 := by
      by_contra h'
      exact hn ⟨n.toNat, by simp only [Int.toNat_of_nonneg (not_lt.mp h')]⟩
    simp [hb0 n hn0.le]

/-- The coefficients of `N(4x) = Σ_D c_N(D) e(Dx)`. -/
noncomputable def nCoef (n : ℤ) : ℂ :=
  (∑ i ∈ Finset.range (n.toNat + 1), compTen.b 1 i * compTwelve.b 0 (n - ((1 : ℕ) : ℤ) * i)) -
    ∑ i ∈ Finset.range (n.toNat + 1), compTen.b 0 i * compTwelve.b 1 (n - ((1 : ℕ) : ℤ) * i)

theorem hasSum_nW {x : ℂ} (hx : 0 < x.im) :
    HasSum (fun n : ℤ ↦ nCoef n * cexp (2 * π * I * (n * x))) (nW (4 * x)) := by
  have hc : ∀ (F : CompData 1) μ, F.comp μ (4 * x) = qser (F.b μ) x := fun F μ ↦ by
    simp only [CompData.comp, Nat.cast_one, mul_one]
    congr 1
    ring
  have h1 := hasSum_qmul (L := 1) one_pos (compTwelve.nonpos 0)
    (hasSum_qser_nat (compTen.qsummable 1) (compTen.nonpos 1) hx)
    (hasSum_qser (compTwelve.qsummable 0) (compTwelve.nonpos 0) hx)
  have h2 := hasSum_qmul (L := 1) one_pos (compTwelve.nonpos 1)
    (hasSum_qser_nat (compTen.qsummable 0) (compTen.nonpos 0) hx)
    (hasSum_qser (compTwelve.qsummable 1) (compTwelve.nonpos 1) hx)
  rw [nW, hc, hc, hc, hc]
  convert h1.sub h2 using 1
  funext n
  rw [nCoef, sub_mul]

theorem nCoef_seven : nCoef 7 = 12 := by
  have v0 : (0 : ZMod (2 * 1)).val = 0 := rfl
  have v1 : (1 : ZMod (2 * 1)).val = 1 := rfl
  have t7 : (7 : ℤ).toNat = 7 := rfl
  simp only [nCoef, t7, Finset.sum_range_succ, Finset.sum_range_zero, b_compTen_disc,
    b_compTwelve_disc, v0, v1]
  norm_num [phiC0_three, HeatSixteen.phiC0_four, phiTwelveC0_three, phiTwelveC0_four,
    phiC0_nonpos 0 le_rfl, phiTwelveC0_nonpos 0 le_rfl]

/-! ## The exact Wronskian: `N = 12η⁴²` and `W(χ₀, χ₁) = πi·η⁴` -/

/-- `P(q) = ∏_{n ≥ 1} (1 − qⁿ)⁴²`. -/
noncomputable def etaProd42 (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 42

/-- The Taylor coefficients of `P`. -/
noncomputable def etaCoef42 (j : ℕ) : ℂ := (j.factorial : ℂ)⁻¹ * iteratedDeriv j etaProd42 0

theorem hasSum_etaProd42 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun j : ℕ ↦ etaCoef42 j * q ^ j) (etaProd42 q) := by
  have h := Complex.hasSum_taylorSeries_on_ball (f := etaProd42) (c := 0) (r := 1)
    (differentiableOn_tprod_one_sub_pow_pow 42) (show q ∈ Metric.ball (0 : ℂ) 1 by simpa using hq)
  convert h using 1
  funext j
  simp only [etaCoef42, sub_zero, smul_eq_mul]
  ring

theorem etaCoef42_zero : etaCoef42 0 = 1 := by
  simp [etaCoef42, etaProd42]

theorem eta_pow_42 {τ : ℂ} (hτ : 0 < τ.im) :
    η τ ^ 42 = cexp (7 * π * I * τ / 2) * etaProd42 (cexp (2 * π * I * τ)) := by
  have hq := norm_cexp_two_pi_I_lt_one hτ
  unfold ModularForm.eta etaProd42
  simp only [eta_q_eq_pow]
  have hq24 : Function.Periodic.qParam 24 τ ^ 42 = cexp (7 * π * I * τ / 2) := by
    rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, (multipliable_one_sub_pow hq).tprod_pow 42, hq24]

/-- The coefficients of `η(4x)⁴² = Σ_n e₄₂(n) e(nx)`, supported on `n = 4j + 7`. -/
noncomputable def eta42Coef (n : ℤ) : ℂ :=
  if 7 ≤ n ∧ (n - 7) % 4 = 0 then etaCoef42 ((n - 7) / 4).toNat else 0

theorem hasSum_eta42 {x : ℂ} (hx : 0 < x.im) :
    HasSum (fun n : ℤ ↦ eta42Coef n * cexp (2 * π * I * (n * x))) (η (4 * x) ^ 42) := by
  have h4 : 0 < (4 * x).im := by simp [hx]
  rw [eta_pow_42 h4]
  have h := (hasSum_etaProd42 (norm_cexp_two_pi_I_lt_one h4)).mul_left
    (cexp (7 * π * I * (4 * x) / 2))
  have hg : Function.Injective (fun j : ℕ ↦ (4 * j + 7 : ℤ)) := fun a b hab ↦ by
    simp only at hab
    omega
  rw [← hg.hasSum_iff]
  · convert h using 1
    funext j
    have hc : eta42Coef (4 * j + 7) = etaCoef42 j := by
      rw [eta42Coef, ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        show (4 * (j : ℤ) + 7 - 7) / 4 = (j : ℤ) by omega, Int.toNat_natCast]
    simp only [Function.comp_apply, hc]
    rw [← Complex.exp_natCast_mul, show 2 * π * I * ((((4 * j + 7 : ℤ)) : ℂ) * x) =
      7 * π * I * (4 * x) / 2 + j * (2 * π * I * (4 * x)) by push_cast; ring, Complex.exp_add]
    ring
  · intro n hn
    have hn' : ¬(7 ≤ n ∧ (n - 7) % 4 = 0) := by
      rintro ⟨h1, h2⟩
      apply hn
      refine ⟨((n - 7) / 4).toNat, ?_⟩
      have h0 : 0 ≤ (n - 7) / 4 := by omega
      simp only [Int.toNat_of_nonneg h0]
      omega
    rw [eta42Coef, ite_eq_right_of_eq_false _ _ (eq_false hn'), zero_mul]

theorem solves_semionChar (c : ZMod 2) : SolvesSemion (semionChar c) :=
  ⟨fun _ hσ ↦ differentiableAt_semionChar c hσ, fun _ hσ ↦ serreC_serreC_semionChar c hσ⟩

/-- **`h¹⁰₁h¹²₀ − h¹⁰₀h¹²₁ = 12η⁴²`**: Abel makes `N/η⁴²` constant, and the `q^{7/4}`
coefficients `12` and `1` fix the constant. -/
theorem nW_eq {τ : ℂ} (hτ : 0 < τ.im) : nW τ = 12 * η τ ^ 42 := by
  obtain ⟨w, hw⟩ := wr_eq_mul_eta_pow (solves_semionChar 0) (solves_semionChar 1)
  have hN : ∀ σ : ℂ, 0 < σ.im → nW σ = 24 * w / (2 * π * I) * η σ ^ 42 := by
    intro σ hσ
    have h := hw σ hσ
    rw [wr_semionChar hσ, div_eq_iff (pow_ne_zero 38 (eta_ne_zero hσ))] at h
    have hc := twoPiI_ne_zero
    field_simp
    linear_combination 24 * h
  set c := 24 * w / (2 * π * I)
  have hs : ∀ x : ℂ, 0 < x.im →
      HasSum (fun n : ℤ ↦ (c * eta42Coef n) * cexp (2 * π * I * (n * x))) (nW (4 * x)) := by
    intro x hx
    rw [hN (4 * x) (by simp [hx])]
    convert (hasSum_eta42 hx).mul_left c using 1
    funext n
    ring
  have h7 := coef_eq_of_hasSum_one (g := fun x ↦ nW (4 * x)) (fun x hx ↦ hasSum_nW hx) hs 7
  have he : eta42Coef 7 = 1 := by simp [eta42Coef, etaCoef42_zero]
  rw [nCoef_seven, he, mul_one] at h7
  rw [hN τ hτ, ← h7]

/-- **`W(χ₀, χ₁) = πi·η⁴`**: with `D = q d/dq`, `χ₀Dχ₁ − χ₁Dχ₀ = η⁴/2`. -/
theorem wr_semionChar_eq_pi {τ : ℂ} (hτ : 0 < τ.im) :
    wr (semionChar 0) (semionChar 1) τ = π * I * η τ ^ 4 := by
  rw [wr_semionChar hτ, nW_eq hτ]
  have hne : η τ ≠ 0 := eta_ne_zero hτ
  field_simp
  ring

/-! ## The solution space -/

/-- The characters' Wronskian is a non-zero multiple of `η⁴`. -/
theorem wr_semionChar_eq : ∃ w : ℂ, w ≠ 0 ∧
    ∀ σ : ℂ, 0 < σ.im → wr (semionChar 0) (semionChar 1) σ = w * η σ ^ 4 :=
  ⟨π * I, by simp [Real.pi_ne_zero, I_ne_zero], fun _ hσ ↦ wr_semionChar_eq_pi hσ⟩

/-- **Every solution is a combination of the characters**: if `ϑ₂ϑ₀y = (5/576)E₄y` on `ℍ`,
then `y = αχ₀ + βχ₁`. -/
theorem semion_solutions {y : ℂ → ℂ} (hy : SolvesSemion y) :
    ∃ α β : ℂ, ∀ σ : ℂ, 0 < σ.im → y σ = α * semionChar 0 σ + β * semionChar 1 σ := by
  obtain ⟨w, hw0, hw⟩ := wr_semionChar_eq
  obtain ⟨a, ha⟩ := wr_eq_mul_eta_pow (solves_semionChar 0) hy
  obtain ⟨b, hb⟩ := wr_eq_mul_eta_pow (solves_semionChar 1) hy
  refine ⟨-b / w, a / w, fun σ hσ ↦ ?_⟩
  have h0 := hw σ hσ
  have h1 := ha σ hσ
  have h2 := hb σ hσ
  simp only [wr] at h0 h1 h2
  have hne : η σ ^ 4 ≠ 0 := pow_ne_zero 4 (eta_ne_zero hσ)
  have key : y σ * w * η σ ^ 4 = (a * semionChar 1 σ - b * semionChar 0 σ) * η σ ^ 4 := by
    linear_combination (-y σ) * h0 + semionChar 1 σ * h1 - semionChar 0 σ * h2
  have key' := mul_right_cancel₀ hne key
  field_simp
  linear_combination key'

/-- **The characters are independent**: `αχ₀ + βχ₁ = 0` on `ℍ` forces `α = β = 0`. -/
theorem semionChar_independent {α β : ℂ}
    (h : ∀ σ : ℂ, 0 < σ.im → α * semionChar 0 σ + β * semionChar 1 σ = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨w, hw0, hw⟩ := wr_semionChar_eq
  have hI : (0 : ℝ) < I.im := by simp
  have hd : α * deriv (semionChar 0) I + β * deriv (semionChar 1) I = 0 := by
    have h' := deriv_eq_of_eqOn (g := fun _ ↦ (0 : ℂ)) hI h
    rw [deriv_const] at h'
    rw [← h', deriv_fun_add ((differentiableAt_semionChar 0 hI).const_mul α)
      ((differentiableAt_semionChar 1 hI).const_mul β),
      deriv_const_mul _ (differentiableAt_semionChar 0 hI),
      deriv_const_mul _ (differentiableAt_semionChar 1 hI)]
  have h0 := h I hI
  have hW := hw I hI
  simp only [wr] at hW
  have hne : w * η I ^ 4 ≠ 0 := mul_ne_zero hw0 (pow_ne_zero 4 (eta_ne_zero hI))
  constructor
  · have hα : α * (w * η I ^ 4) = 0 := by
      rw [← hW]
      linear_combination deriv (semionChar 1) I * h0 - semionChar 1 I * hd
    exact (mul_eq_zero.mp hα).resolve_right hne
  · have hβ : β * (w * η I ^ 4) = 0 := by
      rw [← hW]
      linear_combination semionChar 0 I * hd - deriv (semionChar 0) I * h0
    exact (mul_eq_zero.mp hβ).resolve_right hne

theorem serreC_add_smul (w α β : ℂ) {f g : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℂ f τ)
    (hg : DifferentiableAt ℂ g τ) :
    serreC w (fun σ ↦ α * f σ + β * g σ) τ = α * serreC w f τ + β * serreC w g τ := by
  simp only [serreC]
  rw [deriv_fun_add (hf.const_mul α) (hg.const_mul β), deriv_const_mul _ hf,
    deriv_const_mul _ hg]
  ring

/-- Solutions form a vector space. -/
theorem solves_add_smul {α β : ℂ} {f g y : ℂ → ℂ} (hf : SolvesSemion f) (hg : SolvesSemion g)
    (hy : ∀ σ : ℂ, 0 < σ.im → y σ = α * f σ + β * g σ) : SolvesSemion y := by
  have hU : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨fun σ hσ ↦ (((hf.1 σ hσ).const_mul α).add ((hg.1 σ hσ).const_mul β)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hσ) fun t ht ↦ hy t ht), fun σ hσ ↦ ?_⟩
  have h1 : ∀ t : ℂ, 0 < t.im → serreC 0 y t = 1 * (α * serreC 0 f t + β * serreC 0 g t) := by
    intro t ht
    rw [serreC_congr_smul 0 1 (g := fun s ↦ α * f s + β * g s)
      (fun s hs ↦ by rw [hy s hs, one_mul]) ht, serreC_add_smul 0 α β (hf.1 t ht) (hg.1 t ht)]
  rw [serreC_congr_smul 2 1 (g := fun s ↦ α * serreC 0 f s + β * serreC 0 g s) h1 hσ,
    serreC_add_smul 2 α β (differentiableAt_serreC 0 hf.1 hσ) (differentiableAt_serreC 0 hg.1 hσ),
    hf.2 σ hσ, hg.2 σ hσ, hy σ hσ]
  ring

/-- **The solutions of the semion equation are exactly `αχ₀ + βχ₁`.** -/
theorem solvesSemion_iff {y : ℂ → ℂ} : SolvesSemion y ↔
    ∃ α β : ℂ, ∀ σ : ℂ, 0 < σ.im → y σ = α * semionChar 0 σ + β * semionChar 1 σ :=
  ⟨semion_solutions, fun ⟨_, _, h⟩ ↦ solves_add_smul (solves_semionChar 0) (solves_semionChar 1) h⟩

/-! ## The monodromy: `T` and `S` on the characters -/

theorem cosetTheta_zero_add_one (τ : ℂ) : cosetTheta 0 (τ + 1) = cosetTheta 0 τ := by
  have hc : (((1 + 1 : ℤ)) : ZMod 2) = 0 := by decide
  have h := cosetTheta_eq_lineTheta 1
  rw [hc] at h
  rw [h, h, lineTheta, lineTheta]
  refine tsum_congr fun a ↦ ?_
  rw [show π * I * ((((2 * a + 1 - 1 : ℤ)) : ℂ) ^ 2 / 2) * (τ + 1) =
      π * I * ((((2 * a + 1 - 1 : ℤ)) : ℂ) ^ 2 / 2) * τ + ((a ^ 2 : ℤ) : ℂ) * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem cosetTheta_one_add_one (τ : ℂ) : cosetTheta 1 (τ + 1) = I * cosetTheta 1 τ := by
  have hc : (((0 + 1 : ℤ)) : ZMod 2) = 1 := by decide
  have h := cosetTheta_eq_lineTheta 0
  rw [hc] at h
  rw [h, h, lineTheta, lineTheta, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  rw [show π * I * ((((2 * a + 1 - 0 : ℤ)) : ℂ) ^ 2 / 2) * (τ + 1) =
      π * I * ((((2 * a + 1 - 0 : ℤ)) : ℂ) ^ 2 / 2) * τ + ((a ^ 2 + a : ℤ) : ℂ) * (2 * π * I) +
        π / 2 * I by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_div_two_mul_I]
  ring

/-- **`T` on the vacuum character**: `χ₀(τ + 1) = e(−1/24)χ₀(τ)`. -/
theorem semionChar_zero_add_one (τ : ℂ) :
    semionChar 0 (τ + 1) = cexp (-(2 * π * I / 24)) * semionChar 0 τ := by
  rw [semionChar, semionChar, cosetTheta_zero_add_one, TauCeti.ModularForm.eta_add_one,
    show -(2 * π * I / 24) = -(π * I / 12) by ring, Complex.exp_neg]
  ring

/-- **`T` on the other character**: `χ₁(τ + 1) = e(5/24)χ₁(τ)`, `5/24 = 1/4 − 1/24`. -/
theorem semionChar_one_add_one (τ : ℂ) :
    semionChar 1 (τ + 1) = cexp (2 * π * I * 5 / 24) * semionChar 1 τ := by
  rw [semionChar, semionChar, cosetTheta_one_add_one, TauCeti.ModularForm.eta_add_one,
    show 2 * π * I * 5 / 24 = π / 2 * I + -(π * I / 12) by ring, Complex.exp_add,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  ring

theorem coe_S_smul {τ : ℂ} (hτ : 0 < τ.im) :
    ((ModularGroup.S • (⟨τ, hτ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) = -1 / τ := by
  rw [UpperHalfPlane.modular_S_smul]
  simp [neg_div, inv_neg]

/-- The coset thetas under `τ ↦ −1/τ`, from the length-one case of the code `S`-law. -/
theorem cosetTheta_neg_one_div (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    cosetTheta μ (-1 / τ) = Complex.sqrt (-I * τ) * ((√2 : ℂ)⁻¹ *
      (cosetTheta 0 τ + (if μ = 0 then 1 else -1) * cosetTheta 1 τ)) := by
  have h := wordWeight_cosetTheta_S_smul_cpow (Fin 1) ⟨τ, hτ⟩ (fun _ ↦ μ)
  rw [coe_S_smul hτ] at h
  simp only [wordWeight, Fintype.card_fin, Finset.univ_unique,
    Finset.prod_singleton] at h
  rw [Complex.sqrt]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) μ with rfl | rfl
  · simp only [↓reduceIte] at h ⊢
    rw [h]
    norm_num
  · simp only [(by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte] at h ⊢
    rw [h]
    norm_num
    exact Or.inl (sub_eq_add_neg _ _)

/-- **`S` on the characters**: `χ₀(−1/τ) = (χ₀ + χ₁)/√2` and `χ₁(−1/τ) = (χ₀ − χ₁)/√2`, the
semion's `S = (1/√2)[[1, 1], [1, −1]]`. -/
theorem semionChar_neg_one_div (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    semionChar μ (-1 / τ) =
      (√2 : ℂ)⁻¹ * (semionChar 0 τ + (if μ = 0 then 1 else -1) * semionChar 1 τ) := by
  have hs : Complex.sqrt (-I * τ) ≠ 0 := by
    rw [Ne, Complex.sqrt_eq_zero_iff]
    intro h0
    have hτ0 : τ = 0 := by simpa [I_ne_zero] using h0
    rw [hτ0] at hτ
    simp at hτ
  have hne : η τ ≠ 0 := eta_ne_zero hτ
  rw [semionChar, semionChar, semionChar, cosetTheta_neg_one_div μ hτ,
    TauCeti.ModularForm.eta_neg_one_div hτ, mul_div_mul_left _ _ hs]
  ring

/-- The two `T`-eigenvalues `e(5/24)` and `e(−1/24)` differ (their ratio is `i`). -/
theorem tEigen_ne : cexp (2 * π * I * 5 / 24) ≠ cexp (-(2 * π * I / 24)) := by
  rw [show 2 * π * I * 5 / 24 = π / 2 * I + -(2 * π * I / 24) by ring, Complex.exp_add,
    Complex.exp_pi_div_two_mul_I]
  intro h
  have h1 : (I - 1) * cexp (-(2 * π * I / 24)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have h3 := congrArg Complex.im (sub_eq_zero.mp h2)
    simp at h3
  · exact Complex.exp_ne_zero _ h2

/-- **The vacuum character is fixed by its `T`-eigenvalue**: a solution with
`y(τ + 1) = e(−1/24)y(τ)` is a multiple of `χ₀`. -/
theorem eq_smul_semionChar_zero {y : ℂ → ℂ} (hy : SolvesSemion y)
    (hT : ∀ σ : ℂ, 0 < σ.im → y (σ + 1) = cexp (-(2 * π * I / 24)) * y σ) :
    ∃ α : ℂ, ∀ σ : ℂ, 0 < σ.im → y σ = α * semionChar 0 σ := by
  obtain ⟨α, β, h⟩ := semion_solutions hy
  have hz : ∀ σ : ℂ, 0 < σ.im → 0 * semionChar 0 σ +
      β * (cexp (2 * π * I * 5 / 24) - cexp (-(2 * π * I / 24))) * semionChar 1 σ = 0 := by
    intro σ hσ
    have hσ1 : 0 < (σ + 1).im := by simpa using hσ
    have h' := hT σ hσ
    rw [h (σ + 1) hσ1, h σ hσ, semionChar_zero_add_one, semionChar_one_add_one] at h'
    linear_combination h'
  have hβ := (semionChar_independent hz).2
  have hβ0 : β = 0 :=
    (mul_eq_zero.mp hβ).resolve_right fun h0 ↦ tEigen_ne (sub_eq_zero.mp h0)
  exact ⟨α, fun σ hσ ↦ by rw [h σ hσ, hβ0]; ring⟩

/-- A solution with `y(τ + 1) = e(5/24)y(τ)` is a multiple of `χ₁`. -/
theorem eq_smul_semionChar_one {y : ℂ → ℂ} (hy : SolvesSemion y)
    (hT : ∀ σ : ℂ, 0 < σ.im → y (σ + 1) = cexp (2 * π * I * 5 / 24) * y σ) :
    ∃ β : ℂ, ∀ σ : ℂ, 0 < σ.im → y σ = β * semionChar 1 σ := by
  obtain ⟨α, β, h⟩ := semion_solutions hy
  have hz : ∀ σ : ℂ, 0 < σ.im →
      α * (cexp (-(2 * π * I / 24)) - cexp (2 * π * I * 5 / 24)) * semionChar 0 σ +
        0 * semionChar 1 σ = 0 := by
    intro σ hσ
    have hσ1 : 0 < (σ + 1).im := by simpa using hσ
    have h' := hT σ hσ
    rw [h (σ + 1) hσ1, h σ hσ, semionChar_zero_add_one, semionChar_one_add_one] at h'
    linear_combination h'
  have hα := (semionChar_independent hz).1
  have hα0 : α = 0 :=
    (mul_eq_zero.mp hα).resolve_right fun h0 ↦ tEigen_ne (sub_eq_zero.mp h0).symm
  exact ⟨β, fun σ hσ ↦ by rw [h σ hσ, hα0]; ring⟩

end TauTrack.Braiding.SemionMonodromy
