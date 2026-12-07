import TauTrack.Braiding.MMSFamily

/-!
# The duality `c ↔ 8 − c` of the MMS family, and `E₇` at `c = 7` (S76 §1ab)

`MMSFamily.lean` set up `ϑ₂ϑ₀y = λ_c E₄y`, `λ_c = c(c + 4)/576`, and solved it at `c = 8` by
`χ_{E₈} = E₄/η⁸`. This file finds a differential operator between the members `c` and `8 − c`
and uses it to obtain `E₇` (`c = 7`) from the semion (`c = 1`).

* **The duality operator** (`dualMap`, `solvesMMS_dualMap`):
  `Φ_c u = (24E₄ϑ₀u + cE₆u)/η¹²` sends solutions of the `c`-equation to solutions of the
  `(8 − c)`-equation. Ramanujan's `ϑ₄E₄ = −E₆/3`, `ϑ₆E₆ = −E₄²/2` give
  `ϑ₆(24E₄ϑ₀u + cE₆u) = (c − 8)(E₆ϑ₀u + (c/24)E₄²u)` and then
  `ϑ₈(E₆ϑ₀u + (c/24)E₄²u) = ((c − 12)/576)E₄(24E₄ϑ₀u + cE₆u)`.
* **It is invertible off `c = 0, 8`** (`dualMap_dualMap`, `exists_dualMap_eq`):
  `Φ_{8−c}Φ_c u = c(c − 8)(E₄³ − E₆²)/η²⁴·u = 1728c(c − 8)u` (Mathlib's
  `Δ = (E₄³ − E₆²)/1728` and `Δ = η²⁴`). At `c = 8` the vacuum is the kernel,
  `Φ₈χ_{E₈} = 0` (`dualMap_e8Char`), and a solution with `T`-eigenvalue `−1` goes to a
  constant: `24E₄ϑ₀y + 8E₆y = κη¹²` (`dualMap_eight_eq_const`).
* **It intertwines `SL₂(ℤ)` up to the character of `η⁻¹²`** (`dualMap_add_one`,
  `dualMap_neg_one_div`): `(Φ_c u)(τ + 1) = −Φ_c(u(· + 1))(τ)` and
  `(Φ_c u)(−1/τ) = −Φ_c(u(−1/·))(τ)`.
* **The pairing is `χ_{E₈}`** (`bilinear_dualMap`): for two solutions,
  `u₁Φ_cu₂ − u₂Φ_cu₁ = 24E₄·(2πi)⁻¹W(u₁, u₂)/η¹²`, a constant multiple of `E₄/η⁸` by Abel.
* **`E₇`** (`e7Char0`, `e7Char1`): `χ^{E₇}₀ = Φ₁χ₁/12 = q^{−7/24}(1 + 133q + …)` and
  `χ^{E₇}₁ = −Φ₁χ₀/12 = q^{11/24}(56 + 968q + …)` (the `q`-expansions are calibration:
  `scripts/numerics/mms_family_check.py`). They solve `ϑ₂ϑ₀y = (77/576)E₄y`
  (`solvesMMS_e7Char0`), span its solutions (`e7_solutions`, `e7Char_independent`), have
  `T = diag(e(−7/24), e(11/24))` and `S = (1/√2)[[1, 1], [1, −1]]` (`e7Char0_add_one`,
  `e7Char_neg_one_div`), the modular data of `(E₇)₁`; and
  **`χ_{E₈} = χ^{A₁}₀χ^{E₇}₀ + χ^{A₁}₁χ^{E₇}₁`** (`e8Char_eq_coset`), the coset decomposition
  `A₁ × E₇ ⊂ E₈`, which here is the semion Wronskian `W(χ₀, χ₁) = πiη⁴`.
-/

open Complex ModularForm
open scoped Real Topology MatrixGroups

namespace TauTrack.Braiding.MMSDuality

open Siegel HeatFourteen SerreHeat HeatIndex SemionTheta SemionMonodromy MMSFamily

/-! ## Serre-derivative tools -/

/-- **Leibniz for Serre derivatives**: `ϑ_{a+b}(fg) = (ϑ_a f)g + f(ϑ_b g)`. -/
theorem serreC_mul {w a b : ℂ} (hw : w = a + b) {f g : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℂ f τ) (hg : DifferentiableAt ℂ g τ) :
    serreC w (fun σ ↦ f σ * g σ) τ = serreC a f τ * g τ + f τ * serreC b g τ := by
  simp only [serreC]
  rw [deriv_fun_mul hf hg, hw]
  ring

theorem serreC_congr (w : ℂ) {f g : ℂ → ℂ} (h : ∀ σ : ℂ, 0 < σ.im → f σ = g σ) {τ : ℂ}
    (hτ : 0 < τ.im) : serreC w f τ = serreC w g τ := by
  have h1 := serreC_congr_smul w 1 (f := f) (g := g) (fun σ hσ ↦ by rw [one_mul]; exact h σ hσ) hτ
  rwa [one_mul] at h1

/-- Solutions of `ϑ₂ϑ₀y = λE₄y` form a vector space. -/
theorem solvesMMS_add_smul {lam α β : ℂ} {f g y : ℂ → ℂ} (hf : SolvesMMS lam f)
    (hg : SolvesMMS lam g) (hy : ∀ σ : ℂ, 0 < σ.im → y σ = α * f σ + β * g σ) :
    SolvesMMS lam y := by
  have hU : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨fun σ hσ ↦ (((hf.1 σ hσ).const_mul α).add ((hg.1 σ hσ).const_mul β)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hσ) fun t ht ↦ hy t ht), fun σ hσ ↦ ?_⟩
  have h1 : ∀ t : ℂ, 0 < t.im → serreC 0 y t = α * serreC 0 f t + β * serreC 0 g t := by
    intro t ht
    rw [serreC_congr 0 (g := fun s ↦ α * f s + β * g s) hy ht,
      serreC_add_smul 0 α β (hf.1 t ht) (hg.1 t ht)]
  rw [serreC_congr 2 (g := fun s ↦ α * serreC 0 f s + β * serreC 0 g s) h1 hσ,
    serreC_add_smul 2 α β (differentiableAt_serreC 0 hf.1 hσ) (differentiableAt_serreC 0 hg.1 hσ),
    hf.2 σ hσ, hg.2 σ hσ, hy σ hσ]
  ring

theorem solvesMMS_smul {lam α : ℂ} {f y : ℂ → ℂ} (hf : SolvesMMS lam f)
    (hy : ∀ σ : ℂ, 0 < σ.im → y σ = α * f σ) : SolvesMMS lam y :=
  solvesMMS_add_smul (β := 0) hf hf fun σ hσ ↦ by rw [hy σ hσ]; ring

/-! ## Modular inputs -/

open HeatSixteen in
/-- `E₆(τ + 1) = E₆(τ)`. -/
theorem e6C_add_one (τ : ℂ) : e6C (τ + 1) = e6C τ := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex (E₆ : ModularForm 𝒮ℒ 6)
    one_mem_strictPeriods_SL τ
  simpa [Function.comp, e6C] using hp

open HeatSixteen in
/-- `E₆(−1/τ) = τ⁶E₆(τ)`. -/
theorem e6C_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) : e6C (-1 / τ) = τ ^ 6 * e6C τ := by
  have hS : ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨ModularGroup.S, rfl⟩
  have h6 := TauCeti.ModularForm.comp_ofComplex_S_transform (E₆ : ModularForm 𝒮ℒ 6) hS hτ
  simpa [Function.comp, e6C] using h6

/-- `η¹²(τ + 1) = −η¹²(τ)`. -/
theorem eta_pow_twelve_add_one (τ : ℂ) : η (τ + 1) ^ 12 = -η τ ^ 12 := by
  rw [TauCeti.ModularForm.eta_add_one, mul_pow, ← Complex.exp_natCast_mul,
    show ((12 : ℕ) : ℂ) * (π * I / 12) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  ring

/-- `η¹²(−1/τ) = −τ⁶η¹²(τ)`. -/
theorem eta_pow_twelve_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    η (-1 / τ) ^ 12 = -(τ ^ 6 * η τ ^ 12) := by
  rw [show η (-1 / τ) ^ 12 = (η (-1 / τ) ^ 2) ^ 6 by ring,
    TauCeti.ModularForm.eta_neg_one_div_sq hτ]
  have h6 : (-I) ^ 6 = (-1 : ℂ) := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, neg_sq, I_sq]
    norm_num
  linear_combination τ ^ 6 * η τ ^ 12 * h6

open HeatSixteen in
/-- `E₄³ − E₆² = 1728η²⁴` on `ℍ`: Mathlib's `Δ = (E₄³ − E₆²)/1728`, with `Δ = η²⁴`. -/
theorem e4C_cube_sub_e6C_sq {σ : ℂ} (hσ : 0 < σ.im) :
    e4C σ ^ 3 - e6C σ ^ 2 = 1728 * η σ ^ 24 := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq ⟨σ, hσ⟩
  have hΔ : ModularForm.discriminant ⟨σ, hσ⟩ = η σ ^ 24 := rfl
  rw [hΔ] at h
  rw [e4C_of_im_pos hσ, e6C_of_im_pos hσ]
  linear_combination -1728 * h

/-- The derivative under `τ ↦ −1/τ`: if `u(−1/σ) = g(σ)` on `ℍ`, then `u′(−1/τ) = τ²g′(τ)`. -/
theorem deriv_neg_one_div {u g : ℂ → ℂ} (hu : ∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ u σ)
    (hS : ∀ σ : ℂ, 0 < σ.im → u (-1 / σ) = g σ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv u (-1 / τ) = τ ^ 2 * deriv g τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have him : 0 < (-1 / τ).im := TauCeti.im_neg_one_div_pos hτ
  have hinv : HasDerivAt (fun σ : ℂ ↦ -1 / σ) (1 / τ ^ 2) τ := by
    have h := (hasDerivAt_inv hτ0).neg
    convert h using 1
    · funext σ
      rw [Pi.neg_apply]
      ring
    · ring
  have hc := (hu _ him).hasDerivAt.comp τ hinv
  have hd : deriv (fun σ ↦ u (-1 / σ)) τ = deriv g τ := deriv_eq_of_eqOn hτ hS
  rw [show (fun σ ↦ u (-1 / σ)) = u ∘ fun σ ↦ -1 / σ from rfl, hc.deriv] at hd
  rw [← hd]
  field_simp

/-! ## The duality operator -/

open HeatSixteen in
/-- **The duality operator** `Φ_c u = (24E₄ϑ₀u + cE₆u)/η¹²`. -/
noncomputable def dualMap (c : ℂ) (u : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (24 * e4C τ * serreC 0 u τ + c * e6C τ * u τ) / η τ ^ 12

open HeatSixteen in
theorem differentiableAt_dualMap {c : ℂ} {u : ℂ → ℂ}
    (hu : ∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ u σ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (dualMap c u) τ := by
  unfold dualMap
  exact ((((differentiableAt_const _).mul (differentiableAt_e4C hτ)).mul
    (differentiableAt_serreC 0 hu hτ)).add (((differentiableAt_const _).mul
      (differentiableAt_e6C hτ)).mul (hu τ hτ))).div (differentiableAt_eta_pow 12 hτ)
    (pow_ne_zero 12 (eta_ne_zero hτ))

open HeatSixteen in
theorem eta_mul_dualMap (c : ℂ) (u : ℂ → ℂ) {σ : ℂ} (hσ : 0 < σ.im) :
    η σ ^ 12 * dualMap c u σ = 24 * e4C σ * serreC 0 u σ + c * e6C σ * u σ := by
  have hne : η σ ≠ 0 := eta_ne_zero hσ
  rw [dualMap]
  field_simp

theorem dualMap_smul (c α : ℂ) (f : ℂ → ℂ) (τ : ℂ) :
    dualMap c (fun σ ↦ α * f σ) τ = α * dualMap c f τ := by
  simp only [dualMap, serreC, deriv_const_mul_field']
  ring

/-! ## `Φ_c` is a Rankin–Cohen bracket with `E₄` -/

/-- **The first Rankin–Cohen bracket** on functions on `ℂ`, in complex weights `k`, `l`:
`[f, g]₁ = k·f·Dg − l·g·Df` with `D = (2πi)⁻¹ d/dτ` (the `ℂ`-side companion of
`TauTrack.rankinCohenFun`, which has integer weights on `ℍ`). -/
noncomputable def rankinCohenC (k l : ℂ) (f g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  k * f τ * ((2 * π * I)⁻¹ * deriv g τ) - l * g τ * ((2 * π * I)⁻¹ * deriv f τ)

/-- In Serre derivatives the `E₂` terms cancel: `[f, g]₁ = k·f·ϑ_l g − l·g·ϑ_k f`. -/
theorem rankinCohenC_eq_serreC (k l : ℂ) (f g : ℂ → ℂ) (τ : ℂ) :
    rankinCohenC k l f g τ = k * f τ * serreC l g τ - l * g τ * serreC k f τ := by
  simp only [rankinCohenC, serreC]
  ring

open HeatSixteen in
/-- **`Φ_c u = 6[E₄, e·u]₁/(e·η¹²)`** for any `e` that is Serre-flat of weight `c/2` and
nonzero at `τ` (a branch of `η^c`): the duality is the first Rankin–Cohen bracket with `E₄`,
after turning the character `u` into a form `e·u` of weight `c/2`. -/
theorem dualMap_eq_rankinCohen {c : ℂ} {e u : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (he : DifferentiableAt ℂ e τ) (hu : DifferentiableAt ℂ u τ) (he0 : e τ ≠ 0)
    (hflat : serreC (c / 2) e τ = 0) :
    dualMap c u τ =
      6 * rankinCohenC 4 (c / 2) e4C (fun σ ↦ e σ * u σ) τ / (e τ * η τ ^ 12) := by
  have hη : η τ ≠ 0 := eta_ne_zero hτ
  rw [rankinCohenC_eq_serreC, serreC_mul (a := c / 2) (b := 0) (by ring) he hu, hflat,
    serreC_e4C hτ, dualMap]
  field_simp
  ring

open HeatSixteen in
/-- **`Φ_n u = 6[E₄, ηⁿu]₁/η^{n+12}`** for `n ∈ ℕ` (`ηⁿ` is Serre-flat of weight `n/2`). -/
theorem dualMap_eq_rankinCohen_eta (n : ℕ) {u : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hu : DifferentiableAt ℂ u τ) :
    dualMap n u τ =
      6 * rankinCohenC 4 (n / 2) e4C (fun σ ↦ η σ ^ n * u σ) τ / η τ ^ (n + 12) := by
  have hη : η τ ≠ 0 := eta_ne_zero hτ
  have h := serreC_eta_pow_mul n 0 hτ hu
  rw [zero_add] at h
  rw [rankinCohenC_eq_serreC, h, serreC_e4C hτ, dualMap, pow_add]
  field_simp
  ring

open HeatSixteen in
/-- `ϑ₆(24E₄ϑ₀u + cE₆u) = (c − 8)(E₆ϑ₀u + (c/24)E₄²u)` on solutions of the `c`-equation. -/
theorem serreC_dualNum {c : ℂ} {u : ℂ → ℂ} (hu : SolvesMMS (c * (c + 4) / 576) u) {σ : ℂ}
    (hσ : 0 < σ.im) :
    serreC 6 (fun t ↦ 24 * e4C t * serreC 0 u t + c * e6C t * u t) σ =
      (c - 8) * (e6C σ * serreC 0 u σ + c / 24 * (e4C σ * e4C σ) * u σ) := by
  have hv := differentiableAt_serreC 0 hu.1 hσ
  have h4 := differentiableAt_e4C hσ
  have h6 := differentiableAt_e6C hσ
  rw [serreC_congr 6 (g := fun t ↦ 24 * (e4C t * serreC 0 u t) + c * (e6C t * u t))
      (fun t _ ↦ by ring) hσ,
    serreC_add_smul 6 24 c (f := fun t ↦ e4C t * serreC 0 u t) (g := fun t ↦ e6C t * u t)
      (h4.mul hv) (h6.mul (hu.1 σ hσ)),
    serreC_mul (show (6 : ℂ) = 4 + 2 by norm_num) h4 hv,
    serreC_mul (show (6 : ℂ) = 6 + 0 by norm_num) h6 (hu.1 σ hσ),
    serreC_e4C hσ, serreC_e6C hσ, hu.2 σ hσ]
  ring

open HeatSixteen in
/-- `η¹²ϑ₀Φ_c u = (c − 8)(E₆ϑ₀u + (c/24)E₄²u)`. -/
theorem eta_mul_serreC_dualMap {c : ℂ} {u : ℂ → ℂ} (hu : SolvesMMS (c * (c + 4) / 576) u)
    {σ : ℂ} (hσ : 0 < σ.im) :
    η σ ^ 12 * serreC 0 (dualMap c u) σ =
      (c - 8) * (e6C σ * serreC 0 u σ + c / 24 * (e4C σ * e4C σ) * u σ) := by
  have h := serreC_eta_pow_mul 12 0 hσ (differentiableAt_dualMap (c := c) hu.1 hσ)
  rw [show (0 : ℂ) + ((12 : ℕ) : ℂ) / 2 = 6 by norm_num] at h
  rw [← h, ← serreC_dualNum hu hσ]
  exact serreC_congr 6 (fun t ht ↦ eta_mul_dualMap c u ht) hσ

open HeatSixteen in
/-- **The duality**: `Φ_c` sends solutions of `ϑ₂ϑ₀y = (c(c + 4)/576)E₄y` to solutions of
`ϑ₂ϑ₀y = ((8 − c)(12 − c)/576)E₄y`, the member `8 − c`. -/
theorem solvesMMS_dualMap {c : ℂ} {u : ℂ → ℂ} (hu : SolvesMMS (c * (c + 4) / 576) u) :
    SolvesMMS ((8 - c) * (12 - c) / 576) (dualMap c u) := by
  refine ⟨fun σ hσ ↦ differentiableAt_dualMap hu.1 hσ, fun σ hσ ↦ ?_⟩
  have hd : ∀ t : ℂ, 0 < t.im → DifferentiableAt ℂ (serreC 0 (dualMap c u)) t :=
    fun t ht ↦ differentiableAt_serreC 0 (fun s hs ↦ differentiableAt_dualMap hu.1 hs) ht
  have h := serreC_eta_pow_mul 12 2 hσ (hd σ hσ)
  rw [show (2 : ℂ) + ((12 : ℕ) : ℂ) / 2 = 8 by norm_num] at h
  have h8 : serreC 8 (fun t ↦ η t ^ 12 * serreC 0 (dualMap c u) t) σ = (c - 8) *
      serreC 8 (fun t ↦ e6C t * serreC 0 u t + c / 24 * (e4C t * e4C t) * u t) σ :=
    serreC_congr_smul 8 (c - 8) (fun t ht ↦ eta_mul_serreC_dualMap hu ht) hσ
  have hv := differentiableAt_serreC 0 hu.1 hσ
  have h4 := differentiableAt_e4C hσ
  have h6 := differentiableAt_e6C hσ
  have hψ : serreC 8 (fun t ↦ e6C t * serreC 0 u t + c / 24 * (e4C t * e4C t) * u t) σ =
      (c - 12) / 576 * e4C σ * (24 * e4C σ * serreC 0 u σ + c * e6C σ * u σ) := by
    rw [serreC_congr 8 (g := fun t ↦ 1 * (e6C t * serreC 0 u t) +
        c / 24 * ((e4C t * e4C t) * u t)) (fun t _ ↦ by ring) hσ,
      serreC_add_smul 8 1 (c / 24) (f := fun t ↦ e6C t * serreC 0 u t)
        (g := fun t ↦ (e4C t * e4C t) * u t) (h6.mul hv) ((h4.mul h4).mul (hu.1 σ hσ)),
      serreC_mul (f := e6C) (g := serreC 0 u) (show (8 : ℂ) = 6 + 2 by norm_num) h6 hv,
      serreC_mul (f := fun t ↦ e4C t * e4C t) (g := u) (show (8 : ℂ) = 8 + 0 by norm_num)
        (h4.mul h4) (hu.1 σ hσ),
      serreC_mul (f := e4C) (g := e4C) (show (8 : ℂ) = 4 + 4 by norm_num) h4 h4,
      serreC_e4C hσ, serreC_e6C hσ, hu.2 σ hσ]
    ring
  rw [h8, hψ, ← eta_mul_dualMap c u hσ] at h
  have hne : η σ ^ 12 ≠ 0 := pow_ne_zero 12 (eta_ne_zero hσ)
  apply mul_left_cancel₀ hne
  linear_combination -h

open HeatSixteen in
/-- **The duality is invertible off `c = 0, 8`**: `Φ_{8−c}Φ_c u = 1728c(c − 8)u`. -/
theorem dualMap_dualMap {c : ℂ} {u : ℂ → ℂ} (hu : SolvesMMS (c * (c + 4) / 576) u) {σ : ℂ}
    (hσ : 0 < σ.im) : dualMap (8 - c) (dualMap c u) σ = 1728 * c * (c - 8) * u σ := by
  have hB := eta_mul_serreC_dualMap hu hσ
  have hΦ := eta_mul_dualMap c u hσ
  have hΔ := e4C_cube_sub_e6C_sq hσ
  have hne : η σ ^ 12 ≠ 0 := pow_ne_zero 12 (eta_ne_zero hσ)
  rw [show dualMap (8 - c) (dualMap c u) σ = (24 * e4C σ * serreC 0 (dualMap c u) σ +
      (8 - c) * e6C σ * dualMap c u σ) / η σ ^ 12 from rfl, div_eq_iff hne]
  apply mul_left_cancel₀ hne
  linear_combination 24 * e4C σ * hB + (8 - c) * e6C σ * hΦ + (c - 8) * c * u σ * hΔ

/-- **Every solution of the `(8 − c)`-equation is `Φ_c` of a solution of the `c`-equation**,
for `c ≠ 0, 8`: `y = Φ_c(Φ_{8−c}y/(1728c(c − 8)))`. -/
theorem exists_dualMap_eq {c : ℂ} (hc0 : c ≠ 0) (hc8 : c ≠ 8) {y : ℂ → ℂ}
    (hy : SolvesMMS ((8 - c) * (12 - c) / 576) y) :
    ∃ u : ℂ → ℂ, SolvesMMS (c * (c + 4) / 576) u ∧ ∀ σ : ℂ, 0 < σ.im → y σ = dualMap c u σ := by
  have hy' : SolvesMMS ((8 - c) * ((8 - c) + 4) / 576) y := by
    rw [show (8 - c) * ((8 - c) + 4) / 576 = (8 - c) * (12 - c) / 576 by ring]
    exact hy
  have hz := solvesMMS_dualMap hy'
  rw [show (8 - (8 - c)) * (12 - (8 - c)) / 576 = c * (c + 4) / 576 by ring] at hz
  have hk : (1728 * c * (c - 8) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hc0) (sub_ne_zero.mpr hc8)
  refine ⟨fun σ ↦ (1728 * c * (c - 8))⁻¹ * dualMap (8 - c) y σ,
    solvesMMS_smul hz fun _ _ ↦ rfl, fun σ hσ ↦ ?_⟩
  have h := dualMap_dualMap hy' hσ
  rw [sub_sub_cancel] at h
  have hlin := dualMap_smul c (1728 * c * (c - 8))⁻¹ (dualMap (8 - c) y) σ
  rw [hlin, h]
  field_simp
  ring

open HeatSixteen in
/-- **At `c = 8` the vacuum is the kernel**: `Φ₈χ_{E₈} = (24E₄ϑ₀χ + 8E₆χ)/η¹² = 0`. -/
theorem dualMap_e8Char {σ : ℂ} (hσ : 0 < σ.im) : dualMap 8 e8Char σ = 0 := by
  have h := serreC_zero_e8Char hσ
  have hne : η σ ^ 8 ≠ 0 := pow_ne_zero 8 (eta_ne_zero hσ)
  have hv : serreC 0 e8Char σ = -(1 / 3) * e6C σ / η σ ^ 8 := by
    rw [eq_div_iff hne]
    linear_combination h
  rw [dualMap, hv, e8Char]
  field_simp
  ring

/-! ## Linearity and the `SL₂(ℤ)` action -/

theorem dualMap_congr (c : ℂ) {f g : ℂ → ℂ} (h : ∀ σ : ℂ, 0 < σ.im → f σ = g σ) {τ : ℂ}
    (hτ : 0 < τ.im) : dualMap c f τ = dualMap c g τ := by
  rw [dualMap, dualMap, serreC_congr 0 h hτ, h τ hτ]

theorem dualMap_add_smul (c α β : ℂ) {f g : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℂ f τ)
    (hg : DifferentiableAt ℂ g τ) :
    dualMap c (fun σ ↦ α * f σ + β * g σ) τ = α * dualMap c f τ + β * dualMap c g τ := by
  rw [dualMap, dualMap, dualMap, serreC_add_smul 0 α β hf hg]
  ring

open HeatSixteen in
/-- **`T` through the duality**: if `u(σ + 1) = g(σ)` on `ℍ`, then
`(Φ_c u)(τ + 1) = −(Φ_c g)(τ)`; the sign is `η⁻¹²(τ + 1)/η⁻¹²(τ) = e(−1/2)`. -/
theorem dualMap_add_one (c : ℂ) {u g : ℂ → ℂ} (hT : ∀ σ : ℂ, 0 < σ.im → u (σ + 1) = g σ)
    {τ : ℂ} (hτ : 0 < τ.im) : dualMap c u (τ + 1) = -dualMap c g τ := by
  have hd : deriv u (τ + 1) = deriv g τ := by
    rw [← deriv_comp_add_const, deriv_eq_of_eqOn hτ hT]
  simp only [dualMap, serreC_zero]
  rw [hd, hT τ hτ, e4C_add_one, e6C_add_one, eta_pow_twelve_add_one]
  have hne : η τ ^ 12 ≠ 0 := pow_ne_zero 12 (eta_ne_zero hτ)
  field_simp

open HeatSixteen in
/-- **`S` through the duality**: if `u(−1/σ) = g(σ)` on `ℍ`, then
`(Φ_c u)(−1/τ) = −(Φ_c g)(τ)`; the sign is `η¹²(−1/τ) = −τ⁶η¹²(τ)`. -/
theorem dualMap_neg_one_div (c : ℂ) {u g : ℂ → ℂ}
    (hu : ∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ u σ)
    (hS : ∀ σ : ℂ, 0 < σ.im → u (-1 / σ) = g σ) {τ : ℂ} (hτ : 0 < τ.im) :
    dualMap c u (-1 / τ) = -dualMap c g τ := by
  have hd := deriv_neg_one_div hu hS hτ
  simp only [dualMap, serreC_zero]
  rw [hd, hS τ hτ, e4C_neg_one_div hτ, e6C_neg_one_div hτ, eta_pow_twelve_neg_one_div hτ]
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hne : η τ ≠ 0 := eta_ne_zero hτ
  field_simp

/-! ## The pairing -/

/-- `u₁Φ_cu₂ − u₂Φ_cu₁ = 24E₄·(2πi)⁻¹W(u₁, u₂)/η¹²`: the `E₆` terms cancel. -/
theorem pairing_eq_wr (c : ℂ) (u₁ u₂ : ℂ → ℂ) (σ : ℂ) :
    u₁ σ * dualMap c u₂ σ - u₂ σ * dualMap c u₁ σ =
      24 * (2 * π * I)⁻¹ * e4C σ * wr u₁ u₂ σ / η σ ^ 12 := by
  simp only [dualMap, serreC_zero, wr]
  ring

/-- **The pairing of a member with its dual is `χ_{E₈}`**: for two solutions of the
`c`-equation, `u₁Φ_cu₂ − u₂Φ_cu₁ = w·E₄/η⁸` with `w` constant (Abel). -/
theorem bilinear_dualMap {c : ℂ} {u₁ u₂ : ℂ → ℂ} (h₁ : SolvesMMS (c * (c + 4) / 576) u₁)
    (h₂ : SolvesMMS (c * (c + 4) / 576) u₂) : ∃ w : ℂ, ∀ σ : ℂ, 0 < σ.im →
      u₁ σ * dualMap c u₂ σ - u₂ σ * dualMap c u₁ σ = w * e8Char σ := by
  obtain ⟨w, hw⟩ := MMSFamily.wr_eq_mul_eta_pow h₁ h₂
  refine ⟨24 * (2 * π * I)⁻¹ * w, fun σ hσ ↦ ?_⟩
  have hne : η σ ≠ 0 := eta_ne_zero hσ
  rw [pairing_eq_wr, hw σ hσ, e8Char]
  field_simp

/-! ## The other solution at `c = 8` -/

/-- `e(1/6) ≠ 1`. -/
theorem exp_sixth_ne_one : cexp (2 * π * I / 6) ≠ 1 := by
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h1 : ((n : ℂ) * 6 - 1) * (2 * π * I) = 0 := by linear_combination -6 * hn
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have h3 : ((n * 6 - 1 : ℤ) : ℂ) = 0 := by push_cast; exact h2
    have h4 : n * 6 - 1 = 0 := by exact_mod_cast h3
    omega
  · exact twoPiI_ne_zero h2

/-- **`ϑ₂f = 0` forces `f = b·η⁴`**: `η⁴` is Serre-flat of weight `2`. -/
theorem eq_mul_eta_pow_of_serreC_two {f : ℂ → ℂ}
    (hf : ∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ f σ)
    (h : ∀ σ : ℂ, 0 < σ.im → serreC 2 f σ = 0) :
    ∃ b : ℂ, ∀ σ : ℂ, 0 < σ.im → f σ = b * η σ ^ 4 := by
  have hU : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : ∀ σ : ℂ, 0 < σ.im → HasDerivAt (fun t ↦ f t / η t ^ 4) 0 σ := by
    intro σ hσ
    have hE : HasDerivAt (fun t ↦ η t ^ 4)
        ((4 : ℕ) * η σ ^ (4 - 1) * (π * I / 12 * E2c σ * η σ)) σ := (hasDerivAt_eta hσ).pow 4
    have hne : η σ ^ 4 ≠ 0 := pow_ne_zero 4 (eta_ne_zero hσ)
    have h2 := h σ hσ
    rw [serreC] at h2
    have hinv : (2 * π * I) * (2 * π * I)⁻¹ = 1 := mul_inv_cancel₀ twoPiI_ne_zero
    have hf' : deriv f σ = 2 * π * I / 6 * E2c σ * f σ := by
      linear_combination (2 * π * I) * h2 - deriv f σ * hinv
    convert (hf σ hσ).hasDerivAt.div hE hne using 1
    rw [hf']
    field_simp
    ring
  obtain ⟨b, hb⟩ := hU.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun σ hσ ↦ (hd σ hσ).differentiableAt.differentiableWithinAt)
    (fun σ hσ ↦ (hd σ hσ).deriv)
  refine ⟨b, fun σ hσ ↦ ?_⟩
  have := hb σ hσ
  rw [div_eq_iff (pow_ne_zero 4 (eta_ne_zero hσ))] at this
  exact this

/-- **`Φ₈` sends the other `c = 8` solution to a constant**: a solution of the `c = 8` equation
with `y(τ + 1) = −y(τ)` has `24E₄ϑ₀y + 8E₆y = κη¹²` on `ℍ` for a constant `κ`. (`Φ₈y` solves
`ϑ₂ϑ₀z = 0` and is `T`-invariant; `ϑ₀z = bη⁴` with `η⁴(τ + 1) = e(1/6)η⁴(τ)` forces `b = 0`.)
With `y = χ_{E₈}g` this is `Dg = (κ/24)η²⁰/E₄²`; for `q^{1/2}(1 + (228/11)q + …)`, `κ = 20`. -/
theorem dualMap_eight_eq_const {y : ℂ → ℂ} (hy : SolvesMMS (1 / 6) y)
    (hT : ∀ σ : ℂ, 0 < σ.im → y (σ + 1) = -1 * y σ) :
    ∃ κ : ℂ, ∀ σ : ℂ, 0 < σ.im → dualMap 8 y σ = κ := by
  have hy' : SolvesMMS (8 * (8 + 4) / 576) y := by
    rw [show (8 : ℂ) * (8 + 4) / 576 = 1 / 6 by norm_num]
    exact hy
  have hz := solvesMMS_dualMap hy'
  rw [show ((8 : ℂ) - 8) * (12 - 8) / 576 = 0 by norm_num] at hz
  have hzT : ∀ σ : ℂ, 0 < σ.im → dualMap 8 y (σ + 1) = 1 * dualMap 8 y σ := by
    intro σ hσ
    rw [dualMap_add_one 8 (g := fun t ↦ -1 * y t) hT hσ, dualMap_smul]
    ring
  obtain ⟨b, hb⟩ := eq_mul_eta_pow_of_serreC_two (f := serreC 0 (dualMap 8 y))
    (fun σ hσ ↦ differentiableAt_serreC 0 hz.1 hσ) (fun σ hσ ↦ by rw [hz.2 σ hσ]; ring)
  have hI : (0 : ℝ) < I.im := by simp
  have hI1 : 0 < (I + 1).im := by simp
  have hper : serreC 0 (dualMap 8 y) (I + 1) = serreC 0 (dualMap 8 y) I := by
    simp only [serreC_zero]
    rw [deriv_add_one hzT hI, one_mul]
  rw [hb _ hI1, hb _ hI, eta_pow_four_add_one] at hper
  have hb0 : b = 0 := by
    have h1 : b * (cexp (2 * π * I / 6) - 1) * η I ^ 4 = 0 := by linear_combination hper
    rcases mul_eq_zero.mp h1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) exp_sixth_ne_one
    · exact absurd h (pow_ne_zero 4 (eta_ne_zero hI))
  have hU : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : ∀ σ ∈ {t : ℂ | 0 < t.im}, deriv (dualMap 8 y) σ = 0 := by
    intro σ hσ
    have h0 := hb σ hσ
    rw [hb0, zero_mul] at h0
    simp only [serreC_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero twoPiI_ne_zero)
  exact hU.exists_is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
    (fun σ hσ ↦ (hz.1 σ hσ).differentiableWithinAt) hd

/-! ## `E₇`: the dual of the semion -/

theorem solvesMMS_semionChar (μ : ZMod 2) : SolvesMMS (1 * (1 + 4) / 576) (semionChar μ) := by
  rw [show (1 : ℂ) * (1 + 4) / 576 = 5 / 576 by norm_num]
  exact solves_semionChar μ

/-- The `E₇` vacuum character `χ^{E₇}₀ = Φ₁χ₁/12 = q^{−7/24}(1 + 133q + 1673q² + …)`. -/
noncomputable def e7Char0 (τ : ℂ) : ℂ := dualMap 1 (semionChar 1) τ / 12

/-- The other `E₇` character `χ^{E₇}₁ = −Φ₁χ₀/12 = q^{11/24}(56 + 968q + …)`. -/
noncomputable def e7Char1 (τ : ℂ) : ℂ := -(dualMap 1 (semionChar 0) τ / 12)

theorem solvesMMS_dual_semion (μ : ZMod 2) :
    SolvesMMS (77 / 576) (dualMap 1 (semionChar μ)) := by
  have h := solvesMMS_dualMap (solvesMMS_semionChar μ)
  rw [show ((8 : ℂ) - 1) * (12 - 1) / 576 = 77 / 576 by norm_num] at h
  exact h

/-- **The `E₇` characters solve the `c = 7` equation** `ϑ₂ϑ₀y = (77/576)E₄y`. -/
theorem solvesMMS_e7Char0 : SolvesMMS (77 / 576) e7Char0 :=
  solvesMMS_smul (α := 1 / 12) (solvesMMS_dual_semion 1) fun σ _ ↦ by rw [e7Char0]; ring

theorem solvesMMS_e7Char1 : SolvesMMS (77 / 576) e7Char1 :=
  solvesMMS_smul (α := -1 / 12) (solvesMMS_dual_semion 0) fun σ _ ↦ by rw [e7Char1]; ring

/-- `e(−7/24) = −e(5/24)`. -/
theorem exp_neg_seven : cexp (-(2 * π * I * 7 / 24)) = -cexp (2 * π * I * 5 / 24) := by
  rw [show -(2 * π * I * 7 / 24) = 2 * π * I * 5 / 24 + π * I - 2 * π * I by ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- `e(11/24) = −e(−1/24)`. -/
theorem exp_eleven : cexp (2 * π * I * 11 / 24) = -cexp (-(2 * π * I / 24)) := by
  rw [show 2 * π * I * 11 / 24 = -(2 * π * I / 24) + π * I by ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

/-- **`T` on the `E₇` vacuum**: `χ^{E₇}₀(τ + 1) = e(−7/24)χ^{E₇}₀(τ)`. -/
theorem e7Char0_add_one {τ : ℂ} (hτ : 0 < τ.im) :
    e7Char0 (τ + 1) = cexp (-(2 * π * I * 7 / 24)) * e7Char0 τ := by
  have h := dualMap_add_one 1 (fun σ _ ↦ semionChar_one_add_one σ) hτ
  rw [dualMap_smul] at h
  rw [e7Char0, e7Char0, h, exp_neg_seven]
  ring

/-- **`T` on the other `E₇` character**: `χ^{E₇}₁(τ + 1) = e(11/24)χ^{E₇}₁(τ)`. -/
theorem e7Char1_add_one {τ : ℂ} (hτ : 0 < τ.im) :
    e7Char1 (τ + 1) = cexp (2 * π * I * 11 / 24) * e7Char1 τ := by
  have h := dualMap_add_one 1 (fun σ _ ↦ semionChar_zero_add_one σ) hτ
  rw [dualMap_smul] at h
  rw [e7Char1, e7Char1, h, exp_eleven]
  ring

/-- **`S` on the `E₇` characters**: `χ^{E₇}_μ(−1/τ) = (χ^{E₇}₀ ± χ^{E₇}₁)/√2`, the same
`S = (1/√2)[[1, 1], [1, −1]]` as the semion. -/
theorem e7Char_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    e7Char0 (-1 / τ) = (√2 : ℂ)⁻¹ * (e7Char0 τ + e7Char1 τ) ∧
      e7Char1 (-1 / τ) = (√2 : ℂ)⁻¹ * (e7Char0 τ - e7Char1 τ) := by
  have hS : ∀ μ : ZMod 2, dualMap 1 (semionChar μ) (-1 / τ) =
      -((√2 : ℂ)⁻¹ * dualMap 1 (semionChar 0) τ +
        (√2 : ℂ)⁻¹ * (if μ = 0 then 1 else -1) * dualMap 1 (semionChar 1) τ) := by
    intro μ
    rw [dualMap_neg_one_div 1 (fun σ hσ ↦ differentiableAt_semionChar μ hσ)
      (g := fun σ ↦ (√2 : ℂ)⁻¹ * semionChar 0 σ +
        (√2 : ℂ)⁻¹ * (if μ = 0 then 1 else -1) * semionChar 1 σ)
      (fun σ hσ ↦ by rw [semionChar_neg_one_div μ hσ]; ring) hτ,
      dualMap_add_smul 1 _ _ (differentiableAt_semionChar 0 hτ)
        (differentiableAt_semionChar 1 hτ)]
  have h0 := hS 0
  have h1 := hS 1
  simp only [↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0)] at h0 h1
  refine ⟨?_, ?_⟩
  · rw [e7Char0, e7Char0, e7Char1, h1]
    ring
  · rw [e7Char1, e7Char0, e7Char1, h0]
    ring

/-- **The coset decomposition `A₁ × E₇ ⊂ E₈`**: `χ_{E₈} = χ^{A₁}₀χ^{E₇}₀ + χ^{A₁}₁χ^{E₇}₁`.
Here it is the semion Wronskian: `χ₀Φ₁χ₁ − χ₁Φ₁χ₀ = 24E₄(2πi)⁻¹·πiη⁴/η¹² = 12E₄/η⁸`. -/
theorem e8Char_eq_coset {σ : ℂ} (hσ : 0 < σ.im) :
    semionChar 0 σ * e7Char0 σ + semionChar 1 σ * e7Char1 σ = e8Char σ := by
  have h := pairing_eq_wr 1 (semionChar 0) (semionChar 1) σ
  rw [wr_semionChar_eq_pi hσ] at h
  have hne : η σ ≠ 0 := eta_ne_zero hσ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [e7Char0, e7Char1, e8Char]
  rw [show semionChar 0 σ * (dualMap 1 (semionChar 1) σ / 12) +
      semionChar 1 σ * -(dualMap 1 (semionChar 0) σ / 12) =
      (semionChar 0 σ * dualMap 1 (semionChar 1) σ -
        semionChar 1 σ * dualMap 1 (semionChar 0) σ) / 12 by ring, h]
  field_simp
  ring

/-- `Φ₇χ^{E₇}₀ = −1008χ₁` and `Φ₇χ^{E₇}₁ = 1008χ₀` (`Φ₇Φ₁ = 1728·1·(1 − 8) = −12096`). -/
theorem dualMap_e7Char {σ : ℂ} (hσ : 0 < σ.im) :
    dualMap 7 e7Char0 σ = -1008 * semionChar 1 σ ∧
      dualMap 7 e7Char1 σ = 1008 * semionChar 0 σ := by
  have hd : ∀ μ : ZMod 2, ∀ c : ℂ, dualMap 7 (fun t ↦ c * dualMap 1 (semionChar μ) t) σ =
      c * (1728 * 1 * (1 - 8) * semionChar μ σ) := by
    intro μ c
    have h := dualMap_dualMap (solvesMMS_semionChar μ) hσ
    rw [show (8 : ℂ) - 1 = 7 by norm_num] at h
    rw [← h, show (fun t ↦ c * dualMap 1 (semionChar μ) t) =
      fun t ↦ c * dualMap 1 (semionChar μ) t + 0 * dualMap 1 (semionChar μ) t by
        funext t; ring,
      dualMap_add_smul 7 c 0 (differentiableAt_dualMap (fun s hs ↦
        differentiableAt_semionChar μ hs) hσ) (differentiableAt_dualMap (fun s hs ↦
        differentiableAt_semionChar μ hs) hσ)]
    ring
  constructor
  · rw [show e7Char0 = fun t ↦ (1 / 12 : ℂ) * dualMap 1 (semionChar 1) t by
      funext t; rw [e7Char0]; ring, hd 1]
    ring
  · rw [show e7Char1 = fun t ↦ (-1 / 12 : ℂ) * dualMap 1 (semionChar 0) t by
      funext t; rw [e7Char1]; ring, hd 0]
    ring

/-- **The `E₇` characters are independent.** -/
theorem e7Char_independent {α β : ℂ}
    (h : ∀ σ : ℂ, 0 < σ.im → α * e7Char0 σ + β * e7Char1 σ = 0) : α = 0 ∧ β = 0 := by
  have hz : ∀ σ : ℂ, 0 < σ.im →
      (1008 * β) * semionChar 0 σ + (-1008 * α) * semionChar 1 σ = 0 := by
    intro σ hσ
    have h0 := dualMap_congr 7 (g := fun _ ↦ 0) h hσ
    rw [dualMap_add_smul 7 α β (solvesMMS_e7Char0.1 σ hσ) (solvesMMS_e7Char1.1 σ hσ),
      (dualMap_e7Char hσ).1, (dualMap_e7Char hσ).2] at h0
    have h00 : dualMap 7 (fun _ ↦ (0 : ℂ)) σ = 0 := by
      simp [dualMap, serreC_zero]
    rw [h00] at h0
    linear_combination h0
  obtain ⟨hb, ha⟩ := semionChar_independent hz
  constructor
  · linear_combination ha / (-1008)
  · linear_combination hb / 1008

/-- **The `E₇` characters span the solutions of the `c = 7` equation.** -/
theorem e7_solutions {y : ℂ → ℂ} (hy : SolvesMMS (77 / 576) y) :
    ∃ α β : ℂ, ∀ σ : ℂ, 0 < σ.im → y σ = α * e7Char0 σ + β * e7Char1 σ := by
  have hy7 : SolvesMMS ((8 - 1) * (12 - 1) / 576) y := by
    rw [show ((8 : ℂ) - 1) * (12 - 1) / 576 = 77 / 576 by norm_num]
    exact hy
  obtain ⟨u, hu, hyu⟩ := exists_dualMap_eq (c := 1) one_ne_zero (by norm_num) hy7
  have hu' : SolvesSemion u := by
    rw [solvesSemion_iff_solvesMMS, show (5 : ℂ) / 576 = 1 * (1 + 4) / 576 by norm_num]
    exact hu
  obtain ⟨a, b, hab⟩ := semion_solutions hu'
  refine ⟨12 * b, -12 * a, fun σ hσ ↦ ?_⟩
  rw [hyu σ hσ, dualMap_congr 1 hab hσ, dualMap_add_smul 1 a b
    (differentiableAt_semionChar 0 hσ) (differentiableAt_semionChar 1 hσ), e7Char0, e7Char1]
  ring

/-- **The `E₇` vacuum is fixed by its `T`-eigenvalue**: a solution of the `c = 7` equation with
`y(τ + 1) = e(−7/24)y(τ)` is a multiple of `χ^{E₇}₀`. -/
theorem eq_smul_e7Char0 {y : ℂ → ℂ} (hy : SolvesMMS (77 / 576) y)
    (hT : ∀ σ : ℂ, 0 < σ.im → y (σ + 1) = cexp (-(2 * π * I * 7 / 24)) * y σ) :
    ∃ α : ℂ, ∀ σ : ℂ, 0 < σ.im → y σ = α * e7Char0 σ := by
  obtain ⟨α, β, h⟩ := e7_solutions hy
  have hz : ∀ σ : ℂ, 0 < σ.im → 0 * e7Char0 σ +
      β * (cexp (2 * π * I * 11 / 24) - cexp (-(2 * π * I * 7 / 24))) * e7Char1 σ = 0 := by
    intro σ hσ
    have hσ1 : 0 < (σ + 1).im := by simpa using hσ
    have h' := hT σ hσ
    rw [h (σ + 1) hσ1, h σ hσ, e7Char0_add_one hσ, e7Char1_add_one hσ] at h'
    linear_combination h'
  have hβ := (e7Char_independent hz).2
  have hβ0 : β = 0 := by
    refine (mul_eq_zero.mp hβ).resolve_right fun h0 ↦ tEigen_ne ?_
    rw [exp_eleven, exp_neg_seven] at h0
    linear_combination h0
  exact ⟨α, fun σ hσ ↦ by rw [h σ hσ, hβ0]; ring⟩

end TauTrack.Braiding.MMSDuality
