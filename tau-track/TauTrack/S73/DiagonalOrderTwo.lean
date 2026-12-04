import TauTrack.S52.DiagonalTwelve
import TauTrack.Siegel.PhiTenForm
import TauTrack.Siegel.JacobiHolomorphic
import TauTrack.Siegel.SiegelPhi
import TauTrack.RamanujanTau.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Igusa's `χ₁₀` vanishes to order exactly two on the diagonal

S73 round 3, target 1 (`docs/S73-PLAN.md` §7). The June genus-2 model ran on the diagonal
`Z = diag(τ, τ′)` of the Siegel upper half-space, which is the zero divisor of `χ₁₀`
(`TauTrack.S52.apply_diag_eq_zero`). Here the transverse behaviour, in the coordinate
`z = Z₁₂`, through the Fourier–Jacobi coefficients `φ_c(τ, z)` (`fjCoeff`):

* `hasSum_deriv2_fjCoeff`: `∂_z²φ_c(τ, z) = Σ a(M)(πi(M₀₁ + M₁₀))² e^{πi(M₀₀τ + (M₀₁ + M₁₀)z)}`
  (termwise differentiation, twice).
* `psi_modular`: if `φ_c(·, 0) = 0`, then `ψ_c(τ) = ∂_z²φ_c(τ, 0)` has weight `k + 2`: differentiate
  the Jacobi law twice at `z = 0`; the factor `e^{πic·rz²/(rτ + s)}` drops out.
* `deriv_fjCoeff_zero`: for even `k`, `∂_zφ_c(τ, 0) = 0` (the element `−1` of `SL₂(ℤ)`).
* `psiCusp`: for a cusp form `F` of weight `k < 12`, `ψ_c` is a cusp form of weight `k + 2`.
* `chiTen_isCusp`, `psi_chiTen_two`: **`∂_z²φ_{10,1}(τ, 0) = −8π²Δ(τ)`**, so
  `φ_{10,1}(τ, z) = −4π²Δ(τ)z² + O(z⁴)`: the index-one Fourier–Jacobi coefficient of `χ₁₀` vanishes on
  the diagonal to order exactly two (`orderTwo_chiTen`).

Classical: the order-two vanishing of `χ₁₀` along the Humbert surface `H₁` with leading term
`Δ(τ)Δ(τ′)z²` (Igusa 1962; see also Gritsenko–Nikulin 1997); here the index-one slice of it.
-/

open Matrix Complex ModularForm Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.S73.DiagonalOrderTwo

open TauTrack.Siegel TauTrack.S52

variable {k : ℤ}

/-- The real number `M₀₁ + M₁₀`. -/
def bR (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ := (M 0 1 : ℝ) + (M 1 0 : ℝ)

/-- The `z`-frequency `πi(M₀₁ + M₁₀)` of `fjTerm M`. -/
noncomputable def bC (M : Matrix (Fin 2) (Fin 2) ℤ) : ℂ := π * I * ((M 0 1 : ℂ) + (M 1 0 : ℂ))

theorem norm_bC (M : Matrix (Fin 2) (Fin 2) ℤ) : ‖bC M‖ = π * |bR M| := by
  have h : ((M 0 1 : ℂ) + (M 1 0 : ℂ)) = ((bR M : ℝ) : ℂ) := by simp [bR]
  rw [bC, h, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]

theorem norm_fjTerm (M : Matrix (Fin 2) (Fin 2) ℤ) (τ w : ℂ) :
    ‖fjTerm M τ w‖ = Real.exp (-(π * M 0 0 * τ.im)) * Real.exp (-(π * bR M * w.im)) := by
  rw [fjTerm, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [bR]
  ring

theorem hasDerivAt_fjTerm (M : Matrix (Fin 2) (Fin 2) ℤ) (τ w : ℂ) :
    HasDerivAt (fun w => fjTerm M τ w) (fjTerm M τ w * bC M) w := by
  have h : HasDerivAt (fun w : ℂ => π * I * ((M 0 0 : ℂ) * τ + ((M 0 1 : ℂ) + (M 1 0 : ℂ)) * w))
      (bC M) w := by
    have := (((hasDerivAt_id w).const_mul ((M 0 1 : ℂ) + (M 1 0 : ℂ))).const_add
      ((M 0 0 : ℂ) * τ)).const_mul (π * I)
    convert this using 1
    · rfl
    · unfold bC; ring
  exact h.cexp

/-- `x^j e^{xR} ≤ e^{x(R+2)}` for `x ≥ 0` and `j ≤ 2`. -/
theorem pow_mul_exp_le {x : ℝ} (hx : 0 ≤ x) (R : ℝ) {j : ℕ} (hj : j ≤ 2) :
    x ^ j * Real.exp (x * R) ≤ Real.exp (x * (R + 2)) := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : x ^ j ≤ Real.exp (2 * x) := by
    have e : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_natCast_mul]; ring_nf
    rw [e]
    interval_cases j
    · simp only [pow_zero]; exact one_le_pow₀ (Real.one_le_exp hx)
    · simp only [pow_one]; nlinarith [Real.one_le_exp hx]
    · exact pow_le_pow_left₀ hx h1 2
  calc x ^ j * Real.exp (x * R) ≤ Real.exp (2 * x) * Real.exp (x * R) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (x * (R + 2)) := by rw [← Real.exp_add]; ring_nf

/-- The term bound on the strip `|Im w| ≤ R`. -/
theorem norm_term_le (F : SiegelModularForm (Fin 2) k) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (τ : ℂ) {R : ℝ} {w : ℂ} (hw : |w.im| ≤ R) (j : ℕ) :
    ‖F.coeff M * (bC M ^ j * fjTerm M τ w)‖ ≤
      ‖F.coeff M‖ * (π * |bR M|) ^ j * Real.exp (-(π * M 0 0 * τ.im)) *
        Real.exp (π * |bR M| * R) := by
  rw [norm_mul, norm_mul, norm_pow, norm_bC, norm_fjTerm]
  have hb : -(π * bR M * w.im) ≤ π * |bR M| * R := by
    have h1 : |bR M * w.im| ≤ |bR M| * R := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    have h2 := neg_abs_le (bR M * w.im)
    nlinarith [Real.pi_pos]
  have := Real.exp_le_exp.mpr hb
  have h0 : 0 ≤ ‖F.coeff M‖ * (π * |bR M|) ^ j * Real.exp (-(π * M 0 0 * τ.im)) := by positivity
  calc ‖F.coeff M‖ * ((π * |bR M|) ^ j * (Real.exp (-(π * M 0 0 * τ.im)) *
        Real.exp (-(π * bR M * w.im))))
      = ‖F.coeff M‖ * (π * |bR M|) ^ j * Real.exp (-(π * M 0 0 * τ.im)) *
          Real.exp (-(π * bR M * w.im)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this h0

/-- The term bounds are summable, for `j ≤ 2`. -/
theorem summable_bound (F : SiegelModularForm (Fin 2) k) (c : ℤ) {τ : ℂ} (hτ : 0 < τ.im)
    (R : ℝ) {j : ℕ} (hj : j ≤ 2) :
    Summable fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      ‖F.coeff M.1‖ * (π * |bR M.1|) ^ j * Real.exp (-(π * M.1 0 0 * τ.im)) *
        Real.exp (π * |bR M.1| * R) := by
  set S : ℝ := R + 2
  have hp := summable_norm_iff.mpr (summable_fjCoeff F c hτ ((S : ℂ) * I))
  have hm := summable_norm_iff.mpr (summable_fjCoeff F c hτ (-((S : ℂ) * I)))
  refine Summable.of_nonneg_of_le (fun M => by positivity) (fun M => ?_) (hp.add hm)
  have him1 : ((S : ℂ) * I).im = S := by simp
  have him2 : (-((S : ℂ) * I)).im = -S := by simp
  rw [norm_mul, norm_mul, norm_fjTerm, norm_fjTerm, him1, him2]
  set A := ‖F.coeff M.1‖
  set E := Real.exp (-(π * M.1 0 0 * τ.im))
  set x := π * |bR M.1|
  have hx : 0 ≤ x := by positivity
  have key := pow_mul_exp_le hx R hj
  have hsplit : Real.exp (x * S) ≤
      Real.exp (-(π * bR M.1 * S)) + Real.exp (-(π * bR M.1 * -S)) := by
    rcases le_total 0 (bR M.1) with hb | hb
    · have : x * S = -(π * bR M.1 * -S) := by simp only [x, abs_of_nonneg hb]; ring
      rw [this]; linarith [Real.exp_pos (-(π * bR M.1 * S))]
    · have : x * S = -(π * bR M.1 * S) := by simp only [x, abs_of_nonpos hb]; ring
      rw [this]; linarith [Real.exp_pos (-(π * bR M.1 * -S))]
  have hA : 0 ≤ A := norm_nonneg _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  calc A * x ^ j * E * Real.exp (x * R) = A * E * (x ^ j * Real.exp (x * R)) := by ring
    _ ≤ A * E * Real.exp (x * S) := mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ A * E * (Real.exp (-(π * bR M.1 * S)) + Real.exp (-(π * bR M.1 * -S))) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = _ := by ring

/-! ## Termwise derivatives in `z` -/

section Deriv

variable (F : SiegelModularForm (Fin 2) k) (c : ℤ)

/-- The open strip `|Im w| < R`. -/
def strip (R : ℝ) : Set ℂ := {w | |w.im| < R}

theorem isOpen_strip (R : ℝ) : IsOpen (strip R) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem mem_strip (z : ℂ) : z ∈ strip (|z.im| + 1) := by
  change |z.im| < |z.im| + 1; linarith

/-- The `j`-th termwise derivative series, as a function of `w`. -/
noncomputable def dSeries (j : ℕ) (τ : ℂ) (w : ℂ) : ℂ :=
  ∑' M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c}, F.coeff M.1 * (bC M.1 ^ j * fjTerm M.1 τ w)

theorem hasDerivAt_dTerm (M : Matrix (Fin 2) (Fin 2) ℤ) (j : ℕ) (τ w : ℂ) :
    HasDerivAt (fun w => F.coeff M * (bC M ^ j * fjTerm M τ w))
      (F.coeff M * (bC M ^ (j + 1) * fjTerm M τ w)) w := by
  have h := ((hasDerivAt_fjTerm M τ w).const_mul (bC M ^ j)).const_mul (F.coeff M)
  convert h using 1
  ring

theorem differentiableOn_dSeries {j : ℕ} (hj : j ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) (R : ℝ) :
    DifferentiableOn ℂ (dSeries F c j τ) (strip R) := by
  refine differentiableOn_tsum_of_summable_norm (summable_bound F c hτ R (j := j) (by omega))
    (fun M w _ => (hasDerivAt_dTerm F M.1 j τ w).differentiableAt.differentiableWithinAt)
    (isOpen_strip R) (fun M w hw => norm_term_le F M.1 τ (le_of_lt hw) j)

theorem differentiable_dSeries {j : ℕ} (hj : j ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (dSeries F c j τ) := fun z =>
  (differentiableOn_dSeries F c hj hτ (|z.im| + 1)).differentiableAt
    ((isOpen_strip _).mem_nhds (mem_strip z))

theorem hasSum_deriv_dSeries {j : ℕ} (hj : j ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      F.coeff M.1 * (bC M.1 ^ (j + 1) * fjTerm M.1 τ z)) (deriv (dSeries F c j τ) z) := by
  have key := hasSum_deriv_of_summable_norm
    (F := fun (M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c}) (w : ℂ) =>
      F.coeff M.1 * (bC M.1 ^ j * fjTerm M.1 τ w))
    (summable_bound F c hτ (|z.im| + 1) (j := j) (by omega))
    (fun M w _ => (hasDerivAt_dTerm F M.1 j τ w).differentiableAt.differentiableWithinAt)
    (isOpen_strip _) (fun M w hw => norm_term_le F M.1 τ (le_of_lt hw) j) (mem_strip z)
  convert key using 1
  · funext M
    exact (hasDerivAt_dTerm F M.1 j τ z).deriv.symm
  · rfl

theorem deriv_dSeries {j : ℕ} (hj : j ≤ 1) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (dSeries F c j τ) = dSeries F c (j + 1) τ :=
  funext fun z => (hasSum_deriv_dSeries F c hj hτ z).tsum_eq.symm

theorem dSeries_zero (τ : ℂ) : dSeries F c 0 τ = fun w => fjCoeff F c τ w := by
  funext w
  simp [dSeries, fjCoeff]

/-- `z ↦ φ_c(τ, z)` is entire. -/
theorem differentiable_fjCoeff {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun w => fjCoeff F c τ w) := by
  rw [← dSeries_zero]; exact differentiable_dSeries F c (le_refl _ |>.trans zero_le_one) hτ

/-- `z ↦ ∂_zφ_c(τ, z)` is entire. -/
theorem differentiable_deriv_fjCoeff {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (deriv fun w => fjCoeff F c τ w) := by
  rw [← dSeries_zero, deriv_dSeries F c zero_le_one hτ]
  exact differentiable_dSeries F c le_rfl hτ

/-- **`∂_z²φ_c(τ, z) = Σ a(M)(πi(M₀₁ + M₁₀))² e^{πi(M₀₀τ + (M₀₁ + M₁₀)z)}`.** -/
theorem hasSum_deriv2_fjCoeff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun M : {M : Matrix (Fin 2) (Fin 2) ℤ // M 1 1 = c} =>
      F.coeff M.1 * (bC M.1 ^ 2 * fjTerm M.1 τ z))
      (deriv (deriv fun w => fjCoeff F c τ w) z) := by
  rw [← dSeries_zero, deriv_dSeries F c zero_le_one hτ]
  exact hasSum_deriv_dSeries F c le_rfl hτ z

end Deriv

/-! ## The weight-`(k + 2)` law of `ψ_c = ∂_z²φ_c(·, 0)` -/

/-- `ψ_c(τ) = ∂_z²φ_c(τ, 0)`. -/
noncomputable def psi (F : SiegelModularForm (Fin 2) k) (c : ℤ) (τ : ℂ) : ℂ :=
  deriv (deriv fun w => fjCoeff F c τ w) 0

/-- Chain rule, twice, for `w ↦ f(w D⁻¹)`. -/
theorem deriv2_comp_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf' : Differentiable ℂ (deriv f)) (D : ℂ) :
    deriv (deriv fun w => f (w * D⁻¹)) 0 = deriv (deriv f) 0 * D⁻¹ * D⁻¹ := by
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ => w * D⁻¹) D⁻¹ w := fun w => by
    simpa using (hasDerivAt_id w).mul_const D⁻¹
  have h1 : ∀ w, HasDerivAt (fun w => f (w * D⁻¹)) (deriv f (w * D⁻¹) * D⁻¹) w := fun w =>
    HasDerivAt.comp (h₂ := f) w (hf (w * D⁻¹)).hasDerivAt (hl w)
  have e1 : deriv (fun w => f (w * D⁻¹)) = fun w => deriv f (w * D⁻¹) * D⁻¹ :=
    funext fun w => (h1 w).deriv
  rw [e1]
  have h2 : HasDerivAt (fun w => deriv f (w * D⁻¹) * D⁻¹)
      (deriv (deriv f) (0 * D⁻¹) * D⁻¹ * D⁻¹) 0 :=
    (HasDerivAt.comp (h₂ := deriv f) (0 : ℂ) (hf' (0 * D⁻¹)).hasDerivAt (hl 0)).mul_const D⁻¹
  rw [h2.deriv, zero_mul]

/-- Twice at `0`, a Gaussian factor `e^{aw²}` is invisible against a function vanishing at `0`. -/
theorem deriv2_exp_sq_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf' : Differentiable ℂ (deriv f)) (C a : ℂ) (h0 : f 0 = 0) :
    deriv (deriv fun w => C * cexp (a * w ^ 2) * f w) 0 = C * deriv (deriv f) 0 := by
  have hq : ∀ w : ℂ, HasDerivAt (fun w => a * w ^ 2) (a * (2 * w)) w := fun w => by
    have := (hasDerivAt_pow 2 w).const_mul a
    convert this using 1; simp
  have hE : ∀ w : ℂ, HasDerivAt (fun w => cexp (a * w ^ 2)) (cexp (a * w ^ 2) * (a * (2 * w))) w :=
    fun w => (hq w).cexp
  have h1 : ∀ w, HasDerivAt (fun w => C * cexp (a * w ^ 2) * f w)
      (C * (cexp (a * w ^ 2) * (a * (2 * w))) * f w + C * cexp (a * w ^ 2) * deriv f w) w :=
    fun w => ((hE w).const_mul C).mul (hf w).hasDerivAt
  have e1 : deriv (fun w => C * cexp (a * w ^ 2) * f w) = fun w =>
      C * (cexp (a * w ^ 2) * (a * (2 * w))) * f w + C * cexp (a * w ^ 2) * deriv f w :=
    funext fun w => (h1 w).deriv
  rw [e1]
  have hlin : HasDerivAt (fun w : ℂ => a * (2 * w)) (a * 2) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_mul a
    convert this using 1
    · rfl
    · ring
  have h2 : HasDerivAt (fun w => C * (cexp (a * w ^ 2) * (a * (2 * w))) * f w +
      C * cexp (a * w ^ 2) * deriv f w) (C * deriv (deriv f) 0) 0 := by
    have := ((((hE 0).mul hlin).const_mul C).mul (hf 0).hasDerivAt).add
      (((hE 0).const_mul C).mul (hf' 0).hasDerivAt)
    convert this using 1
    · simp [h0]
  exact h2.deriv

variable (F : SiegelModularForm (Fin 2) k) (c : ℤ)

/-- **`ψ_c` has weight `k + 2`** when `φ_c(·, 0) = 0`: `ψ_c(γτ) = (cτ + d)^{k+2} ψ_c(τ)`. -/
theorem psi_modular (h0 : ∀ τ : ℂ, 0 < τ.im → fjCoeff F c τ 0 = 0) (γ : SL(2, ℤ)) (z : ℍ) :
    psi F c ((γ • z : ℍ) : ℂ) = UpperHalfPlane.denom γ z ^ (k + 2) * psi F c z := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rw [det_fin_two] at this
    linarith
  have hden : UpperHalfPlane.denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) :=
    ModularGroup.denom_apply γ z
  have hpt : ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  set D : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) with hDdef
  have hD : D ≠ 0 := by rw [← hden]; exact UpperHalfPlane.denom_ne_zero γ z
  set τ' : ℂ := ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / D with hτ'def
  have hτ' : 0 < τ'.im := by rw [← hpt]; exact UpperHalfPlane.im_pos _
  have hz : 0 < (z : ℂ).im := z.im_pos
  have law : (fun w => fjCoeff F c τ' (w * D⁻¹)) =
      fun w => D ^ k * cexp ((π * I * c * (γ 1 0 : ℂ) / D) * w ^ 2) * fjCoeff F c z w := by
    funext w
    have h := F.fjCoeff_modular c (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hdet hz w
    rw [← hDdef, ← hτ'def] at h
    rw [← div_eq_mul_inv]
    convert h using 3
    congr 1
    field_simp
  have L := deriv2_comp_mul (differentiable_fjCoeff F c hτ')
    (differentiable_deriv_fjCoeff F c hτ') D
  have R := deriv2_exp_sq_mul (differentiable_fjCoeff F c hz)
    (differentiable_deriv_fjCoeff F c hz) (D ^ k) (π * I * c * (γ 1 0 : ℂ) / D) (h0 _ hz)
  rw [law] at L
  rw [L] at R
  rw [hpt, hden]
  rw [zpow_add₀ hD, zpow_two]
  unfold psi
  field_simp at R ⊢
  linear_combination R

/-- For even `k`, `φ_c(τ, ·)` is even (the element `−1` of `SL₂(ℤ)`). -/
theorem fjCoeff_neg (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    fjCoeff F c τ (-w) = fjCoeff F c τ w := by
  have h := F.fjCoeff_modular c (-1) 0 0 (-1) (by norm_num) hτ w
  have e1 : ((((-1 : ℤ) : ℂ) * τ + ((0 : ℤ) : ℂ)) / (((0 : ℤ) : ℂ) * τ + ((-1 : ℤ) : ℂ))) = τ := by
    push_cast; ring
  have e2 : w / (((0 : ℤ) : ℂ) * τ + ((-1 : ℤ) : ℂ)) = -w := by push_cast; ring
  rw [e1, e2] at h
  rw [h]
  push_cast
  simp [hk.neg_one_zpow]

/-- **For even `k`, `∂_zφ_c(τ, 0) = 0`.** -/
theorem deriv_fjCoeff_zero (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w => fjCoeff F c τ w) 0 = 0 := by
  have e : (fun w => fjCoeff F c τ (-w)) = fun w => fjCoeff F c τ w :=
    funext fun w => fjCoeff_neg F c hk hτ w
  have h := deriv_comp_neg (f := fun w => fjCoeff F c τ w) (x := (0 : ℂ))
  rw [e, neg_zero] at h
  linear_combination h / 2

end TauTrack.S73.DiagonalOrderTwo
