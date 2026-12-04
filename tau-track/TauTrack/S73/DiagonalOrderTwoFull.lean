import TauTrack.S73.DiagonalOrderTwo

/-!
# `∂_z²χ₁₀(τ, 0, τ′) = −8π²Δ(τ)Δ(τ′)`

S73 round 3, target 1, the whole form (`docs/S73-PLAN.md` §7.1). `DiagonalOrderTwo.lean` did each
Fourier–Jacobi coefficient. Here the slice `w ↦ F(τ, w, τ′)` of a degree-2 Siegel form, through its
Fourier series (`slice`):

* `slice_eq`: the series is `F` at every point of `ℍ₂`.
* `hasSum_deriv_slice_one`, `hasSum_deriv_slice_two`: `∂_z^j F(τ, 0, τ′) = Σ_c ∂_z^jφ_c(τ, 0)e^{πicτ′}`
  for `j = 1, 2` (termwise on a strip around `w = 0`, then regrouped by `M₁₁ = c`).
* `D2_swap`, `D2_eq_K`: the swap `τ ↔ τ′` of `χ₁₀` makes `∂_z²χ₁₀(τ, 0, τ′) = KΔ(τ)Δ(τ′)`.
* `mC_even`, `psi_chiTen_even`: every index at once, `∂_z²φ_{10,n}(τ, 0) = −8π²τ(n)Δ(τ)`.
* `orderTwo_chiTen_diag`: **`χ₁₀(τ, 0, τ′) = 0`, `∂_zχ₁₀(τ, 0, τ′) = 0` and
  `∂_z²χ₁₀(τ, 0, τ′) = −8π²Δ(τ)Δ(τ′) ≠ 0`**: Igusa's form vanishes on the diagonal of `ℍ₂` to order
  exactly two, `χ₁₀ = −4π²Δ(τ)Δ(τ′)z² + O(z³)` (each `φ_c` is even in `z`, `fjCoeff_neg`, so the next
  term is `z⁴`), and `1/χ₁₀` has a double pole along the diagonal with leading coefficient
  `−1/(4π²Δ(τ)Δ(τ′))`.

Classical (Igusa 1962; Gritsenko–Nikulin 1997); the normalisation is `A(1, 1, 1) = 1`.
-/

open Matrix Complex ModularForm Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.S73.DiagonalOrderTwo

open TauTrack.Siegel TauTrack.S52

variable {k : ℤ} (F : SiegelModularForm (Fin 2) k)

/-- The `j`-th termwise `z`-derivative of the Fourier series of `F` at `(τ w; w τ′)`. -/
noncomputable def fullSeries (j : ℕ) (τ τ' w : ℂ) : ℂ :=
  ∑' M : Matrix (Fin 2) (Fin 2) ℤ,
    F.coeff M * (bC M ^ j * fjTerm M τ w) * cexp (π * I * (M 1 1 * τ'))

/-- The slice `w ↦ F(τ, w, τ′)`, through its Fourier series (defined for every `w`). -/
noncomputable abbrev slice (τ τ' : ℂ) : ℂ → ℂ := fullSeries F 0 τ τ'

theorem slice_eq {τ w τ' : ℂ} (hZ : IsSiegel (!![τ, w; w, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    slice F τ τ' w = F ⟨_, hZ⟩ := by
  refine Eq.trans ?_ (F.hasSum_fourier ⟨_, hZ⟩).tsum_eq
  refine tsum_congr fun M => ?_
  change F.coeff M * (bC M ^ 0 * fjTerm M τ w) * cexp (π * I * (M 1 1 * τ')) =
    F.coeff M * cexp (π * I * fpair M !![τ, w; w, τ'])
  rw [cexp_fpair_two]
  ring

theorem norm_cexp_right (c : ℤ) (τ' : ℂ) :
    ‖cexp (π * I * (c * τ'))‖ = Real.exp (-(π * c * τ'.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

/-! ## The strip around `w = 0` -/

/-- The half-width `ε = min(Im τ, Im τ′)/4`. -/
noncomputable def eps (τ τ' : ℂ) : ℝ := min τ.im τ'.im / 4

theorem eps_pos {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) : 0 < eps τ τ' := by
  unfold eps; positivity

theorem sq_three_eps_lt {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    (3 * eps τ τ') ^ 2 < τ.im * τ'.im := by
  unfold eps
  have h1 := min_le_left τ.im τ'.im
  have h2 := min_le_right τ.im τ'.im
  have h3 : 0 < min τ.im τ'.im := lt_min hτ hτ'
  nlinarith [mul_le_mul h1 h2 h3.le hτ.le]

theorem isSiegel_of_abs_im_le {τ τ' w : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im)
    (hw : |w.im| ≤ 3 * eps τ τ') :
    IsSiegel (!![τ, w; w, τ'] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine isSiegel_two hτ ?_
  have h := sq_three_eps_lt hτ hτ'
  have h0 : 0 ≤ 3 * eps τ τ' := by have := eps_pos hτ hτ'; linarith
  calc w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
    _ ≤ (3 * eps τ τ') ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw 2
    _ < _ := h

/-- The term bound for the full series on `|Im w| ≤ ε`. -/
theorem norm_fullTerm_le (M : Matrix (Fin 2) (Fin 2) ℤ) (τ τ' : ℂ) {R : ℝ} {w : ℂ}
    (hw : |w.im| ≤ R) (j : ℕ) :
    ‖F.coeff M * (bC M ^ j * fjTerm M τ w) * cexp (π * I * (M 1 1 * τ'))‖ ≤
      ‖F.coeff M‖ * (π * |bR M|) ^ j * Real.exp (-(π * M 0 0 * τ.im)) *
        Real.exp (π * |bR M| * R) * Real.exp (-(π * M 1 1 * τ'.im)) := by
  rw [norm_mul _ (cexp _), norm_cexp_right]
  exact mul_le_mul_of_nonneg_right (norm_term_le F M τ hw j) (Real.exp_pos _).le

/-- The term bounds of the full series are summable, for `j ≤ 2`. -/
theorem summable_fullBound {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) {j : ℕ} (hj : j ≤ 2) :
    Summable fun M : Matrix (Fin 2) (Fin 2) ℤ =>
      ‖F.coeff M‖ * (π * |bR M|) ^ j * Real.exp (-(π * M 0 0 * τ.im)) *
        Real.exp (π * |bR M| * eps τ τ') * Real.exp (-(π * M 1 1 * τ'.im)) := by
  set ε := eps τ τ'
  have hε : 0 < ε := eps_pos hτ hτ'
  set S : ℝ := 3 * ε
  have hS : |((S : ℂ) * I).im| ≤ 3 * ε := by simp [S, abs_of_pos hε]
  have hS' : |(-((S : ℂ) * I)).im| ≤ 3 * ε := by simp [S, abs_of_pos hε]
  have hp := F.summable_norm_fourier (isSiegel_of_abs_im_le hτ hτ' hS)
  have hm := F.summable_norm_fourier (isSiegel_of_abs_im_le hτ hτ' hS')
  refine Summable.of_nonneg_of_le (fun M => by positivity) (fun M => ?_)
    ((hp.add hm).mul_left ((ε ^ j)⁻¹))
  rw [cexp_fpair_two, cexp_fpair_two, norm_mul, norm_mul, norm_mul, norm_mul, norm_fjTerm,
    norm_fjTerm, norm_cexp_right]
  have him1 : ((S : ℂ) * I).im = S := by simp
  have him2 : (-((S : ℂ) * I)).im = -S := by simp
  rw [him1, him2]
  set A := ‖F.coeff M‖
  set E := Real.exp (-(π * M 0 0 * τ.im))
  set E' := Real.exp (-(π * M 1 1 * τ'.im))
  set x := π * |bR M|
  have hx : 0 ≤ x := by positivity
  -- `x^j e^{xε} ≤ ε^{−j} e^{3εx}`
  have key0 := pow_mul_exp_le (x := ε * x) (by positivity) 1 hj
  have key : x ^ j * Real.exp (x * ε) ≤ (ε ^ j)⁻¹ * Real.exp (x * S) := by
    have hεj : 0 < ε ^ j := pow_pos hε j
    rw [le_inv_mul_iff₀ hεj]
    have e0 : (ε * x) ^ j * Real.exp (ε * x * 1) = ε ^ j * (x ^ j * Real.exp (x * ε)) := by
      rw [mul_pow, mul_one, mul_comm ε x, mul_assoc]
    calc ε ^ j * (x ^ j * Real.exp (x * ε)) = (ε * x) ^ j * Real.exp (ε * x * 1) := e0.symm
      _ ≤ Real.exp (ε * x * (1 + 2)) := key0
      _ = Real.exp (x * S) := by simp only [S]; ring_nf
  have hsplit : Real.exp (x * S) ≤
      Real.exp (-(π * bR M * S)) + Real.exp (-(π * bR M * -S)) := by
    rcases le_total 0 (bR M) with hb | hb
    · have : x * S = -(π * bR M * -S) := by simp only [x, abs_of_nonneg hb]; ring
      rw [this]; linarith [Real.exp_pos (-(π * bR M * S))]
    · have : x * S = -(π * bR M * S) := by simp only [x, abs_of_nonpos hb]; ring
      rw [this]; linarith [Real.exp_pos (-(π * bR M * -S))]
  have hA : 0 ≤ A := norm_nonneg _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE' : 0 ≤ E' := (Real.exp_pos _).le
  have hεi : 0 ≤ (ε ^ j)⁻¹ := by positivity
  calc A * x ^ j * E * Real.exp (x * ε) * E' = A * E * E' * (x ^ j * Real.exp (x * ε)) := by
        ring_nf
    _ ≤ A * E * E' * ((ε ^ j)⁻¹ * Real.exp (x * S)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ A * E * E' * ((ε ^ j)⁻¹ *
          (Real.exp (-(π * bR M * S)) + Real.exp (-(π * bR M * -S)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit hεi) (by positivity)
    _ = _ := by ring

/-! ## Termwise derivatives of the slice -/

theorem hasDerivAt_fullTerm (M : Matrix (Fin 2) (Fin 2) ℤ) (j : ℕ) (τ τ' w : ℂ) :
    HasDerivAt (fun w => F.coeff M * (bC M ^ j * fjTerm M τ w) * cexp (π * I * (M 1 1 * τ')))
      (F.coeff M * (bC M ^ (j + 1) * fjTerm M τ w) * cexp (π * I * (M 1 1 * τ'))) w :=
  (hasDerivAt_dTerm F M j τ w).mul_const _

theorem hasSum_deriv_fullSeries {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) {j : ℕ}
    (hj : j ≤ 1) {z : ℂ} (hz : z ∈ strip (eps τ τ')) :
    HasSum (fun M : Matrix (Fin 2) (Fin 2) ℤ =>
      F.coeff M * (bC M ^ (j + 1) * fjTerm M τ z) * cexp (π * I * (M 1 1 * τ')))
      (deriv (fullSeries F j τ τ') z) := by
  have key := hasSum_deriv_of_summable_norm
    (F := fun (M : Matrix (Fin 2) (Fin 2) ℤ) (w : ℂ) =>
      F.coeff M * (bC M ^ j * fjTerm M τ w) * cexp (π * I * (M 1 1 * τ')))
    (summable_fullBound F hτ hτ' (j := j) (by omega))
    (fun M w _ => (hasDerivAt_fullTerm F M j τ τ' w).differentiableAt.differentiableWithinAt)
    (isOpen_strip _) (fun M w hw => norm_fullTerm_le F M τ τ' (le_of_lt hw) j) hz
  convert key using 1
  · funext M
    exact (hasDerivAt_fullTerm F M j τ τ' z).deriv.symm
  · rfl

theorem mem_strip_zero {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    (0 : ℂ) ∈ strip (eps τ τ') := by
  change |(0 : ℂ).im| < eps τ τ'
  simpa using eps_pos hτ hτ'

theorem deriv_fullSeries_eventuallyEq {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) {j : ℕ}
    (hj : j ≤ 1) : deriv (fullSeries F j τ τ') =ᶠ[𝓝 0] fullSeries F (j + 1) τ τ' := by
  filter_upwards [(isOpen_strip _).mem_nhds (mem_strip_zero hτ hτ')] with z hz
  exact (hasSum_deriv_fullSeries F hτ hτ' hj hz).tsum_eq.symm

/-- The termwise derivatives at `w = 0`, regrouped by `M₁₁ = c`. -/
theorem hasSum_fullSeries_zero {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) {j : ℕ}
    (hj : j ≤ 2) :
    HasSum (fun c : ℤ => dSeries F c j τ 0 * cexp (π * I * (c * τ'))) (fullSeries F j τ τ' 0) := by
  have hn : Summable fun M : Matrix (Fin 2) (Fin 2) ℤ =>
      ‖F.coeff M * (bC M ^ j * fjTerm M τ 0) * cexp (π * I * (M 1 1 * τ'))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun M => norm_fullTerm_le F M τ τ' (w := 0) (by simpa using (eps_pos hτ hτ').le) j)
      (summable_fullBound F hτ hτ' hj)
  have hM := hn.of_norm.hasSum
  let e := Equiv.sigmaFiberEquiv (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1)
  have h' := (e.hasSum_iff).mpr hM
  have hs := (e.summable_iff).mpr hn.of_norm
  refine h'.sigma fun c => ?_
  have hf := (hs.sigma_factor c).hasSum
  convert hf using 1
  rw [dSeries, ← tsum_mul_right]
  refine tsum_congr fun M => ?_
  simp only [Function.comp_apply, e, Equiv.sigmaFiberEquiv_apply]
  rw [M.2]

/-- `∂_z F(τ, 0, τ′) = Σ_c ∂_zφ_c(τ, 0)e^{πicτ′}`. -/
theorem hasSum_deriv_slice_one {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    HasSum (fun c : ℤ => deriv (fun w => fjCoeff F c τ w) 0 * cexp (π * I * (c * τ')))
      (deriv (slice F τ τ') 0) := by
  have h := hasSum_fullSeries_zero F hτ hτ' (j := 1) (by norm_num)
  rw [← (deriv_fullSeries_eventuallyEq F hτ hτ' (j := 0) zero_le_one).eq_of_nhds] at h
  convert h using 1
  funext c
  rw [← deriv_dSeries F c zero_le_one hτ, dSeries_zero]

/-- `∂_z²F(τ, 0, τ′) = Σ_c ψ_c(τ)e^{πicτ′}`. -/
theorem hasSum_deriv_slice_two {τ τ' : ℂ} (hτ : 0 < τ.im) (hτ' : 0 < τ'.im) :
    HasSum (fun c : ℤ => psi F c τ * cexp (π * I * (c * τ')))
      (deriv (deriv (slice F τ τ')) 0) := by
  have h := hasSum_fullSeries_zero F hτ hτ' (j := 2) (by norm_num)
  have e1 : deriv (deriv (slice F τ τ')) 0 = deriv (fullSeries F 1 τ τ') 0 :=
    (deriv_fullSeries_eventuallyEq F hτ hτ' (j := 0) zero_le_one).deriv_eq
  have e2 : deriv (fullSeries F 1 τ τ') 0 = fullSeries F 2 τ τ' 0 :=
    (deriv_fullSeries_eventuallyEq F hτ hτ' (j := 1) le_rfl).eq_of_nhds
  rw [e1, e2]
  convert h using 1
  funext c
  rw [psi_eq_psiSeries F c hτ]
  rfl

/-! ## `χ₁₀`: the whole form

Each `ψ_c` of `χ₁₀` is a cusp form of weight 12, so `ψ_c = m_c Δ`. Then
`∂_z²χ₁₀(τ, 0, τ′) = Δ(τ) Σ_c m_c e^{πicτ′}`. The symmetry `τ ↔ τ′` of `χ₁₀` makes the
`τ′`-series a multiple `KΔ(τ′)`. The `q`-expansions then give `K = m₂ = −8π²`. -/

theorem disc_ne_zero (τ : ℍ) : CuspForm.discriminant τ ≠ 0 := discriminant_ne_zero τ

theorem chiTen_h0 (c : ℤ) : ∀ τ : ℂ, 0 < τ.im → fjCoeff chiTen c τ 0 = 0 :=
  fun _ hτ => chiTen_fj_zero c hτ

theorem exists_psi_eq (c : ℤ) :
    ∃ m : ℂ, ∀ τ : ℍ, psi chiTen c τ = m * CuspForm.discriminant τ := by
  obtain ⟨l, hl⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (psiCuspW chiTen c 12 rfl chiTen_isCusp (chiTen_h0 c))
  refine ⟨l, fun τ => ?_⟩
  rw [← psiCuspW_apply chiTen c 12 rfl chiTen_isCusp (chiTen_h0 c), ← hl]
  rfl

/-- The constant `m_c` with `ψ_c = m_c Δ` for `χ₁₀`. -/
noncomputable def mC (c : ℤ) : ℂ := Classical.choose (exists_psi_eq c)

theorem psi_eq_mC (c : ℤ) (τ : ℍ) : psi chiTen c τ = mC c * CuspForm.discriminant τ :=
  Classical.choose_spec (exists_psi_eq c) τ

theorem mC_eq_zero {c : ℤ} (hc : Odd c ∨ c < 0) : mC c = 0 := by
  have hf : (fun w => fjCoeff chiTen c (UpperHalfPlane.I : ℂ) w) = fun _ => 0 := by
    funext w
    rcases hc with h | h
    · exact fjCoeff_eq_zero_of_odd chiTen h _ _
    · exact fjCoeff_eq_zero_of_neg chiTen h _ _
  have hpsi : psi chiTen c UpperHalfPlane.I = 0 := by
    simp only [psi, hf, deriv_const']
  have h := psi_eq_mC c UpperHalfPlane.I
  rw [hpsi] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (discriminant_ne_zero _)

theorem mC_two : mC 2 = -8 * π ^ 2 :=
  mul_right_cancel₀ (discriminant_ne_zero UpperHalfPlane.I)
    ((psi_eq_mC 2 UpperHalfPlane.I).symm.trans (psi_chiTen_two UpperHalfPlane.I))

/-- `∂_z²χ₁₀(τ, 0, τ′)`, through the slice. -/
noncomputable def D2 (τ τ' : ℂ) : ℂ := deriv (deriv (slice chiTen τ τ')) 0

theorem hasSum_D2 (τ τ' : ℍ) :
    HasSum (fun c : ℤ => mC c * cexp (π * I * (c * τ')))
      (D2 τ τ' / CuspForm.discriminant τ) := by
  have h := (hasSum_deriv_slice_two chiTen τ.im_pos τ'.im_pos).div_const
    (CuspForm.discriminant τ)
  convert h using 1
  · funext c
    rw [psi_eq_mC, mul_right_comm (mC c), mul_div_cancel_right₀ _ (disc_ne_zero τ)]
  · rfl

theorem D2_div (τ τ' : ℍ) :
    D2 τ τ' / CuspForm.discriminant τ =
      D2 UpperHalfPlane.I τ' / CuspForm.discriminant UpperHalfPlane.I :=
  (hasSum_D2 τ τ').unique (hasSum_D2 UpperHalfPlane.I τ')

theorem slice_swap_eventuallyEq (τ τ' : ℍ) :
    slice chiTen τ τ' =ᶠ[𝓝 0] slice chiTen τ' τ := by
  filter_upwards [(isOpen_strip _).mem_nhds (mem_strip_zero τ.im_pos τ'.im_pos)] with w hw
  have hε := eps_pos τ.im_pos τ'.im_pos
  have hw' : |w.im| ≤ 3 * eps τ τ' := by
    change |w.im| < eps τ τ' at hw
    linarith
  have hZ := isSiegel_of_abs_im_le τ.im_pos τ'.im_pos hw'
  have h10 : ((-1 : ℂ) ^ (10 : ℤ)) = 1 := by norm_num
  rw [slice_eq chiTen hZ, slice_eq chiTen (isSiegel_swap hZ), chiTen.swap_two hZ, h10, one_mul]

theorem D2_swap (τ τ' : ℍ) : D2 τ τ' = D2 τ' τ :=
  (slice_swap_eventuallyEq τ τ').deriv.deriv_eq

/-- `∂_z²χ₁₀(τ, 0, τ′) = KΔ(τ)Δ(τ′)` for one constant `K`. -/
theorem D2_eq_K (τ τ' : ℍ) :
    D2 τ τ' = D2 UpperHalfPlane.I UpperHalfPlane.I /
      (CuspForm.discriminant UpperHalfPlane.I) ^ 2 *
      CuspForm.discriminant τ * CuspForm.discriminant τ' := by
  set i := UpperHalfPlane.I
  -- `D2 τ τ′ = Δ(τ) G(τ′)` with `G(τ′) = D2 i τ′ / Δ(i)`
  have hG : ∀ τ τ' : ℍ, D2 τ τ' =
      CuspForm.discriminant τ * (D2 i τ' / CuspForm.discriminant i) := fun τ τ' => by
    rw [← D2_div τ τ', mul_div_cancel₀ _ (disc_ne_zero τ)]
  have hGi : ∀ τ' : ℍ, D2 i τ' / CuspForm.discriminant i =
      D2 i i / CuspForm.discriminant i ^ 2 * CuspForm.discriminant τ' := fun τ' => by
    rw [D2_swap i τ', hG τ' i]
    ring
  rw [hG τ τ', hGi τ']
  ring

/-- `m_{2n} = Kτ(n)`, by the `q`-expansion of `Δ`. -/
theorem mC_even (n : ℕ) :
    mC (2 * n) = D2 UpperHalfPlane.I UpperHalfPlane.I /
      (CuspForm.discriminant UpperHalfPlane.I) ^ 2 * ramanujanTau n := by
  obtain ⟨K, hK⟩ : ∃ K, D2 UpperHalfPlane.I UpperHalfPlane.I /
      (CuspForm.discriminant UpperHalfPlane.I) ^ 2 = K := ⟨_, rfl⟩
  rw [hK]
  let P : CuspForm 𝒮ℒ 12 := K • CuspForm.discriminant
  have hP : ∀ τ : ℍ, P τ = K * CuspForm.discriminant τ := fun τ => rfl
  -- reindex `c = 2n`
  let ι : ℕ → ℤ := fun n => 2 * (n : ℤ)
  have hι : Function.Injective ι := fun a b h => by simpa [ι] using h
  have hrange : ∀ c ∉ Set.range ι, mC c * cexp (π * I * (c * (UpperHalfPlane.I : ℂ))) = 0 := by
    intro c hc
    rw [mC_eq_zero, zero_mul]
    rcases Int.even_or_odd c with ⟨m, hm⟩ | ho
    · rcases lt_or_ge c 0 with hneg | hnn
      · exact Or.inr hneg
      · have hm0 : 0 ≤ m := by omega
        exact absurd ⟨m.toNat, by simp only [ι, Int.toNat_of_nonneg hm0]; omega⟩ hc
    · exact Or.inl ho
  have e1 : ∀ n, mC (ι n) = (UpperHalfPlane.qExpansion 1 P).coeff n := by
    refine ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (fun τ => ?_)
    have hrange' : ∀ c ∉ Set.range ι, mC c * cexp (π * I * (c * (τ : ℂ))) = 0 := by
      intro c hc
      rw [mC_eq_zero, zero_mul]
      rcases Int.even_or_odd c with ⟨m, hm⟩ | ho
      · rcases lt_or_ge c 0 with hneg | hnn
        · exact Or.inr hneg
        · have hm0 : 0 ≤ m := by omega
          exact absurd ⟨m.toNat, by simp only [ι, Int.toNat_of_nonneg hm0]; omega⟩ hc
      · exact Or.inl ho
    have h := (hι.hasSum_iff hrange').mpr (hasSum_D2 UpperHalfPlane.I τ)
    have hK : D2 UpperHalfPlane.I τ / CuspForm.discriminant UpperHalfPlane.I = P τ := by
      rw [hP, D2_eq_K, hK, mul_right_comm K,
        mul_div_cancel_right₀ _ (disc_ne_zero UpperHalfPlane.I)]
    rw [← hK]
    convert h using 1
    funext n
    simp only [Function.comp_apply, ι, smul_eq_mul, Function.Periodic.qParam,
      ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have e2 : ∀ n, K * (ramanujanTau n : ℂ) = (UpperHalfPlane.qExpansion 1 P).coeff n := by
    refine ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (fun τ => ?_)
    have h := (ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL τ).mul_left K
    rw [hP τ]
    convert h using 1
    funext m
    rw [smul_eq_mul, CuspForm.coe_discriminant, TauTrack.ramanujanTau_spec]
    ring
  exact (e1 n).trans (e2 n).symm

/-- `K = m₂ = −8π²`. -/
theorem D2_I_I :
    D2 UpperHalfPlane.I UpperHalfPlane.I / (CuspForm.discriminant UpperHalfPlane.I) ^ 2 =
      -8 * π ^ 2 := by
  have h := mC_even 1
  simp only [Nat.cast_one, mul_one, ramanujanTau_one, Int.cast_one, mC_two] at h
  exact h.symm

/-- **Every index**: `∂_z²φ_{10,n}(τ, 0) = −8π²τ(n)Δ(τ)`, where `φ_{10,n}` is the
Fourier–Jacobi coefficient of `χ₁₀` at `e^{2πinτ′}` (that is, `c = 2n`). -/
theorem psi_chiTen_even (n : ℕ) (τ : ℍ) :
    psi chiTen (2 * n) τ = -8 * π ^ 2 * ramanujanTau n * CuspForm.discriminant τ := by
  rw [psi_eq_mC, mC_even, D2_I_I]

/-- **Igusa's `χ₁₀` vanishes to order exactly two on the diagonal of `ℍ₂`**: at `diag(τ, τ′)`,
`χ₁₀ = 0`, `∂_zχ₁₀ = 0` and `∂_z²χ₁₀ = −8π²Δ(τ)Δ(τ′) ≠ 0`. Here `w ↦ slice χ₁₀ τ τ′ w` agrees
with `χ₁₀(τ, w, τ′)` near `w = 0` (`slice_eq`). -/
theorem orderTwo_chiTen_diag (τ τ' : ℍ) :
    slice chiTen τ τ' 0 = 0 ∧ deriv (slice chiTen τ τ') 0 = 0 ∧
      deriv (deriv (slice chiTen τ τ')) 0 =
        -8 * π ^ 2 * CuspForm.discriminant τ * CuspForm.discriminant τ' ∧
      -8 * π ^ 2 * CuspForm.discriminant τ * CuspForm.discriminant τ' ≠ 0 := by
  have hZ := isSiegel_of_abs_im_le τ.im_pos τ'.im_pos (w := 0)
    (by simpa using (eps_pos τ.im_pos τ'.im_pos).le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [slice_eq chiTen hZ]
    exact apply_diag_eq_zero chiTen chiTen_isCusp (by norm_num) hZ
  · refine (hasSum_deriv_slice_one chiTen τ.im_pos τ'.im_pos).unique ?_
    have hz : (fun c : ℤ => deriv (fun w => fjCoeff chiTen c τ w) 0 *
        cexp (π * I * (c * (τ' : ℂ)))) = fun _ => 0 := by
      funext c
      rw [deriv_fjCoeff_zero chiTen c (by decide) τ.im_pos, zero_mul]
    rw [hz]
    exact hasSum_zero
  · change D2 τ τ' = _
    rw [D2_eq_K, D2_I_I]
  · have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ))
      (discriminant_ne_zero τ)) (discriminant_ne_zero τ')

end TauTrack.S73.DiagonalOrderTwo
