module

public import TauTrack.Braiding.HeatIndex
public import TauTrack.Siegel.PlusSpaceComponents

/-!
# The heat operator is the Serre derivative of the theta components (S76)

A Jacobi cusp form of index `N` is `φ = Σ_μ h_μ θ_μ` (`PlusSpace.CompData`), with components
`h_μ(τ) = Σ_D b_μ(D) e(Dτ/4N)` of weight `k − ½` for a matrix multiplier. The theta functions
solve the heat equation, so the heat operator only sees the components:

  `L_{k,N} φ = (8πiN∂_τ − ∂_z² + βE₂) φ = −16π²N · Σ_μ (ϑ_{k−½} h_μ) θ_μ`,

with `ϑ_w = (2πi)⁻¹ d/dτ − (w/12)E₂` the Serre derivative in weight `w = k − ½`, and
`16π²N(k − ½)/12 = β = 2π²N(2k − 1)/3`.

* `serreC`: the Serre derivative on functions on `ℂ`; on `ℍ` it is Mathlib's `serreDerivative`
  (`serreC_comp_ofComplex`).
* **`serreC_S`**: equivariance in any weight `w ∈ ℂ` and for any matrix multiplier. If
  `h_μ(−1/τ) = j(τ) Σ_ν M_{μν} h_ν(τ)` with `j′ = (w/τ)j`, then
  `ϑ_w h_μ(−1/τ) = τ² j(τ) Σ_ν M_{μν} ϑ_w h_ν(τ)`. The defect of `E₂` cancels the derivative of
  `j` because `1/(2πi) + i/(2π) = 0`.
* `hasDerivAt_sFactorLevel`: the weight factor `j(σ) = σᵏ(−2Niσ)^{−1/2}` has `j′ = ((k − ½)/σ)j`.
* `hasDerivAt_qser`, `hasSum_qmul`: termwise derivative and Cauchy product with `Σ aᵢqⁱ` for the
  component series.
* **`serreFam`**: the family `ϑ_w h_μ` as a `CompData`, with coefficients
  `b'_μ(D) = (D/4N)b_μ(D) − (w/12)Σᵢ cE2(i)b_μ(D − 4Ni)` (`comp_serreFam`), and
  **`sLaw_serreFam`**: the `S`-law of weight `k` passes to weight `k + 2` at `w = k − ½`.
  So **`heatJacobiForm`** is a Jacobi cusp form of weight `k + 2`, index `N`.
* **`modHeat_jc`** (coefficients) and **`modHeatOp_jacobiFun`** (functions): the modified heat
  operator `HeatIndex.modHeatOp k N` is `−16π²N` times `heatJacobiForm`; **`modHeatOp_eq_sum`**
  writes it on the theta components.
* **`exists_heat_jacobiForm`**: for every Jacobi cusp form `φ` of even weight `k` and index `N`
  (corpus `JacobiForm`), `L_{k,N} φ / (−16π²N)` is a Jacobi cusp form of weight `k + 2`.

Classical: Eichler–Zagier, *The theory of Jacobi forms* (1985), §3 and §5 (the heat operator and
the theta decomposition); the Serre derivative on vector-valued modular forms for the Weil
representation `[memory]`. No novelty is claimed.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Braiding.SerreHeat

open Siegel Siegel.PlusSpace HeatIndex

/-! ## The Serre derivative and its equivariance -/

/-- **The Serre derivative of weight `w`** on functions on `ℂ`:
`ϑ_w h = (2πi)⁻¹h′ − (w/12)E₂h`. -/
noncomputable def serreC (w : ℂ) (h : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * deriv h τ - w * 12⁻¹ * E2c τ * h τ

/-- On `ℍ`, `serreC` is Mathlib's `serreDerivative`. -/
theorem serreC_comp_ofComplex (w : ℂ) (F : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    serreC w (F ∘ UpperHalfPlane.ofComplex) τ = Derivative.serreDerivative w F τ := by
  simp [serreC, Derivative.serreDerivative_apply, Derivative.normalizedDerivOfComplex, E2c]

/-- **Equivariance of the Serre derivative**, in any weight `w ∈ ℂ` and for any matrix
multiplier: if `h_μ(−1/τ) = j(τ) Σ_ν M_{μν} h_ν(τ)` and `j′ = (w/τ) j`, then
`ϑ_w h_μ(−1/τ) = τ² j(τ) Σ_ν M_{μν} ϑ_w h_ν(τ)`. -/
theorem serreC_S {ι : Type*} [Fintype ι] {h : ι → ℂ → ℂ} {j : ℂ → ℂ} (M : ι → ι → ℂ) {w : ℂ}
    (hd : ∀ μ (τ : ℂ), 0 < τ.im → DifferentiableAt ℂ (h μ) τ)
    (hj : ∀ τ : ℂ, 0 < τ.im → HasDerivAt j (w / τ * j τ) τ)
    (hS : ∀ τ : ℂ, 0 < τ.im → ∀ μ, h μ (-1 / τ) = j τ * ∑ ν, M μ ν * h ν τ)
    {τ : ℂ} (hτ : 0 < τ.im) (μ : ι) :
    serreC w (h μ) (-1 / τ) = τ ^ 2 * j τ * ∑ ν, M μ ν * serreC w (h ν) τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL := (hd μ _ (im_neg_inv_pos hτ)).hasDerivAt.comp τ (hasDerivAt_neg_one_div hτ0)
  have hsum : HasDerivAt (fun t ↦ ∑ ν, M μ ν * h ν t) (∑ ν, M μ ν * deriv (h ν) τ) τ :=
    HasDerivAt.fun_sum fun ν _ ↦ (hd ν τ hτ).hasDerivAt.const_mul (M μ ν)
  have hR := (hj τ hτ).mul hsum
  have key := hL.unique (hR.congr_of_eventuallyEq (by
    filter_upwards [(Complex.continuous_im.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi).mem_nhds
      (show τ ∈ Complex.im ⁻¹' Set.Ioi 0 from hτ)] with t (ht : 0 < t.im)
    exact hS t ht μ))
  set S := ∑ ν, M μ ν * h ν τ with hSdef
  set S' := ∑ ν, M μ ν * deriv (h ν) τ with hS'def
  have hD : deriv (h μ) (-1 / τ) = τ ^ 2 * (w / τ * j τ * S + j τ * S') := by
    rw [← key]
    field_simp
  have hsplit : ∑ ν, M μ ν * serreC w (h ν) τ =
      (2 * π * I)⁻¹ * S' - w * 12⁻¹ * E2c τ * S := by
    rw [hS'def, hSdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [serreC]; ring
  rw [serreC, hD, E2c_S hτ, hS τ hτ μ, hsplit]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-! ## The weight factor `σᵏ(−2Niσ)^{−1/2}` -/

variable {N : ℕ} [NeZero N]

variable (N) in
/-- **`j′ = ((k − ½)/σ) j`** for the weight factor `j = sFactorLevel N k` of weight `k − ½`. -/
theorem hasDerivAt_sFactorLevel (k : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    HasDerivAt (sFactorLevel N k) (((k : ℂ) - 1 / 2) / σ * sFactorLevel N k σ) σ := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hu : HasDerivAt (fun σ : ℂ ↦ -I * (2 * N * σ)) (-I * (2 * N)) σ := by
    simpa using ((hasDerivAt_id σ).const_mul (2 * (N : ℂ))).const_mul (-I)
  have hslit : -I * (2 * N * σ) ∈ slitPlane := by
    refine Or.inl ?_
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.mul_im]
    simp
    positivity
  have hA := hu.cpow_const (c := 1 / 2) hslit
  have hu0 : -I * (2 * N * σ) ≠ 0 := by
    simp [hσ0, hN, Complex.I_ne_zero]
  have hA0 : (-I * (2 * N * σ)) ^ (1 / 2 : ℂ) ≠ 0 :=
    PlusCuspFormLevel.cpow_ne_zero_level (N := N) hσ
  have hz := hasDerivAt_zpow k σ (Or.inl hσ0)
  have := hz.div hA hA0
  convert this using 1
  · funext x
    rfl
  rw [Complex.cpow_sub _ _ hu0, Complex.cpow_one, zpow_sub_one₀ hσ0, sFactorLevel]
  field_simp

omit [NeZero N] in
variable (N) in
theorem sFactorLevel_add_two (k : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    sFactorLevel N (k + 2) σ = σ ^ 2 * sFactorLevel N k σ := by
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
  rw [sFactorLevel, sFactorLevel, zpow_add₀ hσ0, zpow_two]
  ring

/-! ## Derivatives and `E₂`-products of `q`-series -/

/-- Termwise derivative of `qser b = Σ b(n) e(nx)`. -/
theorem hasDerivAt_qser {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0) {x : ℂ}
    (hx : 0 < x.im) :
    HasDerivAt (qser b) (∑' n : ℤ, b n * (2 * π * I * n) * cexp (2 * π * I * (n * x))) x ∧
      Summable fun n : ℤ ↦ b n * (2 * π * I * n) * cexp (2 * π * I * (n * x)) := by
  set W : ℤ → ℂ := fun n ↦ 2 * π * I * n with hWdef
  have hterm : ∀ (n : ℤ) (t : ℂ), cexp (2 * π * I * (n * t)) = cexp (W n * t) := fun n t ↦ by
    simp only [hWdef]
    ring_nf
  have key : Summable fun n ↦ ‖b n‖ * Real.exp ((W n * x).re + x.im / 2 * ‖W n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hb (x.im / 2) (by linarith))
    by_cases hn : n ≤ 0
    · rw [hb0 n hn]
      simp
    push Not at hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hW : ‖W n‖ = 2 * π * n := by
      simp only [hWdef]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hn']
      ring
    have hre : (W n * x).re = -(2 * π * n * x.im) := by
      simp only [hWdef]
      simp [Complex.mul_re, Complex.mul_im]
    rw [hW, hre]
    apply le_of_eq
    congr 2
    ring
  obtain ⟨hd, hs⟩ := hasDerivAt_tsum_exp_local (R := x.im / 2) (by linarith) key
  have e : qser b = fun t ↦ ∑' n, b n * cexp (W n * t) :=
    funext fun t ↦ tsum_congr fun n ↦ by rw [hterm]
  refine ⟨?_, hs.congr fun n ↦ by rw [hterm]⟩
  rw [e]
  convert hd using 1
  exact tsum_congr fun n ↦ by rw [hterm]

/-- `(n, i) ↦ (i, n − Li)`. -/
def shiftEquiv (L : ℕ) : ℤ × ℕ ≃ ℕ × ℤ where
  toFun p := (p.2, p.1 - L * p.2)
  invFun p := (p.2 + L * p.1, p.1)
  left_inv p := by
    obtain ⟨n, i⟩ := p
    simp only [Prod.mk.injEq, and_true]
    ring
  right_inv p := by
    obtain ⟨i, n⟩ := p
    simp only [Prod.mk.injEq, true_and]
    ring

@[simp]
theorem shiftEquiv_apply (L : ℕ) (n : ℤ) (i : ℕ) : shiftEquiv L (n, i) = (i, n - L * i) := rfl

/-- **Cauchy product** of `Σ aᵢ e(iLx)` (`i ∈ ℕ`) with `Σ b(n) e(nx)` (`b = 0` for `n ≤ 0`):
coefficients `Σ_{i ≤ n} aᵢ b(n − Li)`. -/
theorem hasSum_qmul {a : ℕ → ℂ} {b : ℤ → ℂ} {L : ℕ} (hL : 0 < L) (hb0 : ∀ n ≤ 0, b n = 0)
    {x A B : ℂ} (hA : HasSum (fun i : ℕ ↦ a i * cexp (2 * π * I * (i * (L * x)))) A)
    (hB : HasSum (fun n : ℤ ↦ b n * cexp (2 * π * I * (n * x))) B) :
    HasSum (fun n : ℤ ↦ (∑ i ∈ Finset.range (n.toNat + 1), a i * b (n - L * i)) *
      cexp (2 * π * I * (n * x))) (A * B) := by
  have hAn := (summable_norm_iff (E := ℂ)).mpr hA.summable
  have hBn := (summable_norm_iff (E := ℂ)).mpr hB.summable
  have hPs : Summable fun p : ℕ × ℤ ↦ a p.1 * cexp (2 * π * I * (p.1 * (L * x))) *
      (b p.2 * cexp (2 * π * I * (p.2 * x))) := by
    have := Summable.mul_norm hAn hBn
    exact Summable.of_norm this
  have hP := hA.mul hB hPs
  have hP' := ((shiftEquiv L).hasSum_iff).mpr hP
  refine hP'.prod_fiberwise fun n ↦ ?_
  have hf : (fun i : ℕ ↦ ((fun p : ℕ × ℤ ↦ a p.1 * cexp (2 * π * I * (p.1 * (L * x))) *
      (b p.2 * cexp (2 * π * I * (p.2 * x)))) ∘ shiftEquiv L) (n, i)) =
      fun i ↦ a i * b (n - L * i) * cexp (2 * π * I * (n * x)) := by
    funext i
    simp only [Function.comp_apply, shiftEquiv_apply]
    rw [show a i * cexp (2 * π * I * (i * (L * x))) *
        (b (n - L * i) * cexp (2 * π * I * (((n - L * i : ℤ) : ℂ) * x))) =
        a i * b (n - L * i) * (cexp (2 * π * I * (i * (L * x))) *
          cexp (2 * π * I * (((n - L * i : ℤ) : ℂ) * x))) by ring, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hf, Finset.sum_mul]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  have h1 : (i : ℤ) ≤ L * i := by
    have : (1 : ℤ) ≤ L := by exact_mod_cast hL
    nlinarith [Int.natCast_nonneg i]
  rw [hb0 _ (by omega), mul_zero, zero_mul]

/-! ## The Serre derivative of the theta components -/

section Components

variable (F : CompData N) (w : ℂ)

/-- **The coefficients of `ϑ_w F_μ`**:
`b'_μ(D) = (D/4N)·b_μ(D) − (w/12)·Σ_{i ≤ D} cE2(i)·b_μ(D − 4Ni)`. -/
noncomputable def serreB (μ : ZMod (2 * N)) (D : ℤ) : ℂ :=
  D / (4 * N) * F.b μ D -
    w * 12⁻¹ * ∑ i ∈ Finset.range (D.toNat + 1), S56.cE2 i * F.b μ (D - 4 * N * i)

/-- `ϑ_w F_μ = Σ_D b'_μ(D) e(Dτ/4N)`: termwise derivative and the Cauchy product with `E₂`. -/
theorem hasSum_serreB (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℤ ↦ serreB F w μ D * cexp (2 * π * I * (D * (τ / (4 * N)))))
      (serreC w (F.comp μ) τ) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hx := im_div_four_mul_pos N hτ
  obtain ⟨hd, hs⟩ := hasDerivAt_qser (F.qsummable μ) (F.nonpos μ) hx
  have hdiv : HasDerivAt (fun t : ℂ ↦ t / (4 * N)) (1 / (4 * N)) τ := by
    simpa using (hasDerivAt_id τ).div_const (4 * (N : ℂ))
  have hcomp : HasDerivAt (F.comp μ) ((∑' D : ℤ, F.b μ D * (2 * π * I * D) *
      cexp (2 * π * I * (D * (τ / (4 * N))))) * (1 / (4 * N))) τ := by
    have h := HasDerivAt.comp (h₂ := qser (F.b μ)) (h := fun t : ℂ ↦ t / (4 * N)) τ hd hdiv
    exact h
  have h1 : HasSum (fun D : ℤ ↦ D / (4 * N) * F.b μ D * cexp (2 * π * I * (D * (τ / (4 * N)))))
      ((2 * π * I)⁻¹ * deriv (F.comp μ) τ) := by
    rw [hcomp.deriv]
    convert hs.hasSum.mul_left ((2 * π * I)⁻¹ * (1 / (4 * N))) using 1
    · funext D
      field_simp
    · ring
  have e : ((4 * N : ℕ) : ℂ) * (τ / (4 * N)) = τ := by
    push_cast
    field_simp
  have hE : HasSum (fun i : ℕ ↦ S56.cE2 i * cexp (2 * π * I * (i * (((4 * N : ℕ) : ℂ) *
      (τ / (4 * N)))))) (E2c τ) := by
    simp only [e]
    exact hasSum_E2c hτ
  have h2 := hasSum_qmul (L := 4 * N) (by have := NeZero.ne N; omega) (F.nonpos μ) hE
    (hasSum_qser (F.qsummable μ) (F.nonpos μ) hx)
  have hc : F.comp μ τ = qser (F.b μ) (τ / (4 * N)) := rfl
  convert h1.sub (h2.mul_left (w * 12⁻¹)) using 1
  · funext D
    simp only [serreB]
    push_cast
    ring
  · rw [serreC, hc]
    ring

theorem qsummable_serreB (μ : ZMod (2 * N)) : QSummable (serreB F w μ) := by
  intro y hy
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hx : (4 * N * (y * I) : ℂ) / (4 * N) = y * I := by field_simp
  have hτ : 0 < (4 * N * (y * I) : ℂ).im := by
    simp
    positivity
  have h := (summable_norm_iff (E := ℂ)).mpr (hasSum_serreB F w μ hτ).summable
  refine h.congr fun D ↦ ?_
  rw [norm_mul, hx, norm_cexp_qn]
  simp

/-- **The family `ϑ_w F_μ`** as a `CompData`. -/
noncomputable def serreFam : CompData N where
  b := serreB F w
  qsummable := qsummable_serreB F w
  nonpos μ D hD := by
    simp [serreB, F.nonpos μ D hD, show D.toNat = 0 by omega]
  support μ D h := by
    have h' : ∀ i : ℕ, F.b μ (D - 4 * N * i) = 0 := fun i ↦ F.support μ _ (by
      rwa [show D - 4 * N * i + (μ.val : ℤ) ^ 2 = (D + (μ.val : ℤ) ^ 2) + 4 * N * (-(i : ℤ)) by
        ring, Int.add_mul_emod_self_left])
    simp only [serreB, F.support μ D h, h', mul_zero, Finset.sum_const_zero, sub_zero]
  neg μ := by
    funext D
    simp [serreB, F.neg]

/-- **The components of `serreFam F w` are the Serre derivatives `ϑ_w F_μ`.** -/
theorem comp_serreFam (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) :
    (serreFam F w).comp μ τ = serreC w (F.comp μ) τ :=
  (hasSum_qser ((serreFam F w).qsummable μ) ((serreFam F w).nonpos μ)
    (im_div_four_mul_pos N hτ)).unique (hasSum_serreB F w μ hτ)

/-- **The `S`-law passes from weight `k` to weight `k + 2`** under `ϑ_{k−½}`
(`serreC_S` with the factor `sFactorLevel N k` of weight `k − ½`). -/
theorem sLaw_serreFam {k : ℤ} (hS : F.SLaw k) : (serreFam F ((k : ℂ) - 1 / 2)).SLaw (k + 2) := by
  intro τ hτ μ
  rw [comp_serreFam F _ μ (im_neg_inv_pos hτ),
    serreC_S (fun μ ν : ZMod (2 * N) ↦ phase4N N (2 * μ.val * ν.val))
      (fun μ τ hτ ↦ F.differentiableAt_comp μ hτ) (fun τ hτ ↦ hasDerivAt_sFactorLevel N k hτ)
      hS hτ μ, sFactorLevel_add_two N k hτ]
  simp only [comp_serreFam F _ _ hτ]

/-- **The Jacobi cusp form `ϑ_{k−½}φ` of weight `k + 2`**, `φ = Σ_μ F_μθ_μ`: by
`modHeatOp_jacobiFun` it is `L_{k,N}φ/(−16π²N)`. -/
noncomputable def heatJacobiForm {k : ℤ} (hS : F.SLaw k) : JacobiForm (k + 2) N :=
  (serreFam F ((k : ℂ) - 1 / 2)).toJacobiForm (sLaw_serreFam F hS)

/-! ## The reading: `L_{k,N} = −16π²N · ϑ_{k−½}` on the theta components -/

/-- **On coefficients**: `modHeat k N c = −16π²N · c'`, with `c(n, r) = b_r(4Nn − r²)` and
`c'` the coefficients of `serreFam F (k − ½)`. The constants match because
`16π²N(k − ½)/12 = 2π²N(2k − 1)/3`. -/
theorem modHeat_jc (k : ℤ) (n r : ℤ) :
    HeatIndex.modHeat k N (fun n r ↦ F.jc n r) n r =
      -(16 * π ^ 2 * N) * (serreFam F ((k : ℂ) - 1 / 2)).jc n r := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set D := 4 * (N : ℤ) * n - r ^ 2 with hD
  set g : ℕ → ℂ := fun i ↦ S56.cE2 i * F.b (r : ZMod (2 * N)) (D - 4 * N * i) with hg
  have hz : ∀ i : ℕ, ((n : ℤ) < i ∨ D < i) → g i = 0 := by
    intro i hi
    simp only [hg]
    rw [F.nonpos _ _ ?_, mul_zero]
    rcases hi with h | h
    · have : (N : ℤ) * n ≤ N * i := mul_le_mul_of_nonneg_left h.le (by positivity)
      nlinarith [sq_nonneg r]
    · have : (i : ℤ) ≤ 4 * N * i := le_mul_of_one_le_left (Int.natCast_nonneg i) (by linarith)
      linarith
  have hsum : JacobiMul.mulCoef S56.cE2 (fun n r ↦ F.jc n r) n r =
      ∑ i ∈ Finset.range (D.toNat + 1), g i := by
    unfold JacobiMul.mulCoef CompData.jc
    have hg' : ∀ i ∈ Finset.range (n.toNat + 1),
        S56.cE2 i * F.b (r : ZMod (2 * N)) (4 * N * (n - i) - r ^ 2) = g i := fun i _ ↦ by
      simp only [hg, hD]
      congr 2
      ring
    rw [Finset.sum_congr rfl hg']
    have e1 := Finset.sum_subset (f := g)
      (Finset.range_subset_range.mpr
        (show n.toNat + 1 ≤ n.toNat + D.toNat + 1 by omega)) fun i _ hni ↦ by
          rw [Finset.mem_range, not_lt] at hni
          exact hz i (Or.inl (by omega))
    have e2 := Finset.sum_subset (f := g)
      (Finset.range_subset_range.mpr
        (show D.toNat + 1 ≤ n.toNat + D.toNat + 1 by omega)) fun i _ hni ↦ by
          rw [Finset.mem_range, not_lt] at hni
          exact hz i (Or.inr (by omega))
    exact e1.trans e2.symm
  simp only [HeatIndex.modHeat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum]
  simp only [HeatIndex.heatC, HeatIndex.heatBeta, CompData.jc, serreFam, serreB, hg]
  rw [← hD]
  push_cast [hD]
  field_simp
  ring

/-- **On functions**: `L_{k,N}φ = −16π²N · (ϑ_{k−½}-family)`, `φ = Σ_μ F_μθ_μ`. -/
theorem modHeatOp_jacobiFun (k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HeatIndex.modHeatOp k N F.jacobiFun τ z =
      -(16 * π ^ 2 * N) * (serreFam F ((k : ℂ) - 1 / 2)).jacobiFun τ z := by
  have hneg : ∀ n r : ℤ, n < 0 → F.jc n r = 0 := fun n r hn ↦ F.jc_eq_zero (by
    have : (0 : ℤ) ≤ N := Int.natCast_nonneg N
    nlinarith [sq_nonneg r])
  refine (HeatIndex.hasSum_modHeat (c := fun n r ↦ F.jc n r) hneg
    (fun τ hτ z ↦ F.hasSum_jacobiFun hτ z) hτ z).unique ?_
  convert ((serreFam F ((k : ℂ) - 1 / 2)).hasSum_jacobiFun hτ z).mul_left
    (-(16 * π ^ 2 * N) : ℂ) using 1
  funext nr
  rw [modHeat_jc]
  ring

/-- **The heat operator only sees the theta components**:
`L_{k,N}(Σ_μ F_μθ_μ) = −16π²N · Σ_μ (ϑ_{k−½}F_μ) θ_μ`. -/
theorem modHeatOp_eq_sum (k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HeatIndex.modHeatOp k N F.jacobiFun τ z = -(16 * π ^ 2 * N) *
      ∑ μ : ZMod (2 * N), serreC ((k : ℂ) - 1 / 2) (F.comp μ) τ * thetaIndex N μ.val τ z := by
  rw [modHeatOp_jacobiFun F k hτ z, CompData.jacobiFun]
  simp only [comp_serreFam F _ _ hτ]

end Components

/-- **`L_{k,N}` on Jacobi cusp forms**: for every Jacobi cusp form `φ` of even weight `k` and
index `N`, `L_{k,N}φ = −16π²N·ψ` for a Jacobi cusp form `ψ` of weight `k + 2`. -/
theorem exists_heat_jacobiForm {k : ℤ} (hk : Even k) (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) :
    ∃ ψ : JacobiForm (k + 2) N, ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HeatIndex.modHeatOp k N φ.toFun τ z = -(16 * π ^ 2 * N) * ψ.toFun τ z := by
  set F := CompData.ofJacobi φ hc hcusp hk
  refine ⟨heatJacobiForm F (CompData.sLaw_ofJacobi φ hc hcusp hk), fun τ hτ z ↦ ?_⟩
  have hneg : ∀ n r : ℤ, n < 0 → c n r = 0 := fun n r hn ↦ hcusp n r (by
    have : (0 : ℤ) ≤ N := Int.natCast_nonneg N
    nlinarith [sq_nonneg r])
  have e : (fun n r ↦ F.jc n r) = c :=
    funext₂ fun n r ↦ CompData.jc_ofJacobi φ hc hcusp hk n r
  refine (HeatIndex.hasSum_modHeat (m := (N : ℂ)) (k := k) hneg hc hτ z).unique ?_
  convert ((serreFam F ((k : ℂ) - 1 / 2)).hasSum_jacobiFun hτ z).mul_left
    (-(16 * π ^ 2 * N) : ℂ) using 1
  · funext nr
    rw [← e, modHeat_jc]
    ring
  · rfl

end TauTrack.Braiding.SerreHeat
