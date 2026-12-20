/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GenusOneBSD.CentralValuePeriod

/-!
# The Eichler integral of a weight-two cusp form on `Γ₀(N)` under `Γ₀(N)` and `w_N`

Let `f` be a cusp form of weight 2 on `Γ₀(N)`, `𝓔_f(τ) = 2πi ∫_{i∞}^τ f(z) dz` its Eichler integral
(TauCeti's `eichlerIntegral 1 1 f`, here `eichler f`), and `w_N τ = −1/(Nτ)` the Fricke involution.
Write `FrickeEigen f ε` for `f(w_N τ) = ε N τ² f(τ)` on `ℍ`, that is `f ∣₂ W_N = ε f`.

## Main results

* `eichler_smul`: `𝓔_f(γτ) = 𝓔_f(τ) + 2πi·∫_{i∞}^{γ i∞} f(z) dz` for `γ ∈ Γ₀(N)`: the Eichler integral
  moves by `2πi` times a period of `f` (`Manin.LevelN.period`). From TauCeti's transformation law of
  the Eichler integral at `n = 0`.
* `exists_eichler_fricke_sub_eq`, `frickeEigen_of_eichler_fricke_sub_eq`: **`f ∣₂ W_N = ε f` if and
  only if `𝓔_f(w_N τ) − ε 𝓔_f(τ)` is constant on `ℍ`.**
* `frickeEigen_of_slash`: TauCeti's slash form `f ∣[2] W_N = ε f` gives `FrickeEigen f ε`.
* `L_one_eq_two_mul_eichler`: **if `f ∣₂ W_N = −f`, then `L(f, 1) = 2 𝓔_f(i/√N)`.** The integral
  `L(f, 1) = 2π ∫₀^∞ f(it) dt` is folded at the fixed point `1/√N` of `t ↦ 1/(Nt)`.
* `eichler_fricke_add_eq_L_one`: if `f ∣₂ W_N = −f`, then `𝓔_f(w_N τ) + 𝓔_f(τ) = L(f, 1)` for every
  `τ ∈ ℍ`: the image of the cusp `0` under `τ ↦ 𝓔_f(τ)` is `L(f, 1)`.
* `eichler_frickeFixedPoint_im`, `L_one_im_eq_zero`: with real `q`-coefficients, `𝓔_f(i/√N)` and
  `L(f, 1)` are real.

These are `GenusOneFricke.exists_eich_fricke_add_eq` and `CentralValuePeriod.L_cusp_one_eq_two_mul_eich`
for every weight-two cusp form on `Γ₀(N)`, not only the half-differences of theta series of
`HalfDiffData`, and the second without a positivity hypothesis. `N` need not be prime.

Classical source: M. Eichler, *Eine Verallgemeinerung der Abelschen Integrale*, Math. Z. 67 (1957);
B. Birch, *Elliptic curves over `ℚ`: a progress report*, Proc. Sympos. Pure Math. 20 (1971), for
`L(f, 1)` as the image of the cusp `0` (recalled).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real MeasureTheory Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup
open TauCeti TauCeti.ModularForm TauTrack.HeegnerBridge
open scoped MatrixGroups Manifold ModularForm

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.EichlerFricke

variable {N : ℕ} [NeZero N] (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)

/-! ### The Eichler integral and its derivative -/

/-- **The Eichler integral** `𝓔_f(τ) = 2πi ∫_{i∞}^τ f(z) dz` of a weight-two cusp form on `Γ₀(N)`. -/
def eichler : ℍ → ℂ := eichlerIntegral 1 1 f

theorem mdiff_eichler : MDiff (eichler f) :=
  mdifferentiable_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map N))
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) 1

omit [NeZero N] in
theorem D_eichler (τ : ℍ) : 𝒟 (eichler f) τ = f τ := by
  have h := congrFun (TauCeti.CuspFormClass.iterate_normalizedDerivOfComplex_eichlerIntegral
    f one_pos (one_mem_strictPeriods_Gamma0_map N) 0) τ
  unfold eichler
  simpa only [zero_add, Function.iterate_one] using h

/-- `d/dz 𝓔_f(z) = 2πi f(z)`. -/
theorem hasDerivAt_eichler {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (eichler f ∘ ofComplex) (2 * π * I * f (ofComplex z)) z := by
  have hUo : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hE := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eichler f)
  have hdiff := (hE.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
  have h1 : ((ofComplex z : ℍ) : ℂ) = z := Instances.coe_ofComplex_of_im_pos hz
  have he1 := Instances.deriv_comp_ofComplex_eq (eichler f) (ofComplex z)
  rw [h1, D_eichler] at he1
  rwa [he1] at hdiff

omit [NeZero N] in
private theorem hasDerivAt_neg_one_div_mul [NeZero N] {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ -1 / ((N : ℂ) * s)) (1 / ((N : ℂ) * z ^ 2)) z := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : HasDerivAt (fun s : ℂ ↦ (N : ℂ) * s) (N : ℂ) z :=
    ((hasDerivAt_id z).const_mul (N : ℂ)).congr_deriv (mul_one _)
  refine ((hasDerivAt_const z (-1 : ℂ)).div hmul (mul_ne_zero hN0 hz)).congr_deriv ?_
  field_simp [hN0, hz]
  ring

omit [NeZero N] in
theorem coe_fricke_ofComplex [NeZero N] {z : ℂ} (hz : 0 < z.im) :
    ((fricke N (ofComplex z) : ℍ) : ℂ) = -1 / ((N : ℂ) * z) := by
  rw [coe_fricke, Instances.coe_ofComplex_of_im_pos hz]

/-- `d/dz 𝓔_f(w_N z) = 2πi f(w_N z)/(N z²)`. -/
theorem hasDerivAt_eichler_fricke {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun s : ℂ ↦ (eichler f ∘ ofComplex) (-1 / ((N : ℂ) * s)))
      (2 * π * I * f (fricke N (ofComplex z)) * (1 / ((N : ℂ) * z ^ 2))) z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hw_im : 0 < (-1 / ((N : ℂ) * z)).im := by
    rw [← coe_fricke_ofComplex hz]
    exact (fricke N (ofComplex z)).im_pos
  have hEw := hasDerivAt_eichler f hw_im
  have hof : (ofComplex (-1 / ((N : ℂ) * z)) : ℍ) = fricke N (ofComplex z) := by
    apply UpperHalfPlane.ext
    rw [coe_fricke_ofComplex hz, Instances.coe_ofComplex_of_im_pos hw_im]
  rw [hof] at hEw
  exact HasDerivAt.comp (h₂ := eichler f ∘ ofComplex) (h := fun s : ℂ ↦ -1 / ((N : ℂ) * s)) z
    hEw (hasDerivAt_neg_one_div_mul hz0)

/-! ### The Eichler integral under `Γ₀(N)` -/

/-- **The Eichler integral moves by a period under `Γ₀(N)`**:
`𝓔_f(γτ) = 𝓔_f(τ) + 2πi ∫_{i∞}^{γ i∞} f(z) dz`. -/
theorem eichler_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    eichler f (γ • τ) = eichler f τ + 2 * π * I * Manin.LevelN.period f γ := by
  have h := TauCeti.CuspFormClass.eichlerIntegral_slash_apply_of_mem (n := 0)
    (by norm_num : (2 : ℤ) = ((0 : ℕ) : ℤ) + 2) f one_pos (one_mem_strictPeriods_Gamma0_map N)
    (Subgroup.mem_map_of_mem _ hγ) τ
  rw [ModularForm.SL_slash_apply] at h
  simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.cast_one, div_one] at h
  have hinv : Manin.LevelN.period f γ⁻¹ = -Manin.LevelN.period f γ := by
    have h1 := Manin.LevelN.period_mul f (δ := γ⁻¹) hγ
    rw [mul_inv_cancel, Manin.LevelN.period_one] at h1
    linear_combination -h1
  have hsym : TauCeti.cuspIntegral (⇑f) (mapGL ℚ γ⁻¹ • OnePoint.infty) OnePoint.infty =
      -Manin.LevelN.period f γ⁻¹ := by
    rw [cuspIntegral_symm]
    rfl
  have hfun : (fun z : ℍ ↦ f z) = ⇑f := rfl
  rw [hfun, hsym, hinv] at h
  change eichler f (γ • τ) = eichler f τ - (-2 * π * I) * -(-Manin.LevelN.period f γ) at h
  rw [h]
  ring

/-! ### The Eichler integral under `w_N` -/

/-- `f(w_N τ) = ε N τ² f(τ)` on `ℍ`: the cusp form `f` satisfies `f ∣₂ W_N = ε f`. -/
def FrickeEigen (ε : ℂ) : Prop := ∀ τ : ℍ, f (fricke N τ) = ε * N * (τ : ℂ) ^ 2 * f τ

/-- TauCeti's slash form of the Fricke eigenvalue gives the pointwise relation. -/
theorem frickeEigen_of_slash {ε : ℂ} (h : (⇑f ∣[(2 : ℤ)] frickeGL ℝ N) = ε • ⇑f) :
    FrickeEigen f ε := by
  intro τ
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h := congrFun h τ
  rw [Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply] at h
  have hdet : ((frickeGL ℝ N).det : ℝ) = (N : ℝ) := val_det_frickeGL
  have hdet_pos : 0 < ((frickeGL ℝ N).det : ℝ) := by
    rw [hdet]; exact_mod_cast NeZero.pos N
  have hσ : UpperHalfPlane.σ (frickeGL ℝ N) = ContinuousAlgEquiv.refl ℝ ℂ := by
    change (if 0 < ((frickeGL ℝ N).det : ℝ) then _ else _) = _
    exact ite_eq_left_iff.mpr fun h ↦ absurd hdet_pos h
  have hden : denom (frickeGL ℝ N) τ = (N : ℂ) * (τ : ℂ) := by
    simp [UpperHalfPlane.denom, coe_frickeGL]
  have hact : frickeGL ℝ N • τ = fricke N τ := rfl
  rw [hσ, ContinuousAlgEquiv.refl_apply, hact, hdet, hden,
    abs_of_pos (Nat.cast_pos.mpr (NeZero.pos N)),
    Complex.ofReal_natCast, _root_.zpow_neg, zpow_ofNat,
    show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] at h
  calc f (fricke N τ)
      = (f (fricke N τ) * (N : ℂ) * (((N : ℂ) * (τ : ℂ)) ^ 2)⁻¹) *
          ((N : ℂ) * (τ : ℂ) ^ 2) := by
          field_simp [hN0, hτ0]
    _ = ε * f τ * ((N : ℂ) * (τ : ℂ) ^ 2) := by rw [h]
    _ = ε * N * (τ : ℂ) ^ 2 * f τ := by ring

/-- `f ∣[2] W_N = −f` gives `FrickeEigen f (−1)`. -/
theorem frickeEigen_neg_one_of_slash (h : (⇑f ∣[(2 : ℤ)] frickeGL ℝ N) = -⇑f) :
    FrickeEigen f (-1) :=
  frickeEigen_of_slash f (by rw [h, neg_one_smul])

/-- **`f ∣₂ W_N = ε f` makes `𝓔_f(w_N τ) − ε 𝓔_f(τ)` constant.** -/
theorem exists_eichler_fricke_sub_eq {ε : ℂ} (hf : FrickeEigen f ε) :
    ∃ κ : ℂ, ∀ τ : ℍ, eichler f (fricke N τ) - ε * eichler f τ = κ := by
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let φ : ℂ → ℂ := fun z ↦
    (eichler f ∘ ofComplex) (-1 / ((N : ℂ) * z)) - ε * (eichler f ∘ ofComplex) z
  have hφ_of : ∀ z ∈ U, φ z = eichler f (fricke N (ofComplex z)) - ε * eichler f (ofComplex z) := by
    intro z hz
    have h2 := coe_fricke_ofComplex (N := N) hz
    simp only [φ, Function.comp_apply, ← h2, ofComplex_apply]
  have hφ_deriv : ∀ z ∈ U, HasDerivAt φ 0 z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [U, h] at hz
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := Instances.coe_ofComplex_of_im_pos hz
    refine ((hasDerivAt_eichler_fricke f hz).sub
      ((hasDerivAt_eichler f hz).const_mul ε)).congr_deriv ?_
    rw [hf, h1]
    field_simp
    ring
  obtain ⟨c, hc⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz ↦ (hφ_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hφ_deriv z hz).deriv)
  refine ⟨c, fun τ ↦ ?_⟩
  have h := hc (τ : ℂ) τ.im_pos
  rw [hφ_of (τ : ℂ) τ.im_pos, ofComplex_apply] at h
  exact h

/-- **A constant `𝓔_f(w_N τ) − ε 𝓔_f(τ)` gives `f ∣₂ W_N = ε f`**, by differentiating. -/
theorem frickeEigen_of_eichler_fricke_sub_eq {ε κ : ℂ}
    (h : ∀ τ : ℍ, eichler f (fricke N τ) - ε * eichler f τ = κ) : FrickeEigen f ε := by
  intro τ
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set z : ℂ := (τ : ℂ) with hzdef
  have hz : 0 < z.im := τ.im_pos
  have hz0 : z ≠ 0 := τ.ne_zero
  have hUo : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  let φ : ℂ → ℂ := fun w ↦
    (eichler f ∘ ofComplex) (-1 / ((N : ℂ) * w)) - ε * (eichler f ∘ ofComplex) w
  have hφc : φ =ᶠ[𝓝 z] fun _ ↦ κ := by
    filter_upwards [hUo.mem_nhds hz] with w hw
    have h2 := coe_fricke_ofComplex (N := N) hw
    simp only [φ, Function.comp_apply, ← h2, ofComplex_apply]
    exact h (ofComplex w)
  have h0 : HasDerivAt φ 0 z := (hasDerivAt_const z κ).congr_of_eventuallyEq hφc
  have h1 := (hasDerivAt_eichler_fricke f hz).sub ((hasDerivAt_eichler f hz).const_mul ε)
  have heq := h1.unique h0
  have hτ : (ofComplex z : ℍ) = τ := ofComplex_apply τ
  rw [hτ] at heq
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hNz : (N : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero hN0 (pow_ne_zero 2 hz0)
  rw [sub_eq_zero, mul_one_div, div_eq_iff hNz] at heq
  apply mul_left_cancel₀ h2pi
  linear_combination heq

/-! ### `L(f, 1)` at the fixed point of `w_N` -/

/-- `w_N(it) = i/(Nt)`. -/
theorem fricke_ofComplex_I_mul {t : ℝ} (ht : 0 < t) :
    fricke N (ofComplex (I * t)) = ofComplex (I * ((1 / (N * t) : ℝ) : ℂ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hw : 0 < (I * ((1 / (N * t) : ℝ) : ℂ)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im]
    have : (0 : ℝ) < 1 / (N * t) := by positivity
    simpa using this
  apply UpperHalfPlane.ext
  rw [coe_fricke_ofComplex hτ, Instances.coe_ofComplex_of_im_pos hw]
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  linear_combination -I_sq

/-- **`f(i/(Nt)) = N t² f(it)`** for `t > 0`, when `f ∣₂ W_N = −f`. -/
theorem apply_I_div_of_frickeEigen (hf : FrickeEigen f (-1)) {t : ℝ} (ht : 0 < t) :
    f (ofComplex (I * ((1 / (N * t) : ℝ) : ℂ))) = N * (t : ℂ) ^ 2 * f (ofComplex (I * t)) := by
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  rw [← fricke_ofComplex_I_mul ht, hf, Instances.coe_ofComplex_of_im_pos hτ]
  ring_nf
  rw [I_sq]
  ring

/-- `t ↦ f(it)` is integrable on `(0, ∞)`. -/
theorem integrableOn_axis :
    IntegrableOn (fun t : ℝ ↦ f (ofComplex (I * t))) (Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair two_pos f).hasMellin 1).1
  rw [MellinConvergent] at h
  refine h.congr_fun (fun t (_ : 0 < t) ↦ ?_) measurableSet_Ioi
  simp only [ModularForm.weakFEPair_f, sub_self, Complex.cpow_zero, one_smul]

/-- **`L(f, 1) = 2π ∫₀^∞ f(it) dt`.** -/
theorem L_one_eq_two_pi_integral :
    ModularForm.L two_pos f 1 = 2 * π * ∫ t in Ioi (0 : ℝ), f (ofComplex (I * t)) := by
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, Complex.Gammaℂ_one,
    mellin, sub_self]
  have hcongr : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (0 : ℂ) • f (ofComplex (I * t)) =
      ∫ t in Ioi (0 : ℝ), f (ofComplex (I * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [cpow_zero, one_smul]
  rw [hcongr]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- **`𝓔_f(i/√N) = 2π ∫_{1/√N}^∞ f(it) dt`.** -/
theorem eichler_frickeFixedPoint :
    eichler f (GenusOneBSD.frickeFixedPoint N) =
      2 * π * ∫ u in Ioi (1 / √(N : ℝ)), f (ofComplex (I * u)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  set a : ℝ := 1 / √(N : ℝ)
  have heq := TauCeti.CuspFormClass.eichlerIntegral_eq_integral f one_pos
    (one_mem_strictPeriods_Gamma0_map N) 0 (GenusOneBSD.frickeFixedPoint N)
  change eichler f (GenusOneBSD.frickeFixedPoint N) = _ at heq
  rw [heq]
  simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
  rw [MeasureTheory.integral_mul_const]
  have hcongr : ∫ t in Ioi (0 : ℝ),
      f (ofComplex ((GenusOneBSD.frickeFixedPoint N : ℂ) + t * I)) =
      ∫ t in Ioi (0 : ℝ), f (ofComplex (I * ((t + a : ℝ) : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hz : (GenusOneBSD.frickeFixedPoint N : ℂ) + (t : ℂ) * I = I * ((t + a : ℝ) : ℂ) := by
      rw [GenusOneBSD.coe_frickeFixedPoint]
      push_cast [a]
      ring
    rw [hz]
  rw [hcongr]
  have hshift : ∫ t in Ioi (0 : ℝ), f (ofComplex (I * ((t + a : ℝ) : ℂ))) =
      ∫ u in Ioi a, f (ofComplex (I * u)) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hind : (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ f (ofComplex (I * ((x + a : ℝ) : ℂ)))) t) =
        fun t : ℝ ↦ (Ioi a).indicator (fun u : ℝ ↦ f (ofComplex (I * u))) (t + a) := by
      funext t
      simp only [Set.indicator, Set.mem_Ioi]
      split_ifs <;> first | rfl | (exfalso; linarith)
    rw [hind]
    exact MeasureTheory.integral_add_right_eq_self
      ((Ioi a).indicator fun u : ℝ ↦ f (ofComplex (I * u))) a
  rw [hshift]
  ring_nf
  rw [I_sq]
  ring

/-- **The central value at the fixed point of `w_N`**: if `f ∣₂ W_N = −f`, then
`L(f, 1) = 2 𝓔_f(i/√N)`. -/
theorem L_one_eq_two_mul_eichler (hf : FrickeEigen f (-1)) :
    ModularForm.L two_pos f 1 = 2 * eichler f (GenusOneBSD.frickeFixedPoint N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN
  set a : ℝ := 1 / √(N : ℝ)
  have ha : 0 < a := by positivity
  have hNa : (N : ℝ) * a = √(N : ℝ) := by
    simp only [a, mul_one_div]
    rw [div_eq_iff hs.ne', Real.mul_self_sqrt hN.le]
  set ψ : ℝ → ℂ := fun t ↦ f (ofComplex (I * t))
  -- Fold `∫_{0}^{a} ψ = ∫_{a}^{∞} ψ` via `u = 1 / (N t)`.
  let g : ℝ → ℝ := fun t ↦ ((N : ℝ) * t)⁻¹
  let g' : ℝ → ℝ := fun t ↦ -((N : ℝ) * t ^ 2)⁻¹
  have hg_deriv : ∀ t ∈ Ioo 0 a, HasDerivWithinAt g (g' t) (Ioo 0 a) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hNt : (N : ℝ) * t ≠ 0 := mul_ne_zero hN.ne' ht0
    have hmul : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * x) (N : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (N : ℝ)
    have hinv : HasDerivAt g (-(N : ℝ) / ((N : ℝ) * t) ^ 2) t := hmul.inv hNt
    refine (hinv.congr_deriv ?_).hasDerivWithinAt
    simp only [g']
    field_simp [hN.ne', ht0]
  have hg_inj : InjOn g (Ioo 0 a) := by
    intro s _ t _ hst
    have h1 : (N : ℝ) * s = (N : ℝ) * t := inv_injective hst
    exact mul_left_cancel₀ hN.ne' h1
  have hg_img : g '' Ioo 0 a = Ioi a := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Set.mem_Ioi, g]
      have h1 : (N : ℝ) * t < √(N : ℝ) := by
        rw [← hNa]
        exact mul_lt_mul_of_pos_left ht.2 hN
      rw [show a = (√(N : ℝ))⁻¹ by simp [a]]
      exact inv_strictAnti₀ (mul_pos hN ht.1) h1
    · intro hu
      simp only [Set.mem_Ioi] at hu
      have hu0 : 0 < u := ha.trans hu
      refine ⟨((N : ℝ) * u)⁻¹, ⟨inv_pos.mpr (mul_pos hN hu0), ?_⟩, ?_⟩
      · have h1 : √(N : ℝ) < (N : ℝ) * u := by
          rw [← hNa]
          exact mul_lt_mul_of_pos_left hu hN
        rw [show a = (√(N : ℝ))⁻¹ by simp [a]]
        exact inv_strictAnti₀ hs h1
      · simp only [g]
        field_simp [hN.ne', hu0.ne']
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv
    hg_inj ψ
  rw [hg_img] at hcv
  have hintegrand : ∀ t ∈ Ioo 0 a, |g' t| • ψ (g t) = ψ t := by
    intro t ht
    have hinv := apply_I_div_of_frickeEigen f hf ht.1
    have hg_eq : g t = 1 / ((N : ℝ) * t) := by simp [g]
    have habs : |g' t| = ((N : ℝ) * t ^ 2)⁻¹ := by
      simp only [g', abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hN (sq_pos_of_pos ht.1)))]
    have hNt2 : ((N : ℂ) * (t : ℂ) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < (N : ℝ) * t ^ 2 := mul_pos hN (sq_pos_of_pos ht.1)
      exact_mod_cast this.ne'
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    simp only [ψ]
    rw [habs, hg_eq, hinv, Complex.real_smul]
    push_cast
    field_simp
  have hfold : ∫ u in Ioi a, ψ u = ∫ t in Ioo 0 a, ψ t := by
    rw [hcv]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hintegrand
  have hint : IntegrableOn ψ (Ioi 0) := integrableOn_axis f
  have hunion : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha.le).symm
  have hdisj : Disjoint (Ioc 0 a) (Ioi a) := Set.Ioc_disjoint_Ioi_same
  have hsplit : ∫ t in Ioi (0 : ℝ), ψ t = (∫ t in Ioc 0 a, ψ t) + ∫ u in Ioi a, ψ u := by
    rw [hunion]
    exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi ha.le))
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← hfold] at hsplit
  rw [L_one_eq_two_pi_integral f, eichler_frickeFixedPoint f]
  change 2 * π * ∫ t in Ioi (0 : ℝ), ψ t = 2 * (2 * π * ∫ u in Ioi a, ψ u)
  rw [hsplit]
  ring

/-- **The image of the cusp `0`**: if `f ∣₂ W_N = −f`, then `𝓔_f(w_N τ) + 𝓔_f(τ) = L(f, 1)` for every
`τ ∈ ℍ`. -/
theorem eichler_fricke_add_eq_L_one (hf : FrickeEigen f (-1)) (τ : ℍ) :
    eichler f (fricke N τ) + eichler f τ = ModularForm.L two_pos f 1 := by
  obtain ⟨κ, hκ⟩ := exists_eichler_fricke_sub_eq f hf
  have h0 := hκ (GenusOneBSD.frickeFixedPoint N)
  rw [GenusOneBSD.fricke_frickeFixedPoint] at h0
  rw [L_one_eq_two_mul_eichler f hf]
  linear_combination hκ τ - h0

/-! ### Reality -/

/-- With real `q`-coefficients, `𝓔_f(i/√N)` is real. -/
theorem eichler_frickeFixedPoint_im (hreal : ∀ n : ℕ, ((qExpansion 1 f).coeff n).im = 0) :
    (eichler f (GenusOneBSD.frickeFixedPoint N)).im = 0 := by
  have hsum := TauCeti.hasSum_eichlerIntegral (f := ⇑f) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map N))
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) 1 (GenusOneBSD.frickeFixedPoint N)
  have him := ((Complex.hasSum_iff _ _).mp hsum).2
  have h1 : (GenusOneBSD.frickeFixedPoint N : ℂ) = I * ((1 / √(N : ℝ) : ℝ) : ℂ) := by
    rw [GenusOneBSD.coe_frickeFixedPoint]
    push_cast
    ring
  have hzero : (fun m : ℕ ↦ ((((1 : ℝ) : ℂ) / m) ^ 1 * (qExpansion 1 ⇑f).coeff m *
      Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint N : ℂ) ^ m).im) = fun _ ↦ 0 := by
    funext m
    have ha : (qExpansion 1 ⇑f).coeff m = (((qExpansion 1 ⇑f).coeff m).re : ℂ) :=
      Complex.ext (by simp) (by simp [hreal m])
    rw [h1, BSDLadder.HalfDiffData.qParam_pow_eq, ha]
    have hterm : (((1 : ℝ) : ℂ) / (m : ℂ)) ^ 1 * ((((qExpansion 1 ⇑f).coeff m).re : ℝ) : ℂ) *
        ((Real.exp (-(2 * π * (1 / √(N : ℝ)))) ^ m : ℝ) : ℂ) =
        (((1 / (m : ℝ)) * ((qExpansion 1 ⇑f).coeff m).re *
          Real.exp (-(2 * π * (1 / √(N : ℝ)))) ^ m : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hterm, Complex.ofReal_im]
  rw [hzero] at him
  exact (him.unique hasSum_zero)

/-- **`L(f, 1)` is real** when `f ∣₂ W_N = −f` and the `q`-coefficients of `f` are real. -/
theorem L_one_im_eq_zero (hf : FrickeEigen f (-1))
    (hreal : ∀ n : ℕ, ((qExpansion 1 f).coeff n).im = 0) :
    (ModularForm.L two_pos f 1).im = 0 := by
  rw [L_one_eq_two_mul_eichler f hf, Complex.mul_im, eichler_frickeFixedPoint_im f hreal]
  simp

theorem L_one_eq_re (hf : FrickeEigen f (-1))
    (hreal : ∀ n : ℕ, ((qExpansion 1 f).coeff n).im = 0) :
    ModularForm.L two_pos f 1 = (((ModularForm.L two_pos f 1).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simp [L_one_im_eq_zero f hf hreal])

end TauTrack.EichlerFricke
