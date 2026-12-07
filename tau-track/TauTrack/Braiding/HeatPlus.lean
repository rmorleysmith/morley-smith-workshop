import TauTrack.Braiding.HeatFourteen

/-!
# The heat ladder in Kohnen's plus space (S76)

A component family `F_μ` of index `N` (`CompData N`) gives the plus-space function
`g(τ) = Σ_μ F_μ(4Nτ)` (`plusSum`; for a Jacobi form this is the corpus's `plusOfMslash`, by
`RankOnePlus.qser_plusOfMslash`). The Serre derivative on the components becomes the Serre
derivative on `Γ₀(4N)` in the variable `4Nτ`:

  `ϑ⁺_w g = (4N)⁻¹·(2πi)⁻¹g′ − (w/12)·E₂(4Nτ)·g`   (`serrePlus`),

* **`plusSum_serreFam`**: `Σ_μ (ϑ_w F_μ)(4Nτ) = ϑ⁺_w (Σ_μ F_μ(4Nτ))`, every index `N`.
* **`qser_eq_plusSum`**: at index 1, the plus form of a Jacobi form with discriminant coefficients
  `c₀` is `Σ_D c₀(D)q^D`.

On the corpus's forms, with `g_k = Σ_D c_k(D)q^D`:

* **`serrePlus_ten`**: `ϑ⁺_{19/2}g₁₀ = −(1/24)·g₁₂`;
* **`serrePlus_twelve`**: `ϑ⁺_{23/2}g₁₂ = −(5/24)·g₁₄`;
* **`qser_phiC14`**: `g₁₄ = E₄(4τ)·g₁₀`;
* **`serrePlus_serrePlus_ten`**: `ϑ⁺_{23/2}ϑ⁺_{19/2}g₁₀ = (5/576)·E₄(4τ)·g₁₀`.

`g₁₀`, `g₁₂`, `g₁₄` span `S⁺_{19/2}`, `S⁺_{23/2}`, `S⁺_{27/2}` (Kohnen 1980; Eichler–Zagier §5
`[memory]`); the plus-space isomorphism is not used here, only the components. No novelty is
claimed.
-/

open Complex
open scoped Real

namespace TauTrack.Braiding.HeatPlus

open Siegel Siegel.PlusSpace HeatIndex HeatTenTwelve HeatFourteen

section General

variable {N : ℕ} [NeZero N]

/-- **The plus-space function** `g(τ) = Σ_μ F_μ(4Nτ)` of a component family. -/
noncomputable def plusSum (F : CompData N) (τ : ℂ) : ℂ :=
  ∑ μ : ZMod (2 * N), F.comp μ (4 * N * τ)

variable (N) in
/-- **The Serre derivative on `Γ₀(4N)` in the variable `4Nτ`**:
`ϑ⁺_w g = (4N)⁻¹(2πi)⁻¹g′ − (w/12)E₂(4Nτ)g`. -/
noncomputable def serrePlus (w : ℂ) (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (4 * (N : ℂ))⁻¹ * ((2 * π * I)⁻¹ * deriv g τ) - w * 12⁻¹ * E2c (4 * (N : ℂ) * τ) * g τ

theorem im_four_mul_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (4 * (N : ℂ) * τ).im := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have e : (4 * (N : ℂ) * τ).im = 4 * N * τ.im := by simp [Complex.mul_im]
  rw [e]
  positivity

theorem hasDerivAt_plusSum (F : CompData N) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (plusSum F)
      (∑ μ : ZMod (2 * N), deriv (F.comp μ) (4 * N * τ) * (4 * N)) τ := by
  have h4 := im_four_mul_pos (N := N) hτ
  unfold plusSum
  refine HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun μ t ↦ F.comp μ (4 * (N : ℂ) * t)) fun μ _ ↦ ?_
  have hl : HasDerivAt (fun t : ℂ ↦ 4 * (N : ℂ) * t) (4 * N) τ := by
    simpa using (hasDerivAt_id τ).const_mul (4 * (N : ℂ))
  exact (F.differentiableAt_comp μ h4).hasDerivAt.comp τ hl

/-- **The plus space sees the Serre derivative on the components as `ϑ⁺_w`**:
`Σ_μ (ϑ_w F_μ)(4Nτ) = ϑ⁺_w g`, `g = Σ_μ F_μ(4Nτ)`. -/
theorem plusSum_serreFam (F : CompData N) (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    plusSum (SerreHeat.serreFam F w) τ = serrePlus N w (plusSum F) τ := by
  have h4 := im_four_mul_pos (N := N) hτ
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [serrePlus, (hasDerivAt_plusSum F hτ).deriv]
  unfold plusSum
  simp only [SerreHeat.comp_serreFam F w _ h4, SerreHeat.serreC, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  field_simp

end General

/-! ## Index one: the plus form is `Σ_D c₀(D)q^D` -/

theorem comp_four_mul {F : CompData 1} (μ : ZMod (2 * 1)) (τ : ℂ) :
    F.comp μ (4 * ((1 : ℕ) : ℂ) * τ) = qser (F.b μ) τ := by
  rw [CompData.comp]
  congr 1
  push_cast
  ring

/-- **The plus form of an index-one Jacobi cusp form is `Σ_D c₀(D)q^D`**, for discriminant
coefficients `c₀` supported on `D ≡ 0, 3 (mod 4)`. -/
theorem qser_eq_plusSum {k : ℤ} {φ : JacobiForm k 1} {c₀ : ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, HasSum (fun nr : ℤ × ℤ ↦
      jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * ((1 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → jc c₀ n r = 0) (hk : Even k)
    (hdisc : ∀ D : ℤ, D % 4 = 1 ∨ D % 4 = 2 → c₀ D = 0) {τ : ℂ} (hτ : 0 < τ.im) :
    qser c₀ τ =
      plusSum (CompData.ofJacobi (N := 1) φ (c := fun n r ↦ jc c₀ n r) hc hcusp hk) τ := by
  set F := CompData.ofJacobi (N := 1) φ (c := fun n r ↦ jc c₀ n r) hc hcusp hk with hF
  have hsum : HasSum (fun n : ℤ ↦ ∑ μ : ZMod (2 * 1), F.b μ n * cexp (2 * π * I * (n * τ)))
      (plusSum F τ) := by
    unfold plusSum
    refine hasSum_sum fun μ _ ↦ ?_
    rw [comp_four_mul]
    exact hasSum_qser (F.qsummable μ) (F.nonpos μ) hτ
  have hb : ∀ n : ℤ, ∑ μ : ZMod (2 * 1), F.b μ n = c₀ n := by
    intro n
    simp only [hF, b_ofJacobi_disc]
    rw [show (Finset.univ : Finset (ZMod (2 * 1))) = {0, 1} from by decide,
      Finset.sum_pair (by decide)]
    have v0 : ((0 : ZMod (2 * 1)).val : ℤ) = 0 := rfl
    have v1 : ((1 : ZMod (2 * 1)).val : ℤ) = 1 := rfl
    rw [v0, v1]
    push_cast
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 3 ∨ n % 4 = 1 ∨ n % 4 = 2) with h | h | h | h
    · simp only [show (n + 0) % 4 = 0 by omega, show ¬ (n + 1) % 4 = 0 by omega, ↓reduceIte]
      ring
    · simp only [show ¬ (n + 0) % 4 = 0 by omega, show (n + 1) % 4 = 0 by omega, ↓reduceIte]
      ring
    · simp only [show ¬ (n + 0) % 4 = 0 by omega, show ¬ (n + 1) % 4 = 0 by omega, ↓reduceIte,
        hdisc n (.inl h)]
      ring
    · simp only [show ¬ (n + 0) % 4 = 0 by omega, show ¬ (n + 1) % 4 = 0 by omega, ↓reduceIte,
        hdisc n (.inr h)]
      ring
  have h2 : HasSum (fun n : ℤ ↦ c₀ n * cexp (2 * π * I * (n * τ))) (plusSum F τ) := by
    convert hsum using 1
    funext n
    rw [← Finset.sum_mul, hb]
  exact h2.tsum_eq

/-! ## The corpus's forms -/

theorem qser_phiC0 {τ : ℂ} (hτ : 0 < τ.im) : qser phiC0 τ = plusSum compTen τ :=
  qser_eq_plusSum hasSum_jc_phiC0 cusp_phiC0 _
    (fun D h ↦ JacobiMul.discSupported_indexOneC phiCoef D h) hτ

theorem qser_phiTwelveC0 {τ : ℂ} (hτ : 0 < τ.im) : qser phiTwelveC0 τ = plusSum compTwelve τ :=
  qser_eq_plusSum hasSum_jc_phiTwelveC0 cusp_phiTwelveC0 _
    (fun D h ↦ JacobiMul.discSupported_indexOneC phiTwelveCoef D h) hτ

theorem qser_phiC14_plus {τ : ℂ} (hτ : 0 < τ.im) : qser phiC14 τ = plusSum compFourteen τ := by
  unfold compFourteen
  exact qser_eq_plusSum (k := 14) (φ := phiFourteenForm) (c₀ := phiC14) hasSum_jc_phiC14
    cusp_phiC14 _ (fun D h ↦ phiC14_off h) hτ

/-- `serrePlus` only sees a function on the upper half plane, and is linear. -/
theorem serrePlus_congr_smul (N : ℕ) (w : ℂ) {f g : ℂ → ℂ} (a : ℂ)
    (h : ∀ σ : ℂ, 0 < σ.im → f σ = a * g σ) {τ : ℂ} (hτ : 0 < τ.im) :
    serrePlus N w f τ = a * serrePlus N w g τ := by
  have h1 : deriv f τ = a * deriv g τ := by
    rw [deriv_eq_of_eqOn (g := fun t ↦ a * g t) hτ h, deriv_const_mul_field']
  simp only [serrePlus, h1, h τ hτ]
  ring

theorem plusSum_smul {N : ℕ} [NeZero N] {F G : CompData N} (a : ℂ) {τ : ℂ}
    (h : ∀ μ, F.comp μ (4 * N * τ) = a * G.comp μ (4 * N * τ)) :
    plusSum F τ = a * plusSum G τ := by
  simp only [plusSum, h, Finset.mul_sum]

/-- **`ϑ⁺_{19/2}g₁₀ = −(1/24)·g₁₂`** in Kohnen's plus space, `g_k = Σ_D c_k(D)q^D`. -/
theorem serrePlus_ten {τ : ℂ} (hτ : 0 < τ.im) :
    serrePlus 1 (19 / 2) (qser phiC0) τ = -(1 / 24) * qser phiTwelveC0 τ := by
  have h4 := im_four_mul_pos (N := 1) hτ
  rw [serrePlus_congr_smul 1 (19 / 2) (g := plusSum compTen) 1 (fun σ hσ ↦ by
    rw [qser_phiC0 hσ, one_mul]) hτ, one_mul, qser_phiTwelveC0 hτ]
  have hw : ((10 : ℤ) : ℂ) - 1 / 2 = 19 / 2 := by norm_num
  rw [← hw, ← plusSum_serreFam compTen _ hτ]
  refine plusSum_smul _ fun μ ↦ ?_
  rw [SerreHeat.comp_serreFam compTen _ μ h4, hw, serreC_compTen μ h4]

/-- **`ϑ⁺_{23/2}g₁₂ = −(5/24)·g₁₄`**. -/
theorem serrePlus_twelve {τ : ℂ} (hτ : 0 < τ.im) :
    serrePlus 1 (23 / 2) (qser phiTwelveC0) τ = -(5 / 24) * qser phiC14 τ := by
  have h4 := im_four_mul_pos (N := 1) hτ
  rw [serrePlus_congr_smul 1 (23 / 2) (g := plusSum compTwelve) 1 (fun σ hσ ↦ by
    rw [qser_phiTwelveC0 hσ, one_mul]) hτ, one_mul, qser_phiC14_plus hτ]
  have hw : ((12 : ℤ) : ℂ) - 1 / 2 = 23 / 2 := by norm_num
  rw [← hw, ← plusSum_serreFam compTwelve _ hτ]
  refine plusSum_smul _ fun μ ↦ ?_
  rw [SerreHeat.comp_serreFam compTwelve _ μ h4, hw, serreC_compTwelve μ h4]

/-- **`g₁₄ = E₄(4τ)·g₁₀`**. -/
theorem qser_phiC14 {τ : ℂ} (hτ : 0 < τ.im) :
    qser phiC14 τ = e4C (4 * τ) * qser phiC0 τ := by
  have h4 := im_four_mul_pos (N := 1) hτ
  rw [qser_phiC14_plus hτ, qser_phiC0 hτ]
  have e : (4 * ((1 : ℕ) : ℂ) * τ) = 4 * τ := by push_cast; ring
  refine plusSum_smul _ fun μ ↦ ?_
  rw [comp_compFourteen μ h4, e]

/-- **The plus form `g₁₀` solves `ϑ⁺_{23/2}ϑ⁺_{19/2}g = (5/576)·E₄(4τ)·g`.** -/
theorem serrePlus_serrePlus_ten {τ : ℂ} (hτ : 0 < τ.im) :
    serrePlus 1 (23 / 2) (serrePlus 1 (19 / 2) (qser phiC0)) τ =
      5 / 576 * e4C (4 * τ) * qser phiC0 τ := by
  rw [serrePlus_congr_smul 1 (23 / 2) (-(1 / 24)) (fun σ hσ ↦ serrePlus_ten hσ) hτ,
    serrePlus_twelve hτ, qser_phiC14 hτ]
  ring

end TauTrack.Braiding.HeatPlus
