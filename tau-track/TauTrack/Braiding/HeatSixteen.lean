module

public import TauTrack.Braiding.SemionTheta
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Weight 16: the heat operator on `M_*φ_{10,1} ⊕ M_*φ_{12,1}` as a `2 × 2` system

The corpus proves that index-one Jacobi cusp forms are a free module over the level-one modular
forms on `φ_{10,1}`, `φ_{12,1}` (`Siegel.jacobiPair_bijective`, Eichler–Zagier Theorem 3.5 and §9).
Weight 16 is the first weight where both generators are needed:
`J^cusp_{16,1} = ℂE₆φ_{10,1} ⊕ ℂE₄φ_{12,1}`. Here the modified heat operator on that module.

* **Leibniz** (`modHeatOp_mul`): `L_{k+w,m}(fφ) = f·L_{k,m}φ − 16π²m·(ϑ_w f)·φ`, for every
  weight, index and holomorphic `f`; with additivity (`modHeatOp_add`) for Jacobi forms.
* **Ramanujan on `ℂ`** (`serreC_e4C`, `serreC_e6C`): `ϑ₄E₄ = −E₆/3`, `ϑ₆E₆ = −E₄²/2` (Mathlib's
  `serreDerivative_E₄`, `serreDerivative_E₆`).
* **The `2 × 2` system** (`modHeatOp_pair`): with `L_{10,1}φ_{10,1} = (2π²/3)φ_{12,1}` and
  `L_{12,1}φ_{12,1} = (10π²/3)E₄φ_{10,1}`,

    `L(Fφ_{10,1} + Gφ_{12,1}) = (−16π²ϑF + (10π²/3)E₄G)φ_{10,1} + ((2π²/3)F − 16π²ϑG)φ_{12,1}`,

  that is `L = −16π²(ϑ + C)` on the column `(F, G)` with `C = [[0, −(5/24)E₄], [−1/24, 0]]`, the
  companion matrix of the semion equation `ϑ_{5/2}ϑ_{1/2}θ = (5/576)E₄θ` up to the scaling
  `φ_{12,1} ↔ −24ϑ` (`SemionTheta`).
* **Weight 16** (`modHeatOp_phiFourteen`, `modHeatOp_E6_phiTen`, `modHeatOp_E4_phiTwelve`):
  `L_{14,1}φ_{14,1} = (16π²/3)E₆φ_{10,1} + (2π²/3)E₄φ_{12,1}`, and `L_{16,1}` sends the basis
  `(E₆φ_{10,1}, E₄φ_{12,1})` of `J^cusp_{16,1}` to `(E₄²φ_{10,1}, E₆φ_{12,1})` by the matrix
  `[[8π², 10π²/3], [2π²/3, 16π²/3]]` (columns), of determinant `364π⁴/9`.
* **The plane** (`jacobi_plane_eq_zero`, `jacobiCusp_sixteen`): for `k = 16, 18, 20` an index-one
  cusp form with `d(3) = d(4) = 0` vanishes (the corpus's Taylor bound
  `jacobi_one_eq_zero_of_low`); so every `ψ ∈ J^cusp_{16,1}` is
  `((10d(3) − d(4))/12)E₆φ_{10,1} + ((2d(3) + d(4))/12)E₄φ_{12,1}`, using `c₁₀(4) = −2`
  (`phiC0_four`, read off the rung) and `c₁₂(4) = 10`.
-/

@[expose] public section

open Complex ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open scoped Real

namespace TauTrack.Braiding.HeatSixteen

open Siegel Siegel.PlusSpace HeatTenTwelve HeatFourteen SerreHeat HeatIndex

/-! ## Leibniz -/

/-- **Leibniz for the modified heat operator**: `L_{k+w,m}(fφ) = f·L_{k,m}φ − 16π²m(ϑ_w f)φ`. -/
theorem modHeatOp_mul {k w K : ℤ} (hK : K = k + w) (m : ℂ) {f : ℂ → ℂ} {φ : ℂ → ℂ → ℂ}
    {τ z : ℂ} (hf : DifferentiableAt ℂ f τ) (hφ : DifferentiableAt ℂ (fun t ↦ φ t z) τ) :
    modHeatOp K m (fun t x ↦ f t * φ t x) τ z =
      f τ * modHeatOp k m φ τ z - 16 * π ^ 2 * m * serreC w f τ * φ τ z := by
  have h1 : HasDerivAt (fun t ↦ f t * φ t z) (deriv f τ * φ τ z + f τ * deriv (fun t ↦ φ t z) τ)
      τ := hf.hasDerivAt.mul hφ.hasDerivAt
  have h2 : deriv (fun x ↦ f τ * φ τ x) = fun x ↦ f τ * deriv (φ τ) x :=
    deriv_const_mul_field' _
  have h3 : deriv (fun x ↦ f τ * deriv (φ τ) x) z = f τ * deriv (deriv (φ τ)) z :=
    congrFun (deriv_const_mul_field' _) z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [modHeatOp, heatOp, heatBeta, serreC, h1.deriv, h2, h3, hK]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The `τ`- and `z`-slices of a Jacobi form are holomorphic, and so is `∂_zφ`. -/
theorem JacobiForm.diff_slices {k m : ℤ} (φ : JacobiForm k m) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    DifferentiableAt ℂ (fun t ↦ φ.toFun t z) τ ∧ Differentiable ℂ (φ.toFun τ) ∧
      DifferentiableAt ℂ (deriv (φ.toFun τ)) z := by
  have hz : Differentiable ℂ (φ.toFun τ) := fun x ↦
    (φ.holo (τ, x) hτ).comp x ((differentiableAt_const τ).prodMk differentiableAt_id)
  have ht : DifferentiableAt ℂ ((fun p : ℂ × ℂ ↦ φ.toFun p.1 p.2) ∘ fun t ↦ (t, z)) τ :=
    (φ.holo (τ, z) hτ).comp τ (differentiableAt_id.prodMk (differentiableAt_const z))
  refine ⟨ht, hz, ?_⟩
  exact ((hz.differentiableOn.deriv isOpen_univ) z trivial).differentiableAt
    (isOpen_univ.mem_nhds trivial)

/-- **Additivity** of the modified heat operator on functions holomorphic in `τ` and entire in
`z`. -/
theorem modHeatOp_add {k : ℤ} {m : ℂ} {f g : ℂ → ℂ → ℂ} {τ z : ℂ}
    (hf : DifferentiableAt ℂ (fun t ↦ f t z) τ) (hg : DifferentiableAt ℂ (fun t ↦ g t z) τ)
    (hfz : Differentiable ℂ (f τ)) (hgz : Differentiable ℂ (g τ))
    (hfz2 : DifferentiableAt ℂ (deriv (f τ)) z) (hgz2 : DifferentiableAt ℂ (deriv (g τ)) z) :
    modHeatOp k m (fun t x ↦ f t x + g t x) τ z = modHeatOp k m f τ z + modHeatOp k m g τ z := by
  have h1 : deriv (fun t ↦ f t z + g t z) τ = deriv (fun t ↦ f t z) τ + deriv (fun t ↦ g t z) τ :=
    deriv_add hf hg
  have h2 : deriv (fun x ↦ f τ x + g τ x) = fun x ↦ deriv (f τ) x + deriv (g τ) x := by
    funext x
    exact deriv_add (hfz x) (hgz x)
  have h3 : deriv (fun x ↦ deriv (f τ) x + deriv (g τ) x) z =
      deriv (deriv (f τ)) z + deriv (deriv (g τ)) z := deriv_add hfz2 hgz2
  simp only [modHeatOp, heatOp, h1, h2, h3]
  ring

/-! ## Ramanujan on `ℂ` -/

/-- `E₆` as a function on `ℂ`. -/
noncomputable def e6C (τ : ℂ) : ℂ := E₆ (ofComplex τ)

theorem e6C_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : e6C τ = E₆ ⟨τ, hτ⟩ := by
  rw [e6C, ofComplex_apply_of_im_pos hτ]

theorem differentiableAt_e6C {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ e6C τ := by
  have h := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact (h τ hτ).differentiableAt (hU.mem_nhds hτ)

/-- **`ϑ₄E₄ = −E₆/3`** (Ramanujan). -/
theorem serreC_e4C {τ : ℂ} (hτ : 0 < τ.im) : serreC 4 e4C τ = -(1 / 3) * e6C τ := by
  have h := serreC_comp_ofComplex 4 (⇑E₄) ⟨τ, hτ⟩
  have hR := congrFun Derivative.serreDerivative_E₄ ⟨τ, hτ⟩
  change serreC 4 e4C τ = _ at h
  rw [h, hR, e6C_of_im_pos hτ]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **`ϑ₆E₆ = −E₄²/2`** (Ramanujan). -/
theorem serreC_e6C {τ : ℂ} (hτ : 0 < τ.im) : serreC 6 e6C τ = -(1 / 2) * e4C τ ^ 2 := by
  have h := serreC_comp_ofComplex 6 (⇑E₆) ⟨τ, hτ⟩
  have hR := congrFun Derivative.serreDerivative_E₆ ⟨τ, hτ⟩
  change serreC 6 e6C τ = _ at h
  rw [h, hR, e4C_of_im_pos hτ]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
  ring

/-! ## The `2 × 2` system -/

/-- **The heat operator on `M_*φ_{10,1} ⊕ M_*φ_{12,1}`**: for `F` of weight `w` and `G` of weight
`w − 2` (holomorphic on `ℍ`),
`L_{w+10,1}(Fφ_{10,1} + Gφ_{12,1}) = (−16π²ϑ_wF + (10π²/3)E₄G)φ_{10,1} +
((2π²/3)F − 16π²ϑ_{w−2}G)φ_{12,1}`. -/
theorem modHeatOp_pair (w : ℤ) {F G : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hF : DifferentiableAt ℂ F τ) (hG : DifferentiableAt ℂ G τ) (z : ℂ) :
    modHeatOp (w + 10) 1 (fun t x ↦ F t * phiTenForm.toFun t x + G t * phiTwelveForm.toFun t x)
      τ z =
      (-(16 * π ^ 2) * serreC w F τ + 10 * π ^ 2 / 3 * e4C τ * G τ) * phiTenForm.toFun τ z +
        (2 * π ^ 2 / 3 * F τ - 16 * π ^ 2 * serreC (w - 2) G τ) * phiTwelveForm.toFun τ z := by
  obtain ⟨a1, a2, a3⟩ := JacobiForm.diff_slices phiTenForm hτ z
  obtain ⟨b1, b2, b3⟩ := JacobiForm.diff_slices phiTwelveForm hτ z
  have hsum := modHeatOp_add (k := w + 10) (m := 1)
    (f := fun t x ↦ F t * phiTenForm.toFun t x) (g := fun t x ↦ G t * phiTwelveForm.toFun t x)
    (hF.mul a1) (hG.mul b1) (a2.const_mul _) (b2.const_mul _)
    (by rw [deriv_const_mul_field']; exact a3.const_mul _)
    (by rw [deriv_const_mul_field']; exact b3.const_mul _)
  rw [hsum, modHeatOp_mul (k := 10) (w := w) (by ring) 1 hF a1,
    modHeatOp_mul (k := 12) (w := w - 2) (by ring) 1 hG b1, modHeatOp_phiTen hτ z,
    modHeatOp_phiTwelve hτ z]
  push_cast
  ring

/-! ## Weight 16 -/

/-- **The third rung**: `L_{14,1}φ_{14,1} = (16π²/3)E₆φ_{10,1} + (2π²/3)E₄φ_{12,1}`. -/
theorem modHeatOp_phiFourteen {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    modHeatOp 14 1 phiFourteenForm.toFun τ z =
      16 * π ^ 2 / 3 * e6C τ * phiTenForm.toFun τ z +
        2 * π ^ 2 / 3 * e4C τ * phiTwelveForm.toFun τ z := by
  have e : phiFourteenForm.toFun = fun t x ↦ e4C t * phiTenForm.toFun t x := by
    funext t x
    exact mul_comm _ _
  obtain ⟨a1, -, -⟩ := JacobiForm.diff_slices phiTenForm hτ z
  rw [e, modHeatOp_mul (k := 10) (w := 4) (by norm_num) 1 (differentiableAt_e4C hτ) a1,
    modHeatOp_phiTen hτ z, show ((4 : ℤ) : ℂ) = 4 by norm_num, serreC_e4C hτ]
  ring

/-- `L_{16,1}(E₆φ_{10,1}) = 8π²E₄²φ_{10,1} + (2π²/3)E₆φ_{12,1}`. -/
theorem modHeatOp_E6_phiTen {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    modHeatOp 16 1 (fun t x ↦ e6C t * phiTenForm.toFun t x) τ z =
      8 * π ^ 2 * e4C τ ^ 2 * phiTenForm.toFun τ z +
        2 * π ^ 2 / 3 * e6C τ * phiTwelveForm.toFun τ z := by
  obtain ⟨a1, -, -⟩ := JacobiForm.diff_slices phiTenForm hτ z
  rw [modHeatOp_mul (k := 10) (w := 6) (by norm_num) 1 (differentiableAt_e6C hτ) a1,
    modHeatOp_phiTen hτ z, show ((6 : ℤ) : ℂ) = 6 by norm_num, serreC_e6C hτ]
  ring

/-- `L_{16,1}(E₄φ_{12,1}) = (10π²/3)E₄²φ_{10,1} + (16π²/3)E₆φ_{12,1}`. -/
theorem modHeatOp_E4_phiTwelve {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    modHeatOp 16 1 (fun t x ↦ e4C t * phiTwelveForm.toFun t x) τ z =
      10 * π ^ 2 / 3 * e4C τ ^ 2 * phiTenForm.toFun τ z +
        16 * π ^ 2 / 3 * e6C τ * phiTwelveForm.toFun τ z := by
  obtain ⟨b1, -, -⟩ := JacobiForm.diff_slices phiTwelveForm hτ z
  rw [modHeatOp_mul (k := 12) (w := 4) (by norm_num) 1 (differentiableAt_e4C hτ) b1,
    modHeatOp_phiTwelve hτ z, show ((4 : ℤ) : ℂ) = 4 by norm_num, serreC_e4C hτ]
  ring

/-- The matrix of `L_{16,1}` from `(E₆φ_{10,1}, E₄φ_{12,1})` to `(E₄²φ_{10,1}, E₆φ_{12,1})` has
determinant `364π⁴/9 ≠ 0`. -/
theorem det_heatSixteen :
    (8 * π ^ 2) * (16 * π ^ 2 / 3) - (10 * π ^ 2 / 3) * (2 * π ^ 2 / 3) = 364 * π ^ 4 / 9 ∧
      (364 * π ^ 4 / 9 : ℝ) ≠ 0 := by
  refine ⟨by ring, by positivity⟩

/-! ## `J^cusp_{16,1}` is the plane `ℂE₆φ_{10,1} ⊕ ℂE₄φ_{12,1}` -/

/-- `A(1) = Σ_r d(4 − r²) = d(4) + 2d(3)` vanishes when `d(3) = d(4) = 0`. -/
theorem jAcoef_one_eq_zero {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) (h3 : d 3 = 0) (h4 : d 4 = 0) :
    jAcoef d 1 = 0 := by
  unfold jAcoef
  refine (tsum_congr fun r ↦ ?_).trans tsum_zero
  unfold jc
  rcases lt_trichotomy r 0 with h | rfl | h
  · rcases eq_or_lt_of_le (show r ≤ -1 by omega) with rfl | h'
    · norm_num [h3]
    · exact hneg _ (by nlinarith)
  · norm_num [h4]
  · rcases eq_or_lt_of_le (show 1 ≤ r by omega) with rfl | h'
    · norm_num [h3]
    · exact hneg _ (by nlinarith)

/-- **The plane**: in weights `k` with `dim S_k = dim S_{k+2} = 1` (`k = 16, 18, 20`), an index-one
Jacobi cusp form with `d(3) = d(4) = 0` vanishes. -/
theorem jacobi_plane_eq_zero {k : ℕ} (hk0 : levelOneDimS k = 1) (hk1 : levelOneDimS (k + 2) = 1)
    {d : ℤ → ℂ} (hd : d ∈ jacobiCuspCoeffs (k : ℤ)) (h3 : d 3 = 0) (h4 : d 4 = 0) : d = 0 := by
  obtain ⟨hneg, hsupp, f, hexp, hS⟩ := hd
  have h := jacobi_one_eq_zero_of_low k hexp hS hneg (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · funext N
    by_cases hN : N % 4 = 0 ∨ N % 4 = 3
    · exact h N hN
    · exact hsupp N (by omega)
  · rw [hk0] at hn
    rcases le_or_gt n 0 with h' | h'
    · exact jAcoef_nonpos hneg n h'
    · obtain rfl : n = 1 := by push_cast at hn; omega
      exact jAcoef_one_eq_zero hneg h3 h4
  · rw [hk1] at hn
    rcases le_or_gt n 0 with h' | h'
    · exact jBcoef_nonpos hneg n h'
    · obtain rfl : n = 1 := by push_cast at hn; omega
      exact jBcoef_one_eq_zero hneg h3

/-- `c₁₀(4) = −2`, from the rung `c₁₂(4) = −24c₁₀(4) + 19c₁₀(4)` and `c₁₂(4) = 10`. -/
theorem phiC0_four : phiC0 4 = -2 := by
  have h := phiTwelveC0_eq 4
  rw [phiTwelveC0_four] at h
  have hj : HeatOperator.jmul S56.cE2 phiC0 4 = phiC0 4 := by
    simp [HeatOperator.jmul, Finset.sum_range_succ, S56.cE2, phiC0_nonpos]
  rw [hj] at h
  push_cast at h
  linear_combination h / 5

/-- The coefficient function of `E₆φ_{10,1}`. -/
noncomputable def sixteenA : ℤ → ℂ := Siegel.jmul (fun m ↦ (qExpansion 1 E₆).coeff m) phiTenCoeff

/-- The coefficient function of `E₄φ_{12,1}`. -/
noncomputable def sixteenB : ℤ → ℂ := Siegel.jmul (fun m ↦ (qExpansion 1 E₄).coeff m) phiTwelveCoeff

theorem sixteenA_mem : sixteenA ∈ jacobiCuspCoeffs 16 :=
  jmul_mem (by norm_num) E₆ phiTenCoeff_mem

theorem sixteenB_mem : sixteenB ∈ jacobiCuspCoeffs 16 :=
  jmul_mem (by norm_num) E₄ phiTwelveCoeff_mem

theorem jmul_three {a : ℕ → ℂ} {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) :
    Siegel.jmul a d 3 = a 0 * d 3 := by
  simp [Siegel.jmul, Finset.sum_range_succ, hneg]

theorem jmul_four {a : ℕ → ℂ} {d : ℤ → ℂ} (hneg : ∀ N ≤ 0, d N = 0) :
    Siegel.jmul a d 4 = a 0 * d 4 := by
  simp [Siegel.jmul, Finset.sum_range_succ, hneg]

theorem E₆_coeff_zero : (qExpansion 1 E₆).coeff 0 = 1 :=
  E_qExpansion_coeff_zero (by norm_num) ⟨3, rfl⟩

theorem E₄_coeff_zero : (qExpansion 1 E₄).coeff 0 = 1 := e4Coef_zero

theorem sixteen_values : sixteenA 3 = 1 ∧ sixteenA 4 = -2 ∧ sixteenB 3 = 1 ∧ sixteenB 4 = 10 := by
  simp only [sixteenA, sixteenB, jmul_three phiTenCoeff_nonpos, jmul_four phiTenCoeff_nonpos,
    jmul_three phiTwelveCoeff_nonpos, jmul_four phiTwelveCoeff_nonpos, E₆_coeff_zero,
    E₄_coeff_zero, one_mul]
  simp [phiTenCoeff, phiTwelveCoeff, discPart, phiC0_three, phiC0_four, phiTwelveC0_three,
    phiTwelveC0_four]

/-- **`J^cusp_{16,1} = ℂE₆φ_{10,1} ⊕ ℂE₄φ_{12,1}`**: every index-one Jacobi cusp form of weight 16
is `((10d(3) − d(4))/12)·E₆φ_{10,1} + ((2d(3) + d(4))/12)·E₄φ_{12,1}`. -/
theorem jacobiCusp_sixteen {d : ℤ → ℂ} (hd : d ∈ jacobiCuspCoeffs 16) :
    d = ((10 * d 3 - d 4) / 12) • sixteenA + ((2 * d 3 + d 4) / 12) • sixteenB := by
  obtain ⟨a3, a4, b3, b4⟩ := sixteen_values
  have hm : d - ((10 * d 3 - d 4) / 12) • sixteenA - ((2 * d 3 + d 4) / 12) • sixteenB ∈
      jacobiCuspCoeffs ((16 : ℕ) : ℤ) :=
    sub_mem (sub_mem hd (Submodule.smul_mem _ _ sixteenA_mem))
      (Submodule.smul_mem _ _ sixteenB_mem)
  have h0 := jacobi_plane_eq_zero (k := 16) (by decide) (by decide) hm
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a3, b3]; ring)
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a4, b4]; ring)
  rw [sub_sub, sub_eq_zero] at h0
  exact h0

end TauTrack.Braiding.HeatSixteen
