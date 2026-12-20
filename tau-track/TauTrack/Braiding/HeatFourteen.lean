module

public import TauTrack.Braiding.HeatTenTwelve
public import TauTrack.Siegel.PhiFourteen

/-!
# The next rung: `L_{12,1}φ_{12,1} = (10π²/3)·E₄φ_{10,1}`, and a modular differential equation (S76)

The modified heat operator `L_{12,1} = 8πi∂_τ − ∂_z² + (46π²/3)E₂` maps `φ_{12,1}` to the line
`J^cusp_{14,1} = ℂ·φ_{14,1}`, `φ_{14,1} = E₄φ_{10,1}` (`PhiFourteen`, `jacobi_line_eq`), and the
constant is read off at discriminant 3: `−4π²·3 + 46π²/3 = 10π²/3`.

* **`modHeatOp_phiTwelve`**: `L_{12,1}φ_{12,1} = (10π²/3)·E₄φ_{10,1}`.
* **`phiC14_eq`**: `c₁₄(D) = −(6/5)D·c₁₂(D) + (23/5)·Σᵢ cE2(i)·c₁₂(D − 4i)`.
* **`serreC_compTwelve`**: `ϑ_{23/2}h^{(12)}_μ = −(5/24)·h^{(14)}_μ` on the theta components.
* **`comp_compFourteen`**: `h^{(14)}_μ = E₄·h^{(10)}_μ`.
* **`modHeatOp_modHeatOp_phiTen`**: `L_{12,1}L_{10,1}φ_{10,1} = (20π⁴/9)·E₄φ_{10,1}`.
* **`serreC_serreC_compTen`**: the theta components of `φ_{10,1}` solve the second-order modular
  linear differential equation `ϑ_{23/2}ϑ_{19/2}h = (5/576)·E₄h`.
* **`coeff₂_chiFourteen_heat`**: `χ₁₄` (`= ψ₄χ₁₀` classically) is the Maass lift of the heat image
  of `χ₁₂`'s seed.

Reading (not in Lean). With `u_μ = h_μ/η¹⁹` (weight 0, since `ϑ_{1/2}η = 0`) the equation is
`ϑ₂ϑ₀u = (5/576)E₄u`, the Mathur–Mukhi–Sen equation with indicial roots `−1/24`, `5/24`: central
charge 1, conformal weights `0, 1/4`. These are the data of `SU(2)₁`, whose characters are
`θ_{1,μ}(τ, 0)/η`. This matches the corpus's `phiTen = −η¹⁸ϑ²` (`PhiTenOne`): by hand,
`ϑ₁(τ, z)² = θ_{1,0}(τ)θ_{1,1}(τ, z) − θ_{1,1}(τ)θ_{1,0}(τ, z)`, so `h_1 = η¹⁸θ_{1,0}` and
`h_0 = −η¹⁸θ_{1,1}` (checked against `c₁₀(3, 4, 7, 8) = 1, −2, −16, 36`). The monodromy of the
equation is then the Weil representation of `⟨2⟩`, the semion of §1a.

Classical: Eichler–Zagier 1985, §3, §9 `[memory]`; Kaneko–Zagier and Kaneko–Koike on modular
differential equations, Mathur–Mukhi–Sen 1988 `[memory]`. No novelty is claimed.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Braiding.HeatFourteen

open Siegel Siegel.PlusSpace HeatTenTwelve

theorem phiTwelveC0_neg : ∀ N < 0, phiTwelveC0 N = 0 := fun N hN ↦ phiTwelveC0_nonpos N hN.le

theorem cusp_phiC14 : ∀ n r : ℤ, 4 * ((1 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → jc phiC14 n r = 0 :=
  fun n r h ↦ phiC14_nonpos _ (by simpa using h)

/-- `c₁₄` vanishes off `D ≡ 0, 3 (mod 4)`. -/
theorem phiC14_off {N : ℤ} (h : N % 4 = 1 ∨ N % 4 = 2) : phiC14 N = 0 := by
  unfold phiC14
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  rw [show phiC0 (N - 4 * m) = 0 from JacobiMul.discSupported_indexOneC phiCoef _ (by omega),
    zero_mul]

/-- `c₁₄(D)` as a finite sum: `Σ_{m ≤ D} c₁₀(D − 4m)·e₄(m)`. -/
theorem phiC14_eq_sum (D : ℤ) :
    phiC14 D = ∑ i ∈ Finset.range (D.toNat + 1), e4Coef i * phiC0 (D - 4 * i) := by
  unfold phiC14
  rw [tsum_eq_sum (s := Finset.range (D.toNat + 1)) fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    rw [phiC0_nonpos _ (by omega), zero_mul]]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `L_{12,1}φ_{12,1} = −16π²ψ` for a corpus Jacobi cusp form `ψ` of weight 14. -/
theorem exists_heat_phiTwelve : ∃ ψ : JacobiForm 14 1, ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HeatIndex.modHeatOp 12 1 phiTwelveForm.toFun τ z = -(16 * π ^ 2) * ψ.toFun τ z := by
  obtain ⟨ψ, hψ⟩ := SerreHeat.exists_heat_jacobiForm (N := 1) (k := 12) ⟨6, by norm_num⟩
    phiTwelveForm (c := fun n r ↦ jc phiTwelveC0 n r) hasSum_jc_phiTwelveC0 cusp_phiTwelveC0
  exact ⟨ψ, fun τ hτ z ↦ by simpa using hψ τ hτ z⟩

/-- **`L_{12,1}φ_{12,1} = (10π²/3)·φ_{14,1}`**, on discriminant functions. -/
theorem modHeatCoef_phiTwelve :
    HeatOperator.modHeatCoef 12 phiTwelveC0 = (10 * π ^ 2 / 3 : ℂ) • phiC14 := by
  obtain ⟨ψ, hψ⟩ := exists_heat_phiTwelve
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set d := HeatOperator.modHeatCoef 12 phiTwelveC0 with hd
  set c := (-(16 * π ^ 2 : ℂ))⁻¹ • d with hcdef
  have hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, HasSum (fun nr : ℤ × ℤ ↦
      jc c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (ψ.toFun τ z) := by
    intro τ hτ z
    have h := HeatIndex.hasSum_modHeat (k := 12) (m := 1) (c := fun n r ↦ jc phiTwelveC0 n r)
      (fun n r hn ↦ phiTwelveC0_neg _ (by nlinarith [sq_nonneg r])) hasSum_jc_phiTwelveC0 hτ z
    rw [hψ τ hτ z] at h
    convert h.mul_left (-(16 * π ^ 2 : ℂ))⁻¹ using 1
    · funext nr
      rw [HeatOperator.modHeat_jc phiTwelveC0_neg]
      simp only [hcdef, jc, Pi.smul_apply, smul_eq_mul]
      ring
    · field_simp
  have hd0 : ∀ N ≤ 0, d N = 0 := by
    intro N hN
    simp only [hd, HeatOperator.modHeatCoef, HeatOperator.heatCoef, HeatOperator.jmul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, phiTwelveC0_nonpos N hN, mul_zero, zero_add,
      show N.toNat = 0 by omega]
    simp [phiTwelveC0_nonpos N hN]
  have hcneg : ∀ N ≤ 0, c N = 0 := fun N hN ↦ by simp [hcdef, hd0 N hN]
  have key := jacobi_line_eq (k := 14) (by decide) (by decide) phiFourteenForm hasSum_jc_phiC14
    phiC14_nonpos phiC14_three ψ hc hcneg
  have hd3 : d 3 = 10 * π ^ 2 / 3 := by
    simp only [hd, HeatOperator.modHeatCoef, HeatOperator.heatCoef, HeatOperator.jmul,
      HeatIndex.heatBeta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num [Finset.sum_range_succ, phiTwelveC0_three, S56.cE2, phiTwelveC0_nonpos]
    ring
  funext N
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hN : N % 4 = 0 ∨ N % 4 = 3
  · have h := key N hN
    simp only [hcdef, Pi.smul_apply, smul_eq_mul, hd3] at h
    have h16 : (-(16 * π ^ 2 : ℂ))⁻¹ ≠ 0 := by simp [hπ]
    exact mul_left_cancel₀ h16 (by rw [h]; ring)
  · have h1 : N % 4 = 1 ∨ N % 4 = 2 := by omega
    have hφ : phiTwelveC0 N = 0 := JacobiMul.discSupported_indexOneC phiTwelveCoef N h1
    have hj : HeatOperator.jmul S56.cE2 phiTwelveC0 N = 0 :=
      HeatOperator.discSupported_jmul (JacobiMul.discSupported_indexOneC phiTwelveCoef) _ N h1
    simp only [hd, HeatOperator.modHeatCoef, HeatOperator.heatCoef, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hφ, hj, phiC14_off h1]
    ring

/-- **`L_{12,1}φ_{12,1} = (10π²/3)·E₄φ_{10,1}`** as functions. -/
theorem modHeatOp_phiTwelve {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HeatIndex.modHeatOp 12 1 phiTwelveForm.toFun τ z =
      (10 * π ^ 2 / 3 : ℂ) * (phiTenForm.toFun τ z * e4C τ) := by
  refine (HeatIndex.hasSum_modHeat (k := 12) (m := 1) (c := fun n r ↦ jc phiTwelveC0 n r)
    (fun n r hn ↦ phiTwelveC0_neg _ (by nlinarith [sq_nonneg r])) hasSum_jc_phiTwelveC0 hτ z).unique
    ?_
  convert (hasSum_jc_phiC14 τ hτ z).mul_left (10 * π ^ 2 / 3 : ℂ) using 1
  funext nr
  rw [HeatOperator.modHeat_jc phiTwelveC0_neg, modHeatCoef_phiTwelve]
  simp only [jc, Pi.smul_apply, smul_eq_mul]
  ring

/-- **`φ_{14,1}` from `φ_{12,1}` on discriminants**:
`c₁₄(D) = −(6/5)D·c₁₂(D) + (23/5)·Σᵢ cE2(i)·c₁₂(D − 4i)`. -/
theorem phiC14_eq (N : ℤ) :
    phiC14 N = -(6 / 5 * N) * phiTwelveC0 N +
      23 / 5 * HeatOperator.jmul S56.cE2 phiTwelveC0 N := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := congrFun modHeatCoef_phiTwelve N
  simp only [HeatOperator.modHeatCoef, HeatOperator.heatCoef, HeatIndex.heatBeta, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h
  have h0 : (10 * π ^ 2 / 3 : ℂ) ≠ 0 := by simp [hπ]
  apply mul_left_cancel₀ h0
  rw [← h]
  push_cast
  field_simp
  ring

/-! ## The theta components: `ϑ_{23/2}h^{(12)} = −(5/24)h^{(14)}` and `h^{(14)} = E₄h^{(10)}` -/

/-- The theta components of `φ_{14,1}`. -/
noncomputable def compFourteen : CompData 1 :=
  CompData.ofJacobi (N := 1) phiFourteenForm (c := fun n r ↦ jc phiC14 n r) hasSum_jc_phiC14
    cusp_phiC14 ⟨7, by norm_num⟩

theorem jc_compFourteen (n r : ℤ) : compFourteen.jc n r = jc phiC14 n r :=
  CompData.jc_ofJacobi _ _ _ _ n r

theorem jc_serreFam_compTwelve (n r : ℤ) :
    (SerreHeat.serreFam compTwelve (((12 : ℤ) : ℂ) - 1 / 2)).jc n r =
      -(5 / 24) * compFourteen.jc n r := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := SerreHeat.modHeat_jc compTwelve 12 n r
  have e : (fun n r ↦ compTwelve.jc n r) = fun n r ↦ jc phiTwelveC0 n r :=
    funext₂ fun n r ↦ jc_compTwelve n r
  rw [e, Nat.cast_one, HeatOperator.modHeat_jc phiTwelveC0_neg, modHeatCoef_phiTwelve] at h
  rw [jc_compFourteen]
  simp only [jc, Pi.smul_apply, smul_eq_mul, mul_one] at h ⊢
  have h16 : (-(16 * π ^ 2 : ℂ)) ≠ 0 := by simp [hπ]
  apply mul_left_cancel₀ h16
  rw [← h]
  field_simp
  ring

/-- **The Serre derivative in weight `23/2` takes the theta components of `φ_{12,1}` to `−5/24`
times those of `φ_{14,1}`.** -/
theorem serreC_compTwelve (μ : ZMod (2 * 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    SerreHeat.serreC (23 / 2) (compTwelve.comp μ) τ = -(5 / 24) * compFourteen.comp μ τ := by
  have hw : ((12 : ℤ) : ℂ) - 1 / 2 = 23 / 2 := by norm_num
  rw [← hw, ← SerreHeat.comp_serreFam compTwelve _ μ hτ]
  have hb := b_eq_smul_of_jc (-(5 / 24)) jc_serreFam_compTwelve μ
  simp only [CompData.comp, qser]
  rw [← tsum_mul_left]
  exact tsum_congr fun D ↦ by rw [hb D]; ring

/-- For index 1, the component coefficients of `CompData.ofJacobi` with discriminant
coefficients `c₀` are `c₀` on the support. -/
theorem b_ofJacobi_disc {k : ℤ} {φ : JacobiForm k 1} {c₀ : ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, HasSum (fun nr : ℤ × ℤ ↦
      jc c₀ nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * ((1 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → jc c₀ n r = 0) (hk : Even k)
    (μ : ZMod (2 * 1)) (D : ℤ) :
    (CompData.ofJacobi (N := 1) φ (c := fun n r ↦ jc c₀ n r) hc hcusp hk).b μ D =
      if (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 then c₀ D else 0 := by
  simp only [CompData.ofJacobi, jacobiCoeffFamily]
  split_ifs with h
  · obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h
    rw [hn, Int.mul_ediv_cancel_left _ (by norm_num)]
    simp only [jc]
    congr 1
    push_cast at hn ⊢
    linarith
  · rfl

theorem b_compTen_disc (μ : ZMod (2 * 1)) (D : ℤ) :
    compTen.b μ D = if (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 then phiC0 D else 0 :=
  b_ofJacobi_disc hasSum_jc_phiC0 cusp_phiC0 ⟨5, by norm_num⟩ μ D

theorem b_compFourteen_disc (μ : ZMod (2 * 1)) (D : ℤ) :
    compFourteen.b μ D =
      if (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 then phiC14 D else 0 := by
  unfold compFourteen
  exact b_ofJacobi_disc (k := 14) (φ := phiFourteenForm) (c₀ := phiC14) hasSum_jc_phiC14
    cusp_phiC14 _ μ D

/-- `b^{(14)}_μ(D) = Σ_{i ≤ D} e₄(i)·b^{(10)}_μ(D − 4i)`. -/
theorem b_compFourteen (μ : ZMod (2 * 1)) (D : ℤ) :
    compFourteen.b μ D =
      ∑ i ∈ Finset.range (D.toNat + 1), e4Coef i * compTen.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) := by
  have hT' : ∀ i : ℕ, compTen.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) =
      if (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 then phiC0 (D - 4 * i) else 0 := by
    intro i
    rw [b_compTen_disc]
    have e : D - ((4 * 1 : ℕ) : ℤ) * i + (μ.val : ℤ) ^ 2 =
        (D + (μ.val : ℤ) ^ 2) + 4 * ((1 : ℕ) : ℤ) * (-(i : ℤ)) := by push_cast; ring
    rw [e, Int.add_mul_emod_self_left]
    congr 2
  simp_rw [hT', b_compFourteen_disc]
  split_ifs
  · rw [phiC14_eq_sum]
  · simp

/-- **`h^{(14)}_μ = E₄·h^{(10)}_μ`**: the theta components of `φ_{14,1} = E₄φ_{10,1}`. -/
theorem comp_compFourteen (μ : ZMod (2 * 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    compFourteen.comp μ τ = e4C τ * compTen.comp μ τ := by
  have hx : 0 < (τ / (4 * ((1 : ℕ) : ℂ))).im := by
    simp only [Nat.cast_one, mul_one]
    rw [div_ofNat_im]
    positivity
  have e : (((4 * 1 : ℕ) : ℂ)) * (τ / (4 * ((1 : ℕ) : ℂ))) = τ := by push_cast; ring
  have hE : HasSum (fun i : ℕ ↦ e4Coef i * cexp (2 * π * I * (i * (((4 * 1 : ℕ) : ℂ) *
      (τ / (4 * ((1 : ℕ) : ℂ))))))) (e4C τ) := by
    simp only [e]
    exact hasSum_e4C hτ
  have h2 := SerreHeat.hasSum_qmul (L := 4 * 1) (by norm_num) (compTen.nonpos μ) hE
    (hasSum_qser (compTen.qsummable μ) (compTen.nonpos μ) hx)
  have hc : compTen.comp μ τ = qser (compTen.b μ) (τ / (4 * ((1 : ℕ) : ℂ))) := rfl
  rw [hc]
  refine (hasSum_qser (compFourteen.qsummable μ) (compFourteen.nonpos μ) hx).unique ?_
  convert h2 using 2 with D
  rw [b_compFourteen]

/-! ## Two rungs: `L_{12,1}L_{10,1}φ_{10,1} = (20π⁴/9)E₄φ_{10,1}` and the differential equation -/

theorem deriv_eq_of_eqOn {f g : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (h : ∀ σ : ℂ, 0 < σ.im → f σ = g σ) : deriv f τ = deriv g τ := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hU : IsOpen {σ : ℂ | 0 < σ.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hU.mem_nhds hτ] with σ hσ
  exact h σ hσ

/-- The modified heat operator only sees a function on the upper half plane, and is linear. -/
theorem modHeatOp_congr_smul (k : ℤ) (m : ℂ) {f g : ℂ → ℂ → ℂ} (a : ℂ)
    (h : ∀ σ : ℂ, 0 < σ.im → ∀ z, f σ z = a * g σ z) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HeatIndex.modHeatOp k m f τ z = a * HeatIndex.modHeatOp k m g τ z := by
  have h1 : deriv (fun t ↦ f t z) τ = a * deriv (fun t ↦ g t z) τ := by
    rw [deriv_eq_of_eqOn (g := fun t ↦ a * g t z) hτ fun σ hσ ↦ h σ hσ z,
      deriv_const_mul_field']
  have h2 : f τ = fun w ↦ a * g τ w := funext fun w ↦ h τ hτ w
  have h3 : deriv (deriv (f τ)) z = a * deriv (deriv (g τ)) z := by
    rw [h2]
    rw [deriv_const_mul_field', deriv_const_mul_field']
  simp only [HeatIndex.modHeatOp, HeatIndex.heatOp, h1, h3, h τ hτ z]
  ring

/-- **Two rungs of the ladder**: `L_{12,1}L_{10,1}φ_{10,1} = (20π⁴/9)·E₄φ_{10,1}`. -/
theorem modHeatOp_modHeatOp_phiTen {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HeatIndex.modHeatOp 12 1 (HeatIndex.modHeatOp 10 1 phiTenForm.toFun) τ z =
      (20 * π ^ 4 / 9 : ℂ) * (phiTenForm.toFun τ z * e4C τ) := by
  rw [modHeatOp_congr_smul 12 1 (2 * π ^ 2 / 3) (fun σ hσ w ↦ modHeatOp_phiTen hσ w) hτ z,
    modHeatOp_phiTwelve hτ z]
  ring

/-- The Serre derivative only sees a function on the upper half plane, and is linear. -/
theorem serreC_congr_smul (w : ℂ) {f g : ℂ → ℂ} (a : ℂ) (h : ∀ σ : ℂ, 0 < σ.im → f σ = a * g σ)
    {τ : ℂ} (hτ : 0 < τ.im) : SerreHeat.serreC w f τ = a * SerreHeat.serreC w g τ := by
  have h1 : deriv f τ = a * deriv g τ := by
    rw [deriv_eq_of_eqOn (g := fun t ↦ a * g t) hτ h, deriv_const_mul_field']
  simp only [SerreHeat.serreC, h1, h τ hτ]
  ring

/-- **The theta components of `φ_{10,1}` solve a second-order modular differential equation**:
`ϑ_{23/2}ϑ_{19/2}h_μ = (5/576)·E₄·h_μ`. -/
theorem serreC_serreC_compTen (μ : ZMod (2 * 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    SerreHeat.serreC (23 / 2) (SerreHeat.serreC (19 / 2) (compTen.comp μ)) τ =
      5 / 576 * e4C τ * compTen.comp μ τ := by
  rw [serreC_congr_smul (23 / 2) (-(1 / 24)) (fun σ hσ ↦ serreC_compTen μ hσ) hτ,
    serreC_compTwelve μ hτ, comp_compFourteen μ hτ]
  ring

/-! ## The Maass lift `χ₁₄` -/

/-- **`χ₁₄` is the Maass lift of the heat image of `χ₁₂`'s seed**:
`c₁₄(D) = −(6/5)D·c₁₂(D) + (23/5)Σᵢ cE2(i)c₁₂(D − 4i)`. -/
theorem coeff₂_chiFourteen_heat (t : ℤ × ℤ × ℤ) :
    chiFourteen.coeff₂ t = maassG 14 (discPart fun N ↦
      -(6 / 5 * N) * phiTwelveC0 N + 23 / 5 * HeatOperator.jmul S56.cE2 phiTwelveC0 N) t := by
  have e : phiC14 = fun N ↦
      -(6 / 5 * N) * phiTwelveC0 N + 23 / 5 * HeatOperator.jmul S56.cE2 phiTwelveC0 N :=
    funext phiC14_eq
  rw [coeff₂_chiFourteen, e]

end TauTrack.Braiding.HeatFourteen
