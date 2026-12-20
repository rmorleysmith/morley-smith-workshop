module

public import TauTrack.Braiding.SerreHeat
public import TauTrack.Braiding.HeatOperator
public import TauTrack.Siegel.JacobiDimTwelve

/-!
# The heat operator joins `φ_{10,1}` to `φ_{12,1}`, and `χ₁₀` to `χ₁₂` (S76)

The modified heat operator `L_{10,1} = 8πi∂_τ − ∂_z² + (38π²/3)E₂` (`HeatIndex`, §1u) maps the
corpus's Jacobi cusp form `φ_{10,1}` (`phiTenForm`) to weight 12 (`SerreHeat`), and
`J^cusp_{12,1} = ℂφ_{12,1}` (`jacobi_twelve_one_eq`) fixes the image up to one constant, read off
at `qζ` (discriminant 3): `−4π²·3 + 38π²/3 = 2π²/3`.

* **`modHeatOp_phiTen`**: `L_{10,1}φ_{10,1} = (2π²/3)·φ_{12,1}`.
* **`phiTwelveC0_eq`**: in discriminant form, with no `π` left,
  `c₁₂(D) = −6D·c₁₀(D) + 19·Σ_{i ≤ D/4} cE2(i)·c₁₀(D − 4i)`, `E₂ = Σ cE2(i)qⁱ = 1 − 24Σσ(i)qⁱ`.
* **`serreC_compTen`**: on the theta components (`CompData.ofJacobi`), the Serre derivative in
  weight `19/2` takes the components of `φ_{10,1}` to `−1/24` times those of `φ_{12,1}`:
  `ϑ_{19/2}h^{(10)}_μ = −(1/24)h^{(12)}_μ`.
* **`coeff₂_chiTwelveLift_heat`**: the Maass lift `χ₁₂` of `φ_{12,1}` is the Maass lift of the seed
  `−6D·c₁₀(D) + 19Σᵢ cE2(i)c₁₀(D − 4i)`, built from the seed of `χ₁₀` (`coeff₂_chiTen`).

Classical: `J^cusp_{10,1}`, `J^cusp_{12,1}` are lines and `J_{ev,1}^cusp` is generated over `M_*`
by `φ_{10,1}, φ_{12,1}` (Eichler–Zagier 1985, §3 and §9 `[memory]`); the heat operator and the Maass
lift (ibid., §3, §6; Maass 1979 `[memory]`). No novelty is claimed.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Braiding.HeatTenTwelve

open Siegel Siegel.PlusSpace

theorem phiC0_neg : ∀ N < 0, phiC0 N = 0 := fun N hN ↦ phiC0_nonpos N hN.le

theorem cusp_phiC0 : ∀ n r : ℤ, 4 * ((1 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → jc phiC0 n r = 0 :=
  fun n r h ↦ phiC0_nonpos _ (by simpa using h)

theorem cusp_phiTwelveC0 :
    ∀ n r : ℤ, 4 * ((1 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → jc phiTwelveC0 n r = 0 :=
  fun n r h ↦ phiTwelveC0_nonpos _ (by simpa using h)

/-- `L_{10,1}φ_{10,1} = −16π²ψ` for a corpus Jacobi cusp form `ψ` of weight 12 (`SerreHeat`). -/
theorem exists_heat_phiTen : ∃ ψ : JacobiForm 12 1, ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HeatIndex.modHeatOp 10 1 phiTenForm.toFun τ z = -(16 * π ^ 2) * ψ.toFun τ z := by
  obtain ⟨ψ, hψ⟩ := SerreHeat.exists_heat_jacobiForm (N := 1) (k := 10) ⟨5, by norm_num⟩
    phiTenForm (c := fun n r ↦ jc phiC0 n r) hasSum_jc_phiC0 cusp_phiC0
  exact ⟨ψ, fun τ hτ z ↦ by simpa using hψ τ hτ z⟩

/-- **`L_{10,1}φ_{10,1} = (2π²/3)·φ_{12,1}`**, on discriminant functions. -/
theorem modHeatCoef_phiTen :
    HeatOperator.modHeatCoef 10 phiC0 = (2 * π ^ 2 / 3 : ℂ) • phiTwelveC0 := by
  obtain ⟨ψ, hψ⟩ := exists_heat_phiTen
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set d := HeatOperator.modHeatCoef 10 phiC0 with hd
  set c := (-(16 * π ^ 2 : ℂ))⁻¹ • d with hcdef
  have hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ, HasSum (fun nr : ℤ × ℤ ↦
      jc c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (ψ.toFun τ z) := by
    intro τ hτ z
    have h := HeatIndex.hasSum_modHeat (k := 10) (m := 1) (c := fun n r ↦ jc phiC0 n r)
      (fun n r hn ↦ phiC0_neg _ (by nlinarith [sq_nonneg r])) hasSum_jc_phiC0 hτ z
    rw [hψ τ hτ z] at h
    convert h.mul_left (-(16 * π ^ 2 : ℂ))⁻¹ using 1
    · funext nr
      rw [HeatOperator.modHeat_jc phiC0_neg]
      simp only [hcdef, jc, Pi.smul_apply, smul_eq_mul]
      ring
    · field_simp
  have hd0 : ∀ N ≤ 0, d N = 0 := by
    intro N hN
    simp only [hd, HeatOperator.modHeatCoef, HeatOperator.heatCoef, HeatOperator.jmul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, phiC0_nonpos N hN, mul_zero, zero_add,
      show N.toNat = 0 by omega]
    simp [phiC0_nonpos N hN]
  have hcneg : ∀ N ≤ 0, c N = 0 := fun N hN ↦ by simp [hcdef, hd0 N hN]
  have key := jacobi_twelve_one_eq ψ hc hcneg
  have hd3 : d 3 = 2 * π ^ 2 / 3 := by
    simp only [hd, HeatOperator.modHeatCoef, HeatOperator.heatCoef, HeatOperator.jmul,
      HeatIndex.heatBeta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num [Finset.sum_range_succ, phiC0_three, S56.cE2, phiC0_nonpos]
    ring
  funext N
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hN : N % 4 = 0 ∨ N % 4 = 3
  · have h := key N hN
    simp only [hcdef, Pi.smul_apply, smul_eq_mul, hd3] at h
    have h16 : (-(16 * π ^ 2 : ℂ))⁻¹ ≠ 0 := by simp [hπ]
    exact mul_left_cancel₀ h16 (by rw [h]; ring)
  · have h1 : N % 4 = 1 ∨ N % 4 = 2 := by omega
    have hφ : phiC0 N = 0 := JacobiMul.discSupported_indexOneC phiCoef N h1
    have hφ' : phiTwelveC0 N = 0 := JacobiMul.discSupported_indexOneC phiTwelveCoef N h1
    have hj : HeatOperator.jmul S56.cE2 phiC0 N = 0 :=
      HeatOperator.discSupported_jmul (JacobiMul.discSupported_indexOneC phiCoef) _ N h1
    simp only [hd, HeatOperator.modHeatCoef, HeatOperator.heatCoef, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hφ, hφ', hj]
    ring

/-- **`L_{10,1}φ_{10,1} = (2π²/3)·φ_{12,1}`** as functions. -/
theorem modHeatOp_phiTen {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HeatIndex.modHeatOp 10 1 phiTenForm.toFun τ z =
      (2 * π ^ 2 / 3 : ℂ) * phiTwelveForm.toFun τ z := by
  refine (HeatIndex.hasSum_modHeat (k := 10) (m := 1) (c := fun n r ↦ jc phiC0 n r)
    (fun n r hn ↦ phiC0_neg _ (by nlinarith [sq_nonneg r])) hasSum_jc_phiC0 hτ z).unique ?_
  convert (hasSum_jc_phiTwelveC0 τ hτ z).mul_left (2 * π ^ 2 / 3 : ℂ) using 1
  funext nr
  rw [HeatOperator.modHeat_jc phiC0_neg, modHeatCoef_phiTen]
  simp only [jc, Pi.smul_apply, smul_eq_mul]
  ring

/-- **`φ_{12,1}` from `φ_{10,1}` on discriminants**:
`c₁₂(D) = −6D·c₁₀(D) + 19·Σᵢ cE2(i)·c₁₀(D − 4i)`. -/
theorem phiTwelveC0_eq (N : ℤ) :
    phiTwelveC0 N = -(6 * N) * phiC0 N + 19 * HeatOperator.jmul S56.cE2 phiC0 N := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := congrFun modHeatCoef_phiTen N
  simp only [HeatOperator.modHeatCoef, HeatOperator.heatCoef, HeatIndex.heatBeta, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h
  have h0 : (2 * π ^ 2 / 3 : ℂ) ≠ 0 := by simp [hπ]
  apply mul_left_cancel₀ h0
  rw [← h]
  push_cast
  ring

/-! ## The theta components: `ϑ_{19/2}h^{(10)} = −(1/24)h^{(12)}` -/

/-- Two component families whose Jacobi coefficients are proportional have proportional
coefficients `b_μ(D)`. -/
theorem b_eq_smul_of_jc {N : ℕ} [NeZero N] {F G : CompData N} (a : ℂ)
    (h : ∀ n r, F.jc n r = a * G.jc n r) (μ : ZMod (2 * N)) (D : ℤ) :
    F.b μ D = a * G.b μ D := by
  by_cases hD : (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0
  · obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero hD
    have hr : (((μ.val : ℤ)) : ZMod (2 * N)) = μ := by simp
    have := h n μ.val
    unfold CompData.jc at this
    rwa [hr, show 4 * (N : ℤ) * n - (μ.val : ℤ) ^ 2 = D by linarith] at this
  · rw [F.support μ D hD, G.support μ D hD, mul_zero]

/-- The theta components of `φ_{10,1}`. -/
noncomputable def compTen : CompData 1 :=
  CompData.ofJacobi (N := 1) phiTenForm (c := fun n r ↦ jc phiC0 n r) hasSum_jc_phiC0 cusp_phiC0
    ⟨5, by norm_num⟩

/-- The theta components of `φ_{12,1}`. -/
noncomputable def compTwelve : CompData 1 :=
  CompData.ofJacobi (N := 1) phiTwelveForm (c := fun n r ↦ jc phiTwelveC0 n r)
    hasSum_jc_phiTwelveC0 cusp_phiTwelveC0 ⟨6, by norm_num⟩

theorem jc_compTen (n r : ℤ) : compTen.jc n r = jc phiC0 n r :=
  CompData.jc_ofJacobi _ _ _ _ n r

theorem jc_compTwelve (n r : ℤ) : compTwelve.jc n r = jc phiTwelveC0 n r :=
  CompData.jc_ofJacobi _ _ _ _ n r

theorem jc_serreFam_compTen (n r : ℤ) :
    (SerreHeat.serreFam compTen (((10 : ℤ) : ℂ) - 1 / 2)).jc n r =
      -(1 / 24) * compTwelve.jc n r := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := SerreHeat.modHeat_jc compTen 10 n r
  have e : (fun n r ↦ compTen.jc n r) = fun n r ↦ jc phiC0 n r :=
    funext₂ fun n r ↦ jc_compTen n r
  rw [e, Nat.cast_one, HeatOperator.modHeat_jc phiC0_neg, modHeatCoef_phiTen] at h
  rw [jc_compTwelve]
  simp only [jc, Pi.smul_apply, smul_eq_mul, mul_one] at h ⊢
  have h16 : (-(16 * π ^ 2 : ℂ)) ≠ 0 := by simp [hπ]
  apply mul_left_cancel₀ h16
  rw [← h]
  field_simp
  ring

/-- **The Serre derivative in weight `19/2` takes the theta components of `φ_{10,1}` to `−1/24`
times those of `φ_{12,1}`.** -/
theorem serreC_compTen (μ : ZMod (2 * 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    SerreHeat.serreC (19 / 2) (compTen.comp μ) τ = -(1 / 24) * compTwelve.comp μ τ := by
  have hw : ((10 : ℤ) : ℂ) - 1 / 2 = 19 / 2 := by norm_num
  rw [← hw, ← SerreHeat.comp_serreFam compTen _ μ hτ]
  have hb := b_eq_smul_of_jc (-(1 / 24)) jc_serreFam_compTen μ
  simp only [CompData.comp, qser]
  rw [← tsum_mul_left]
  exact tsum_congr fun D ↦ by rw [hb D]; ring

/-! ## The Maass lifts -/

/-- **`χ₁₂` is the Maass lift of the heat image of `χ₁₀`'s seed**: its seed is
`c₁₂(D) = −6D·c₁₀(D) + 19Σᵢ cE2(i)c₁₀(D − 4i)`, `c₁₀` the seed of `χ₁₀` (`coeff₂_chiTen`). -/
theorem coeff₂_chiTwelveLift_heat (t : ℤ × ℤ × ℤ) :
    chiTwelveLift.coeff₂ t = maassG 12 (discPart fun N ↦
      -(6 * N) * phiC0 N + 19 * HeatOperator.jmul S56.cE2 phiC0 N) t := by
  have e : phiTwelveC0 = fun N ↦ -(6 * N) * phiC0 N + 19 * HeatOperator.jmul S56.cE2 phiC0 N :=
    funext phiTwelveC0_eq
  rw [coeff₂_chiTwelveLift, e]

end TauTrack.Braiding.HeatTenTwelve
