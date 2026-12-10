import TauTrack.ShimuraKohnen.AdjointM3
import TauTrack.ShimuraKohnen.LiftCuspM3
import TauTrack.ShimuraKohnen.PoincarePairingN

/-!
# Kohnen–Zagier at `D = −3` for `ΔE₆` (unconditional) and `L(ΔE₆ ⊗ χ₋₃, 9) > 0`

Assembles the `D = −3` lift (`LiftCuspM3`), the generic adjoint (`AdjointD`), the level-9 adjoint
Fourier coefficient (`AdjointM3`), and the Poincaré series `P₃` (`PoincarePairingN`, STRUCTURES
1.214) to prove Kohnen–Zagier's formula at `k = 9`, `D = −3`, with no hypothesis:

  `c(3)² / ⟨h, h⟩ = (8!/π⁹) · 3^{17/2} · L(ΔE₆ ⊗ χ₋₃, 9) / ⟨ΔE₆, ΔE₆⟩`.

* **Reality of `L(ΔE₆ ⊗ χ₋₃, 9)`.** `sign_neg_three`, `L_deltaE6_chiNeg3_nine`,
  `summable_cvTermM3`, `im_cvTermM3`, and **`L_deltaE6_chiNeg3_nine_im_eq_zero`**.
* **Pairing `P₃` with `Φ*_{-3}(ΔE₆)`.** `bAdj3`, `adjPairM3_fourier`, and
  **`integral_fdo_uWN_adjM3`**: `∫_{𝒟ᵒ} (v^{19/2}/2)(P₃,₀ Ā₀ + P₃,₁ Ā₁) dμ = b̄₃ κ₃`.
* **Closing identity.** `shkLiftM3_hTen_eq` (`Φ_{-3}(h) = 1024√3 · ΔE₆`),
  `KohnenZagierMinusThree`, and **`kohnenZagierMinusThree`**.
* **Nonvanishing for free.** **`L_deltaE6_chiNeg3_nine_pos`** and
  **`L_deltaE6_chiNeg3_nine_ne_zero`**, deduced directly from `kohnenZagierMinusThree` and
  `c(3) = 1 ≠ 0` with no numerical bound.

No named inputs. No novelty is claimed.
-/

open Complex Filter Topology Set MeasureTheory
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen.MinusThree

open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel.PlusSpace

/-! ## `L(ΔE₆ ⊗ χ₋₃, 9)` is real -/

theorem sign_neg_three : (-1 : ℂ) ^ (8 + 1) * ((-3 : ℤ).sign : ℂ) = 1 := by
  rw [show (-3 : ℤ).sign = -1 by decide]
  norm_num

/-- `L(ΔE₆ ⊗ χ₋₃, 9) = 2 (2π/3)⁹ / 8! · Σⱼ χ₋₃(j) τ₁₈(j) G₈(2πj/3)`. -/
theorem L_deltaE6_chiNeg3_nine :
    ModularForm.L eighteen_pos twistF3 9 =
      2 * (2 * (π : ℂ) / 3) ^ 9 / (Nat.factorial 8 : ℂ) *
        ∑' j : ℕ, chiNeg3 j * dE6 j * (Gint 8 (j * (2 * π / 3)) : ℂ) := by
  have h := L_twistOne_chiD_center isFundamentalDiscr_neg_three (n := 8) deltaE6 sign_neg_three
    eighteen_pos
  have h3 : (((-3 : ℤ).natAbs : ℕ) : ℝ) = 3 := by norm_num
  have h3c : (((-3 : ℤ).natAbs : ℕ) : ℂ) = 3 := by norm_num
  simp only [coeff_deltaE6, h3, h3c] at h
  rw [show (9 : ℂ) = ((8 : ℕ) : ℂ) + 1 by norm_num, h]

theorem summable_cvTermM3 :
    Summable fun j : ℕ ↦ chiNeg3 j * dE6 j * (Gint 8 (j * (2 * π / 3)) : ℂ) := by
  have h := summable_integral_norm_axisTerm twistF3 (n := 8) (by norm_num)
  refine Summable.of_norm ?_
  refine h.congr fun j ↦ ?_
  rw [integral_norm_axisTerm, coeff_twistOne, coeff_deltaE6, xN_sq,
    show (((-3 : ℤ).natAbs : ℕ) : ℝ) = 3 by norm_num, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Gint_nonneg 8 _)]

theorem im_cvTermM3 (j : ℕ) : (chiNeg3 j * dE6 j * (Gint 8 (j * (2 * π / 3)) : ℂ)).im = 0 := by
  simp [dE6_eq_coeff, chiNeg3, chiD, fundamentalDiscriminantCharCast, MulChar.ringHomComp_apply]

/-- **`L(ΔE₆ ⊗ χ₋₃, 9)` is real.** -/
theorem L_deltaE6_chiNeg3_nine_im_eq_zero :
    (ModularForm.L eighteen_pos twistF3 9).im = 0 := by
  have hc : 2 * (2 * (π : ℂ) / 3) ^ 9 / (Nat.factorial 8 : ℂ) =
      ((2 * (2 * π / 3) ^ 9 / (Nat.factorial 8 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have him : (∑' j : ℕ, chiNeg3 j * dE6 j * (Gint 8 (j * (2 * π / 3)) : ℂ)).im = 0 := by
    rw [Complex.im_tsum summable_cvTermM3]
    simp_rw [im_cvTermM3]
    simp
  rw [L_deltaE6_chiNeg3_nine, hc, Complex.im_ofReal_mul, him, mul_zero]

/-! ## Pairing `P₃` with `Φ*_{-3}(ΔE₆)` -/

/-- `b₃ = (3/2)⁹ · 8!/π⁹ · L(ΔE₆ ⊗ χ₋₃, 9)`. -/
noncomputable def bAdj3 : ℂ :=
  (3 / 2 : ℂ) ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
    ModularForm.L eighteen_pos twistF3 9

theorem conj_bAdj3 : conj bAdj3 = bAdj3 := by
  have hLc : conj (ModularForm.L eighteen_pos twistF3 9) = ModularForm.L eighteen_pos twistF3 9 :=
    Complex.conj_eq_iff_im.mpr L_deltaE6_chiNeg3_nine_im_eq_zero
  unfold bAdj3
  simp only [map_mul, map_div₀, map_pow, hLc, Complex.conj_ofReal, map_natCast, map_ofNat]

theorem adjPairM3_fourier {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, compY 1 kdM3.adjPair.Y0 kdM3.adjPair.Y1 (x + y * I) *
      cexp (-(2 * π * I * (((4 * 1 - 1 ^ 2 : ℤ) : ℂ) * x / 4))) =
      bAdj3 * Real.exp (-(π * ((4 * 1 - 1 ^ 2 : ℤ) : ℝ) * y / 2)) := by
  have hcomp : ∀ τ : ℂ, compY 1 kdM3.adjPair.Y0 kdM3.adjPair.Y1 τ = kdM3.adjC 1 τ := fun τ ↦ by
    simp only [compY, show ¬Even (1 : ℤ) by decide, ↓reduceIte]; rfl
  have h := adjFourierM3_deltaE6 hy
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at h
  simp only [hcomp]
  have h3c : (((4 * 1 - 1 ^ 2 : ℤ) : ℂ)) = 3 := by norm_num
  have h3r : (((4 * 1 - 1 ^ 2 : ℤ) : ℝ)) = 3 := by norm_num
  rw [h3c, h3r, show π * 3 * y / 2 = 3 * π * y / 2 by ring]
  exact h

/-- **`∫_{𝒟ᵒ} (v^{19/2}/2)(P₃,₀ Ā₀ + P₃,₁ Ā₁) dμ = b̄₃ κ₃`** for `A = Φ*_{-3}(ΔE₆)`. -/
theorem integral_fdo_uWN_adjM3 :
    ∫ τ in ModularGroup.fdo, uWN kdM3.adjPair 1 1 (by norm_num) τ =
      conj bAdj3 * (kappaN 3 : ℂ) := by
  have hcont : Continuous fun τ : ℍ ↦ compY 1 kdM3.adjPair.Y0 kdM3.adjPair.Y1 τ := by
    have heq : (fun τ : ℍ ↦ compY 1 kdM3.adjPair.Y0 kdM3.adjPair.Y1 τ) =
        fun τ : ℍ ↦ kdM3.adjC 1 τ := funext fun τ ↦ by
      simp only [compY, show ¬Even (1 : ℤ) by decide, ↓reduceIte]; rfl
    rw [heq]
    exact kdM3.continuous_adjC 1
  have h := integral_fdo_uWN (Y := kdM3.adjPair) (n := 1) (r := 1) (by norm_num) hcont bAdj3
    fun _ hy ↦ adjPairM3_fourier hy
  simpa [show (((4 * 1 - 1 ^ 2 : ℤ) : ℝ)) = 3 by norm_num] using h

/-! ## Kohnen–Zagier at `D = −3` and positivity of `L(ΔE₆ ⊗ χ₋₃, 9)` -/

theorem shkLiftM3_hTen_eq (z : ℍ) : kdM3.shkLift hTen z = 1024 * r3 * deltaE6 z := by
  rw [shkLiftM3_hTen_apply, deltaE6, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    shkCusp_hTen_apply]
  field_simp

/-- **Kohnen–Zagier at `D = −3` for `ΔE₆`**:
`c(3)² / ⟨h, h⟩ = (8!/π⁹) · 3^{17/2} · L(ΔE₆ ⊗ χ₋₃, 9) / ⟨ΔE₆, ΔE₆⟩`. -/
def KohnenZagierMinusThree : Prop :=
  hTen.coeff 3 ^ 2 / (plusPet hTen : ℂ) =
    (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 * (((3 : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
      ModularForm.L eighteen_pos twistF3 9 / (petOne deltaE6 : ℂ)

theorem rpow_seventeen_half_mul_r3 :
    (((3 : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) * r3 = 3 ^ 9 := by
  have h : (3 : ℝ) ^ ((17 : ℝ) / 2) * Real.sqrt 3 = 3 ^ 9 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num),
      show (17 : ℝ) / 2 + 1 / 2 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) h
  push_cast at hC
  exact hC

/-- **`KohnenZagierMinusThree`, unconditionally.** -/
theorem kohnenZagierMinusThree : KohnenZagierMinusThree := by
  have h3 : (3 : ℤ) ≤ 4 * 1 - 1 ^ 2 := by norm_num
  have h7 := integral_fdo_uWN_adjM3
  obtain ⟨β, hβcomp, hβeq⟩ := pjPlusN_eq_smul 1 1 h3
  have hadj := kdM3.lift_adjoint (lam := 9) hTen (k := ((2 * 8 + 2 : ℕ) : ℤ)) (by norm_num) deltaE6
  have hu : ∀ τ : ℍ, uWN kdM3.adjPair 1 1 h3 τ = (β / 2) *
      ((hTen.hMu0 τ * conj (kdM3.adjMu 9 0 deltaE6 τ) +
        hTen.hMu1 τ * conj (kdM3.adjMu 9 1 deltaE6 τ)) *
        ((τ.im ^ (((9 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    intro τ
    obtain ⟨e0, e1⟩ := hβcomp τ
    have a0 : kdM3.adjPair.Y0 τ = kdM3.adjMu 9 0 deltaE6 τ := rfl
    have a1 : kdM3.adjPair.Y1 τ = kdM3.adjMu 9 1 deltaE6 τ := rfl
    unfold uWN
    rw [e0, e1, a0, a1, wv_eq τ.im_pos, show ((9 : ℕ) : ℝ) + 1 / 2 = (19 : ℝ) / 2 by norm_num]
    push_cast
    ring
  rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet (fun τ _ ↦ hu τ),
    integral_const_mul, ← hadj] at h7
  have hl : ∀ z : ℍ, kdM3.shkLift hTen z * (conj (deltaE6 z) * ((z.im ^ (2 * 9) : ℝ) : ℂ)) =
      (1024 * r3) * ((Complex.normSq (deltaE6 z) * z.im ^ (((2 * 8 + 2 : ℕ) : ℤ)) : ℝ) : ℂ) := by
    intro z
    have hz : z.im ^ (((2 * 8 + 2 : ℕ) : ℤ)) = z.im ^ (2 * 9) := by rw [zpow_natCast]
    rw [shkLiftM3_hTen_eq, hz]
    push_cast
    rw [← Complex.mul_conj]
    ring
  simp only [hl] at h7
  rw [integral_const_mul, integral_complex_ofReal, conj_bAdj3] at h7
  change (β / 2) * (1024 * r3 * ((petOne deltaE6 : ℝ) : ℂ)) = bAdj3 * (kappaN 3 : ℂ) at h7
  -- `β * ⟨h, h⟩ = 2 · 2⁻¹⁹ · κ₃`
  have h4 : (4 : ℝ) ^ (-((19 : ℝ) / 2)) = (2 ^ 19 : ℝ)⁻¹ := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * -((19 : ℝ) / 2) = -((19 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
  rw [show (4 * 1 - 1 ^ 2 : ℤ) = 3 by norm_num, hTen_coeff_three, map_one, mul_one,
    show ((3 : ℤ) : ℝ) = 3 by norm_num, h4] at hβeq
  push_cast at hβeq
  have hkap : (kappaN 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kappaN_pos (by norm_num)).ne'
  have hmul : (β * (plusPet hTen : ℂ)) * (512 * r3 * (petOne deltaE6 : ℂ)) =
      bAdj3 * (kappaN 3 : ℂ) * (plusPet hTen : ℂ) := by
    linear_combination (plusPet hTen : ℂ) * h7
  rw [hβeq] at hmul
  have key : (2 ^ 9 : ℂ)⁻¹ * r3 * (petOne deltaE6 : ℂ) = bAdj3 * (plusPet hTen : ℂ) := by
    apply mul_left_cancel₀ hkap
    linear_combination hmul
  have hPh : (plusPet hTen : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr plusPet_hTen_pos.ne'
  have hPf : (petOne deltaE6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr petOne_deltaE6_pos.ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold KohnenZagierMinusThree
  rw [hTen_coeff_three, one_pow, div_eq_div_iff hPh hPf, one_mul]
  unfold bAdj3 at key
  have h3pow := rpow_seventeen_half_mul_r3
  apply mul_right_cancel₀ r3_ne_zero
  calc (petOne deltaE6 : ℂ) * r3
      = 2 ^ 9 * ((2 ^ 9 : ℂ)⁻¹ * r3 * (petOne deltaE6 : ℂ)) := by ring
    _ = 2 ^ 9 * (((3 / 2 : ℂ) ^ 9 * ((8 : ℕ).factorial : ℂ) / (π : ℂ) ^ 9 *
          ModularForm.L eighteen_pos twistF3 9) * (plusPet hTen : ℂ)) := by rw [key]
    _ = ((Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 * 3 ^ 9 *
          ModularForm.L eighteen_pos twistF3 9) * (plusPet hTen : ℂ) := by
        rw [div_pow]; field_simp
    _ = ((Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 * ((((3 : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) * r3) *
          ModularForm.L eighteen_pos twistF3 9) * (plusPet hTen : ℂ) := by rw [h3pow]
    _ = (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 * (((3 : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
          ModularForm.L eighteen_pos twistF3 9 * (plusPet hTen : ℂ) * r3 := by ring

/-- **`L(ΔE₆ ⊗ χ₋₃, 9)` is a positive real number**, deduced directly from
`kohnenZagierMinusThree` and `c(3) = 1 ≠ 0`. -/
theorem L_deltaE6_chiNeg3_nine_pos :
    0 < (ModularForm.L eighteen_pos twistF3 9).re ∧
      (ModularForm.L eighteen_pos twistF3 9).im = 0 := by
  refine ⟨?_, L_deltaE6_chiNeg3_nine_im_eq_zero⟩
  have hkz := kohnenZagierMinusThree
  unfold KohnenZagierMinusThree at hkz
  rw [hTen_coeff_three, one_pow] at hkz
  have hL : ModularForm.L eighteen_pos twistF3 9 =
      ((ModularForm.L eighteen_pos twistF3 9).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using L_deltaE6_chiNeg3_nine_im_eq_zero
  rw [hL] at hkz
  have hre : (1 : ℝ) / plusPet hTen =
      ((Nat.factorial 8 : ℝ) / π ^ 9 * (3 : ℝ) ^ ((17 : ℝ) / 2) / petOne deltaE6) *
        (ModularForm.L eighteen_pos twistF3 9).re := by
    have h1 := congrArg Complex.re hkz
    have hC1 : (1 : ℂ) / (plusPet hTen : ℂ) = (((1 : ℝ) / plusPet hTen : ℝ) : ℂ) := by
      push_cast; rfl
    have hC2 : (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 * (((3 : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
        ((ModularForm.L eighteen_pos twistF3 9).re : ℂ) / (petOne deltaE6 : ℂ) =
        ((((Nat.factorial 8 : ℝ) / π ^ 9 * (3 : ℝ) ^ ((17 : ℝ) / 2) / petOne deltaE6) *
          (ModularForm.L eighteen_pos twistF3 9).re : ℝ) : ℂ) := by
      push_cast; ring
    rw [hC1, hC2, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact h1
  have hpos1 : 0 < (1 : ℝ) / plusPet hTen := div_pos one_pos plusPet_hTen_pos
  have hpos2 : 0 < (Nat.factorial 8 : ℝ) / π ^ 9 * (3 : ℝ) ^ ((17 : ℝ) / 2) / petOne deltaE6 := by
    have h8 : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_pos 8
    have hpi : 0 < π ^ 9 := pow_pos Real.pi_pos 9
    have h3 : 0 < (3 : ℝ) ^ ((17 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    exact div_pos (mul_pos (div_pos h8 hpi) h3) petOne_deltaE6_pos
  nlinarith

/-- **`L(ΔE₆ ⊗ χ₋₃, 9) ≠ 0`.** -/
theorem L_deltaE6_chiNeg3_nine_ne_zero :
    ModularForm.L eighteen_pos twistF3 9 ≠ 0 := fun h ↦ by
  have := L_deltaE6_chiNeg3_nine_pos.1
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

end TauTrack.ShimuraKohnen.MinusThree
