/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.KolyvaginDeep.Bridge37a
import TauTrack.KolyvaginDeep.SplitNeg67
import TauTrack.HeegnerDenom.SystemOneDeep
import TauTrack.HeegnerDenom.HeegnerValues

/-!
# Exact CM evaluation `(x(τ₁), y(τ₁)) = (6, −15)` and depth-`n` Heegner system for `37a1` over `ℚ(√−67)`

Evaluates the holomorphic modular parametrization `bridge37a : ModularBridge 37 E37aQ` at the
level-37 Heegner point `τ₁ = (−9 + √−67)/74 ∈ ℍ` of discriminant `−67`, using only the already-proved
modular-form identities in `Heegner/Level37Identities.lean` (`r1`, `i1`, `i2`, `i3`, `curve`), and
assembles the unconditional arbitrary-depth Heegner point system `ringClassHeegnerPointsDeep37a`
for `37a1 = [0, 0, 1, -1, 0]` over `Kneg67 = ℚ(√−67)` at `p = 3`.

## Main results
* `XY_tau67`, `xy37Ext_tau67`: `x37Ext tau67 = 6` and `y37Ext tau67 = -15`.
* `yK37a : (E37aQ⁄Kneg67).toAffine.Point`: the explicit Heegner point `(6, −15) = 3 • (1, −1)`.
* `heegnerBaseOne37a : HeegnerBaseOne bridge37a fricke37a Kneg67 finrank_Kneg67`.
* `hecke37a`: the Eichler–Shimura Hecke relation on `bridge37a.pointC` at every prime `ℓ ≠ 37`.
* `ringClassHeegnerPointsDeep37a`: unconditional `RingClassHeegnerPointsDeep` for `37a1` over
  `Kneg67 = ℚ(√−67)` with Fricke sign `ε = +1` and base point `yK37a = (6, −15)`.
-/

open UpperHalfPlane hiding I periodPair
open Complex Real Set Filter Topology Matrix ModularForm WeierstrassCurve
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup NumberField IsDedekindDomain
open TauCeti TauCeti.ModularForm HeckeRing.GL2 FixedDetMatrices
open TauCeti.WorkedExamples (curve37a1)
open TauTrack TauTrack.S52 TauTrack.BSDLadder TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.Newform37 TauTrack.BSDLadder.EichlerShimura37
open TauTrack.Heegner.Level37 TauTrack.Heegner.Level11
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Congruence
open TauTrack.HeegnerBridge.Instances hiding phiF
open TauTrack.HeegnerDenom TauTrack.PeriodBridge TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped MatrixGroups PeriodPair NumberField AdicCompletionExtension

noncomputable section

namespace TauTrack.KolyvaginDeep

/-! ### Section 1: Exact algebraic evaluation at `τ₁ = (−9 + √−67)/74` -/

/-- `τ₀ = (1 + √−67)/2 ∈ ℍ`. -/
def tau0_67 : ℍ :=
  ⟨(1 + s67) / 2, by
    have hpos : (0 : ℝ) < Real.sqrt 67 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, s67_im, zero_add]
    linarith⟩

theorem coe_tau0_67 : (tau0_67 : ℂ) = (1 + s67) / 2 := rfl

theorem tau0_67_im : tau0_67.im = Real.sqrt 67 / 2 := by
  rw [← UpperHalfPlane.coe_im, coe_tau0_67]
  simp [s67_im]

/-- The level-37 Heegner point `τ₁ = (−9 + √−67)/74 ∈ ℍ` of discriminant `−67`. -/
def tau67 : ℍ :=
  ⟨(-9 + s67) / 74, by
    have hpos : (0 : ℝ) < Real.sqrt 67 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.neg_im, Complex.im_ofNat, neg_zero,
      s67_im, zero_add]
    linarith⟩

theorem coe_tau67 : (tau67 : ℂ) = (-9 + s67) / 74 := rfl

/-- `γ₆₇ = [[0, −1], [1, 4]] ∈ SL₂(ℤ)` maps `τ₀ ↦ τ₁`. -/
def gamma67 : SL(2, ℤ) := ⟨!![0, -1; 1, 4], by norm_num [Matrix.det_fin_two_of]⟩

/-- `T⁻⁵ = [[1, −5], [0, 1]] ∈ SL₂(ℤ)` maps `τ₀ ↦ 37 τ₁`. -/
def tMinusFive : SL(2, ℤ) := ⟨!![1, -5; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

private theorem nine_add_s67_ne_zero : (9 + s67) / 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [s67_re] at hre

private theorem denom_gamma67 : denom gamma67 tau0_67 = (9 + s67) / 2 := by
  rw [ModularGroup.denom_apply, coe_tau0_67]
  simp [gamma67]
  ring

private theorem denom_tMinusFive : denom tMinusFive tau0_67 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusFive]

private theorem gamma67_smul : gamma67 • tau0_67 = tau67 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau0_67, coe_tau67]
  simp only [gamma67, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  have hden : 1 * ((1 + s67) / 2) + 4 ≠ 0 := by
    convert nine_add_s67_ne_zero using 1; ring
  rw [div_eq_div_iff hden (by norm_num)]
  linear_combination -(1 / 2 : ℂ) * s67_sq

private theorem scale_smul67 : scaleGL 37 • tau67 = tMinusFive • tau0_67 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau0_67, coe_tau67]
  simp only [tMinusFive, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

private theorem etaSqExp_gamma67 : etaSqExp gamma67 = etaSqExp tMinusFive + 6 := by
  decide

/-- **`η(τ₁)² = −((9 + √−67)/2) · η(37 τ₁)²`**, of norm `37`. -/
theorem etaSq_tau67 : etaSq tau67 = -((9 + s67) / 2) * etaSq (scaleGL 37 • tau67) := by
  rw [scale_smul67, ← gamma67_smul, etaSq_smul, etaSq_smul, etaSqExp_gamma67,
    AddChar.map_add_eq_mul, stdAddChar_six, denom_gamma67, denom_tMinusFive]
  ring

/-- **`E₄(τ₁) = ((9 + √−67)/2)⁴ · E₄(37 τ₁)`**. -/
theorem E₄_tau67 : E₄ tau67 = ((9 + s67) / 2) ^ 4 * E₄ (scaleGL 37 • tau67) := by
  rw [scale_smul67, ← gamma67_smul, E₄_smul, E₄_smul, denom_gamma67, denom_tMinusFive]
  ring

/-- **`σ(τ₁) = −9`**: `t(τ₁) + 37/t(τ₁) = −(9 + √−67)/2 − (9 − √−67)/2 = −9`. -/
theorem sig37_tau67 : sig37 tau67 = -9 := by
  have h1 : eta1F tau67 ≠ 0 := etaForm_ne_zero 1 11 rfl _
  rw [eta1F_apply, etaSq_tau67] at h1
  rw [sig37, eta0F_apply, eta1F_apply, eta2F_apply, etaSq_tau67, div_eq_iff h1]
  linear_combination (1 / 4 : ℂ) * etaSq (scaleGL 37 • tau67) ^ 12 * s67_sq

/-- `E₄((1 + √−67)/2) ≠ 0`: no `SL₂(ℤ)`-translate of `ρ` has imaginary part `√67 / 2`. -/
theorem E₄_tau0_67_ne_zero : E₄ tau0_67 ≠ 0 := by
  intro h
  obtain ⟨c, d, -, hcd⟩ := (exists_E₄_zero_im_iff tau0_67.im).mp ⟨_, h, rfl⟩
  rw [tau0_67_im] at hcd
  have h67 : Real.sqrt 67 ^ 2 = 67 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set n : ℝ := (c : ℝ) ^ 2 - c * d + d ^ 2 with hn
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hcd
    have : 0 < Real.sqrt 67 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have h1 : Real.sqrt 67 * n = Real.sqrt 3 := by
    field_simp at hcd
    linarith
  have h2 : 67 * n ^ 2 = 3 := by
    have := congrArg (· ^ 2) h1
    simp only [mul_pow, h67, h3] at this
    linarith
  have h4 : (67 : ℤ) * (c ^ 2 - c * d + d ^ 2) ^ 2 = 3 := by
    rw [hn] at h2
    exact_mod_cast h2
  generalize (c ^ 2 - c * d + d ^ 2) ^ 2 = k at h4
  omega

/-- `T₄(τ₁) = ((49 + 63√−67)/2) · E₄(τ₀) ≠ 0`. -/
theorem t4F_tau67_ne_zero : t4F tau67 ≠ 0 := by
  have h : t4F tau67 = ((49 + 63 * s67) / 2) * E₄ tau0_67 := by
    rw [t4F_apply, E₄_tau67, scale_smul67, E₄_smul, denom_tMinusFive]
    linear_combination ((s67 ^ 2 + 36 * s67 + 419) / 16) * E₄ tau0_67 * s67_sq
  rw [h]
  refine mul_ne_zero ?_ E₄_tau0_67_ne_zero
  intro h0
  have := congrArg Complex.im h0
  simp [s67_im] at this

/-- **`φ(τ₁) ≠ 0`**: if `φ(τ₁) = 0`, then `S11f(τ₁) = 4304 T₄(τ₁)² ≠ 0` and `x` would tend
to `−S10f/S11f = 676/269`, where `cC(676/269, −9) ≠ 0`. -/
theorem phiF_tau67_ne_zero : phiF tau67 ≠ 0 := by
  intro h0
  have hT := t4F_tau67_ne_zero
  have h11 : S11f tau67 = 4304 * t4F tau67 ^ 2 := by
    rw [S11f, sig37_tau67, h0]
    unfold s11
    ring
  have h10 : S10f tau67 = -10816 * t4F tau67 ^ 2 := by
    rw [S10f, sig37_tau67, h0]
    unfold s10
    ring
  have hne : S11f tau67 ≠ 0 := by
    rw [h11]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hT)
  have h := cC_limit hne
  rw [h10, h11, sig37_tau67,
    show -(-10816 * t4F tau67 ^ 2) / (4304 * t4F tau67 ^ 2) = 676 / 269 by field_simp; ring] at h
  norm_num [cC] at h

/-- **Exact algebraic elimination at `D = −67`**: from the weight-20, -16, -12, -16 identities of
`Level37Identities.lean` together with `a = −((9 + s)/2) b`, `A = ((9 + s)/2)⁴ B`, `s² = −67`,
we deduce `g/φ² = 6` and `h/φ⁴ − 1/2 = −15`. Notably `i3` factors as `(x − 6)(β² + 3) = 0`,
reducing the alternative branch `x² − 19x + 40 = 0` directly to four linear remainders. -/
theorem heegner_algebra37_neg67 {s φ g h pb A B a b e0 e1 e2 : ℂ} (hs : s ^ 2 = -67) (hφ : φ ≠ 0)
    (hb : b ≠ 0) (he0 : e0 = b ^ 12) (he1 : e1 = a * b ^ 11) (he2 : e2 = a ^ 2 * b ^ 10)
    (ha : a = -((9 + s) / 2) * b) (hA : A = ((9 + s) / 2) ^ 4 * B)
    (hr : 74 * (e0 * φ ^ 4) + e1 * (10 * (g * φ ^ 2) + 2 * h - 13 * φ ^ 4) +
      2 * (e2 * φ ^ 4) = 0)
    (hi1 : (A + 1369 * B) * (16 * (g ^ 2 * φ ^ 2) + 4 * (g * h) - 14 * (g * φ ^ 4) -
      28 * (h * φ ^ 2) - 14 * φ ^ 6) = 2500 * (g ^ 3 * φ ^ 2) + 1370 * (g ^ 2 * h) -
      1205 * (g ^ 2 * φ ^ 4) - 3560 * (g * h * φ ^ 2) - 1550 * (g * φ ^ 6) + 570 * (h * φ ^ 4) +
      285 * φ ^ 8)
    (hi2 : (A - 1369 * B) * (g ^ 2 * φ ^ 2 - φ ^ 6) + pb * φ * (342 * g ^ 3 -
      258 * (g ^ 2 * φ ^ 2) + 60 * (g * h) - 204 * (g * φ ^ 4) - 78 * (h * φ ^ 2) +
      129 * φ ^ 6) = 0)
    (hi3 : pb ^ 2 * (12 * (g * φ ^ 2) + 2 * h - 43 * φ ^ 4) =
      φ ^ 2 * (4 * (g * φ ^ 2) + 2 * h + 5 * φ ^ 4))
    (hc : 4 * h ^ 2 = φ ^ 2 * (4 * g ^ 3 - 4 * g * φ ^ 4 + φ ^ 6)) :
    g / φ ^ 2 = 6 ∧ h / φ ^ 4 - 1 / 2 = -15 := by
  obtain ⟨x, rfl⟩ : ∃ x, g = x * φ ^ 2 := ⟨g / φ ^ 2, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, h = (2 * y + 1) / 2 * φ ^ 4 :=
    ⟨h / φ ^ 4 - 1 / 2, by field_simp; ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, pb = β * φ := ⟨pb / φ, by field_simp⟩
  obtain ⟨e, rfl⟩ : ∃ e, B = e * φ ^ 2 := ⟨B / φ ^ 2, by field_simp⟩
  subst he0 he1 he2 ha hA
  have cancel : ∀ (k : ℕ) (P : ℂ), φ ^ k * P = 0 → P = 0 :=
    fun k P h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hφ)
  -- `σ = −9` gives `y = 15 − 5x`
  have hy : y + 5 * x - 15 = 0 := by
    have h4 : φ ^ 4 * (b ^ 12 * (y + 5 * x - 15)) = 0 := by
      linear_combination (s - 9) / 148 * hr +
        b ^ 12 * φ ^ 4 * (-s + 10 * x + 2 * y - 21) / 296 * hs
    exact (mul_eq_zero.mp (cancel 4 _ h4)).resolve_left (pow_ne_zero 12 hb)
  obtain rfl : y = 15 - 5 * x := by linear_combination hy
  -- Curve equation at `y = 15 − 5x`: `(x − 6)(x² − 19x + 40) = 0`
  have hE : (x - 6) * (x ^ 2 - 19 * x + 40) = 0 := cancel 8 _ (by linear_combination -hc / 4)
  -- `i3` factors directly as `(x − 6)(β² + 3) = 0`!
  have h3 : (x - 6) * (β ^ 2 + 3) = 0 := by
    have h6 : φ ^ 6 * ((x - 6) * (β ^ 2 + 3)) = 0 := by linear_combination hi3 / 2
    exact cancel 6 _ h6
  -- `i1`: `(49 + 63 s) e (−x² + 47x − 112) = 15 (−145x³ + 1261x² − 1986x + 304)`
  have h1 : (49 + 63 * s) * e * (-x ^ 2 + 47 * x - 112) =
      15 * (-145 * x ^ 3 + 1261 * x ^ 2 - 1986 * x + 304) := by
    have h8 : φ ^ 8 * ((49 + 63 * s) * e * (-x ^ 2 + 47 * x - 112) -
        15 * (-145 * x ^ 3 + 1261 * x ^ 2 - 1986 * x + 304)) = 0 := by
      linear_combination hi1 / 2 +
        e * φ ^ 8 * (s ^ 2 + 36 * s + 419) * (x ^ 2 - 47 * x + 112) / 8 * hs
    linear_combination cancel 8 _ h8
  -- `i2`: `(−5427 + 63 s) e (x² − 1) = 36 β (−19x³ + 31x² − 62x + 60)`
  have h2 : (-5427 + 63 * s) * e * (x ^ 2 - 1) =
      36 * β * (-19 * x ^ 3 + 31 * x ^ 2 - 62 * x + 60) := by
    have h8 : φ ^ 8 * ((-5427 + 63 * s) * e * (x ^ 2 - 1) -
        36 * β * (-19 * x ^ 3 + 31 * x ^ 2 - 62 * x + 60)) = 0 := by
      linear_combination 2 * hi2 -
        e * φ ^ 8 * (x - 1) * (x + 1) * (s ^ 2 + 36 * s + 419) / 8 * hs
    linear_combination cancel 8 _ h8
  have hx : x = 6 := by
    by_contra hx6
    have hx6' : x - 6 ≠ 0 := sub_ne_zero.mpr hx6
    have hQ : x ^ 2 - 19 * x + 40 = 0 := (mul_eq_zero.mp hE).resolve_left hx6'
    have hβ : β ^ 2 + 3 = 0 := (mul_eq_zero.mp h3).resolve_left hx6'
    -- Eliminate `e` and `β` using `5427 (49 + 63 s)² + 49 (−5427 + 63 s)² = 21734244 (s² + 67)`
    have hPsi : 5025 * (x ^ 2 - 1) ^ 2 * (-145 * x ^ 3 + 1261 * x ^ 2 - 1986 * x + 304) ^ 2 -
        784 * (-x ^ 2 + 47 * x - 112) ^ 2 * (-19 * x ^ 3 + 31 * x ^ 2 - 62 * x + 60) ^ 2 = 0 := by
      have h243 : (243 : ℂ) *
          (5025 * (x ^ 2 - 1) ^ 2 * (-145 * x ^ 3 + 1261 * x ^ 2 - 1986 * x + 304) ^ 2 -
          784 * (-x ^ 2 + 47 * x - 112) ^ 2 * (-19 * x ^ 3 + 31 * x ^ 2 - 62 * x + 60) ^ 2) = 0 := by
        linear_combination
          -5427 * (x ^ 2 - 1) ^ 2 * ((49 + 63 * s) * e * (-x ^ 2 + 47 * x - 112) +
            15 * (-145 * x ^ 3 + 1261 * x ^ 2 - 1986 * x + 304)) * h1 -
          49 * (-x ^ 2 + 47 * x - 112) ^ 2 * ((-5427 + 63 * s) * e * (x ^ 2 - 1) +
            36 * β * (-19 * x ^ 3 + 31 * x ^ 2 - 62 * x + 60)) * h2 -
          63504 * (-x ^ 2 + 47 * x - 112) ^ 2 * (-19 * x ^ 3 + 31 * x ^ 2 - 62 * x + 60) ^ 2 * hβ +
          21734244 * e ^ 2 * (-x ^ 2 + 47 * x - 112) ^ 2 * (x ^ 2 - 1) ^ 2 * hs
      exact (mul_eq_zero.mp h243).resolve_left (by norm_num)
    -- Reduce each factor modulo `x² − 19x + 40 = 0`
    have hL1 : -x ^ 2 + 47 * x - 112 = 28 * x - 72 := by linear_combination -hQ
    have hr1 : -145 * x ^ 3 + 1261 * x ^ 2 - 1986 * x + 304 = 60064 - 24572 * x := by
      linear_combination (-145 * x - 1494) * hQ
    have hL2 : x ^ 2 - 1 = 19 * x - 41 := by linear_combination hQ
    have hr2 : -19 * x ^ 3 + 31 * x ^ 2 - 62 * x + 60 = 13260 - 5572 * x := by
      linear_combination (-19 * x - 330) * hQ
    have hPsi_red : 5025 * (19 * x - 41) ^ 2 * (60064 - 24572 * x) ^ 2 -
        784 * (28 * x - 72) ^ 2 * (13260 - 5572 * x) ^ 2 = 0 := by
      rw [← hL1, ← hr1, ← hL2, ← hr2]; exact hPsi
    have hlin : 3165245653673651200 * x - 7632282576607027200 = 0 := by
      linear_combination hPsi_red -
        (1076194452426896 * x ^ 2 + 10555064314968656 * x + 191551054149494400) * hQ
    have hx_val : x = 217776507048 / 90315857083 := by
      linear_combination hlin / 3165245653673651200
    rw [hx_val] at hQ
    norm_num at hQ
  subst hx
  refine ⟨by field_simp, ?_⟩
  field_simp
  ring

/-- **Exact Heegner value at `D = −67`**: `X37(τ₁) = 6` and `Y37(τ₁) = −15`. -/
theorem XY_tau67 : X37 tau67 = 6 ∧ Y37 tau67 = -15 :=
  heegner_algebra37_neg67 s67_sq phiF_tau67_ne_zero (etaSq_scale_ne_zero tau67)
    (eta0F_apply tau67) (eta1F_apply tau67) (eta2F_apply tau67) etaSq_tau67 E₄_tau67
    (r1_apply tau67) (i1_apply tau67) (i2_apply tau67) (i3_apply tau67) (curve_apply tau67)

theorem xy37Ext_tau67 : x37Ext tau67 = 6 ∧ y37Ext tau67 = -15 :=
  ⟨(x37Ext_of_ne_zero phiF_tau67_ne_zero).trans XY_tau67.1,
   (y37Ext_of_ne_zero phiF_tau67_ne_zero).trans XY_tau67.2⟩

/-! ### Section 2: `HeegnerBaseOne` for `37a1` over `Kneg67 = ℚ(√−67)` -/

theorem nonsingular_yK37a : (E37aQ⁄Kneg67).toAffine.Nonsingular (6 : Kneg67) (-15 : Kneg67) := by
  refine ⟨?_, Or.inr ?_⟩
  · rw [Affine.equation_iff]
    simp only [E37aQ, TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    norm_num
  · rw [Affine.evalEval_polynomialY]
    simp only [E37aQ, TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    norm_num

/-- **The explicit base Heegner point `y_K = (6, −15) ∈ E37aQ(Kneg67)`** of discriminant `−67`. -/
def yK37a : (E37aQ⁄Kneg67).toAffine.Point := .some 6 (-15) nonsingular_yK37a

theorem mapPointKToC_yK37a :
    mapPointKToC E37aQ Kneg67 ιKneg67 yK37a = bridge37a.pointC tau67 := by
  rw [yK37a]
  refine mapPointKToC_some_eq_pointC E37aQ bridge37a Kneg67 ιKneg67 ?_ ?_
  · change ιKneg67 (6 : Kneg67) = x37Ext tau67
    rw [xy37Ext_tau67.1, map_ofNat]
  · change ιKneg67 (-15 : Kneg67) = y37Ext tau67
    rw [xy37Ext_tau67.2, map_neg, map_ofNat]

theorem hlat_top_37a :
    ((scaleGL 37 • tau67).periodPair.lattice : Set ℂ) =
      ιKneg67 '' (Set.range (algebraMap (𝓞 Kneg67) Kneg67)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let y : 𝓞 Kneg67 := ((n - 5 * m : ℤ) : 𝓞 Kneg67) + (m : 𝓞 Kneg67) * omegaInt 17
    refine ⟨(y : Kneg67), ⟨y, rfl⟩, ?_⟩
    have hy : (y : Kneg67) = ((n - 5 * m : ℤ) : Kneg67) + (m : Kneg67) * QuadraticAlgebra.omega := by
      change (algebraMap (𝓞 Kneg67) Kneg67) (((n - 5 * m : ℤ) : 𝓞 Kneg67) +
        (m : 𝓞 Kneg67) * omegaInt 17) = _
      simp only [map_add, map_mul, map_intCast]
      rfl
    rw [hy, map_add, map_mul, map_intCast, map_intCast, ιKneg67_omega,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau67]
    simp only [mul_one]
    push_cast; ring
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, rfl⟩ := exists_int_coords_ringOfIntegers (m := 17) squarefree_67 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 5 * b, ?_⟩
    have hy : ((((a : 𝓞 Kneg67) + (b : 𝓞 Kneg67) * omegaInt 17) : 𝓞 Kneg67) : Kneg67) =
        (a : Kneg67) + (b : Kneg67) * QuadraticAlgebra.omega := by
      change (algebraMap (𝓞 Kneg67) Kneg67) ((a : 𝓞 Kneg67) + (b : 𝓞 Kneg67) * omegaInt 17) = _
      simp only [map_add, map_mul, map_intCast]
      rfl
    change _ = ιKneg67 (((((a : 𝓞 Kneg67) + (b : 𝓞 Kneg67) * omegaInt 17) : 𝓞 Kneg67) : Kneg67))
    rw [hy, map_add, map_mul, map_intCast, map_intCast, ιKneg67_omega,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau67]
    simp only [mul_one]
    push_cast; ring

theorem hlat_bot_37a :
    (((Units.mk0 (37 : ℂ) (by norm_num)) • tau67.periodPair).lattice : Set ℂ) =
      ιKneg67 '' (algebraMap (𝓞 Kneg67) Kneg67 '' (heegnerPrime37Neg67.𝔫' : Set (𝓞 Kneg67))) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let y : 𝓞 Kneg67 := (37 : 𝓞 Kneg67) * (n : 𝓞 Kneg67) +
      (m : 𝓞 Kneg67) * (omegaInt 17 - (5 : 𝓞 Kneg67))
    have hy_mem : y ∈ heegnerPrime37Neg67.𝔫' :=
      (mem_heegnerPrime37Neg67_𝔫'_iff y).mpr ⟨n, m, rfl⟩
    refine ⟨(y : Kneg67), ⟨y, hy_mem, rfl⟩, ?_⟩
    have hy : (y : Kneg67) = (37 : Kneg67) * (n : Kneg67) +
        (m : Kneg67) * (QuadraticAlgebra.omega - (5 : Kneg67)) := by
      change (algebraMap (𝓞 Kneg67) Kneg67) ((37 : 𝓞 Kneg67) * (n : 𝓞 Kneg67) +
        (m : 𝓞 Kneg67) * (omegaInt 17 - (5 : 𝓞 Kneg67))) = _
      simp only [map_add, map_sub, map_mul, map_ofNat, map_intCast]
      rfl
    rw [hy, map_add, map_mul, map_mul, map_sub, map_intCast, map_intCast, map_ofNat, map_ofNat,
      ιKneg67_omega]
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau67]
    ring
  · rintro ⟨_, ⟨y, hy_mem, rfl⟩, rfl⟩
    obtain ⟨a, b, rfl⟩ := (mem_heegnerPrime37Neg67_𝔫'_iff y).mp hy_mem
    refine PeriodPair.mem_lattice.mpr ⟨b, a, ?_⟩
    have hy : ((((37 : 𝓞 Kneg67) * (a : 𝓞 Kneg67) +
        (b : 𝓞 Kneg67) * (omegaInt 17 - (5 : 𝓞 Kneg67))) : 𝓞 Kneg67) : Kneg67) =
        (37 : Kneg67) * (a : Kneg67) + (b : Kneg67) * (QuadraticAlgebra.omega - (5 : Kneg67)) := by
      change (algebraMap (𝓞 Kneg67) Kneg67) ((37 : 𝓞 Kneg67) * (a : 𝓞 Kneg67) +
        (b : 𝓞 Kneg67) * (omegaInt 17 - (5 : 𝓞 Kneg67))) = _
      simp only [map_add, map_sub, map_mul, map_ofNat, map_intCast]
      rfl
    change _ = ιKneg67 (((((37 : 𝓞 Kneg67) * (a : 𝓞 Kneg67) +
      (b : 𝓞 Kneg67) * (omegaInt 17 - (5 : 𝓞 Kneg67))) : 𝓞 Kneg67) : Kneg67))
    rw [hy, map_add, map_mul, map_mul, map_sub, map_intCast, map_intCast, map_ofNat, map_ofNat,
      ιKneg67_omega]
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_tau67]
    ring

theorem hconj_tau67 :
    conjPointC E37aQ (bridge37a.pointC tau67) =
      (1 : ℤ) • bridge37a.pointC tau67 + ratPointC E37aQ fricke37a.T₀ := by
  have hT0 : ratPointC E37aQ fricke37a.T₀ = 0 := rfl
  rw [one_zsmul, hT0, add_zero, ModularBridge.pointC, conjPointC_some]
  congr 1
  · change starRingEnd ℂ (x37Ext tau67) = x37Ext tau67
    rw [xy37Ext_tau67.1]; exact map_ofNat _ _
  · change starRingEnd ℂ (y37Ext tau67) = y37Ext tau67
    rw [xy37Ext_tau67.2, map_neg, map_ofNat]

/-- **Class-number-one Heegner base datum for `37a1` over `Kneg67 = ℚ(√−67)`** with explicit
base point `yK37a = (6, −15)`. -/
def heegnerBaseOne37a : HeegnerBaseOne bridge37a fricke37a Kneg67 finrank_Kneg67 where
  hdiscr := hdiscr_Kneg67
  hCl := hCl_Kneg67
  H := heegnerPrime37Neg67
  hmul := heegnerPrime37Neg67_mul
  hne := heegnerPrime37Neg67_ne
  ιK := ιKneg67
  τ₁ := tau67
  yK := yK37a
  hyK_C := mapPointKToC_yK37a
  hlat_top := hlat_top_37a
  hlat_bot := hlat_bot_37a
  hconj_τ₁ := hconj_tau67

/-! ### Section 3: Good reduction away from `37`, Hecke relation, and `RingClassHeegnerPointsDeep` -/

/-- The base bad-prime set `{37}` of `E37aQ = 37a1`. -/
def badPrimes37aBase : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 37}

theorem finite_badPrimes37aBase : badPrimes37aBase.Finite := by
  have hsub : badPrimes37aBase =
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹' {37} :=
    rfl
  rw [hsub]
  refine Set.Finite.preimage ?_ (Set.finite_singleton 37)
  exact (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn

theorem Δ_curve37a1 : curve37a1.Δ = 37 := by
  decide

theorem hasGoodReductionAt_E37aQ_of_not_mem_base (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes37aBase) : HasGoodReductionAt E37aQ v := by
  let kv := v.adicCompletion ℚ
  let O := (ValuativeRel.valuation kv).integer
  let W_O : WeierstrassCurve O := curve37a1.map (Int.castRingHom O)
  let _ : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  have hbase : W_O.baseChange kv = ratAdicBaseChange E37aQ v := by
    simp only [W_O, E37aQ, TauTrack.S51.E37Q, ratAdicBaseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_map]
    exact congrArg curve37a1.map (RingHom.ext_int _ _)
  have hint : IsIntegral O (ratAdicBaseChange E37aQ v) := ⟨W_O, hbase.symm⟩
  refine ⟨hint, ?_⟩
  rw [integralModel_eq_of_baseChange_eq hbase, isElliptic_iff, map_Δ, eq_intCast]
  set e := v.integerEquivAdicCompletionIntegers (K := ℚ)
  rw [show (curve37a1.Δ : O) =
      e.symm (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) (curve37a1.Δ : 𝓞 ℚ)) by
    rw [map_intCast, map_intCast]]
  apply RingHom.isUnit_map e.symm.toRingHom
  rw [HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff]
  intro hmem
  have hv_eq : v = Szpiro.Places.place (Rat.HeightOneSpectrum.primesEquiv v) :=
    (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v).symm
  rw [hv_eq, LocalTorsion.intCast_mem_place_iff, Δ_curve37a1] at hmem
  have hq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    (Rat.HeightOneSpectrum.primesEquiv v).2
  have hnat : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ 37 := Int.ofNat_dvd.mp hmem
  exact hv ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 37)).mp hnat)

open scoped Classical in
/-- **Eichler–Shimura Hecke relation on `bridge37a.pointC`** at every good rational place `v ∤ 37`. -/
theorem hecke37a (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ badPrimes37aBase) (τ : ℍ) :
    ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
        bridge37a.pointC
          (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
      frobeniusTraceAt E37aQ v (hasGoodReductionAt_E37aQ_of_not_mem_base v hv) •
        bridge37a.pointC τ := by
  set ℓ : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hℓ : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓ37 : ℓ ≠ 37 := fun h ↦ hv h
  have hndvd : ¬ ℓ ∣ 37 := fun hd ↦ hℓ37 ((Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp hd)
  have hT : heckeTCuspNat (N := 37) 2 ℓ (Manin.LevelN.res periodBridge37a.f) =
      ((frobeniusTraceAt E37aQ v (hasGoodReductionAt_E37aQ_of_not_mem_base v hv) : ℂ)) •
        Manin.LevelN.res periodBridge37a.f := by
    have htr : ((frobeniusTraceAt E37aQ v (hasGoodReductionAt_E37aQ_of_not_mem_base v hv) : ℂ)) =
        (qExpansion 1 cusp37a).coeff ℓ := by
      rw [frobeniusTraceAt_baseChange_eq curve37a1 v (hasGoodReductionAt_E37aQ_of_not_mem_base v hv)]
      simpa [coe_newform37] using traces37 ℓ hℓ37
    rw [htr]
    exact heckeTCuspNat_cusp37a hℓ
  have hparam := PeriodBridge.sum_param_primitiveReps_of_heckeT periodBridge37a hℓ hndvd _ hT τ
  have hpeq : ∀ w : ℍ, periodBridge37a.param w = bridge37a.pointC w := fun w ↦ by
    rw [periodBridge37a.param_eq]
    exact (bridge37a_pointC_eq_expCurve w).symm
  simp_rw [hpeq] at hparam
  exact hparam

/-- The finite set of excluded rational primes for the depth-`n` Heegner system of `37a1`
over `Kneg67 = ℚ(√−67)`. -/
def badPrimes37aDeep : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  baseOneBadPrimes badPrimes37aBase 37 Kneg67 bridge37a

theorem finite_badPrimes37aDeep : badPrimes37aDeep.Finite :=
  finite_baseOneBadPrimes finite_badPrimes37aBase 37 Kneg67 bridge37a

theorem hasGoodReductionAt_E37aQ_of_not_mem_deep (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes37aDeep) : HasGoodReductionAt E37aQ v :=
  hasGoodReductionAt_E37aQ_of_not_mem_base v fun h ↦ hv (Or.inl (Or.inl h))

open scoped Classical in
/-- **Unconditional arbitrary-depth Heegner point system `RingClassHeegnerPointsDeep`** for
`37a1 = [0, 0, 1, -1, 0]` over `Kneg67 = ℚ(√−67)` at any prime `p`, with Fricke sign `ε = +1`
and explicit base point `yK37a = (6, −15)`. -/
def ringClassHeegnerPointsDeep37a
    (σ₀ : Kneg67 →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPointsDeep finrank_Kneg67 hdiscr_Kneg67 σ₀ E37aQ p badPrimes37aDeep
      hasGoodReductionAt_E37aQ_of_not_mem_deep 1 yK37a :=
  ringClassHeegnerPointsDeepOfBase bridge37a fricke37a finrank_Kneg67 heegnerBaseOne37a
    badPrimes37aBase σ₀ hasGoodReductionAt_E37aQ_of_not_mem_base
    (fun q τ ↦ hecke37a q.1.v (fun h ↦ q.2 (Or.inl (Or.inl h))) τ)

end TauTrack.KolyvaginDeep
