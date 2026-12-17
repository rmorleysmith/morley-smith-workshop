/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung3.Line139
import TauTrack.RankLadder.Rung3.Kolyvagin139

/-!
# The Heegner trace of discriminant `−139` on 37b1 is zero: three points on a line

Let `K = ℚ(√−139)` (class number 3) and `𝔫 = (37, (3 + √−139)/2)`. The ideal `𝔫` is principal,
`𝔫 = ((3 + √−139)/2)`, so each Heegner point `τ` of the system `Neg139.heegnerQ`
(`[37, 3, 1]`, `[185, −71, 7]`, `[185, 151, 31]`) is carried to `37τ` by an element of `SL₂(ℤ)`:

  `γ₀ = (−3 −1; 1 0)`, `γ₁ = (34 −7; 5 −1)`, `γ₂ = (−77 −31; 5 2)`, `γᵢ τᵢ = 37 τᵢ` (`γ_smul`),

all with the same automorphy factor `cτᵢ + d = (−3 + √−139)/74` and the same multiplier exponent
`6` of `η²` (`etaSqExp_γ`). Hence the eta unit `t = (η(τ)/η(37τ))²` takes the same value

  `t(τᵢ) = λ = (3 + √−139)/2`, a root of `X² − 3X + 37`,

at the three points (`t37_τ`): the Heegner divisor is the fibre `t⁻¹(λ)` of the degree-3 function
`t`. By `Line139`, the image of that fibre on `37b1 : y² + y = x³ + x² − 23x − 50` lies on the line

  `(5 + √−139) y = 2 (2 − √−139)(x + 3)`  (`line_τ`),

so the `x`-coordinates `xᵢ` of the three points are roots of one cubic `F` over `K` (`Fw_xH`). If
the `xᵢ` are distinct, they are the three roots of `F`, the three points are the three
intersections of the line with the curve, and their sum is `0` by the chord construction of the
group law (`sum_three_eq_zero_of_collinear`, Vieta for `F`). So the Heegner trace vanishes
(`heegnerTrace_eq_zero_of_ne`).

The `xᵢ` are distinct: Shimura reciprocity makes `Gal(H/K)` permute the three Heegner points, so
the elementary symmetric functions of `x₀, x₁, x₂` lie in `K` (`ShimuraReciprocity139`, a named
classical hypothesis); a repeated `xᵢ` would then lie in `K`, but `F` has no root in `K`
(`Fw_ne_zero_of_inK`: the two integral cubics `P, Q` with `D³ F((A + B√−139)/D) = P + √−139 Q`
have no common nontrivial zero modulo 5, and a descent on `D` follows).

The corpus's Shimura reciprocity at Heegner points (`HeegnerBridge.artin_heegnerValue` with
`psi_heegnerValue`, and `HeegnerDenom.DenomBridge.FrickeBezout.point`) does not discharge
`ShimuraReciprocity139`: it reads a Heegner point through the pair `(j(τ), j(37τ))` and needs the
classes of `𝔫` and `𝔫'` in `Pic(O_f)` to differ (the hypothesis `hnd`). At conductor `f = 1` both
classes are trivial, `𝔫 = ((3 + √−139)/2)` and `𝔫' = ((3 − √−139)/2)`, so the Heegner points for
`𝔫` and for `𝔫'` above a class `c` have the same image `(j(c), j(c))`. The function `t` separates
them (`t = λ` at the first and `t = λ̄` at the second), but the corpus's rational expressions for
functions on `X₀(N)` are in `(j, j(N·))`.

* `sum_three_eq_zero_of_collinear`: three nonsingular points with distinct `x` on a line sum to `0`.
* `t37_τ`: **`t(τᵢ) = (3 + √−139)/2`** for `i = 0, 1, 2`.
* `line_τ`, `Fw_xH`: **the three Heegner points of discriminant `−139` lie on one line**.
* `heegnerTrace_eq_zero_of_ne`: the Heegner trace is `0` if the `xᵢ` are distinct.
* `Fw_ne_zero_of_inK`: `F` has no root in `K`.
* `xH_pairwise_ne_of_shimura`, `heegnerTrace_eq_zero_of_shimura`: **the Heegner trace is `0`**,
  given `ShimuraReciprocity139`.
* `kolyvaginRankOne139_of_shimura`: `Kolyvagin139.KolyvaginRankOne139` follows.
* `ord_139_eq_three_of_shimura`, `weakBSD_EQ_of_shimura`: **`ord_{s=1} L(E, s) = rank E(ℚ) = 3`**
  for `E = 37b1 ⊗ χ₋₁₃₉`, given `ShimuraReciprocity139` and `GrossZagier bridge37b`.

Witness: `scripts/numerics/rank_ladder/trace139_line.py` (the points and the line numerically; `P`, `Q`
and the absence of a nonzero common zero modulo 5 exactly).

Sources: G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
University Press (1971), Theorem 5.4 and §6.8; B. Gross, *Heegner points on `X₀(N)`*, Modular Forms
(Durham, 1983), Ellis Horwood (1984), 87–105, §1; B. Gross and D. Zagier, *Heegner points and
derivatives of L-series*, Invent. Math. 84 (1986), §II.1.
-/

open UpperHalfPlane hiding I
open Complex WeierstrassCurve Matrix.SpecialLinearGroup
open scoped MatrixGroups

noncomputable section

namespace TauTrack.RankLadder.Rung3.Trace139

open TauTrack.RankThree TauTrack.RankThree.Neg139 TauTrack.HeegnerDenom TauTrack.Heegner.Level37
  TauTrack.Bridge37b TauTrack.RankLadder.Rung3.Line139 TauTrack.RankLadder.Rung3.Kolyvagin139
open TauTrack.BSDLadder.EichlerShimura37b (E37bQ curve37b1)
open TauCeti.BinaryQuadraticForm
open TauCeti (scaleGL coe_scaleGL_smul)

/-! ## Three points of a Weierstrass curve on one line -/

section Collinear

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

theorem some_congr {x y x' y' : F} (h : W.Nonsingular x y) (h' : W.Nonsingular x' y')
    (hx : x = x') (hy : y = y') : (Affine.Point.some x y h : W.Point) = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

variable [DecidableEq F]

/-- **Three nonsingular points with distinct `x`-coordinates on one line `y = mx + c` sum to `0`**:
the `xᵢ` are the three roots of the cubic `W(x, mx + c)`, so `x₁ + x₂ + x₃ = m² + a₁m − a₂`
(Vieta) and the chord construction gives `P₁ + P₂ = −P₃`. -/
theorem sum_three_eq_zero_of_collinear {x₁ x₂ x₃ y₁ y₂ y₃ m c : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (h₃ : W.Nonsingular x₃ y₃)
    (hy₁ : y₁ = m * x₁ + c) (hy₂ : y₂ = m * x₂ + c) (hy₃ : y₃ = m * x₃ + c)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    (Affine.Point.some x₁ y₁ h₁ : W.Point) + Affine.Point.some x₂ y₂ h₂ +
      Affine.Point.some x₃ y₃ h₃ = 0 := by
  have e₁ := (W.equation_iff x₁ y₁).mp h₁.1
  have e₂ := (W.equation_iff x₂ y₂).mp h₂.1
  have e₃ := (W.equation_iff x₃ y₃).mp h₃.1
  rw [hy₁] at e₁
  rw [hy₂] at e₂
  rw [hy₃] at e₃
  have q12 : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (W.a₂ - m ^ 2 - W.a₁ * m) * (x₁ + x₂) +
      (W.a₄ - 2 * m * c - W.a₁ * c - W.a₃ * m)) = 0 := by
    linear_combination e₂ - e₁
  have q13 : (x₁ - x₃) * (x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2 + (W.a₂ - m ^ 2 - W.a₁ * m) * (x₁ + x₃) +
      (W.a₄ - 2 * m * c - W.a₁ * c - W.a₃ * m)) = 0 := by
    linear_combination e₃ - e₁
  have hQ12 := (mul_eq_zero.mp q12).resolve_left (sub_ne_zero.mpr h12)
  have hQ13 := (mul_eq_zero.mp q13).resolve_left (sub_ne_zero.mpr h13)
  have hsum : (x₂ - x₃) * (x₁ + x₂ + x₃ + (W.a₂ - m ^ 2 - W.a₁ * m)) = 0 := by
    linear_combination hQ12 - hQ13
  have hs := (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr h23)
  have hL : W.slope x₁ x₂ y₁ y₂ = m := by
    rw [W.slope_of_X_ne h12, hy₁, hy₂, div_eq_iff (sub_ne_zero.mpr h12)]
    ring
  have hX : W.addX x₁ x₂ m = x₃ := by
    rw [Affine.addX]
    linear_combination -hs
  have hY : W.negAddY x₁ x₂ y₁ m = y₃ := by
    rw [Affine.negAddY, hX, hy₁, hy₃]
    ring
  have hP : (Affine.Point.some x₁ y₁ h₁ : W.Point) + Affine.Point.some x₂ y₂ h₂ =
      -Affine.Point.some x₃ y₃ h₃ := by
    rw [Affine.Point.add_of_X_ne' h12]
    congr 1
    exact some_congr W _ h₃ (by rw [hL, hX]) (by rw [hL, hY])
  rw [hP, neg_add_cancel]

end Collinear

/-! ## The three Heegner points and the value of `t` -/

/-- `w = √−139 = i√139`. -/
def w139 : ℂ := (Real.sqrt 139 : ℂ) * I

theorem w139_sq : w139 ^ 2 = -139 := by
  rw [w139, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

theorem im_w139 : w139.im = Real.sqrt 139 := by
  simp [w139]

theorem re_w139 : w139.re = 0 := by
  simp [w139]

theorem add_w139_ne_zero (a : ℚ) : (a : ℂ) + w139 ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  rw [add_im, im_w139] at h'
  simp only [ratCast_im, zero_add, zero_im] at h'
  exact absurd h' (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- `λ = (3 + √−139)/2`. -/
def lam : ℂ := (3 + w139) / 2

/-- The Heegner points `τ₀, τ₁, τ₂` of the forms `[37, 3, 1]`, `[185, −71, 7]`, `[185, 151, 31]`. -/
abbrev τH (i : Fin 3) : ℍ := heegnerPoint (heegnerQ i)

theorem coe_τH0 : (τH 0 : ℂ) = (-3 + w139) / 74 := by
  rw [τH, heegnerPoint, coe_root]
  simp [heegnerQ, heegnerForm, w139]
  ring

theorem coe_τH1 : (τH 1 : ℂ) = (71 + w139) / 370 := by
  rw [τH, heegnerPoint, coe_root]
  simp [heegnerQ, heegnerForm, w139]
  ring

theorem coe_τH2 : (τH 2 : ℂ) = (-151 + w139) / 370 := by
  rw [τH, heegnerPoint, coe_root]
  simp [heegnerQ, heegnerForm, w139]
  ring

/-- `γ₀ = (−3 −1; 1 0)`. -/
def γ0 : SL(2, ℤ) := ⟨!![-3, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩

/-- `γ₁ = (34 −7; 5 −1)`. -/
def γ1 : SL(2, ℤ) := ⟨!![34, -7; 5, -1], by norm_num [Matrix.det_fin_two_of]⟩

/-- `γ₂ = (−77 −31; 5 2)`. -/
def γ2 : SL(2, ℤ) := ⟨!![-77, -31; 5, 2], by norm_num [Matrix.det_fin_two_of]⟩

theorem etaSqExp_γ0 : etaSqExp γ0 = 6 := by decide
theorem etaSqExp_γ1 : etaSqExp γ1 = 6 := by decide
theorem etaSqExp_γ2 : etaSqExp γ2 = 6 := by decide

theorem denom_γ0 : denom γ0 (τH 0) = (-3 + w139) / 74 := by
  rw [ModularGroup.denom_apply, coe_τH0]
  simp [γ0]

theorem denom_γ1 : denom γ1 (τH 1) = (-3 + w139) / 74 := by
  rw [ModularGroup.denom_apply, coe_τH1]
  simp [γ1]
  ring

theorem denom_γ2 : denom γ2 (τH 2) = (-3 + w139) / 74 := by
  rw [ModularGroup.denom_apply, coe_τH2]
  simp [γ2]
  ring

theorem denom_ne : (-3 + w139) / 74 ≠ 0 :=
  div_ne_zero (by exact_mod_cast add_w139_ne_zero (-3)) (by norm_num)

/-- **`γ0 τ0 = 37 τ0`**. -/
theorem γ0_smul : γ0 • τH 0 = scaleGL 37 • τH 0 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_scaleGL_smul, coe_τH0]
  simp only [γ0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  rw [div_eq_iff]
  · linear_combination (-1 / 148 : ℂ) * w139_sq
  · intro h
    apply denom_ne
    linear_combination h

/-- **`γ1 τ1 = 37 τ1`**. -/
theorem γ1_smul : γ1 • τH 1 = scaleGL 37 • τH 1 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_scaleGL_smul, coe_τH1]
  simp only [γ1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  rw [div_eq_iff]
  · linear_combination (-1 / 740 : ℂ) * w139_sq
  · intro h
    apply denom_ne
    linear_combination h

/-- **`γ2 τ2 = 37 τ2`**. -/
theorem γ2_smul : γ2 • τH 2 = scaleGL 37 • τH 2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_scaleGL_smul, coe_τH2]
  simp only [γ2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast]
  push_cast
  rw [div_eq_iff]
  · linear_combination (-1 / 740 : ℂ) * w139_sq
  · intro h
    apply denom_ne
    linear_combination h

/-- `e^{2πi·6/12} = −1`. -/
theorem stdAddChar_six : ZMod.stdAddChar (6 : ZMod 12) = -1 := by
  have h2 : ZMod.stdAddChar (6 : ZMod 12) ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, show (2 : ℕ) • (6 : ZMod 12) = 0 by decide,
      AddChar.map_zero_eq_one]
  have h1 : ZMod.stdAddChar (6 : ZMod 12) ≠ 1 := by
    intro h
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar : AddChar (ZMod 12) ℂ),
      ZMod.injective_stdAddChar.eq_iff] at h
    exact absurd h (by decide)
  have h3 : (ZMod.stdAddChar (6 : ZMod 12) - 1) * (ZMod.stdAddChar (6 : ZMod 12) + 1) = 0 := by
    linear_combination h2
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h1))

private theorem t37_of {γ : SL(2, ℤ)} {τ : ℍ} (hγ : γ • τ = scaleGL 37 • τ)
    (he : etaSqExp γ = 6) (hd : denom γ τ = (-3 + w139) / 74) : t37 τ = lam := by
  rw [t37_eq_etaSq, ← hγ, etaSq_smul, he, stdAddChar_six, hd, lam]
  have hη := etaSq_ne_zero' τ
  have h3 : (-3 + w139) ≠ 0 := by exact_mod_cast add_w139_ne_zero (-3)
  field_simp
  linear_combination (-1 : ℂ) * w139_sq

/-- **`t(τᵢ) = (3 + √−139)/2`** at the three Heegner points. -/
theorem t37_τ0 : t37 (τH 0) = lam := t37_of γ0_smul etaSqExp_γ0 denom_γ0
theorem t37_τ1 : t37 (τH 1) = lam := t37_of γ1_smul etaSqExp_γ1 denom_γ1
theorem t37_τ2 : t37 (τH 2) = lam := t37_of γ2_smul etaSqExp_γ2 denom_γ2

theorem t37_τ (i : Fin 3) : t37 (τH i) = lam := by
  fin_cases i
  · exact t37_τ0
  · exact t37_τ1
  · exact t37_τ2

theorem d37b_τ (i : Fin 3) : d37b (τH i) = (5 + w139) / 2 := by
  rw [d37b, t37_τ, lam]
  ring

theorem d37b_τ_ne (i : Fin 3) : d37b (τH i) ≠ 0 := by
  rw [d37b_τ]
  exact div_ne_zero (by exact_mod_cast add_w139_ne_zero 5) two_ne_zero

/-! ## The three points lie on one line -/

/-- The `x`-coordinate of `param(τᵢ)` (`param_eq_some_37b`). -/
def xH (i : Fin 3) : ℂ := A37b (τH i) / d37b (τH i) ^ 2

/-- The `y`-coordinate of `param(τᵢ)`. -/
def yH (i : Fin 3) : ℂ := C37b (τH i) / d37b (τH i) ^ 3

theorem param_τ (i : Fin 3) :
    ∃ h : (E37bQ⁄ℂ).toAffine.Nonsingular (xH i) (yH i),
      bridge37b.param (τH i) = .some (xH i) (yH i) h :=
  param_eq_some_37b (τH i) (d37b_τ_ne i)

theorem C37b_τ (i : Fin 3) :
    C37b (τH i) = (2 - w139) * A37b (τH i) + 3 * (2 - w139) * d37b (τH i) ^ 2 := by
  rw [C37b_eq_line, t37_τ, lam]
  linear_combination (-(d37b (τH i)) ^ 2 / 4) * w139_sq

/-- **The line**: `(5 + √−139) yᵢ = 2 (2 − √−139)(xᵢ + 3)`. -/
theorem line_τ (i : Fin 3) : (5 + w139) * yH i = 2 * (2 - w139) * (xH i + 3) := by
  have hd := d37b_τ i
  have hne := d37b_τ_ne i
  rw [yH, xH, C37b_τ]
  have h5 : (5 + w139) = 2 * d37b (τH i) := by rw [hd]; ring
  rw [h5]
  field_simp

/-- The line written as `y = m x + c`, `m = 2(2 − √−139)/(5 + √−139)`, `c = 3m`. -/
theorem yH_eq (i : Fin 3) :
    yH i = (2 * (2 - w139) / (5 + w139)) * xH i + 3 * (2 * (2 - w139) / (5 + w139)) := by
  have h5 : (5 + w139) ≠ 0 := by exact_mod_cast add_w139_ne_zero 5
  have h := line_τ i
  field_simp
  linear_combination h

/-- The cubic `F(X) = (5 + √−139)²(X³ + X² − 23X − 50) − 4(2 − √−139)²(X + 3)²
− 2(5 + √−139)(2 − √−139)(X + 3)` over `K`, whose roots are the `x`-coordinates of the
intersections of the line with 37b1. -/
def Fw (X : ℂ) : ℂ :=
  (5 + w139) ^ 2 * (X ^ 3 + X ^ 2 - 23 * X - 50) - 4 * (2 - w139) ^ 2 * (X + 3) ^ 2 -
    2 * (5 + w139) * (2 - w139) * (X + 3)

theorem equation_xH (i : Fin 3) :
    yH i ^ 2 + yH i = xH i ^ 3 + xH i ^ 2 - 23 * xH i - 50 := by
  obtain ⟨h, -⟩ := param_τ i
  have he := (Affine.equation_iff _ _).mp h.1
  have hcoeffs : ((E37bQ⁄ℂ).toAffine.a₁ = 0) ∧ ((E37bQ⁄ℂ).toAffine.a₂ = 1) ∧
      ((E37bQ⁄ℂ).toAffine.a₃ = 1) ∧ ((E37bQ⁄ℂ).toAffine.a₄ = -23) ∧
      ((E37bQ⁄ℂ).toAffine.a₆ = -50) := by
    simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := hcoeffs
  rw [ha1, ha2, ha3, ha4, ha6] at he
  linear_combination he

/-- **The `x`-coordinates of the three Heegner points are roots of `F`.** -/
theorem Fw_xH (i : Fin 3) : Fw (xH i) = 0 := by
  have hl := line_τ i
  have he := equation_xH i
  rw [Fw]
  linear_combination (-(5 + w139) ^ 2) * he +
    ((5 + w139) * yH i + 2 * (2 - w139) * (xH i + 3) + (5 + w139)) * hl

/-! ## The trace -/

theorem heegnerTrace_eq_sum :
    heegnerTrace bridge37b heegnerQ =
      bridge37b.param (τH 0) + bridge37b.param (τH 1) + bridge37b.param (τH 2) := by
  rw [heegnerTrace, Fin.sum_univ_three]

/-- **The Heegner trace of discriminant `−139` on 37b1 is `0`** if the three `x`-coordinates are
distinct. -/
theorem heegnerTrace_eq_zero_of_ne (h01 : xH 0 ≠ xH 1) (h02 : xH 0 ≠ xH 2) (h12 : xH 1 ≠ xH 2) :
    heegnerTrace bridge37b heegnerQ = 0 := by
  obtain ⟨h0, hp0⟩ := param_τ 0
  obtain ⟨h1, hp1⟩ := param_τ 1
  obtain ⟨h2, hp2⟩ := param_τ 2
  rw [heegnerTrace_eq_sum, hp0, hp1, hp2]
  exact sum_three_eq_zero_of_collinear _ h0 h1 h2 (yH_eq 0) (yH_eq 1) (yH_eq 2) h01 h02 h12

/-! ## `F` has no root in `K` -/

/-- Membership in `K = ℚ(√−139) ⊂ ℂ`. -/
def InK (z : ℂ) : Prop := ∃ p q : ℚ, z = (p : ℂ) + (q : ℂ) * w139

theorem InK.ratCast (r : ℚ) : InK (r : ℂ) := ⟨r, 0, by simp⟩

theorem InK.add {z u : ℂ} (hz : InK z) (hu : InK u) : InK (z + u) := by
  obtain ⟨p, q, rfl⟩ := hz
  obtain ⟨p', q', rfl⟩ := hu
  exact ⟨p + p', q + q', by push_cast; ring⟩

theorem InK.sub {z u : ℂ} (hz : InK z) (hu : InK u) : InK (z - u) := by
  obtain ⟨p, q, rfl⟩ := hz
  obtain ⟨p', q', rfl⟩ := hu
  exact ⟨p - p', q - q', by push_cast; ring⟩

theorem InK.mul {z u : ℂ} (hz : InK z) (hu : InK u) : InK (z * u) := by
  obtain ⟨p, q, rfl⟩ := hz
  obtain ⟨p', q', rfl⟩ := hu
  exact ⟨p * p' - 139 * q * q', p * q' + q * p', by
    push_cast
    linear_combination (q : ℂ) * q' * w139_sq⟩

theorem InK.inv {z : ℂ} (hz : InK z) : InK z⁻¹ := by
  obtain ⟨p, q, rfl⟩ := hz
  by_cases h0 : p = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact ⟨0, 0, by simp⟩
  have hN : p ^ 2 + 139 * q ^ 2 ≠ 0 := by
    intro h
    have hp : p ^ 2 = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q ^ 2 = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    exact h0 ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hp,
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hq⟩
  have hN' : ((p ^ 2 + 139 * q ^ 2 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hN
  refine ⟨p / (p ^ 2 + 139 * q ^ 2), -q / (p ^ 2 + 139 * q ^ 2), ?_⟩
  refine inv_eq_of_mul_eq_one_right ?_
  have h : ((p : ℂ) + q * w139) * (((p / (p ^ 2 + 139 * q ^ 2) : ℚ) : ℂ) +
      ((-q / (p ^ 2 + 139 * q ^ 2) : ℚ) : ℂ) * w139) =
      ((p : ℂ) + q * w139) * ((p : ℂ) - q * w139) / ((p ^ 2 + 139 * q ^ 2 : ℚ) : ℂ) := by
    push_cast
    ring
  rw [h, div_eq_one_iff_eq hN']
  push_cast
  linear_combination (-(q : ℂ) ^ 2) * w139_sq

theorem InK.div {z u : ℂ} (hz : InK z) (hu : InK u) : InK (z / u) := by
  rw [div_eq_mul_inv]
  exact hz.mul hu.inv

/-- A double root of a monic cubic with coefficients in `K` lies in `K`. -/
theorem inK_of_double {a c : ℂ} (h1 : InK (a + a + c)) (h2 : InK (a * a + a * c + a * c))
    (h3 : InK (a * a * c)) : InK a := by
  by_cases hc : c = a
  · subst hc
    have h : c = (c + c + c) / ((3 : ℚ) : ℂ) := by push_cast; ring
    rw [h]
    exact h1.div (InK.ratCast 3)
  · have hne : (a - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    have h : a = (((9 : ℚ) : ℂ) * (a * a * c) - (a + a + c) * (a * a + a * c + a * c)) /
        (((6 : ℚ) : ℂ) * (a * a + a * c + a * c) - ((2 : ℚ) : ℂ) * ((a + a + c) * (a + a + c))) := by
      have hden : ((6 : ℚ) : ℂ) * (a * a + a * c + a * c) -
          ((2 : ℚ) : ℂ) * ((a + a + c) * (a + a + c)) = -2 * (a - c) ^ 2 := by
        push_cast; ring
      rw [hden, eq_div_iff (by simpa using hne)]
      push_cast
      ring
    rw [h]
    exact (((InK.ratCast 9).mul h3).sub (h1.mul h2)).div
      (((InK.ratCast 6).mul h2).sub ((InK.ratCast 2).mul (h1.mul h1)))

/-- `P` with `D³ F((A + B√−139)/D) = P + √−139 Q`. -/
def Pg {R : Type*} [CommRing R] (A B D : R) : R :=
  -114 * A ^ 3 - 4170 * A ^ 2 * B + 426 * A ^ 2 * D + 47538 * A * B ^ 2 - 7228 * A * B * D +
    5564 * A * D ^ 2 + 193210 * B ^ 3 - 59214 * B ^ 2 * D + 17792 * B * D ^ 2 + 9666 * D ^ 3

/-- `Q` with `D³ F((A + B√−139)/D) = P + √−139 Q`. -/
def Qg {R : Type*} [CommRing R] (A B D : R) : R :=
  10 * A ^ 3 - 342 * A ^ 2 * B + 26 * A ^ 2 * D - 4170 * A * B ^ 2 + 852 * A * B * D -
    128 * A * D ^ 2 + 15846 * B ^ 3 - 3614 * B ^ 2 * D + 5564 * B * D ^ 2 - 338 * D ^ 3

/-- `P ≡ Q ≡ 0 (mod 5)` has only the zero solution. -/
theorem pq_mod_five : ∀ a b d : ZMod 5, Pg a b d = 0 → Qg a b d = 0 → a = 0 ∧ b = 0 ∧ d = 0 := by
  decide +kernel

theorem Pg_cast (A B D : ℤ) : ((Pg A B D : ℤ) : ZMod 5) = Pg (A : ZMod 5) B D := by
  simp [Pg]

theorem Qg_cast (A B D : ℤ) : ((Qg A B D : ℤ) : ZMod 5) = Qg (A : ZMod 5) B D := by
  simp [Qg]

/-- **Descent**: `P = Q = 0` has no integral solution with `D ≠ 0`. -/
theorem no_solution : ∀ (n : ℕ) (A B D : ℤ), D.natAbs = n → D ≠ 0 →
    Pg A B D = 0 → Qg A B D = 0 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B D hn hD hP hQ
    have hP5 : Pg (A : ZMod 5) B D = 0 := by rw [← Pg_cast, hP]; simp
    have hQ5 : Qg (A : ZMod 5) B D = 0 := by rw [← Qg_cast, hQ]; simp
    obtain ⟨ha, hb, hd⟩ := pq_mod_five _ _ _ hP5 hQ5
    obtain ⟨A', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A 5).mp ha
    obtain ⟨B', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd B 5).mp hb
    obtain ⟨D', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd D 5).mp hd
    have hD' : D' ≠ 0 := by rintro rfl; simp at hD
    have hlt : D'.natAbs < n := by
      rw [← hn, Int.natAbs_mul]
      have : 0 < D'.natAbs := Int.natAbs_pos.mpr hD'
      push_cast
      omega
    refine ih _ hlt A' B' D' rfl hD' ?_ ?_
    · have h : Pg ((5 : ℕ) * A') ((5 : ℕ) * B') ((5 : ℕ) * D') = 125 * Pg A' B' D' := by
        simp only [Pg]; push_cast; ring
      have h' : (125 : ℤ) * Pg A' B' D' = 0 := by rw [← h]; exact_mod_cast hP
      exact (mul_eq_zero.mp h').resolve_left (by norm_num)
    · have h : Qg ((5 : ℕ) * A') ((5 : ℕ) * B') ((5 : ℕ) * D') = 125 * Qg A' B' D' := by
        simp only [Qg]; push_cast; ring
      have h' : (125 : ℤ) * Qg A' B' D' = 0 := by rw [← h]; exact_mod_cast hQ
      exact (mul_eq_zero.mp h').resolve_left (by norm_num)

/-- **`F` has no root in `K = ℚ(√−139)`.** -/
theorem Fw_ne_zero_of_inK {r : ℂ} (hr : InK r) : Fw r ≠ 0 := by
  obtain ⟨p, q, rfl⟩ := hr
  intro h0
  set A : ℤ := p.num * q.den
  set B : ℤ := q.num * p.den
  set D : ℤ := (p.den : ℤ) * q.den
  have hD : D ≠ 0 := by simp [D, p.den_nz, q.den_nz]
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hr : (p : ℂ) + (q : ℂ) * w139 = ((A : ℂ) + (B : ℂ) * w139) / D := by
    have hp : (p : ℂ) = (p.num : ℂ) / (p.den : ℂ) := by exact_mod_cast p.num_div_den.symm
    have hq : (q : ℂ) = (q.num : ℂ) / (q.den : ℂ) := by exact_mod_cast q.num_div_den.symm
    have hpd : (p.den : ℂ) ≠ 0 := by exact_mod_cast p.den_nz
    have hqd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [hp, hq]
    simp only [A, B, D]
    push_cast
    field_simp
  have hG : (D : ℂ) ^ 3 * Fw (((A : ℂ) + (B : ℂ) * w139) / D) =
      Pg (A : ℂ) B D + w139 * Qg (A : ℂ) B D := by
    have h1 : (D : ℂ) ^ 3 * Fw (((A : ℂ) + (B : ℂ) * w139) / D) =
        (5 + w139) ^ 2 * (((A : ℂ) + B * w139) ^ 3 + ((A : ℂ) + B * w139) ^ 2 * D -
          23 * ((A : ℂ) + B * w139) * D ^ 2 - 50 * D ^ 3) -
        4 * (2 - w139) ^ 2 * (((A : ℂ) + B * w139) + 3 * D) ^ 2 * D -
        2 * (5 + w139) * (2 - w139) * (((A : ℂ) + B * w139) + 3 * D) * D ^ 2 := by
      rw [Fw]
      field_simp
    rw [h1, Pg, Qg]
    linear_combination ((A : ℂ) ^ 3 + 3 * A ^ 2 * B * w139 + 30 * A ^ 2 * B - 3 * A ^ 2 * D +
      3 * A * B ^ 2 * w139 ^ 2 + 30 * A * B ^ 2 * w139 - 342 * A * B ^ 2 -
      6 * A * B * D * w139 + 52 * A * B * D - 45 * A * D ^ 2 + B ^ 3 * w139 ^ 3 +
      10 * B ^ 3 * w139 ^ 2 - 114 * B ^ 3 * w139 - 1390 * B ^ 3 - 3 * B ^ 2 * D * w139 ^ 2 +
      26 * B ^ 2 * D * w139 + 426 * B ^ 2 * D - 45 * B * D ^ 2 * w139 - 128 * B * D ^ 2 -
      80 * D ^ 3) * w139_sq
  rw [← hr, h0, mul_zero] at hG
  have hPc : Pg (A : ℂ) B D = ((Pg A B D : ℤ) : ℂ) := by simp [Pg]
  have hQc : Qg (A : ℂ) B D = ((Qg A B D : ℤ) : ℂ) := by simp [Qg]
  rw [hPc, hQc] at hG
  have him := congrArg Complex.im hG
  simp only [zero_im, add_im, intCast_im, mul_im, re_w139, im_w139, intCast_re, zero_mul,
    zero_add] at him
  have hQ0 : Qg A B D = 0 := by
    have hs : Real.sqrt 139 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have : ((Qg A B D : ℤ) : ℝ) = 0 := (mul_eq_zero.mp him.symm).resolve_left hs
    exact_mod_cast this
  rw [hQ0] at hG
  have hP0 : Pg A B D = 0 := by
    have : ((Pg A B D : ℤ) : ℂ) = 0 := by simpa using hG.symm
    exact_mod_cast this
  exact no_solution _ A B D rfl hD hP0 hQ0

/-! ## Shimura reciprocity and the vanishing of the trace -/

/-- **Shimura reciprocity for the Heegner points of discriminant `−139` on 37b1** (named
hypothesis): the elementary symmetric functions of the `x`-coordinates `x₀, x₁, x₂` of
`param(τ₀), param(τ₁), param(τ₂)` lie in `K = ℚ(√−139)`.

Source: the Heegner points `x_𝔞 = (ℂ/𝔞 → ℂ/𝔞𝔫⁻¹)` of `X₀(37)`, one for each class
`[𝔞] ∈ Pic(O_K)` and all with the ideal `𝔫 = (37, (3 + √−139)/2)` (`Neg139.isHeegnerSystem`), are
defined over the Hilbert class field `H` of `K`, and `Gal(H/K) ≅ Pic(O_K)` permutes them by
`σ_𝔟(x_𝔞) = x_{𝔞𝔟⁻¹}` (Shimura's reciprocity law: G. Shimura, *Introduction to the Arithmetic
Theory of Automorphic Functions* (1971), Theorem 5.4 and §6.8; B. Gross, *Heegner points on
`X₀(N)`* (1984), §1; B. Gross and D. Zagier, Invent. Math. 84 (1986), §II.1). The function
`x_b = G/F` on `X₀(37)` has rational `q`-expansion, so it is defined over `ℚ` and
`σ(x_b(x_𝔞)) = x_b(σ x_𝔞)`; hence `Gal(H/K)` permutes `x₀, x₁, x₂` and their elementary
symmetric functions lie in `H^{Gal(H/K)} = K`. -/
def ShimuraReciprocity139 : Prop :=
  InK (xH 0 + xH 1 + xH 2) ∧ InK (xH 0 * xH 1 + xH 0 * xH 2 + xH 1 * xH 2) ∧
    InK (xH 0 * xH 1 * xH 2)

/-- **The three `x`-coordinates are distinct**, given `ShimuraReciprocity139`. -/
theorem xH_pairwise_ne_of_shimura (hS : ShimuraReciprocity139) :
    xH 0 ≠ xH 1 ∧ xH 0 ≠ xH 2 ∧ xH 1 ≠ xH 2 := by
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hK : InK (xH 0) := by
      refine inK_of_double (c := xH 2) ?_ ?_ ?_
      · convert h1 using 1; rw [h]
      · convert h2 using 1; rw [h]
      · convert h3 using 1; rw [h]
    exact Fw_ne_zero_of_inK hK (Fw_xH 0)
  · have hK : InK (xH 0) := by
      refine inK_of_double (c := xH 1) ?_ ?_ ?_
      · convert h1 using 1; rw [h]; ring
      · convert h2 using 1; rw [h]; ring
      · convert h3 using 1; rw [h]; ring
    exact Fw_ne_zero_of_inK hK (Fw_xH 0)
  · have hK : InK (xH 1) := by
      refine inK_of_double (c := xH 0) ?_ ?_ ?_
      · convert h1 using 1; rw [h]; ring
      · convert h2 using 1; rw [h]; ring
      · convert h3 using 1; rw [h]; ring
    exact Fw_ne_zero_of_inK hK (Fw_xH 1)

/-- **The Heegner trace of discriminant `−139` on 37b1 is `0`**, given `ShimuraReciprocity139`. -/
theorem heegnerTrace_eq_zero_of_shimura (hS : ShimuraReciprocity139) :
    heegnerTrace bridge37b heegnerQ = 0 := by
  obtain ⟨h01, h02, h12⟩ := xH_pairwise_ne_of_shimura hS
  exact heegnerTrace_eq_zero_of_ne h01 h02 h12

/-- The trace has finite order, given `ShimuraReciprocity139`. -/
theorem htors_of_shimura (hS : ShimuraReciprocity139) :
    ∃ m : ℕ, 0 < m ∧ m • heegnerTrace bridge37b heegnerQ = 0 :=
  ⟨1, one_pos, by rw [one_smul, heegnerTrace_eq_zero_of_shimura hS]⟩

/-- **`Kolyvagin139.KolyvaginRankOne139` holds**, given `ShimuraReciprocity139`: its hypothesis
(the trace has infinite order) is false. -/
theorem kolyvaginRankOne139_of_shimura (hS : ShimuraReciprocity139) : KolyvaginRankOne139 :=
  fun h ↦ absurd (htors_of_shimura hS) h

/-- **`ord_{s=1} L(f_b ⊗ χ₋₁₃₉, s) = 3`**, given `ShimuraReciprocity139` and
`GrossZagier bridge37b`. -/
theorem ord_139_eq_three_of_shimura (hS : ShimuraReciprocity139)
    (hGZ : GrossZagier bridge37b) :
    analyticOrderAt (ModularForm.L two_pos (TauTrack.GrossZagier.RankinSelbergOne.twistChiD 37
      fund_m139 TauTrack.S52.cusp37b)) 1 = 3 :=
  ord_139_eq_three_of_kolyvagin (kolyvaginRankOne139_of_shimura hS) hGZ

/-- **Weak BSD for `E = 37b1 ⊗ χ₋₁₃₉`**, `ord_{s=1} L(E, s) = rank E(ℚ) = 3`, given
`ShimuraReciprocity139` and `GrossZagier bridge37b`. -/
theorem weakBSD_EQ_of_shimura (hS : ShimuraReciprocity139) (hGZ : GrossZagier bridge37b) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  weakBSD_EQ_of_kolyvagin (kolyvaginRankOne139_of_shimura hS) hGZ

end TauTrack.RankLadder.Rung3.Trace139
