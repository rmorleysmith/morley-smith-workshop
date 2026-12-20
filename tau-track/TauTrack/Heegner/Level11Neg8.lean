module

public import TauTrack.Heegner.Level11Identities
public import TauTrack.Szpiro.X0ElevenParametrization
public import TauTrack.Heegner.CMPoints

/-!
# The Heegner point of discriminant `−8` on `X₀(11)`

**Theorem.** Let `τ_Q = (−3 + i√2)/11`, the root in `ℍ` of the Heegner form `[11, 6, 1]` of
discriminant `−8` (`11 ∣ 11`, and `11` splits in `ℚ(√−2)`). With Fricke's coordinates
`X = F₄/g²`, `Y = (G₈/g⁴ − 1)/2` on `X₀(11)` (`TauTrack.Szpiro.X0Eleven`),

  **`X(τ_Q) = −3 + i√2`, `Y(τ_Q) = 3 + 3i√2`** (`X_tauQNeg8`, `Y_tauQNeg8`).

## The argument

A companion to `TauTrack.Heegner.Level11` for `D = −8` (`K = ℚ(√−2)`):

* *Two transformation laws.* With `τ₀ = i√2`, `τ_Q = γτ₀` for `γ = (0 −1; 1 3) ∈ SL₂(ℤ)` and
  `11τ_Q = τ₀ − 3 = T⁻³τ₀` (`gammaNeg8_smul`, `scale_smul_neg8`). The automorphy factor is
  `ν = 3 + i√2`, of norm `11`.
* *`η²`, `Δ`, and `E₄`.* The multiplier exponent of `η²` is `0` at `γ` and `9` at `T⁻³` modulo
  `12`, differing by `3` (`e^{2πi·3/12} = i`), so `η(τ_Q)² = iν·η(11τ_Q)²` (`etaSq_tauQNeg8`).
  Hence `Δ(τ_Q) = −ν⁶g(τ_Q)⁶` (`discriminant_tauQNeg8`) and `E₄(τ_Q) = ν⁴E₄(11τ_Q)`
  (`E₄_tauQNeg8`).
* *Elimination.* Substituting `(X + 105)Y = −17X² − 243X − 310 + 450i√2` (from `Δ = −ν⁶g⁶`) into
  the curve equation and the `E₄` relation yields degree-5 and degree-4 polynomials in `X` over
  `ℚ(i√2)` whose GCD is `X + 3 − i√2`, certified by degree-2 and degree-3 Bézout cofactors
  (`heegner_algebra_neg8`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup Complex Matrix.SpecialLinearGroup ModularGroup TauCeti
open scoped MatrixGroups PeriodPair Real

namespace TauTrack.Heegner.Level11Neg8

open TauTrack TauTrack.ElevenFive TauTrack.S73.ElevenFour TauTrack.Szpiro.X0Eleven
open TauTrack.Heegner.Level11

/-! ## The algebra -/

/-- **The elimination for `D = −8`.** Abstract values `F, G, E, W` of `F₄, G₈, E₂*, F₄ᵂ`, `a, b`
of `E₄(τ), E₄(11τ)`, `D` of `Δ` and `g ≠ 0` of `g`, subject to the defining relations of `F₄` and
`F₄ᵂ`, the identities of `Level11Identities.lean`, the curve, and `D = −ν⁶g⁶`, `a = ν⁴b` with
`ν = 3 + s`, `s² = −2`, force `F/g² = −3 + s` and `(G/g⁴ − 1)/2 = 3 + 3s`. -/
theorem heegner_algebra_neg8 {s g F G E W a b D : ℂ} (hs : s ^ 2 = -2) (hg : g ≠ 0)
    (h1 : F = -a / 120 - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h2 : W = -121 / 120 * b - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h3 : F * (g * E) - 16 * (g ^ 2 * (g * E)) = -34 * (F * g ^ 2) - 61 * g ^ 4 + 5 * G)
    (h4 : 2 * D = -34 * (F ^ 2 * g ^ 2) - 485 * (F * g ^ 4) + 1823 * g ^ 6 - F * G -
      105 * (g ^ 2 * G))
    (h5 : 2 * (F ^ 2 * W) - 64 * (F * g ^ 2 * W) + 512 * (g ^ 4 * W) =
      32 * (F ^ 2 * g ^ 2) + 428 * (F * g ^ 4) - 399 * g ^ 6 - 121 * (g ^ 2 * G))
    (h6 : G ^ 2 = g ^ 2 * (4 * F ^ 3 - 4 * F ^ 2 * g ^ 2 - 40 * F * g ^ 4 - 79 * g ^ 6))
    (h7 : D = -(3 + s) ^ 6 * g ^ 6) (h8 : a = (3 + s) ^ 4 * b) :
    F / g ^ 2 = -3 + s ∧ (G / g ^ 4 - 1) / 2 = 3 + 3 * s := by
  obtain ⟨x, rfl⟩ : ∃ x, F = x * g ^ 2 := ⟨F / g ^ 2, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, G = (2 * y + 1) * g ^ 4 := ⟨(G / g ^ 4 - 1) / 2, by field_simp; ring⟩
  obtain ⟨e, rfl⟩ : ∃ e, E = e * g := ⟨E / g, by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ w, W = w * g ^ 2 := ⟨W / g ^ 2, by field_simp⟩
  have cancel : ∀ (k : ℕ) (P : ℂ), g ^ k * P = 0 → P = 0 :=
    fun k P h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hg)
  have hν4 : (3 + s) ^ 4 = -23 + 84 * s := by linear_combination (s ^ 2 + 12 * s + 52) * hs
  have hν6 : -(3 + s) ^ 6 = 1169 - 450 * s := by
    linear_combination (-s ^ 4 - 18 * s ^ 3 - 133 * s ^ 2 - 504 * s - 949) * hs
  -- the curve
  have hE1 : y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20) = 0 :=
    cancel 8 _ (by linear_combination h6 / 4)
  -- `Δ = −ν⁶g⁶`, expressing `(x + 105)y` in terms of `x`
  have hA : (x + 105) * y - (-17 * x ^ 2 - 243 * x - 310 + 450 * s) = 0 :=
    cancel 6 _ (by linear_combination (1 / 2 : ℂ) * h4 - h7 - g ^ 6 * hν6)
  -- `E₂*`, `E₄(11z)`, and `E₄(τ) = ν⁴E₄(11τ)`
  have hIe : (x - 16) * e - (-34 * x - 56 + 10 * y) = 0 := cancel 4 _ (by linear_combination h3)
  have hIW : (x - 16) ^ 2 * w - (16 * x ^ 2 + 214 * x - 260 - 121 * y) = 0 :=
    cancel 6 _ (by linear_combination h5 / 2)
  have hK : x + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2 -
      (-23 + 84 * s) / 121 * (w + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2) = 0 :=
    cancel 2 _ (by linear_combination h1 - (-23 + 84 * s) / 121 * h2 - 1 / 120 * h8 - b / 120 * hν4)
  -- degree-5 polynomial in `x` from the curve and `hA`
  have hP1 : -x ^ 5 + 80 * x ^ 4 - 2560 * x ^ 3 + (80706 - 15300 * s) * x ^ 2 +
      (239285 - 218250 * s) * x + (-120950 - 231750 * s) = 0 := by
    linear_combination (x + 105) ^ 2 * hE1 -
      ((x + 105) * y + (-17 * x ^ 2 - 243 * x - 310 + 450 * s) + x + 105) * hA - 202500 * hs
  -- eliminate `e, w`, then `y²` via `hE1`, then `y` via `hA` to get a degree-4 polynomial in `x`
  have hP5 : 10 * x ^ 3 + (-204 - 161 * s) * x ^ 2 + (24 - 14 * s) * x * y +
      (-1212 + 952 * s) * x + (-12 + 7 * s) * y ^ 2 + (826 + 224 * s) * y +
      (1256 + 784 * s) = 0 := by
    linear_combination 10 * (x - 16) ^ 2 * hK + 10 * (-23 + 84 * s) / 121 * hIW +
      ((12 - 7 * s) / 100 * ((x - 16) * e + (-34 * x - 56 + 10 * y)) +
        12 * (12 - 7 * s) / 25 * (x - 16)) * hIe
  have hP2 : (-2 + 7 * s) * x ^ 4 + (-810 + 805 * s) * x ^ 3 + (-41330 - 17045 * s) * x ^ 2 +
      (-311638 + 55663 * s) * x + (-298000 + 377450 * s) = 0 := by
    linear_combination (x + 105) * (hP5 - (-12 + 7 * s) * hE1) -
      ((24 - 14 * s) * x + (838 + 217 * s)) * hA - (-6300 * x + 97650) * hs
  -- Bézout certificate for `GCD(P1, P2) = x + 3 − s`
  have hxD : (277351703250289588800 : ℂ) * (x + 3 - s) = 0 := by
    linear_combination
      (((-215933775006 + 20452182294 * s) * x ^ 2 +
        (-29991892691974 - 6601302577700 * s) * x +
        (110336285687748 - 785162964785316 * s)) : ℂ) * hP1 +
      (((7041157864 + 14417961377 * s) * x ^ 3 +
        (-623303699606 - 1068032685436 * s) * x ^ 2 +
        (29471521688810 + 29218970617693 * s) * x +
        (-1664621881319600 - 944848320372970 * s)) : ℂ) * hP2 -
      ((100925729639 * x ^ 7 + 4130230110433 * x ^ 6 - 900987669123094 * x ^ 5 +
        35601578822918446 * x ^ 4 - 1216111855273348953 * x ^ 3 +
        30777214100683826209 * x ^ 2 + 131327277339504785740 * x -
        174671481435780543500) : ℂ) * hs
  have hx : x + 3 - s = 0 := by linear_combination hxD / 277351703250289588800
  have hyD : (10406 : ℂ) * (y - 3 - 3 * s) = 0 := by
    linear_combination
      (102 - s) * (hA - (y + 17 * x + 17 * s + 192) * hx - 20 * hs) + (y - 3 - 3 * s) * hs
  have hy : y - 3 - 3 * s = 0 := by linear_combination hyD / 10406
  refine ⟨?_, ?_⟩
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hg)]
    linear_combination hx
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 4 hg)]
    linear_combination hy

/-! ## The points `τ₀`, `τ_Q` and `SL₂(ℤ)` transformations -/

private theorem s2_sq : (I * Real.sqrt 2 : ℂ) ^ 2 = -2 := by
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

private theorem s2_im : (I * Real.sqrt 2 : ℂ).im = Real.sqrt 2 := by simp

private theorem s2_add_three_ne_zero : (I * Real.sqrt 2 : ℂ) + 3 ≠ 0 := by
  intro h
  have him : ((I * Real.sqrt 2 : ℂ) + 3).im = 0 := by rw [h]; simp
  simp only [add_im, s2_im, im_ofNat, add_zero] at him
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' him

/-- `τ₀ = i√2`. -/
noncomputable def tau0Neg8 : ℍ :=
  ⟨I * Real.sqrt 2, by simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩

/-- `τ_Q = (−3 + i√2)/11`, the root in `ℍ` of the Heegner form `[11, 6, 1]`. -/
noncomputable def tauQNeg8 : ℍ :=
  ⟨(-3 + I * Real.sqrt 2) / 11, by simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩

theorem coe_tau0Neg8 : (tau0Neg8 : ℂ) = I * Real.sqrt 2 := rfl

theorem coe_tauQNeg8 : (tauQNeg8 : ℂ) = (-3 + I * Real.sqrt 2) / 11 := rfl

/-- `τ_Q` is a root of `11z² + 6z + 1`. -/
theorem tauQNeg8_root : 11 * (tauQNeg8 : ℂ) ^ 2 + 6 * tauQNeg8 + 1 = 0 := by
  rw [coe_tauQNeg8]
  linear_combination s2_sq / 11

/-- The Heegner form `[11, 6, 1]` of level `11` and discriminant `−8`. -/
def formQNeg8 : TauCeti.BinaryQuadraticForm.posDef 8 :=
  ⟨⟨11, 6, 1⟩, TauCeti.BinaryQuadraticForm.mem_posDef.2 ⟨by
    simp [TauCeti.BinaryQuadraticForm.discrim_def, discrim], by norm_num⟩⟩

theorem isHeegner_formQNeg8 : IsHeegner 11 formQNeg8 := ⟨1, rfl⟩

/-- **`τ_Q` is the Heegner point of `[11, 6, 1]`.** -/
theorem root_formQNeg8 : TauCeti.BinaryQuadraticForm.root formQNeg8 = tauQNeg8 := by
  apply UpperHalfPlane.ext
  have h8 : Real.sqrt ((8 : ℕ) : ℝ) = 2 * Real.sqrt 2 := by
    rw [show ((8 : ℕ) : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [TauCeti.BinaryQuadraticForm.coe_root, coe_tauQNeg8, h8]
  simp only [formQNeg8]
  push_cast
  ring

/-- `11τ_Q` is the root of `[1, 6, 11]`, of the same discriminant `−8`. -/
theorem lower_formQNeg8 : (lower formQNeg8 isHeegner_formQNeg8).val = ⟨1, 6, 11⟩ := rfl

/-- `γ = (0 −1; 1 3) ∈ SL₂(ℤ)`. -/
def gammaNeg8 : SL(2, ℤ) := ⟨!![0, -1; 1, 3], by norm_num [Matrix.det_fin_two_of]⟩

private def tMinusThree : SL(2, ℤ) := ⟨!![1, -3; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

private theorem tMinusThree_eq : tMinusThree = T ^ (-3 : ℤ) := by
  rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, eq_inv_iff_mul_eq_one]
  decide

private theorem denom_gammaNeg8 : denom gammaNeg8 tau0Neg8 = 3 + I * Real.sqrt 2 := by
  rw [ModularGroup.denom_apply, coe_tau0Neg8]
  simp [gammaNeg8]
  ring

private theorem denom_tMinusThree : denom tMinusThree tau0Neg8 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusThree]

/-- **`τ_Q = γτ₀`**. -/
theorem gammaNeg8_smul : gammaNeg8 • tau0Neg8 = tauQNeg8 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tauQNeg8]
  simp only [gammaNeg8, coe_tau0Neg8, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  rw [div_eq_div_iff (by convert s2_add_three_ne_zero using 1; ring) (by norm_num)]
  linear_combination -s2_sq

/-- **`11τ_Q = T⁻³τ₀ = τ₀ − 3`**. -/
theorem scale_smul_neg8 : scaleGL 11 • tauQNeg8 = (T ^ (-3 : ℤ)) • tau0Neg8 := by
  rw [← tMinusThree_eq]
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tauQNeg8]
  simp only [tMinusThree, coe_tau0Neg8, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

/-! ## `η²`, `Δ`, and `E₄` at `τ_Q` -/

private theorem etaSqExp_gammaNeg8 : etaSqExp gammaNeg8 = etaSqExp tMinusThree + 3 := by
  decide

private theorem stdAddChar_three : ZMod.stdAddChar (3 : ZMod 12) = I := by
  have h := ZMod.stdAddChar_coe (N := 12) 3
  push_cast at h
  rw [h, show 2 * (π : ℂ) * I * 3 / 12 = π / 2 * I by ring, Complex.exp_mul_I]
  simp

/-- **`η(τ_Q)² = i(3 + i√2)·η(11τ_Q)²`**. -/
theorem etaSq_tauQNeg8 :
    etaSq tauQNeg8 = I * (3 + I * Real.sqrt 2) * etaSq (scaleGL 11 • tauQNeg8) := by
  rw [scale_smul_neg8, ← tMinusThree_eq, ← gammaNeg8_smul, etaSq_smul, etaSq_smul,
    etaSqExp_gammaNeg8, AddChar.map_add_eq_mul, stdAddChar_three, denom_gammaNeg8,
    denom_tMinusThree]
  ring

private theorem gF_apply (τ : ℍ) : gF τ = etaSq τ * etaSq (scaleGL 11 • τ) := rfl

private theorem discriminant_eq_etaSq (τ : ℍ) : ModularForm.discriminant τ = etaSq τ ^ 12 := by
  rw [ModularForm.discriminant, etaSq, ← pow_mul]

/-- **`Δ(τ_Q) = −(3 + i√2)⁶g(τ_Q)⁶`**. -/
theorem discriminant_tauQNeg8 :
    ModularForm.discriminant tauQNeg8 = -(3 + I * Real.sqrt 2) ^ 6 * gF tauQNeg8 ^ 6 := by
  rw [discriminant_eq_etaSq, gF_apply, etaSq_tauQNeg8]
  have hI6 : (I : ℂ) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, I_sq]
    norm_num
  linear_combination (I : ℂ) ^ 6 * (3 + I * Real.sqrt 2) ^ 12 *
    etaSq (scaleGL 11 • tauQNeg8) ^ 12 * hI6

private theorem E₄_smul (γ : SL(2, ℤ)) (w : ℍ) : E₄ (γ • w) = denom γ w ^ 4 * E₄ w := by
  have h := E₄.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h
  have h2 := congrFun h w
  rw [ModularForm.SL_slash_apply] at h2
  have h3 : E₄ (γ • w) * denom γ w ^ (-4 : ℤ) = E₄ w := h2
  have hd := denom_ne_zero γ w
  rw [← h3, zpow_neg]
  field_simp

/-- **`E₄(τ_Q) = (3 + i√2)⁴E₄(11τ_Q)`**. -/
theorem E₄_tauQNeg8 : E₄ tauQNeg8 = (3 + I * Real.sqrt 2) ^ 4 * e4b tauQNeg8 := by
  rw [e4b, TauCeti.ModularForm.levelRaise_apply, scale_smul_neg8, ← tMinusThree_eq,
    ← gammaNeg8_smul, E₄_smul, E₄_smul, denom_gammaNeg8, denom_tMinusThree]
  ring

/-! ## The Heegner point -/

/-- **`X(τ_Q) = −3 + i√2` and `Y(τ_Q) = 3 + 3i√2`**. -/
theorem XY_tauQNeg8 :
    X tauQNeg8 = -3 + I * Real.sqrt 2 ∧ Y tauQNeg8 = 3 + 3 * I * Real.sqrt 2 := by
  have h := heegner_algebra_neg8 s2_sq (gF_ne_zero tauQNeg8) (F4_apply tauQNeg8)
    (F4W_apply tauQNeg8) (sturm8_apply tauQNeg8) (sturm12Delta_apply tauQNeg8)
    (sturm12W_apply tauQNeg8) (sturm16_apply tauQNeg8) discriminant_tauQNeg8 E₄_tauQNeg8
  exact ⟨h.1, by rw [Y, h.2]; ring⟩

theorem X_tauQNeg8 : X tauQNeg8 = -3 + I * Real.sqrt 2 := XY_tauQNeg8.1

theorem Y_tauQNeg8 : Y tauQNeg8 = 3 + 3 * I * Real.sqrt 2 := XY_tauQNeg8.2

/-- **H1 at level `11`, `D = −8`.** The Heegner point of `[11, 6, 1]` goes to
`(−3 + i√2, 3 + 3i√2)` under Fricke's parametrization. -/
theorem XY_root_formQNeg8 : X (TauCeti.BinaryQuadraticForm.root formQNeg8) = -3 + I * Real.sqrt 2 ∧
    Y (TauCeti.BinaryQuadraticForm.root formQNeg8) = 3 + 3 * I * Real.sqrt 2 := by
  rw [root_formQNeg8]
  exact XY_tauQNeg8

/-- **The Heegner point in elliptic-logarithm form.** For the period lattice `2πiΛ_f` of 11a1,
`℘(𝓔(τ_Q)) = −10/3 + i√2` and `℘′(𝓔(τ_Q)) = 7 + 6i√2`. -/
theorem weierstrassP_eich_tauQNeg8 :
    ℘[Lf] (eich tauQNeg8) = -3 + I * Real.sqrt 2 - 1 / 3 ∧
      ℘'[Lf] (eich tauQNeg8) = 7 + 6 * I * Real.sqrt 2 := by
  obtain ⟨Λ, -, h₂, h₃⟩ := exists_periodPair_E11C
  refine ⟨?_, ?_⟩
  · rw [weierstrassP_Lf_eich h₂ h₃, P, ← X, X_tauQNeg8]
  · rw [derivWeierstrassP_Lf_eich h₂ h₃]
    have h := XY_tauQNeg8.2
    have hg := gF_ne_zero tauQNeg8
    simp only [Y] at h
    rw [Q]
    field_simp at h ⊢
    linear_combination h

end TauTrack.Heegner.Level11Neg8
