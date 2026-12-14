import TauTrack.Heegner.Level11Identities
import TauTrack.Szpiro.X0ElevenParametrization
import TauTrack.Heegner.CMPoints
import TauTrack.Heegner.Level11

/-!
# The Heegner point of discriminant `−43` on `X₀(11)`

**Theorem.** Let `τ_Q = (−1 + i√43)/22`, the root in `ℍ` of the Heegner form `[11, 1, 1]` of
discriminant `−43` (`11 ∣ 11`, and `11` splits in `ℚ(√−43)`). With Fricke's coordinates
`X = F₄/g²`, `Y = (G₈/g⁴ − 1)/2` on `X₀(11)` (`TauTrack.Szpiro.X0Eleven`),

  **`X(τ_Q) = 53 + 4i√43`, `Y(τ_Q) = −347 − 44i√43`** (`X_tauQNeg43`, `Y_tauQNeg43`).

## The argument

A companion to `TauTrack.Heegner.Level11` and `TauTrack.Heegner.Level11Neg8` for `D = −43`
(`K = ℚ(√−43)`):

* *Two transformation laws.* With `τ₀ = (1 + i√43)/2`, `τ_Q = γτ₀` for
  `γ = (0 −1; 1 0) ∈ SL₂(ℤ)` and `11τ_Q = τ₀ − 1 = T⁻¹τ₀` (`gammaNeg43_smul`,
  `scale_smul_neg43`). The automorphy factor is `ν = (1 + i√43) / 2`, of norm `11`.
* *`η²`, `Δ`, and `E₄`.* The multiplier exponents of `η²` at `γ` and at `T⁻¹` differ by `10`
  modulo `12`, so `η(τ_Q)² = ζν·η(11τ_Q)²` with `ζ = e^{2πi·10/12}`, `ζ⁶ = 1`
  (`etaSq_tauQNeg43`). Hence `Δ(τ_Q) = ν⁶g(τ_Q)⁶` (`discriminant_tauQNeg43`) and
  `E₄(τ_Q) = ν⁴E₄(11τ_Q)` (`E₄_tauQNeg43`).
* *Elimination.* Substituting the value of `(X + 105)Y` given by `Δ = ν⁶g⁶` into the curve equation
  and the `E₄` relation yields degree-5 and degree-4 polynomials in `X` over `ℚ(i√43)` whose GCD
  is `X − (53 + 4i√43)`, certified by degree-2 and degree-3 Bézout cofactors
  (`heegner_algebra_neg43`).

Witness: `scripts/numerics/heegner_level11_fields.py` (the value of `X(τ_Q)`, `Y(τ_Q)` to 60
digits, and the certificate).
-/

open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup Complex Matrix.SpecialLinearGroup ModularGroup TauCeti
open scoped MatrixGroups PeriodPair Real

namespace TauTrack.Heegner.Level11Neg43

open TauTrack TauTrack.ElevenFive TauTrack.S73.ElevenFour TauTrack.Szpiro.X0Eleven
open TauTrack.Heegner.Level11

/-! ## The algebra -/

/-- **The elimination for `D = −43`.** Abstract values `F, G, E, W` of `F₄, G₈, E₂*, F₄ᵂ`, `a, b`
of `E₄(τ), E₄(11τ)`, `D` of `Δ` and `g ≠ 0` of `g`, subject to the defining relations of `F₄` and
`F₄ᵂ`, the identities of `Level11Identities.lean`, the curve, and `D = ν⁶g⁶`, `a = ν⁴b` with
`ν = (1 + s) / 2`, `s² = −43`, force `F/g² = 53 + 4s` and `(G/g⁴ − 1)/2 = −347 − 44s`. -/
theorem heegner_algebra_neg43 {s g F G E W a b D : ℂ} (hs : s ^ 2 = -43) (hg : g ≠ 0)
    (h1 : F = -a / 120 - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h2 : W = -121 / 120 * b - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h3 : F * (g * E) - 16 * (g ^ 2 * (g * E)) = -34 * (F * g ^ 2) - 61 * g ^ 4 + 5 * G)
    (h4 : 2 * D = -34 * (F ^ 2 * g ^ 2) - 485 * (F * g ^ 4) + 1823 * g ^ 6 - F * G -
      105 * (g ^ 2 * G))
    (h5 : 2 * (F ^ 2 * W) - 64 * (F * g ^ 2 * W) + 512 * (g ^ 4 * W) =
      32 * (F ^ 2 * g ^ 2) + 428 * (F * g ^ 4) - 399 * g ^ 6 - 121 * (g ^ 2 * G))
    (h6 : G ^ 2 = g ^ 2 * (4 * F ^ 3 - 4 * F ^ 2 * g ^ 2 - 40 * F * g ^ 4 - 79 * g ^ 6))
    (h7 : D = ((1 + s) / 2) ^ 6 * g ^ 6) (h8 : a = ((1 + s) / 2) ^ 4 * b) :
    F / g ^ 2 = 53 + 4 * s ∧ (G / g ^ 4 - 1) / 2 = -347 - 44 * s := by
  obtain ⟨x, rfl⟩ : ∃ x, F = x * g ^ 2 := ⟨F / g ^ 2, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, G = (2 * y + 1) * g ^ 4 := ⟨(G / g ^ 4 - 1) / 2, by field_simp; ring⟩
  obtain ⟨e, rfl⟩ : ∃ e, E = e * g := ⟨E / g, by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ w, W = w * g ^ 2 := ⟨W / g ^ 2, by field_simp⟩
  have cancel : ∀ (k : ℕ) (P : ℂ), g ^ k * P = 0 → P = 0 :=
    fun k P h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hg)
  have hν4 : ((1 + s) / 2) ^ 4 = 199 / 2 - 21 / 2 * s := by linear_combination (1 / 16 * s ^ 2 +
      1 / 4 * s - 37 / 16) * hs
  have hν6 : ((1 + s) / 2) ^ 6 = 160 * s - 819 := by
    linear_combination (1 / 64 * s ^ 4 + 3 / 32 * s ^ 3 - 7 / 16 * s ^ 2 - 119 / 32 * s +
        1219 / 64) * hs
  -- the curve
  have hE1 : y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20) = 0 :=
    cancel 8 _ (by linear_combination h6 / 4)
  -- `Δ = ν⁶g⁶`, expressing `(x + 105)y` in terms of `x`
  have hA : (x + 105) * y - (-160 * s - 17 * x ^ 2 - 243 * x + 1678) = 0 :=
    cancel 6 _ (by linear_combination (1 / 2 : ℂ) * h4 - h7 - g ^ 6 * hν6)
  -- `E₂*`, `E₄(11z)`, and `E₄(τ) = ν⁴E₄(11τ)`
  have hIe : (x - 16) * e - (-34 * x - 56 + 10 * y) = 0 := cancel 4 _ (by linear_combination h3)
  have hIW : (x - 16) ^ 2 * w - (16 * x ^ 2 + 214 * x - 260 - 121 * y) = 0 :=
    cancel 6 _ (by linear_combination h5 / 2)
  have hK : x + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2 -
      (199 / 2 - 21 / 2 * s) / 121 * (w + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2) = 0 :=
    cancel 2 _ (by linear_combination h1 - (199 / 2 - 21 / 2 * s) / 121 * h2 - 1 / 120 * h8 -
        b / 120 * hν4)
  -- degree-5 polynomial in `x` from the curve and `hA`
  have hP1 : 5440 * s * x ^ 2 + 77600 * s * x - 553760 * s - x ^ 5 + 80 * x ^ 4 - 2560 * x ^ 3 +
      13114 * x ^ 2 - 724895 * x + 2111574 = 0 := by
    linear_combination (x + 105) ^ 2 * hE1 -
      ((x + 105) * y + (-160 * s - 17 * x ^ 2 - 243 * x + 1678) + x + 105) * hA - (25600) * hs
  -- eliminate `e, w`, then `y²` via `hE1`, then `y` via `hA` to get a degree-4 polynomial in `x`
  have hP5 : 483 * s * x ^ 2 + 42 * s * x * y - 2856 * s * x - 21 * s * y ^ 2 - 672 * s * y -
      2352 * s + 240 * x ^ 3 - 10531 * x ^ 2 + 86 * x * y + 4232 * x - 43 * y ^ 2 + 27664 * y +
      57584 = 0 := by
    linear_combination 240 * (x - 16) ^ 2 * hK + (23880 - 2520 * s) / 121 * hIW +
      ((21 / 100 * s + 43 / 100) * ((x - 16) * e + (-34 * x - 56 + 10 * y)) +
        (252 / 25 * s + 516 / 25) * (x - 16)) * hIe
  have hP2 : -21 * s * x ^ 4 - 2415 * s * x ^ 3 + 51135 * s * x ^ 2 - 64853 * s * x - 5728358 * s +
      197 * x ^ 4 + 8735 * x ^ 3 - 1588495 * x ^ 2 - 5751579 * x + 48150086 = 0 := by
    linear_combination (x + 105) * (hP5 - (-21 * s - 43) * hE1) -
      (42 * s * x - 651 * s + 86 * x + 27707) * hA - (104160 - 6720 * x) * hs
  -- Bézout certificate for `GCD(P1, P2) = x − x₀`
  have hxD : (2494468946575111036704750720 : ℂ) * (x - (53 + 4 * s)) = 0 := by
    linear_combination
      ((1964786874355133260 * s * x ^ 2 + 398706368387190695120 * s * x +
          2057976273507178492400 * s - 127463027594845720704 * x ^ 2 - 15881667735978061104464 * x -
          120986920017575066352896) : ℂ) * hP1 +
      ((-39632703822678787 * s * x ^ 3 - 920872782890513447 * s * x ^ 2 -
          71610366924397837808 * s * x - 935857478233376253956 * s - 465353787020135919 * x ^ 3 +
          16890589099729421741 * x ^ 2 + 48920287626136333184 * x +
          6329831994841674544428) : ℂ) * hP2 -
      ((832286780276254527 * x ^ 7 + 115051308172470052992 * x ^ 6 +
          1701107166120264795228 * x ^ 5 + 158761953749719386834762 * x ^ 4 +
          1206481481323867018940497 * x ^ 3 + 3111148684719564403462590 * x ^ 2 +
          409814303556245231268556532 * x + 4221301731080651569407460248) : ℂ) * hs
  have hx : x - (53 + 4 * s) = 0 := by linear_combination hxD / 2494468946575111036704750720
  have hyD : (25652 : ℂ) * (y - (-347 - 44 * s)) = 0 := by
    linear_combination
      (158 - 4 * s) * hA + (272 * s ^ 2 + 68 * s * x + 4 * s * y - 6168 * s - 2686 * x - 158 * y -
          180752) * hx + (1088 * s + 16 * y - 9616) * hs
  have hy : y - (-347 - 44 * s) = 0 := by linear_combination hyD / 25652
  refine ⟨?_, ?_⟩
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hg)]
    linear_combination hx
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 4 hg)]
    linear_combination hy

/-! ## The points `τ₀`, `τ_Q` and `SL₂(ℤ)` transformations -/

private theorem s43_sq : (I * Real.sqrt 43 : ℂ) ^ 2 = -43 := by
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

private theorem s43_im : (I * Real.sqrt 43 : ℂ).im = Real.sqrt 43 := by simp

private theorem nu43_ne_zero : ((1 + I * Real.sqrt 43) / 2 : ℂ) ≠ 0 := by
  intro h
  have him : ((1 + I * Real.sqrt 43) / 2 : ℂ).im = 0 := by rw [h]; simp
  simp only [div_ofNat_im, add_im, s43_im, one_im, zero_add] at him
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 43)).ne' (by linarith)

/-- `τ₀ = (1 + i√43)/2`. -/
noncomputable def tau0Neg43 : ℍ :=
  ⟨(1 + I * Real.sqrt 43) / 2, by simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 43)]⟩

/-- `τ_Q = (−1 + i√43)/22`, the root in `ℍ` of the Heegner form `[11, 1, 1]`. -/
noncomputable def tauQNeg43 : ℍ :=
  ⟨(-1 + I * Real.sqrt 43) / 22, by simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 43)]⟩

theorem coe_tau0Neg43 : (tau0Neg43 : ℂ) = (1 + I * Real.sqrt 43) / 2 := rfl

theorem coe_tauQNeg43 : (tauQNeg43 : ℂ) = (-1 + I * Real.sqrt 43) / 22 := rfl

/-- `τ_Q` is a root of `11z² + 1z + 1`. -/
theorem tauQNeg43_root : 11 * (tauQNeg43 : ℂ) ^ 2 + 1 * tauQNeg43 + 1 = 0 := by
  rw [coe_tauQNeg43]
  linear_combination s43_sq / 44

/-- The Heegner form `[11, 1, 1]` of level `11` and discriminant `−43`. -/
def formQNeg43 : TauCeti.BinaryQuadraticForm.posDef 43 :=
  ⟨⟨11, 1, 1⟩, TauCeti.BinaryQuadraticForm.mem_posDef.2 ⟨by
    simp [TauCeti.BinaryQuadraticForm.discrim_def, discrim], by norm_num⟩⟩

theorem isHeegner_formQNeg43 : IsHeegner 11 formQNeg43 := ⟨1, rfl⟩

/-- **`τ_Q` is the Heegner point of `[11, 1, 1]`.** -/
theorem root_formQNeg43 : TauCeti.BinaryQuadraticForm.root formQNeg43 = tauQNeg43 := by
  apply UpperHalfPlane.ext
  rw [TauCeti.BinaryQuadraticForm.coe_root, coe_tauQNeg43]
  simp only [formQNeg43]
  push_cast
  ring

/-- `11τ_Q` is the root of `[1, 1, 11]`, of the same discriminant `−43`. -/
theorem lower_formQNeg43 : (lower formQNeg43 isHeegner_formQNeg43).val = ⟨1, 1, 11⟩ := rfl

/-- `γ = (0 −1; 1 0) ∈ SL₂(ℤ)`. -/
def gammaNeg43 : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩

private def tMinusOne : SL(2, ℤ) := ⟨!![1, -1; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

private theorem tMinusOne_eq : tMinusOne = T ^ (-1 : ℤ) := by
  rw [zpow_neg, show (1 : ℤ) = (1 : ℕ) from rfl, zpow_natCast, eq_inv_iff_mul_eq_one]
  decide

private theorem denom_gammaNeg43 : denom gammaNeg43 tau0Neg43 = (1 + I * Real.sqrt 43) / 2 := by
  rw [ModularGroup.denom_apply, coe_tau0Neg43]
  simp [gammaNeg43]

private theorem denom_tMinusOne : denom tMinusOne tau0Neg43 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusOne]

/-- **`τ_Q = γτ₀`**. -/
theorem gammaNeg43_smul : gammaNeg43 • tau0Neg43 = tauQNeg43 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tauQNeg43]
  simp only [gammaNeg43, coe_tau0Neg43, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  rw [div_eq_div_iff (by convert nu43_ne_zero using 1; ring) (by norm_num)]
  linear_combination (-1 / 2 : ℂ) * s43_sq

/-- **`11τ_Q = T⁻¹τ₀ = τ₀ − 1`**. -/
theorem scale_smul_neg43 : scaleGL 11 • tauQNeg43 = (T ^ (-1 : ℤ)) • tau0Neg43 := by
  rw [← tMinusOne_eq]
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tauQNeg43]
  simp only [tMinusOne, coe_tau0Neg43, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

/-! ## `η²`, `Δ`, and `E₄` at `τ_Q` -/

private theorem etaSqExp_gammaNeg43 : etaSqExp gammaNeg43 = etaSqExp tMinusOne + 10 := by
  decide

/-- **`η(τ_Q)² = ζν·η(11τ_Q)²`**, `ζ = e^{2πi·10/12}`. -/
theorem etaSq_tauQNeg43 :
    etaSq tauQNeg43 = ZMod.stdAddChar (10 : ZMod 12) * ((1 + I * Real.sqrt 43) / 2) *
      etaSq (scaleGL 11 • tauQNeg43) := by
  rw [scale_smul_neg43, ← tMinusOne_eq, ← gammaNeg43_smul, etaSq_smul, etaSq_smul,
    etaSqExp_gammaNeg43, AddChar.map_add_eq_mul, denom_gammaNeg43, denom_tMinusOne]
  ring

/-- **`Δ(τ_Q) = ν⁶g(τ_Q)⁶`**. -/
theorem discriminant_tauQNeg43 :
    ModularForm.discriminant tauQNeg43 = ((1 + I * Real.sqrt 43) / 2) ^ 6 * gF tauQNeg43 ^ 6 := by
  rw [discriminant_eq_etaSq, gF_apply, etaSq_tauQNeg43]
  have hζ : ZMod.stdAddChar (10 : ZMod 12) ^ 6 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, show (6 : ℕ) • (10 : ZMod 12) = 0 by decide,
      AddChar.map_zero_eq_one]
  linear_combination ZMod.stdAddChar (10 : ZMod 12) ^ 6 * ((1 + I * Real.sqrt 43) / 2) ^ 12 *
    etaSq (scaleGL 11 • tauQNeg43) ^ 12 * hζ

/-- **`E₄(τ_Q) = ν⁴E₄(11τ_Q)`**. -/
theorem E₄_tauQNeg43 : E₄ tauQNeg43 = ((1 + I * Real.sqrt 43) / 2) ^ 4 * e4b tauQNeg43 := by
  rw [e4b, TauCeti.ModularForm.levelRaise_apply, scale_smul_neg43, ← tMinusOne_eq,
    ← gammaNeg43_smul, E₄_smul, E₄_smul, denom_gammaNeg43, denom_tMinusOne]
  ring

/-! ## The Heegner point -/

/-- **`X(τ_Q) = 53 + 4i√43` and `Y(τ_Q) = −347 − 44i√43`**. -/
theorem XY_tauQNeg43 :
    X tauQNeg43 = 53 + 4 * (I * Real.sqrt 43) ∧ Y tauQNeg43 = -347 - 44 * (I * Real.sqrt 43) := by
  have h := heegner_algebra_neg43 s43_sq (gF_ne_zero tauQNeg43) (F4_apply tauQNeg43)
    (F4W_apply tauQNeg43) (sturm8_apply tauQNeg43) (sturm12Delta_apply tauQNeg43)
    (sturm12W_apply tauQNeg43) (sturm16_apply tauQNeg43) discriminant_tauQNeg43 E₄_tauQNeg43
  exact ⟨h.1, by rw [Y, h.2]⟩

theorem X_tauQNeg43 : X tauQNeg43 = 53 + 4 * (I * Real.sqrt 43) := XY_tauQNeg43.1

theorem Y_tauQNeg43 : Y tauQNeg43 = -347 - 44 * (I * Real.sqrt 43) := XY_tauQNeg43.2

/-- **H1 at level `11`, `D = −43`.** The Heegner point of `[11, 1, 1]` goes to
`(53 + 4i√43, −347 − 44i√43)` under Fricke's parametrization. -/
theorem XY_root_formQNeg43 :
    X (TauCeti.BinaryQuadraticForm.root formQNeg43) = 53 + 4 * (I * Real.sqrt 43) ∧
      Y (TauCeti.BinaryQuadraticForm.root formQNeg43) = -347 - 44 * (I * Real.sqrt 43) := by
  rw [root_formQNeg43]
  exact XY_tauQNeg43

/-- **The Heegner point in elliptic-logarithm form.** For the period lattice `2πiΛ_f` of 11a1,
`℘(𝓔(τ_Q)) = X(τ_Q) − 1/3` and `℘′(𝓔(τ_Q)) = 2Y(τ_Q) + 1`. -/
theorem weierstrassP_eich_tauQNeg43 :
    ℘[Lf] (eich tauQNeg43) = 53 + 4 * (I * Real.sqrt 43) - 1 / 3 ∧
      ℘'[Lf] (eich tauQNeg43) = -88 * (I * Real.sqrt 43) - 693 := by
  obtain ⟨Λ, -, h₂, h₃⟩ := exists_periodPair_E11C
  refine ⟨?_, ?_⟩
  · rw [weierstrassP_Lf_eich h₂ h₃, P, ← X, X_tauQNeg43]
  · rw [derivWeierstrassP_Lf_eich h₂ h₃]
    have h := XY_tauQNeg43.2
    have hg := gF_ne_zero tauQNeg43
    simp only [Y] at h
    rw [Q]
    field_simp at h ⊢
    linear_combination h

end TauTrack.Heegner.Level11Neg43
