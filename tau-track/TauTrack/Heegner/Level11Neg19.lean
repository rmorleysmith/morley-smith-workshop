import TauTrack.Heegner.Level11Identities
import TauTrack.Szpiro.X0ElevenParametrization
import TauTrack.Heegner.CMPoints
import TauTrack.Heegner.Level11

/-!
# The Heegner point of discriminant `−19` on `X₀(11)`

**Theorem.** Let `τ_Q = (−5 + i√19)/22`, the root in `ℍ` of the Heegner form `[11, 5, 1]` of
discriminant `−19` (`11 ∣ 11`, and `11` splits in `ℚ(√−19)`). With Fricke's coordinates
`X = F₄/g²`, `Y = (G₈/g⁴ − 1)/2` on `X₀(11)` (`TauTrack.Szpiro.X0Eleven`),

  **`X(τ_Q) = −7 + 2i√19`, `Y(τ_Q) = 37 + 2i√19`** (`X_tauQNeg19`, `Y_tauQNeg19`).

## The argument

A companion to `TauTrack.Heegner.Level11` and `TauTrack.Heegner.Level11Neg8` for `D = −19`
(`K = ℚ(√−19)`):

* *Two transformation laws.* With `τ₀ = (1 + i√19)/2`, `τ_Q = γτ₀` for
  `γ = (0 −1; 1 2) ∈ SL₂(ℤ)` and `11τ_Q = τ₀ − 3 = T⁻³τ₀` (`gammaNeg19_smul`,
  `scale_smul_neg19`). The automorphy factor is `ν = (5 + i√19) / 2`, of norm `11`.
* *`η²`, `Δ`, and `E₄`.* The multiplier exponents of `η²` at `γ` and at `T⁻³` differ by `2`
  modulo `12`, so `η(τ_Q)² = ζν·η(11τ_Q)²` with `ζ = e^{2πi·2/12}`, `ζ⁶ = 1`
  (`etaSq_tauQNeg19`). Hence `Δ(τ_Q) = ν⁶g(τ_Q)⁶` (`discriminant_tauQNeg19`) and
  `E₄(τ_Q) = ν⁴E₄(11τ_Q)` (`E₄_tauQNeg19`).
* *Elimination.* Substituting the value of `(X + 105)Y` given by `Δ = ν⁶g⁶` into the curve equation
  and the `E₄` relation yields degree-5 and degree-4 polynomials in `X` over `ℚ(i√19)` whose GCD
  is `X − (−7 + 2i√19)`, certified by degree-2 and degree-3 Bézout cofactors
  (`heegner_algebra_neg19`).

Witness: `scripts/numerics/heegner_level11_fields.py` (the value of `X(τ_Q)`, `Y(τ_Q)` to 60
digits, and the certificate).
-/

open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup Complex Matrix.SpecialLinearGroup ModularGroup TauCeti
open scoped MatrixGroups PeriodPair Real

namespace TauTrack.Heegner.Level11Neg19

open TauTrack TauTrack.ElevenFive TauTrack.S73.ElevenFour TauTrack.Szpiro.X0Eleven
open TauTrack.Heegner.Level11

/-! ## The algebra -/

/-- **The elimination for `D = −19`.** Abstract values `F, G, E, W` of `F₄, G₈, E₂*, F₄ᵂ`, `a, b`
of `E₄(τ), E₄(11τ)`, `D` of `Δ` and `g ≠ 0` of `g`, subject to the defining relations of `F₄` and
`F₄ᵂ`, the identities of `Level11Identities.lean`, the curve, and `D = ν⁶g⁶`, `a = ν⁴b` with
`ν = (5 + s) / 2`, `s² = −19`, force `F/g² = −7 + 2s` and `(G/g⁴ − 1)/2 = 37 + 2s`. -/
theorem heegner_algebra_neg19 {s g F G E W a b D : ℂ} (hs : s ^ 2 = -19) (hg : g ≠ 0)
    (h1 : F = -a / 120 - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h2 : W = -121 / 120 * b - 299 / 125 * g ^ 2 + 121 / 250 * (g * E) + 121 / 12000 * E ^ 2)
    (h3 : F * (g * E) - 16 * (g ^ 2 * (g * E)) = -34 * (F * g ^ 2) - 61 * g ^ 4 + 5 * G)
    (h4 : 2 * D = -34 * (F ^ 2 * g ^ 2) - 485 * (F * g ^ 4) + 1823 * g ^ 6 - F * G -
      105 * (g ^ 2 * G))
    (h5 : 2 * (F ^ 2 * W) - 64 * (F * g ^ 2 * W) + 512 * (g ^ 4 * W) =
      32 * (F ^ 2 * g ^ 2) + 428 * (F * g ^ 4) - 399 * g ^ 6 - 121 * (g ^ 2 * G))
    (h6 : G ^ 2 = g ^ 2 * (4 * F ^ 3 - 4 * F ^ 2 * g ^ 2 - 40 * F * g ^ 4 - 79 * g ^ 6))
    (h7 : D = ((5 + s) / 2) ^ 6 * g ^ 6) (h8 : a = ((5 + s) / 2) ^ 4 * b) :
    F / g ^ 2 = -7 + 2 * s ∧ (G / g ^ 4 - 1) / 2 = 37 + 2 * s := by
  obtain ⟨x, rfl⟩ : ∃ x, F = x * g ^ 2 := ⟨F / g ^ 2, by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, G = (2 * y + 1) * g ^ 4 := ⟨(G / g ^ 4 - 1) / 2, by field_simp; ring⟩
  obtain ⟨e, rfl⟩ : ∃ e, E = e * g := ⟨E / g, by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ w, W = w * g ^ 2 := ⟨W / g ^ 2, by field_simp⟩
  have cancel : ∀ (k : ℕ) (P : ℂ), g ^ k * P = 0 → P = 0 :=
    fun k P h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hg)
  have hν4 : ((5 + s) / 2) ^ 4 = 15 / 2 * s - 233 / 2 := by linear_combination (1 / 16 * s ^ 2 +
      5 / 4 * s + 131 / 16) * hs
  have hν6 : ((5 + s) / 2) ^ 6 = -280 * s - 531 := by
    linear_combination (1 / 64 * s ^ 4 + 15 / 32 * s ^ 3 + 89 / 16 * s ^ 2 + 965 / 32 * s +
        2611 / 64) * hs
  -- the curve
  have hE1 : y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20) = 0 :=
    cancel 8 _ (by linear_combination h6 / 4)
  -- `Δ = ν⁶g⁶`, expressing `(x + 105)y` in terms of `x`
  have hA : (x + 105) * y - (280 * s - 17 * x ^ 2 - 243 * x + 1390) = 0 :=
    cancel 6 _ (by linear_combination (1 / 2 : ℂ) * h4 - h7 - g ^ 6 * hν6)
  -- `E₂*`, `E₄(11z)`, and `E₄(τ) = ν⁴E₄(11τ)`
  have hIe : (x - 16) * e - (-34 * x - 56 + 10 * y) = 0 := cancel 4 _ (by linear_combination h3)
  have hIW : (x - 16) ^ 2 * w - (16 * x ^ 2 + 214 * x - 260 - 121 * y) = 0 :=
    cancel 6 _ (by linear_combination h5 / 2)
  have hK : x + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2 -
      (15 / 2 * s - 233 / 2) / 121 * (w + 299 / 125 - 121 / 250 * e - 121 / 12000 * e ^ 2) = 0 :=
    cancel 2 _ (by linear_combination h1 - (15 / 2 * s - 233 / 2) / 121 * h2 - 1 / 120 * h8 -
        b / 120 * hν4)
  -- degree-5 polynomial in `x` from the curve and `hA`
  have hP1 : -9520 * s * x ^ 2 - 135800 * s * x + 807800 * s - x ^ 5 + 80 * x ^ 4 - 2560 * x ^ 3 +
      22906 * x ^ 2 - 585215 * x + 808950 = 0 := by
    linear_combination (x + 105) ^ 2 * hE1 -
      ((x + 105) * y + (280 * s - 17 * x ^ 2 - 243 * x + 1390) + x + 105) * hA - (78400) * hs
  -- eliminate `e, w`, then `y²` via `hE1`, then `y` via `hA` to get a degree-4 polynomial in `x`
  have hP5 : -69 * s * x ^ 2 - 6 * s * x * y + 408 * s * x + 3 * s * y ^ 2 + 96 * s * y + 336 * s +
      48 * x ^ 3 - 119 * x ^ 2 + 190 * x * y - 10904 * x - 95 * y ^ 2 + 2768 * y + 1840 = 0 := by
    linear_combination 48 * (x - 16) ^ 2 * hK + (360 * s - 5592) / 121 * hIW +
      ((19 / 20 - 3 / 100 * s) * ((x - 16) * e + (-34 * x - 56 + 10 * y)) +
        (228 / 5 - 36 / 25 * s) * (x - 16)) * hIe
  have hP2 : 3 * s * x ^ 4 + 345 * s * x ^ 3 - 7305 * s * x ^ 2 + 62227 * s * x + 959890 * s -
      47 * x ^ 4 - 8189 * x ^ 3 - 107315 * x ^ 2 - 1441119 * x + 3877510 = 0 := by
    linear_combination (x + 105) * (hP5 - (3 * s - 95) * hE1) -
      (-6 * s * x + 93 * s + 190 * x + 2863) * hA - (26040 - 1680 * x) * hs
  -- Bézout certificate for `GCD(P1, P2) = x − x₀`
  have hxD : (2054847678278165246916000000 : ℂ) * (x - (-7 + 2 * s)) = 0 := by
    linear_combination
      ((-866048373002413960 * s * x ^ 2 - 161199436579131462332 * s * x -
          2710511174313615957272 * s - 3377312677451371140 * x ^ 2 - 472876487466940553588 * x +
          5606728234049021574952) : ℂ) * hP1 +
      ((21359752757759483 * s * x ^ 3 - 1721319941391630617 * s * x ^ 2 +
          53090977967411230768 * s * x + 168538732074934890940 * s + 45953335537427247 * x ^ 3 -
          4585496470488326153 * x ^ 2 + 192551382387107831812 * x -
          7396319399689559514540) : ℂ) * hP2 -
      ((64079258273278449 * x ^ 7 + 2205154877252129784 * x ^ 6 - 590615439773311893876 * x ^ 5 +
          40970179612687621192806 * x ^ 4 + 1235934710882641585515511 * x ^ 3 +
          47415595040828613466758546 * x ^ 2 + 299319671125131991486166900 * x -
          2027772283079129717819925000) : ℂ) * hs
  have hx : x - (-7 + 2 * s) = 0 := by linear_combination hxD / 2054847678278165246916000000
  have hyD : (9680 : ℂ) * (y - (37 + 2 * s)) = 0 := by
    linear_combination
      (98 - 2 * s) * hA + (68 * s ^ 2 + 34 * s * x + 2 * s * y - 3084 * s - 1666 * x - 98 * y -
          12152) * hx + (136 * s + 4 * y - 7204) * hs
  have hy : y - (37 + 2 * s) = 0 := by linear_combination hyD / 9680
  refine ⟨?_, ?_⟩
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hg)]
    linear_combination hx
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero 4 hg)]
    linear_combination hy

/-! ## The points `τ₀`, `τ_Q` and `SL₂(ℤ)` transformations -/

private theorem s19_sq : (I * Real.sqrt 19 : ℂ) ^ 2 = -19 := by
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring

private theorem s19_im : (I * Real.sqrt 19 : ℂ).im = Real.sqrt 19 := by simp

private theorem nu19_ne_zero : ((5 + I * Real.sqrt 19) / 2 : ℂ) ≠ 0 := by
  intro h
  have him : ((5 + I * Real.sqrt 19) / 2 : ℂ).im = 0 := by rw [h]; simp
  simp only [div_ofNat_im, add_im, s19_im, im_ofNat, zero_add] at him
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 19)).ne' (by linarith)

/-- `τ₀ = (1 + i√19)/2`. -/
noncomputable def tau0Neg19 : ℍ :=
  ⟨(1 + I * Real.sqrt 19) / 2, by simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 19)]⟩

/-- `τ_Q = (−5 + i√19)/22`, the root in `ℍ` of the Heegner form `[11, 5, 1]`. -/
noncomputable def tauQNeg19 : ℍ :=
  ⟨(-5 + I * Real.sqrt 19) / 22, by simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 19)]⟩

theorem coe_tau0Neg19 : (tau0Neg19 : ℂ) = (1 + I * Real.sqrt 19) / 2 := rfl

theorem coe_tauQNeg19 : (tauQNeg19 : ℂ) = (-5 + I * Real.sqrt 19) / 22 := rfl

/-- `τ_Q` is a root of `11z² + 5z + 1`. -/
theorem tauQNeg19_root : 11 * (tauQNeg19 : ℂ) ^ 2 + 5 * tauQNeg19 + 1 = 0 := by
  rw [coe_tauQNeg19]
  linear_combination s19_sq / 44

/-- The Heegner form `[11, 5, 1]` of level `11` and discriminant `−19`. -/
def formQNeg19 : TauCeti.BinaryQuadraticForm.posDef 19 :=
  ⟨⟨11, 5, 1⟩, TauCeti.BinaryQuadraticForm.mem_posDef.2 ⟨by
    simp [TauCeti.BinaryQuadraticForm.discrim_def, discrim], by norm_num⟩⟩

theorem isHeegner_formQNeg19 : IsHeegner 11 formQNeg19 := ⟨1, rfl⟩

/-- **`τ_Q` is the Heegner point of `[11, 5, 1]`.** -/
theorem root_formQNeg19 : TauCeti.BinaryQuadraticForm.root formQNeg19 = tauQNeg19 := by
  apply UpperHalfPlane.ext
  rw [TauCeti.BinaryQuadraticForm.coe_root, coe_tauQNeg19]
  simp only [formQNeg19]
  push_cast
  ring

/-- `11τ_Q` is the root of `[1, 5, 11]`, of the same discriminant `−19`. -/
theorem lower_formQNeg19 : (lower formQNeg19 isHeegner_formQNeg19).val = ⟨1, 5, 11⟩ := rfl

/-- `γ = (0 −1; 1 2) ∈ SL₂(ℤ)`. -/
def gammaNeg19 : SL(2, ℤ) := ⟨!![0, -1; 1, 2], by norm_num [Matrix.det_fin_two_of]⟩

private def tMinusThree : SL(2, ℤ) := ⟨!![1, -3; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

private theorem tMinusThree_eq : tMinusThree = T ^ (-3 : ℤ) := by
  rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, eq_inv_iff_mul_eq_one]
  decide

private theorem denom_gammaNeg19 : denom gammaNeg19 tau0Neg19 = (5 + I * Real.sqrt 19) / 2 := by
  rw [ModularGroup.denom_apply, coe_tau0Neg19]
  simp [gammaNeg19]
  ring

private theorem denom_tMinusThree : denom tMinusThree tau0Neg19 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusThree]

/-- **`τ_Q = γτ₀`**. -/
theorem gammaNeg19_smul : gammaNeg19 • tau0Neg19 = tauQNeg19 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tauQNeg19]
  simp only [gammaNeg19, coe_tau0Neg19, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  rw [div_eq_div_iff (by convert nu19_ne_zero using 1; ring) (by norm_num)]
  linear_combination (-1 / 2 : ℂ) * s19_sq

/-- **`11τ_Q = T⁻³τ₀ = τ₀ − 3`**. -/
theorem scale_smul_neg19 : scaleGL 11 • tauQNeg19 = (T ^ (-3 : ℤ)) • tau0Neg19 := by
  rw [← tMinusThree_eq]
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tauQNeg19]
  simp only [tMinusThree, coe_tau0Neg19, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

/-! ## `η²`, `Δ`, and `E₄` at `τ_Q` -/

private theorem etaSqExp_gammaNeg19 : etaSqExp gammaNeg19 = etaSqExp tMinusThree + 2 := by
  decide

/-- **`η(τ_Q)² = ζν·η(11τ_Q)²`**, `ζ = e^{2πi·2/12}`. -/
theorem etaSq_tauQNeg19 :
    etaSq tauQNeg19 = ZMod.stdAddChar (2 : ZMod 12) * ((5 + I * Real.sqrt 19) / 2) *
      etaSq (scaleGL 11 • tauQNeg19) := by
  rw [scale_smul_neg19, ← tMinusThree_eq, ← gammaNeg19_smul, etaSq_smul, etaSq_smul,
    etaSqExp_gammaNeg19, AddChar.map_add_eq_mul, denom_gammaNeg19, denom_tMinusThree]
  ring

/-- **`Δ(τ_Q) = ν⁶g(τ_Q)⁶`**. -/
theorem discriminant_tauQNeg19 :
    ModularForm.discriminant tauQNeg19 = ((5 + I * Real.sqrt 19) / 2) ^ 6 * gF tauQNeg19 ^ 6 := by
  rw [discriminant_eq_etaSq, gF_apply, etaSq_tauQNeg19]
  have hζ : ZMod.stdAddChar (2 : ZMod 12) ^ 6 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, show (6 : ℕ) • (2 : ZMod 12) = 0 by decide,
      AddChar.map_zero_eq_one]
  linear_combination ZMod.stdAddChar (2 : ZMod 12) ^ 6 * ((5 + I * Real.sqrt 19) / 2) ^ 12 *
    etaSq (scaleGL 11 • tauQNeg19) ^ 12 * hζ

/-- **`E₄(τ_Q) = ν⁴E₄(11τ_Q)`**. -/
theorem E₄_tauQNeg19 : E₄ tauQNeg19 = ((5 + I * Real.sqrt 19) / 2) ^ 4 * e4b tauQNeg19 := by
  rw [e4b, TauCeti.ModularForm.levelRaise_apply, scale_smul_neg19, ← tMinusThree_eq,
    ← gammaNeg19_smul, E₄_smul, E₄_smul, denom_gammaNeg19, denom_tMinusThree]
  ring

/-! ## The Heegner point -/

/-- **`X(τ_Q) = −7 + 2i√19` and `Y(τ_Q) = 37 + 2i√19`**. -/
theorem XY_tauQNeg19 :
    X tauQNeg19 = -7 + 2 * (I * Real.sqrt 19) ∧ Y tauQNeg19 = 37 + 2 * (I * Real.sqrt 19) := by
  have h := heegner_algebra_neg19 s19_sq (gF_ne_zero tauQNeg19) (F4_apply tauQNeg19)
    (F4W_apply tauQNeg19) (sturm8_apply tauQNeg19) (sturm12Delta_apply tauQNeg19)
    (sturm12W_apply tauQNeg19) (sturm16_apply tauQNeg19) discriminant_tauQNeg19 E₄_tauQNeg19
  exact ⟨h.1, by rw [Y, h.2]⟩

theorem X_tauQNeg19 : X tauQNeg19 = -7 + 2 * (I * Real.sqrt 19) := XY_tauQNeg19.1

theorem Y_tauQNeg19 : Y tauQNeg19 = 37 + 2 * (I * Real.sqrt 19) := XY_tauQNeg19.2

/-- **H1 at level `11`, `D = −19`.** The Heegner point of `[11, 5, 1]` goes to
`(−7 + 2i√19, 37 + 2i√19)` under Fricke's parametrization. -/
theorem XY_root_formQNeg19 :
    X (TauCeti.BinaryQuadraticForm.root formQNeg19) = -7 + 2 * (I * Real.sqrt 19) ∧
      Y (TauCeti.BinaryQuadraticForm.root formQNeg19) = 37 + 2 * (I * Real.sqrt 19) := by
  rw [root_formQNeg19]
  exact XY_tauQNeg19

/-- **The Heegner point in elliptic-logarithm form.** For the period lattice `2πiΛ_f` of 11a1,
`℘(𝓔(τ_Q)) = X(τ_Q) − 1/3` and `℘′(𝓔(τ_Q)) = 2Y(τ_Q) + 1`. -/
theorem weierstrassP_eich_tauQNeg19 :
    ℘[Lf] (eich tauQNeg19) = -7 + 2 * (I * Real.sqrt 19) - 1 / 3 ∧
      ℘'[Lf] (eich tauQNeg19) = 4 * (I * Real.sqrt 19) + 75 := by
  obtain ⟨Λ, -, h₂, h₃⟩ := exists_periodPair_E11C
  refine ⟨?_, ?_⟩
  · rw [weierstrassP_Lf_eich h₂ h₃, P, ← X, X_tauQNeg19]
  · rw [derivWeierstrassP_Lf_eich h₂ h₃]
    have h := XY_tauQNeg19.2
    have hg := gF_ne_zero tauQNeg19
    simp only [Y] at h
    rw [Q]
    field_simp at h ⊢
    linear_combination h

end TauTrack.Heegner.Level11Neg19
