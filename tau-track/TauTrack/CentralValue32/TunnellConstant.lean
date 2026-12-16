import TauTrack.CentralValue32.PeterssonNorm

/-!
# Tunnell's formula with its constant: `L(E_n, 1) = c_n² · ϖ / (4√n)`, `n ≡ 3 (mod 8)`

`TunnellWaldspurger.tunnell_waldspurger_mod8_eq_3` gives, for squarefree `n ≡ 3 (mod 8)`,

`√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1) = (π²/2) · ⟨f₃₂, f₃₂⟩ · c_n²`,

with `f₃₂ = η(4z)²η(8z)²` and `c_n = (tunnellSeries 1).coeff n` Tunnell's coefficient. With
`L(f₃₂, 1) = ϖ/4` (`centralValue32`) and `⟨f₃₂, f₃₂⟩ = ϖ²/(8π²)` (`peterssonNorm_eta32`), `ϖ` the
lemniscate constant:

* **`tunnell_central_value_mod8_eq_3`**: `L(f₃₂ ⊗ χ_{-n}, 1) = c_n² · ϖ / (4√n)`.
* `tunnell_central_value_mod8_eq_3_period`: the same value as `c_n² · Ω / (8√n)`, `Ω = 2ϖ` the real
  period of `y² = x³ − x`.
* `L_twist_eta32_div_L_eta32`: `L(f₃₂ ⊗ χ_{-n}, 1) / L(f₃₂, 1) = c_n² / √n`.
* `tunnell_waldspurger_mod8_eq_3_lemniscate`: `√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1) = c_n² ϖ²/16`.
* `peterssonNorm_eta32_period`: `⟨f₃₂, f₃₂⟩ = Ω²/(32π²)`.
* **`L_congruentCurve_one`**, `L_congruentCurve_one_period`: for the congruent-number curve
  `E_n : y² = x³ − n²x` (`TunnellCongruentNumber.congruentCurve n`, whose `L`-series is that of
  `f₃₂ ⊗ χ_{-n}`), every analytic continuation `F` of its `L`-series to a set containing `1` has
  `F 1 = c_n² · ϖ / (4√n) = c_n² · Ω / (8√n)`.
* `L_congruentCurve_three_one`, `L_congruentCurve_eleven_one`, `L_congruentCurve_nineteen_one`:
  `L(E₃, 1) = ϖ/√3`, `L(E₁₁, 1) = ϖ/√11`, `L(E₁₉, 1) = ϖ/√19`.

The values at `n = 3, 11, 19` are compared with the Dirichlet series in
`scripts/numerics/petersson_norm_32.py`.
-/

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TauTrack.CentralValue32

open TauTrack.GrossZagier
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossProjections
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.GrossZagier.GrossHeightTunnell
open TauTrack.GrossZagier.TunnellWaldspurger
open TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.S56 (E32Q)
open TauTrack.Siegel.Tunnell (tunnellSeries)
open TauCeti.Real

/-- **Tunnell's formula with its constant (`n ≡ 3 (mod 8)`)**: for every squarefree
`n ≡ 3 (mod 8)`, `L(f₃₂ ⊗ χ_{-n}, 1) = c_n² · ϖ / (4√n)`, where `c_n = (tunnellSeries 1).coeff n`
and `ϖ` is the lemniscate constant. -/
theorem tunnell_central_value_mod8_eq_3 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (4 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
  have hTW := tunnell_waldspurger_mod8_eq_3 hn_sq hn8 hD_fund
  rw [peterssonNorm_eta32, centralValue32] at hTW
  have hsqrt : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega)))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hϖ : (lemniscateConstant : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr lemniscateConstant_pos.ne'
  push_cast at hTW ⊢
  field_simp at hTW ⊢
  linear_combination (1 / 4 : ℂ) * hTW


/-- **Tunnell's formula in terms of the real period** `Ω = 2ϖ` of `y² = x³ − x`:
`L(f₃₂ ⊗ χ_{-n}, 1) = c_n² · Ω / (8√n)` for squarefree `n ≡ 3 (mod 8)`. -/
theorem tunnell_central_value_mod8_eq_3_period {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
        ((E32Q.minimalRealPeriod / (8 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
  rw [tunnell_central_value_mod8_eq_3 hn_sq hn8 hD_fund, realPeriod32]
  congr 2
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
  field_simp
  ring

/-- **The quotient of central values**: `L(f₃₂ ⊗ χ_{-n}, 1) / L(f₃₂, 1) = c_n² / √n` for
squarefree `n ≡ 3 (mod 8)`. -/
theorem L_twist_eta32_div_L_eta32 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 /
        ModularForm.L two_pos eta32FormGamma0 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 / (Real.sqrt (n : ℝ) : ℂ) := by
  rw [tunnell_central_value_mod8_eq_3 hn_sq hn8 hD_fund, centralValue32]
  have hsqrt : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega)))
  have hϖ : (lemniscateConstant : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr lemniscateConstant_pos.ne'
  push_cast
  field_simp

/-- **The Tunnell–Waldspurger product with its constant**:
`√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1) = c_n² · ϖ² / 16` for squarefree `n ≡ 3 (mod 8)`. -/
theorem tunnell_waldspurger_mod8_eq_3_lemniscate {n : ℕ} (hn_sq : Squarefree n)
    (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    (Real.sqrt (n : ℝ) : ℂ) * ModularForm.L two_pos eta32FormGamma0 1 *
        ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 * ((lemniscateConstant ^ 2 / 16 : ℝ) : ℂ) := by
  rw [tunnell_waldspurger_mod8_eq_3 hn_sq hn8 hD_fund, peterssonNorm_eta32]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- The Petersson norm in terms of the real period `Ω = 2ϖ` of `y² = x³ − x`:
`⟨f₃₂, f₃₂⟩ = Ω²/(32π²)`. -/
theorem peterssonNorm_eta32_period :
    peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) =
      ((E32Q.minimalRealPeriod ^ 2 / (32 * Real.pi ^ 2) : ℝ) : ℂ) := by
  rw [peterssonNorm_eta32, realPeriod32]
  congr 1
  field_simp
  ring

/-! ### The congruent-number curves `y² = x³ − n²x` -/

/-- **The central value of the congruent-number curve `E_n : y² = x³ − n²x`, squarefree
`n ≡ 3 (mod 8)`**: every analytic continuation `F` of the `L`-series of `congruentCurve n` to a
set containing `1` has `F 1 = c_n² · ϖ / (4√n)`. -/
theorem L_congruentCurve_one {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
      ((lemniscateConstant / (4 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
  have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
  have hD_fund := isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
  rw [eqOn_L_twistChiD_of_isContinuationOn hn_sq hn8 hD_fund hF h₁,
    tunnell_central_value_mod8_eq_3 hn_sq hn8 hD_fund]

/-- The central value of `E_n` in terms of the real period `Ω` of `E₁ : y² = x³ − x`:
`L(E_n, 1) = c_n² · Ω / (8√n)`. -/
theorem L_congruentCurve_one_period {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
      ((E32Q.minimalRealPeriod / (8 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
  have : NeZero (-(n : ℤ)).natAbs := ⟨by simp; omega⟩
  have hD_fund := isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8
  rw [eqOn_L_twistChiD_of_isContinuationOn hn_sq hn8 hD_fund hF h₁,
    tunnell_central_value_mod8_eq_3_period hn_sq hn8 hD_fund]

/-- `L(E₃, 1) = ϖ/√3` for `E₃ : y² = x³ − 9x` (`c₃ = 2`). -/
theorem L_congruentCurve_three_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 3).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((lemniscateConstant / Real.sqrt 3 : ℝ) : ℂ) := by
  rw [L_congruentCurve_one Nat.prime_three.squarefree (by decide) hF h₁,
    coeff_tunnellSeries_one_three]
  push_cast
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  field_simp
  ring

/-- `L(E₁₁, 1) = ϖ/√11` for `E₁₁ : y² = x³ − 121x` (`c₁₁ = −2`). -/
theorem L_congruentCurve_eleven_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 11).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((lemniscateConstant / Real.sqrt 11 : ℝ) : ℂ) := by
  rw [L_congruentCurve_one (by decide : Nat.Prime 11).squarefree (by decide) hF h₁,
    coeff_tunnellSeries_one_eleven]
  push_cast
  have h11 : (Real.sqrt 11 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  field_simp
  ring

/-- `L(E₁₉, 1) = ϖ/√19` for `E₁₉ : y² = x³ − 361x` (`c₁₉ = −2`). -/
theorem L_congruentCurve_nineteen_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 19).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((lemniscateConstant / Real.sqrt 19 : ℝ) : ℂ) := by
  rw [L_congruentCurve_one (by decide : Nat.Prime 19).squarefree (by decide) hF h₁,
    coeff_tunnellSeries_one_nineteen]
  push_cast
  have h19 : (Real.sqrt 19 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  field_simp
  ring

end TauTrack.CentralValue32
