import TauTrack.Linkups.GrossPeriods
import TauTrack.SiegelLevel.Fourier

/-!
# Böcherer's identity for the Yoshida cusp forms, in period form

The Yoshida lifts `yoshidaCusp11Form (Fin 2)` and `yoshidaCusp37bForm (Fin 2)` are nonzero Siegel
cusp forms of degree two (`SiegelLevel.Cusp`, STRUCTURES 1.272) with Fourier coefficients the Gram
counts `yoshidaCoeff11 T`, `yoshidaCoeff37b T` (`SiegelLevel.Fourier`). Böcherer's identity for
them (`BochererBridge.bocherer_central_L_11`, `bocherer_central_L_37b`, STRUCTURES 1.248) reads

  `√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = c_N · ⟨f, f⟩ · a(T_D)²`,

`T_D = principalMatRed D` the principal form of discriminant `D`. The Riemann bilinear relations of
`Linkups.GrossPeriods` remove the Petersson norm and the factor `L(f, 1)`:

  `√|D| · L(f₁₁ ⊗ χ_D, 1) = π · Re w · a₁₁(T_D)²`      (`sqrt_mul_L_twist_eta11_eq_yoshidaCoeff`),
  `√|D| · L(f_b ⊗ χ_D, 1) = 2π · Ω_b · a_b(T_D)²`      (`sqrt_mul_L_twist_cusp37b_eq_yoshidaCoeff`),

for every negative fundamental `D` inert at the level: each twisted central value, times `√|D|`,
is a period of `f` times the square of a Fourier coefficient of a degree-two Siegel cusp form.
`bocherer_yoshidaCusp11Form` and `bocherer_yoshidaCusp37bForm` state this for the forms
themselves. This is Böcherer's conjecture for Yoshida lifts (Böcherer and Schulze-Pillot 1991) in
the normalisation of Birch and Manin.
-/

open Complex
open scoped Real

namespace TauTrack.Linkups.BochererPeriods

open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula TauTrack.GrossZagier.BochererBridge
open TauTrack.GrossZagier.Gross37Twists (omegaB)
open TauTrack.Linkups.GrossPeriods
open TauTrack.Siegel TauTrack.SiegelLevel
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Manin (x)

/-- **Level 11, period form**: `√|D| · L(f₁₁ ⊗ χ_D, 1) = π · Re w · a(T_D)²`, `a` the Fourier
coefficients of the Yoshida lift. -/
theorem sqrt_mul_L_twist_eta11_eq_yoshidaCoeff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      π * ((x 3).re : ℂ) * (yoshidaCoeff11 (principalMatRed D) : ℂ) ^ 2 := by
  have h := bocherer_central_L_11 hD_neg hD_fund hχ11
  have hP := two_pi_mul_peterssonInner_eta11
  apply mul_left_cancel₀ L_eta11_one_ne_zero
  linear_combination h + (π / 5 * (yoshidaCoeff11 (principalMatRed D) : ℂ) ^ 2) * hP

/-- **Level 37 (`37b1`), period form**: `√|D| · L(f_b ⊗ χ_D, 1) = 2π · Ω_b · a(T_D)²`. -/
theorem sqrt_mul_L_twist_cusp37b_eq_yoshidaCoeff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 =
      2 * π * omegaB * (yoshidaCoeff37b (principalMatRed D) : ℂ) ^ 2 := by
  have h := bocherer_central_L_37b hD_neg hD_fund hχ37
  have hP := two_pi_mul_peterssonInner_cusp37b
  apply mul_left_cancel₀ L_cusp37b_one_ne_zero
  linear_combination h + (2 * π / 3 * (yoshidaCoeff37b (principalMatRed D) : ℂ) ^ 2) * hP

/-- **Böcherer's identity for the Siegel cusp form `yoshidaCusp11Form (Fin 2)`**: a nonzero cusp
form of degree two whose Fourier coefficients `a(T)` give every twisted central value of `f₁₁`
inert at 11 as `√|D| · L(f₁₁ ⊗ χ_D, 1) = π · Re w · a(T_D)²`. -/
theorem bocherer_yoshidaCusp11Form :
    (yoshidaCusp11Form (Fin 2)).IsCuspFormAlong fin2EquivSum ∧ yoshidaCusp11Form (Fin 2) ≠ 0 ∧
    (∀ Z : SiegelUpperHalfSpace (Fin 2), HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
        (yoshidaCoeff11 T : ℂ) * cexp (π * I * fpair T Z.1)) (yoshidaCusp11Form (Fin 2) Z)) ∧
    ∀ {D : ℤ} [NeZero D.natAbs], D < 0 → ∀ hD_fund : Int.IsFundamentalDiscr D,
      chiD hD_fund (11 : ZMod D.natAbs) = -1 →
      (Real.sqrt (D.natAbs : ℝ) : ℂ) *
          ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
        π * ((x 3).re : ℂ) * (yoshidaCoeff11 (principalMatRed D) : ℂ) ^ 2 :=
  ⟨yoshidaCusp11Form_fin_two_isCuspForm, yoshidaCusp11Form_fin_two_ne_zero,
    hasSum_yoshidaCusp11Form, fun hD_neg hD_fund hχ ↦
      sqrt_mul_L_twist_eta11_eq_yoshidaCoeff hD_neg hD_fund hχ⟩

/-- **Böcherer's identity for the Siegel cusp form `yoshidaCusp37bForm (Fin 2)`**:
`√|D| · L(f_b ⊗ χ_D, 1) = 2π · Ω_b · a(T_D)²` for every negative fundamental `D` inert at 37. -/
theorem bocherer_yoshidaCusp37bForm :
    (yoshidaCusp37bForm (Fin 2)).IsCuspFormAlong fin2EquivSum ∧ yoshidaCusp37bForm (Fin 2) ≠ 0 ∧
    (∀ Z : SiegelUpperHalfSpace (Fin 2), HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
        (yoshidaCoeff37b T : ℂ) * cexp (π * I * fpair T Z.1)) (yoshidaCusp37bForm (Fin 2) Z)) ∧
    ∀ {D : ℤ} [NeZero D.natAbs], D < 0 → ∀ hD_fund : Int.IsFundamentalDiscr D,
      chiD hD_fund (37 : ZMod D.natAbs) = -1 →
      (Real.sqrt (D.natAbs : ℝ) : ℂ) *
          ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 =
        2 * π * omegaB * (yoshidaCoeff37b (principalMatRed D) : ℂ) ^ 2 :=
  ⟨yoshidaCusp37bForm_fin_two_isCuspForm, yoshidaCusp37bForm_fin_two_ne_zero,
    hasSum_yoshidaCusp37bForm, fun hD_neg hD_fund hχ ↦
      sqrt_mul_L_twist_cusp37b_eq_yoshidaCoeff hD_neg hD_fund hχ⟩

end TauTrack.Linkups.BochererPeriods
