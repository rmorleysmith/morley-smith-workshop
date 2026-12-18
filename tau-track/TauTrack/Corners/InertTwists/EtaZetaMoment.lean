/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.EtaMoment
import TauTrack.S73.ZetaBridge
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable

/-!
# The Euler logarithmic derivative of η² and the opposite shear moments

With q = exp(2πiτ), take the logarithmic derivative with respect to τ and
divide by 2πi. Mathlib supplies the analytic formula and Fourier expansion.
The value of ζ at −1 uses the Bernoulli computation in S73/ZetaBridge.
The shear identity here compares the scalar normalizations at length 12.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists

open Complex ModularForm EisensteinSeries TauTrack.Tones
open UpperHalfPlane hiding I σ
open scoped Real ArithmeticFunction.sigma

/-- q d/dq log(η²), defined on the upper half-plane without choosing
a branch of the complex logarithm. -/
def etaSqEuler (τ : ℍ) : ℂ :=
  logDeriv (fun z : ℂ => ModularForm.eta z ^ 2) (τ : ℂ) / (2 * π * I)

theorem etaSqEuler_eq_zeta (τ : ℍ) :
    etaSqEuler τ = -riemannZeta (-1) * E2 τ := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [etaSqEuler, logDeriv_fun_pow (differentiableAt_eta_of_mem_upperHalfPlaneSet τ.coe_im_pos),
    logDeriv_eta_eq_E2, TauTrack.S73.ZetaBridge.zeta_neg_one]
  push_cast
  field_simp

theorem etaSqEuler_q_expansion (τ : ℍ) :
    etaSqEuler τ = -riemannZeta (-1) -
      2 * ∑' n : ℕ+, σ 1 n * cexp (2 * π * I * (τ : ℂ)) ^ (n : ℕ) := by
  rw [etaSqEuler_eq_zeta, E2_eq_tsum_cexp, TauTrack.S73.ZetaBridge.zeta_neg_one]
  ring

/-- A convergent series, with the constant term isolated at n = 0. -/
theorem hasSum_etaSqEuler (τ : ℍ) :
    HasSum (fun n : ℕ =>
      (if n = 0 then -riemannZeta (-1) else -2 * σ 1 n : ℂ) *
        cexp (2 * π * I * (τ : ℂ)) ^ n) (etaSqEuler τ) := by
  rw [etaSqEuler_eq_zeta]
  refine (hasSum_qExpansion_E2 τ).mul_left (-riemannZeta (-1)) |>.congr_fun ?_
  intro n
  rw [smul_eq_mul, TauTrack.S73.ZetaBridge.zeta_neg_one]
  split <;> ring

theorem shear_pair_zeta (a : ℤ) (ha : ¬ 12 ∣ a) :
    (normMoment 12 (etaChar (pencilShear a)) + normMoment 12 (etaChar (pencilShear (-a)))) *
      riemannZeta (-1) = 1 := by
  rw [shear_moment_reversal a ha, TauTrack.S73.ZetaBridge.zeta_neg_one]
  norm_num

/-- The sum of the two nontrivial length-12 moments, times the
normalized logarithmic derivative, recovers −E₂. -/
theorem shear_pair_mul_etaSqEuler (a : ℤ) (ha : ¬ 12 ∣ a) (τ : ℍ) :
    (normMoment 12 (etaChar (pencilShear a)) + normMoment 12 (etaChar (pencilShear (-a)))) *
      etaSqEuler τ = -E2 τ := by
  rw [shear_moment_reversal a ha, etaSqEuler_eq_zeta, TauTrack.S73.ZetaBridge.zeta_neg_one]
  ring

end TauTrack.Corners.InertTwists
