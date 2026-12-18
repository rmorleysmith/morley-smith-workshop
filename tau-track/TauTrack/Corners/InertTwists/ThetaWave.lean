/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Laplace.ThetaHeat
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# A regularized free Schrödinger wave on the circle

The line τ = −t + iε stays in the upper half-plane for ε > 0.
Both time and space are real variables. The normalization of the Hamiltonian
comes from the period-one spatial coordinate in the Jacobi theta series.
-/

noncomputable section

namespace TauTrack.Corners.InertTwists

open Complex Real

def thetaWave (ε t x : ℝ) : ℂ := jacobiTheta₂ x (-(t : ℂ) + I * ε)

theorem thetaWave_space_period (ε t : ℝ) : Function.Periodic (thetaWave ε t) 1 := by
  intro x
  simp only [thetaWave, ofReal_add, ofReal_one, jacobiTheta₂_add_left]

theorem thetaWave_time_period (ε x : ℝ) :
    Function.Periodic (fun t => thetaWave ε t x) 2 := by
  intro t
  dsimp [thetaWave]
  rw [← jacobiTheta₂_add_right x (-((↑(t + 2 : ℝ)) : ℂ) + I * ε)]
  push_cast
  congr 1
  ring

private theorem thetaWave_space_second {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    iteratedDeriv 2 (thetaWave ε t) x =
      4 * π * I * deriv (jacobiTheta₂ x) (-(t : ℂ) + I * ε) := by
  let τ : ℂ := -(t : ℂ) + I * ε
  have hτ : 0 < τ.im := by simpa [τ] using hε
  let f := fun w : ℂ => jacobiTheta₂ w τ
  have hf : Differentiable ℂ f := fun z => differentiableAt_jacobiTheta₂_fst z hτ
  have h₁ : deriv (thetaWave ε t) = fun y : ℝ => deriv f y :=
    funext fun y => (hf (y : ℂ)).hasDerivAt.comp_ofReal.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h₁, (hf.deriv (x : ℂ)).hasDerivAt.comp_ofReal.deriv]
  simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
    iteratedDeriv_two_jacobiTheta₂ x hτ

theorem hasDerivAt_thetaWave_time {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    HasDerivAt (fun s : ℝ => thetaWave ε s x)
      (-deriv (jacobiTheta₂ x) (-(t : ℂ) + I * ε)) t := by
  have hτ : 0 < (-(t : ℂ) + I * ε).im := by simpa using hε
  have hg := ((hasDerivAt_id (t : ℂ)).neg.add_const (I * ε))
  have hf := (differentiableAt_jacobiTheta₂_snd x hτ).hasDerivAt
  simpa [Function.comp_def, thetaWave] using (hf.comp (t : ℂ) hg).comp_ofReal

/-- Free Schrödinger evolution at every positive smoothing scale. -/
theorem thetaWave_schrodinger {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    I * deriv (fun s : ℝ => thetaWave ε s x) t =
      -(iteratedDeriv 2 (thetaWave ε t) x) / (4 * π) := by
  rw [(hasDerivAt_thetaWave_time hε t x).deriv, thetaWave_space_second hε]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The n-th spatial Fourier mode of the regularized solution. -/
def thetaWaveMode (n : ℤ) (ε t x : ℝ) : ℂ :=
  jacobiTheta₂_term n x (-(t : ℂ) + I * ε)

theorem hasSum_thetaWaveMode {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    HasSum (fun n => thetaWaveMode n ε t x) (thetaWave ε t x) :=
  hasSum_jacobiTheta₂_term x (τ := -(t : ℂ) + I * ε) (by simpa using hε)

/-- Translations act by a character with spatial frequency n and energy πn². -/
theorem thetaWaveMode_translate (n : ℤ) (ε t x s y : ℝ) :
    thetaWaveMode n ε (t + s) (x + y) =
      thetaWaveMode n ε t x * cexp (2 * π * I * n * y - π * I * n ^ 2 * s) := by
  unfold thetaWaveMode jacobiTheta₂_term
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Every mode retains its Gaussian amplitude under all space-time translations. -/
theorem norm_thetaWaveMode (n : ℤ) (ε t x : ℝ) :
    ‖thetaWaveMode n ε t x‖ = rexp (-π * n ^ 2 * ε) := by
  simp [thetaWaveMode, norm_jacobiTheta₂_term]

end TauTrack.Corners.InertTwists
