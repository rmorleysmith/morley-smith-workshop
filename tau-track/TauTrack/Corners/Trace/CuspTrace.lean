/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Corners.Trace.Equilibria
import TauTrack.Corners.Trace.Level11
import TauTrack.Corners.Trace.Level17
import TauTrack.Corners.Trace.Level19

/-!
# The coefficients of the curves of conductor 11, 17, 19 as shapes minus equilibrium

At `p = 11, 17, 19` there are two classes of maximal orders and one newform. The Brandt matrix `B(m)` has the
constant vector (eigenvalue `σ_p(m)`, the equilibrium) and the curve's vector `φ = w·ψ` (eigenvalue `a_m(E)`,
the fluctuation), so `tr B(m) = σ_p(m) + a_m(E)` for every `m ≥ 1` (`trace_brandt{p}_eq_sigma_add`). With
Eichler's trace formula (`trace_brandt{p}`):

* `coeff{p}_eq_shapes`: **`a_m(E) = (p − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_p(4m − s²) − σ(m)`** for
  `1 ≤ m ≤ 120` prime to `p`: the coefficient of the curve is a weighted count of CM shapes minus the
  equilibrium (Eichler 1955, 1973; Eichler–Selberg).
-/

namespace TauTrack.Corners.Trace

open TauTrack.TernarySplit TauTrack.TernarySplit.ThetaBrandt

section Level11

open TauTrack.TernarySplit.Q11

/-- **`tr B(m) = σ_11(m) + a_m(E)`** for every `m ≥ 1`, `E` = 11a. -/
theorem trace_brandt11_eq_sigma_add {m : ℕ} (hm : m ≠ 0) :
    (brandt11 m).trace = (sigmaN 11 m : ℚ) + ((TauTrack.S48.E11Q.LFunction m : ℤ) : ℚ) :=
  trace_fin_two_of_eigen (brandt11 m) (brandt11_row_sum hm) (brandt11_mulVec_LFunction11_0 m)
    (by norm_num [phi11_0, w11, psi11_0])

/-- **The coefficients of 11a as shapes minus equilibrium**: for `1 ≤ m ≤ 120` prime to 11,
`a_m(E) = (11 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_11(4m − s²) − σ(m)`. -/
theorem coeff11_eq_shapes {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 11 ∣ m) :
    ((TauTrack.S48.E11Q.LFunction m : ℤ) : ℚ) = shapeSide 11 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_brandt11 hm hM hpm
  rw [trace_brandt11_eq_sigma_add hm.ne'] at h
  have hs : (sigmaN 11 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hs] at h
  linarith

end Level11

section Level17

open TauTrack.TernarySplit.Q17

/-- **`tr B(m) = σ_17(m) + a_m(E)`** for every `m ≥ 1`, `E` = 17a. -/
theorem trace_brandt17_eq_sigma_add {m : ℕ} (hm : m ≠ 0) :
    (brandt17 m).trace = (sigmaN 17 m : ℚ) + ((TauTrack.BSDLadder.Level17.E17Q.LFunction m : ℤ) : ℚ) :=
  trace_fin_two_of_eigen (brandt17 m) (brandt17_row_sum hm) (brandt17_mulVec_LFunction17_0 m)
    (by norm_num [phi17_0, w17, psi17_0])

/-- **The coefficients of 17a as shapes minus equilibrium**: for `1 ≤ m ≤ 120` prime to 17,
`a_m(E) = (17 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_17(4m − s²) − σ(m)`. -/
theorem coeff17_eq_shapes {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 17 ∣ m) :
    ((TauTrack.BSDLadder.Level17.E17Q.LFunction m : ℤ) : ℚ) = shapeSide 17 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_brandt17 hm hM hpm
  rw [trace_brandt17_eq_sigma_add hm.ne'] at h
  have hs : (sigmaN 17 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hs] at h
  linarith

end Level17

section Level19

open TauTrack.TernarySplit.Q19

/-- **`tr B(m) = σ_19(m) + a_m(E)`** for every `m ≥ 1`, `E` = 19a. -/
theorem trace_brandt19_eq_sigma_add {m : ℕ} (hm : m ≠ 0) :
    (brandt19 m).trace = (sigmaN 19 m : ℚ) + ((TauTrack.BSDLadder.Level19.E19Q.LFunction m : ℤ) : ℚ) :=
  trace_fin_two_of_eigen (brandt19 m) (brandt19_row_sum hm) (brandt19_mulVec_LFunction19_0 m)
    (by norm_num [phi19_0, w19, psi19_0])

/-- **The coefficients of 19a as shapes minus equilibrium**: for `1 ≤ m ≤ 120` prime to 19,
`a_m(E) = (19 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_19(4m − s²) − σ(m)`. -/
theorem coeff19_eq_shapes {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 19 ∣ m) :
    ((TauTrack.BSDLadder.Level19.E19Q.LFunction m : ℤ) : ℚ) = shapeSide 19 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_brandt19 hm hM hpm
  rw [trace_brandt19_eq_sigma_add hm.ne'] at h
  have hs : (sigmaN 19 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hs] at h
  linarith

end Level19

end TauTrack.Corners.Trace
