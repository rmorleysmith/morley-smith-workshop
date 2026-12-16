/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Corners.Trace.CuspSpace
import TauTrack.Corners.Trace.Equilibria
import TauTrack.Corners.Trace.Level11
import TauTrack.Corners.Trace.Level17
import TauTrack.Corners.Trace.Level19
import TauTrack.Corners.Trace.Level43
import TauTrack.Corners.Trace.Level53
import TauTrack.Corners.Trace.Level61
import TauTrack.Corners.Trace.Level67
import TauTrack.Corners.Trace.Level73
import TauTrack.Corners.Trace.Level89
import TauTrack.Corners.Trace.Level109
import TauTrack.Corners.Trace.Level113
import TauTrack.Corners.Trace.Level163
import TauTrack.Corners.Trace.Level197

/-!
# The trace on the cusp hyperplane as shapes minus equilibrium, at thirteen levels

For each TernarySplit level `p` and `m ≠ 0`, `hyperTrace{p} m` is the trace of the Brandt matrix `brandt{p} m` on
the cusp hyperplane `{v : Σ_i v_i/w_i = 0}` (`CuspSpace.lean`). `hyperTrace{p}_eq`: **for `1 ≤ m ≤ 120` prime to
`p`, `tr(B(m) | cusp hyperplane) = (p − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_p(4m − s²) − σ(m)`**: the sum of the
eigenvalues of the fluctuations is a count of CM shapes minus the equilibrium. Under Eichler (1973) and
Jacquet–Langlands this is `tr(T_m | S₂(Γ₀(p)))`, the sum of `a_m` over the newforms of level `p`; at 11, 17, 19
(one newform) the corpus identification gives `CuspTrace.lean`.
-/

namespace TauTrack.Corners.Trace

open TauTrack.TernarySplit TauTrack.TernarySplit.ThetaBrandt

section Level11

open TauTrack.TernarySplit.Q11

theorem w11_ne_zero (i : Fin 2) : (w11 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta11.w_pos i).ne'

/-- The trace of `brandt11 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace11 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt11 m) (fun i ↦ (w11 i : ℚ)) w11_ne_zero (brandt11_balance hm)
    (brandt11_row_sum hm)

/-- **The cusp-hyperplane trace at level 11**: for `1 ≤ m ≤ 120` prime to 11, it is
`(11 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_11(4m − s²) − σ(m)`. -/
theorem hyperTrace11_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 11 ∣ m) :
    hyperTrace11 hm.ne' = shapeSide 11 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt11 m) (fun i ↦ (w11 i : ℚ)) w11_ne_zero
    (brandt11_balance hm.ne') (brandt11_row_sum hm.ne') (by rw [mass_w11]; norm_num)
  rw [trace_brandt11 hm hM hpm] at h
  have hs : (sigmaN 11 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace11]
  linarith [hs]

end Level11

section Level17

open TauTrack.TernarySplit.Q17

theorem w17_ne_zero (i : Fin 2) : (w17 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta17.w_pos i).ne'

/-- The trace of `brandt17 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace17 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt17 m) (fun i ↦ (w17 i : ℚ)) w17_ne_zero (brandt17_balance hm)
    (brandt17_row_sum hm)

/-- **The cusp-hyperplane trace at level 17**: for `1 ≤ m ≤ 120` prime to 17, it is
`(17 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_17(4m − s²) − σ(m)`. -/
theorem hyperTrace17_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 17 ∣ m) :
    hyperTrace17 hm.ne' = shapeSide 17 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt17 m) (fun i ↦ (w17 i : ℚ)) w17_ne_zero
    (brandt17_balance hm.ne') (brandt17_row_sum hm.ne') (by rw [mass_w17]; norm_num)
  rw [trace_brandt17 hm hM hpm] at h
  have hs : (sigmaN 17 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace17]
  linarith [hs]

end Level17

section Level19

open TauTrack.TernarySplit.Q19

theorem w19_ne_zero (i : Fin 2) : (w19 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta19.w_pos i).ne'

/-- The trace of `brandt19 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace19 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt19 m) (fun i ↦ (w19 i : ℚ)) w19_ne_zero (brandt19_balance hm)
    (brandt19_row_sum hm)

/-- **The cusp-hyperplane trace at level 19**: for `1 ≤ m ≤ 120` prime to 19, it is
`(19 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_19(4m − s²) − σ(m)`. -/
theorem hyperTrace19_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 19 ∣ m) :
    hyperTrace19 hm.ne' = shapeSide 19 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt19 m) (fun i ↦ (w19 i : ℚ)) w19_ne_zero
    (brandt19_balance hm.ne') (brandt19_row_sum hm.ne') (by rw [mass_w19]; norm_num)
  rw [trace_brandt19 hm hM hpm] at h
  have hs : (sigmaN 19 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace19]
  linarith [hs]

end Level19

section Level43

open TauTrack.TernarySplit.Q43

theorem w43_ne_zero (i : Fin 4) : (w43 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta43.w_pos i).ne'

/-- The trace of `brandt43 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace43 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt43 m) (fun i ↦ (w43 i : ℚ)) w43_ne_zero (brandt43_balance hm)
    (brandt43_row_sum hm)

/-- **The cusp-hyperplane trace at level 43**: for `1 ≤ m ≤ 120` prime to 43, it is
`(43 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_43(4m − s²) − σ(m)`. -/
theorem hyperTrace43_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 43 ∣ m) :
    hyperTrace43 hm.ne' = shapeSide 43 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt43 m) (fun i ↦ (w43 i : ℚ)) w43_ne_zero
    (brandt43_balance hm.ne') (brandt43_row_sum hm.ne') (by rw [mass_w43]; norm_num)
  rw [trace_brandt43 hm hM hpm] at h
  have hs : (sigmaN 43 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace43]
  linarith [hs]

end Level43

section Level53

open TauTrack.TernarySplit.Q53

theorem w53_ne_zero (i : Fin 5) : (w53 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta53.w_pos i).ne'

/-- The trace of `brandt53 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace53 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt53 m) (fun i ↦ (w53 i : ℚ)) w53_ne_zero (brandt53_balance hm)
    (brandt53_row_sum hm)

/-- **The cusp-hyperplane trace at level 53**: for `1 ≤ m ≤ 120` prime to 53, it is
`(53 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_53(4m − s²) − σ(m)`. -/
theorem hyperTrace53_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 53 ∣ m) :
    hyperTrace53 hm.ne' = shapeSide 53 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt53 m) (fun i ↦ (w53 i : ℚ)) w53_ne_zero
    (brandt53_balance hm.ne') (brandt53_row_sum hm.ne') (by rw [mass_w53]; norm_num)
  rw [trace_brandt53 hm hM hpm] at h
  have hs : (sigmaN 53 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace53]
  linarith [hs]

end Level53

section Level61

open TauTrack.TernarySplit.Q61

theorem w61_ne_zero (i : Fin 5) : (w61 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta61.w_pos i).ne'

/-- The trace of `brandt61 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace61 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt61 m) (fun i ↦ (w61 i : ℚ)) w61_ne_zero (brandt61_balance hm)
    (brandt61_row_sum hm)

/-- **The cusp-hyperplane trace at level 61**: for `1 ≤ m ≤ 120` prime to 61, it is
`(61 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_61(4m − s²) − σ(m)`. -/
theorem hyperTrace61_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 61 ∣ m) :
    hyperTrace61 hm.ne' = shapeSide 61 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt61 m) (fun i ↦ (w61 i : ℚ)) w61_ne_zero
    (brandt61_balance hm.ne') (brandt61_row_sum hm.ne') (by rw [mass_w61]; norm_num)
  rw [trace_brandt61 hm hM hpm] at h
  have hs : (sigmaN 61 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace61]
  linarith [hs]

end Level61

section Level67

open TauTrack.TernarySplit.Q67

theorem w67_ne_zero (i : Fin 6) : (w67 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta67.w_pos i).ne'

/-- The trace of `brandt67 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace67 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt67 m) (fun i ↦ (w67 i : ℚ)) w67_ne_zero (brandt67_balance hm)
    (brandt67_row_sum hm)

/-- **The cusp-hyperplane trace at level 67**: for `1 ≤ m ≤ 120` prime to 67, it is
`(67 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_67(4m − s²) − σ(m)`. -/
theorem hyperTrace67_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 67 ∣ m) :
    hyperTrace67 hm.ne' = shapeSide 67 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt67 m) (fun i ↦ (w67 i : ℚ)) w67_ne_zero
    (brandt67_balance hm.ne') (brandt67_row_sum hm.ne') (by rw [mass_w67]; norm_num)
  rw [trace_brandt67 hm hM hpm] at h
  have hs : (sigmaN 67 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace67]
  linarith [hs]

end Level67

section Level73

open TauTrack.TernarySplit.Q73

theorem w73_ne_zero (i : Fin 6) : (w73 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta73.w_pos i).ne'

/-- The trace of `brandt73 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace73 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt73 m) (fun i ↦ (w73 i : ℚ)) w73_ne_zero (brandt73_balance hm)
    (brandt73_row_sum hm)

/-- **The cusp-hyperplane trace at level 73**: for `1 ≤ m ≤ 120` prime to 73, it is
`(73 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_73(4m − s²) − σ(m)`. -/
theorem hyperTrace73_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 73 ∣ m) :
    hyperTrace73 hm.ne' = shapeSide 73 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt73 m) (fun i ↦ (w73 i : ℚ)) w73_ne_zero
    (brandt73_balance hm.ne') (brandt73_row_sum hm.ne') (by rw [mass_w73]; norm_num)
  rw [trace_brandt73 hm hM hpm] at h
  have hs : (sigmaN 73 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace73]
  linarith [hs]

end Level73

section Level89

open TauTrack.TernarySplit.Q89

theorem w89_ne_zero (i : Fin 8) : (w89 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta89.w_pos i).ne'

/-- The trace of `brandt89 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace89 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt89 m) (fun i ↦ (w89 i : ℚ)) w89_ne_zero (brandt89_balance hm)
    (brandt89_row_sum hm)

/-- **The cusp-hyperplane trace at level 89**: for `1 ≤ m ≤ 120` prime to 89, it is
`(89 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_89(4m − s²) − σ(m)`. -/
theorem hyperTrace89_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 89 ∣ m) :
    hyperTrace89 hm.ne' = shapeSide 89 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt89 m) (fun i ↦ (w89 i : ℚ)) w89_ne_zero
    (brandt89_balance hm.ne') (brandt89_row_sum hm.ne') (by rw [mass_w89]; norm_num)
  rw [trace_brandt89 hm hM hpm] at h
  have hs : (sigmaN 89 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace89]
  linarith [hs]

end Level89

section Level109

open TauTrack.TernarySplit.Q109

theorem w109_ne_zero (i : Fin 9) : (w109 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta109.w_pos i).ne'

/-- The trace of `brandt109 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace109 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt109 m) (fun i ↦ (w109 i : ℚ)) w109_ne_zero (brandt109_balance hm)
    (brandt109_row_sum hm)

/-- **The cusp-hyperplane trace at level 109**: for `1 ≤ m ≤ 120` prime to 109, it is
`(109 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_109(4m − s²) − σ(m)`. -/
theorem hyperTrace109_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 109 ∣ m) :
    hyperTrace109 hm.ne' = shapeSide 109 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt109 m) (fun i ↦ (w109 i : ℚ)) w109_ne_zero
    (brandt109_balance hm.ne') (brandt109_row_sum hm.ne') (by rw [mass_w109]; norm_num)
  rw [trace_brandt109 hm hM hpm] at h
  have hs : (sigmaN 109 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace109]
  linarith [hs]

end Level109

section Level113

open TauTrack.TernarySplit.Q113

theorem w113_ne_zero (i : Fin 10) : (w113 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta113.w_pos i).ne'

/-- The trace of `brandt113 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace113 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt113 m) (fun i ↦ (w113 i : ℚ)) w113_ne_zero (brandt113_balance hm)
    (brandt113_row_sum hm)

/-- **The cusp-hyperplane trace at level 113**: for `1 ≤ m ≤ 120` prime to 113, it is
`(113 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_113(4m − s²) − σ(m)`. -/
theorem hyperTrace113_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 113 ∣ m) :
    hyperTrace113 hm.ne' = shapeSide 113 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt113 m) (fun i ↦ (w113 i : ℚ)) w113_ne_zero
    (brandt113_balance hm.ne') (brandt113_row_sum hm.ne') (by rw [mass_w113]; norm_num)
  rw [trace_brandt113 hm hM hpm] at h
  have hs : (sigmaN 113 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace113]
  linarith [hs]

end Level113

section Level163

open TauTrack.TernarySplit.Q163

theorem w163_ne_zero (i : Fin 14) : (w163 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta163.w_pos i).ne'

/-- The trace of `brandt163 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace163 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt163 m) (fun i ↦ (w163 i : ℚ)) w163_ne_zero (brandt163_balance hm)
    (brandt163_row_sum hm)

/-- **The cusp-hyperplane trace at level 163**: for `1 ≤ m ≤ 120` prime to 163, it is
`(163 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_163(4m − s²) − σ(m)`. -/
theorem hyperTrace163_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 163 ∣ m) :
    hyperTrace163 hm.ne' = shapeSide 163 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt163 m) (fun i ↦ (w163 i : ℚ)) w163_ne_zero
    (brandt163_balance hm.ne') (brandt163_row_sum hm.ne') (by rw [mass_w163]; norm_num)
  rw [trace_brandt163 hm hM hpm] at h
  have hs : (sigmaN 163 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace163]
  linarith [hs]

end Level163

section Level197

open TauTrack.TernarySplit.Q197

theorem w197_ne_zero (i : Fin 17) : (w197 i : ℚ) ≠ 0 := by
  exact_mod_cast (brandtTheta197.w_pos i).ne'

/-- The trace of `brandt197 m` on the cusp hyperplane, `m ≠ 0`. -/
noncomputable def hyperTrace197 {m : ℕ} (hm : m ≠ 0) : ℚ :=
  cuspTrace (brandt197 m) (fun i ↦ (w197 i : ℚ)) w197_ne_zero (brandt197_balance hm)
    (brandt197_row_sum hm)

/-- **The cusp-hyperplane trace at level 197**: for `1 ≤ m ≤ 120` prime to 197, it is
`(197 − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_197(4m − s²) − σ(m)`. -/
theorem hyperTrace197_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 120) (hpm : ¬ 197 ∣ m) :
    hyperTrace197 hm.ne' = shapeSide 197 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := trace_eq_add_cuspTrace (brandt197 m) (fun i ↦ (w197 i : ℚ)) w197_ne_zero
    (brandt197_balance hm.ne') (brandt197_row_sum hm.ne') (by rw [mass_w197]; norm_num)
  rw [trace_brandt197 hm hM hpm] at h
  have hs : (sigmaN 197 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  rw [hyperTrace197]
  linarith [hs]

end Level197

end TauTrack.Corners.Trace
