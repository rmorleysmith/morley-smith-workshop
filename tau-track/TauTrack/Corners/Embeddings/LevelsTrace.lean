import TauTrack.Corners.Embeddings.GeneralTrace
import TauTrack.MassFormula.UniformLevels
import TauTrack.Corners.Trace.Equilibria

/-!
# Eichler's trace formula and cusp-hyperplane traces at all thirteen `TernarySplit` levels

Instantiates `GeneralTrace.trace_diag_eq_shapeSide` at all thirteen prime levels of `TernarySplit/`
(`p ∈ {11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197}`) for **every** `m ≥ 1`, removing
the finite bound `m ≤ 120` of `Corners/Trace/Level{p}.lean`, `CuspHyperplane.lean`, and
`CuspTrace.lean`:

* `trace_brandt{p}_all`: **`(brandt{p} m).trace = Corners.Trace.shapeSide p m`** for every `0 < m`.
* `cuspTrace_brandt{p}_eq_sigmaN` and `cuspTrace_brandt{p}_eq_all`: the trace of `brandt{p} m` on
  the cusp hyperplane `{v : ∑ i, v_i / w_i = 0}` equals `shapeSide p m − σ_p(m)` for every `0 < m`,
  and `shapeSide p m − σ(m)` whenever `p ∤ m`.
* `coeff11_eq_shapes_all`, `coeff17_eq_shapes_all`, `coeff19_eq_shapes_all`: for `E ∈ {11a, 17a, 19a}`
  and every `0 < m` with `p ∤ m`, `a_m(E) = shapeSide p m − σ(m)` (and `shapeSide p m − σ_p(m)` for
  every `0 < m`).

Classical (recalled): M. Eichler (1955, 1973); B. Gross (1987), §1. No novelty is claimed.
-/

open Finset Matrix

namespace TauTrack.Corners.Embeddings

open TauTrack.TernarySplit TauTrack.TernarySplit.ThetaBrandt
open TauTrack.MassFormula TauTrack.Corners.Trace

private theorem cuspTrace_of_trace_eq {h p m : ℕ} {B : Matrix (Fin h) (Fin h) ℚ} {w : Fin h → ℕ}
    (hw : ∀ i, (w i : ℚ) ≠ 0) (hbal : ∀ i j, (w j : ℚ) * B i j = (w i : ℚ) * B j i)
    (hrow : ∀ i, ∑ j, B i j = (sigmaN p m : ℚ)) (hM : ∑ i, (1 : ℚ) / w i ≠ 0)
    (htr : B.trace = Corners.Trace.shapeSide p m) :
    cuspTrace B (fun i ↦ (w i : ℚ)) hw hbal hrow =
      Corners.Trace.shapeSide p m - (sigmaN p m : ℚ) := by
  have h := trace_eq_add_cuspTrace B (fun i ↦ (w i : ℚ)) hw hbal hrow hM
  rw [htr] at h
  linarith

private theorem cuspTrace_of_trace_eq_not_dvd {h p m : ℕ} {B : Matrix (Fin h) (Fin h) ℚ}
    {w : Fin h → ℕ} (hpm : ¬ p ∣ m) (hw : ∀ i, (w i : ℚ) ≠ 0)
    (hbal : ∀ i j, (w j : ℚ) * B i j = (w i : ℚ) * B j i)
    (hrow : ∀ i, ∑ j, B i j = (sigmaN p m : ℚ)) (hM : ∑ i, (1 : ℚ) / w i ≠ 0)
    (htr : B.trace = Corners.Trace.shapeSide p m) :
    cuspTrace B (fun i ↦ (w i : ℚ)) hw hbal hrow =
      Corners.Trace.shapeSide p m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := cuspTrace_of_trace_eq hw hbal hrow hM htr
  have hs : (sigmaN p m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  linarith

/-! ## Level 11 -/

section Level11

open TauTrack.TernarySplit.Q11

/-- **Eichler's trace formula at level 11 for every `m > 0`**: `(brandt11 m).trace = shapeSide 11 m`. -/
theorem trace_brandt11_all {m : ℕ} (hm : 0 < m) :
    (brandt11 m).trace = Corners.Trace.shapeSide 11 m := by
  rw [← trace_diag_eq_shapeSide Level11.classList11 hm]
  simp [Matrix.trace, Matrix.diag, brandt11, Level11.classList11, qglueAll11_L]

theorem cuspTrace_brandt11_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt11 m) (fun i ↦ (w11 i : ℚ)) (classList_w_ne_zero Level11.classList11)
        (brandt11_balance hm.ne') (brandt11_row_sum hm.ne') =
      Corners.Trace.shapeSide 11 m - (sigmaN 11 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w11]; norm_num) (trace_brandt11_all hm)

theorem cuspTrace_brandt11_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 11 ∣ m) :
    cuspTrace (brandt11 m) (fun i ↦ (w11 i : ℚ)) (classList_w_ne_zero Level11.classList11)
        (brandt11_balance hm.ne') (brandt11_row_sum hm.ne') =
      Corners.Trace.shapeSide 11 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w11]; norm_num) (trace_brandt11_all hm)

/-- **The coefficients of 11a as shapes minus equilibrium, for every `m > 0`**. -/
theorem coeff11_eq_shapes_sigmaN {m : ℕ} (hm : 0 < m) :
    ((TauTrack.S48.E11Q.LFunction m : ℤ) : ℚ) =
      Corners.Trace.shapeSide 11 m - (sigmaN 11 m : ℚ) := by
  have h1 := trace_fin_two_of_eigen (brandt11 m) (brandt11_row_sum hm.ne')
    (brandt11_mulVec_LFunction11_0 m) (by norm_num [phi11_0, w11, psi11_0])
  rw [trace_brandt11_all hm] at h1
  linarith

/-- **The coefficients of 11a as shapes minus `σ(m)`, for every `m > 0` prime to 11**. -/
theorem coeff11_eq_shapes_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 11 ∣ m) :
    ((TauTrack.S48.E11Q.LFunction m : ℤ) : ℚ) =
      Corners.Trace.shapeSide 11 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := coeff11_eq_shapes_sigmaN hm
  have hs : (sigmaN 11 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  linarith

end Level11

/-! ## Level 17 -/

section Level17

open TauTrack.TernarySplit.Q17

/-- **Eichler's trace formula at level 17 for every `m > 0`**: `(brandt17 m).trace = shapeSide 17 m`. -/
theorem trace_brandt17_all {m : ℕ} (hm : 0 < m) :
    (brandt17 m).trace = Corners.Trace.shapeSide 17 m := by
  rw [← trace_diag_eq_shapeSide Level17.classList17 hm]
  simp [Matrix.trace, Matrix.diag, brandt17, Level17.classList17, qglueAll17_L]

theorem cuspTrace_brandt17_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt17 m) (fun i ↦ (w17 i : ℚ)) (classList_w_ne_zero Level17.classList17)
        (brandt17_balance hm.ne') (brandt17_row_sum hm.ne') =
      Corners.Trace.shapeSide 17 m - (sigmaN 17 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w17]; norm_num) (trace_brandt17_all hm)

theorem cuspTrace_brandt17_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 17 ∣ m) :
    cuspTrace (brandt17 m) (fun i ↦ (w17 i : ℚ)) (classList_w_ne_zero Level17.classList17)
        (brandt17_balance hm.ne') (brandt17_row_sum hm.ne') =
      Corners.Trace.shapeSide 17 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w17]; norm_num) (trace_brandt17_all hm)

/-- **The coefficients of 17a as shapes minus equilibrium, for every `m > 0`**. -/
theorem coeff17_eq_shapes_sigmaN {m : ℕ} (hm : 0 < m) :
    ((TauTrack.BSDLadder.Level17.E17Q.LFunction m : ℤ) : ℚ) =
      Corners.Trace.shapeSide 17 m - (sigmaN 17 m : ℚ) := by
  have h1 := trace_fin_two_of_eigen (brandt17 m) (brandt17_row_sum hm.ne')
    (brandt17_mulVec_LFunction17_0 m) (by norm_num [phi17_0, w17, psi17_0])
  rw [trace_brandt17_all hm] at h1
  linarith

/-- **The coefficients of 17a as shapes minus `σ(m)`, for every `m > 0` prime to 17**. -/
theorem coeff17_eq_shapes_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 17 ∣ m) :
    ((TauTrack.BSDLadder.Level17.E17Q.LFunction m : ℤ) : ℚ) =
      Corners.Trace.shapeSide 17 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := coeff17_eq_shapes_sigmaN hm
  have hs : (sigmaN 17 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  linarith

end Level17

/-! ## Level 19 -/

section Level19

open TauTrack.TernarySplit.Q19

/-- **Eichler's trace formula at level 19 for every `m > 0`**: `(brandt19 m).trace = shapeSide 19 m`. -/
theorem trace_brandt19_all {m : ℕ} (hm : 0 < m) :
    (brandt19 m).trace = Corners.Trace.shapeSide 19 m := by
  rw [← trace_diag_eq_shapeSide Level19.classList19 hm]
  simp [Matrix.trace, Matrix.diag, brandt19, Level19.classList19, qglueAll19_L]

theorem cuspTrace_brandt19_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt19 m) (fun i ↦ (w19 i : ℚ)) (classList_w_ne_zero Level19.classList19)
        (brandt19_balance hm.ne') (brandt19_row_sum hm.ne') =
      Corners.Trace.shapeSide 19 m - (sigmaN 19 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w19]; norm_num) (trace_brandt19_all hm)

theorem cuspTrace_brandt19_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 19 ∣ m) :
    cuspTrace (brandt19 m) (fun i ↦ (w19 i : ℚ)) (classList_w_ne_zero Level19.classList19)
        (brandt19_balance hm.ne') (brandt19_row_sum hm.ne') =
      Corners.Trace.shapeSide 19 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w19]; norm_num) (trace_brandt19_all hm)

/-- **The coefficients of 19a as shapes minus equilibrium, for every `m > 0`**. -/
theorem coeff19_eq_shapes_sigmaN {m : ℕ} (hm : 0 < m) :
    ((TauTrack.BSDLadder.Level19.E19Q.LFunction m : ℤ) : ℚ) =
      Corners.Trace.shapeSide 19 m - (sigmaN 19 m : ℚ) := by
  have h1 := trace_fin_two_of_eigen (brandt19 m) (brandt19_row_sum hm.ne')
    (brandt19_mulVec_LFunction19_0 m) (by norm_num [phi19_0, w19, psi19_0])
  rw [trace_brandt19_all hm] at h1
  linarith

/-- **The coefficients of 19a as shapes minus `σ(m)`, for every `m > 0` prime to 19**. -/
theorem coeff19_eq_shapes_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 19 ∣ m) :
    ((TauTrack.BSDLadder.Level19.E19Q.LFunction m : ℤ) : ℚ) =
      Corners.Trace.shapeSide 19 m - (ArithmeticFunction.sigma 1 m : ℚ) := by
  have h := coeff19_eq_shapes_sigmaN hm
  have hs : (sigmaN 19 m : ℚ) = (ArithmeticFunction.sigma 1 m : ℚ) := by simp [sigmaN, hpm]
  linarith

end Level19

/-! ## Level 43 -/

section Level43

open TauTrack.TernarySplit.Q43

theorem trace_brandt43_all {m : ℕ} (hm : 0 < m) :
    (brandt43 m).trace = Corners.Trace.shapeSide 43 m := by
  rw [← trace_diag_eq_shapeSide Level43.classList43 hm]
  simp [Matrix.trace, Matrix.diag, brandt43, Level43.classList43, qglueAll43_L]

theorem cuspTrace_brandt43_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt43 m) (fun i ↦ (w43 i : ℚ)) (classList_w_ne_zero Level43.classList43)
        (brandt43_balance hm.ne') (brandt43_row_sum hm.ne') =
      Corners.Trace.shapeSide 43 m - (sigmaN 43 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w43]; norm_num) (trace_brandt43_all hm)

theorem cuspTrace_brandt43_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 43 ∣ m) :
    cuspTrace (brandt43 m) (fun i ↦ (w43 i : ℚ)) (classList_w_ne_zero Level43.classList43)
        (brandt43_balance hm.ne') (brandt43_row_sum hm.ne') =
      Corners.Trace.shapeSide 43 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w43]; norm_num) (trace_brandt43_all hm)

end Level43

/-! ## Level 53 -/

section Level53

open TauTrack.TernarySplit.Q53

theorem trace_brandt53_all {m : ℕ} (hm : 0 < m) :
    (brandt53 m).trace = Corners.Trace.shapeSide 53 m := by
  rw [← trace_diag_eq_shapeSide Level53.classList53 hm]
  simp [Matrix.trace, Matrix.diag, brandt53, Level53.classList53, qglueAll53_L]

theorem cuspTrace_brandt53_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt53 m) (fun i ↦ (w53 i : ℚ)) (classList_w_ne_zero Level53.classList53)
        (brandt53_balance hm.ne') (brandt53_row_sum hm.ne') =
      Corners.Trace.shapeSide 53 m - (sigmaN 53 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w53]; norm_num) (trace_brandt53_all hm)

theorem cuspTrace_brandt53_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 53 ∣ m) :
    cuspTrace (brandt53 m) (fun i ↦ (w53 i : ℚ)) (classList_w_ne_zero Level53.classList53)
        (brandt53_balance hm.ne') (brandt53_row_sum hm.ne') =
      Corners.Trace.shapeSide 53 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w53]; norm_num) (trace_brandt53_all hm)

end Level53

/-! ## Level 61 -/

section Level61

open TauTrack.TernarySplit.Q61

theorem trace_brandt61_all {m : ℕ} (hm : 0 < m) :
    (brandt61 m).trace = Corners.Trace.shapeSide 61 m := by
  rw [← trace_diag_eq_shapeSide Level61.classList61 hm]
  simp [Matrix.trace, Matrix.diag, brandt61, Level61.classList61, qglueAll61_L]

theorem cuspTrace_brandt61_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt61 m) (fun i ↦ (w61 i : ℚ)) (classList_w_ne_zero Level61.classList61)
        (brandt61_balance hm.ne') (brandt61_row_sum hm.ne') =
      Corners.Trace.shapeSide 61 m - (sigmaN 61 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w61]; norm_num) (trace_brandt61_all hm)

theorem cuspTrace_brandt61_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 61 ∣ m) :
    cuspTrace (brandt61 m) (fun i ↦ (w61 i : ℚ)) (classList_w_ne_zero Level61.classList61)
        (brandt61_balance hm.ne') (brandt61_row_sum hm.ne') =
      Corners.Trace.shapeSide 61 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w61]; norm_num) (trace_brandt61_all hm)

end Level61

/-! ## Level 67 -/

section Level67

open TauTrack.TernarySplit.Q67

theorem trace_brandt67_all {m : ℕ} (hm : 0 < m) :
    (brandt67 m).trace = Corners.Trace.shapeSide 67 m := by
  rw [← trace_diag_eq_shapeSide Level67.classList67 hm]
  simp [Matrix.trace, Matrix.diag, brandt67, Level67.classList67, qglueAll67_L]

theorem cuspTrace_brandt67_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt67 m) (fun i ↦ (w67 i : ℚ)) (classList_w_ne_zero Level67.classList67)
        (brandt67_balance hm.ne') (brandt67_row_sum hm.ne') =
      Corners.Trace.shapeSide 67 m - (sigmaN 67 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w67]; norm_num) (trace_brandt67_all hm)

theorem cuspTrace_brandt67_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 67 ∣ m) :
    cuspTrace (brandt67 m) (fun i ↦ (w67 i : ℚ)) (classList_w_ne_zero Level67.classList67)
        (brandt67_balance hm.ne') (brandt67_row_sum hm.ne') =
      Corners.Trace.shapeSide 67 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w67]; norm_num) (trace_brandt67_all hm)

end Level67

/-! ## Level 73 -/

section Level73

open TauTrack.TernarySplit.Q73

theorem trace_brandt73_all {m : ℕ} (hm : 0 < m) :
    (brandt73 m).trace = Corners.Trace.shapeSide 73 m := by
  rw [← trace_diag_eq_shapeSide Level73.classList73 hm]
  simp [Matrix.trace, Matrix.diag, brandt73, Level73.classList73, qglueAll73_L]

theorem cuspTrace_brandt73_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt73 m) (fun i ↦ (w73 i : ℚ)) (classList_w_ne_zero Level73.classList73)
        (brandt73_balance hm.ne') (brandt73_row_sum hm.ne') =
      Corners.Trace.shapeSide 73 m - (sigmaN 73 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w73]; norm_num) (trace_brandt73_all hm)

theorem cuspTrace_brandt73_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 73 ∣ m) :
    cuspTrace (brandt73 m) (fun i ↦ (w73 i : ℚ)) (classList_w_ne_zero Level73.classList73)
        (brandt73_balance hm.ne') (brandt73_row_sum hm.ne') =
      Corners.Trace.shapeSide 73 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w73]; norm_num) (trace_brandt73_all hm)

end Level73

/-! ## Level 89 -/

section Level89

open TauTrack.TernarySplit.Q89

theorem trace_brandt89_all {m : ℕ} (hm : 0 < m) :
    (brandt89 m).trace = Corners.Trace.shapeSide 89 m := by
  rw [← trace_diag_eq_shapeSide Level89.classList89 hm]
  simp [Matrix.trace, Matrix.diag, brandt89, Level89.classList89, qglueAll89_L]

theorem cuspTrace_brandt89_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt89 m) (fun i ↦ (w89 i : ℚ)) (classList_w_ne_zero Level89.classList89)
        (brandt89_balance hm.ne') (brandt89_row_sum hm.ne') =
      Corners.Trace.shapeSide 89 m - (sigmaN 89 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w89]; norm_num) (trace_brandt89_all hm)

theorem cuspTrace_brandt89_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 89 ∣ m) :
    cuspTrace (brandt89 m) (fun i ↦ (w89 i : ℚ)) (classList_w_ne_zero Level89.classList89)
        (brandt89_balance hm.ne') (brandt89_row_sum hm.ne') =
      Corners.Trace.shapeSide 89 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w89]; norm_num) (trace_brandt89_all hm)

end Level89

/-! ## Level 109 -/

section Level109

open TauTrack.TernarySplit.Q109

theorem trace_brandt109_all {m : ℕ} (hm : 0 < m) :
    (brandt109 m).trace = Corners.Trace.shapeSide 109 m := by
  rw [← trace_diag_eq_shapeSide Level109.classList109 hm]
  simp [Matrix.trace, Matrix.diag, brandt109, Level109.classList109, qglueAll109_L]

theorem cuspTrace_brandt109_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt109 m) (fun i ↦ (w109 i : ℚ)) (classList_w_ne_zero Level109.classList109)
        (brandt109_balance hm.ne') (brandt109_row_sum hm.ne') =
      Corners.Trace.shapeSide 109 m - (sigmaN 109 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w109]; norm_num) (trace_brandt109_all hm)

theorem cuspTrace_brandt109_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 109 ∣ m) :
    cuspTrace (brandt109 m) (fun i ↦ (w109 i : ℚ)) (classList_w_ne_zero Level109.classList109)
        (brandt109_balance hm.ne') (brandt109_row_sum hm.ne') =
      Corners.Trace.shapeSide 109 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w109]; norm_num) (trace_brandt109_all hm)

end Level109

/-! ## Level 113 -/

section Level113

open TauTrack.TernarySplit.Q113

theorem trace_brandt113_all {m : ℕ} (hm : 0 < m) :
    (brandt113 m).trace = Corners.Trace.shapeSide 113 m := by
  rw [← trace_diag_eq_shapeSide Level113.classList113 hm]
  simp [Matrix.trace, Matrix.diag, brandt113, Level113.classList113, qglueAll113_L]

theorem cuspTrace_brandt113_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt113 m) (fun i ↦ (w113 i : ℚ)) (classList_w_ne_zero Level113.classList113)
        (brandt113_balance hm.ne') (brandt113_row_sum hm.ne') =
      Corners.Trace.shapeSide 113 m - (sigmaN 113 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w113]; norm_num) (trace_brandt113_all hm)

theorem cuspTrace_brandt113_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 113 ∣ m) :
    cuspTrace (brandt113 m) (fun i ↦ (w113 i : ℚ)) (classList_w_ne_zero Level113.classList113)
        (brandt113_balance hm.ne') (brandt113_row_sum hm.ne') =
      Corners.Trace.shapeSide 113 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w113]; norm_num) (trace_brandt113_all hm)

end Level113

/-! ## Level 163 -/

section Level163

open TauTrack.TernarySplit.Q163

theorem trace_brandt163_all {m : ℕ} (hm : 0 < m) :
    (brandt163 m).trace = Corners.Trace.shapeSide 163 m := by
  rw [← trace_diag_eq_shapeSide Level163.classList163 hm]
  simp [Matrix.trace, Matrix.diag, brandt163, Level163.classList163, qglueAll163_L]

theorem cuspTrace_brandt163_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt163 m) (fun i ↦ (w163 i : ℚ)) (classList_w_ne_zero Level163.classList163)
        (brandt163_balance hm.ne') (brandt163_row_sum hm.ne') =
      Corners.Trace.shapeSide 163 m - (sigmaN 163 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w163]; norm_num) (trace_brandt163_all hm)

theorem cuspTrace_brandt163_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 163 ∣ m) :
    cuspTrace (brandt163 m) (fun i ↦ (w163 i : ℚ)) (classList_w_ne_zero Level163.classList163)
        (brandt163_balance hm.ne') (brandt163_row_sum hm.ne') =
      Corners.Trace.shapeSide 163 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w163]; norm_num) (trace_brandt163_all hm)

end Level163

/-! ## Level 197 -/

section Level197

open TauTrack.TernarySplit.Q197

theorem trace_brandt197_all {m : ℕ} (hm : 0 < m) :
    (brandt197 m).trace = Corners.Trace.shapeSide 197 m := by
  rw [← trace_diag_eq_shapeSide Level197.classList197 hm]
  simp [Matrix.trace, Matrix.diag, brandt197, Level197.classList197, qglueAll197_L]

theorem cuspTrace_brandt197_eq_sigmaN {m : ℕ} (hm : 0 < m) :
    cuspTrace (brandt197 m) (fun i ↦ (w197 i : ℚ)) (classList_w_ne_zero Level197.classList197)
        (brandt197_balance hm.ne') (brandt197_row_sum hm.ne') =
      Corners.Trace.shapeSide 197 m - (sigmaN 197 m : ℚ) :=
  cuspTrace_of_trace_eq _ _ _ (by rw [mass_w197]; norm_num) (trace_brandt197_all hm)

theorem cuspTrace_brandt197_eq_all {m : ℕ} (hm : 0 < m) (hpm : ¬ 197 ∣ m) :
    cuspTrace (brandt197 m) (fun i ↦ (w197 i : ℚ)) (classList_w_ne_zero Level197.classList197)
        (brandt197_balance hm.ne') (brandt197_row_sum hm.ne') =
      Corners.Trace.shapeSide 197 m - (ArithmeticFunction.sigma 1 m : ℚ) :=
  cuspTrace_of_trace_eq_not_dvd hpm _ _ _ (by rw [mass_w197]; norm_num) (trace_brandt197_all hm)

end Level197

end TauTrack.Corners.Embeddings
