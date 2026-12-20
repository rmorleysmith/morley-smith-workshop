module

public import TauTrack.BSDLadder.Traces43Honda

/-!
# `L(43a1, s)` at `s = 1`: vanishing to odd order

For `E = 43a1 : y² + y = x³ + x²` modularity is a theorem (`Traces43Honda.modularity_E43Q`): the
Dirichlet coefficients of `L(E, s)` are those of `f₄₃ = (θ_2 − θ_3)/2`. The Fricke sign of `f₄₃`
is `+1` (`a₄₃ = −1`), so the sign of the functional equation is `−1`.

* `isContinuation_eqOn_E43Q`: every continuation of `L(E, s)` agrees with the entire function
  `L(f₄₃, s)` on its domain.
* `analyticOrderNatAt_E43Q_eq`: its order of vanishing at `s = 1` is the analytic rank of `f₄₃`.
* `analyticOrder_odd_E43Q`: **every continuation of `L(43a1, s)` to an open set containing `1`
  vanishes there to odd order**; in particular (`continuation_E43Q_one_eq_zero`)
  **`L(43a1, 1) = 0`**.
* `exists_continuation_E43Q_one_eq_zero`: there is a continuation to all of `ℂ`, and it vanishes
  at `1`.

No named inputs. The equality `ord_{s=1} L(E, s) = 1` (Gross–Zagier: `L′(E, 1) ≠ 0`) is not
proved here.

Template: `S51/AnalyticHalf37.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.BSDLadder.Analytic43

open TauTrack.BSDLadder.Newform43 TauTrack.BSDLadder.Curve43 TauTrack.BSDLadder.Traces43Honda

/-- Every continuation of `L(43a1, s)` agrees with `L(f₄₃, s)` on its domain. -/
theorem isContinuation_eqOn_E43Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E43Q.LFunction) F U) :
    Set.EqOn F (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform43.toCuspForm) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF (CuspForm.differentiable_L _ _)
    (c := 2) fun {s} hs => ?_
  have h := CuspForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < 2)
    newform43.toCuspForm (s := s) (by norm_num; linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow,
    one_mul] at h
  rw [← h]
  congr 1
  funext n
  simp [modularity_E43Q n]

/-- **The order of vanishing at `s = 1` of every continuation of `L(43a1, s)` is the analytic
rank of `f₄₃`.** -/
theorem analyticOrderNatAt_E43Q_eq {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E43Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = newform43.analyticRank (by norm_num : (0 : ℤ) < 2) := by
  rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num]
  have hev : F =ᶠ[nhds 1] ModularForm.L (by norm_num : (0 : ℤ) < 2) newform43.toCuspForm :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) (isContinuation_eqOn_E43Q hF)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev]

/-- **Every continuation of `L(43a1, s)` to an open set containing `1` vanishes there to odd
order.** -/
theorem analyticOrder_odd_E43Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E43Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    Odd (analyticOrderNatAt F 1) := by
  rw [analyticOrderNatAt_E43Q_eq hF h₁]
  exact odd_analyticRank_newform43

/-- **`L(43a1, 1) = 0`**: every continuation of `L(E, s)` to an open set containing `1` vanishes
at `1`. -/
theorem continuation_E43Q_one_eq_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E43Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) : F 1 = 0 := by
  rw [isContinuation_eqOn_E43Q hF h₁]
  exact L_newform43_one

/-- **`L(43a1, s)` has a continuation to all of `ℂ`, and it vanishes at `s = 1`.** -/
theorem exists_continuation_E43Q_one_eq_zero :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E43Q.LFunction) F Set.univ ∧ F 1 = 0 ∧
      Odd (analyticOrderNatAt F 1) := by
  obtain ⟨F, hF⟩ := exists_isContinuationOn_univ_E43Q
  exact ⟨F, hF, continuation_E43Q_one_eq_zero hF (Set.mem_univ _),
    analyticOrder_odd_E43Q hF (Set.mem_univ _)⟩

end TauTrack.BSDLadder.Analytic43
