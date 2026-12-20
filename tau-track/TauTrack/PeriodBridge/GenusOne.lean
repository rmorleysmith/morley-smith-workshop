/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.PeriodBridge.CentralValue

/-!
# The period bridge of a genus-one theta curve, and `L(E, 1)/Ω` for 19a1 and 17a1 through it

For a genus-one theta curve `H : GenusOneCurve D P WZ` with a Fricke isometry on `D.b`, the modular
bridge `modularBridge H …` (`HeegnerBridge/Instances/GenusOneBridge.lean`) has point
`exp_W(𝓔_f(τ))` (`pointC_eq_expCurve`), so it is a period bridge with `f = D.cusp`.

## Main results

* `ofGenusOne`, `FrickeRelation.ofGenusOne`: the period bridge of the genus-one data, and its Fricke
  relation, which is that of the modular bridge.
* `exists_mul_L_one_eq_mul_minimalRealPeriod_of_genusOne`,
  `L_cusp_one_eq_minimalRealPeriod_div_of_lt_of_genusOne`: the two theorems of
  `GenusOneBSD/CentralValuePeriod.lean` (STRUCTURES 1.286), re-derived from the general theorems
  of `PeriodBridge/CentralValue.lean`.
* `continuation_E19Q_one_eq_period_div_three'`, `continuation_E17Q_one_eq_period_div_four'`:
  **`L(19a1, 1) = Ω/3` and `L(17a1, 1) = Ω/4`** through the period bridges, with the same finite
  inputs as before (`T₀` of order 3 and 4, the crude bounds `L(f, 1) < 6/10` and
  `Ω(19a1) > 99/100`, `Ω(17a1) > 12/10`).

This checks that the abstraction loses nothing at genus one.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real WeierstrassCurve Matrix
open TauCeti TauTrack.BSDLadder TauTrack.BSDLadder.GenusOne
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.EichlerFricke
open TauTrack.GenusOneBSD
open scoped ModularForm

noncomputable section

namespace TauTrack.PeriodBridge

section GenusOne

variable {N : ℕ} [NeZero N] [Fact N.Prime] {D : HalfDiffData N} {P : Params}
  {WZ : WeierstrassCurve ℤ}

/-- **The period bridge of a genus-one theta curve**: `f = D.cusp`, and the parametrisation is the
point of `modularBridge H …`. -/
def ofGenusOne (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A) : PeriodBridge N (curveQ WZ) :=
  ofModularBridge (modularBridge H hPQ hQP hiso) D.cusp H.modularity
    (pointC_eq_expCurve H hPQ hQP hiso)

@[simp]
theorem ofGenusOne_f (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A) : (ofGenusOne H hPQ hQP hiso).f = D.cusp := rfl

/-- The Fricke relation of the genus-one modular bridge, as a Fricke relation of its period
bridge. -/
def FrickeRelation.ofGenusOne {H : GenusOneCurve D P WZ} [(curveQ WZ).IsElliptic]
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} {hPQ : Pmat * Qmat = 1} {hQP : Qmat * Pmat = 1}
    {hiso : Pmatᵀ * D.b.G * Pmat = D.b.A} {ε : ℤ}
    (F : (modularBridge H hPQ hQP hiso).FrickeRelation ε) :
    (ofGenusOne H hPQ hQP hiso).FrickeRelation ε :=
  FrickeRelation.ofModularBridge F

@[simp]
theorem FrickeRelation.ofGenusOne_T₀ {H : GenusOneCurve D P WZ} [(curveQ WZ).IsElliptic]
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} {hPQ : Pmat * Qmat = 1} {hQP : Qmat * Pmat = 1}
    {hiso : Pmatᵀ * D.b.G * Pmat = D.b.A} {ε : ℤ}
    (F : (modularBridge H hPQ hQP hiso).FrickeRelation ε) :
    (FrickeRelation.ofGenusOne F).T₀ = F.T₀ := rfl

/-- `WZ.Δ < 0` gives `(WZ⁄ℚ).Δ < 0`. -/
theorem Δ_curveQ_neg {WZ : WeierstrassCurve ℤ} (hΔ : WZ.Δ < 0) : (curveQ WZ).Δ < 0 := by
  change (WZ.baseChange ℚ).Δ < 0
  rw [show (WZ.baseChange ℚ).Δ = (WZ.map (algebraMap ℤ ℚ)).Δ from rfl, map_Δ, eq_intCast]
  exact_mod_cast hΔ

/-- **`GenusOneBSD.exists_mul_L_one_eq_mul_minimalRealPeriod` from the period bridge.** -/
theorem exists_mul_L_one_eq_mul_minimalRealPeriod_of_genusOne
    (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] (Hpos : HalfDiffPositive D)
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (frickeRel : (modularBridge H hPQ hQP hiso).FrickeRelation (-1))
    (hΔ : WZ.Δ < 0) (hcop : IsCoprime WZ.c₄ WZ.Δ) :
    ∃ k : ℕ, 0 < k ∧ Nat.Coprime k (addOrderOf frickeRel.T₀) ∧
      (addOrderOf frickeRel.T₀ : ℝ) * (ModularForm.L two_pos D.cusp 1).re =
        (k : ℝ) * (WZ.baseChange ℚ).minimalRealPeriod :=
  (FrickeRelation.ofGenusOne frickeRel).exists_mul_L_one_eq_mul_minimalRealPeriod
    (WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) WZ hcop.symm)
    (Δ_curveQ_neg hΔ) (HalfDiffData.L_one_re_pos Hpos)

/-- **`GenusOneBSD.L_cusp_one_eq_minimalRealPeriod_div_of_lt` from the period bridge.** -/
theorem L_cusp_one_eq_minimalRealPeriod_div_of_lt_of_genusOne
    (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] (Hpos : HalfDiffPositive D)
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (frickeRel : (modularBridge H hPQ hQP hiso).FrickeRelation (-1))
    (hΔ : WZ.Δ < 0) (hcop : IsCoprime WZ.c₄ WZ.Δ)
    {m r : ℕ} (hm : addOrderOf frickeRel.T₀ = m)
    (hr : ∀ k : ℕ, 1 < k → Nat.Coprime k m → r ≤ k)
    (hlt : (m : ℝ) * (ModularForm.L two_pos D.cusp 1).re <
      (r : ℝ) * (WZ.baseChange ℚ).minimalRealPeriod) :
    ModularForm.L two_pos D.cusp 1 =
      (((WZ.baseChange ℚ).minimalRealPeriod / (m : ℝ) : ℝ) : ℂ) :=
  (FrickeRelation.ofGenusOne frickeRel).L_one_eq_minimalRealPeriod_div_of_lt
    (WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) WZ hcop.symm)
    (Δ_curveQ_neg hΔ) (HalfDiffData.L_one_re_pos Hpos) hm hr hlt

end GenusOne

/-! ### 19a1 and 17a1 -/

/-- The period bridge of 19a1 (`X₀(19)`, genus one). -/
def bridge19 : PeriodBridge 19 Level19.E19Q :=
  ofGenusOne Level19.genusOne19 frickeMat_mul_neg neg_frickeMat_mul frickeIso19

/-- Its Fricke relation, with `T₀ = (5, −10)` of order 3. -/
def fricke19 : bridge19.FrickeRelation (-1) :=
  FrickeRelation.ofGenusOne Instances.fricke19

/-- The period bridge of 17a1 (`X₀(17)`, genus one). -/
def bridge17 : PeriodBridge 17 Level17.E17Q :=
  ofGenusOne Level17.genusOne17 frickeMat_mul_neg neg_frickeMat_mul frickeIso17

/-- Its Fricke relation, with `T₀ = (7, −21)` of order 4. -/
def fricke17 : bridge17.FrickeRelation (-1) :=
  FrickeRelation.ofGenusOne Instances.fricke17

/-- **`L(19a1, 1) = Ω(19a1)/3`** for every continuation of `L(19a1, s)`, through the period bridge
of 19a1. -/
theorem continuation_E19Q_one_eq_period_div_three' ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ Level19.E19Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((Level19.E19Q.minimalRealPeriod / 3 : ℝ) : ℂ) := by
  have hlt : ((3 : ℕ) : ℝ) * (ModularForm.L two_pos bridge19.f 1).re <
      ((2 : ℕ) : ℝ) * Level19.E19Q.minimalRealPeriod := by
    have hL := L_cusp19_one_re_lt
    have hΩ := minimalRealPeriod_E19Q_gt
    push_cast
    change (3 : ℝ) * (ModularForm.L two_pos Level19.data19.cusp 1).re < _
    linarith
  have h := fricke19.continuation_one_eq_of_lt isGlobalMinimal_E19Q
    (Δ_curveQ_neg (by rw [Level19.Δ_curve19a1]; norm_num))
    (HalfDiffData.L_one_re_pos Level19.positive19) (m := 3) (r := 2) addOrderOf_T19
    (fun k hk _ ↦ by omega) hlt hF h₁
  simpa using h

/-- **`L(17a1, 1) = Ω(17a1)/4`** for every continuation of `L(17a1, s)`, through the period bridge
of 17a1. -/
theorem continuation_E17Q_one_eq_period_div_four' ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ Level17.E17Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((Level17.E17Q.minimalRealPeriod / 4 : ℝ) : ℂ) := by
  have hlt : ((4 : ℕ) : ℝ) * (ModularForm.L two_pos bridge17.f 1).re <
      ((3 : ℕ) : ℝ) * Level17.E17Q.minimalRealPeriod := by
    have hL := L_cusp17_one_re_lt
    have hΩ := minimalRealPeriod_E17Q_gt
    push_cast
    change (4 : ℝ) * (ModularForm.L two_pos Level17.data17.cusp 1).re < _
    linarith
  have h := fricke17.continuation_one_eq_of_lt isGlobalMinimal_E17Q
    (Δ_curveQ_neg (by rw [Level17.Δ_curve17a1]; norm_num))
    (HalfDiffData.L_one_re_pos Level17.positive17) (m := 4) (r := 3) addOrderOf_T17
    (fun k hk hcop ↦ by
      by_contra hlt3
      have hk2 : k = 2 := by omega
      subst hk2
      norm_num at hcop) hlt hF h₁
  simpa using h

end TauTrack.PeriodBridge
