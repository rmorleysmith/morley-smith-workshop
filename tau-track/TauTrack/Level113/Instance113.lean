/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.Bridge113
public import TauTrack.Level113.Bezout113
public import TauTrack.HeegnerDenom.WeightTwelveInstance
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauTrack.HeegnerBridge.SystemConj
import all TauTrack.HeegnerDenom.Bridge
import all TauTrack.HeegnerDenom.PrimeLevelBridge
import all TauTrack.HeegnerDenom.WeightTwelveChart
import all TauTrack.HeegnerDenom.WeightTwelveInstance
import all TauTrack.Level113.Bezout113
import all TauTrack.Level113.Bridge113
import all TauTrack.Level113.Newform113
import all TauTrack.Level113.X0113
import all TauTrack.PeriodBridge.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex

/-!
# `DenomBridge` and weight-12 Bézout chart for `113a1`
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge
open TauTrack.PeriodBridge

noncomputable section

namespace TauTrack.Level113

theorem bridge113_eq_fd :
    periodBridge_of_weight_eq E113Q cusp113 modularity_E113Q F113_fd.form G113_fd.form phi113MF h113MF
      hφ_eq_113 (by rw [F113_fd_form, G113_fd_form]; exact hh_eq_113)
      (by rw [F113_fd_form]; exact qExpansion_F113MF_ne_zero)
      qExpansion_phi113MF_ne_zero qExpansion_h113MF_ne_zero
      (fun τ ↦ by rw [F113_fd_form, G113_fd_form]; exact hweq_113 τ) = bridge113 := by
  simp only [bridge113, F113_fd_form, G113_fd_form]

def fricke113_fd :
    (periodBridge_of_weight_eq E113Q cusp113 modularity_E113Q F113_fd.form G113_fd.form phi113MF h113MF
      hφ_eq_113 (by rw [F113_fd_form, G113_fd_form]; exact hh_eq_113)
      (by rw [F113_fd_form]; exact qExpansion_F113MF_ne_zero)
      qExpansion_phi113MF_ne_zero qExpansion_h113MF_ne_zero
      (fun τ ↦ by rw [F113_fd_form, G113_fd_form]; exact hweq_113 τ)).FrickeRelation (-1) :=
  bridge113_eq_fd ▸ fricke113

/-- **Weight-4 Fricke `DenomBridge` for `113a1`**. -/
def denom113 : DenomBridge 113 E113Q :=
  ofWeightFourFrickeBridge_of_h (by norm_num : 113 ≠ 2) cusp113 modularity_E113Q
    F113_fd G113_fd phi113MF h113MF phi113 h113 map_phi113 map_h113
    hφ_eq_113 (by rw [F113_fd_form, G113_fd_form]; exact hh_eq_113)
    (by rw [F113_fd_form]; exact qExpansion_F113MF_ne_zero)
    qExpansion_phi113MF_ne_zero qExpansion_h113MF_ne_zero
    (by rw [F113_fd_form]; exact coeff_zero_F113MF)
    (by rw [G113_fd_form]; exact coeff_zero_G113MF_ne_zero)
    (fun τ ↦ by rw [F113_fd_form, G113_fd_form]; exact hweq_113 τ)
    fricke113_fd

theorem denom113_d (τ : ℍ) : denom113.d τ = F113_fd.form τ ^ 6 / etaSymFormN 113 (by norm_num) τ ^ 2 := by rfl
theorem denom113_A (τ : ℍ) : denom113.A τ = G113_fd.form τ * F113_fd.form τ ^ 11 / etaSymFormN 113 (by norm_num) τ ^ 4 := by rfl
theorem denom113_base_f : denom113.base.f = cusp113 := by rfl

theorem fricke113_fd_T₀_ne_zero : fricke113_fd.T₀ ≠ 0 := by
  have h := fricke113_T₀_ne_zero
  simpa only [fricke113_fd, bridge113_eq_fd] using h

/-- **Weight-4 Fricke–Bézout chart (`m = 1`) for `113a1`**. -/
@[no_expose] def bezout113 : denom113.FrickeBezout fricke113_fd :=
  ofWeightFourFrickeBezout (by norm_num : 113 ≠ 2) fricke113_fd
    F113_fd U113_fd V113_fd denom113_d bezout_113_eq

end TauTrack.Level113
