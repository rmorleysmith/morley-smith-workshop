/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Bridge233
import TauTrack.Level233.Bezout233
import TauTrack.HeegnerDenom.WeightTwelveInstance

/-!
# `DenomBridge` and weight-12 Bézout chart for `233a1`
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge
open TauTrack.PeriodBridge

noncomputable section

namespace TauTrack.Level233

private theorem bridge233_eq_fd :
    periodBridge_of_weight_eq E233Q cusp233 modularity_E233Q F233_fd.form G233_fd.form phi233MF h233MF
      hφ_eq_233 (by rw [F233_fd_form, G233_fd_form]; exact hh_eq_233)
      (by rw [F233_fd_form]; exact qExpansion_F233MF_ne_zero)
      qExpansion_phi233MF_ne_zero qExpansion_h233MF_ne_zero
      (fun τ ↦ by rw [F233_fd_form, G233_fd_form]; exact hweq_233 τ) = bridge233 := by
  simp only [bridge233, F233_fd_form, G233_fd_form]

def fricke233_fd :
    (periodBridge_of_weight_eq E233Q cusp233 modularity_E233Q F233_fd.form G233_fd.form phi233MF h233MF
      hφ_eq_233 (by rw [F233_fd_form, G233_fd_form]; exact hh_eq_233)
      (by rw [F233_fd_form]; exact qExpansion_F233MF_ne_zero)
      qExpansion_phi233MF_ne_zero qExpansion_h233MF_ne_zero
      (fun τ ↦ by rw [F233_fd_form, G233_fd_form]; exact hweq_233 τ)).FrickeRelation (-1) :=
  bridge233_eq_fd ▸ fricke233

/-- **Weight-4 Fricke `DenomBridge` for `233a1`**. -/
def denom233 : DenomBridge 233 E233Q :=
  ofWeightFourFrickeBridge_of_h (by norm_num : 233 ≠ 2) cusp233 modularity_E233Q
    F233_fd G233_fd phi233MF h233MF phi233 h233 map_phi233 map_h233
    hφ_eq_233 (by rw [F233_fd_form, G233_fd_form]; exact hh_eq_233)
    (by rw [F233_fd_form]; exact qExpansion_F233MF_ne_zero)
    qExpansion_phi233MF_ne_zero qExpansion_h233MF_ne_zero
    (by rw [F233_fd_form]; exact coeff_zero_F233MF)
    (by rw [G233_fd_form]; exact coeff_zero_G233MF_ne_zero)
    (fun τ ↦ by rw [F233_fd_form, G233_fd_form]; exact hweq_233 τ)
    fricke233_fd

theorem denom233_d (τ : ℍ) : denom233.d τ = F233_fd.form τ ^ 6 / etaSymFormN 233 (by norm_num) τ ^ 2 := rfl
theorem denom233_A (τ : ℍ) : denom233.A τ = G233_fd.form τ * F233_fd.form τ ^ 11 / etaSymFormN 233 (by norm_num) τ ^ 4 := rfl
theorem denom233_base_f : denom233.base.f = cusp233 := rfl

private theorem fricke_T₀_eq_of_eq_233 {b₁ b₂ : PeriodBridge 233 E233Q}
    (h : b₁ = b₂) (f : b₂.FrickeRelation (-1)) : (h ▸ f).T₀ = f.T₀ := by
  subst h; rfl

set_option maxRecDepth 2000 in
theorem fricke233_fd_T₀_ne_zero : fricke233_fd.T₀ ≠ 0 :=
  (fricke_T₀_eq_of_eq_233 bridge233_eq_fd fricke233).symm ▸ fricke233_T₀_ne_zero

/-- **Weight-4 Fricke–Bézout chart (`m = 1`) for `233a1`**. -/
def bezout233 : denom233.FrickeBezout fricke233_fd :=
  ofWeightFourFrickeBezout (by norm_num : 233 ≠ 2) fricke233_fd
    F233_fd U233_fd V233_fd denom233_d bezout_233_eq

end TauTrack.Level233
