/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.Bridge89
public import TauTrack.Level89.Bezout89
public import TauTrack.HeegnerDenom.WeightTwelveInstance

/-!
# `DenomBridge` and weight-12 Bézout chart for `89b1`
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge
open TauTrack.PeriodBridge

noncomputable section

namespace TauTrack.Level89

private theorem bridge89_eq_fd :
    periodBridge_of_weight_eq E89Q cusp89 modularity_E89Q F89_fd.form G89_fd.form phi89MF h89MF
      hφ_eq_89 (by rw [F89_fd_form, G89_fd_form]; exact hh_eq_89)
      (by rw [F89_fd_form]; exact qExpansion_F89MF_ne_zero)
      qExpansion_phi89MF_ne_zero qExpansion_h89MF_ne_zero
      (fun τ ↦ by rw [F89_fd_form, G89_fd_form]; exact hweq_89 τ) = bridge89 := by
  simp only [bridge89, F89_fd_form, G89_fd_form]

def fricke89_fd :
    (periodBridge_of_weight_eq E89Q cusp89 modularity_E89Q F89_fd.form G89_fd.form phi89MF h89MF
      hφ_eq_89 (by rw [F89_fd_form, G89_fd_form]; exact hh_eq_89)
      (by rw [F89_fd_form]; exact qExpansion_F89MF_ne_zero)
      qExpansion_phi89MF_ne_zero qExpansion_h89MF_ne_zero
      (fun τ ↦ by rw [F89_fd_form, G89_fd_form]; exact hweq_89 τ)).FrickeRelation (-1) :=
  bridge89_eq_fd ▸ fricke89

/-- **Weight-4 Fricke `DenomBridge` for `89b1`**. -/
def denom89 : DenomBridge 89 E89Q :=
  ofWeightFourFrickeBridge_of_h (by norm_num : 89 ≠ 2) cusp89 modularity_E89Q
    F89_fd G89_fd phi89MF h89MF phi89 h89 map_phi89 map_h89
    hφ_eq_89 (by rw [F89_fd_form, G89_fd_form]; exact hh_eq_89)
    (by rw [F89_fd_form]; exact qExpansion_F89MF_ne_zero)
    qExpansion_phi89MF_ne_zero qExpansion_h89MF_ne_zero
    (by rw [F89_fd_form]; exact coeff_zero_F89MF)
    (by rw [G89_fd_form]; exact coeff_zero_G89MF_ne_zero)
    (fun τ ↦ by rw [F89_fd_form, G89_fd_form]; exact hweq_89 τ)
    fricke89_fd

theorem denom89_d (τ : ℍ) : denom89.d τ = F89_fd.form τ ^ 6 / etaSymFormN 89 (by norm_num) τ ^ 2 := rfl
theorem denom89_A (τ : ℍ) : denom89.A τ = G89_fd.form τ * F89_fd.form τ ^ 11 / etaSymFormN 89 (by norm_num) τ ^ 4 := rfl
theorem denom89_base_f : denom89.base.f = cusp89 := rfl

theorem fricke89_fd_T₀_ne_zero : fricke89_fd.T₀ ≠ 0 := by
  have h := fricke89_T₀_ne_zero
  simpa only [fricke89_fd, bridge89_eq_fd] using h

/-- **Weight-4 Fricke–Bézout chart (`m = 1`) for `89b1`**. -/
def bezout89 : denom89.FrickeBezout fricke89_fd :=
  ofWeightFourFrickeBezout (by norm_num : 89 ≠ 2) fricke89_fd
    F89_fd U89_fd V89_fd denom89_d bezout_89_eq

end TauTrack.Level89
