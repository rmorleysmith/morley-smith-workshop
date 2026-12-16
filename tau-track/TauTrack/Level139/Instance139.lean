/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.Bridge139
import TauTrack.Level139.Bezout139
import TauTrack.HeegnerDenom.WeightTwelveInstance

/-!
# `DenomBridge` and weight-12 Bézout chart for `139a1`
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge
open TauTrack.PeriodBridge

noncomputable section

namespace TauTrack.Level139

private theorem bridge139_eq_fd :
    periodBridge_of_weight_eq E139Q cusp139 modularity_E139Q F139_fd.form G139_fd.form phi139MF h139MF
      hφ_eq_139 (by rw [F139_fd_form, G139_fd_form]; exact hh_eq_139)
      (by rw [F139_fd_form]; exact qExpansion_F139MF_ne_zero)
      qExpansion_phi139MF_ne_zero qExpansion_h139MF_ne_zero
      (fun τ ↦ by rw [F139_fd_form, G139_fd_form]; exact hweq_139 τ) = bridge139 := by
  simp only [bridge139, F139_fd_form, G139_fd_form]

def fricke139_fd :
    (periodBridge_of_weight_eq E139Q cusp139 modularity_E139Q F139_fd.form G139_fd.form phi139MF h139MF
      hφ_eq_139 (by rw [F139_fd_form, G139_fd_form]; exact hh_eq_139)
      (by rw [F139_fd_form]; exact qExpansion_F139MF_ne_zero)
      qExpansion_phi139MF_ne_zero qExpansion_h139MF_ne_zero
      (fun τ ↦ by rw [F139_fd_form, G139_fd_form]; exact hweq_139 τ)).FrickeRelation (-1) :=
  bridge139_eq_fd ▸ fricke139

theorem fricke139_fd_T₀ : fricke139_fd.T₀ = 0 := by
  have h := fricke139_T₀
  simpa only [fricke139_fd, bridge139_eq_fd] using h

/-- **Weight-2 Hecke `ℓ = 2` `DenomBridge` for `139a1`**. -/
def denom139 : DenomBridge 139 E139Q :=
  ofWeightTwoHeckeTwoBridge_of_h (by norm_num : 139 ≠ 2) cusp139 modularity_E139Q
    F139_fd G139_fd phi139MF h139MF phi139 h139 map_phi139 map_h139
    hφ_eq_139 (by rw [F139_fd_form, G139_fd_form]; exact hh_eq_139)
    (by rw [F139_fd_form]; exact qExpansion_F139MF_ne_zero)
    qExpansion_phi139MF_ne_zero qExpansion_h139MF_ne_zero
    (by rw [F139_fd_form]; exact coeff_zero_F139MF)
    (by rw [G139_fd_form]; exact coeff_zero_G139MF_ne_zero)
    (fun τ ↦ by rw [F139_fd_form, G139_fd_form]; exact hweq_139 τ)
    fricke139_fd fricke139_fd_T₀

theorem denom139_d (τ : ℍ) : denom139.d τ = F139_fd.form τ ^ 12 / etaSymFormN 139 (by norm_num) τ ^ 2 := rfl
theorem denom139_A (τ : ℍ) : denom139.A τ = G139_fd.form τ * F139_fd.form τ ^ 23 / etaSymFormN 139 (by norm_num) τ ^ 4 := rfl
theorem denom139_base_f : denom139.base.f = cusp139 := rfl

/-- **Weight-2 Hecke `ℓ = 2` Bézout chart (`m = 1`, `a₂ = 1`) for `139a1`**. -/
def heckeBezout139 : denom139.HeckeBezout 2 :=
  ofWeightTwoHeckeTwoBezout (by norm_num : 139 ≠ 2)
    F139_fd FT2_139_fd (fun _ ↦ rfl) U139_fd V139_fd denom139_d bezout_139_eq (1)
    (fun τ ↦ PeriodBridge.sum_param_primitiveReps_of_heckeT denom139.base Nat.prime_two (by norm_num) (1) (by
      have h := heckeT_cusp139_prime (ℓ := 2) Nat.prime_two
      have ha : an139.getD 2 0 = 1 := by decide
      rw [qExpansion_cusp139_coeff_eq 2 (by norm_num), ha] at h
      simpa [denom139_base_f] using h) τ)

@[simp] theorem heckeBezout139_a2 : heckeBezout139.a_ℓ = 1 := rfl

end TauTrack.Level139
