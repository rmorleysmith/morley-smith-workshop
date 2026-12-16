/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Bridge179
import TauTrack.Level179.Bezout179
import TauTrack.HeegnerDenom.WeightTwelveInstance

/-!
# `DenomBridge` and weight-12 Bézout chart for `179a1`
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge
open TauTrack.PeriodBridge

noncomputable section

namespace TauTrack.Level179

private theorem bridge179_eq_fd :
    periodBridge_of_weight_eq E179Q cusp179 modularity_E179Q F179_fd.form G179_fd.form phi179MF h179MF
      hφ_eq_179 (by rw [F179_fd_form, G179_fd_form]; exact hh_eq_179)
      (by rw [F179_fd_form]; exact qExpansion_F179MF_ne_zero)
      qExpansion_phi179MF_ne_zero qExpansion_h179MF_ne_zero
      (fun τ ↦ by rw [F179_fd_form, G179_fd_form]; exact hweq_179 τ) = bridge179 := by
  simp only [bridge179, F179_fd_form, G179_fd_form]

def fricke179_fd :
    (periodBridge_of_weight_eq E179Q cusp179 modularity_E179Q F179_fd.form G179_fd.form phi179MF h179MF
      hφ_eq_179 (by rw [F179_fd_form, G179_fd_form]; exact hh_eq_179)
      (by rw [F179_fd_form]; exact qExpansion_F179MF_ne_zero)
      qExpansion_phi179MF_ne_zero qExpansion_h179MF_ne_zero
      (fun τ ↦ by rw [F179_fd_form, G179_fd_form]; exact hweq_179 τ)).FrickeRelation (-1) :=
  bridge179_eq_fd ▸ fricke179

theorem fricke179_fd_T₀ : fricke179_fd.T₀ = 0 := by
  have h := fricke179_T₀
  simpa only [fricke179_fd, bridge179_eq_fd] using h

/-- **Weight-2 Hecke `ℓ = 2` `DenomBridge` for `179a1`**. -/
def denom179 : DenomBridge 179 E179Q :=
  ofWeightTwoHeckeTwoBridge_of_h (by norm_num : 179 ≠ 2) cusp179 modularity_E179Q
    F179_fd G179_fd phi179MF h179MF phi179 h179 map_phi179 map_h179
    hφ_eq_179 (by rw [F179_fd_form, G179_fd_form]; exact hh_eq_179)
    (by rw [F179_fd_form]; exact qExpansion_F179MF_ne_zero)
    qExpansion_phi179MF_ne_zero qExpansion_h179MF_ne_zero
    (by rw [F179_fd_form]; exact coeff_zero_F179MF)
    (by rw [G179_fd_form]; exact coeff_zero_G179MF_ne_zero)
    (fun τ ↦ by rw [F179_fd_form, G179_fd_form]; exact hweq_179 τ)
    fricke179_fd fricke179_fd_T₀

theorem denom179_d (τ : ℍ) : denom179.d τ = F179_fd.form τ ^ 12 / etaSymFormN 179 (by norm_num) τ ^ 2 := rfl
theorem denom179_A (τ : ℍ) : denom179.A τ = G179_fd.form τ * F179_fd.form τ ^ 23 / etaSymFormN 179 (by norm_num) τ ^ 4 := rfl
theorem denom179_base_f : denom179.base.f = cusp179 := rfl

/-- **Weight-2 Hecke `ℓ = 2` Bézout chart (`m = 1`, `a₂ = 2`) for `179a1`**. -/
def heckeBezout179 : denom179.HeckeBezout 2 :=
  ofWeightTwoHeckeTwoBezout (by norm_num : 179 ≠ 2)
    F179_fd FT2_179_fd (fun _ ↦ rfl) U179_fd V179_fd denom179_d bezout_179_eq (2)
    (fun τ ↦ PeriodBridge.sum_param_primitiveReps_of_heckeT denom179.base Nat.prime_two (by norm_num) (2) (by
      have h := heckeT_cusp179_prime (ℓ := 2) Nat.prime_two
      have ha : an179.getD 2 0 = 2 := by decide
      rw [qExpansion_cusp179_coeff_eq 2 (by norm_num), ha] at h
      simpa [denom179_base_f] using h) τ)

@[simp] theorem heckeBezout179_a2 : heckeBezout179.a_ℓ = 2 := rfl

end TauTrack.Level179
