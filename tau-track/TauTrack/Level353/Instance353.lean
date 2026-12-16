/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Bridge353
import TauTrack.Level353.Bezout353
import TauTrack.HeegnerDenom.WeightTwelveInstance
import TauTrack.PrimeLevel.SqrtWeightInstance

/-!
# `DenomBridge` and Bézout chart for `353a1` (`wt4_fricke`)
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.WeightTwelveInstance TauTrack.HeegnerDenom.PrimeLevelBridge
open TauTrack.PeriodBridge TauTrack.PrimeLevel

namespace TauTrack.Level353

noncomputable section

private theorem fact_prime_inst_353 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_inst_353

def denom353 : DenomBridge 353 E353Q :=
  ofWeightFourFrickeBridge_of_h (by norm_num : 353 ≠ 2) cusp353 modularity_E353Q
    D353_fd A353_fd phi353MF h353MF phiInt353 h353Z map_phiInt353 map_h353Z
    hφ_eq_353 hh_eq_353 qExpansion_F353MF_ne_zero qExpansion_phi353MF_ne_zero
    qExpansion_h353MF_ne_zero coeff_zero_F353MF coeff_zero_A353MF_ne_zero hweq_353 fricke353

theorem denom353_d (τ : ℍ) : denom353.d τ = D353_fd.form τ ^ 6 / etaSymFormN 353 (by norm_num) τ ^ 2 := rfl
theorem denom353_A (τ : ℍ) : denom353.A τ = A353_fd.form τ * D353_fd.form τ ^ 11 / etaSymFormN 353 (by norm_num) τ ^ 4 := rfl
theorem denom353_base_f : denom353.base.f = cusp353 := rfl

def bezout353 : denom353.FrickeBezout fricke353 :=
  ofWeightFourFrickeBezout (by norm_num : 353 ≠ 2) fricke353 D353_fd U353_fd
    (FrickeDualMF.smul (124609 : ℚ) V353_0_fd) denom353_d fun τ ↦ by
      have h := bezout_353_eq τ
      simp only [FrickeDualMF.smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [_root_.zpow_neg, _root_.zpow_ofNat]
      have hN : (353 : ℂ) ≠ 0 := by norm_num
      field_simp [hN]; linear_combination (124609 : ℂ) * h

end

end TauTrack.Level353
