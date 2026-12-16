/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Ref_Raw
import TauTrack.PrimeLevel.GeneralWeightChart

open UpperHalfPlane hiding I
open ModularForm PowerSeries TauCeti TauCeti.ModularForm
open TauTrack.Siegel TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge
open TauTrack.PrimeLevel TauTrack.PrimeLevel.PolyTruncExtraBridge
open scoped MatrixGroups ModularForm

namespace TauTrack.Level353

noncomputable section

private theorem fact_prime_cmRef_353 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmRef_353

def cmE4_2Z_353 : ℤ⟦X⟧ := e4Z * e4Z
def cmE4_3Z_353 : ℤ⟦X⟧ := cmE4_2Z_353 * e4Z
def cmE4E6Z_353 : ℤ⟦X⟧ := e4Z * e6Z
def cmE42E6Z_353 : ℤ⟦X⟧ := cmE4_2Z_353 * e6Z
def cmZDelZ_353 : ℤ⟦X⟧ := cmE4_3Z_353 - C 8000 * deltaZ

def cmE4_2MF_353 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((e4Form 353).mul (e4Form 353))
def cmE4_3MF_353 : ModularForm (Γ 353) 12 := ModularForm.mcast (by norm_num) (cmE4_2MF_353.mul (e4Form 353))
def cmE4E6MF_353 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((e4Form 353).mul (e6Form 353))
def cmE42E6MF_353 : ModularForm (Γ 353) 14 := ModularForm.mcast (by norm_num) (cmE4_2MF_353.mul (e6Form 353))
def cmZDelMF_353 : ModularForm (Γ 353) 12 := cmE4_3MF_353 - (8000 : ℂ) • deltaFormN 353

theorem map_cmE4_2Z_353 : PowerSeries.map (Int.castRingHom ℂ) cmE4_2Z_353 = qExpansion 1 cmE4_2MF_353 := by
  rw [cmE4_2Z_353, cmE4_2MF_353, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4Z 353]
theorem map_cmE4_3Z_353 : PowerSeries.map (Int.castRingHom ℂ) cmE4_3Z_353 = qExpansion 1 cmE4_3MF_353 := by
  rw [cmE4_3Z_353, cmE4_3MF_353, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_cmE4_2Z_353, map_e4Z 353]
theorem map_cmE4E6Z_353 : PowerSeries.map (Int.castRingHom ℂ) cmE4E6Z_353 = qExpansion 1 cmE4E6MF_353 := by
  rw [cmE4E6Z_353, cmE4E6MF_353, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4Z 353, map_e6Z 353]
theorem map_cmE42E6Z_353 : PowerSeries.map (Int.castRingHom ℂ) cmE42E6Z_353 = qExpansion 1 cmE42E6MF_353 := by
  rw [cmE42E6Z_353, cmE42E6MF_353, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_cmE4_2Z_353, map_e6Z 353]
theorem map_cmZDelZ_353 : PowerSeries.map (Int.castRingHom ℂ) cmZDelZ_353 = qExpansion 1 cmZDelMF_353 := by
  rw [cmZDelZ_353, cmZDelMF_353, qExpansion_subN, qExpansion_smulN, map_sub, map_mul, PowerSeries.map_C, map_cmE4_3Z_353, map_deltaZ 353]; simp

theorem tcert_cmE4_2_353 : TCert 414 cmE4_2Z_353 cmE4_2_353_tab :=
  ((tcert_mono tcert_e4_353 (by omega)).mul (tcert_mono tcert_e4_353 (by omega))).congr cmE4_2_353_ok
theorem tcert_cmE4_3_353 : TCert 414 cmE4_3Z_353 cmE4_3_353_tab :=
  (tcert_cmE4_2_353.mul (tcert_mono tcert_e4_353 (by omega))).congr cmE4_3_353_ok
theorem tcert_cmE4E6_353 : TCert 414 cmE4E6Z_353 cmE4E6_353_tab :=
  ((tcert_mono tcert_e4_353 (by omega)).mul (tcert_mono tcert_e6_353 (by omega))).congr cmE4E6_353_ok
theorem tcert_cmE42E6_353 : TCert 414 cmE42E6Z_353 cmE42E6_353_tab :=
  (tcert_cmE4_2_353.mul (tcert_mono tcert_e6_353 (by omega))).congr cmE42E6_353_ok
theorem tcert_cmDel_353 : TCert 414 deltaZ cmDel_353_tab := by
  have hdel : deltaZ = PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24 := by simp [deltaZ]
  rw [hdel]; exact ((tcert_mono tcert_pent353 (by omega)).pow 24).X_pow_mul.congr cmDel_353_ok
theorem tcert_cmZDel_353 : TCert 414 cmZDelZ_353 cmZDel_353_tab :=
  (tcert_cmE4_3_353.sub (tcert_cmDel_353.C_mul 8000)).congr cmZDel_353_ok

end

end TauTrack.Level353
