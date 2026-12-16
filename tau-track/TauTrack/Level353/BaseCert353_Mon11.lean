/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon11_Raw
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

private theorem fact_prime_cmMon_353_11 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_11

def cmMonZ353_385 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_1
def cmMonMF353_385 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_385 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_385 = qExpansion 1 cmMonMF353_385 := by
  simp only [cmMonZ353_385, cmMonMF353_385, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_385 : TCert 414 cmMonZ353_385 cmMon353_385 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_385_ok

def cmMonZ353_386 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_2
def cmMonMF353_386 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_386 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_386 = qExpansion 1 cmMonMF353_386 := by
  simp only [cmMonZ353_386, cmMonMF353_386, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_386 : TCert 414 cmMonZ353_386 cmMon353_386 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_386_ok

def cmMonZ353_387 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_3
def cmMonMF353_387 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_387 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_387 = qExpansion 1 cmMonMF353_387 := by
  simp only [cmMonZ353_387, cmMonMF353_387, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_387 : TCert 414 cmMonZ353_387 cmMon353_387 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_387_ok

def cmMonZ353_388 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_4
def cmMonMF353_388 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_388 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_388 = qExpansion 1 cmMonMF353_388 := by
  simp only [cmMonZ353_388, cmMonMF353_388, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_388 : TCert 414 cmMonZ353_388 cmMon353_388 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_388_ok

def cmMonZ353_389 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_5
def cmMonMF353_389 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_389 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_389 = qExpansion 1 cmMonMF353_389 := by
  simp only [cmMonZ353_389, cmMonMF353_389, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_389 : TCert 414 cmMonZ353_389 cmMon353_389 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_389_ok

def cmMonZ353_390 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_6
def cmMonMF353_390 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_390 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_390 = qExpansion 1 cmMonMF353_390 := by
  simp only [cmMonZ353_390, cmMonMF353_390, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_390 : TCert 414 cmMonZ353_390 cmMon353_390 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_390_ok

def cmMonZ353_391 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_7
def cmMonMF353_391 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_391 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_391 = qExpansion 1 cmMonMF353_391 := by
  simp only [cmMonZ353_391, cmMonMF353_391, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_391 : TCert 414 cmMonZ353_391 cmMon353_391 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_391_ok

def cmMonZ353_392 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_8
def cmMonMF353_392 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_392 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_392 = qExpansion 1 cmMonMF353_392 := by
  simp only [cmMonZ353_392, cmMonMF353_392, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_392 : TCert 414 cmMonZ353_392 cmMon353_392 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_392_ok

def cmMonZ353_393 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_9
def cmMonMF353_393 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_393 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_393 = qExpansion 1 cmMonMF353_393 := by
  simp only [cmMonZ353_393, cmMonMF353_393, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_393 : TCert 414 cmMonZ353_393 cmMon353_393 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_393_ok

def cmMonZ353_394 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_10
def cmMonMF353_394 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_394 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_394 = qExpansion 1 cmMonMF353_394 := by
  simp only [cmMonZ353_394, cmMonMF353_394, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_394 : TCert 414 cmMonZ353_394 cmMon353_394 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_394_ok

def cmMonZ353_395 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_11
def cmMonMF353_395 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_395 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_395 = qExpansion 1 cmMonMF353_395 := by
  simp only [cmMonZ353_395, cmMonMF353_395, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_395 : TCert 414 cmMonZ353_395 cmMon353_395 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_395_ok

def cmMonZ353_396 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_12
def cmMonMF353_396 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_396 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_396 = qExpansion 1 cmMonMF353_396 := by
  simp only [cmMonZ353_396, cmMonMF353_396, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_396 : TCert 414 cmMonZ353_396 cmMon353_396 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_396_ok

def cmMonZ353_397 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_13
def cmMonMF353_397 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_397 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_397 = qExpansion 1 cmMonMF353_397 := by
  simp only [cmMonZ353_397, cmMonMF353_397, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_397 : TCert 414 cmMonZ353_397 cmMon353_397 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_397_ok

def cmMonZ353_398 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_14
def cmMonMF353_398 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_398 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_398 = qExpansion 1 cmMonMF353_398 := by
  simp only [cmMonZ353_398, cmMonMF353_398, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_398 : TCert 414 cmMonZ353_398 cmMon353_398 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_398_ok

def cmMonZ353_399 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_15
def cmMonMF353_399 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_399 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_399 = qExpansion 1 cmMonMF353_399 := by
  simp only [cmMonZ353_399, cmMonMF353_399, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_399 : TCert 414 cmMonZ353_399 cmMon353_399 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_399_ok

def cmMonZ353_400 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_16
def cmMonMF353_400 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_400 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_400 = qExpansion 1 cmMonMF353_400 := by
  simp only [cmMonZ353_400, cmMonMF353_400, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_400 : TCert 414 cmMonZ353_400 cmMon353_400 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_400_ok

def cmMonZ353_401 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_17
def cmMonMF353_401 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_401 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_401 = qExpansion 1 cmMonMF353_401 := by
  simp only [cmMonZ353_401, cmMonMF353_401, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_401 : TCert 414 cmMonZ353_401 cmMon353_401 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_401_ok

def cmMonZ353_402 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_18
def cmMonMF353_402 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_402 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_402 = qExpansion 1 cmMonMF353_402 := by
  simp only [cmMonZ353_402, cmMonMF353_402, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_402 : TCert 414 cmMonZ353_402 cmMon353_402 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_402_ok

def cmMonZ353_403 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_19
def cmMonMF353_403 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_403 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_403 = qExpansion 1 cmMonMF353_403 := by
  simp only [cmMonZ353_403, cmMonMF353_403, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_403 : TCert 414 cmMonZ353_403 cmMon353_403 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_403_ok

def cmMonZ353_404 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_20
def cmMonMF353_404 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_404 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_404 = qExpansion 1 cmMonMF353_404 := by
  simp only [cmMonZ353_404, cmMonMF353_404, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_404 : TCert 414 cmMonZ353_404 cmMon353_404 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_404_ok

def cmMonZ353_405 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_21
def cmMonMF353_405 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_405 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_405 = qExpansion 1 cmMonMF353_405 := by
  simp only [cmMonZ353_405, cmMonMF353_405, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_405 : TCert 414 cmMonZ353_405 cmMon353_405 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_405_ok

def cmMonZ353_406 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_22
def cmMonMF353_406 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_406 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_406 = qExpansion 1 cmMonMF353_406 := by
  simp only [cmMonZ353_406, cmMonMF353_406, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_406 : TCert 414 cmMonZ353_406 cmMon353_406 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_406_ok

def cmMonZ353_407 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_23
def cmMonMF353_407 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_407 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_407 = qExpansion 1 cmMonMF353_407 := by
  simp only [cmMonZ353_407, cmMonMF353_407, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_407 : TCert 414 cmMonZ353_407 cmMon353_407 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_407_ok

def cmMonZ353_408 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_24
def cmMonMF353_408 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_408 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_408 = qExpansion 1 cmMonMF353_408 := by
  simp only [cmMonZ353_408, cmMonMF353_408, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_408 : TCert 414 cmMonZ353_408 cmMon353_408 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_408_ok

def cmMonZ353_409 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_25
def cmMonMF353_409 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_409 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_409 = qExpansion 1 cmMonMF353_409 := by
  simp only [cmMonZ353_409, cmMonMF353_409, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_409 : TCert 414 cmMonZ353_409 cmMon353_409 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_409_ok

def cmMonZ353_410 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_26
def cmMonMF353_410 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_410 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_410 = qExpansion 1 cmMonMF353_410 := by
  simp only [cmMonZ353_410, cmMonMF353_410, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_410 : TCert 414 cmMonZ353_410 cmMon353_410 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_410_ok

def cmMonZ353_411 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_27
def cmMonMF353_411 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_411 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_411 = qExpansion 1 cmMonMF353_411 := by
  simp only [cmMonZ353_411, cmMonMF353_411, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_411 : TCert 414 cmMonZ353_411 cmMon353_411 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_411_ok

def cmMonZ353_412 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_28
def cmMonMF353_412 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_412 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_412 = qExpansion 1 cmMonMF353_412 := by
  simp only [cmMonZ353_412, cmMonMF353_412, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_412 : TCert 414 cmMonZ353_412 cmMon353_412 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_412_ok

def cmMonZ353_413 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_29
def cmMonMF353_413 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_1.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_413 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_413 = qExpansion 1 cmMonMF353_413 := by
  simp only [cmMonZ353_413, cmMonMF353_413, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_413 : TCert 414 cmMonZ353_413 cmMon353_413 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_413_ok

def cmMonZ353_414 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_2
def cmMonMF353_414 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_414 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_414 = qExpansion 1 cmMonMF353_414 := by
  simp only [cmMonZ353_414, cmMonMF353_414, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_414 : TCert 414 cmMonZ353_414 cmMon353_414 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_414_ok

def cmMonZ353_415 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_3
def cmMonMF353_415 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_415 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_415 = qExpansion 1 cmMonMF353_415 := by
  simp only [cmMonZ353_415, cmMonMF353_415, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_415 : TCert 414 cmMonZ353_415 cmMon353_415 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_415_ok

def cmMonZ353_416 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_4
def cmMonMF353_416 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_416 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_416 = qExpansion 1 cmMonMF353_416 := by
  simp only [cmMonZ353_416, cmMonMF353_416, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_416 : TCert 414 cmMonZ353_416 cmMon353_416 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_416_ok

def cmMonZ353_417 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_5
def cmMonMF353_417 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_417 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_417 = qExpansion 1 cmMonMF353_417 := by
  simp only [cmMonZ353_417, cmMonMF353_417, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_417 : TCert 414 cmMonZ353_417 cmMon353_417 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_417_ok

def cmMonZ353_418 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_6
def cmMonMF353_418 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_418 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_418 = qExpansion 1 cmMonMF353_418 := by
  simp only [cmMonZ353_418, cmMonMF353_418, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_418 : TCert 414 cmMonZ353_418 cmMon353_418 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_418_ok

def cmMonZ353_419 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_7
def cmMonMF353_419 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_419 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_419 = qExpansion 1 cmMonMF353_419 := by
  simp only [cmMonZ353_419, cmMonMF353_419, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_419 : TCert 414 cmMonZ353_419 cmMon353_419 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_419_ok

end

end TauTrack.Level353
