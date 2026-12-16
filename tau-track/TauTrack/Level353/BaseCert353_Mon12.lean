/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon12_Raw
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

private theorem fact_prime_cmMon_353_12 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_12

def cmMonZ353_420 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_8
def cmMonMF353_420 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_420 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_420 = qExpansion 1 cmMonMF353_420 := by
  simp only [cmMonZ353_420, cmMonMF353_420, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_420 : TCert 414 cmMonZ353_420 cmMon353_420 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_420_ok

def cmMonZ353_421 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_9
def cmMonMF353_421 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_421 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_421 = qExpansion 1 cmMonMF353_421 := by
  simp only [cmMonZ353_421, cmMonMF353_421, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_421 : TCert 414 cmMonZ353_421 cmMon353_421 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_421_ok

def cmMonZ353_422 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_10
def cmMonMF353_422 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_422 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_422 = qExpansion 1 cmMonMF353_422 := by
  simp only [cmMonZ353_422, cmMonMF353_422, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_422 : TCert 414 cmMonZ353_422 cmMon353_422 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_422_ok

def cmMonZ353_423 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_11
def cmMonMF353_423 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_423 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_423 = qExpansion 1 cmMonMF353_423 := by
  simp only [cmMonZ353_423, cmMonMF353_423, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_423 : TCert 414 cmMonZ353_423 cmMon353_423 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_423_ok

def cmMonZ353_424 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_12
def cmMonMF353_424 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_424 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_424 = qExpansion 1 cmMonMF353_424 := by
  simp only [cmMonZ353_424, cmMonMF353_424, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_424 : TCert 414 cmMonZ353_424 cmMon353_424 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_424_ok

def cmMonZ353_425 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_19
def cmMonMF353_425 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_425 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_425 = qExpansion 1 cmMonMF353_425 := by
  simp only [cmMonZ353_425, cmMonMF353_425, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_425 : TCert 414 cmMonZ353_425 cmMon353_425 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_425_ok

def cmMonZ353_426 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_20
def cmMonMF353_426 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_426 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_426 = qExpansion 1 cmMonMF353_426 := by
  simp only [cmMonZ353_426, cmMonMF353_426, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_426 : TCert 414 cmMonZ353_426 cmMon353_426 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_426_ok

def cmMonZ353_427 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_21
def cmMonMF353_427 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_427 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_427 = qExpansion 1 cmMonMF353_427 := by
  simp only [cmMonZ353_427, cmMonMF353_427, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_427 : TCert 414 cmMonZ353_427 cmMon353_427 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_427_ok

def cmMonZ353_428 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_22
def cmMonMF353_428 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_428 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_428 = qExpansion 1 cmMonMF353_428 := by
  simp only [cmMonZ353_428, cmMonMF353_428, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_428 : TCert 414 cmMonZ353_428 cmMon353_428 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_428_ok

def cmMonZ353_429 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_23
def cmMonMF353_429 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_429 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_429 = qExpansion 1 cmMonMF353_429 := by
  simp only [cmMonZ353_429, cmMonMF353_429, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_429 : TCert 414 cmMonZ353_429 cmMon353_429 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_429_ok

def cmMonZ353_430 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_24
def cmMonMF353_430 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_430 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_430 = qExpansion 1 cmMonMF353_430 := by
  simp only [cmMonZ353_430, cmMonMF353_430, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_430 : TCert 414 cmMonZ353_430 cmMon353_430 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_430_ok

def cmMonZ353_431 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_25
def cmMonMF353_431 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_431 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_431 = qExpansion 1 cmMonMF353_431 := by
  simp only [cmMonZ353_431, cmMonMF353_431, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_431 : TCert 414 cmMonZ353_431 cmMon353_431 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_431_ok

def cmMonZ353_432 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_26
def cmMonMF353_432 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_432 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_432 = qExpansion 1 cmMonMF353_432 := by
  simp only [cmMonZ353_432, cmMonMF353_432, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_432 : TCert 414 cmMonZ353_432 cmMon353_432 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_432_ok

def cmMonZ353_433 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_27
def cmMonMF353_433 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_433 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_433 = qExpansion 1 cmMonMF353_433 := by
  simp only [cmMonZ353_433, cmMonMF353_433, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_433 : TCert 414 cmMonZ353_433 cmMon353_433 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_433_ok

def cmMonZ353_434 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_28
def cmMonMF353_434 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_434 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_434 = qExpansion 1 cmMonMF353_434 := by
  simp only [cmMonZ353_434, cmMonMF353_434, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_434 : TCert 414 cmMonZ353_434 cmMon353_434 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_434_ok

def cmMonZ353_435 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_29
def cmMonMF353_435 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_2.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_435 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_435 = qExpansion 1 cmMonMF353_435 := by
  simp only [cmMonZ353_435, cmMonMF353_435, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_435 : TCert 414 cmMonZ353_435 cmMon353_435 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_435_ok

def cmMonZ353_436 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_19
def cmMonMF353_436 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_3.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_436 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_436 = qExpansion 1 cmMonMF353_436 := by
  simp only [cmMonZ353_436, cmMonMF353_436, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_436 : TCert 414 cmMonZ353_436 cmMon353_436 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_436_ok

def cmMonZ353_437 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_20
def cmMonMF353_437 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_3.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_437 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_437 = qExpansion 1 cmMonMF353_437 := by
  simp only [cmMonZ353_437, cmMonMF353_437, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_437 : TCert 414 cmMonZ353_437 cmMon353_437 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_437_ok

def cmMonZ353_438 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_21
def cmMonMF353_438 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_3.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_438 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_438 = qExpansion 1 cmMonMF353_438 := by
  simp only [cmMonZ353_438, cmMonMF353_438, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_438 : TCert 414 cmMonZ353_438 cmMon353_438 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_438_ok

def cmMonZ353_439 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_22
def cmMonMF353_439 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_3.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_439 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_439 = qExpansion 1 cmMonMF353_439 := by
  simp only [cmMonZ353_439, cmMonMF353_439, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_439 : TCert 414 cmMonZ353_439 cmMon353_439 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_439_ok

def cmMonZ353_440 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_23
def cmMonMF353_440 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_3.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_440 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_440 = qExpansion 1 cmMonMF353_440 := by
  simp only [cmMonZ353_440, cmMonMF353_440, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_440 : TCert 414 cmMonZ353_440 cmMon353_440 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_440_ok

def cmMonZ353_441 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_24
def cmMonMF353_441 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_3.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_441 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_441 = qExpansion 1 cmMonMF353_441 := by
  simp only [cmMonZ353_441, cmMonMF353_441, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_441 : TCert 414 cmMonZ353_441 cmMon353_441 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_441_ok

def cmMonZ353_442 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0
def cmMonMF353_442 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_0.thetaForm))
theorem map_cmMonZ353_442 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_442 = qExpansion 1 cmMonMF353_442 := by
  simp only [cmMonZ353_442, cmMonMF353_442, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_442 : TCert 414 cmMonZ353_442 cmMon353_442 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr cmMon353_442_ok

def cmMonZ353_443 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_1
def cmMonMF353_443 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_443 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_443 = qExpansion 1 cmMonMF353_443 := by
  simp only [cmMonZ353_443, cmMonMF353_443, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_443 : TCert 414 cmMonZ353_443 cmMon353_443 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_443_ok

def cmMonZ353_444 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_2
def cmMonMF353_444 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_444 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_444 = qExpansion 1 cmMonMF353_444 := by
  simp only [cmMonZ353_444, cmMonMF353_444, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_444 : TCert 414 cmMonZ353_444 cmMon353_444 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_444_ok

def cmMonZ353_445 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_3
def cmMonMF353_445 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_445 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_445 = qExpansion 1 cmMonMF353_445 := by
  simp only [cmMonZ353_445, cmMonMF353_445, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_445 : TCert 414 cmMonZ353_445 cmMon353_445 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_445_ok

def cmMonZ353_446 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_4
def cmMonMF353_446 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_446 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_446 = qExpansion 1 cmMonMF353_446 := by
  simp only [cmMonZ353_446, cmMonMF353_446, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_446 : TCert 414 cmMonZ353_446 cmMon353_446 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_446_ok

def cmMonZ353_447 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_5
def cmMonMF353_447 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_447 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_447 = qExpansion 1 cmMonMF353_447 := by
  simp only [cmMonZ353_447, cmMonMF353_447, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_447 : TCert 414 cmMonZ353_447 cmMon353_447 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_447_ok

def cmMonZ353_448 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_6
def cmMonMF353_448 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_448 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_448 = qExpansion 1 cmMonMF353_448 := by
  simp only [cmMonZ353_448, cmMonMF353_448, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_448 : TCert 414 cmMonZ353_448 cmMon353_448 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_448_ok

def cmMonZ353_449 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_7
def cmMonMF353_449 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_449 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_449 = qExpansion 1 cmMonMF353_449 := by
  simp only [cmMonZ353_449, cmMonMF353_449, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_449 : TCert 414 cmMonZ353_449 cmMon353_449 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_449_ok

def cmMonZ353_450 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_8
def cmMonMF353_450 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_450 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_450 = qExpansion 1 cmMonMF353_450 := by
  simp only [cmMonZ353_450, cmMonMF353_450, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_450 : TCert 414 cmMonZ353_450 cmMon353_450 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_450_ok

def cmMonZ353_451 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_9
def cmMonMF353_451 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_451 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_451 = qExpansion 1 cmMonMF353_451 := by
  simp only [cmMonZ353_451, cmMonMF353_451, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_451 : TCert 414 cmMonZ353_451 cmMon353_451 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_451_ok

def cmMonZ353_452 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_10
def cmMonMF353_452 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_452 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_452 = qExpansion 1 cmMonMF353_452 := by
  simp only [cmMonZ353_452, cmMonMF353_452, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_452 : TCert 414 cmMonZ353_452 cmMon353_452 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_452_ok

def cmMonZ353_453 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_11
def cmMonMF353_453 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_453 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_453 = qExpansion 1 cmMonMF353_453 := by
  simp only [cmMonZ353_453, cmMonMF353_453, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_453 : TCert 414 cmMonZ353_453 cmMon353_453 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_453_ok

def cmMonZ353_454 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_12
def cmMonMF353_454 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_454 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_454 = qExpansion 1 cmMonMF353_454 := by
  simp only [cmMonZ353_454, cmMonMF353_454, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_454 : TCert 414 cmMonZ353_454 cmMon353_454 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_454_ok

end

end TauTrack.Level353
