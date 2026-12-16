/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon10_Raw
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

private theorem fact_prime_cmMon_353_10 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_10

def cmMonZ353_350 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_20
def cmMonMF353_350 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_3.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_350 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_350 = qExpansion 1 cmMonMF353_350 := by
  simp only [cmMonZ353_350, cmMonMF353_350, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_350 : TCert 414 cmMonZ353_350 cmMon353_350 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_350_ok

def cmMonZ353_351 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_21
def cmMonMF353_351 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_3.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_351 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_351 = qExpansion 1 cmMonMF353_351 := by
  simp only [cmMonZ353_351, cmMonMF353_351, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_351 : TCert 414 cmMonZ353_351 cmMon353_351 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_351_ok

def cmMonZ353_352 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_22
def cmMonMF353_352 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_3.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_352 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_352 = qExpansion 1 cmMonMF353_352 := by
  simp only [cmMonZ353_352, cmMonMF353_352, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_352 : TCert 414 cmMonZ353_352 cmMon353_352 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_352_ok

def cmMonZ353_353 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_23
def cmMonMF353_353 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_3.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_353 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_353 = qExpansion 1 cmMonMF353_353 := by
  simp only [cmMonZ353_353, cmMonMF353_353, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_353 : TCert 414 cmMonZ353_353 cmMon353_353 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_353_ok

def cmMonZ353_354 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_24
def cmMonMF353_354 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_3.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_354 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_354 = qExpansion 1 cmMonMF353_354 := by
  simp only [cmMonZ353_354, cmMonMF353_354, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_354 : TCert 414 cmMonZ353_354 cmMon353_354 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_354_ok

def cmMonZ353_355 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_0
def cmMonMF353_355 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm))
theorem map_cmMonZ353_355 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_355 = qExpansion 1 cmMonMF353_355 := by
  simp only [cmMonZ353_355, cmMonMF353_355, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_355 : TCert 414 cmMonZ353_355 cmMon353_355 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr cmMon353_355_ok

def cmMonZ353_356 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_1
def cmMonMF353_356 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_356 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_356 = qExpansion 1 cmMonMF353_356 := by
  simp only [cmMonZ353_356, cmMonMF353_356, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_356 : TCert 414 cmMonZ353_356 cmMon353_356 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_356_ok

def cmMonZ353_357 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_2
def cmMonMF353_357 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_357 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_357 = qExpansion 1 cmMonMF353_357 := by
  simp only [cmMonZ353_357, cmMonMF353_357, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_357 : TCert 414 cmMonZ353_357 cmMon353_357 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_357_ok

def cmMonZ353_358 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_3
def cmMonMF353_358 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_358 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_358 = qExpansion 1 cmMonMF353_358 := by
  simp only [cmMonZ353_358, cmMonMF353_358, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_358 : TCert 414 cmMonZ353_358 cmMon353_358 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_358_ok

def cmMonZ353_359 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_4
def cmMonMF353_359 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_359 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_359 = qExpansion 1 cmMonMF353_359 := by
  simp only [cmMonZ353_359, cmMonMF353_359, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_359 : TCert 414 cmMonZ353_359 cmMon353_359 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_359_ok

def cmMonZ353_360 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_5
def cmMonMF353_360 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_360 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_360 = qExpansion 1 cmMonMF353_360 := by
  simp only [cmMonZ353_360, cmMonMF353_360, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_360 : TCert 414 cmMonZ353_360 cmMon353_360 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_360_ok

def cmMonZ353_361 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_6
def cmMonMF353_361 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_361 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_361 = qExpansion 1 cmMonMF353_361 := by
  simp only [cmMonZ353_361, cmMonMF353_361, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_361 : TCert 414 cmMonZ353_361 cmMon353_361 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_361_ok

def cmMonZ353_362 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_7
def cmMonMF353_362 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_362 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_362 = qExpansion 1 cmMonMF353_362 := by
  simp only [cmMonZ353_362, cmMonMF353_362, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_362 : TCert 414 cmMonZ353_362 cmMon353_362 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_362_ok

def cmMonZ353_363 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_8
def cmMonMF353_363 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_363 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_363 = qExpansion 1 cmMonMF353_363 := by
  simp only [cmMonZ353_363, cmMonMF353_363, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_363 : TCert 414 cmMonZ353_363 cmMon353_363 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_363_ok

def cmMonZ353_364 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_9
def cmMonMF353_364 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_364 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_364 = qExpansion 1 cmMonMF353_364 := by
  simp only [cmMonZ353_364, cmMonMF353_364, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_364 : TCert 414 cmMonZ353_364 cmMon353_364 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_364_ok

def cmMonZ353_365 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_10
def cmMonMF353_365 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_365 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_365 = qExpansion 1 cmMonMF353_365 := by
  simp only [cmMonZ353_365, cmMonMF353_365, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_365 : TCert 414 cmMonZ353_365 cmMon353_365 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_365_ok

def cmMonZ353_366 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_11
def cmMonMF353_366 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_366 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_366 = qExpansion 1 cmMonMF353_366 := by
  simp only [cmMonZ353_366, cmMonMF353_366, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_366 : TCert 414 cmMonZ353_366 cmMon353_366 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_366_ok

def cmMonZ353_367 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_12
def cmMonMF353_367 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_367 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_367 = qExpansion 1 cmMonMF353_367 := by
  simp only [cmMonZ353_367, cmMonMF353_367, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_367 : TCert 414 cmMonZ353_367 cmMon353_367 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_367_ok

def cmMonZ353_368 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_13
def cmMonMF353_368 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_368 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_368 = qExpansion 1 cmMonMF353_368 := by
  simp only [cmMonZ353_368, cmMonMF353_368, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_368 : TCert 414 cmMonZ353_368 cmMon353_368 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_368_ok

def cmMonZ353_369 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_14
def cmMonMF353_369 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_369 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_369 = qExpansion 1 cmMonMF353_369 := by
  simp only [cmMonZ353_369, cmMonMF353_369, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_369 : TCert 414 cmMonZ353_369 cmMon353_369 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_369_ok

def cmMonZ353_370 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_15
def cmMonMF353_370 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_370 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_370 = qExpansion 1 cmMonMF353_370 := by
  simp only [cmMonZ353_370, cmMonMF353_370, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_370 : TCert 414 cmMonZ353_370 cmMon353_370 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_370_ok

def cmMonZ353_371 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_16
def cmMonMF353_371 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_371 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_371 = qExpansion 1 cmMonMF353_371 := by
  simp only [cmMonZ353_371, cmMonMF353_371, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_371 : TCert 414 cmMonZ353_371 cmMon353_371 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_371_ok

def cmMonZ353_372 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_17
def cmMonMF353_372 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_372 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_372 = qExpansion 1 cmMonMF353_372 := by
  simp only [cmMonZ353_372, cmMonMF353_372, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_372 : TCert 414 cmMonZ353_372 cmMon353_372 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_372_ok

def cmMonZ353_373 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_18
def cmMonMF353_373 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_373 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_373 = qExpansion 1 cmMonMF353_373 := by
  simp only [cmMonZ353_373, cmMonMF353_373, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_373 : TCert 414 cmMonZ353_373 cmMon353_373 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_373_ok

def cmMonZ353_374 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_19
def cmMonMF353_374 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_374 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_374 = qExpansion 1 cmMonMF353_374 := by
  simp only [cmMonZ353_374, cmMonMF353_374, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_374 : TCert 414 cmMonZ353_374 cmMon353_374 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_374_ok

def cmMonZ353_375 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_20
def cmMonMF353_375 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_375 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_375 = qExpansion 1 cmMonMF353_375 := by
  simp only [cmMonZ353_375, cmMonMF353_375, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_375 : TCert 414 cmMonZ353_375 cmMon353_375 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_375_ok

def cmMonZ353_376 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_21
def cmMonMF353_376 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_376 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_376 = qExpansion 1 cmMonMF353_376 := by
  simp only [cmMonZ353_376, cmMonMF353_376, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_376 : TCert 414 cmMonZ353_376 cmMon353_376 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_376_ok

def cmMonZ353_377 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_22
def cmMonMF353_377 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_377 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_377 = qExpansion 1 cmMonMF353_377 := by
  simp only [cmMonZ353_377, cmMonMF353_377, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_377 : TCert 414 cmMonZ353_377 cmMon353_377 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_377_ok

def cmMonZ353_378 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_23
def cmMonMF353_378 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_378 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_378 = qExpansion 1 cmMonMF353_378 := by
  simp only [cmMonZ353_378, cmMonMF353_378, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_378 : TCert 414 cmMonZ353_378 cmMon353_378 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_378_ok

def cmMonZ353_379 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_24
def cmMonMF353_379 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_379 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_379 = qExpansion 1 cmMonMF353_379 := by
  simp only [cmMonZ353_379, cmMonMF353_379, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_379 : TCert 414 cmMonZ353_379 cmMon353_379 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_379_ok

def cmMonZ353_380 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_25
def cmMonMF353_380 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_380 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_380 = qExpansion 1 cmMonMF353_380 := by
  simp only [cmMonZ353_380, cmMonMF353_380, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_380 : TCert 414 cmMonZ353_380 cmMon353_380 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_380_ok

def cmMonZ353_381 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_26
def cmMonMF353_381 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_381 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_381 = qExpansion 1 cmMonMF353_381 := by
  simp only [cmMonZ353_381, cmMonMF353_381, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_381 : TCert 414 cmMonZ353_381 cmMon353_381 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_381_ok

def cmMonZ353_382 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_27
def cmMonMF353_382 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_382 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_382 = qExpansion 1 cmMonMF353_382 := by
  simp only [cmMonZ353_382, cmMonMF353_382, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_382 : TCert 414 cmMonZ353_382 cmMon353_382 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_382_ok

def cmMonZ353_383 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_28
def cmMonMF353_383 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_383 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_383 = qExpansion 1 cmMonMF353_383 := by
  simp only [cmMonZ353_383, cmMonMF353_383, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_383 : TCert 414 cmMonZ353_383 cmMon353_383 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_383_ok

def cmMonZ353_384 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_29
def cmMonMF353_384 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (g353_0.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_384 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_384 = qExpansion 1 cmMonMF353_384 := by
  simp only [cmMonZ353_384, cmMonMF353_384, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_384 : TCert 414 cmMonZ353_384 cmMon353_384 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_384_ok

end

end TauTrack.Level353
