/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon9_Raw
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

private theorem fact_prime_cmMon_353_9 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_9

def cmMonZ353_315 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_18
def cmMonMF353_315 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_315 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_315 = qExpansion 1 cmMonMF353_315 := by
  simp only [cmMonZ353_315, cmMonMF353_315, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_315 : TCert 414 cmMonZ353_315 cmMon353_315 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_315_ok

def cmMonZ353_316 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_19
def cmMonMF353_316 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_316 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_316 = qExpansion 1 cmMonMF353_316 := by
  simp only [cmMonZ353_316, cmMonMF353_316, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_316 : TCert 414 cmMonZ353_316 cmMon353_316 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_316_ok

def cmMonZ353_317 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_20
def cmMonMF353_317 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_317 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_317 = qExpansion 1 cmMonMF353_317 := by
  simp only [cmMonZ353_317, cmMonMF353_317, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_317 : TCert 414 cmMonZ353_317 cmMon353_317 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_317_ok

def cmMonZ353_318 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_21
def cmMonMF353_318 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_318 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_318 = qExpansion 1 cmMonMF353_318 := by
  simp only [cmMonZ353_318, cmMonMF353_318, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_318 : TCert 414 cmMonZ353_318 cmMon353_318 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_318_ok

def cmMonZ353_319 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_22
def cmMonMF353_319 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_319 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_319 = qExpansion 1 cmMonMF353_319 := by
  simp only [cmMonZ353_319, cmMonMF353_319, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_319 : TCert 414 cmMonZ353_319 cmMon353_319 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_319_ok

def cmMonZ353_320 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_23
def cmMonMF353_320 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_320 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_320 = qExpansion 1 cmMonMF353_320 := by
  simp only [cmMonZ353_320, cmMonMF353_320, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_320 : TCert 414 cmMonZ353_320 cmMon353_320 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_320_ok

def cmMonZ353_321 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_24
def cmMonMF353_321 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_321 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_321 = qExpansion 1 cmMonMF353_321 := by
  simp only [cmMonZ353_321, cmMonMF353_321, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_321 : TCert 414 cmMonZ353_321 cmMon353_321 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_321_ok

def cmMonZ353_322 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_25
def cmMonMF353_322 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_322 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_322 = qExpansion 1 cmMonMF353_322 := by
  simp only [cmMonZ353_322, cmMonMF353_322, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_322 : TCert 414 cmMonZ353_322 cmMon353_322 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_322_ok

def cmMonZ353_323 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_26
def cmMonMF353_323 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_323 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_323 = qExpansion 1 cmMonMF353_323 := by
  simp only [cmMonZ353_323, cmMonMF353_323, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_323 : TCert 414 cmMonZ353_323 cmMon353_323 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_323_ok

def cmMonZ353_324 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_27
def cmMonMF353_324 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_324 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_324 = qExpansion 1 cmMonMF353_324 := by
  simp only [cmMonZ353_324, cmMonMF353_324, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_324 : TCert 414 cmMonZ353_324 cmMon353_324 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_324_ok

def cmMonZ353_325 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_28
def cmMonMF353_325 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_325 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_325 = qExpansion 1 cmMonMF353_325 := by
  simp only [cmMonZ353_325, cmMonMF353_325, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_325 : TCert 414 cmMonZ353_325 cmMon353_325 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_325_ok

def cmMonZ353_326 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_29
def cmMonMF353_326 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_326 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_326 = qExpansion 1 cmMonMF353_326 := by
  simp only [cmMonZ353_326, cmMonMF353_326, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_326 : TCert 414 cmMonZ353_326 cmMon353_326 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_326_ok

def cmMonZ353_327 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_2
def cmMonMF353_327 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_327 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_327 = qExpansion 1 cmMonMF353_327 := by
  simp only [cmMonZ353_327, cmMonMF353_327, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_327 : TCert 414 cmMonZ353_327 cmMon353_327 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_327_ok

def cmMonZ353_328 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_3
def cmMonMF353_328 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_328 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_328 = qExpansion 1 cmMonMF353_328 := by
  simp only [cmMonZ353_328, cmMonMF353_328, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_328 : TCert 414 cmMonZ353_328 cmMon353_328 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_328_ok

def cmMonZ353_329 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_4
def cmMonMF353_329 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_329 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_329 = qExpansion 1 cmMonMF353_329 := by
  simp only [cmMonZ353_329, cmMonMF353_329, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_329 : TCert 414 cmMonZ353_329 cmMon353_329 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_329_ok

def cmMonZ353_330 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_5
def cmMonMF353_330 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_330 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_330 = qExpansion 1 cmMonMF353_330 := by
  simp only [cmMonZ353_330, cmMonMF353_330, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_330 : TCert 414 cmMonZ353_330 cmMon353_330 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_330_ok

def cmMonZ353_331 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_6
def cmMonMF353_331 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_331 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_331 = qExpansion 1 cmMonMF353_331 := by
  simp only [cmMonZ353_331, cmMonMF353_331, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_331 : TCert 414 cmMonZ353_331 cmMon353_331 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_331_ok

def cmMonZ353_332 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_7
def cmMonMF353_332 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_332 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_332 = qExpansion 1 cmMonMF353_332 := by
  simp only [cmMonZ353_332, cmMonMF353_332, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_332 : TCert 414 cmMonZ353_332 cmMon353_332 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_332_ok

def cmMonZ353_333 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_8
def cmMonMF353_333 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_333 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_333 = qExpansion 1 cmMonMF353_333 := by
  simp only [cmMonZ353_333, cmMonMF353_333, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_333 : TCert 414 cmMonZ353_333 cmMon353_333 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_333_ok

def cmMonZ353_334 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_9
def cmMonMF353_334 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_334 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_334 = qExpansion 1 cmMonMF353_334 := by
  simp only [cmMonZ353_334, cmMonMF353_334, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_334 : TCert 414 cmMonZ353_334 cmMon353_334 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_334_ok

def cmMonZ353_335 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_10
def cmMonMF353_335 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_335 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_335 = qExpansion 1 cmMonMF353_335 := by
  simp only [cmMonZ353_335, cmMonMF353_335, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_335 : TCert 414 cmMonZ353_335 cmMon353_335 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_335_ok

def cmMonZ353_336 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_11
def cmMonMF353_336 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_336 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_336 = qExpansion 1 cmMonMF353_336 := by
  simp only [cmMonZ353_336, cmMonMF353_336, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_336 : TCert 414 cmMonZ353_336 cmMon353_336 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_336_ok

def cmMonZ353_337 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_12
def cmMonMF353_337 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_337 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_337 = qExpansion 1 cmMonMF353_337 := by
  simp only [cmMonZ353_337, cmMonMF353_337, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_337 : TCert 414 cmMonZ353_337 cmMon353_337 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_337_ok

def cmMonZ353_338 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_19
def cmMonMF353_338 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_338 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_338 = qExpansion 1 cmMonMF353_338 := by
  simp only [cmMonZ353_338, cmMonMF353_338, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_338 : TCert 414 cmMonZ353_338 cmMon353_338 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_338_ok

def cmMonZ353_339 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_20
def cmMonMF353_339 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_339 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_339 = qExpansion 1 cmMonMF353_339 := by
  simp only [cmMonZ353_339, cmMonMF353_339, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_339 : TCert 414 cmMonZ353_339 cmMon353_339 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_339_ok

def cmMonZ353_340 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_21
def cmMonMF353_340 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_340 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_340 = qExpansion 1 cmMonMF353_340 := by
  simp only [cmMonZ353_340, cmMonMF353_340, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_340 : TCert 414 cmMonZ353_340 cmMon353_340 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_340_ok

def cmMonZ353_341 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_22
def cmMonMF353_341 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_341 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_341 = qExpansion 1 cmMonMF353_341 := by
  simp only [cmMonZ353_341, cmMonMF353_341, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_341 : TCert 414 cmMonZ353_341 cmMon353_341 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_341_ok

def cmMonZ353_342 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_23
def cmMonMF353_342 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_342 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_342 = qExpansion 1 cmMonMF353_342 := by
  simp only [cmMonZ353_342, cmMonMF353_342, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_342 : TCert 414 cmMonZ353_342 cmMon353_342 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_342_ok

def cmMonZ353_343 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_24
def cmMonMF353_343 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_343 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_343 = qExpansion 1 cmMonMF353_343 := by
  simp only [cmMonZ353_343, cmMonMF353_343, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_343 : TCert 414 cmMonZ353_343 cmMon353_343 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_343_ok

def cmMonZ353_344 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_25
def cmMonMF353_344 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_344 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_344 = qExpansion 1 cmMonMF353_344 := by
  simp only [cmMonZ353_344, cmMonMF353_344, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_344 : TCert 414 cmMonZ353_344 cmMon353_344 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_344_ok

def cmMonZ353_345 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_26
def cmMonMF353_345 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_345 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_345 = qExpansion 1 cmMonMF353_345 := by
  simp only [cmMonZ353_345, cmMonMF353_345, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_345 : TCert 414 cmMonZ353_345 cmMon353_345 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_345_ok

def cmMonZ353_346 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_27
def cmMonMF353_346 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_346 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_346 = qExpansion 1 cmMonMF353_346 := by
  simp only [cmMonZ353_346, cmMonMF353_346, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_346 : TCert 414 cmMonZ353_346 cmMon353_346 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_346_ok

def cmMonZ353_347 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_28
def cmMonMF353_347 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_347 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_347 = qExpansion 1 cmMonMF353_347 := by
  simp only [cmMonZ353_347, cmMonMF353_347, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_347 : TCert 414 cmMonZ353_347 cmMon353_347 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_347_ok

def cmMonZ353_348 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_29
def cmMonMF353_348 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_2.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_348 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_348 = qExpansion 1 cmMonMF353_348 := by
  simp only [cmMonZ353_348, cmMonMF353_348, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_348 : TCert 414 cmMonZ353_348 cmMon353_348 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_348_ok

def cmMonZ353_349 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_19
def cmMonMF353_349 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_3.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_349 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_349 = qExpansion 1 cmMonMF353_349 := by
  simp only [cmMonZ353_349, cmMonMF353_349, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_349 : TCert 414 cmMonZ353_349 cmMon353_349 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_349_ok

end

end TauTrack.Level353
