/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon8_Raw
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

private theorem fact_prime_cmMon_353_8 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_8

def cmMonZ353_280 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_12
def cmMonMF353_280 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_280 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_280 = qExpansion 1 cmMonMF353_280 := by
  simp only [cmMonZ353_280, cmMonMF353_280, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_280 : TCert 414 cmMonZ353_280 cmMon353_280 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_280_ok

def cmMonZ353_281 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_13
def cmMonMF353_281 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_281 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_281 = qExpansion 1 cmMonMF353_281 := by
  simp only [cmMonZ353_281, cmMonMF353_281, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_281 : TCert 414 cmMonZ353_281 cmMon353_281 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_281_ok

def cmMonZ353_282 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_14
def cmMonMF353_282 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_282 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_282 = qExpansion 1 cmMonMF353_282 := by
  simp only [cmMonZ353_282, cmMonMF353_282, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_282 : TCert 414 cmMonZ353_282 cmMon353_282 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_282_ok

def cmMonZ353_283 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_15
def cmMonMF353_283 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_283 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_283 = qExpansion 1 cmMonMF353_283 := by
  simp only [cmMonZ353_283, cmMonMF353_283, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_283 : TCert 414 cmMonZ353_283 cmMon353_283 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_283_ok

def cmMonZ353_284 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_16
def cmMonMF353_284 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_284 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_284 = qExpansion 1 cmMonMF353_284 := by
  simp only [cmMonZ353_284, cmMonMF353_284, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_284 : TCert 414 cmMonZ353_284 cmMon353_284 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_284_ok

def cmMonZ353_285 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_17
def cmMonMF353_285 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_285 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_285 = qExpansion 1 cmMonMF353_285 := by
  simp only [cmMonZ353_285, cmMonMF353_285, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_285 : TCert 414 cmMonZ353_285 cmMon353_285 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_285_ok

def cmMonZ353_286 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_18
def cmMonMF353_286 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_286 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_286 = qExpansion 1 cmMonMF353_286 := by
  simp only [cmMonZ353_286, cmMonMF353_286, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_286 : TCert 414 cmMonZ353_286 cmMon353_286 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_286_ok

def cmMonZ353_287 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_19
def cmMonMF353_287 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_287 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_287 = qExpansion 1 cmMonMF353_287 := by
  simp only [cmMonZ353_287, cmMonMF353_287, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_287 : TCert 414 cmMonZ353_287 cmMon353_287 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_287_ok

def cmMonZ353_288 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_20
def cmMonMF353_288 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_288 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_288 = qExpansion 1 cmMonMF353_288 := by
  simp only [cmMonZ353_288, cmMonMF353_288, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_288 : TCert 414 cmMonZ353_288 cmMon353_288 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_288_ok

def cmMonZ353_289 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_21
def cmMonMF353_289 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_289 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_289 = qExpansion 1 cmMonMF353_289 := by
  simp only [cmMonZ353_289, cmMonMF353_289, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_289 : TCert 414 cmMonZ353_289 cmMon353_289 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_289_ok

def cmMonZ353_290 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_22
def cmMonMF353_290 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_290 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_290 = qExpansion 1 cmMonMF353_290 := by
  simp only [cmMonZ353_290, cmMonMF353_290, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_290 : TCert 414 cmMonZ353_290 cmMon353_290 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_290_ok

def cmMonZ353_291 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_23
def cmMonMF353_291 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_291 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_291 = qExpansion 1 cmMonMF353_291 := by
  simp only [cmMonZ353_291, cmMonMF353_291, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_291 : TCert 414 cmMonZ353_291 cmMon353_291 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_291_ok

def cmMonZ353_292 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_24
def cmMonMF353_292 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_292 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_292 = qExpansion 1 cmMonMF353_292 := by
  simp only [cmMonZ353_292, cmMonMF353_292, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_292 : TCert 414 cmMonZ353_292 cmMon353_292 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_292_ok

def cmMonZ353_293 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_25
def cmMonMF353_293 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_293 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_293 = qExpansion 1 cmMonMF353_293 := by
  simp only [cmMonZ353_293, cmMonMF353_293, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_293 : TCert 414 cmMonZ353_293 cmMon353_293 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_293_ok

def cmMonZ353_294 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_26
def cmMonMF353_294 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_294 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_294 = qExpansion 1 cmMonMF353_294 := by
  simp only [cmMonZ353_294, cmMonMF353_294, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_294 : TCert 414 cmMonZ353_294 cmMon353_294 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_294_ok

def cmMonZ353_295 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_27
def cmMonMF353_295 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_295 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_295 = qExpansion 1 cmMonMF353_295 := by
  simp only [cmMonZ353_295, cmMonMF353_295, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_295 : TCert 414 cmMonZ353_295 cmMon353_295 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_295_ok

def cmMonZ353_296 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_28
def cmMonMF353_296 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_296 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_296 = qExpansion 1 cmMonMF353_296 := by
  simp only [cmMonZ353_296, cmMonMF353_296, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_296 : TCert 414 cmMonZ353_296 cmMon353_296 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_296_ok

def cmMonZ353_297 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_29
def cmMonMF353_297 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_297 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_297 = qExpansion 1 cmMonMF353_297 := by
  simp only [cmMonZ353_297, cmMonMF353_297, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_297 : TCert 414 cmMonZ353_297 cmMon353_297 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_297_ok

def cmMonZ353_298 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_1
def cmMonMF353_298 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_298 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_298 = qExpansion 1 cmMonMF353_298 := by
  simp only [cmMonZ353_298, cmMonMF353_298, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_298 : TCert 414 cmMonZ353_298 cmMon353_298 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_298_ok

def cmMonZ353_299 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_2
def cmMonMF353_299 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_299 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_299 = qExpansion 1 cmMonMF353_299 := by
  simp only [cmMonZ353_299, cmMonMF353_299, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_299 : TCert 414 cmMonZ353_299 cmMon353_299 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_299_ok

def cmMonZ353_300 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_3
def cmMonMF353_300 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_300 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_300 = qExpansion 1 cmMonMF353_300 := by
  simp only [cmMonZ353_300, cmMonMF353_300, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_300 : TCert 414 cmMonZ353_300 cmMon353_300 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_300_ok

def cmMonZ353_301 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_4
def cmMonMF353_301 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_301 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_301 = qExpansion 1 cmMonMF353_301 := by
  simp only [cmMonZ353_301, cmMonMF353_301, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_301 : TCert 414 cmMonZ353_301 cmMon353_301 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_301_ok

def cmMonZ353_302 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_5
def cmMonMF353_302 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_302 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_302 = qExpansion 1 cmMonMF353_302 := by
  simp only [cmMonZ353_302, cmMonMF353_302, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_302 : TCert 414 cmMonZ353_302 cmMon353_302 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_302_ok

def cmMonZ353_303 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_6
def cmMonMF353_303 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_303 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_303 = qExpansion 1 cmMonMF353_303 := by
  simp only [cmMonZ353_303, cmMonMF353_303, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_303 : TCert 414 cmMonZ353_303 cmMon353_303 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_303_ok

def cmMonZ353_304 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_7
def cmMonMF353_304 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_304 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_304 = qExpansion 1 cmMonMF353_304 := by
  simp only [cmMonZ353_304, cmMonMF353_304, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_304 : TCert 414 cmMonZ353_304 cmMon353_304 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_304_ok

def cmMonZ353_305 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_8
def cmMonMF353_305 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_305 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_305 = qExpansion 1 cmMonMF353_305 := by
  simp only [cmMonZ353_305, cmMonMF353_305, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_305 : TCert 414 cmMonZ353_305 cmMon353_305 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_305_ok

def cmMonZ353_306 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_9
def cmMonMF353_306 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_306 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_306 = qExpansion 1 cmMonMF353_306 := by
  simp only [cmMonZ353_306, cmMonMF353_306, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_306 : TCert 414 cmMonZ353_306 cmMon353_306 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_306_ok

def cmMonZ353_307 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_10
def cmMonMF353_307 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_307 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_307 = qExpansion 1 cmMonMF353_307 := by
  simp only [cmMonZ353_307, cmMonMF353_307, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_307 : TCert 414 cmMonZ353_307 cmMon353_307 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_307_ok

def cmMonZ353_308 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_11
def cmMonMF353_308 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_308 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_308 = qExpansion 1 cmMonMF353_308 := by
  simp only [cmMonZ353_308, cmMonMF353_308, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_308 : TCert 414 cmMonZ353_308 cmMon353_308 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_308_ok

def cmMonZ353_309 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_12
def cmMonMF353_309 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_309 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_309 = qExpansion 1 cmMonMF353_309 := by
  simp only [cmMonZ353_309, cmMonMF353_309, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_309 : TCert 414 cmMonZ353_309 cmMon353_309 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_309_ok

def cmMonZ353_310 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_13
def cmMonMF353_310 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_310 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_310 = qExpansion 1 cmMonMF353_310 := by
  simp only [cmMonZ353_310, cmMonMF353_310, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_310 : TCert 414 cmMonZ353_310 cmMon353_310 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_310_ok

def cmMonZ353_311 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_14
def cmMonMF353_311 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_311 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_311 = qExpansion 1 cmMonMF353_311 := by
  simp only [cmMonZ353_311, cmMonMF353_311, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_311 : TCert 414 cmMonZ353_311 cmMon353_311 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_311_ok

def cmMonZ353_312 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_15
def cmMonMF353_312 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_312 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_312 = qExpansion 1 cmMonMF353_312 := by
  simp only [cmMonZ353_312, cmMonMF353_312, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_312 : TCert 414 cmMonZ353_312 cmMon353_312 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_312_ok

def cmMonZ353_313 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_16
def cmMonMF353_313 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_313 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_313 = qExpansion 1 cmMonMF353_313 := by
  simp only [cmMonZ353_313, cmMonMF353_313, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_313 : TCert 414 cmMonZ353_313 cmMon353_313 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_313_ok

def cmMonZ353_314 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_17
def cmMonMF353_314 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_1.thetaForm)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_314 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_314 = qExpansion 1 cmMonMF353_314 := by
  simp only [cmMonZ353_314, cmMonMF353_314, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_314 : TCert 414 cmMonZ353_314 cmMon353_314 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_314_ok

end

end TauTrack.Level353
