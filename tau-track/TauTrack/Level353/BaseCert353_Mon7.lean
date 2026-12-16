/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon7_Raw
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

private theorem fact_prime_cmMon_353_7 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_7

def cmMonZ353_245 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_8
def cmMonMF353_245 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_245 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_245 = qExpansion 1 cmMonMF353_245 := by
  simp only [cmMonZ353_245, cmMonMF353_245, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_245 : TCert 414 cmMonZ353_245 cmMon353_245 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_245_ok

def cmMonZ353_246 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_9
def cmMonMF353_246 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_246 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_246 = qExpansion 1 cmMonMF353_246 := by
  simp only [cmMonZ353_246, cmMonMF353_246, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_246 : TCert 414 cmMonZ353_246 cmMon353_246 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_246_ok

def cmMonZ353_247 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_10
def cmMonMF353_247 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_247 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_247 = qExpansion 1 cmMonMF353_247 := by
  simp only [cmMonZ353_247, cmMonMF353_247, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_247 : TCert 414 cmMonZ353_247 cmMon353_247 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_247_ok

def cmMonZ353_248 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_11
def cmMonMF353_248 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_248 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_248 = qExpansion 1 cmMonMF353_248 := by
  simp only [cmMonZ353_248, cmMonMF353_248, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_248 : TCert 414 cmMonZ353_248 cmMon353_248 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_248_ok

def cmMonZ353_249 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_19
def cmMonMF353_249 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_249 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_249 = qExpansion 1 cmMonMF353_249 := by
  simp only [cmMonZ353_249, cmMonMF353_249, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_249 : TCert 414 cmMonZ353_249 cmMon353_249 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_249_ok

def cmMonZ353_250 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_20
def cmMonMF353_250 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_250 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_250 = qExpansion 1 cmMonMF353_250 := by
  simp only [cmMonZ353_250, cmMonMF353_250, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_250 : TCert 414 cmMonZ353_250 cmMon353_250 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_250_ok

def cmMonZ353_251 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_21
def cmMonMF353_251 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_251 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_251 = qExpansion 1 cmMonMF353_251 := by
  simp only [cmMonZ353_251, cmMonMF353_251, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_251 : TCert 414 cmMonZ353_251 cmMon353_251 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_251_ok

def cmMonZ353_252 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_22
def cmMonMF353_252 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_252 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_252 = qExpansion 1 cmMonMF353_252 := by
  simp only [cmMonZ353_252, cmMonMF353_252, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_252 : TCert 414 cmMonZ353_252 cmMon353_252 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_252_ok

def cmMonZ353_253 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_23
def cmMonMF353_253 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_253 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_253 = qExpansion 1 cmMonMF353_253 := by
  simp only [cmMonZ353_253, cmMonMF353_253, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_253 : TCert 414 cmMonZ353_253 cmMon353_253 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_253_ok

def cmMonZ353_254 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_24
def cmMonMF353_254 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_254 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_254 = qExpansion 1 cmMonMF353_254 := by
  simp only [cmMonZ353_254, cmMonMF353_254, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_254 : TCert 414 cmMonZ353_254 cmMon353_254 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_254_ok

def cmMonZ353_255 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_25
def cmMonMF353_255 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_255 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_255 = qExpansion 1 cmMonMF353_255 := by
  simp only [cmMonZ353_255, cmMonMF353_255, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_255 : TCert 414 cmMonZ353_255 cmMon353_255 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_255_ok

def cmMonZ353_256 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_26
def cmMonMF353_256 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_256 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_256 = qExpansion 1 cmMonMF353_256 := by
  simp only [cmMonZ353_256, cmMonMF353_256, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_256 : TCert 414 cmMonZ353_256 cmMon353_256 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_256_ok

def cmMonZ353_257 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_27
def cmMonMF353_257 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_257 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_257 = qExpansion 1 cmMonMF353_257 := by
  simp only [cmMonZ353_257, cmMonMF353_257, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_257 : TCert 414 cmMonZ353_257 cmMon353_257 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_257_ok

def cmMonZ353_258 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_28
def cmMonMF353_258 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_258 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_258 = qExpansion 1 cmMonMF353_258 := by
  simp only [cmMonZ353_258, cmMonMF353_258, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_258 : TCert 414 cmMonZ353_258 cmMon353_258 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_258_ok

def cmMonZ353_259 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_29
def cmMonMF353_259 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_259 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_259 = qExpansion 1 cmMonMF353_259 := by
  simp only [cmMonZ353_259, cmMonMF353_259, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_259 : TCert 414 cmMonZ353_259 cmMon353_259 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_259_ok

def cmMonZ353_260 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_19
def cmMonMF353_260 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_260 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_260 = qExpansion 1 cmMonMF353_260 := by
  simp only [cmMonZ353_260, cmMonMF353_260, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_260 : TCert 414 cmMonZ353_260 cmMon353_260 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_260_ok

def cmMonZ353_261 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_20
def cmMonMF353_261 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_261 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_261 = qExpansion 1 cmMonMF353_261 := by
  simp only [cmMonZ353_261, cmMonMF353_261, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_261 : TCert 414 cmMonZ353_261 cmMon353_261 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_261_ok

def cmMonZ353_262 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_21
def cmMonMF353_262 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_262 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_262 = qExpansion 1 cmMonMF353_262 := by
  simp only [cmMonZ353_262, cmMonMF353_262, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_262 : TCert 414 cmMonZ353_262 cmMon353_262 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_262_ok

def cmMonZ353_263 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_22
def cmMonMF353_263 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_263 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_263 = qExpansion 1 cmMonMF353_263 := by
  simp only [cmMonZ353_263, cmMonMF353_263, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_263 : TCert 414 cmMonZ353_263 cmMon353_263 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_263_ok

def cmMonZ353_264 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_23
def cmMonMF353_264 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_264 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_264 = qExpansion 1 cmMonMF353_264 := by
  simp only [cmMonZ353_264, cmMonMF353_264, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_264 : TCert 414 cmMonZ353_264 cmMon353_264 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_264_ok

def cmMonZ353_265 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_24
def cmMonMF353_265 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_265 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_265 = qExpansion 1 cmMonMF353_265 := by
  simp only [cmMonZ353_265, cmMonMF353_265, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_265 : TCert 414 cmMonZ353_265 cmMon353_265 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_265_ok

def cmMonZ353_266 : ℤ⟦X⟧ := (e4NZ 353) * e4NZ 353
def cmMonMF353_266 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((e4NForm 353).mul (e4NForm 353))
theorem map_cmMonZ353_266 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_266 = qExpansion 1 cmMonMF353_266 := by
  simp only [cmMonZ353_266, cmMonMF353_266, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4NZ 353]
theorem tcert_cmMon353_266 : TCert 414 cmMonZ353_266 cmMon353_266 :=
  (((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).congr cmMon353_266_ok

def cmMonZ353_267 : ℤ⟦X⟧ := (e4NZ 353) * e4Z
def cmMonMF353_267 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((e4NForm 353).mul (e4Form 353))
theorem map_cmMonZ353_267 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_267 = qExpansion 1 cmMonMF353_267 := by
  simp only [cmMonZ353_267, cmMonMF353_267, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_267 : TCert 414 cmMonZ353_267 cmMon353_267 :=
  (((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).congr cmMon353_267_ok

def cmMonZ353_268 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0
def cmMonMF353_268 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm))
theorem map_cmMonZ353_268 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_268 = qExpansion 1 cmMonMF353_268 := by
  simp only [cmMonZ353_268, cmMonMF353_268, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_268 : TCert 414 cmMonZ353_268 cmMon353_268 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr cmMon353_268_ok

def cmMonZ353_269 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1
def cmMonMF353_269 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_269 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_269 = qExpansion 1 cmMonMF353_269 := by
  simp only [cmMonZ353_269, cmMonMF353_269, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_269 : TCert 414 cmMonZ353_269 cmMon353_269 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_269_ok

def cmMonZ353_270 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2
def cmMonMF353_270 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_270 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_270 = qExpansion 1 cmMonMF353_270 := by
  simp only [cmMonZ353_270, cmMonMF353_270, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_270 : TCert 414 cmMonZ353_270 cmMon353_270 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_270_ok

def cmMonZ353_271 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_3
def cmMonMF353_271 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_271 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_271 = qExpansion 1 cmMonMF353_271 := by
  simp only [cmMonZ353_271, cmMonMF353_271, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_271 : TCert 414 cmMonZ353_271 cmMon353_271 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_271_ok

def cmMonZ353_272 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_4
def cmMonMF353_272 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_272 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_272 = qExpansion 1 cmMonMF353_272 := by
  simp only [cmMonZ353_272, cmMonMF353_272, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_272 : TCert 414 cmMonZ353_272 cmMon353_272 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_272_ok

def cmMonZ353_273 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_5
def cmMonMF353_273 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_273 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_273 = qExpansion 1 cmMonMF353_273 := by
  simp only [cmMonZ353_273, cmMonMF353_273, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_273 : TCert 414 cmMonZ353_273 cmMon353_273 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_273_ok

def cmMonZ353_274 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_6
def cmMonMF353_274 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_274 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_274 = qExpansion 1 cmMonMF353_274 := by
  simp only [cmMonZ353_274, cmMonMF353_274, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_274 : TCert 414 cmMonZ353_274 cmMon353_274 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_274_ok

def cmMonZ353_275 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_7
def cmMonMF353_275 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_275 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_275 = qExpansion 1 cmMonMF353_275 := by
  simp only [cmMonZ353_275, cmMonMF353_275, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_275 : TCert 414 cmMonZ353_275 cmMon353_275 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_275_ok

def cmMonZ353_276 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_8
def cmMonMF353_276 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_276 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_276 = qExpansion 1 cmMonMF353_276 := by
  simp only [cmMonZ353_276, cmMonMF353_276, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_276 : TCert 414 cmMonZ353_276 cmMon353_276 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_276_ok

def cmMonZ353_277 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_9
def cmMonMF353_277 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_277 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_277 = qExpansion 1 cmMonMF353_277 := by
  simp only [cmMonZ353_277, cmMonMF353_277, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_277 : TCert 414 cmMonZ353_277 cmMon353_277 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_277_ok

def cmMonZ353_278 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_10
def cmMonMF353_278 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_278 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_278 = qExpansion 1 cmMonMF353_278 := by
  simp only [cmMonZ353_278, cmMonMF353_278, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_278 : TCert 414 cmMonZ353_278 cmMon353_278 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_278_ok

def cmMonZ353_279 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_11
def cmMonMF353_279 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_279 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_279 = qExpansion 1 cmMonMF353_279 := by
  simp only [cmMonZ353_279, cmMonMF353_279, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_279 : TCert 414 cmMonZ353_279 cmMon353_279 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_279_ok

end

end TauTrack.Level353
