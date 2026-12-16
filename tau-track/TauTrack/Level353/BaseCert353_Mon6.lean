/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon6_Raw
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

private theorem fact_prime_cmMon_353_6 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_6

def cmMonZ353_210 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_1
def cmMonMF353_210 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_210 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_210 = qExpansion 1 cmMonMF353_210 := by
  simp only [cmMonZ353_210, cmMonMF353_210, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_210 : TCert 414 cmMonZ353_210 cmMon353_210 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_210_ok

def cmMonZ353_211 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_2
def cmMonMF353_211 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_211 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_211 = qExpansion 1 cmMonMF353_211 := by
  simp only [cmMonZ353_211, cmMonMF353_211, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_211 : TCert 414 cmMonZ353_211 cmMon353_211 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_211_ok

def cmMonZ353_212 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_3
def cmMonMF353_212 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_212 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_212 = qExpansion 1 cmMonMF353_212 := by
  simp only [cmMonZ353_212, cmMonMF353_212, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_212 : TCert 414 cmMonZ353_212 cmMon353_212 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_212_ok

def cmMonZ353_213 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_4
def cmMonMF353_213 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_213 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_213 = qExpansion 1 cmMonMF353_213 := by
  simp only [cmMonZ353_213, cmMonMF353_213, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_213 : TCert 414 cmMonZ353_213 cmMon353_213 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_213_ok

def cmMonZ353_214 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_5
def cmMonMF353_214 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_214 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_214 = qExpansion 1 cmMonMF353_214 := by
  simp only [cmMonZ353_214, cmMonMF353_214, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_214 : TCert 414 cmMonZ353_214 cmMon353_214 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_214_ok

def cmMonZ353_215 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_6
def cmMonMF353_215 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_215 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_215 = qExpansion 1 cmMonMF353_215 := by
  simp only [cmMonZ353_215, cmMonMF353_215, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_215 : TCert 414 cmMonZ353_215 cmMon353_215 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_215_ok

def cmMonZ353_216 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_7
def cmMonMF353_216 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_216 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_216 = qExpansion 1 cmMonMF353_216 := by
  simp only [cmMonZ353_216, cmMonMF353_216, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_216 : TCert 414 cmMonZ353_216 cmMon353_216 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_216_ok

def cmMonZ353_217 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_8
def cmMonMF353_217 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_217 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_217 = qExpansion 1 cmMonMF353_217 := by
  simp only [cmMonZ353_217, cmMonMF353_217, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_217 : TCert 414 cmMonZ353_217 cmMon353_217 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_217_ok

def cmMonZ353_218 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_9
def cmMonMF353_218 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_218 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_218 = qExpansion 1 cmMonMF353_218 := by
  simp only [cmMonZ353_218, cmMonMF353_218, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_218 : TCert 414 cmMonZ353_218 cmMon353_218 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_218_ok

def cmMonZ353_219 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_10
def cmMonMF353_219 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_219 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_219 = qExpansion 1 cmMonMF353_219 := by
  simp only [cmMonZ353_219, cmMonMF353_219, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_219 : TCert 414 cmMonZ353_219 cmMon353_219 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_219_ok

def cmMonZ353_220 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_11
def cmMonMF353_220 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_220 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_220 = qExpansion 1 cmMonMF353_220 := by
  simp only [cmMonZ353_220, cmMonMF353_220, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_220 : TCert 414 cmMonZ353_220 cmMon353_220 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_220_ok

def cmMonZ353_221 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_12
def cmMonMF353_221 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_221 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_221 = qExpansion 1 cmMonMF353_221 := by
  simp only [cmMonZ353_221, cmMonMF353_221, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_221 : TCert 414 cmMonZ353_221 cmMon353_221 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_221_ok

def cmMonZ353_222 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_13
def cmMonMF353_222 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_222 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_222 = qExpansion 1 cmMonMF353_222 := by
  simp only [cmMonZ353_222, cmMonMF353_222, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_222 : TCert 414 cmMonZ353_222 cmMon353_222 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_222_ok

def cmMonZ353_223 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_14
def cmMonMF353_223 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_223 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_223 = qExpansion 1 cmMonMF353_223 := by
  simp only [cmMonZ353_223, cmMonMF353_223, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_223 : TCert 414 cmMonZ353_223 cmMon353_223 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_223_ok

def cmMonZ353_224 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_15
def cmMonMF353_224 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_224 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_224 = qExpansion 1 cmMonMF353_224 := by
  simp only [cmMonZ353_224, cmMonMF353_224, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_224 : TCert 414 cmMonZ353_224 cmMon353_224 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_224_ok

def cmMonZ353_225 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_16
def cmMonMF353_225 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_225 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_225 = qExpansion 1 cmMonMF353_225 := by
  simp only [cmMonZ353_225, cmMonMF353_225, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_225 : TCert 414 cmMonZ353_225 cmMon353_225 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_225_ok

def cmMonZ353_226 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_17
def cmMonMF353_226 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_226 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_226 = qExpansion 1 cmMonMF353_226 := by
  simp only [cmMonZ353_226, cmMonMF353_226, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_226 : TCert 414 cmMonZ353_226 cmMon353_226 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_226_ok

def cmMonZ353_227 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_18
def cmMonMF353_227 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_227 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_227 = qExpansion 1 cmMonMF353_227 := by
  simp only [cmMonZ353_227, cmMonMF353_227, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_227 : TCert 414 cmMonZ353_227 cmMon353_227 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_227_ok

def cmMonZ353_228 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_19
def cmMonMF353_228 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_228 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_228 = qExpansion 1 cmMonMF353_228 := by
  simp only [cmMonZ353_228, cmMonMF353_228, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_228 : TCert 414 cmMonZ353_228 cmMon353_228 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_228_ok

def cmMonZ353_229 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_20
def cmMonMF353_229 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_229 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_229 = qExpansion 1 cmMonMF353_229 := by
  simp only [cmMonZ353_229, cmMonMF353_229, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_229 : TCert 414 cmMonZ353_229 cmMon353_229 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_229_ok

def cmMonZ353_230 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_21
def cmMonMF353_230 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_230 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_230 = qExpansion 1 cmMonMF353_230 := by
  simp only [cmMonZ353_230, cmMonMF353_230, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_230 : TCert 414 cmMonZ353_230 cmMon353_230 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_230_ok

def cmMonZ353_231 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_22
def cmMonMF353_231 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_231 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_231 = qExpansion 1 cmMonMF353_231 := by
  simp only [cmMonZ353_231, cmMonMF353_231, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_231 : TCert 414 cmMonZ353_231 cmMon353_231 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_231_ok

def cmMonZ353_232 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_23
def cmMonMF353_232 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_232 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_232 = qExpansion 1 cmMonMF353_232 := by
  simp only [cmMonZ353_232, cmMonMF353_232, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_232 : TCert 414 cmMonZ353_232 cmMon353_232 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_232_ok

def cmMonZ353_233 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_24
def cmMonMF353_233 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_233 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_233 = qExpansion 1 cmMonMF353_233 := by
  simp only [cmMonZ353_233, cmMonMF353_233, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_233 : TCert 414 cmMonZ353_233 cmMon353_233 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_233_ok

def cmMonZ353_234 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_25
def cmMonMF353_234 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_234 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_234 = qExpansion 1 cmMonMF353_234 := by
  simp only [cmMonZ353_234, cmMonMF353_234, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_234 : TCert 414 cmMonZ353_234 cmMon353_234 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_234_ok

def cmMonZ353_235 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_26
def cmMonMF353_235 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_235 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_235 = qExpansion 1 cmMonMF353_235 := by
  simp only [cmMonZ353_235, cmMonMF353_235, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_235 : TCert 414 cmMonZ353_235 cmMon353_235 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_235_ok

def cmMonZ353_236 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_27
def cmMonMF353_236 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_236 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_236 = qExpansion 1 cmMonMF353_236 := by
  simp only [cmMonZ353_236, cmMonMF353_236, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_236 : TCert 414 cmMonZ353_236 cmMon353_236 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_236_ok

def cmMonZ353_237 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_28
def cmMonMF353_237 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_237 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_237 = qExpansion 1 cmMonMF353_237 := by
  simp only [cmMonZ353_237, cmMonMF353_237, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_237 : TCert 414 cmMonZ353_237 cmMon353_237 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_237_ok

def cmMonZ353_238 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_29
def cmMonMF353_238 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_238 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_238 = qExpansion 1 cmMonMF353_238 := by
  simp only [cmMonZ353_238, cmMonMF353_238, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_238 : TCert 414 cmMonZ353_238 cmMon353_238 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_238_ok

def cmMonZ353_239 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_2
def cmMonMF353_239 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_239 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_239 = qExpansion 1 cmMonMF353_239 := by
  simp only [cmMonZ353_239, cmMonMF353_239, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_239 : TCert 414 cmMonZ353_239 cmMon353_239 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_239_ok

def cmMonZ353_240 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_3
def cmMonMF353_240 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_240 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_240 = qExpansion 1 cmMonMF353_240 := by
  simp only [cmMonZ353_240, cmMonMF353_240, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_240 : TCert 414 cmMonZ353_240 cmMon353_240 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_240_ok

def cmMonZ353_241 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_4
def cmMonMF353_241 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_241 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_241 = qExpansion 1 cmMonMF353_241 := by
  simp only [cmMonZ353_241, cmMonMF353_241, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_241 : TCert 414 cmMonZ353_241 cmMon353_241 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_241_ok

def cmMonZ353_242 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_5
def cmMonMF353_242 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_242 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_242 = qExpansion 1 cmMonMF353_242 := by
  simp only [cmMonZ353_242, cmMonMF353_242, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_242 : TCert 414 cmMonZ353_242 cmMon353_242 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_242_ok

def cmMonZ353_243 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_6
def cmMonMF353_243 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_243 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_243 = qExpansion 1 cmMonMF353_243 := by
  simp only [cmMonZ353_243, cmMonMF353_243, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_243 : TCert 414 cmMonZ353_243 cmMon353_243 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_243_ok

def cmMonZ353_244 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_7
def cmMonMF353_244 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_244 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_244 = qExpansion 1 cmMonMF353_244 := by
  simp only [cmMonZ353_244, cmMonMF353_244, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_244 : TCert 414 cmMonZ353_244 cmMon353_244 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_244_ok

end

end TauTrack.Level353
