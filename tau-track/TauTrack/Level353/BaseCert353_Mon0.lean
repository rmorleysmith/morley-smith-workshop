/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon0_Raw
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

private theorem fact_prime_cmMon_353_0 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_0

def cmMonZ353_0 : ℤ⟦X⟧ := (e4NZ 353) * e6NZ 353
def cmMonMF353_0 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((e4NForm 353).mul (e6NForm 353))
theorem map_cmMonZ353_0 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_0 = qExpansion 1 cmMonMF353_0 := by
  simp only [cmMonZ353_0, cmMonMF353_0, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4NZ 353, map_e6NZ 353]
theorem tcert_cmMon353_0 : TCert 414 cmMonZ353_0 cmMon353_0 :=
  (((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e6N_353 (by omega))).congr cmMon353_0_ok

def cmMonZ353_1 : ℤ⟦X⟧ := (e4NZ 353) * e6Z
def cmMonMF353_1 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((e4NForm 353).mul (e6Form 353))
theorem map_cmMonZ353_1 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_1 = qExpansion 1 cmMonMF353_1 := by
  simp only [cmMonZ353_1, cmMonMF353_1, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4NZ 353, map_e6Z 353]
theorem tcert_cmMon353_1 : TCert 414 cmMonZ353_1 cmMon353_1 :=
  (((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e6_353 (by omega))).congr cmMon353_1_ok

def cmMonZ353_2 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_0
def cmMonMF353_2 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_0.thetaForm))
theorem map_cmMonZ353_2 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_2 = qExpansion 1 cmMonMF353_2 := by
  simp only [cmMonZ353_2, cmMonMF353_2, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_2 : TCert 414 cmMonZ353_2 cmMon353_2 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr cmMon353_2_ok

def cmMonZ353_3 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_1
def cmMonMF353_3 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_3 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_3 = qExpansion 1 cmMonMF353_3 := by
  simp only [cmMonZ353_3, cmMonMF353_3, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_3 : TCert 414 cmMonZ353_3 cmMon353_3 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_3_ok

def cmMonZ353_4 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_2
def cmMonMF353_4 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_4 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_4 = qExpansion 1 cmMonMF353_4 := by
  simp only [cmMonZ353_4, cmMonMF353_4, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_4 : TCert 414 cmMonZ353_4 cmMon353_4 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_4_ok

def cmMonZ353_5 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_3
def cmMonMF353_5 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_5 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_5 = qExpansion 1 cmMonMF353_5 := by
  simp only [cmMonZ353_5, cmMonMF353_5, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_5 : TCert 414 cmMonZ353_5 cmMon353_5 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_5_ok

def cmMonZ353_6 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_4
def cmMonMF353_6 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_6 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_6 = qExpansion 1 cmMonMF353_6 := by
  simp only [cmMonZ353_6, cmMonMF353_6, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_6 : TCert 414 cmMonZ353_6 cmMon353_6 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_6_ok

def cmMonZ353_7 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_5
def cmMonMF353_7 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_7 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_7 = qExpansion 1 cmMonMF353_7 := by
  simp only [cmMonZ353_7, cmMonMF353_7, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_7 : TCert 414 cmMonZ353_7 cmMon353_7 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_7_ok

def cmMonZ353_8 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_6
def cmMonMF353_8 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_8 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_8 = qExpansion 1 cmMonMF353_8 := by
  simp only [cmMonZ353_8, cmMonMF353_8, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_8 : TCert 414 cmMonZ353_8 cmMon353_8 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_8_ok

def cmMonZ353_9 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_7
def cmMonMF353_9 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_9 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_9 = qExpansion 1 cmMonMF353_9 := by
  simp only [cmMonZ353_9, cmMonMF353_9, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_9 : TCert 414 cmMonZ353_9 cmMon353_9 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_9_ok

def cmMonZ353_10 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_8
def cmMonMF353_10 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_10 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_10 = qExpansion 1 cmMonMF353_10 := by
  simp only [cmMonZ353_10, cmMonMF353_10, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_10 : TCert 414 cmMonZ353_10 cmMon353_10 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_10_ok

def cmMonZ353_11 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_9
def cmMonMF353_11 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_11 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_11 = qExpansion 1 cmMonMF353_11 := by
  simp only [cmMonZ353_11, cmMonMF353_11, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_11 : TCert 414 cmMonZ353_11 cmMon353_11 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_11_ok

def cmMonZ353_12 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_10
def cmMonMF353_12 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_12 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_12 = qExpansion 1 cmMonMF353_12 := by
  simp only [cmMonZ353_12, cmMonMF353_12, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_12 : TCert 414 cmMonZ353_12 cmMon353_12 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_12_ok

def cmMonZ353_13 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_11
def cmMonMF353_13 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_13 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_13 = qExpansion 1 cmMonMF353_13 := by
  simp only [cmMonZ353_13, cmMonMF353_13, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_13 : TCert 414 cmMonZ353_13 cmMon353_13 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_13_ok

def cmMonZ353_14 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_12
def cmMonMF353_14 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_14 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_14 = qExpansion 1 cmMonMF353_14 := by
  simp only [cmMonZ353_14, cmMonMF353_14, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_14 : TCert 414 cmMonZ353_14 cmMon353_14 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_14_ok

def cmMonZ353_15 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_13
def cmMonMF353_15 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_15 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_15 = qExpansion 1 cmMonMF353_15 := by
  simp only [cmMonZ353_15, cmMonMF353_15, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_15 : TCert 414 cmMonZ353_15 cmMon353_15 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_15_ok

def cmMonZ353_16 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_14
def cmMonMF353_16 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_16 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_16 = qExpansion 1 cmMonMF353_16 := by
  simp only [cmMonZ353_16, cmMonMF353_16, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_16 : TCert 414 cmMonZ353_16 cmMon353_16 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_16_ok

def cmMonZ353_17 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_15
def cmMonMF353_17 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_17 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_17 = qExpansion 1 cmMonMF353_17 := by
  simp only [cmMonZ353_17, cmMonMF353_17, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_17 : TCert 414 cmMonZ353_17 cmMon353_17 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_17_ok

def cmMonZ353_18 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_16
def cmMonMF353_18 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_18 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_18 = qExpansion 1 cmMonMF353_18 := by
  simp only [cmMonZ353_18, cmMonMF353_18, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_18 : TCert 414 cmMonZ353_18 cmMon353_18 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_18_ok

def cmMonZ353_19 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_17
def cmMonMF353_19 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_19 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_19 = qExpansion 1 cmMonMF353_19 := by
  simp only [cmMonZ353_19, cmMonMF353_19, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_19 : TCert 414 cmMonZ353_19 cmMon353_19 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_19_ok

def cmMonZ353_20 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_18
def cmMonMF353_20 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_20 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_20 = qExpansion 1 cmMonMF353_20 := by
  simp only [cmMonZ353_20, cmMonMF353_20, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_20 : TCert 414 cmMonZ353_20 cmMon353_20 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_20_ok

def cmMonZ353_21 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_19
def cmMonMF353_21 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_21 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_21 = qExpansion 1 cmMonMF353_21 := by
  simp only [cmMonZ353_21, cmMonMF353_21, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_21 : TCert 414 cmMonZ353_21 cmMon353_21 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_21_ok

def cmMonZ353_22 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_20
def cmMonMF353_22 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_22 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_22 = qExpansion 1 cmMonMF353_22 := by
  simp only [cmMonZ353_22, cmMonMF353_22, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_22 : TCert 414 cmMonZ353_22 cmMon353_22 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_22_ok

def cmMonZ353_23 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_21
def cmMonMF353_23 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_23 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_23 = qExpansion 1 cmMonMF353_23 := by
  simp only [cmMonZ353_23, cmMonMF353_23, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_23 : TCert 414 cmMonZ353_23 cmMon353_23 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_23_ok

def cmMonZ353_24 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_22
def cmMonMF353_24 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_24 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_24 = qExpansion 1 cmMonMF353_24 := by
  simp only [cmMonZ353_24, cmMonMF353_24, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_24 : TCert 414 cmMonZ353_24 cmMon353_24 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_24_ok

def cmMonZ353_25 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_23
def cmMonMF353_25 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_25 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_25 = qExpansion 1 cmMonMF353_25 := by
  simp only [cmMonZ353_25, cmMonMF353_25, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_25 : TCert 414 cmMonZ353_25 cmMon353_25 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_25_ok

def cmMonZ353_26 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_24
def cmMonMF353_26 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_26 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_26 = qExpansion 1 cmMonMF353_26 := by
  simp only [cmMonZ353_26, cmMonMF353_26, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_26 : TCert 414 cmMonZ353_26 cmMon353_26 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_26_ok

def cmMonZ353_27 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_25
def cmMonMF353_27 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_27 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_27 = qExpansion 1 cmMonMF353_27 := by
  simp only [cmMonZ353_27, cmMonMF353_27, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_27 : TCert 414 cmMonZ353_27 cmMon353_27 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_27_ok

def cmMonZ353_28 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_26
def cmMonMF353_28 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_28 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_28 = qExpansion 1 cmMonMF353_28 := by
  simp only [cmMonZ353_28, cmMonMF353_28, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_28 : TCert 414 cmMonZ353_28 cmMon353_28 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_28_ok

def cmMonZ353_29 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_27
def cmMonMF353_29 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_29 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_29 = qExpansion 1 cmMonMF353_29 := by
  simp only [cmMonZ353_29, cmMonMF353_29, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_29 : TCert 414 cmMonZ353_29 cmMon353_29 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_29_ok

def cmMonZ353_30 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_28
def cmMonMF353_30 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_30 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_30 = qExpansion 1 cmMonMF353_30 := by
  simp only [cmMonZ353_30, cmMonMF353_30, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_30 : TCert 414 cmMonZ353_30 cmMon353_30 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_30_ok

def cmMonZ353_31 : ℤ⟦X⟧ := ((e4NZ 353) * e4NZ 353) * thetaZ g353_29
def cmMonMF353_31 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4NForm 353)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_31 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_31 = qExpansion 1 cmMonMF353_31 := by
  simp only [cmMonZ353_31, cmMonMF353_31, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_31 : TCert 414 cmMonZ353_31 cmMon353_31 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_31_ok

def cmMonZ353_32 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_0
def cmMonMF353_32 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_0.thetaForm))
theorem map_cmMonZ353_32 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_32 = qExpansion 1 cmMonMF353_32 := by
  simp only [cmMonZ353_32, cmMonMF353_32, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_32 : TCert 414 cmMonZ353_32 cmMon353_32 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr cmMon353_32_ok

def cmMonZ353_33 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_1
def cmMonMF353_33 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_33 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_33 = qExpansion 1 cmMonMF353_33 := by
  simp only [cmMonZ353_33, cmMonMF353_33, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_33 : TCert 414 cmMonZ353_33 cmMon353_33 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_33_ok

def cmMonZ353_34 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_2
def cmMonMF353_34 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_34 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_34 = qExpansion 1 cmMonMF353_34 := by
  simp only [cmMonZ353_34, cmMonMF353_34, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_34 : TCert 414 cmMonZ353_34 cmMon353_34 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_34_ok

end

end TauTrack.Level353
