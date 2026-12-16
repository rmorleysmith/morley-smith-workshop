/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon2_Raw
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

private theorem fact_prime_cmMon_353_2 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_2

def cmMonZ353_70 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_8
def cmMonMF353_70 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_70 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_70 = qExpansion 1 cmMonMF353_70 := by
  simp only [cmMonZ353_70, cmMonMF353_70, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_70 : TCert 414 cmMonZ353_70 cmMon353_70 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_70_ok

def cmMonZ353_71 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_9
def cmMonMF353_71 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_71 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_71 = qExpansion 1 cmMonMF353_71 := by
  simp only [cmMonZ353_71, cmMonMF353_71, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_71 : TCert 414 cmMonZ353_71 cmMon353_71 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_71_ok

def cmMonZ353_72 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_10
def cmMonMF353_72 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_72 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_72 = qExpansion 1 cmMonMF353_72 := by
  simp only [cmMonZ353_72, cmMonMF353_72, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_72 : TCert 414 cmMonZ353_72 cmMon353_72 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_72_ok

def cmMonZ353_73 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_11
def cmMonMF353_73 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_73 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_73 = qExpansion 1 cmMonMF353_73 := by
  simp only [cmMonZ353_73, cmMonMF353_73, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_73 : TCert 414 cmMonZ353_73 cmMon353_73 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_73_ok

def cmMonZ353_74 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_12
def cmMonMF353_74 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_74 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_74 = qExpansion 1 cmMonMF353_74 := by
  simp only [cmMonZ353_74, cmMonMF353_74, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_74 : TCert 414 cmMonZ353_74 cmMon353_74 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_74_ok

def cmMonZ353_75 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_13
def cmMonMF353_75 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_75 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_75 = qExpansion 1 cmMonMF353_75 := by
  simp only [cmMonZ353_75, cmMonMF353_75, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_75 : TCert 414 cmMonZ353_75 cmMon353_75 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_75_ok

def cmMonZ353_76 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_14
def cmMonMF353_76 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_76 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_76 = qExpansion 1 cmMonMF353_76 := by
  simp only [cmMonZ353_76, cmMonMF353_76, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_76 : TCert 414 cmMonZ353_76 cmMon353_76 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_76_ok

def cmMonZ353_77 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_15
def cmMonMF353_77 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_77 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_77 = qExpansion 1 cmMonMF353_77 := by
  simp only [cmMonZ353_77, cmMonMF353_77, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_77 : TCert 414 cmMonZ353_77 cmMon353_77 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_77_ok

def cmMonZ353_78 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_16
def cmMonMF353_78 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_78 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_78 = qExpansion 1 cmMonMF353_78 := by
  simp only [cmMonZ353_78, cmMonMF353_78, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_78 : TCert 414 cmMonZ353_78 cmMon353_78 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_78_ok

def cmMonZ353_79 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_17
def cmMonMF353_79 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_79 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_79 = qExpansion 1 cmMonMF353_79 := by
  simp only [cmMonZ353_79, cmMonMF353_79, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_79 : TCert 414 cmMonZ353_79 cmMon353_79 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_79_ok

def cmMonZ353_80 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_18
def cmMonMF353_80 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_80 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_80 = qExpansion 1 cmMonMF353_80 := by
  simp only [cmMonZ353_80, cmMonMF353_80, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_80 : TCert 414 cmMonZ353_80 cmMon353_80 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_80_ok

def cmMonZ353_81 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_19
def cmMonMF353_81 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_81 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_81 = qExpansion 1 cmMonMF353_81 := by
  simp only [cmMonZ353_81, cmMonMF353_81, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_81 : TCert 414 cmMonZ353_81 cmMon353_81 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_81_ok

def cmMonZ353_82 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_20
def cmMonMF353_82 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_82 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_82 = qExpansion 1 cmMonMF353_82 := by
  simp only [cmMonZ353_82, cmMonMF353_82, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_82 : TCert 414 cmMonZ353_82 cmMon353_82 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_82_ok

def cmMonZ353_83 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_21
def cmMonMF353_83 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_83 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_83 = qExpansion 1 cmMonMF353_83 := by
  simp only [cmMonZ353_83, cmMonMF353_83, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_83 : TCert 414 cmMonZ353_83 cmMon353_83 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_83_ok

def cmMonZ353_84 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_22
def cmMonMF353_84 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_84 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_84 = qExpansion 1 cmMonMF353_84 := by
  simp only [cmMonZ353_84, cmMonMF353_84, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_84 : TCert 414 cmMonZ353_84 cmMon353_84 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_84_ok

def cmMonZ353_85 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_23
def cmMonMF353_85 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_85 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_85 = qExpansion 1 cmMonMF353_85 := by
  simp only [cmMonZ353_85, cmMonMF353_85, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_85 : TCert 414 cmMonZ353_85 cmMon353_85 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_85_ok

def cmMonZ353_86 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_24
def cmMonMF353_86 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_86 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_86 = qExpansion 1 cmMonMF353_86 := by
  simp only [cmMonZ353_86, cmMonMF353_86, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_86 : TCert 414 cmMonZ353_86 cmMon353_86 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_86_ok

def cmMonZ353_87 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_25
def cmMonMF353_87 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_87 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_87 = qExpansion 1 cmMonMF353_87 := by
  simp only [cmMonZ353_87, cmMonMF353_87, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_87 : TCert 414 cmMonZ353_87 cmMon353_87 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_87_ok

def cmMonZ353_88 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_26
def cmMonMF353_88 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_88 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_88 = qExpansion 1 cmMonMF353_88 := by
  simp only [cmMonZ353_88, cmMonMF353_88, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_88 : TCert 414 cmMonZ353_88 cmMon353_88 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_88_ok

def cmMonZ353_89 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_27
def cmMonMF353_89 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_89 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_89 = qExpansion 1 cmMonMF353_89 := by
  simp only [cmMonZ353_89, cmMonMF353_89, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_89 : TCert 414 cmMonZ353_89 cmMon353_89 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_89_ok

def cmMonZ353_90 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_28
def cmMonMF353_90 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_90 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_90 = qExpansion 1 cmMonMF353_90 := by
  simp only [cmMonZ353_90, cmMonMF353_90, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_90 : TCert 414 cmMonZ353_90 cmMon353_90 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_90_ok

def cmMonZ353_91 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_29
def cmMonMF353_91 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_91 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_91 = qExpansion 1 cmMonMF353_91 := by
  simp only [cmMonZ353_91, cmMonMF353_91, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_91 : TCert 414 cmMonZ353_91 cmMon353_91 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_91_ok

def cmMonZ353_92 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_1
def cmMonMF353_92 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_92 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_92 = qExpansion 1 cmMonMF353_92 := by
  simp only [cmMonZ353_92, cmMonMF353_92, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_92 : TCert 414 cmMonZ353_92 cmMon353_92 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_92_ok

def cmMonZ353_93 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_2
def cmMonMF353_93 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_93 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_93 = qExpansion 1 cmMonMF353_93 := by
  simp only [cmMonZ353_93, cmMonMF353_93, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_93 : TCert 414 cmMonZ353_93 cmMon353_93 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_93_ok

def cmMonZ353_94 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_3
def cmMonMF353_94 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_94 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_94 = qExpansion 1 cmMonMF353_94 := by
  simp only [cmMonZ353_94, cmMonMF353_94, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_94 : TCert 414 cmMonZ353_94 cmMon353_94 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_94_ok

def cmMonZ353_95 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_4
def cmMonMF353_95 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_95 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_95 = qExpansion 1 cmMonMF353_95 := by
  simp only [cmMonZ353_95, cmMonMF353_95, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_95 : TCert 414 cmMonZ353_95 cmMon353_95 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_95_ok

def cmMonZ353_96 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_5
def cmMonMF353_96 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_96 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_96 = qExpansion 1 cmMonMF353_96 := by
  simp only [cmMonZ353_96, cmMonMF353_96, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_96 : TCert 414 cmMonZ353_96 cmMon353_96 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_96_ok

def cmMonZ353_97 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_6
def cmMonMF353_97 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_97 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_97 = qExpansion 1 cmMonMF353_97 := by
  simp only [cmMonZ353_97, cmMonMF353_97, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_97 : TCert 414 cmMonZ353_97 cmMon353_97 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_97_ok

def cmMonZ353_98 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_7
def cmMonMF353_98 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_98 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_98 = qExpansion 1 cmMonMF353_98 := by
  simp only [cmMonZ353_98, cmMonMF353_98, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_98 : TCert 414 cmMonZ353_98 cmMon353_98 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_98_ok

def cmMonZ353_99 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_8
def cmMonMF353_99 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_99 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_99 = qExpansion 1 cmMonMF353_99 := by
  simp only [cmMonZ353_99, cmMonMF353_99, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_99 : TCert 414 cmMonZ353_99 cmMon353_99 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_99_ok

def cmMonZ353_100 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_9
def cmMonMF353_100 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_100 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_100 = qExpansion 1 cmMonMF353_100 := by
  simp only [cmMonZ353_100, cmMonMF353_100, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_100 : TCert 414 cmMonZ353_100 cmMon353_100 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_100_ok

def cmMonZ353_101 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_10
def cmMonMF353_101 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_101 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_101 = qExpansion 1 cmMonMF353_101 := by
  simp only [cmMonZ353_101, cmMonMF353_101, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_101 : TCert 414 cmMonZ353_101 cmMon353_101 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_101_ok

def cmMonZ353_102 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_11
def cmMonMF353_102 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_102 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_102 = qExpansion 1 cmMonMF353_102 := by
  simp only [cmMonZ353_102, cmMonMF353_102, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_102 : TCert 414 cmMonZ353_102 cmMon353_102 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_102_ok

def cmMonZ353_103 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_12
def cmMonMF353_103 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_103 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_103 = qExpansion 1 cmMonMF353_103 := by
  simp only [cmMonZ353_103, cmMonMF353_103, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_103 : TCert 414 cmMonZ353_103 cmMon353_103 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_103_ok

def cmMonZ353_104 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_13
def cmMonMF353_104 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_104 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_104 = qExpansion 1 cmMonMF353_104 := by
  simp only [cmMonZ353_104, cmMonMF353_104, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_104 : TCert 414 cmMonZ353_104 cmMon353_104 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_104_ok

end

end TauTrack.Level353
