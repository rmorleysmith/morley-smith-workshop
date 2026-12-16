/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon3_Raw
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

private theorem fact_prime_cmMon_353_3 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_3

def cmMonZ353_105 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_14
def cmMonMF353_105 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_105 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_105 = qExpansion 1 cmMonMF353_105 := by
  simp only [cmMonZ353_105, cmMonMF353_105, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_105 : TCert 414 cmMonZ353_105 cmMon353_105 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_105_ok

def cmMonZ353_106 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_15
def cmMonMF353_106 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_106 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_106 = qExpansion 1 cmMonMF353_106 := by
  simp only [cmMonZ353_106, cmMonMF353_106, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_106 : TCert 414 cmMonZ353_106 cmMon353_106 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_106_ok

def cmMonZ353_107 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_16
def cmMonMF353_107 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_107 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_107 = qExpansion 1 cmMonMF353_107 := by
  simp only [cmMonZ353_107, cmMonMF353_107, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_107 : TCert 414 cmMonZ353_107 cmMon353_107 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_107_ok

def cmMonZ353_108 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_17
def cmMonMF353_108 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_108 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_108 = qExpansion 1 cmMonMF353_108 := by
  simp only [cmMonZ353_108, cmMonMF353_108, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_108 : TCert 414 cmMonZ353_108 cmMon353_108 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_108_ok

def cmMonZ353_109 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_18
def cmMonMF353_109 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_109 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_109 = qExpansion 1 cmMonMF353_109 := by
  simp only [cmMonZ353_109, cmMonMF353_109, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_109 : TCert 414 cmMonZ353_109 cmMon353_109 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_109_ok

def cmMonZ353_110 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_19
def cmMonMF353_110 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_110 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_110 = qExpansion 1 cmMonMF353_110 := by
  simp only [cmMonZ353_110, cmMonMF353_110, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_110 : TCert 414 cmMonZ353_110 cmMon353_110 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_110_ok

def cmMonZ353_111 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_20
def cmMonMF353_111 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_111 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_111 = qExpansion 1 cmMonMF353_111 := by
  simp only [cmMonZ353_111, cmMonMF353_111, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_111 : TCert 414 cmMonZ353_111 cmMon353_111 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_111_ok

def cmMonZ353_112 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_21
def cmMonMF353_112 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_112 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_112 = qExpansion 1 cmMonMF353_112 := by
  simp only [cmMonZ353_112, cmMonMF353_112, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_112 : TCert 414 cmMonZ353_112 cmMon353_112 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_112_ok

def cmMonZ353_113 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_22
def cmMonMF353_113 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_113 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_113 = qExpansion 1 cmMonMF353_113 := by
  simp only [cmMonZ353_113, cmMonMF353_113, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_113 : TCert 414 cmMonZ353_113 cmMon353_113 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_113_ok

def cmMonZ353_114 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_23
def cmMonMF353_114 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_114 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_114 = qExpansion 1 cmMonMF353_114 := by
  simp only [cmMonZ353_114, cmMonMF353_114, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_114 : TCert 414 cmMonZ353_114 cmMon353_114 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_114_ok

def cmMonZ353_115 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_24
def cmMonMF353_115 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_115 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_115 = qExpansion 1 cmMonMF353_115 := by
  simp only [cmMonZ353_115, cmMonMF353_115, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_115 : TCert 414 cmMonZ353_115 cmMon353_115 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_115_ok

def cmMonZ353_116 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_25
def cmMonMF353_116 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_116 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_116 = qExpansion 1 cmMonMF353_116 := by
  simp only [cmMonZ353_116, cmMonMF353_116, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_116 : TCert 414 cmMonZ353_116 cmMon353_116 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_116_ok

def cmMonZ353_117 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_26
def cmMonMF353_117 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_117 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_117 = qExpansion 1 cmMonMF353_117 := by
  simp only [cmMonZ353_117, cmMonMF353_117, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_117 : TCert 414 cmMonZ353_117 cmMon353_117 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_117_ok

def cmMonZ353_118 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_27
def cmMonMF353_118 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_118 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_118 = qExpansion 1 cmMonMF353_118 := by
  simp only [cmMonZ353_118, cmMonMF353_118, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_118 : TCert 414 cmMonZ353_118 cmMon353_118 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_118_ok

def cmMonZ353_119 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_28
def cmMonMF353_119 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_119 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_119 = qExpansion 1 cmMonMF353_119 := by
  simp only [cmMonZ353_119, cmMonMF353_119, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_119 : TCert 414 cmMonZ353_119 cmMon353_119 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_119_ok

def cmMonZ353_120 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_29
def cmMonMF353_120 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_120 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_120 = qExpansion 1 cmMonMF353_120 := by
  simp only [cmMonZ353_120, cmMonMF353_120, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_120 : TCert 414 cmMonZ353_120 cmMon353_120 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_120_ok

def cmMonZ353_121 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_2
def cmMonMF353_121 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_121 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_121 = qExpansion 1 cmMonMF353_121 := by
  simp only [cmMonZ353_121, cmMonMF353_121, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_121 : TCert 414 cmMonZ353_121 cmMon353_121 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_121_ok

def cmMonZ353_122 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_3
def cmMonMF353_122 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_122 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_122 = qExpansion 1 cmMonMF353_122 := by
  simp only [cmMonZ353_122, cmMonMF353_122, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_122 : TCert 414 cmMonZ353_122 cmMon353_122 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_122_ok

def cmMonZ353_123 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_4
def cmMonMF353_123 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_123 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_123 = qExpansion 1 cmMonMF353_123 := by
  simp only [cmMonZ353_123, cmMonMF353_123, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_123 : TCert 414 cmMonZ353_123 cmMon353_123 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_123_ok

def cmMonZ353_124 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_5
def cmMonMF353_124 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_124 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_124 = qExpansion 1 cmMonMF353_124 := by
  simp only [cmMonZ353_124, cmMonMF353_124, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_124 : TCert 414 cmMonZ353_124 cmMon353_124 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_124_ok

def cmMonZ353_125 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_6
def cmMonMF353_125 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_125 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_125 = qExpansion 1 cmMonMF353_125 := by
  simp only [cmMonZ353_125, cmMonMF353_125, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_125 : TCert 414 cmMonZ353_125 cmMon353_125 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_125_ok

def cmMonZ353_126 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_7
def cmMonMF353_126 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_126 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_126 = qExpansion 1 cmMonMF353_126 := by
  simp only [cmMonZ353_126, cmMonMF353_126, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_126 : TCert 414 cmMonZ353_126 cmMon353_126 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_126_ok

def cmMonZ353_127 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_8
def cmMonMF353_127 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_127 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_127 = qExpansion 1 cmMonMF353_127 := by
  simp only [cmMonZ353_127, cmMonMF353_127, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_127 : TCert 414 cmMonZ353_127 cmMon353_127 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_127_ok

def cmMonZ353_128 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_9
def cmMonMF353_128 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_128 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_128 = qExpansion 1 cmMonMF353_128 := by
  simp only [cmMonZ353_128, cmMonMF353_128, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_128 : TCert 414 cmMonZ353_128 cmMon353_128 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_128_ok

def cmMonZ353_129 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_10
def cmMonMF353_129 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_129 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_129 = qExpansion 1 cmMonMF353_129 := by
  simp only [cmMonZ353_129, cmMonMF353_129, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_129 : TCert 414 cmMonZ353_129 cmMon353_129 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_129_ok

def cmMonZ353_130 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_11
def cmMonMF353_130 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_130 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_130 = qExpansion 1 cmMonMF353_130 := by
  simp only [cmMonZ353_130, cmMonMF353_130, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_130 : TCert 414 cmMonZ353_130 cmMon353_130 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_130_ok

def cmMonZ353_131 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_19
def cmMonMF353_131 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_131 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_131 = qExpansion 1 cmMonMF353_131 := by
  simp only [cmMonZ353_131, cmMonMF353_131, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_131 : TCert 414 cmMonZ353_131 cmMon353_131 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_131_ok

def cmMonZ353_132 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_20
def cmMonMF353_132 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_132 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_132 = qExpansion 1 cmMonMF353_132 := by
  simp only [cmMonZ353_132, cmMonMF353_132, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_132 : TCert 414 cmMonZ353_132 cmMon353_132 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_132_ok

def cmMonZ353_133 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_21
def cmMonMF353_133 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_133 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_133 = qExpansion 1 cmMonMF353_133 := by
  simp only [cmMonZ353_133, cmMonMF353_133, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_133 : TCert 414 cmMonZ353_133 cmMon353_133 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_133_ok

def cmMonZ353_134 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_22
def cmMonMF353_134 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_134 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_134 = qExpansion 1 cmMonMF353_134 := by
  simp only [cmMonZ353_134, cmMonMF353_134, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_134 : TCert 414 cmMonZ353_134 cmMon353_134 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_134_ok

def cmMonZ353_135 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_23
def cmMonMF353_135 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_135 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_135 = qExpansion 1 cmMonMF353_135 := by
  simp only [cmMonZ353_135, cmMonMF353_135, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_135 : TCert 414 cmMonZ353_135 cmMon353_135 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_135_ok

def cmMonZ353_136 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_24
def cmMonMF353_136 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_136 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_136 = qExpansion 1 cmMonMF353_136 := by
  simp only [cmMonZ353_136, cmMonMF353_136, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_136 : TCert 414 cmMonZ353_136 cmMon353_136 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_136_ok

def cmMonZ353_137 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_25
def cmMonMF353_137 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_137 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_137 = qExpansion 1 cmMonMF353_137 := by
  simp only [cmMonZ353_137, cmMonMF353_137, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_137 : TCert 414 cmMonZ353_137 cmMon353_137 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_137_ok

def cmMonZ353_138 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_26
def cmMonMF353_138 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_138 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_138 = qExpansion 1 cmMonMF353_138 := by
  simp only [cmMonZ353_138, cmMonMF353_138, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_138 : TCert 414 cmMonZ353_138 cmMon353_138 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_138_ok

def cmMonZ353_139 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_27
def cmMonMF353_139 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_139 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_139 = qExpansion 1 cmMonMF353_139 := by
  simp only [cmMonZ353_139, cmMonMF353_139, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_139 : TCert 414 cmMonZ353_139 cmMon353_139 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_139_ok

end

end TauTrack.Level353
