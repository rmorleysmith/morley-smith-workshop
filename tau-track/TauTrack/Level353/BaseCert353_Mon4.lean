/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon4_Raw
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

private theorem fact_prime_cmMon_353_4 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_4

def cmMonZ353_140 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_28
def cmMonMF353_140 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_140 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_140 = qExpansion 1 cmMonMF353_140 := by
  simp only [cmMonZ353_140, cmMonMF353_140, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_140 : TCert 414 cmMonZ353_140 cmMon353_140 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_140_ok

def cmMonZ353_141 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2) * thetaZ g353_29
def cmMonMF353_141 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_2.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_141 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_141 = qExpansion 1 cmMonMF353_141 := by
  simp only [cmMonZ353_141, cmMonMF353_141, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_141 : TCert 414 cmMonZ353_141 cmMon353_141 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_141_ok

def cmMonZ353_142 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_19
def cmMonMF353_142 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_142 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_142 = qExpansion 1 cmMonMF353_142 := by
  simp only [cmMonZ353_142, cmMonMF353_142, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_142 : TCert 414 cmMonZ353_142 cmMon353_142 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_142_ok

def cmMonZ353_143 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_20
def cmMonMF353_143 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_143 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_143 = qExpansion 1 cmMonMF353_143 := by
  simp only [cmMonZ353_143, cmMonMF353_143, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_143 : TCert 414 cmMonZ353_143 cmMon353_143 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_143_ok

def cmMonZ353_144 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_21
def cmMonMF353_144 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_144 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_144 = qExpansion 1 cmMonMF353_144 := by
  simp only [cmMonZ353_144, cmMonMF353_144, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_144 : TCert 414 cmMonZ353_144 cmMon353_144 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_144_ok

def cmMonZ353_145 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_22
def cmMonMF353_145 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_145 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_145 = qExpansion 1 cmMonMF353_145 := by
  simp only [cmMonZ353_145, cmMonMF353_145, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_145 : TCert 414 cmMonZ353_145 cmMon353_145 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_145_ok

def cmMonZ353_146 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_23
def cmMonMF353_146 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_146 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_146 = qExpansion 1 cmMonMF353_146 := by
  simp only [cmMonZ353_146, cmMonMF353_146, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_146 : TCert 414 cmMonZ353_146 cmMon353_146 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_146_ok

def cmMonZ353_147 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_3) * thetaZ g353_24
def cmMonMF353_147 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_3.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_147 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_147 = qExpansion 1 cmMonMF353_147 := by
  simp only [cmMonZ353_147, cmMonMF353_147, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_147 : TCert 414 cmMonZ353_147 cmMon353_147 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_147_ok

def cmMonZ353_148 : ℤ⟦X⟧ := (e4Z) * e6NZ 353
def cmMonMF353_148 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((e4Form 353).mul (e6NForm 353))
theorem map_cmMonZ353_148 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_148 = qExpansion 1 cmMonMF353_148 := by
  simp only [cmMonZ353_148, cmMonMF353_148, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4Z 353, map_e6NZ 353]
theorem tcert_cmMon353_148 : TCert 414 cmMonZ353_148 cmMon353_148 :=
  (((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e6N_353 (by omega))).congr cmMon353_148_ok

def cmMonZ353_149 : ℤ⟦X⟧ := (e4Z) * e6Z
def cmMonMF353_149 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((e4Form 353).mul (e6Form 353))
theorem map_cmMonZ353_149 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_149 = qExpansion 1 cmMonMF353_149 := by
  simp only [cmMonZ353_149, cmMonMF353_149, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4Z 353, map_e6Z 353]
theorem tcert_cmMon353_149 : TCert 414 cmMonZ353_149 cmMon353_149 :=
  (((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e6_353 (by omega))).congr cmMon353_149_ok

def cmMonZ353_150 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_0
def cmMonMF353_150 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_0.thetaForm))
theorem map_cmMonZ353_150 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_150 = qExpansion 1 cmMonMF353_150 := by
  simp only [cmMonZ353_150, cmMonMF353_150, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_150 : TCert 414 cmMonZ353_150 cmMon353_150 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr cmMon353_150_ok

def cmMonZ353_151 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_1
def cmMonMF353_151 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_151 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_151 = qExpansion 1 cmMonMF353_151 := by
  simp only [cmMonZ353_151, cmMonMF353_151, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_151 : TCert 414 cmMonZ353_151 cmMon353_151 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_151_ok

def cmMonZ353_152 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_2
def cmMonMF353_152 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_152 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_152 = qExpansion 1 cmMonMF353_152 := by
  simp only [cmMonZ353_152, cmMonMF353_152, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_152 : TCert 414 cmMonZ353_152 cmMon353_152 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_152_ok

def cmMonZ353_153 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_3
def cmMonMF353_153 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_153 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_153 = qExpansion 1 cmMonMF353_153 := by
  simp only [cmMonZ353_153, cmMonMF353_153, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_153 : TCert 414 cmMonZ353_153 cmMon353_153 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_153_ok

def cmMonZ353_154 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_4
def cmMonMF353_154 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_154 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_154 = qExpansion 1 cmMonMF353_154 := by
  simp only [cmMonZ353_154, cmMonMF353_154, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_154 : TCert 414 cmMonZ353_154 cmMon353_154 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_154_ok

def cmMonZ353_155 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_5
def cmMonMF353_155 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_155 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_155 = qExpansion 1 cmMonMF353_155 := by
  simp only [cmMonZ353_155, cmMonMF353_155, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_155 : TCert 414 cmMonZ353_155 cmMon353_155 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_155_ok

def cmMonZ353_156 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_6
def cmMonMF353_156 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_156 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_156 = qExpansion 1 cmMonMF353_156 := by
  simp only [cmMonZ353_156, cmMonMF353_156, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_156 : TCert 414 cmMonZ353_156 cmMon353_156 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_156_ok

def cmMonZ353_157 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_7
def cmMonMF353_157 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_157 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_157 = qExpansion 1 cmMonMF353_157 := by
  simp only [cmMonZ353_157, cmMonMF353_157, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_157 : TCert 414 cmMonZ353_157 cmMon353_157 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_157_ok

def cmMonZ353_158 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_8
def cmMonMF353_158 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_158 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_158 = qExpansion 1 cmMonMF353_158 := by
  simp only [cmMonZ353_158, cmMonMF353_158, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_158 : TCert 414 cmMonZ353_158 cmMon353_158 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_158_ok

def cmMonZ353_159 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_9
def cmMonMF353_159 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_159 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_159 = qExpansion 1 cmMonMF353_159 := by
  simp only [cmMonZ353_159, cmMonMF353_159, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_159 : TCert 414 cmMonZ353_159 cmMon353_159 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_159_ok

def cmMonZ353_160 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_10
def cmMonMF353_160 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_160 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_160 = qExpansion 1 cmMonMF353_160 := by
  simp only [cmMonZ353_160, cmMonMF353_160, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_160 : TCert 414 cmMonZ353_160 cmMon353_160 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_160_ok

def cmMonZ353_161 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_11
def cmMonMF353_161 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_161 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_161 = qExpansion 1 cmMonMF353_161 := by
  simp only [cmMonZ353_161, cmMonMF353_161, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_161 : TCert 414 cmMonZ353_161 cmMon353_161 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_161_ok

def cmMonZ353_162 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_12
def cmMonMF353_162 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_162 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_162 = qExpansion 1 cmMonMF353_162 := by
  simp only [cmMonZ353_162, cmMonMF353_162, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_162 : TCert 414 cmMonZ353_162 cmMon353_162 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_162_ok

def cmMonZ353_163 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_13
def cmMonMF353_163 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_163 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_163 = qExpansion 1 cmMonMF353_163 := by
  simp only [cmMonZ353_163, cmMonMF353_163, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_163 : TCert 414 cmMonZ353_163 cmMon353_163 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_163_ok

def cmMonZ353_164 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_14
def cmMonMF353_164 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_164 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_164 = qExpansion 1 cmMonMF353_164 := by
  simp only [cmMonZ353_164, cmMonMF353_164, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_164 : TCert 414 cmMonZ353_164 cmMon353_164 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_164_ok

def cmMonZ353_165 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_15
def cmMonMF353_165 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_165 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_165 = qExpansion 1 cmMonMF353_165 := by
  simp only [cmMonZ353_165, cmMonMF353_165, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_165 : TCert 414 cmMonZ353_165 cmMon353_165 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_165_ok

def cmMonZ353_166 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_16
def cmMonMF353_166 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_166 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_166 = qExpansion 1 cmMonMF353_166 := by
  simp only [cmMonZ353_166, cmMonMF353_166, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_166 : TCert 414 cmMonZ353_166 cmMon353_166 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_166_ok

def cmMonZ353_167 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_17
def cmMonMF353_167 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_167 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_167 = qExpansion 1 cmMonMF353_167 := by
  simp only [cmMonZ353_167, cmMonMF353_167, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_167 : TCert 414 cmMonZ353_167 cmMon353_167 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_167_ok

def cmMonZ353_168 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_18
def cmMonMF353_168 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_168 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_168 = qExpansion 1 cmMonMF353_168 := by
  simp only [cmMonZ353_168, cmMonMF353_168, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_168 : TCert 414 cmMonZ353_168 cmMon353_168 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_168_ok

def cmMonZ353_169 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_19
def cmMonMF353_169 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_169 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_169 = qExpansion 1 cmMonMF353_169 := by
  simp only [cmMonZ353_169, cmMonMF353_169, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_169 : TCert 414 cmMonZ353_169 cmMon353_169 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_169_ok

def cmMonZ353_170 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_20
def cmMonMF353_170 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_170 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_170 = qExpansion 1 cmMonMF353_170 := by
  simp only [cmMonZ353_170, cmMonMF353_170, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_170 : TCert 414 cmMonZ353_170 cmMon353_170 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_170_ok

def cmMonZ353_171 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_21
def cmMonMF353_171 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_171 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_171 = qExpansion 1 cmMonMF353_171 := by
  simp only [cmMonZ353_171, cmMonMF353_171, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_171 : TCert 414 cmMonZ353_171 cmMon353_171 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_171_ok

def cmMonZ353_172 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_22
def cmMonMF353_172 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_172 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_172 = qExpansion 1 cmMonMF353_172 := by
  simp only [cmMonZ353_172, cmMonMF353_172, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_172 : TCert 414 cmMonZ353_172 cmMon353_172 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_172_ok

def cmMonZ353_173 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_23
def cmMonMF353_173 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_173 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_173 = qExpansion 1 cmMonMF353_173 := by
  simp only [cmMonZ353_173, cmMonMF353_173, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_173 : TCert 414 cmMonZ353_173 cmMon353_173 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_173_ok

def cmMonZ353_174 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_24
def cmMonMF353_174 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_174 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_174 = qExpansion 1 cmMonMF353_174 := by
  simp only [cmMonZ353_174, cmMonMF353_174, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_174 : TCert 414 cmMonZ353_174 cmMon353_174 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_174_ok

end

end TauTrack.Level353
