/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon5_Raw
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

private theorem fact_prime_cmMon_353_5 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_5

def cmMonZ353_175 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_25
def cmMonMF353_175 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_175 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_175 = qExpansion 1 cmMonMF353_175 := by
  simp only [cmMonZ353_175, cmMonMF353_175, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_175 : TCert 414 cmMonZ353_175 cmMon353_175 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_175_ok

def cmMonZ353_176 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_26
def cmMonMF353_176 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_176 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_176 = qExpansion 1 cmMonMF353_176 := by
  simp only [cmMonZ353_176, cmMonMF353_176, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_176 : TCert 414 cmMonZ353_176 cmMon353_176 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_176_ok

def cmMonZ353_177 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_27
def cmMonMF353_177 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_177 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_177 = qExpansion 1 cmMonMF353_177 := by
  simp only [cmMonZ353_177, cmMonMF353_177, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_177 : TCert 414 cmMonZ353_177 cmMon353_177 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_177_ok

def cmMonZ353_178 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_28
def cmMonMF353_178 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_178 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_178 = qExpansion 1 cmMonMF353_178 := by
  simp only [cmMonZ353_178, cmMonMF353_178, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_178 : TCert 414 cmMonZ353_178 cmMon353_178 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_178_ok

def cmMonZ353_179 : ℤ⟦X⟧ := ((e4Z) * e4Z) * thetaZ g353_29
def cmMonMF353_179 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4Form 353).mul (e4Form 353)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_179 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_179 = qExpansion 1 cmMonMF353_179 := by
  simp only [cmMonZ353_179, cmMonMF353_179, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_179 : TCert 414 cmMonZ353_179 cmMon353_179 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_179_ok

def cmMonZ353_180 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0
def cmMonMF353_180 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_0.thetaForm))
theorem map_cmMonZ353_180 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_180 = qExpansion 1 cmMonMF353_180 := by
  simp only [cmMonZ353_180, cmMonMF353_180, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_180 : TCert 414 cmMonZ353_180 cmMon353_180 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr cmMon353_180_ok

def cmMonZ353_181 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_1
def cmMonMF353_181 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_181 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_181 = qExpansion 1 cmMonMF353_181 := by
  simp only [cmMonZ353_181, cmMonMF353_181, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_181 : TCert 414 cmMonZ353_181 cmMon353_181 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_181_ok

def cmMonZ353_182 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_2
def cmMonMF353_182 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_182 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_182 = qExpansion 1 cmMonMF353_182 := by
  simp only [cmMonZ353_182, cmMonMF353_182, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_182 : TCert 414 cmMonZ353_182 cmMon353_182 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_182_ok

def cmMonZ353_183 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_3
def cmMonMF353_183 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_183 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_183 = qExpansion 1 cmMonMF353_183 := by
  simp only [cmMonZ353_183, cmMonMF353_183, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_183 : TCert 414 cmMonZ353_183 cmMon353_183 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_183_ok

def cmMonZ353_184 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_4
def cmMonMF353_184 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_184 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_184 = qExpansion 1 cmMonMF353_184 := by
  simp only [cmMonZ353_184, cmMonMF353_184, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_184 : TCert 414 cmMonZ353_184 cmMon353_184 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_184_ok

def cmMonZ353_185 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_5
def cmMonMF353_185 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_185 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_185 = qExpansion 1 cmMonMF353_185 := by
  simp only [cmMonZ353_185, cmMonMF353_185, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_185 : TCert 414 cmMonZ353_185 cmMon353_185 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_185_ok

def cmMonZ353_186 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_6
def cmMonMF353_186 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_186 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_186 = qExpansion 1 cmMonMF353_186 := by
  simp only [cmMonZ353_186, cmMonMF353_186, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_186 : TCert 414 cmMonZ353_186 cmMon353_186 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_186_ok

def cmMonZ353_187 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_7
def cmMonMF353_187 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_187 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_187 = qExpansion 1 cmMonMF353_187 := by
  simp only [cmMonZ353_187, cmMonMF353_187, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_187 : TCert 414 cmMonZ353_187 cmMon353_187 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_187_ok

def cmMonZ353_188 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_8
def cmMonMF353_188 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_188 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_188 = qExpansion 1 cmMonMF353_188 := by
  simp only [cmMonZ353_188, cmMonMF353_188, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_188 : TCert 414 cmMonZ353_188 cmMon353_188 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_188_ok

def cmMonZ353_189 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_9
def cmMonMF353_189 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_189 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_189 = qExpansion 1 cmMonMF353_189 := by
  simp only [cmMonZ353_189, cmMonMF353_189, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_189 : TCert 414 cmMonZ353_189 cmMon353_189 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_189_ok

def cmMonZ353_190 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_10
def cmMonMF353_190 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_190 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_190 = qExpansion 1 cmMonMF353_190 := by
  simp only [cmMonZ353_190, cmMonMF353_190, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_190 : TCert 414 cmMonZ353_190 cmMon353_190 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_190_ok

def cmMonZ353_191 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_11
def cmMonMF353_191 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_191 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_191 = qExpansion 1 cmMonMF353_191 := by
  simp only [cmMonZ353_191, cmMonMF353_191, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_191 : TCert 414 cmMonZ353_191 cmMon353_191 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_191_ok

def cmMonZ353_192 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_12
def cmMonMF353_192 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_192 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_192 = qExpansion 1 cmMonMF353_192 := by
  simp only [cmMonZ353_192, cmMonMF353_192, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_192 : TCert 414 cmMonZ353_192 cmMon353_192 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_192_ok

def cmMonZ353_193 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_13
def cmMonMF353_193 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_193 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_193 = qExpansion 1 cmMonMF353_193 := by
  simp only [cmMonZ353_193, cmMonMF353_193, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_193 : TCert 414 cmMonZ353_193 cmMon353_193 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_193_ok

def cmMonZ353_194 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_14
def cmMonMF353_194 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_194 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_194 = qExpansion 1 cmMonMF353_194 := by
  simp only [cmMonZ353_194, cmMonMF353_194, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_194 : TCert 414 cmMonZ353_194 cmMon353_194 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_194_ok

def cmMonZ353_195 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_15
def cmMonMF353_195 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_195 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_195 = qExpansion 1 cmMonMF353_195 := by
  simp only [cmMonZ353_195, cmMonMF353_195, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_195 : TCert 414 cmMonZ353_195 cmMon353_195 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_195_ok

def cmMonZ353_196 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_16
def cmMonMF353_196 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_196 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_196 = qExpansion 1 cmMonMF353_196 := by
  simp only [cmMonZ353_196, cmMonMF353_196, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_196 : TCert 414 cmMonZ353_196 cmMon353_196 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_196_ok

def cmMonZ353_197 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_17
def cmMonMF353_197 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_197 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_197 = qExpansion 1 cmMonMF353_197 := by
  simp only [cmMonZ353_197, cmMonMF353_197, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_197 : TCert 414 cmMonZ353_197 cmMon353_197 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_197_ok

def cmMonZ353_198 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_18
def cmMonMF353_198 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_198 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_198 = qExpansion 1 cmMonMF353_198 := by
  simp only [cmMonZ353_198, cmMonMF353_198, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_198 : TCert 414 cmMonZ353_198 cmMon353_198 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_198_ok

def cmMonZ353_199 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_19
def cmMonMF353_199 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_199 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_199 = qExpansion 1 cmMonMF353_199 := by
  simp only [cmMonZ353_199, cmMonMF353_199, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_199 : TCert 414 cmMonZ353_199 cmMon353_199 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_199_ok

def cmMonZ353_200 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_20
def cmMonMF353_200 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_200 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_200 = qExpansion 1 cmMonMF353_200 := by
  simp only [cmMonZ353_200, cmMonMF353_200, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_200 : TCert 414 cmMonZ353_200 cmMon353_200 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_200_ok

def cmMonZ353_201 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_21
def cmMonMF353_201 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_201 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_201 = qExpansion 1 cmMonMF353_201 := by
  simp only [cmMonZ353_201, cmMonMF353_201, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_201 : TCert 414 cmMonZ353_201 cmMon353_201 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_201_ok

def cmMonZ353_202 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_22
def cmMonMF353_202 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_202 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_202 = qExpansion 1 cmMonMF353_202 := by
  simp only [cmMonZ353_202, cmMonMF353_202, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_202 : TCert 414 cmMonZ353_202 cmMon353_202 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_202_ok

def cmMonZ353_203 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_23
def cmMonMF353_203 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_203 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_203 = qExpansion 1 cmMonMF353_203 := by
  simp only [cmMonZ353_203, cmMonMF353_203, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_203 : TCert 414 cmMonZ353_203 cmMon353_203 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_203_ok

def cmMonZ353_204 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_24
def cmMonMF353_204 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_204 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_204 = qExpansion 1 cmMonMF353_204 := by
  simp only [cmMonZ353_204, cmMonMF353_204, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_204 : TCert 414 cmMonZ353_204 cmMon353_204 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_204_ok

def cmMonZ353_205 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_25
def cmMonMF353_205 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_205 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_205 = qExpansion 1 cmMonMF353_205 := by
  simp only [cmMonZ353_205, cmMonMF353_205, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_205 : TCert 414 cmMonZ353_205 cmMon353_205 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_205_ok

def cmMonZ353_206 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_26
def cmMonMF353_206 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_206 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_206 = qExpansion 1 cmMonMF353_206 := by
  simp only [cmMonZ353_206, cmMonMF353_206, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_206 : TCert 414 cmMonZ353_206 cmMon353_206 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_206_ok

def cmMonZ353_207 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_27
def cmMonMF353_207 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_207 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_207 = qExpansion 1 cmMonMF353_207 := by
  simp only [cmMonZ353_207, cmMonMF353_207, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_207 : TCert 414 cmMonZ353_207 cmMon353_207 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_207_ok

def cmMonZ353_208 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_28
def cmMonMF353_208 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_208 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_208 = qExpansion 1 cmMonMF353_208 := by
  simp only [cmMonZ353_208, cmMonMF353_208, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_208 : TCert 414 cmMonZ353_208 cmMon353_208 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_208_ok

def cmMonZ353_209 : ℤ⟦X⟧ := (((e4Z) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_29
def cmMonMF353_209 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4Form 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_209 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_209 = qExpansion 1 cmMonMF353_209 := by
  simp only [cmMonZ353_209, cmMonMF353_209, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
theorem tcert_cmMon353_209 : TCert 414 cmMonZ353_209 cmMon353_209 :=
  (((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_209_ok

end

end TauTrack.Level353
