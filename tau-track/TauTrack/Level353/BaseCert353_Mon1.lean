/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon1_Raw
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

private theorem fact_prime_cmMon_353_1 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_1

def cmMonZ353_35 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_3
def cmMonMF353_35 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_35 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_35 = qExpansion 1 cmMonMF353_35 := by
  simp only [cmMonZ353_35, cmMonMF353_35, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_35 : TCert 414 cmMonZ353_35 cmMon353_35 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_35_ok

def cmMonZ353_36 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_4
def cmMonMF353_36 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_36 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_36 = qExpansion 1 cmMonMF353_36 := by
  simp only [cmMonZ353_36, cmMonMF353_36, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_36 : TCert 414 cmMonZ353_36 cmMon353_36 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_36_ok

def cmMonZ353_37 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_5
def cmMonMF353_37 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_37 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_37 = qExpansion 1 cmMonMF353_37 := by
  simp only [cmMonZ353_37, cmMonMF353_37, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_37 : TCert 414 cmMonZ353_37 cmMon353_37 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_37_ok

def cmMonZ353_38 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_6
def cmMonMF353_38 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_38 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_38 = qExpansion 1 cmMonMF353_38 := by
  simp only [cmMonZ353_38, cmMonMF353_38, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_38 : TCert 414 cmMonZ353_38 cmMon353_38 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_38_ok

def cmMonZ353_39 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_7
def cmMonMF353_39 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_39 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_39 = qExpansion 1 cmMonMF353_39 := by
  simp only [cmMonZ353_39, cmMonMF353_39, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_39 : TCert 414 cmMonZ353_39 cmMon353_39 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_39_ok

def cmMonZ353_40 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_8
def cmMonMF353_40 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_8.thetaForm))
theorem map_cmMonZ353_40 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_40 = qExpansion 1 cmMonMF353_40 := by
  simp only [cmMonZ353_40, cmMonMF353_40, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_40 : TCert 414 cmMonZ353_40 cmMon353_40 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr cmMon353_40_ok

def cmMonZ353_41 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_9
def cmMonMF353_41 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_9.thetaForm))
theorem map_cmMonZ353_41 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_41 = qExpansion 1 cmMonMF353_41 := by
  simp only [cmMonZ353_41, cmMonMF353_41, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_41 : TCert 414 cmMonZ353_41 cmMon353_41 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr cmMon353_41_ok

def cmMonZ353_42 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_10
def cmMonMF353_42 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_10.thetaForm))
theorem map_cmMonZ353_42 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_42 = qExpansion 1 cmMonMF353_42 := by
  simp only [cmMonZ353_42, cmMonMF353_42, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_42 : TCert 414 cmMonZ353_42 cmMon353_42 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr cmMon353_42_ok

def cmMonZ353_43 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_11
def cmMonMF353_43 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_11.thetaForm))
theorem map_cmMonZ353_43 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_43 = qExpansion 1 cmMonMF353_43 := by
  simp only [cmMonZ353_43, cmMonMF353_43, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_43 : TCert 414 cmMonZ353_43 cmMon353_43 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr cmMon353_43_ok

def cmMonZ353_44 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_12
def cmMonMF353_44 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_12.thetaForm))
theorem map_cmMonZ353_44 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_44 = qExpansion 1 cmMonMF353_44 := by
  simp only [cmMonZ353_44, cmMonMF353_44, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_44 : TCert 414 cmMonZ353_44 cmMon353_44 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr cmMon353_44_ok

def cmMonZ353_45 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_13
def cmMonMF353_45 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_45 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_45 = qExpansion 1 cmMonMF353_45 := by
  simp only [cmMonZ353_45, cmMonMF353_45, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_45 : TCert 414 cmMonZ353_45 cmMon353_45 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_45_ok

def cmMonZ353_46 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_14
def cmMonMF353_46 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_46 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_46 = qExpansion 1 cmMonMF353_46 := by
  simp only [cmMonZ353_46, cmMonMF353_46, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_46 : TCert 414 cmMonZ353_46 cmMon353_46 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_46_ok

def cmMonZ353_47 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_15
def cmMonMF353_47 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_15.thetaForm))
theorem map_cmMonZ353_47 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_47 = qExpansion 1 cmMonMF353_47 := by
  simp only [cmMonZ353_47, cmMonMF353_47, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_47 : TCert 414 cmMonZ353_47 cmMon353_47 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr cmMon353_47_ok

def cmMonZ353_48 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_16
def cmMonMF353_48 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_16.thetaForm))
theorem map_cmMonZ353_48 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_48 = qExpansion 1 cmMonMF353_48 := by
  simp only [cmMonZ353_48, cmMonMF353_48, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_48 : TCert 414 cmMonZ353_48 cmMon353_48 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr cmMon353_48_ok

def cmMonZ353_49 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_17
def cmMonMF353_49 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_17.thetaForm))
theorem map_cmMonZ353_49 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_49 = qExpansion 1 cmMonMF353_49 := by
  simp only [cmMonZ353_49, cmMonMF353_49, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_49 : TCert 414 cmMonZ353_49 cmMon353_49 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr cmMon353_49_ok

def cmMonZ353_50 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_18
def cmMonMF353_50 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_18.thetaForm))
theorem map_cmMonZ353_50 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_50 = qExpansion 1 cmMonMF353_50 := by
  simp only [cmMonZ353_50, cmMonMF353_50, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_50 : TCert 414 cmMonZ353_50 cmMon353_50 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr cmMon353_50_ok

def cmMonZ353_51 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_19
def cmMonMF353_51 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_51 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_51 = qExpansion 1 cmMonMF353_51 := by
  simp only [cmMonZ353_51, cmMonMF353_51, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_51 : TCert 414 cmMonZ353_51 cmMon353_51 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_51_ok

def cmMonZ353_52 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_20
def cmMonMF353_52 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_52 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_52 = qExpansion 1 cmMonMF353_52 := by
  simp only [cmMonZ353_52, cmMonMF353_52, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_52 : TCert 414 cmMonZ353_52 cmMon353_52 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_52_ok

def cmMonZ353_53 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_21
def cmMonMF353_53 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_53 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_53 = qExpansion 1 cmMonMF353_53 := by
  simp only [cmMonZ353_53, cmMonMF353_53, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_53 : TCert 414 cmMonZ353_53 cmMon353_53 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_53_ok

def cmMonZ353_54 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_22
def cmMonMF353_54 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_54 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_54 = qExpansion 1 cmMonMF353_54 := by
  simp only [cmMonZ353_54, cmMonMF353_54, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_54 : TCert 414 cmMonZ353_54 cmMon353_54 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_54_ok

def cmMonZ353_55 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_23
def cmMonMF353_55 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_55 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_55 = qExpansion 1 cmMonMF353_55 := by
  simp only [cmMonZ353_55, cmMonMF353_55, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_55 : TCert 414 cmMonZ353_55 cmMon353_55 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_55_ok

def cmMonZ353_56 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_24
def cmMonMF353_56 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_56 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_56 = qExpansion 1 cmMonMF353_56 := by
  simp only [cmMonZ353_56, cmMonMF353_56, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_56 : TCert 414 cmMonZ353_56 cmMon353_56 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_56_ok

def cmMonZ353_57 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_25
def cmMonMF353_57 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_57 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_57 = qExpansion 1 cmMonMF353_57 := by
  simp only [cmMonZ353_57, cmMonMF353_57, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_57 : TCert 414 cmMonZ353_57 cmMon353_57 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_57_ok

def cmMonZ353_58 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_26
def cmMonMF353_58 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_58 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_58 = qExpansion 1 cmMonMF353_58 := by
  simp only [cmMonZ353_58, cmMonMF353_58, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_58 : TCert 414 cmMonZ353_58 cmMon353_58 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_58_ok

def cmMonZ353_59 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_27
def cmMonMF353_59 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_59 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_59 = qExpansion 1 cmMonMF353_59 := by
  simp only [cmMonZ353_59, cmMonMF353_59, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_59 : TCert 414 cmMonZ353_59 cmMon353_59 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_59_ok

def cmMonZ353_60 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_28
def cmMonMF353_60 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_60 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_60 = qExpansion 1 cmMonMF353_60 := by
  simp only [cmMonZ353_60, cmMonMF353_60, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_60 : TCert 414 cmMonZ353_60 cmMon353_60 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_60_ok

def cmMonZ353_61 : ℤ⟦X⟧ := ((e4NZ 353) * e4Z) * thetaZ g353_29
def cmMonMF353_61 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) (((e4NForm 353).mul (e4Form 353)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_61 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_61 = qExpansion 1 cmMonMF353_61 := by
  simp only [cmMonZ353_61, cmMonMF353_61, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353, map_e4NZ 353]
theorem tcert_cmMon353_61 : TCert 414 cmMonZ353_61 cmMon353_61 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_61_ok

def cmMonZ353_62 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0
def cmMonMF353_62 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_0.thetaForm))
theorem map_cmMonZ353_62 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_62 = qExpansion 1 cmMonMF353_62 := by
  simp only [cmMonZ353_62, cmMonMF353_62, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_62 : TCert 414 cmMonZ353_62 cmMon353_62 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr cmMon353_62_ok

def cmMonZ353_63 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_1
def cmMonMF353_63 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_1.thetaForm))
theorem map_cmMonZ353_63 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_63 = qExpansion 1 cmMonMF353_63 := by
  simp only [cmMonZ353_63, cmMonMF353_63, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_63 : TCert 414 cmMonZ353_63 cmMon353_63 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr cmMon353_63_ok

def cmMonZ353_64 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_2
def cmMonMF353_64 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_2.thetaForm))
theorem map_cmMonZ353_64 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_64 = qExpansion 1 cmMonMF353_64 := by
  simp only [cmMonZ353_64, cmMonMF353_64, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_64 : TCert 414 cmMonZ353_64 cmMon353_64 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr cmMon353_64_ok

def cmMonZ353_65 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_3
def cmMonMF353_65 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_3.thetaForm))
theorem map_cmMonZ353_65 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_65 = qExpansion 1 cmMonMF353_65 := by
  simp only [cmMonZ353_65, cmMonMF353_65, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_65 : TCert 414 cmMonZ353_65 cmMon353_65 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr cmMon353_65_ok

def cmMonZ353_66 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_4
def cmMonMF353_66 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_4.thetaForm))
theorem map_cmMonZ353_66 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_66 = qExpansion 1 cmMonMF353_66 := by
  simp only [cmMonZ353_66, cmMonMF353_66, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_66 : TCert 414 cmMonZ353_66 cmMon353_66 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr cmMon353_66_ok

def cmMonZ353_67 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_5
def cmMonMF353_67 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_5.thetaForm))
theorem map_cmMonZ353_67 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_67 = qExpansion 1 cmMonMF353_67 := by
  simp only [cmMonZ353_67, cmMonMF353_67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_67 : TCert 414 cmMonZ353_67 cmMon353_67 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr cmMon353_67_ok

def cmMonZ353_68 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_6
def cmMonMF353_68 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_6.thetaForm))
theorem map_cmMonZ353_68 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_68 = qExpansion 1 cmMonMF353_68 := by
  simp only [cmMonZ353_68, cmMonMF353_68, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_68 : TCert 414 cmMonZ353_68 cmMon353_68 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr cmMon353_68_ok

def cmMonZ353_69 : ℤ⟦X⟧ := (((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_7
def cmMonMF353_69 : ModularForm (Γ 353) 10 := ModularForm.mcast (by norm_num) ((((e4NForm 353).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_7.thetaForm))
theorem map_cmMonZ353_69 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_69 = qExpansion 1 cmMonMF353_69 := by
  simp only [cmMonZ353_69, cmMonMF353_69, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
theorem tcert_cmMon353_69 : TCert 414 cmMonZ353_69 cmMon353_69 :=
  (((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr cmMon353_69_ok

end

end TauTrack.Level353
