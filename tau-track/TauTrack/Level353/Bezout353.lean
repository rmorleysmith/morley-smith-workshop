/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.Bezout353_Raw
import TauTrack.PrimeLevel.GeneralWeightChart

/-!
# Weight-12 Bézout identity (`M = 355`) for `353a1`
-/

open UpperHalfPlane hiding I
open ModularForm PowerSeries TauCeti TauCeti.ModularForm
open TauTrack.Siegel TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge
open TauTrack.PrimeLevel TauTrack.PrimeLevel.PolyTruncExtraPure TauTrack.PrimeLevel.PolyTruncExtraBridge
open scoped MatrixGroups ModularForm

namespace TauTrack.Level353

noncomputable section

private theorem fact_prime_bez_353 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_bez_353

private def bezMonZ353_0 : ℤ⟦X⟧ := (e4NZ 353) * e4NZ 353
private def bezMonFD353_0 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) (((FrickeDualMF.E4N 353)).mul ((FrickeDualMF.E4N 353)))
private theorem map_bezMonZ353_0 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_0 = qExpansion 1 bezMonFD353_0.form := by
  simp only [bezMonZ353_0, bezMonFD353_0, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_0 : TCert 355 bezMonZ353_0 bezMon353_0 :=
  (((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4N_353 (by omega))).congr bezMon353_0_ok

private def bezMonZ353_1 : ℤ⟦X⟧ := (e4NZ 353) * e4Z
private def bezMonFD353_1 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) (((FrickeDualMF.E4N 353)).mul ((FrickeDualMF.E4 353)))
private theorem map_bezMonZ353_1 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_1 = qExpansion 1 bezMonFD353_1.form := by
  simp only [bezMonZ353_1, bezMonFD353_1, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4Z 353, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_1 : TCert 355 bezMonZ353_1 bezMon353_1 :=
  (((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).congr bezMon353_1_ok

private def bezMonZ353_2 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_0
private def bezMonFD353_2 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_0))
private theorem map_bezMonZ353_2 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_2 = qExpansion 1 bezMonFD353_2.form := by
  simp only [bezMonZ353_2, bezMonFD353_2, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_2 : TCert 355 bezMonZ353_2 bezMon353_2 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr bezMon353_2_ok

private def bezMonZ353_3 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_1
private def bezMonFD353_3 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_1))
private theorem map_bezMonZ353_3 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_3 = qExpansion 1 bezMonFD353_3.form := by
  simp only [bezMonZ353_3, bezMonFD353_3, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_3 : TCert 355 bezMonZ353_3 bezMon353_3 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr bezMon353_3_ok

private def bezMonZ353_4 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_2
private def bezMonFD353_4 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_2))
private theorem map_bezMonZ353_4 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_4 = qExpansion 1 bezMonFD353_4.form := by
  simp only [bezMonZ353_4, bezMonFD353_4, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_4 : TCert 355 bezMonZ353_4 bezMon353_4 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr bezMon353_4_ok

private def bezMonZ353_5 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_3
private def bezMonFD353_5 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_3))
private theorem map_bezMonZ353_5 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_5 = qExpansion 1 bezMonFD353_5.form := by
  simp only [bezMonZ353_5, bezMonFD353_5, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_5 : TCert 355 bezMonZ353_5 bezMon353_5 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr bezMon353_5_ok

private def bezMonZ353_6 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_4
private def bezMonFD353_6 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_4))
private theorem map_bezMonZ353_6 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_6 = qExpansion 1 bezMonFD353_6.form := by
  simp only [bezMonZ353_6, bezMonFD353_6, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_6 : TCert 355 bezMonZ353_6 bezMon353_6 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr bezMon353_6_ok

private def bezMonZ353_7 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_5
private def bezMonFD353_7 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_5))
private theorem map_bezMonZ353_7 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_7 = qExpansion 1 bezMonFD353_7.form := by
  simp only [bezMonZ353_7, bezMonFD353_7, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_7 : TCert 355 bezMonZ353_7 bezMon353_7 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr bezMon353_7_ok

private def bezMonZ353_8 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_6
private def bezMonFD353_8 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_6))
private theorem map_bezMonZ353_8 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_8 = qExpansion 1 bezMonFD353_8.form := by
  simp only [bezMonZ353_8, bezMonFD353_8, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_8 : TCert 355 bezMonZ353_8 bezMon353_8 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr bezMon353_8_ok

private def bezMonZ353_9 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_7
private def bezMonFD353_9 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_7))
private theorem map_bezMonZ353_9 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_9 = qExpansion 1 bezMonFD353_9.form := by
  simp only [bezMonZ353_9, bezMonFD353_9, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_9 : TCert 355 bezMonZ353_9 bezMon353_9 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr bezMon353_9_ok

private def bezMonZ353_10 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_8
private def bezMonFD353_10 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_8))
private theorem map_bezMonZ353_10 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_10 = qExpansion 1 bezMonFD353_10.form := by
  simp only [bezMonZ353_10, bezMonFD353_10, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_10 : TCert 355 bezMonZ353_10 bezMon353_10 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr bezMon353_10_ok

private def bezMonZ353_11 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_9
private def bezMonFD353_11 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_9))
private theorem map_bezMonZ353_11 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_11 = qExpansion 1 bezMonFD353_11.form := by
  simp only [bezMonZ353_11, bezMonFD353_11, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_11 : TCert 355 bezMonZ353_11 bezMon353_11 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr bezMon353_11_ok

private def bezMonZ353_12 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_10
private def bezMonFD353_12 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_10))
private theorem map_bezMonZ353_12 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_12 = qExpansion 1 bezMonFD353_12.form := by
  simp only [bezMonZ353_12, bezMonFD353_12, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_12 : TCert 355 bezMonZ353_12 bezMon353_12 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr bezMon353_12_ok

private def bezMonZ353_13 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_11
private def bezMonFD353_13 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_11))
private theorem map_bezMonZ353_13 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_13 = qExpansion 1 bezMonFD353_13.form := by
  simp only [bezMonZ353_13, bezMonFD353_13, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_13 : TCert 355 bezMonZ353_13 bezMon353_13 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr bezMon353_13_ok

private def bezMonZ353_14 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_12
private def bezMonFD353_14 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_12))
private theorem map_bezMonZ353_14 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_14 = qExpansion 1 bezMonFD353_14.form := by
  simp only [bezMonZ353_14, bezMonFD353_14, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_14 : TCert 355 bezMonZ353_14 bezMon353_14 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr bezMon353_14_ok

private def bezMonZ353_15 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_13
private def bezMonFD353_15 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_13))
private theorem map_bezMonZ353_15 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_15 = qExpansion 1 bezMonFD353_15.form := by
  simp only [bezMonZ353_15, bezMonFD353_15, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_15 : TCert 355 bezMonZ353_15 bezMon353_15 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr bezMon353_15_ok

private def bezMonZ353_16 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_14
private def bezMonFD353_16 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_14))
private theorem map_bezMonZ353_16 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_16 = qExpansion 1 bezMonFD353_16.form := by
  simp only [bezMonZ353_16, bezMonFD353_16, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_16 : TCert 355 bezMonZ353_16 bezMon353_16 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr bezMon353_16_ok

private def bezMonZ353_17 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_15
private def bezMonFD353_17 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_15))
private theorem map_bezMonZ353_17 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_17 = qExpansion 1 bezMonFD353_17.form := by
  simp only [bezMonZ353_17, bezMonFD353_17, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_17 : TCert 355 bezMonZ353_17 bezMon353_17 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr bezMon353_17_ok

private def bezMonZ353_18 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_16
private def bezMonFD353_18 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_16))
private theorem map_bezMonZ353_18 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_18 = qExpansion 1 bezMonFD353_18.form := by
  simp only [bezMonZ353_18, bezMonFD353_18, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_18 : TCert 355 bezMonZ353_18 bezMon353_18 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr bezMon353_18_ok

private def bezMonZ353_19 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_17
private def bezMonFD353_19 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_17))
private theorem map_bezMonZ353_19 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_19 = qExpansion 1 bezMonFD353_19.form := by
  simp only [bezMonZ353_19, bezMonFD353_19, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_19 : TCert 355 bezMonZ353_19 bezMon353_19 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr bezMon353_19_ok

private def bezMonZ353_20 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_18
private def bezMonFD353_20 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_18))
private theorem map_bezMonZ353_20 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_20 = qExpansion 1 bezMonFD353_20.form := by
  simp only [bezMonZ353_20, bezMonFD353_20, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_20 : TCert 355 bezMonZ353_20 bezMon353_20 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr bezMon353_20_ok

private def bezMonZ353_21 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_19
private def bezMonFD353_21 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_19))
private theorem map_bezMonZ353_21 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_21 = qExpansion 1 bezMonFD353_21.form := by
  simp only [bezMonZ353_21, bezMonFD353_21, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_21 : TCert 355 bezMonZ353_21 bezMon353_21 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_21_ok

private def bezMonZ353_22 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_20
private def bezMonFD353_22 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_20))
private theorem map_bezMonZ353_22 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_22 = qExpansion 1 bezMonFD353_22.form := by
  simp only [bezMonZ353_22, bezMonFD353_22, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_22 : TCert 355 bezMonZ353_22 bezMon353_22 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr bezMon353_22_ok

private def bezMonZ353_23 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_21
private def bezMonFD353_23 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_21))
private theorem map_bezMonZ353_23 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_23 = qExpansion 1 bezMonFD353_23.form := by
  simp only [bezMonZ353_23, bezMonFD353_23, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_23 : TCert 355 bezMonZ353_23 bezMon353_23 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr bezMon353_23_ok

private def bezMonZ353_24 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_22
private def bezMonFD353_24 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_22))
private theorem map_bezMonZ353_24 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_24 = qExpansion 1 bezMonFD353_24.form := by
  simp only [bezMonZ353_24, bezMonFD353_24, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_24 : TCert 355 bezMonZ353_24 bezMon353_24 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr bezMon353_24_ok

private def bezMonZ353_25 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_23
private def bezMonFD353_25 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_23))
private theorem map_bezMonZ353_25 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_25 = qExpansion 1 bezMonFD353_25.form := by
  simp only [bezMonZ353_25, bezMonFD353_25, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_25 : TCert 355 bezMonZ353_25 bezMon353_25 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr bezMon353_25_ok

private def bezMonZ353_26 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_24
private def bezMonFD353_26 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_24))
private theorem map_bezMonZ353_26 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_26 = qExpansion 1 bezMonFD353_26.form := by
  simp only [bezMonZ353_26, bezMonFD353_26, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_26 : TCert 355 bezMonZ353_26 bezMon353_26 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr bezMon353_26_ok

private def bezMonZ353_27 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_25
private def bezMonFD353_27 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_25))
private theorem map_bezMonZ353_27 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_27 = qExpansion 1 bezMonFD353_27.form := by
  simp only [bezMonZ353_27, bezMonFD353_27, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_27 : TCert 355 bezMonZ353_27 bezMon353_27 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr bezMon353_27_ok

private def bezMonZ353_28 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_26
private def bezMonFD353_28 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_26))
private theorem map_bezMonZ353_28 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_28 = qExpansion 1 bezMonFD353_28.form := by
  simp only [bezMonZ353_28, bezMonFD353_28, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_28 : TCert 355 bezMonZ353_28 bezMon353_28 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr bezMon353_28_ok

private def bezMonZ353_29 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_27
private def bezMonFD353_29 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_27))
private theorem map_bezMonZ353_29 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_29 = qExpansion 1 bezMonFD353_29.form := by
  simp only [bezMonZ353_29, bezMonFD353_29, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_29 : TCert 355 bezMonZ353_29 bezMon353_29 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr bezMon353_29_ok

private def bezMonZ353_30 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_28
private def bezMonFD353_30 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_28))
private theorem map_bezMonZ353_30 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_30 = qExpansion 1 bezMonFD353_30.form := by
  simp only [bezMonZ353_30, bezMonFD353_30, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_30 : TCert 355 bezMonZ353_30 bezMon353_30 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr bezMon353_30_ok

private def bezMonZ353_31 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_0) * thetaZ g353_29
private def bezMonFD353_31 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_0)).mul (thFD_353_29))
private theorem map_bezMonZ353_31 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_31 = qExpansion 1 bezMonFD353_31.form := by
  simp only [bezMonZ353_31, bezMonFD353_31, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_31 : TCert 355 bezMonZ353_31 bezMon353_31 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr bezMon353_31_ok

private def bezMonZ353_32 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_1
private def bezMonFD353_32 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_1))
private theorem map_bezMonZ353_32 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_32 = qExpansion 1 bezMonFD353_32.form := by
  simp only [bezMonZ353_32, bezMonFD353_32, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_32 : TCert 355 bezMonZ353_32 bezMon353_32 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr bezMon353_32_ok

private def bezMonZ353_33 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_2
private def bezMonFD353_33 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_2))
private theorem map_bezMonZ353_33 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_33 = qExpansion 1 bezMonFD353_33.form := by
  simp only [bezMonZ353_33, bezMonFD353_33, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_33 : TCert 355 bezMonZ353_33 bezMon353_33 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr bezMon353_33_ok

private def bezMonZ353_34 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_3
private def bezMonFD353_34 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_3))
private theorem map_bezMonZ353_34 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_34 = qExpansion 1 bezMonFD353_34.form := by
  simp only [bezMonZ353_34, bezMonFD353_34, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_34 : TCert 355 bezMonZ353_34 bezMon353_34 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr bezMon353_34_ok

private def bezMonZ353_35 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_4
private def bezMonFD353_35 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_4))
private theorem map_bezMonZ353_35 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_35 = qExpansion 1 bezMonFD353_35.form := by
  simp only [bezMonZ353_35, bezMonFD353_35, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_35 : TCert 355 bezMonZ353_35 bezMon353_35 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr bezMon353_35_ok

private def bezMonZ353_36 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_5
private def bezMonFD353_36 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_5))
private theorem map_bezMonZ353_36 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_36 = qExpansion 1 bezMonFD353_36.form := by
  simp only [bezMonZ353_36, bezMonFD353_36, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_36 : TCert 355 bezMonZ353_36 bezMon353_36 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr bezMon353_36_ok

private def bezMonZ353_37 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_6
private def bezMonFD353_37 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_6))
private theorem map_bezMonZ353_37 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_37 = qExpansion 1 bezMonFD353_37.form := by
  simp only [bezMonZ353_37, bezMonFD353_37, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_37 : TCert 355 bezMonZ353_37 bezMon353_37 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr bezMon353_37_ok

private def bezMonZ353_38 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_7
private def bezMonFD353_38 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_7))
private theorem map_bezMonZ353_38 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_38 = qExpansion 1 bezMonFD353_38.form := by
  simp only [bezMonZ353_38, bezMonFD353_38, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_38 : TCert 355 bezMonZ353_38 bezMon353_38 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr bezMon353_38_ok

private def bezMonZ353_39 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_8
private def bezMonFD353_39 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_8))
private theorem map_bezMonZ353_39 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_39 = qExpansion 1 bezMonFD353_39.form := by
  simp only [bezMonZ353_39, bezMonFD353_39, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_39 : TCert 355 bezMonZ353_39 bezMon353_39 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr bezMon353_39_ok

private def bezMonZ353_40 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_9
private def bezMonFD353_40 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_9))
private theorem map_bezMonZ353_40 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_40 = qExpansion 1 bezMonFD353_40.form := by
  simp only [bezMonZ353_40, bezMonFD353_40, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_40 : TCert 355 bezMonZ353_40 bezMon353_40 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr bezMon353_40_ok

private def bezMonZ353_41 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_10
private def bezMonFD353_41 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_10))
private theorem map_bezMonZ353_41 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_41 = qExpansion 1 bezMonFD353_41.form := by
  simp only [bezMonZ353_41, bezMonFD353_41, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_41 : TCert 355 bezMonZ353_41 bezMon353_41 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr bezMon353_41_ok

private def bezMonZ353_42 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_11
private def bezMonFD353_42 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_11))
private theorem map_bezMonZ353_42 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_42 = qExpansion 1 bezMonFD353_42.form := by
  simp only [bezMonZ353_42, bezMonFD353_42, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_42 : TCert 355 bezMonZ353_42 bezMon353_42 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr bezMon353_42_ok

private def bezMonZ353_43 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_12
private def bezMonFD353_43 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_12))
private theorem map_bezMonZ353_43 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_43 = qExpansion 1 bezMonFD353_43.form := by
  simp only [bezMonZ353_43, bezMonFD353_43, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_43 : TCert 355 bezMonZ353_43 bezMon353_43 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr bezMon353_43_ok

private def bezMonZ353_44 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_13
private def bezMonFD353_44 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_13))
private theorem map_bezMonZ353_44 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_44 = qExpansion 1 bezMonFD353_44.form := by
  simp only [bezMonZ353_44, bezMonFD353_44, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_44 : TCert 355 bezMonZ353_44 bezMon353_44 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr bezMon353_44_ok

private def bezMonZ353_45 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_14
private def bezMonFD353_45 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_14))
private theorem map_bezMonZ353_45 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_45 = qExpansion 1 bezMonFD353_45.form := by
  simp only [bezMonZ353_45, bezMonFD353_45, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_45 : TCert 355 bezMonZ353_45 bezMon353_45 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr bezMon353_45_ok

private def bezMonZ353_46 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_15
private def bezMonFD353_46 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_15))
private theorem map_bezMonZ353_46 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_46 = qExpansion 1 bezMonFD353_46.form := by
  simp only [bezMonZ353_46, bezMonFD353_46, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_46 : TCert 355 bezMonZ353_46 bezMon353_46 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr bezMon353_46_ok

private def bezMonZ353_47 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_16
private def bezMonFD353_47 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_16))
private theorem map_bezMonZ353_47 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_47 = qExpansion 1 bezMonFD353_47.form := by
  simp only [bezMonZ353_47, bezMonFD353_47, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_47 : TCert 355 bezMonZ353_47 bezMon353_47 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr bezMon353_47_ok

private def bezMonZ353_48 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_17
private def bezMonFD353_48 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_17))
private theorem map_bezMonZ353_48 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_48 = qExpansion 1 bezMonFD353_48.form := by
  simp only [bezMonZ353_48, bezMonFD353_48, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_48 : TCert 355 bezMonZ353_48 bezMon353_48 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr bezMon353_48_ok

private def bezMonZ353_49 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_18
private def bezMonFD353_49 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_18))
private theorem map_bezMonZ353_49 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_49 = qExpansion 1 bezMonFD353_49.form := by
  simp only [bezMonZ353_49, bezMonFD353_49, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_49 : TCert 355 bezMonZ353_49 bezMon353_49 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr bezMon353_49_ok

private def bezMonZ353_50 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_19
private def bezMonFD353_50 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_19))
private theorem map_bezMonZ353_50 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_50 = qExpansion 1 bezMonFD353_50.form := by
  simp only [bezMonZ353_50, bezMonFD353_50, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_50 : TCert 355 bezMonZ353_50 bezMon353_50 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_50_ok

private def bezMonZ353_51 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_20
private def bezMonFD353_51 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_20))
private theorem map_bezMonZ353_51 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_51 = qExpansion 1 bezMonFD353_51.form := by
  simp only [bezMonZ353_51, bezMonFD353_51, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_51 : TCert 355 bezMonZ353_51 bezMon353_51 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr bezMon353_51_ok

private def bezMonZ353_52 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_21
private def bezMonFD353_52 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_21))
private theorem map_bezMonZ353_52 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_52 = qExpansion 1 bezMonFD353_52.form := by
  simp only [bezMonZ353_52, bezMonFD353_52, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_52 : TCert 355 bezMonZ353_52 bezMon353_52 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr bezMon353_52_ok

private def bezMonZ353_53 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_22
private def bezMonFD353_53 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_22))
private theorem map_bezMonZ353_53 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_53 = qExpansion 1 bezMonFD353_53.form := by
  simp only [bezMonZ353_53, bezMonFD353_53, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_53 : TCert 355 bezMonZ353_53 bezMon353_53 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr bezMon353_53_ok

private def bezMonZ353_54 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_23
private def bezMonFD353_54 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_23))
private theorem map_bezMonZ353_54 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_54 = qExpansion 1 bezMonFD353_54.form := by
  simp only [bezMonZ353_54, bezMonFD353_54, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_54 : TCert 355 bezMonZ353_54 bezMon353_54 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr bezMon353_54_ok

private def bezMonZ353_55 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_24
private def bezMonFD353_55 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_24))
private theorem map_bezMonZ353_55 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_55 = qExpansion 1 bezMonFD353_55.form := by
  simp only [bezMonZ353_55, bezMonFD353_55, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_55 : TCert 355 bezMonZ353_55 bezMon353_55 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr bezMon353_55_ok

private def bezMonZ353_56 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_25
private def bezMonFD353_56 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_25))
private theorem map_bezMonZ353_56 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_56 = qExpansion 1 bezMonFD353_56.form := by
  simp only [bezMonZ353_56, bezMonFD353_56, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_56 : TCert 355 bezMonZ353_56 bezMon353_56 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr bezMon353_56_ok

private def bezMonZ353_57 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_26
private def bezMonFD353_57 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_26))
private theorem map_bezMonZ353_57 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_57 = qExpansion 1 bezMonFD353_57.form := by
  simp only [bezMonZ353_57, bezMonFD353_57, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_57 : TCert 355 bezMonZ353_57 bezMon353_57 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr bezMon353_57_ok

private def bezMonZ353_58 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_27
private def bezMonFD353_58 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_27))
private theorem map_bezMonZ353_58 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_58 = qExpansion 1 bezMonFD353_58.form := by
  simp only [bezMonZ353_58, bezMonFD353_58, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_58 : TCert 355 bezMonZ353_58 bezMon353_58 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr bezMon353_58_ok

private def bezMonZ353_59 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_28
private def bezMonFD353_59 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_28))
private theorem map_bezMonZ353_59 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_59 = qExpansion 1 bezMonFD353_59.form := by
  simp only [bezMonZ353_59, bezMonFD353_59, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_59 : TCert 355 bezMonZ353_59 bezMon353_59 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr bezMon353_59_ok

private def bezMonZ353_60 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_1) * thetaZ g353_29
private def bezMonFD353_60 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_1)).mul (thFD_353_29))
private theorem map_bezMonZ353_60 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_60 = qExpansion 1 bezMonFD353_60.form := by
  simp only [bezMonZ353_60, bezMonFD353_60, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_60 : TCert 355 bezMonZ353_60 bezMon353_60 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr bezMon353_60_ok

private def bezMonZ353_61 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_2
private def bezMonFD353_61 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_2))
private theorem map_bezMonZ353_61 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_61 = qExpansion 1 bezMonFD353_61.form := by
  simp only [bezMonZ353_61, bezMonFD353_61, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_61 : TCert 355 bezMonZ353_61 bezMon353_61 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr bezMon353_61_ok

private def bezMonZ353_62 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_3
private def bezMonFD353_62 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_3))
private theorem map_bezMonZ353_62 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_62 = qExpansion 1 bezMonFD353_62.form := by
  simp only [bezMonZ353_62, bezMonFD353_62, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_62 : TCert 355 bezMonZ353_62 bezMon353_62 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr bezMon353_62_ok

private def bezMonZ353_63 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_4
private def bezMonFD353_63 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_4))
private theorem map_bezMonZ353_63 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_63 = qExpansion 1 bezMonFD353_63.form := by
  simp only [bezMonZ353_63, bezMonFD353_63, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_63 : TCert 355 bezMonZ353_63 bezMon353_63 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr bezMon353_63_ok

private def bezMonZ353_64 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_5
private def bezMonFD353_64 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_5))
private theorem map_bezMonZ353_64 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_64 = qExpansion 1 bezMonFD353_64.form := by
  simp only [bezMonZ353_64, bezMonFD353_64, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_64 : TCert 355 bezMonZ353_64 bezMon353_64 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr bezMon353_64_ok

private def bezMonZ353_65 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_6
private def bezMonFD353_65 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_6))
private theorem map_bezMonZ353_65 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_65 = qExpansion 1 bezMonFD353_65.form := by
  simp only [bezMonZ353_65, bezMonFD353_65, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_65 : TCert 355 bezMonZ353_65 bezMon353_65 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr bezMon353_65_ok

private def bezMonZ353_66 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_7
private def bezMonFD353_66 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_7))
private theorem map_bezMonZ353_66 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_66 = qExpansion 1 bezMonFD353_66.form := by
  simp only [bezMonZ353_66, bezMonFD353_66, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_66 : TCert 355 bezMonZ353_66 bezMon353_66 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr bezMon353_66_ok

private def bezMonZ353_67 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_8
private def bezMonFD353_67 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_8))
private theorem map_bezMonZ353_67 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_67 = qExpansion 1 bezMonFD353_67.form := by
  simp only [bezMonZ353_67, bezMonFD353_67, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_67 : TCert 355 bezMonZ353_67 bezMon353_67 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr bezMon353_67_ok

private def bezMonZ353_68 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_9
private def bezMonFD353_68 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_9))
private theorem map_bezMonZ353_68 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_68 = qExpansion 1 bezMonFD353_68.form := by
  simp only [bezMonZ353_68, bezMonFD353_68, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_68 : TCert 355 bezMonZ353_68 bezMon353_68 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr bezMon353_68_ok

private def bezMonZ353_69 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_10
private def bezMonFD353_69 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_10))
private theorem map_bezMonZ353_69 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_69 = qExpansion 1 bezMonFD353_69.form := by
  simp only [bezMonZ353_69, bezMonFD353_69, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_69 : TCert 355 bezMonZ353_69 bezMon353_69 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr bezMon353_69_ok

private def bezMonZ353_70 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_11
private def bezMonFD353_70 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_11))
private theorem map_bezMonZ353_70 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_70 = qExpansion 1 bezMonFD353_70.form := by
  simp only [bezMonZ353_70, bezMonFD353_70, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_70 : TCert 355 bezMonZ353_70 bezMon353_70 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr bezMon353_70_ok

private def bezMonZ353_71 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_12
private def bezMonFD353_71 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_12))
private theorem map_bezMonZ353_71 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_71 = qExpansion 1 bezMonFD353_71.form := by
  simp only [bezMonZ353_71, bezMonFD353_71, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_71 : TCert 355 bezMonZ353_71 bezMon353_71 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr bezMon353_71_ok

private def bezMonZ353_72 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_19
private def bezMonFD353_72 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_19))
private theorem map_bezMonZ353_72 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_72 = qExpansion 1 bezMonFD353_72.form := by
  simp only [bezMonZ353_72, bezMonFD353_72, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_72 : TCert 355 bezMonZ353_72 bezMon353_72 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_72_ok

private def bezMonZ353_73 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_20
private def bezMonFD353_73 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_20))
private theorem map_bezMonZ353_73 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_73 = qExpansion 1 bezMonFD353_73.form := by
  simp only [bezMonZ353_73, bezMonFD353_73, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_73 : TCert 355 bezMonZ353_73 bezMon353_73 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr bezMon353_73_ok

private def bezMonZ353_74 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_21
private def bezMonFD353_74 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_21))
private theorem map_bezMonZ353_74 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_74 = qExpansion 1 bezMonFD353_74.form := by
  simp only [bezMonZ353_74, bezMonFD353_74, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_74 : TCert 355 bezMonZ353_74 bezMon353_74 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr bezMon353_74_ok

private def bezMonZ353_75 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_22
private def bezMonFD353_75 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_22))
private theorem map_bezMonZ353_75 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_75 = qExpansion 1 bezMonFD353_75.form := by
  simp only [bezMonZ353_75, bezMonFD353_75, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_75 : TCert 355 bezMonZ353_75 bezMon353_75 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr bezMon353_75_ok

private def bezMonZ353_76 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_23
private def bezMonFD353_76 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_23))
private theorem map_bezMonZ353_76 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_76 = qExpansion 1 bezMonFD353_76.form := by
  simp only [bezMonZ353_76, bezMonFD353_76, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_76 : TCert 355 bezMonZ353_76 bezMon353_76 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr bezMon353_76_ok

private def bezMonZ353_77 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_24
private def bezMonFD353_77 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_24))
private theorem map_bezMonZ353_77 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_77 = qExpansion 1 bezMonFD353_77.form := by
  simp only [bezMonZ353_77, bezMonFD353_77, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_77 : TCert 355 bezMonZ353_77 bezMon353_77 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr bezMon353_77_ok

private def bezMonZ353_78 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_25
private def bezMonFD353_78 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_25))
private theorem map_bezMonZ353_78 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_78 = qExpansion 1 bezMonFD353_78.form := by
  simp only [bezMonZ353_78, bezMonFD353_78, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_78 : TCert 355 bezMonZ353_78 bezMon353_78 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr bezMon353_78_ok

private def bezMonZ353_79 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_26
private def bezMonFD353_79 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_26))
private theorem map_bezMonZ353_79 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_79 = qExpansion 1 bezMonFD353_79.form := by
  simp only [bezMonZ353_79, bezMonFD353_79, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_79 : TCert 355 bezMonZ353_79 bezMon353_79 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr bezMon353_79_ok

private def bezMonZ353_80 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_27
private def bezMonFD353_80 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_27))
private theorem map_bezMonZ353_80 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_80 = qExpansion 1 bezMonFD353_80.form := by
  simp only [bezMonZ353_80, bezMonFD353_80, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_80 : TCert 355 bezMonZ353_80 bezMon353_80 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr bezMon353_80_ok

private def bezMonZ353_81 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_28
private def bezMonFD353_81 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_28))
private theorem map_bezMonZ353_81 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_81 = qExpansion 1 bezMonFD353_81.form := by
  simp only [bezMonZ353_81, bezMonFD353_81, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_81 : TCert 355 bezMonZ353_81 bezMon353_81 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr bezMon353_81_ok

private def bezMonZ353_82 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_2) * thetaZ g353_29
private def bezMonFD353_82 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_2)).mul (thFD_353_29))
private theorem map_bezMonZ353_82 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_82 = qExpansion 1 bezMonFD353_82.form := by
  simp only [bezMonZ353_82, bezMonFD353_82, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_82 : TCert 355 bezMonZ353_82 bezMon353_82 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr bezMon353_82_ok

private def bezMonZ353_83 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_19
private def bezMonFD353_83 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_3)).mul (thFD_353_19))
private theorem map_bezMonZ353_83 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_83 = qExpansion 1 bezMonFD353_83.form := by
  simp only [bezMonZ353_83, bezMonFD353_83, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_83 : TCert 355 bezMonZ353_83 bezMon353_83 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_83_ok

private def bezMonZ353_84 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_20
private def bezMonFD353_84 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_3)).mul (thFD_353_20))
private theorem map_bezMonZ353_84 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_84 = qExpansion 1 bezMonFD353_84.form := by
  simp only [bezMonZ353_84, bezMonFD353_84, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_84 : TCert 355 bezMonZ353_84 bezMon353_84 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr bezMon353_84_ok

private def bezMonZ353_85 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_21
private def bezMonFD353_85 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_3)).mul (thFD_353_21))
private theorem map_bezMonZ353_85 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_85 = qExpansion 1 bezMonFD353_85.form := by
  simp only [bezMonZ353_85, bezMonFD353_85, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_85 : TCert 355 bezMonZ353_85 bezMon353_85 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr bezMon353_85_ok

private def bezMonZ353_86 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_22
private def bezMonFD353_86 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_3)).mul (thFD_353_22))
private theorem map_bezMonZ353_86 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_86 = qExpansion 1 bezMonFD353_86.form := by
  simp only [bezMonZ353_86, bezMonFD353_86, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_86 : TCert 355 bezMonZ353_86 bezMon353_86 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr bezMon353_86_ok

private def bezMonZ353_87 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_23
private def bezMonFD353_87 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_3)).mul (thFD_353_23))
private theorem map_bezMonZ353_87 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_87 = qExpansion 1 bezMonFD353_87.form := by
  simp only [bezMonZ353_87, bezMonFD353_87, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_87 : TCert 355 bezMonZ353_87 bezMon353_87 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr bezMon353_87_ok

private def bezMonZ353_88 : ℤ⟦X⟧ := ((e4NZ 353) * thetaZ g353_3) * thetaZ g353_24
private def bezMonFD353_88 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4N 353)).mul (thFD_353_3)).mul (thFD_353_24))
private theorem map_bezMonZ353_88 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_88 = qExpansion 1 bezMonFD353_88.form := by
  simp only [bezMonZ353_88, bezMonFD353_88, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4NZ 353]
  rfl
private theorem tcert_bezMon353_88 : TCert 355 bezMonZ353_88 bezMon353_88 :=
  ((((tcert_mono tcert_e4N_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr bezMon353_88_ok

private def bezMonZ353_89 : ℤ⟦X⟧ := (e4Z) * e4Z
private def bezMonFD353_89 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) (((FrickeDualMF.E4 353)).mul ((FrickeDualMF.E4 353)))
private theorem map_bezMonZ353_89 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_89 = qExpansion 1 bezMonFD353_89.form := by
  simp only [bezMonZ353_89, bezMonFD353_89, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_89 : TCert 355 bezMonZ353_89 bezMon353_89 :=
  (((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_e4_353 (by omega))).congr bezMon353_89_ok

private def bezMonZ353_90 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_0
private def bezMonFD353_90 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_0))
private theorem map_bezMonZ353_90 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_90 = qExpansion 1 bezMonFD353_90.form := by
  simp only [bezMonZ353_90, bezMonFD353_90, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_90 : TCert 355 bezMonZ353_90 bezMon353_90 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr bezMon353_90_ok

private def bezMonZ353_91 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_1
private def bezMonFD353_91 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_1))
private theorem map_bezMonZ353_91 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_91 = qExpansion 1 bezMonFD353_91.form := by
  simp only [bezMonZ353_91, bezMonFD353_91, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_91 : TCert 355 bezMonZ353_91 bezMon353_91 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr bezMon353_91_ok

private def bezMonZ353_92 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_2
private def bezMonFD353_92 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_2))
private theorem map_bezMonZ353_92 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_92 = qExpansion 1 bezMonFD353_92.form := by
  simp only [bezMonZ353_92, bezMonFD353_92, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_92 : TCert 355 bezMonZ353_92 bezMon353_92 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr bezMon353_92_ok

private def bezMonZ353_93 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_3
private def bezMonFD353_93 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_3))
private theorem map_bezMonZ353_93 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_93 = qExpansion 1 bezMonFD353_93.form := by
  simp only [bezMonZ353_93, bezMonFD353_93, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_93 : TCert 355 bezMonZ353_93 bezMon353_93 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr bezMon353_93_ok

private def bezMonZ353_94 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_4
private def bezMonFD353_94 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_4))
private theorem map_bezMonZ353_94 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_94 = qExpansion 1 bezMonFD353_94.form := by
  simp only [bezMonZ353_94, bezMonFD353_94, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_94 : TCert 355 bezMonZ353_94 bezMon353_94 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr bezMon353_94_ok

private def bezMonZ353_95 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_5
private def bezMonFD353_95 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_5))
private theorem map_bezMonZ353_95 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_95 = qExpansion 1 bezMonFD353_95.form := by
  simp only [bezMonZ353_95, bezMonFD353_95, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_95 : TCert 355 bezMonZ353_95 bezMon353_95 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr bezMon353_95_ok

private def bezMonZ353_96 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_6
private def bezMonFD353_96 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_6))
private theorem map_bezMonZ353_96 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_96 = qExpansion 1 bezMonFD353_96.form := by
  simp only [bezMonZ353_96, bezMonFD353_96, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_96 : TCert 355 bezMonZ353_96 bezMon353_96 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr bezMon353_96_ok

private def bezMonZ353_97 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_7
private def bezMonFD353_97 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_7))
private theorem map_bezMonZ353_97 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_97 = qExpansion 1 bezMonFD353_97.form := by
  simp only [bezMonZ353_97, bezMonFD353_97, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_97 : TCert 355 bezMonZ353_97 bezMon353_97 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr bezMon353_97_ok

private def bezMonZ353_98 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_8
private def bezMonFD353_98 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_8))
private theorem map_bezMonZ353_98 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_98 = qExpansion 1 bezMonFD353_98.form := by
  simp only [bezMonZ353_98, bezMonFD353_98, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_98 : TCert 355 bezMonZ353_98 bezMon353_98 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr bezMon353_98_ok

private def bezMonZ353_99 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_9
private def bezMonFD353_99 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_9))
private theorem map_bezMonZ353_99 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_99 = qExpansion 1 bezMonFD353_99.form := by
  simp only [bezMonZ353_99, bezMonFD353_99, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_99 : TCert 355 bezMonZ353_99 bezMon353_99 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr bezMon353_99_ok

private def bezMonZ353_100 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_10
private def bezMonFD353_100 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_10))
private theorem map_bezMonZ353_100 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_100 = qExpansion 1 bezMonFD353_100.form := by
  simp only [bezMonZ353_100, bezMonFD353_100, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_100 : TCert 355 bezMonZ353_100 bezMon353_100 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr bezMon353_100_ok

private def bezMonZ353_101 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_11
private def bezMonFD353_101 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_11))
private theorem map_bezMonZ353_101 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_101 = qExpansion 1 bezMonFD353_101.form := by
  simp only [bezMonZ353_101, bezMonFD353_101, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_101 : TCert 355 bezMonZ353_101 bezMon353_101 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr bezMon353_101_ok

private def bezMonZ353_102 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_12
private def bezMonFD353_102 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_12))
private theorem map_bezMonZ353_102 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_102 = qExpansion 1 bezMonFD353_102.form := by
  simp only [bezMonZ353_102, bezMonFD353_102, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_102 : TCert 355 bezMonZ353_102 bezMon353_102 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr bezMon353_102_ok

private def bezMonZ353_103 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_13
private def bezMonFD353_103 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_13))
private theorem map_bezMonZ353_103 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_103 = qExpansion 1 bezMonFD353_103.form := by
  simp only [bezMonZ353_103, bezMonFD353_103, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_103 : TCert 355 bezMonZ353_103 bezMon353_103 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr bezMon353_103_ok

private def bezMonZ353_104 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_14
private def bezMonFD353_104 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_14))
private theorem map_bezMonZ353_104 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_104 = qExpansion 1 bezMonFD353_104.form := by
  simp only [bezMonZ353_104, bezMonFD353_104, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_104 : TCert 355 bezMonZ353_104 bezMon353_104 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr bezMon353_104_ok

private def bezMonZ353_105 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_15
private def bezMonFD353_105 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_15))
private theorem map_bezMonZ353_105 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_105 = qExpansion 1 bezMonFD353_105.form := by
  simp only [bezMonZ353_105, bezMonFD353_105, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_105 : TCert 355 bezMonZ353_105 bezMon353_105 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr bezMon353_105_ok

private def bezMonZ353_106 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_16
private def bezMonFD353_106 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_16))
private theorem map_bezMonZ353_106 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_106 = qExpansion 1 bezMonFD353_106.form := by
  simp only [bezMonZ353_106, bezMonFD353_106, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_106 : TCert 355 bezMonZ353_106 bezMon353_106 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr bezMon353_106_ok

private def bezMonZ353_107 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_17
private def bezMonFD353_107 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_17))
private theorem map_bezMonZ353_107 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_107 = qExpansion 1 bezMonFD353_107.form := by
  simp only [bezMonZ353_107, bezMonFD353_107, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_107 : TCert 355 bezMonZ353_107 bezMon353_107 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr bezMon353_107_ok

private def bezMonZ353_108 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_18
private def bezMonFD353_108 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_18))
private theorem map_bezMonZ353_108 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_108 = qExpansion 1 bezMonFD353_108.form := by
  simp only [bezMonZ353_108, bezMonFD353_108, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_108 : TCert 355 bezMonZ353_108 bezMon353_108 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr bezMon353_108_ok

private def bezMonZ353_109 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_19
private def bezMonFD353_109 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_19))
private theorem map_bezMonZ353_109 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_109 = qExpansion 1 bezMonFD353_109.form := by
  simp only [bezMonZ353_109, bezMonFD353_109, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_109 : TCert 355 bezMonZ353_109 bezMon353_109 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_109_ok

private def bezMonZ353_110 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_20
private def bezMonFD353_110 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_20))
private theorem map_bezMonZ353_110 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_110 = qExpansion 1 bezMonFD353_110.form := by
  simp only [bezMonZ353_110, bezMonFD353_110, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_110 : TCert 355 bezMonZ353_110 bezMon353_110 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr bezMon353_110_ok

private def bezMonZ353_111 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_21
private def bezMonFD353_111 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_21))
private theorem map_bezMonZ353_111 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_111 = qExpansion 1 bezMonFD353_111.form := by
  simp only [bezMonZ353_111, bezMonFD353_111, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_111 : TCert 355 bezMonZ353_111 bezMon353_111 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr bezMon353_111_ok

private def bezMonZ353_112 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_22
private def bezMonFD353_112 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_22))
private theorem map_bezMonZ353_112 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_112 = qExpansion 1 bezMonFD353_112.form := by
  simp only [bezMonZ353_112, bezMonFD353_112, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_112 : TCert 355 bezMonZ353_112 bezMon353_112 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr bezMon353_112_ok

private def bezMonZ353_113 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_23
private def bezMonFD353_113 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_23))
private theorem map_bezMonZ353_113 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_113 = qExpansion 1 bezMonFD353_113.form := by
  simp only [bezMonZ353_113, bezMonFD353_113, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_113 : TCert 355 bezMonZ353_113 bezMon353_113 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr bezMon353_113_ok

private def bezMonZ353_114 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_24
private def bezMonFD353_114 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_24))
private theorem map_bezMonZ353_114 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_114 = qExpansion 1 bezMonFD353_114.form := by
  simp only [bezMonZ353_114, bezMonFD353_114, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_114 : TCert 355 bezMonZ353_114 bezMon353_114 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr bezMon353_114_ok

private def bezMonZ353_115 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_25
private def bezMonFD353_115 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_25))
private theorem map_bezMonZ353_115 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_115 = qExpansion 1 bezMonFD353_115.form := by
  simp only [bezMonZ353_115, bezMonFD353_115, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_115 : TCert 355 bezMonZ353_115 bezMon353_115 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr bezMon353_115_ok

private def bezMonZ353_116 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_26
private def bezMonFD353_116 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_26))
private theorem map_bezMonZ353_116 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_116 = qExpansion 1 bezMonFD353_116.form := by
  simp only [bezMonZ353_116, bezMonFD353_116, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_116 : TCert 355 bezMonZ353_116 bezMon353_116 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr bezMon353_116_ok

private def bezMonZ353_117 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_27
private def bezMonFD353_117 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_27))
private theorem map_bezMonZ353_117 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_117 = qExpansion 1 bezMonFD353_117.form := by
  simp only [bezMonZ353_117, bezMonFD353_117, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_117 : TCert 355 bezMonZ353_117 bezMon353_117 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr bezMon353_117_ok

private def bezMonZ353_118 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_28
private def bezMonFD353_118 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_28))
private theorem map_bezMonZ353_118 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_118 = qExpansion 1 bezMonFD353_118.form := by
  simp only [bezMonZ353_118, bezMonFD353_118, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_118 : TCert 355 bezMonZ353_118 bezMon353_118 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr bezMon353_118_ok

private def bezMonZ353_119 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_0) * thetaZ g353_29
private def bezMonFD353_119 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_0)).mul (thFD_353_29))
private theorem map_bezMonZ353_119 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_119 = qExpansion 1 bezMonFD353_119.form := by
  simp only [bezMonZ353_119, bezMonFD353_119, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_119 : TCert 355 bezMonZ353_119 bezMon353_119 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr bezMon353_119_ok

private def bezMonZ353_120 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_1
private def bezMonFD353_120 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_1))
private theorem map_bezMonZ353_120 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_120 = qExpansion 1 bezMonFD353_120.form := by
  simp only [bezMonZ353_120, bezMonFD353_120, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_120 : TCert 355 bezMonZ353_120 bezMon353_120 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr bezMon353_120_ok

private def bezMonZ353_121 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_2
private def bezMonFD353_121 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_2))
private theorem map_bezMonZ353_121 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_121 = qExpansion 1 bezMonFD353_121.form := by
  simp only [bezMonZ353_121, bezMonFD353_121, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_121 : TCert 355 bezMonZ353_121 bezMon353_121 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr bezMon353_121_ok

private def bezMonZ353_122 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_3
private def bezMonFD353_122 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_3))
private theorem map_bezMonZ353_122 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_122 = qExpansion 1 bezMonFD353_122.form := by
  simp only [bezMonZ353_122, bezMonFD353_122, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_122 : TCert 355 bezMonZ353_122 bezMon353_122 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr bezMon353_122_ok

private def bezMonZ353_123 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_4
private def bezMonFD353_123 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_4))
private theorem map_bezMonZ353_123 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_123 = qExpansion 1 bezMonFD353_123.form := by
  simp only [bezMonZ353_123, bezMonFD353_123, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_123 : TCert 355 bezMonZ353_123 bezMon353_123 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr bezMon353_123_ok

private def bezMonZ353_124 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_5
private def bezMonFD353_124 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_5))
private theorem map_bezMonZ353_124 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_124 = qExpansion 1 bezMonFD353_124.form := by
  simp only [bezMonZ353_124, bezMonFD353_124, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_124 : TCert 355 bezMonZ353_124 bezMon353_124 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr bezMon353_124_ok

private def bezMonZ353_125 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_6
private def bezMonFD353_125 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_6))
private theorem map_bezMonZ353_125 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_125 = qExpansion 1 bezMonFD353_125.form := by
  simp only [bezMonZ353_125, bezMonFD353_125, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_125 : TCert 355 bezMonZ353_125 bezMon353_125 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr bezMon353_125_ok

private def bezMonZ353_126 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_7
private def bezMonFD353_126 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_7))
private theorem map_bezMonZ353_126 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_126 = qExpansion 1 bezMonFD353_126.form := by
  simp only [bezMonZ353_126, bezMonFD353_126, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_126 : TCert 355 bezMonZ353_126 bezMon353_126 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr bezMon353_126_ok

private def bezMonZ353_127 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_8
private def bezMonFD353_127 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_8))
private theorem map_bezMonZ353_127 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_127 = qExpansion 1 bezMonFD353_127.form := by
  simp only [bezMonZ353_127, bezMonFD353_127, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_127 : TCert 355 bezMonZ353_127 bezMon353_127 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr bezMon353_127_ok

private def bezMonZ353_128 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_9
private def bezMonFD353_128 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_9))
private theorem map_bezMonZ353_128 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_128 = qExpansion 1 bezMonFD353_128.form := by
  simp only [bezMonZ353_128, bezMonFD353_128, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_128 : TCert 355 bezMonZ353_128 bezMon353_128 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr bezMon353_128_ok

private def bezMonZ353_129 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_10
private def bezMonFD353_129 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_10))
private theorem map_bezMonZ353_129 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_129 = qExpansion 1 bezMonFD353_129.form := by
  simp only [bezMonZ353_129, bezMonFD353_129, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_129 : TCert 355 bezMonZ353_129 bezMon353_129 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr bezMon353_129_ok

private def bezMonZ353_130 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_11
private def bezMonFD353_130 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_11))
private theorem map_bezMonZ353_130 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_130 = qExpansion 1 bezMonFD353_130.form := by
  simp only [bezMonZ353_130, bezMonFD353_130, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_130 : TCert 355 bezMonZ353_130 bezMon353_130 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr bezMon353_130_ok

private def bezMonZ353_131 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_12
private def bezMonFD353_131 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_12))
private theorem map_bezMonZ353_131 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_131 = qExpansion 1 bezMonFD353_131.form := by
  simp only [bezMonZ353_131, bezMonFD353_131, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_131 : TCert 355 bezMonZ353_131 bezMon353_131 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr bezMon353_131_ok

private def bezMonZ353_132 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_13
private def bezMonFD353_132 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_13))
private theorem map_bezMonZ353_132 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_132 = qExpansion 1 bezMonFD353_132.form := by
  simp only [bezMonZ353_132, bezMonFD353_132, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_132 : TCert 355 bezMonZ353_132 bezMon353_132 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr bezMon353_132_ok

private def bezMonZ353_133 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_14
private def bezMonFD353_133 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_14))
private theorem map_bezMonZ353_133 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_133 = qExpansion 1 bezMonFD353_133.form := by
  simp only [bezMonZ353_133, bezMonFD353_133, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_133 : TCert 355 bezMonZ353_133 bezMon353_133 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr bezMon353_133_ok

private def bezMonZ353_134 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_15
private def bezMonFD353_134 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_15))
private theorem map_bezMonZ353_134 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_134 = qExpansion 1 bezMonFD353_134.form := by
  simp only [bezMonZ353_134, bezMonFD353_134, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_134 : TCert 355 bezMonZ353_134 bezMon353_134 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr bezMon353_134_ok

private def bezMonZ353_135 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_16
private def bezMonFD353_135 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_16))
private theorem map_bezMonZ353_135 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_135 = qExpansion 1 bezMonFD353_135.form := by
  simp only [bezMonZ353_135, bezMonFD353_135, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_135 : TCert 355 bezMonZ353_135 bezMon353_135 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr bezMon353_135_ok

private def bezMonZ353_136 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_17
private def bezMonFD353_136 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_17))
private theorem map_bezMonZ353_136 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_136 = qExpansion 1 bezMonFD353_136.form := by
  simp only [bezMonZ353_136, bezMonFD353_136, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_136 : TCert 355 bezMonZ353_136 bezMon353_136 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr bezMon353_136_ok

private def bezMonZ353_137 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_18
private def bezMonFD353_137 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_18))
private theorem map_bezMonZ353_137 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_137 = qExpansion 1 bezMonFD353_137.form := by
  simp only [bezMonZ353_137, bezMonFD353_137, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_137 : TCert 355 bezMonZ353_137 bezMon353_137 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr bezMon353_137_ok

private def bezMonZ353_138 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_19
private def bezMonFD353_138 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_19))
private theorem map_bezMonZ353_138 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_138 = qExpansion 1 bezMonFD353_138.form := by
  simp only [bezMonZ353_138, bezMonFD353_138, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_138 : TCert 355 bezMonZ353_138 bezMon353_138 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_138_ok

private def bezMonZ353_139 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_20
private def bezMonFD353_139 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_20))
private theorem map_bezMonZ353_139 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_139 = qExpansion 1 bezMonFD353_139.form := by
  simp only [bezMonZ353_139, bezMonFD353_139, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_139 : TCert 355 bezMonZ353_139 bezMon353_139 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr bezMon353_139_ok

private def bezMonZ353_140 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_21
private def bezMonFD353_140 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_21))
private theorem map_bezMonZ353_140 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_140 = qExpansion 1 bezMonFD353_140.form := by
  simp only [bezMonZ353_140, bezMonFD353_140, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_140 : TCert 355 bezMonZ353_140 bezMon353_140 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr bezMon353_140_ok

private def bezMonZ353_141 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_22
private def bezMonFD353_141 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_22))
private theorem map_bezMonZ353_141 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_141 = qExpansion 1 bezMonFD353_141.form := by
  simp only [bezMonZ353_141, bezMonFD353_141, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_141 : TCert 355 bezMonZ353_141 bezMon353_141 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr bezMon353_141_ok

private def bezMonZ353_142 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_23
private def bezMonFD353_142 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_23))
private theorem map_bezMonZ353_142 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_142 = qExpansion 1 bezMonFD353_142.form := by
  simp only [bezMonZ353_142, bezMonFD353_142, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_142 : TCert 355 bezMonZ353_142 bezMon353_142 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr bezMon353_142_ok

private def bezMonZ353_143 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_24
private def bezMonFD353_143 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_24))
private theorem map_bezMonZ353_143 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_143 = qExpansion 1 bezMonFD353_143.form := by
  simp only [bezMonZ353_143, bezMonFD353_143, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_143 : TCert 355 bezMonZ353_143 bezMon353_143 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr bezMon353_143_ok

private def bezMonZ353_144 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_25
private def bezMonFD353_144 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_25))
private theorem map_bezMonZ353_144 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_144 = qExpansion 1 bezMonFD353_144.form := by
  simp only [bezMonZ353_144, bezMonFD353_144, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_144 : TCert 355 bezMonZ353_144 bezMon353_144 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr bezMon353_144_ok

private def bezMonZ353_145 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_26
private def bezMonFD353_145 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_26))
private theorem map_bezMonZ353_145 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_145 = qExpansion 1 bezMonFD353_145.form := by
  simp only [bezMonZ353_145, bezMonFD353_145, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_145 : TCert 355 bezMonZ353_145 bezMon353_145 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr bezMon353_145_ok

private def bezMonZ353_146 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_27
private def bezMonFD353_146 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_27))
private theorem map_bezMonZ353_146 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_146 = qExpansion 1 bezMonFD353_146.form := by
  simp only [bezMonZ353_146, bezMonFD353_146, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_146 : TCert 355 bezMonZ353_146 bezMon353_146 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr bezMon353_146_ok

private def bezMonZ353_147 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_28
private def bezMonFD353_147 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_28))
private theorem map_bezMonZ353_147 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_147 = qExpansion 1 bezMonFD353_147.form := by
  simp only [bezMonZ353_147, bezMonFD353_147, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_147 : TCert 355 bezMonZ353_147 bezMon353_147 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr bezMon353_147_ok

private def bezMonZ353_148 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_1) * thetaZ g353_29
private def bezMonFD353_148 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_1)).mul (thFD_353_29))
private theorem map_bezMonZ353_148 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_148 = qExpansion 1 bezMonFD353_148.form := by
  simp only [bezMonZ353_148, bezMonFD353_148, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_148 : TCert 355 bezMonZ353_148 bezMon353_148 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr bezMon353_148_ok

private def bezMonZ353_149 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_2
private def bezMonFD353_149 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_2))
private theorem map_bezMonZ353_149 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_149 = qExpansion 1 bezMonFD353_149.form := by
  simp only [bezMonZ353_149, bezMonFD353_149, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_149 : TCert 355 bezMonZ353_149 bezMon353_149 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr bezMon353_149_ok

private def bezMonZ353_150 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_3
private def bezMonFD353_150 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_3))
private theorem map_bezMonZ353_150 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_150 = qExpansion 1 bezMonFD353_150.form := by
  simp only [bezMonZ353_150, bezMonFD353_150, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_150 : TCert 355 bezMonZ353_150 bezMon353_150 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr bezMon353_150_ok

private def bezMonZ353_151 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_4
private def bezMonFD353_151 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_4))
private theorem map_bezMonZ353_151 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_151 = qExpansion 1 bezMonFD353_151.form := by
  simp only [bezMonZ353_151, bezMonFD353_151, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_151 : TCert 355 bezMonZ353_151 bezMon353_151 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr bezMon353_151_ok

private def bezMonZ353_152 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_5
private def bezMonFD353_152 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_5))
private theorem map_bezMonZ353_152 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_152 = qExpansion 1 bezMonFD353_152.form := by
  simp only [bezMonZ353_152, bezMonFD353_152, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_152 : TCert 355 bezMonZ353_152 bezMon353_152 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr bezMon353_152_ok

private def bezMonZ353_153 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_6
private def bezMonFD353_153 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_6))
private theorem map_bezMonZ353_153 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_153 = qExpansion 1 bezMonFD353_153.form := by
  simp only [bezMonZ353_153, bezMonFD353_153, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_153 : TCert 355 bezMonZ353_153 bezMon353_153 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr bezMon353_153_ok

private def bezMonZ353_154 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_7
private def bezMonFD353_154 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_7))
private theorem map_bezMonZ353_154 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_154 = qExpansion 1 bezMonFD353_154.form := by
  simp only [bezMonZ353_154, bezMonFD353_154, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_154 : TCert 355 bezMonZ353_154 bezMon353_154 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr bezMon353_154_ok

private def bezMonZ353_155 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_8
private def bezMonFD353_155 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_8))
private theorem map_bezMonZ353_155 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_155 = qExpansion 1 bezMonFD353_155.form := by
  simp only [bezMonZ353_155, bezMonFD353_155, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_155 : TCert 355 bezMonZ353_155 bezMon353_155 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr bezMon353_155_ok

private def bezMonZ353_156 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_9
private def bezMonFD353_156 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_9))
private theorem map_bezMonZ353_156 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_156 = qExpansion 1 bezMonFD353_156.form := by
  simp only [bezMonZ353_156, bezMonFD353_156, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_156 : TCert 355 bezMonZ353_156 bezMon353_156 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr bezMon353_156_ok

private def bezMonZ353_157 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_10
private def bezMonFD353_157 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_10))
private theorem map_bezMonZ353_157 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_157 = qExpansion 1 bezMonFD353_157.form := by
  simp only [bezMonZ353_157, bezMonFD353_157, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_157 : TCert 355 bezMonZ353_157 bezMon353_157 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr bezMon353_157_ok

private def bezMonZ353_158 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_11
private def bezMonFD353_158 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_11))
private theorem map_bezMonZ353_158 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_158 = qExpansion 1 bezMonFD353_158.form := by
  simp only [bezMonZ353_158, bezMonFD353_158, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_158 : TCert 355 bezMonZ353_158 bezMon353_158 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr bezMon353_158_ok

private def bezMonZ353_159 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_12
private def bezMonFD353_159 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_12))
private theorem map_bezMonZ353_159 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_159 = qExpansion 1 bezMonFD353_159.form := by
  simp only [bezMonZ353_159, bezMonFD353_159, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_159 : TCert 355 bezMonZ353_159 bezMon353_159 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr bezMon353_159_ok

private def bezMonZ353_160 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_19
private def bezMonFD353_160 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_19))
private theorem map_bezMonZ353_160 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_160 = qExpansion 1 bezMonFD353_160.form := by
  simp only [bezMonZ353_160, bezMonFD353_160, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_160 : TCert 355 bezMonZ353_160 bezMon353_160 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_160_ok

private def bezMonZ353_161 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_20
private def bezMonFD353_161 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_20))
private theorem map_bezMonZ353_161 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_161 = qExpansion 1 bezMonFD353_161.form := by
  simp only [bezMonZ353_161, bezMonFD353_161, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_161 : TCert 355 bezMonZ353_161 bezMon353_161 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr bezMon353_161_ok

private def bezMonZ353_162 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_21
private def bezMonFD353_162 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_21))
private theorem map_bezMonZ353_162 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_162 = qExpansion 1 bezMonFD353_162.form := by
  simp only [bezMonZ353_162, bezMonFD353_162, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_162 : TCert 355 bezMonZ353_162 bezMon353_162 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr bezMon353_162_ok

private def bezMonZ353_163 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_22
private def bezMonFD353_163 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_22))
private theorem map_bezMonZ353_163 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_163 = qExpansion 1 bezMonFD353_163.form := by
  simp only [bezMonZ353_163, bezMonFD353_163, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_163 : TCert 355 bezMonZ353_163 bezMon353_163 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr bezMon353_163_ok

private def bezMonZ353_164 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_23
private def bezMonFD353_164 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_23))
private theorem map_bezMonZ353_164 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_164 = qExpansion 1 bezMonFD353_164.form := by
  simp only [bezMonZ353_164, bezMonFD353_164, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_164 : TCert 355 bezMonZ353_164 bezMon353_164 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr bezMon353_164_ok

private def bezMonZ353_165 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_24
private def bezMonFD353_165 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_24))
private theorem map_bezMonZ353_165 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_165 = qExpansion 1 bezMonFD353_165.form := by
  simp only [bezMonZ353_165, bezMonFD353_165, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_165 : TCert 355 bezMonZ353_165 bezMon353_165 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr bezMon353_165_ok

private def bezMonZ353_166 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_25
private def bezMonFD353_166 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_25))
private theorem map_bezMonZ353_166 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_166 = qExpansion 1 bezMonFD353_166.form := by
  simp only [bezMonZ353_166, bezMonFD353_166, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_166 : TCert 355 bezMonZ353_166 bezMon353_166 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr bezMon353_166_ok

private def bezMonZ353_167 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_26
private def bezMonFD353_167 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_26))
private theorem map_bezMonZ353_167 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_167 = qExpansion 1 bezMonFD353_167.form := by
  simp only [bezMonZ353_167, bezMonFD353_167, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_167 : TCert 355 bezMonZ353_167 bezMon353_167 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr bezMon353_167_ok

private def bezMonZ353_168 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_27
private def bezMonFD353_168 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_27))
private theorem map_bezMonZ353_168 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_168 = qExpansion 1 bezMonFD353_168.form := by
  simp only [bezMonZ353_168, bezMonFD353_168, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_168 : TCert 355 bezMonZ353_168 bezMon353_168 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr bezMon353_168_ok

private def bezMonZ353_169 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_28
private def bezMonFD353_169 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_28))
private theorem map_bezMonZ353_169 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_169 = qExpansion 1 bezMonFD353_169.form := by
  simp only [bezMonZ353_169, bezMonFD353_169, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_169 : TCert 355 bezMonZ353_169 bezMon353_169 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr bezMon353_169_ok

private def bezMonZ353_170 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_2) * thetaZ g353_29
private def bezMonFD353_170 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_2)).mul (thFD_353_29))
private theorem map_bezMonZ353_170 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_170 = qExpansion 1 bezMonFD353_170.form := by
  simp only [bezMonZ353_170, bezMonFD353_170, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_170 : TCert 355 bezMonZ353_170 bezMon353_170 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr bezMon353_170_ok

private def bezMonZ353_171 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_19
private def bezMonFD353_171 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_3)).mul (thFD_353_19))
private theorem map_bezMonZ353_171 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_171 = qExpansion 1 bezMonFD353_171.form := by
  simp only [bezMonZ353_171, bezMonFD353_171, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_171 : TCert 355 bezMonZ353_171 bezMon353_171 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_171_ok

private def bezMonZ353_172 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_20
private def bezMonFD353_172 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_3)).mul (thFD_353_20))
private theorem map_bezMonZ353_172 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_172 = qExpansion 1 bezMonFD353_172.form := by
  simp only [bezMonZ353_172, bezMonFD353_172, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_172 : TCert 355 bezMonZ353_172 bezMon353_172 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr bezMon353_172_ok

private def bezMonZ353_173 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_21
private def bezMonFD353_173 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_3)).mul (thFD_353_21))
private theorem map_bezMonZ353_173 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_173 = qExpansion 1 bezMonFD353_173.form := by
  simp only [bezMonZ353_173, bezMonFD353_173, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_173 : TCert 355 bezMonZ353_173 bezMon353_173 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr bezMon353_173_ok

private def bezMonZ353_174 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_22
private def bezMonFD353_174 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_3)).mul (thFD_353_22))
private theorem map_bezMonZ353_174 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_174 = qExpansion 1 bezMonFD353_174.form := by
  simp only [bezMonZ353_174, bezMonFD353_174, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_174 : TCert 355 bezMonZ353_174 bezMon353_174 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr bezMon353_174_ok

private def bezMonZ353_175 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_23
private def bezMonFD353_175 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_3)).mul (thFD_353_23))
private theorem map_bezMonZ353_175 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_175 = qExpansion 1 bezMonFD353_175.form := by
  simp only [bezMonZ353_175, bezMonFD353_175, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_175 : TCert 355 bezMonZ353_175 bezMon353_175 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr bezMon353_175_ok

private def bezMonZ353_176 : ℤ⟦X⟧ := ((e4Z) * thetaZ g353_3) * thetaZ g353_24
private def bezMonFD353_176 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((FrickeDualMF.E4 353)).mul (thFD_353_3)).mul (thFD_353_24))
private theorem map_bezMonZ353_176 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_176 = qExpansion 1 bezMonFD353_176.form := by
  simp only [bezMonZ353_176, bezMonFD353_176, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_e4Z 353]
  rfl
private theorem tcert_bezMon353_176 : TCert 355 bezMonZ353_176 bezMon353_176 :=
  ((((tcert_mono tcert_e4_353 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr bezMon353_176_ok

private def bezMonZ353_177 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0
private def bezMonFD353_177 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_0))
private theorem map_bezMonZ353_177 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_177 = qExpansion 1 bezMonFD353_177.form := by
  simp only [bezMonZ353_177, bezMonFD353_177, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_177 : TCert 355 bezMonZ353_177 bezMon353_177 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr bezMon353_177_ok

private def bezMonZ353_178 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_1
private def bezMonFD353_178 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_1))
private theorem map_bezMonZ353_178 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_178 = qExpansion 1 bezMonFD353_178.form := by
  simp only [bezMonZ353_178, bezMonFD353_178, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_178 : TCert 355 bezMonZ353_178 bezMon353_178 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr bezMon353_178_ok

private def bezMonZ353_179 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_2
private def bezMonFD353_179 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_2))
private theorem map_bezMonZ353_179 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_179 = qExpansion 1 bezMonFD353_179.form := by
  simp only [bezMonZ353_179, bezMonFD353_179, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_179 : TCert 355 bezMonZ353_179 bezMon353_179 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr bezMon353_179_ok

private def bezMonZ353_180 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_3
private def bezMonFD353_180 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_3))
private theorem map_bezMonZ353_180 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_180 = qExpansion 1 bezMonFD353_180.form := by
  simp only [bezMonZ353_180, bezMonFD353_180, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_180 : TCert 355 bezMonZ353_180 bezMon353_180 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr bezMon353_180_ok

private def bezMonZ353_181 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_4
private def bezMonFD353_181 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_4))
private theorem map_bezMonZ353_181 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_181 = qExpansion 1 bezMonFD353_181.form := by
  simp only [bezMonZ353_181, bezMonFD353_181, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_181 : TCert 355 bezMonZ353_181 bezMon353_181 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr bezMon353_181_ok

private def bezMonZ353_182 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_5
private def bezMonFD353_182 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_5))
private theorem map_bezMonZ353_182 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_182 = qExpansion 1 bezMonFD353_182.form := by
  simp only [bezMonZ353_182, bezMonFD353_182, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_182 : TCert 355 bezMonZ353_182 bezMon353_182 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr bezMon353_182_ok

private def bezMonZ353_183 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_6
private def bezMonFD353_183 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_6))
private theorem map_bezMonZ353_183 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_183 = qExpansion 1 bezMonFD353_183.form := by
  simp only [bezMonZ353_183, bezMonFD353_183, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_183 : TCert 355 bezMonZ353_183 bezMon353_183 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr bezMon353_183_ok

private def bezMonZ353_184 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_7
private def bezMonFD353_184 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_7))
private theorem map_bezMonZ353_184 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_184 = qExpansion 1 bezMonFD353_184.form := by
  simp only [bezMonZ353_184, bezMonFD353_184, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_184 : TCert 355 bezMonZ353_184 bezMon353_184 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr bezMon353_184_ok

private def bezMonZ353_185 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_8
private def bezMonFD353_185 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_8))
private theorem map_bezMonZ353_185 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_185 = qExpansion 1 bezMonFD353_185.form := by
  simp only [bezMonZ353_185, bezMonFD353_185, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_185 : TCert 355 bezMonZ353_185 bezMon353_185 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr bezMon353_185_ok

private def bezMonZ353_186 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_9
private def bezMonFD353_186 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_9))
private theorem map_bezMonZ353_186 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_186 = qExpansion 1 bezMonFD353_186.form := by
  simp only [bezMonZ353_186, bezMonFD353_186, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_186 : TCert 355 bezMonZ353_186 bezMon353_186 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr bezMon353_186_ok

private def bezMonZ353_187 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_10
private def bezMonFD353_187 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_10))
private theorem map_bezMonZ353_187 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_187 = qExpansion 1 bezMonFD353_187.form := by
  simp only [bezMonZ353_187, bezMonFD353_187, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_187 : TCert 355 bezMonZ353_187 bezMon353_187 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr bezMon353_187_ok

private def bezMonZ353_188 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_11
private def bezMonFD353_188 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_11))
private theorem map_bezMonZ353_188 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_188 = qExpansion 1 bezMonFD353_188.form := by
  simp only [bezMonZ353_188, bezMonFD353_188, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_188 : TCert 355 bezMonZ353_188 bezMon353_188 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr bezMon353_188_ok

private def bezMonZ353_189 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_12
private def bezMonFD353_189 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_12))
private theorem map_bezMonZ353_189 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_189 = qExpansion 1 bezMonFD353_189.form := by
  simp only [bezMonZ353_189, bezMonFD353_189, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_189 : TCert 355 bezMonZ353_189 bezMon353_189 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr bezMon353_189_ok

private def bezMonZ353_190 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_13
private def bezMonFD353_190 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_13))
private theorem map_bezMonZ353_190 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_190 = qExpansion 1 bezMonFD353_190.form := by
  simp only [bezMonZ353_190, bezMonFD353_190, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_190 : TCert 355 bezMonZ353_190 bezMon353_190 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr bezMon353_190_ok

private def bezMonZ353_191 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_14
private def bezMonFD353_191 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_14))
private theorem map_bezMonZ353_191 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_191 = qExpansion 1 bezMonFD353_191.form := by
  simp only [bezMonZ353_191, bezMonFD353_191, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_191 : TCert 355 bezMonZ353_191 bezMon353_191 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr bezMon353_191_ok

private def bezMonZ353_192 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_15
private def bezMonFD353_192 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_15))
private theorem map_bezMonZ353_192 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_192 = qExpansion 1 bezMonFD353_192.form := by
  simp only [bezMonZ353_192, bezMonFD353_192, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_192 : TCert 355 bezMonZ353_192 bezMon353_192 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr bezMon353_192_ok

private def bezMonZ353_193 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_16
private def bezMonFD353_193 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_16))
private theorem map_bezMonZ353_193 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_193 = qExpansion 1 bezMonFD353_193.form := by
  simp only [bezMonZ353_193, bezMonFD353_193, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_193 : TCert 355 bezMonZ353_193 bezMon353_193 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr bezMon353_193_ok

private def bezMonZ353_194 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_17
private def bezMonFD353_194 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_17))
private theorem map_bezMonZ353_194 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_194 = qExpansion 1 bezMonFD353_194.form := by
  simp only [bezMonZ353_194, bezMonFD353_194, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_194 : TCert 355 bezMonZ353_194 bezMon353_194 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr bezMon353_194_ok

private def bezMonZ353_195 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_18
private def bezMonFD353_195 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_18))
private theorem map_bezMonZ353_195 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_195 = qExpansion 1 bezMonFD353_195.form := by
  simp only [bezMonZ353_195, bezMonFD353_195, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_195 : TCert 355 bezMonZ353_195 bezMon353_195 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr bezMon353_195_ok

private def bezMonZ353_196 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_19
private def bezMonFD353_196 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_19))
private theorem map_bezMonZ353_196 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_196 = qExpansion 1 bezMonFD353_196.form := by
  simp only [bezMonZ353_196, bezMonFD353_196, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_196 : TCert 355 bezMonZ353_196 bezMon353_196 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_196_ok

private def bezMonZ353_197 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_20
private def bezMonFD353_197 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_20))
private theorem map_bezMonZ353_197 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_197 = qExpansion 1 bezMonFD353_197.form := by
  simp only [bezMonZ353_197, bezMonFD353_197, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_197 : TCert 355 bezMonZ353_197 bezMon353_197 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr bezMon353_197_ok

private def bezMonZ353_198 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_21
private def bezMonFD353_198 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_21))
private theorem map_bezMonZ353_198 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_198 = qExpansion 1 bezMonFD353_198.form := by
  simp only [bezMonZ353_198, bezMonFD353_198, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_198 : TCert 355 bezMonZ353_198 bezMon353_198 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr bezMon353_198_ok

private def bezMonZ353_199 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_22
private def bezMonFD353_199 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_22))
private theorem map_bezMonZ353_199 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_199 = qExpansion 1 bezMonFD353_199.form := by
  simp only [bezMonZ353_199, bezMonFD353_199, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_199 : TCert 355 bezMonZ353_199 bezMon353_199 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr bezMon353_199_ok

private def bezMonZ353_200 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_23
private def bezMonFD353_200 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_23))
private theorem map_bezMonZ353_200 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_200 = qExpansion 1 bezMonFD353_200.form := by
  simp only [bezMonZ353_200, bezMonFD353_200, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_200 : TCert 355 bezMonZ353_200 bezMon353_200 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr bezMon353_200_ok

private def bezMonZ353_201 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_24
private def bezMonFD353_201 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_24))
private theorem map_bezMonZ353_201 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_201 = qExpansion 1 bezMonFD353_201.form := by
  simp only [bezMonZ353_201, bezMonFD353_201, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_201 : TCert 355 bezMonZ353_201 bezMon353_201 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr bezMon353_201_ok

private def bezMonZ353_202 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_25
private def bezMonFD353_202 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_25))
private theorem map_bezMonZ353_202 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_202 = qExpansion 1 bezMonFD353_202.form := by
  simp only [bezMonZ353_202, bezMonFD353_202, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_202 : TCert 355 bezMonZ353_202 bezMon353_202 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr bezMon353_202_ok

private def bezMonZ353_203 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_26
private def bezMonFD353_203 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_26))
private theorem map_bezMonZ353_203 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_203 = qExpansion 1 bezMonFD353_203.form := by
  simp only [bezMonZ353_203, bezMonFD353_203, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_203 : TCert 355 bezMonZ353_203 bezMon353_203 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr bezMon353_203_ok

private def bezMonZ353_204 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_27
private def bezMonFD353_204 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_27))
private theorem map_bezMonZ353_204 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_204 = qExpansion 1 bezMonFD353_204.form := by
  simp only [bezMonZ353_204, bezMonFD353_204, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_204 : TCert 355 bezMonZ353_204 bezMon353_204 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr bezMon353_204_ok

private def bezMonZ353_205 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_28
private def bezMonFD353_205 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_28))
private theorem map_bezMonZ353_205 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_205 = qExpansion 1 bezMonFD353_205.form := by
  simp only [bezMonZ353_205, bezMonFD353_205, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_205 : TCert 355 bezMonZ353_205 bezMon353_205 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr bezMon353_205_ok

private def bezMonZ353_206 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_29
private def bezMonFD353_206 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_0)).mul (thFD_353_29))
private theorem map_bezMonZ353_206 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_206 = qExpansion 1 bezMonFD353_206.form := by
  simp only [bezMonZ353_206, bezMonFD353_206, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_206 : TCert 355 bezMonZ353_206 bezMon353_206 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr bezMon353_206_ok

private def bezMonZ353_207 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_19
private def bezMonFD353_207 : FrickeDualMF 353 8 := FrickeDualMF.mcast (by norm_num) ((((thFD_353_0).mul (thFD_353_0)).mul (thFD_353_1)).mul (thFD_353_19))
private theorem map_bezMonZ353_207 : PowerSeries.map (Int.castRingHom ℂ) bezMonZ353_207 = qExpansion 1 bezMonFD353_207.form := by
  simp only [bezMonZ353_207, bezMonFD353_207, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_bezMon353_207 : TCert 355 bezMonZ353_207 bezMon353_207 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr bezMon353_207_ok

private lemma map_C_rat (n : ℤ) : PowerSeries.map (Int.castRingHom ℂ) (C n) = C ((n : ℚ) : ℂ) := by
  rw [PowerSeries.map_C]; simp

private def U353_rawZ_ch0 : ℤ⟦X⟧ := C cU353_0 * bezMonZ353_0 + (C cU353_1 * bezMonZ353_1 + (C cU353_2 * bezMonZ353_2 + (C cU353_3 * bezMonZ353_3 + (C cU353_4 * bezMonZ353_4 + (C cU353_5 * bezMonZ353_5 + (C cU353_6 * bezMonZ353_6 + (C cU353_7 * bezMonZ353_7 + (C cU353_8 * bezMonZ353_8 + (C cU353_9 * bezMonZ353_9 + (C cU353_10 * bezMonZ353_10 + (C cU353_11 * bezMonZ353_11 + (C cU353_12 * bezMonZ353_12 + (C cU353_13 * bezMonZ353_13 + (C cU353_14 * bezMonZ353_14 + (C cU353_15 * bezMonZ353_15 + (C cU353_16 * bezMonZ353_16 + (C cU353_17 * bezMonZ353_17 + (C cU353_18 * bezMonZ353_18 + (C cU353_19 * bezMonZ353_19 + (C cU353_20 * bezMonZ353_20 + (C cU353_21 * bezMonZ353_21 + (C cU353_22 * bezMonZ353_22 + (C cU353_23 * bezMonZ353_23 + (C cU353_24 * bezMonZ353_24 + (0)))))))))))))))))))))))))
private def U353_rawFD_ch0 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cU353_0 : ℚ) bezMonFD353_0).add ((FrickeDualMF.smul (cU353_1 : ℚ) bezMonFD353_1).add (FrickeDualMF.smul (cU353_2 : ℚ) bezMonFD353_2))).add ((FrickeDualMF.smul (cU353_3 : ℚ) bezMonFD353_3).add ((FrickeDualMF.smul (cU353_4 : ℚ) bezMonFD353_4).add (FrickeDualMF.smul (cU353_5 : ℚ) bezMonFD353_5)))).add (((FrickeDualMF.smul (cU353_6 : ℚ) bezMonFD353_6).add ((FrickeDualMF.smul (cU353_7 : ℚ) bezMonFD353_7).add (FrickeDualMF.smul (cU353_8 : ℚ) bezMonFD353_8))).add ((FrickeDualMF.smul (cU353_9 : ℚ) bezMonFD353_9).add ((FrickeDualMF.smul (cU353_10 : ℚ) bezMonFD353_10).add (FrickeDualMF.smul (cU353_11 : ℚ) bezMonFD353_11))))).add ((((FrickeDualMF.smul (cU353_12 : ℚ) bezMonFD353_12).add ((FrickeDualMF.smul (cU353_13 : ℚ) bezMonFD353_13).add (FrickeDualMF.smul (cU353_14 : ℚ) bezMonFD353_14))).add ((FrickeDualMF.smul (cU353_15 : ℚ) bezMonFD353_15).add ((FrickeDualMF.smul (cU353_16 : ℚ) bezMonFD353_16).add (FrickeDualMF.smul (cU353_17 : ℚ) bezMonFD353_17)))).add (((FrickeDualMF.smul (cU353_18 : ℚ) bezMonFD353_18).add ((FrickeDualMF.smul (cU353_19 : ℚ) bezMonFD353_19).add (FrickeDualMF.smul (cU353_20 : ℚ) bezMonFD353_20))).add (((FrickeDualMF.smul (cU353_21 : ℚ) bezMonFD353_21).add (FrickeDualMF.smul (cU353_22 : ℚ) bezMonFD353_22)).add ((FrickeDualMF.smul (cU353_23 : ℚ) bezMonFD353_23).add (FrickeDualMF.smul (cU353_24 : ℚ) bezMonFD353_24)))))
private theorem map_U353_rawZ_ch0 : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ_ch0 = qExpansion 1 U353_rawFD_ch0.form := by
  simp only [U353_rawZ_ch0, U353_rawFD_ch0, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_0, map_bezMonZ353_1, map_bezMonZ353_2, map_bezMonZ353_3, map_bezMonZ353_4, map_bezMonZ353_5, map_bezMonZ353_6, map_bezMonZ353_7, map_bezMonZ353_8, map_bezMonZ353_9, map_bezMonZ353_10, map_bezMonZ353_11, map_bezMonZ353_12, map_bezMonZ353_13, map_bezMonZ353_14, map_bezMonZ353_15, map_bezMonZ353_16, map_bezMonZ353_17, map_bezMonZ353_18, map_bezMonZ353_19, map_bezMonZ353_20, map_bezMonZ353_21, map_bezMonZ353_22, map_bezMonZ353_23, map_bezMonZ353_24]
  abel
private theorem tcert_U353_rawZ_ch0 : TCert 355 U353_rawZ_ch0 U353_ch0_tab := TCert.addScale cU353_0 tcert_bezMon353_0 (TCert.addScale cU353_1 tcert_bezMon353_1 (TCert.addScale cU353_2 tcert_bezMon353_2 (TCert.addScale cU353_3 tcert_bezMon353_3 (TCert.addScale cU353_4 tcert_bezMon353_4 (TCert.addScale cU353_5 tcert_bezMon353_5 (TCert.addScale cU353_6 tcert_bezMon353_6 (TCert.addScale cU353_7 tcert_bezMon353_7 (TCert.addScale cU353_8 tcert_bezMon353_8 (TCert.addScale cU353_9 tcert_bezMon353_9 (TCert.addScale cU353_10 tcert_bezMon353_10 (TCert.addScale cU353_11 tcert_bezMon353_11 (TCert.addScale cU353_12 tcert_bezMon353_12 (TCert.addScale cU353_13 tcert_bezMon353_13 (TCert.addScale cU353_14 tcert_bezMon353_14 (TCert.addScale cU353_15 tcert_bezMon353_15 (TCert.addScale cU353_16 tcert_bezMon353_16 (TCert.addScale cU353_17 tcert_bezMon353_17 (TCert.addScale cU353_18 tcert_bezMon353_18 (TCert.addScale cU353_19 tcert_bezMon353_19 (TCert.addScale cU353_20 tcert_bezMon353_20 (TCert.addScale cU353_21 tcert_bezMon353_21 (TCert.addScale cU353_22 tcert_bezMon353_22 (TCert.addScale cU353_23 tcert_bezMon353_23 (TCert.addScale cU353_24 tcert_bezMon353_24 (TCert.zero 355)))))))))))))))))))))))))

private def U353_rawZ_ch1 : ℤ⟦X⟧ := C cU353_25 * bezMonZ353_25 + (C cU353_26 * bezMonZ353_26 + (C cU353_27 * bezMonZ353_27 + (C cU353_28 * bezMonZ353_28 + (C cU353_29 * bezMonZ353_29 + (C cU353_30 * bezMonZ353_30 + (C cU353_31 * bezMonZ353_31 + (C cU353_32 * bezMonZ353_32 + (C cU353_33 * bezMonZ353_33 + (C cU353_34 * bezMonZ353_34 + (C cU353_35 * bezMonZ353_35 + (C cU353_36 * bezMonZ353_36 + (C cU353_37 * bezMonZ353_37 + (C cU353_38 * bezMonZ353_38 + (C cU353_39 * bezMonZ353_39 + (C cU353_40 * bezMonZ353_40 + (C cU353_41 * bezMonZ353_41 + (C cU353_42 * bezMonZ353_42 + (C cU353_43 * bezMonZ353_43 + (C cU353_44 * bezMonZ353_44 + (C cU353_45 * bezMonZ353_45 + (C cU353_46 * bezMonZ353_46 + (C cU353_47 * bezMonZ353_47 + (C cU353_48 * bezMonZ353_48 + (C cU353_49 * bezMonZ353_49 + (0)))))))))))))))))))))))))
private def U353_rawFD_ch1 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cU353_25 : ℚ) bezMonFD353_25).add ((FrickeDualMF.smul (cU353_26 : ℚ) bezMonFD353_26).add (FrickeDualMF.smul (cU353_27 : ℚ) bezMonFD353_27))).add ((FrickeDualMF.smul (cU353_28 : ℚ) bezMonFD353_28).add ((FrickeDualMF.smul (cU353_29 : ℚ) bezMonFD353_29).add (FrickeDualMF.smul (cU353_30 : ℚ) bezMonFD353_30)))).add (((FrickeDualMF.smul (cU353_31 : ℚ) bezMonFD353_31).add ((FrickeDualMF.smul (cU353_32 : ℚ) bezMonFD353_32).add (FrickeDualMF.smul (cU353_33 : ℚ) bezMonFD353_33))).add ((FrickeDualMF.smul (cU353_34 : ℚ) bezMonFD353_34).add ((FrickeDualMF.smul (cU353_35 : ℚ) bezMonFD353_35).add (FrickeDualMF.smul (cU353_36 : ℚ) bezMonFD353_36))))).add ((((FrickeDualMF.smul (cU353_37 : ℚ) bezMonFD353_37).add ((FrickeDualMF.smul (cU353_38 : ℚ) bezMonFD353_38).add (FrickeDualMF.smul (cU353_39 : ℚ) bezMonFD353_39))).add ((FrickeDualMF.smul (cU353_40 : ℚ) bezMonFD353_40).add ((FrickeDualMF.smul (cU353_41 : ℚ) bezMonFD353_41).add (FrickeDualMF.smul (cU353_42 : ℚ) bezMonFD353_42)))).add (((FrickeDualMF.smul (cU353_43 : ℚ) bezMonFD353_43).add ((FrickeDualMF.smul (cU353_44 : ℚ) bezMonFD353_44).add (FrickeDualMF.smul (cU353_45 : ℚ) bezMonFD353_45))).add (((FrickeDualMF.smul (cU353_46 : ℚ) bezMonFD353_46).add (FrickeDualMF.smul (cU353_47 : ℚ) bezMonFD353_47)).add ((FrickeDualMF.smul (cU353_48 : ℚ) bezMonFD353_48).add (FrickeDualMF.smul (cU353_49 : ℚ) bezMonFD353_49)))))
private theorem map_U353_rawZ_ch1 : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ_ch1 = qExpansion 1 U353_rawFD_ch1.form := by
  simp only [U353_rawZ_ch1, U353_rawFD_ch1, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_25, map_bezMonZ353_26, map_bezMonZ353_27, map_bezMonZ353_28, map_bezMonZ353_29, map_bezMonZ353_30, map_bezMonZ353_31, map_bezMonZ353_32, map_bezMonZ353_33, map_bezMonZ353_34, map_bezMonZ353_35, map_bezMonZ353_36, map_bezMonZ353_37, map_bezMonZ353_38, map_bezMonZ353_39, map_bezMonZ353_40, map_bezMonZ353_41, map_bezMonZ353_42, map_bezMonZ353_43, map_bezMonZ353_44, map_bezMonZ353_45, map_bezMonZ353_46, map_bezMonZ353_47, map_bezMonZ353_48, map_bezMonZ353_49]
  abel
private theorem tcert_U353_rawZ_ch1 : TCert 355 U353_rawZ_ch1 U353_ch1_tab := TCert.addScale cU353_25 tcert_bezMon353_25 (TCert.addScale cU353_26 tcert_bezMon353_26 (TCert.addScale cU353_27 tcert_bezMon353_27 (TCert.addScale cU353_28 tcert_bezMon353_28 (TCert.addScale cU353_29 tcert_bezMon353_29 (TCert.addScale cU353_30 tcert_bezMon353_30 (TCert.addScale cU353_31 tcert_bezMon353_31 (TCert.addScale cU353_32 tcert_bezMon353_32 (TCert.addScale cU353_33 tcert_bezMon353_33 (TCert.addScale cU353_34 tcert_bezMon353_34 (TCert.addScale cU353_35 tcert_bezMon353_35 (TCert.addScale cU353_36 tcert_bezMon353_36 (TCert.addScale cU353_37 tcert_bezMon353_37 (TCert.addScale cU353_38 tcert_bezMon353_38 (TCert.addScale cU353_39 tcert_bezMon353_39 (TCert.addScale cU353_40 tcert_bezMon353_40 (TCert.addScale cU353_41 tcert_bezMon353_41 (TCert.addScale cU353_42 tcert_bezMon353_42 (TCert.addScale cU353_43 tcert_bezMon353_43 (TCert.addScale cU353_44 tcert_bezMon353_44 (TCert.addScale cU353_45 tcert_bezMon353_45 (TCert.addScale cU353_46 tcert_bezMon353_46 (TCert.addScale cU353_47 tcert_bezMon353_47 (TCert.addScale cU353_48 tcert_bezMon353_48 (TCert.addScale cU353_49 tcert_bezMon353_49 (TCert.zero 355)))))))))))))))))))))))))

private def U353_rawZ_ch2 : ℤ⟦X⟧ := C cU353_50 * bezMonZ353_50 + (C cU353_51 * bezMonZ353_51 + (C cU353_52 * bezMonZ353_52 + (C cU353_53 * bezMonZ353_53 + (C cU353_54 * bezMonZ353_54 + (C cU353_55 * bezMonZ353_55 + (C cU353_56 * bezMonZ353_56 + (C cU353_57 * bezMonZ353_57 + (C cU353_58 * bezMonZ353_58 + (C cU353_59 * bezMonZ353_59 + (C cU353_60 * bezMonZ353_60 + (C cU353_61 * bezMonZ353_61 + (C cU353_62 * bezMonZ353_62 + (C cU353_63 * bezMonZ353_63 + (C cU353_64 * bezMonZ353_64 + (C cU353_65 * bezMonZ353_65 + (C cU353_66 * bezMonZ353_66 + (C cU353_67 * bezMonZ353_67 + (C cU353_68 * bezMonZ353_68 + (C cU353_69 * bezMonZ353_69 + (C cU353_70 * bezMonZ353_70 + (C cU353_71 * bezMonZ353_71 + (C cU353_72 * bezMonZ353_72 + (C cU353_73 * bezMonZ353_73 + (C cU353_74 * bezMonZ353_74 + (0)))))))))))))))))))))))))
private def U353_rawFD_ch2 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cU353_50 : ℚ) bezMonFD353_50).add ((FrickeDualMF.smul (cU353_51 : ℚ) bezMonFD353_51).add (FrickeDualMF.smul (cU353_52 : ℚ) bezMonFD353_52))).add ((FrickeDualMF.smul (cU353_53 : ℚ) bezMonFD353_53).add ((FrickeDualMF.smul (cU353_54 : ℚ) bezMonFD353_54).add (FrickeDualMF.smul (cU353_55 : ℚ) bezMonFD353_55)))).add (((FrickeDualMF.smul (cU353_56 : ℚ) bezMonFD353_56).add ((FrickeDualMF.smul (cU353_57 : ℚ) bezMonFD353_57).add (FrickeDualMF.smul (cU353_58 : ℚ) bezMonFD353_58))).add ((FrickeDualMF.smul (cU353_59 : ℚ) bezMonFD353_59).add ((FrickeDualMF.smul (cU353_60 : ℚ) bezMonFD353_60).add (FrickeDualMF.smul (cU353_61 : ℚ) bezMonFD353_61))))).add ((((FrickeDualMF.smul (cU353_62 : ℚ) bezMonFD353_62).add ((FrickeDualMF.smul (cU353_63 : ℚ) bezMonFD353_63).add (FrickeDualMF.smul (cU353_64 : ℚ) bezMonFD353_64))).add ((FrickeDualMF.smul (cU353_65 : ℚ) bezMonFD353_65).add ((FrickeDualMF.smul (cU353_66 : ℚ) bezMonFD353_66).add (FrickeDualMF.smul (cU353_67 : ℚ) bezMonFD353_67)))).add (((FrickeDualMF.smul (cU353_68 : ℚ) bezMonFD353_68).add ((FrickeDualMF.smul (cU353_69 : ℚ) bezMonFD353_69).add (FrickeDualMF.smul (cU353_70 : ℚ) bezMonFD353_70))).add (((FrickeDualMF.smul (cU353_71 : ℚ) bezMonFD353_71).add (FrickeDualMF.smul (cU353_72 : ℚ) bezMonFD353_72)).add ((FrickeDualMF.smul (cU353_73 : ℚ) bezMonFD353_73).add (FrickeDualMF.smul (cU353_74 : ℚ) bezMonFD353_74)))))
private theorem map_U353_rawZ_ch2 : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ_ch2 = qExpansion 1 U353_rawFD_ch2.form := by
  simp only [U353_rawZ_ch2, U353_rawFD_ch2, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_50, map_bezMonZ353_51, map_bezMonZ353_52, map_bezMonZ353_53, map_bezMonZ353_54, map_bezMonZ353_55, map_bezMonZ353_56, map_bezMonZ353_57, map_bezMonZ353_58, map_bezMonZ353_59, map_bezMonZ353_60, map_bezMonZ353_61, map_bezMonZ353_62, map_bezMonZ353_63, map_bezMonZ353_64, map_bezMonZ353_65, map_bezMonZ353_66, map_bezMonZ353_67, map_bezMonZ353_68, map_bezMonZ353_69, map_bezMonZ353_70, map_bezMonZ353_71, map_bezMonZ353_72, map_bezMonZ353_73, map_bezMonZ353_74]
  abel
private theorem tcert_U353_rawZ_ch2 : TCert 355 U353_rawZ_ch2 U353_ch2_tab := TCert.addScale cU353_50 tcert_bezMon353_50 (TCert.addScale cU353_51 tcert_bezMon353_51 (TCert.addScale cU353_52 tcert_bezMon353_52 (TCert.addScale cU353_53 tcert_bezMon353_53 (TCert.addScale cU353_54 tcert_bezMon353_54 (TCert.addScale cU353_55 tcert_bezMon353_55 (TCert.addScale cU353_56 tcert_bezMon353_56 (TCert.addScale cU353_57 tcert_bezMon353_57 (TCert.addScale cU353_58 tcert_bezMon353_58 (TCert.addScale cU353_59 tcert_bezMon353_59 (TCert.addScale cU353_60 tcert_bezMon353_60 (TCert.addScale cU353_61 tcert_bezMon353_61 (TCert.addScale cU353_62 tcert_bezMon353_62 (TCert.addScale cU353_63 tcert_bezMon353_63 (TCert.addScale cU353_64 tcert_bezMon353_64 (TCert.addScale cU353_65 tcert_bezMon353_65 (TCert.addScale cU353_66 tcert_bezMon353_66 (TCert.addScale cU353_67 tcert_bezMon353_67 (TCert.addScale cU353_68 tcert_bezMon353_68 (TCert.addScale cU353_69 tcert_bezMon353_69 (TCert.addScale cU353_70 tcert_bezMon353_70 (TCert.addScale cU353_71 tcert_bezMon353_71 (TCert.addScale cU353_72 tcert_bezMon353_72 (TCert.addScale cU353_73 tcert_bezMon353_73 (TCert.addScale cU353_74 tcert_bezMon353_74 (TCert.zero 355)))))))))))))))))))))))))

private def U353_rawZ_ch3 : ℤ⟦X⟧ := C cU353_75 * bezMonZ353_75 + (C cU353_76 * bezMonZ353_76 + (C cU353_77 * bezMonZ353_77 + (C cU353_78 * bezMonZ353_78 + (C cU353_79 * bezMonZ353_79 + (C cU353_80 * bezMonZ353_80 + (C cU353_81 * bezMonZ353_81 + (C cU353_82 * bezMonZ353_82 + (C cU353_83 * bezMonZ353_83 + (C cU353_84 * bezMonZ353_84 + (C cU353_85 * bezMonZ353_85 + (C cU353_86 * bezMonZ353_86 + (C cU353_87 * bezMonZ353_87 + (C cU353_88 * bezMonZ353_88 + (C cU353_89 * bezMonZ353_89 + (C cU353_90 * bezMonZ353_90 + (C cU353_91 * bezMonZ353_91 + (C cU353_92 * bezMonZ353_92 + (C cU353_93 * bezMonZ353_93 + (C cU353_94 * bezMonZ353_94 + (C cU353_95 * bezMonZ353_95 + (C cU353_96 * bezMonZ353_96 + (C cU353_97 * bezMonZ353_97 + (C cU353_98 * bezMonZ353_98 + (C cU353_99 * bezMonZ353_99 + (0)))))))))))))))))))))))))
private def U353_rawFD_ch3 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cU353_75 : ℚ) bezMonFD353_75).add ((FrickeDualMF.smul (cU353_76 : ℚ) bezMonFD353_76).add (FrickeDualMF.smul (cU353_77 : ℚ) bezMonFD353_77))).add ((FrickeDualMF.smul (cU353_78 : ℚ) bezMonFD353_78).add ((FrickeDualMF.smul (cU353_79 : ℚ) bezMonFD353_79).add (FrickeDualMF.smul (cU353_80 : ℚ) bezMonFD353_80)))).add (((FrickeDualMF.smul (cU353_81 : ℚ) bezMonFD353_81).add ((FrickeDualMF.smul (cU353_82 : ℚ) bezMonFD353_82).add (FrickeDualMF.smul (cU353_83 : ℚ) bezMonFD353_83))).add ((FrickeDualMF.smul (cU353_84 : ℚ) bezMonFD353_84).add ((FrickeDualMF.smul (cU353_85 : ℚ) bezMonFD353_85).add (FrickeDualMF.smul (cU353_86 : ℚ) bezMonFD353_86))))).add ((((FrickeDualMF.smul (cU353_87 : ℚ) bezMonFD353_87).add ((FrickeDualMF.smul (cU353_88 : ℚ) bezMonFD353_88).add (FrickeDualMF.smul (cU353_89 : ℚ) bezMonFD353_89))).add ((FrickeDualMF.smul (cU353_90 : ℚ) bezMonFD353_90).add ((FrickeDualMF.smul (cU353_91 : ℚ) bezMonFD353_91).add (FrickeDualMF.smul (cU353_92 : ℚ) bezMonFD353_92)))).add (((FrickeDualMF.smul (cU353_93 : ℚ) bezMonFD353_93).add ((FrickeDualMF.smul (cU353_94 : ℚ) bezMonFD353_94).add (FrickeDualMF.smul (cU353_95 : ℚ) bezMonFD353_95))).add (((FrickeDualMF.smul (cU353_96 : ℚ) bezMonFD353_96).add (FrickeDualMF.smul (cU353_97 : ℚ) bezMonFD353_97)).add ((FrickeDualMF.smul (cU353_98 : ℚ) bezMonFD353_98).add (FrickeDualMF.smul (cU353_99 : ℚ) bezMonFD353_99)))))
private theorem map_U353_rawZ_ch3 : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ_ch3 = qExpansion 1 U353_rawFD_ch3.form := by
  simp only [U353_rawZ_ch3, U353_rawFD_ch3, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_75, map_bezMonZ353_76, map_bezMonZ353_77, map_bezMonZ353_78, map_bezMonZ353_79, map_bezMonZ353_80, map_bezMonZ353_81, map_bezMonZ353_82, map_bezMonZ353_83, map_bezMonZ353_84, map_bezMonZ353_85, map_bezMonZ353_86, map_bezMonZ353_87, map_bezMonZ353_88, map_bezMonZ353_89, map_bezMonZ353_90, map_bezMonZ353_91, map_bezMonZ353_92, map_bezMonZ353_93, map_bezMonZ353_94, map_bezMonZ353_95, map_bezMonZ353_96, map_bezMonZ353_97, map_bezMonZ353_98, map_bezMonZ353_99]
  abel
private theorem tcert_U353_rawZ_ch3 : TCert 355 U353_rawZ_ch3 U353_ch3_tab := TCert.addScale cU353_75 tcert_bezMon353_75 (TCert.addScale cU353_76 tcert_bezMon353_76 (TCert.addScale cU353_77 tcert_bezMon353_77 (TCert.addScale cU353_78 tcert_bezMon353_78 (TCert.addScale cU353_79 tcert_bezMon353_79 (TCert.addScale cU353_80 tcert_bezMon353_80 (TCert.addScale cU353_81 tcert_bezMon353_81 (TCert.addScale cU353_82 tcert_bezMon353_82 (TCert.addScale cU353_83 tcert_bezMon353_83 (TCert.addScale cU353_84 tcert_bezMon353_84 (TCert.addScale cU353_85 tcert_bezMon353_85 (TCert.addScale cU353_86 tcert_bezMon353_86 (TCert.addScale cU353_87 tcert_bezMon353_87 (TCert.addScale cU353_88 tcert_bezMon353_88 (TCert.addScale cU353_89 tcert_bezMon353_89 (TCert.addScale cU353_90 tcert_bezMon353_90 (TCert.addScale cU353_91 tcert_bezMon353_91 (TCert.addScale cU353_92 tcert_bezMon353_92 (TCert.addScale cU353_93 tcert_bezMon353_93 (TCert.addScale cU353_94 tcert_bezMon353_94 (TCert.addScale cU353_95 tcert_bezMon353_95 (TCert.addScale cU353_96 tcert_bezMon353_96 (TCert.addScale cU353_97 tcert_bezMon353_97 (TCert.addScale cU353_98 tcert_bezMon353_98 (TCert.addScale cU353_99 tcert_bezMon353_99 (TCert.zero 355)))))))))))))))))))))))))

private def U353_rawZ_ch4 : ℤ⟦X⟧ := C cU353_100 * bezMonZ353_100 + (C cU353_101 * bezMonZ353_101 + (C cU353_102 * bezMonZ353_102 + (C cU353_103 * bezMonZ353_103 + (C cU353_104 * bezMonZ353_104 + (C cU353_105 * bezMonZ353_105 + (C cU353_106 * bezMonZ353_106 + (C cU353_107 * bezMonZ353_107 + (C cU353_108 * bezMonZ353_108 + (C cU353_109 * bezMonZ353_109 + (C cU353_110 * bezMonZ353_110 + (C cU353_111 * bezMonZ353_111 + (C cU353_112 * bezMonZ353_112 + (C cU353_113 * bezMonZ353_113 + (C cU353_114 * bezMonZ353_114 + (C cU353_115 * bezMonZ353_115 + (C cU353_116 * bezMonZ353_116 + (C cU353_117 * bezMonZ353_117 + (C cU353_118 * bezMonZ353_118 + (C cU353_119 * bezMonZ353_119 + (C cU353_120 * bezMonZ353_120 + (C cU353_121 * bezMonZ353_121 + (C cU353_122 * bezMonZ353_122 + (C cU353_123 * bezMonZ353_123 + (C cU353_124 * bezMonZ353_124 + (0)))))))))))))))))))))))))
private def U353_rawFD_ch4 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cU353_100 : ℚ) bezMonFD353_100).add ((FrickeDualMF.smul (cU353_101 : ℚ) bezMonFD353_101).add (FrickeDualMF.smul (cU353_102 : ℚ) bezMonFD353_102))).add ((FrickeDualMF.smul (cU353_103 : ℚ) bezMonFD353_103).add ((FrickeDualMF.smul (cU353_104 : ℚ) bezMonFD353_104).add (FrickeDualMF.smul (cU353_105 : ℚ) bezMonFD353_105)))).add (((FrickeDualMF.smul (cU353_106 : ℚ) bezMonFD353_106).add ((FrickeDualMF.smul (cU353_107 : ℚ) bezMonFD353_107).add (FrickeDualMF.smul (cU353_108 : ℚ) bezMonFD353_108))).add ((FrickeDualMF.smul (cU353_109 : ℚ) bezMonFD353_109).add ((FrickeDualMF.smul (cU353_110 : ℚ) bezMonFD353_110).add (FrickeDualMF.smul (cU353_111 : ℚ) bezMonFD353_111))))).add ((((FrickeDualMF.smul (cU353_112 : ℚ) bezMonFD353_112).add ((FrickeDualMF.smul (cU353_113 : ℚ) bezMonFD353_113).add (FrickeDualMF.smul (cU353_114 : ℚ) bezMonFD353_114))).add ((FrickeDualMF.smul (cU353_115 : ℚ) bezMonFD353_115).add ((FrickeDualMF.smul (cU353_116 : ℚ) bezMonFD353_116).add (FrickeDualMF.smul (cU353_117 : ℚ) bezMonFD353_117)))).add (((FrickeDualMF.smul (cU353_118 : ℚ) bezMonFD353_118).add ((FrickeDualMF.smul (cU353_119 : ℚ) bezMonFD353_119).add (FrickeDualMF.smul (cU353_120 : ℚ) bezMonFD353_120))).add (((FrickeDualMF.smul (cU353_121 : ℚ) bezMonFD353_121).add (FrickeDualMF.smul (cU353_122 : ℚ) bezMonFD353_122)).add ((FrickeDualMF.smul (cU353_123 : ℚ) bezMonFD353_123).add (FrickeDualMF.smul (cU353_124 : ℚ) bezMonFD353_124)))))
private theorem map_U353_rawZ_ch4 : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ_ch4 = qExpansion 1 U353_rawFD_ch4.form := by
  simp only [U353_rawZ_ch4, U353_rawFD_ch4, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_100, map_bezMonZ353_101, map_bezMonZ353_102, map_bezMonZ353_103, map_bezMonZ353_104, map_bezMonZ353_105, map_bezMonZ353_106, map_bezMonZ353_107, map_bezMonZ353_108, map_bezMonZ353_109, map_bezMonZ353_110, map_bezMonZ353_111, map_bezMonZ353_112, map_bezMonZ353_113, map_bezMonZ353_114, map_bezMonZ353_115, map_bezMonZ353_116, map_bezMonZ353_117, map_bezMonZ353_118, map_bezMonZ353_119, map_bezMonZ353_120, map_bezMonZ353_121, map_bezMonZ353_122, map_bezMonZ353_123, map_bezMonZ353_124]
  abel
private theorem tcert_U353_rawZ_ch4 : TCert 355 U353_rawZ_ch4 U353_ch4_tab := TCert.addScale cU353_100 tcert_bezMon353_100 (TCert.addScale cU353_101 tcert_bezMon353_101 (TCert.addScale cU353_102 tcert_bezMon353_102 (TCert.addScale cU353_103 tcert_bezMon353_103 (TCert.addScale cU353_104 tcert_bezMon353_104 (TCert.addScale cU353_105 tcert_bezMon353_105 (TCert.addScale cU353_106 tcert_bezMon353_106 (TCert.addScale cU353_107 tcert_bezMon353_107 (TCert.addScale cU353_108 tcert_bezMon353_108 (TCert.addScale cU353_109 tcert_bezMon353_109 (TCert.addScale cU353_110 tcert_bezMon353_110 (TCert.addScale cU353_111 tcert_bezMon353_111 (TCert.addScale cU353_112 tcert_bezMon353_112 (TCert.addScale cU353_113 tcert_bezMon353_113 (TCert.addScale cU353_114 tcert_bezMon353_114 (TCert.addScale cU353_115 tcert_bezMon353_115 (TCert.addScale cU353_116 tcert_bezMon353_116 (TCert.addScale cU353_117 tcert_bezMon353_117 (TCert.addScale cU353_118 tcert_bezMon353_118 (TCert.addScale cU353_119 tcert_bezMon353_119 (TCert.addScale cU353_120 tcert_bezMon353_120 (TCert.addScale cU353_121 tcert_bezMon353_121 (TCert.addScale cU353_122 tcert_bezMon353_122 (TCert.addScale cU353_123 tcert_bezMon353_123 (TCert.addScale cU353_124 tcert_bezMon353_124 (TCert.zero 355)))))))))))))))))))))))))

private def U353_rawZ_ch5 : ℤ⟦X⟧ := C cU353_125 * bezMonZ353_125 + (C cU353_126 * bezMonZ353_126 + (C cU353_127 * bezMonZ353_127 + (C cU353_128 * bezMonZ353_128 + (C cU353_129 * bezMonZ353_129 + (C cU353_130 * bezMonZ353_130 + (C cU353_131 * bezMonZ353_131 + (C cU353_132 * bezMonZ353_132 + (C cU353_133 * bezMonZ353_133 + (C cU353_134 * bezMonZ353_134 + (C cU353_135 * bezMonZ353_135 + (C cU353_136 * bezMonZ353_136 + (C cU353_137 * bezMonZ353_137 + (C cU353_138 * bezMonZ353_138 + (C cU353_139 * bezMonZ353_139 + (C cU353_140 * bezMonZ353_140 + (C cU353_141 * bezMonZ353_141 + (C cU353_142 * bezMonZ353_142 + (C cU353_143 * bezMonZ353_143 + (C cU353_144 * bezMonZ353_144 + (C cU353_145 * bezMonZ353_145 + (C cU353_146 * bezMonZ353_146 + (C cU353_147 * bezMonZ353_147 + (C cU353_148 * bezMonZ353_148 + (C cU353_149 * bezMonZ353_149 + (0)))))))))))))))))))))))))
private def U353_rawFD_ch5 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cU353_125 : ℚ) bezMonFD353_125).add ((FrickeDualMF.smul (cU353_126 : ℚ) bezMonFD353_126).add (FrickeDualMF.smul (cU353_127 : ℚ) bezMonFD353_127))).add ((FrickeDualMF.smul (cU353_128 : ℚ) bezMonFD353_128).add ((FrickeDualMF.smul (cU353_129 : ℚ) bezMonFD353_129).add (FrickeDualMF.smul (cU353_130 : ℚ) bezMonFD353_130)))).add (((FrickeDualMF.smul (cU353_131 : ℚ) bezMonFD353_131).add ((FrickeDualMF.smul (cU353_132 : ℚ) bezMonFD353_132).add (FrickeDualMF.smul (cU353_133 : ℚ) bezMonFD353_133))).add ((FrickeDualMF.smul (cU353_134 : ℚ) bezMonFD353_134).add ((FrickeDualMF.smul (cU353_135 : ℚ) bezMonFD353_135).add (FrickeDualMF.smul (cU353_136 : ℚ) bezMonFD353_136))))).add ((((FrickeDualMF.smul (cU353_137 : ℚ) bezMonFD353_137).add ((FrickeDualMF.smul (cU353_138 : ℚ) bezMonFD353_138).add (FrickeDualMF.smul (cU353_139 : ℚ) bezMonFD353_139))).add ((FrickeDualMF.smul (cU353_140 : ℚ) bezMonFD353_140).add ((FrickeDualMF.smul (cU353_141 : ℚ) bezMonFD353_141).add (FrickeDualMF.smul (cU353_142 : ℚ) bezMonFD353_142)))).add (((FrickeDualMF.smul (cU353_143 : ℚ) bezMonFD353_143).add ((FrickeDualMF.smul (cU353_144 : ℚ) bezMonFD353_144).add (FrickeDualMF.smul (cU353_145 : ℚ) bezMonFD353_145))).add (((FrickeDualMF.smul (cU353_146 : ℚ) bezMonFD353_146).add (FrickeDualMF.smul (cU353_147 : ℚ) bezMonFD353_147)).add ((FrickeDualMF.smul (cU353_148 : ℚ) bezMonFD353_148).add (FrickeDualMF.smul (cU353_149 : ℚ) bezMonFD353_149)))))
private theorem map_U353_rawZ_ch5 : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ_ch5 = qExpansion 1 U353_rawFD_ch5.form := by
  simp only [U353_rawZ_ch5, U353_rawFD_ch5, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_125, map_bezMonZ353_126, map_bezMonZ353_127, map_bezMonZ353_128, map_bezMonZ353_129, map_bezMonZ353_130, map_bezMonZ353_131, map_bezMonZ353_132, map_bezMonZ353_133, map_bezMonZ353_134, map_bezMonZ353_135, map_bezMonZ353_136, map_bezMonZ353_137, map_bezMonZ353_138, map_bezMonZ353_139, map_bezMonZ353_140, map_bezMonZ353_141, map_bezMonZ353_142, map_bezMonZ353_143, map_bezMonZ353_144, map_bezMonZ353_145, map_bezMonZ353_146, map_bezMonZ353_147, map_bezMonZ353_148, map_bezMonZ353_149]
  abel
private theorem tcert_U353_rawZ_ch5 : TCert 355 U353_rawZ_ch5 U353_ch5_tab := TCert.addScale cU353_125 tcert_bezMon353_125 (TCert.addScale cU353_126 tcert_bezMon353_126 (TCert.addScale cU353_127 tcert_bezMon353_127 (TCert.addScale cU353_128 tcert_bezMon353_128 (TCert.addScale cU353_129 tcert_bezMon353_129 (TCert.addScale cU353_130 tcert_bezMon353_130 (TCert.addScale cU353_131 tcert_bezMon353_131 (TCert.addScale cU353_132 tcert_bezMon353_132 (TCert.addScale cU353_133 tcert_bezMon353_133 (TCert.addScale cU353_134 tcert_bezMon353_134 (TCert.addScale cU353_135 tcert_bezMon353_135 (TCert.addScale cU353_136 tcert_bezMon353_136 (TCert.addScale cU353_137 tcert_bezMon353_137 (TCert.addScale cU353_138 tcert_bezMon353_138 (TCert.addScale cU353_139 tcert_bezMon353_139 (TCert.addScale cU353_140 tcert_bezMon353_140 (TCert.addScale cU353_141 tcert_bezMon353_141 (TCert.addScale cU353_142 tcert_bezMon353_142 (TCert.addScale cU353_143 tcert_bezMon353_143 (TCert.addScale cU353_144 tcert_bezMon353_144 (TCert.addScale cU353_145 tcert_bezMon353_145 (TCert.addScale cU353_146 tcert_bezMon353_146 (TCert.addScale cU353_147 tcert_bezMon353_147 (TCert.addScale cU353_148 tcert_bezMon353_148 (TCert.addScale cU353_149 tcert_bezMon353_149 (TCert.zero 355)))))))))))))))))))))))))

private def U353_rawZ_ch6 : ℤ⟦X⟧ := C cU353_150 * bezMonZ353_150 + (C cU353_151 * bezMonZ353_151 + (C cU353_152 * bezMonZ353_152 + (C cU353_153 * bezMonZ353_153 + (C cU353_154 * bezMonZ353_154 + (C cU353_155 * bezMonZ353_155 + (C cU353_156 * bezMonZ353_156 + (C cU353_157 * bezMonZ353_157 + (C cU353_158 * bezMonZ353_158 + (C cU353_159 * bezMonZ353_159 + (C cU353_160 * bezMonZ353_160 + (C cU353_161 * bezMonZ353_161 + (C cU353_162 * bezMonZ353_162 + (C cU353_163 * bezMonZ353_163 + (C cU353_164 * bezMonZ353_164 + (C cU353_165 * bezMonZ353_165 + (C cU353_166 * bezMonZ353_166 + (C cU353_167 * bezMonZ353_167 + (C cU353_168 * bezMonZ353_168 + (C cU353_169 * bezMonZ353_169 + (C cU353_170 * bezMonZ353_170 + (C cU353_171 * bezMonZ353_171 + (C cU353_172 * bezMonZ353_172 + (C cU353_173 * bezMonZ353_173 + (C cU353_174 * bezMonZ353_174 + (0)))))))))))))))))))))))))
private def U353_rawFD_ch6 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cU353_150 : ℚ) bezMonFD353_150).add ((FrickeDualMF.smul (cU353_151 : ℚ) bezMonFD353_151).add (FrickeDualMF.smul (cU353_152 : ℚ) bezMonFD353_152))).add ((FrickeDualMF.smul (cU353_153 : ℚ) bezMonFD353_153).add ((FrickeDualMF.smul (cU353_154 : ℚ) bezMonFD353_154).add (FrickeDualMF.smul (cU353_155 : ℚ) bezMonFD353_155)))).add (((FrickeDualMF.smul (cU353_156 : ℚ) bezMonFD353_156).add ((FrickeDualMF.smul (cU353_157 : ℚ) bezMonFD353_157).add (FrickeDualMF.smul (cU353_158 : ℚ) bezMonFD353_158))).add ((FrickeDualMF.smul (cU353_159 : ℚ) bezMonFD353_159).add ((FrickeDualMF.smul (cU353_160 : ℚ) bezMonFD353_160).add (FrickeDualMF.smul (cU353_161 : ℚ) bezMonFD353_161))))).add ((((FrickeDualMF.smul (cU353_162 : ℚ) bezMonFD353_162).add ((FrickeDualMF.smul (cU353_163 : ℚ) bezMonFD353_163).add (FrickeDualMF.smul (cU353_164 : ℚ) bezMonFD353_164))).add ((FrickeDualMF.smul (cU353_165 : ℚ) bezMonFD353_165).add ((FrickeDualMF.smul (cU353_166 : ℚ) bezMonFD353_166).add (FrickeDualMF.smul (cU353_167 : ℚ) bezMonFD353_167)))).add (((FrickeDualMF.smul (cU353_168 : ℚ) bezMonFD353_168).add ((FrickeDualMF.smul (cU353_169 : ℚ) bezMonFD353_169).add (FrickeDualMF.smul (cU353_170 : ℚ) bezMonFD353_170))).add (((FrickeDualMF.smul (cU353_171 : ℚ) bezMonFD353_171).add (FrickeDualMF.smul (cU353_172 : ℚ) bezMonFD353_172)).add ((FrickeDualMF.smul (cU353_173 : ℚ) bezMonFD353_173).add (FrickeDualMF.smul (cU353_174 : ℚ) bezMonFD353_174)))))
private theorem map_U353_rawZ_ch6 : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ_ch6 = qExpansion 1 U353_rawFD_ch6.form := by
  simp only [U353_rawZ_ch6, U353_rawFD_ch6, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_150, map_bezMonZ353_151, map_bezMonZ353_152, map_bezMonZ353_153, map_bezMonZ353_154, map_bezMonZ353_155, map_bezMonZ353_156, map_bezMonZ353_157, map_bezMonZ353_158, map_bezMonZ353_159, map_bezMonZ353_160, map_bezMonZ353_161, map_bezMonZ353_162, map_bezMonZ353_163, map_bezMonZ353_164, map_bezMonZ353_165, map_bezMonZ353_166, map_bezMonZ353_167, map_bezMonZ353_168, map_bezMonZ353_169, map_bezMonZ353_170, map_bezMonZ353_171, map_bezMonZ353_172, map_bezMonZ353_173, map_bezMonZ353_174]
  abel
private theorem tcert_U353_rawZ_ch6 : TCert 355 U353_rawZ_ch6 U353_ch6_tab := TCert.addScale cU353_150 tcert_bezMon353_150 (TCert.addScale cU353_151 tcert_bezMon353_151 (TCert.addScale cU353_152 tcert_bezMon353_152 (TCert.addScale cU353_153 tcert_bezMon353_153 (TCert.addScale cU353_154 tcert_bezMon353_154 (TCert.addScale cU353_155 tcert_bezMon353_155 (TCert.addScale cU353_156 tcert_bezMon353_156 (TCert.addScale cU353_157 tcert_bezMon353_157 (TCert.addScale cU353_158 tcert_bezMon353_158 (TCert.addScale cU353_159 tcert_bezMon353_159 (TCert.addScale cU353_160 tcert_bezMon353_160 (TCert.addScale cU353_161 tcert_bezMon353_161 (TCert.addScale cU353_162 tcert_bezMon353_162 (TCert.addScale cU353_163 tcert_bezMon353_163 (TCert.addScale cU353_164 tcert_bezMon353_164 (TCert.addScale cU353_165 tcert_bezMon353_165 (TCert.addScale cU353_166 tcert_bezMon353_166 (TCert.addScale cU353_167 tcert_bezMon353_167 (TCert.addScale cU353_168 tcert_bezMon353_168 (TCert.addScale cU353_169 tcert_bezMon353_169 (TCert.addScale cU353_170 tcert_bezMon353_170 (TCert.addScale cU353_171 tcert_bezMon353_171 (TCert.addScale cU353_172 tcert_bezMon353_172 (TCert.addScale cU353_173 tcert_bezMon353_173 (TCert.addScale cU353_174 tcert_bezMon353_174 (TCert.zero 355)))))))))))))))))))))))))

private def U353_rawZ_ch7 : ℤ⟦X⟧ := C cU353_175 * bezMonZ353_175 + (C cU353_176 * bezMonZ353_176 + (C cU353_177 * bezMonZ353_177 + (C cU353_178 * bezMonZ353_178 + (C cU353_179 * bezMonZ353_179 + (C cU353_180 * bezMonZ353_180 + (C cU353_181 * bezMonZ353_181 + (C cU353_182 * bezMonZ353_182 + (C cU353_183 * bezMonZ353_183 + (C cU353_184 * bezMonZ353_184 + (C cU353_185 * bezMonZ353_185 + (C cU353_186 * bezMonZ353_186 + (C cU353_187 * bezMonZ353_187 + (C cU353_188 * bezMonZ353_188 + (C cU353_189 * bezMonZ353_189 + (C cU353_190 * bezMonZ353_190 + (C cU353_191 * bezMonZ353_191 + (C cU353_192 * bezMonZ353_192 + (C cU353_193 * bezMonZ353_193 + (C cU353_194 * bezMonZ353_194 + (C cU353_195 * bezMonZ353_195 + (C cU353_196 * bezMonZ353_196 + (C cU353_197 * bezMonZ353_197 + (C cU353_198 * bezMonZ353_198 + (C cU353_199 * bezMonZ353_199 + (0)))))))))))))))))))))))))
private def U353_rawFD_ch7 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cU353_175 : ℚ) bezMonFD353_175).add ((FrickeDualMF.smul (cU353_176 : ℚ) bezMonFD353_176).add (FrickeDualMF.smul (cU353_177 : ℚ) bezMonFD353_177))).add ((FrickeDualMF.smul (cU353_178 : ℚ) bezMonFD353_178).add ((FrickeDualMF.smul (cU353_179 : ℚ) bezMonFD353_179).add (FrickeDualMF.smul (cU353_180 : ℚ) bezMonFD353_180)))).add (((FrickeDualMF.smul (cU353_181 : ℚ) bezMonFD353_181).add ((FrickeDualMF.smul (cU353_182 : ℚ) bezMonFD353_182).add (FrickeDualMF.smul (cU353_183 : ℚ) bezMonFD353_183))).add ((FrickeDualMF.smul (cU353_184 : ℚ) bezMonFD353_184).add ((FrickeDualMF.smul (cU353_185 : ℚ) bezMonFD353_185).add (FrickeDualMF.smul (cU353_186 : ℚ) bezMonFD353_186))))).add ((((FrickeDualMF.smul (cU353_187 : ℚ) bezMonFD353_187).add ((FrickeDualMF.smul (cU353_188 : ℚ) bezMonFD353_188).add (FrickeDualMF.smul (cU353_189 : ℚ) bezMonFD353_189))).add ((FrickeDualMF.smul (cU353_190 : ℚ) bezMonFD353_190).add ((FrickeDualMF.smul (cU353_191 : ℚ) bezMonFD353_191).add (FrickeDualMF.smul (cU353_192 : ℚ) bezMonFD353_192)))).add (((FrickeDualMF.smul (cU353_193 : ℚ) bezMonFD353_193).add ((FrickeDualMF.smul (cU353_194 : ℚ) bezMonFD353_194).add (FrickeDualMF.smul (cU353_195 : ℚ) bezMonFD353_195))).add (((FrickeDualMF.smul (cU353_196 : ℚ) bezMonFD353_196).add (FrickeDualMF.smul (cU353_197 : ℚ) bezMonFD353_197)).add ((FrickeDualMF.smul (cU353_198 : ℚ) bezMonFD353_198).add (FrickeDualMF.smul (cU353_199 : ℚ) bezMonFD353_199)))))
private theorem map_U353_rawZ_ch7 : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ_ch7 = qExpansion 1 U353_rawFD_ch7.form := by
  simp only [U353_rawZ_ch7, U353_rawFD_ch7, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_175, map_bezMonZ353_176, map_bezMonZ353_177, map_bezMonZ353_178, map_bezMonZ353_179, map_bezMonZ353_180, map_bezMonZ353_181, map_bezMonZ353_182, map_bezMonZ353_183, map_bezMonZ353_184, map_bezMonZ353_185, map_bezMonZ353_186, map_bezMonZ353_187, map_bezMonZ353_188, map_bezMonZ353_189, map_bezMonZ353_190, map_bezMonZ353_191, map_bezMonZ353_192, map_bezMonZ353_193, map_bezMonZ353_194, map_bezMonZ353_195, map_bezMonZ353_196, map_bezMonZ353_197, map_bezMonZ353_198, map_bezMonZ353_199]
  abel
private theorem tcert_U353_rawZ_ch7 : TCert 355 U353_rawZ_ch7 U353_ch7_tab := TCert.addScale cU353_175 tcert_bezMon353_175 (TCert.addScale cU353_176 tcert_bezMon353_176 (TCert.addScale cU353_177 tcert_bezMon353_177 (TCert.addScale cU353_178 tcert_bezMon353_178 (TCert.addScale cU353_179 tcert_bezMon353_179 (TCert.addScale cU353_180 tcert_bezMon353_180 (TCert.addScale cU353_181 tcert_bezMon353_181 (TCert.addScale cU353_182 tcert_bezMon353_182 (TCert.addScale cU353_183 tcert_bezMon353_183 (TCert.addScale cU353_184 tcert_bezMon353_184 (TCert.addScale cU353_185 tcert_bezMon353_185 (TCert.addScale cU353_186 tcert_bezMon353_186 (TCert.addScale cU353_187 tcert_bezMon353_187 (TCert.addScale cU353_188 tcert_bezMon353_188 (TCert.addScale cU353_189 tcert_bezMon353_189 (TCert.addScale cU353_190 tcert_bezMon353_190 (TCert.addScale cU353_191 tcert_bezMon353_191 (TCert.addScale cU353_192 tcert_bezMon353_192 (TCert.addScale cU353_193 tcert_bezMon353_193 (TCert.addScale cU353_194 tcert_bezMon353_194 (TCert.addScale cU353_195 tcert_bezMon353_195 (TCert.addScale cU353_196 tcert_bezMon353_196 (TCert.addScale cU353_197 tcert_bezMon353_197 (TCert.addScale cU353_198 tcert_bezMon353_198 (TCert.addScale cU353_199 tcert_bezMon353_199 (TCert.zero 355)))))))))))))))))))))))))

private def U353_rawZ_ch8 : ℤ⟦X⟧ := C cU353_200 * bezMonZ353_200 + (C cU353_201 * bezMonZ353_201 + (C cU353_202 * bezMonZ353_202 + (C cU353_203 * bezMonZ353_203 + (C cU353_204 * bezMonZ353_204 + (C cU353_205 * bezMonZ353_205 + (C cU353_206 * bezMonZ353_206 + (C cU353_207 * bezMonZ353_207 + (0))))))))
private def U353_rawFD_ch8 : FrickeDualMF 353 8 := (((FrickeDualMF.smul (cU353_200 : ℚ) bezMonFD353_200).add (FrickeDualMF.smul (cU353_201 : ℚ) bezMonFD353_201)).add ((FrickeDualMF.smul (cU353_202 : ℚ) bezMonFD353_202).add (FrickeDualMF.smul (cU353_203 : ℚ) bezMonFD353_203))).add (((FrickeDualMF.smul (cU353_204 : ℚ) bezMonFD353_204).add (FrickeDualMF.smul (cU353_205 : ℚ) bezMonFD353_205)).add ((FrickeDualMF.smul (cU353_206 : ℚ) bezMonFD353_206).add (FrickeDualMF.smul (cU353_207 : ℚ) bezMonFD353_207)))
private theorem map_U353_rawZ_ch8 : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ_ch8 = qExpansion 1 U353_rawFD_ch8.form := by
  simp only [U353_rawZ_ch8, U353_rawFD_ch8, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_200, map_bezMonZ353_201, map_bezMonZ353_202, map_bezMonZ353_203, map_bezMonZ353_204, map_bezMonZ353_205, map_bezMonZ353_206, map_bezMonZ353_207]
  abel
private theorem tcert_U353_rawZ_ch8 : TCert 355 U353_rawZ_ch8 U353_ch8_tab := TCert.addScale cU353_200 tcert_bezMon353_200 (TCert.addScale cU353_201 tcert_bezMon353_201 (TCert.addScale cU353_202 tcert_bezMon353_202 (TCert.addScale cU353_203 tcert_bezMon353_203 (TCert.addScale cU353_204 tcert_bezMon353_204 (TCert.addScale cU353_205 tcert_bezMon353_205 (TCert.addScale cU353_206 tcert_bezMon353_206 (TCert.addScale cU353_207 tcert_bezMon353_207 (TCert.zero 355))))))))

private def U353_rawZ : ℤ⟦X⟧ := (((U353_rawZ_ch0) + (U353_rawZ_ch1)) + ((U353_rawZ_ch2) + (U353_rawZ_ch3))) + (((U353_rawZ_ch4) + (U353_rawZ_ch5)) + ((U353_rawZ_ch6) + ((U353_rawZ_ch7) + (U353_rawZ_ch8))))
private def U353_raw_fd : FrickeDualMF 353 8 := (((U353_rawFD_ch0).add (U353_rawFD_ch1)).add ((U353_rawFD_ch2).add (U353_rawFD_ch3))).add (((U353_rawFD_ch4).add (U353_rawFD_ch5)).add ((U353_rawFD_ch6).add ((U353_rawFD_ch7).add (U353_rawFD_ch8))))
def U353_fd : FrickeDualMF 353 8 := FrickeDualMF.smul ((Dbez353 : ℚ)⁻¹) U353_raw_fd
private theorem map_U353_rawZ : PowerSeries.map (Int.castRingHom ℂ) U353_rawZ = qExpansion 1 U353_raw_fd.form := by
  simp only [U353_rawZ, U353_raw_fd, FrickeDualMF.add, map_add, qExpansion_addN, map_U353_rawZ_ch0, map_U353_rawZ_ch1, map_U353_rawZ_ch2, map_U353_rawZ_ch3, map_U353_rawZ_ch4, map_U353_rawZ_ch5, map_U353_rawZ_ch6, map_U353_rawZ_ch7, map_U353_rawZ_ch8]
private theorem tcert_U353_rawZ : TCert 355 U353_rawZ U353_tab := (((tcert_U353_rawZ_ch0).add (tcert_U353_rawZ_ch1)).add ((tcert_U353_rawZ_ch2).add (tcert_U353_rawZ_ch3))).add (((tcert_U353_rawZ_ch4).add (tcert_U353_rawZ_ch5)).add ((tcert_U353_rawZ_ch6).add ((tcert_U353_rawZ_ch7).add (tcert_U353_rawZ_ch8))))

private def V353_0_rawZ_ch0 : ℤ⟦X⟧ := C cV353_0_0 * bezMonZ353_0 + (C cV353_0_1 * bezMonZ353_1 + (C cV353_0_2 * bezMonZ353_2 + (C cV353_0_3 * bezMonZ353_3 + (C cV353_0_4 * bezMonZ353_4 + (C cV353_0_5 * bezMonZ353_5 + (C cV353_0_6 * bezMonZ353_6 + (C cV353_0_7 * bezMonZ353_7 + (C cV353_0_8 * bezMonZ353_8 + (C cV353_0_9 * bezMonZ353_9 + (C cV353_0_10 * bezMonZ353_10 + (C cV353_0_11 * bezMonZ353_11 + (C cV353_0_12 * bezMonZ353_12 + (C cV353_0_13 * bezMonZ353_13 + (C cV353_0_14 * bezMonZ353_14 + (C cV353_0_15 * bezMonZ353_15 + (C cV353_0_16 * bezMonZ353_16 + (C cV353_0_17 * bezMonZ353_17 + (C cV353_0_18 * bezMonZ353_18 + (C cV353_0_19 * bezMonZ353_19 + (C cV353_0_20 * bezMonZ353_20 + (C cV353_0_21 * bezMonZ353_21 + (C cV353_0_22 * bezMonZ353_22 + (C cV353_0_23 * bezMonZ353_23 + (C cV353_0_24 * bezMonZ353_24 + (0)))))))))))))))))))))))))
private def V353_0_rawFD_ch0 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cV353_0_0 : ℚ) bezMonFD353_0).add ((FrickeDualMF.smul (cV353_0_1 : ℚ) bezMonFD353_1).add (FrickeDualMF.smul (cV353_0_2 : ℚ) bezMonFD353_2))).add ((FrickeDualMF.smul (cV353_0_3 : ℚ) bezMonFD353_3).add ((FrickeDualMF.smul (cV353_0_4 : ℚ) bezMonFD353_4).add (FrickeDualMF.smul (cV353_0_5 : ℚ) bezMonFD353_5)))).add (((FrickeDualMF.smul (cV353_0_6 : ℚ) bezMonFD353_6).add ((FrickeDualMF.smul (cV353_0_7 : ℚ) bezMonFD353_7).add (FrickeDualMF.smul (cV353_0_8 : ℚ) bezMonFD353_8))).add ((FrickeDualMF.smul (cV353_0_9 : ℚ) bezMonFD353_9).add ((FrickeDualMF.smul (cV353_0_10 : ℚ) bezMonFD353_10).add (FrickeDualMF.smul (cV353_0_11 : ℚ) bezMonFD353_11))))).add ((((FrickeDualMF.smul (cV353_0_12 : ℚ) bezMonFD353_12).add ((FrickeDualMF.smul (cV353_0_13 : ℚ) bezMonFD353_13).add (FrickeDualMF.smul (cV353_0_14 : ℚ) bezMonFD353_14))).add ((FrickeDualMF.smul (cV353_0_15 : ℚ) bezMonFD353_15).add ((FrickeDualMF.smul (cV353_0_16 : ℚ) bezMonFD353_16).add (FrickeDualMF.smul (cV353_0_17 : ℚ) bezMonFD353_17)))).add (((FrickeDualMF.smul (cV353_0_18 : ℚ) bezMonFD353_18).add ((FrickeDualMF.smul (cV353_0_19 : ℚ) bezMonFD353_19).add (FrickeDualMF.smul (cV353_0_20 : ℚ) bezMonFD353_20))).add (((FrickeDualMF.smul (cV353_0_21 : ℚ) bezMonFD353_21).add (FrickeDualMF.smul (cV353_0_22 : ℚ) bezMonFD353_22)).add ((FrickeDualMF.smul (cV353_0_23 : ℚ) bezMonFD353_23).add (FrickeDualMF.smul (cV353_0_24 : ℚ) bezMonFD353_24)))))
private theorem map_V353_0_rawZ_ch0 : PowerSeries.map (Int.castRingHom ℂ) V353_0_rawZ_ch0 = qExpansion 1 V353_0_rawFD_ch0.form := by
  simp only [V353_0_rawZ_ch0, V353_0_rawFD_ch0, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_0, map_bezMonZ353_1, map_bezMonZ353_2, map_bezMonZ353_3, map_bezMonZ353_4, map_bezMonZ353_5, map_bezMonZ353_6, map_bezMonZ353_7, map_bezMonZ353_8, map_bezMonZ353_9, map_bezMonZ353_10, map_bezMonZ353_11, map_bezMonZ353_12, map_bezMonZ353_13, map_bezMonZ353_14, map_bezMonZ353_15, map_bezMonZ353_16, map_bezMonZ353_17, map_bezMonZ353_18, map_bezMonZ353_19, map_bezMonZ353_20, map_bezMonZ353_21, map_bezMonZ353_22, map_bezMonZ353_23, map_bezMonZ353_24]
  abel
private theorem tcert_V353_0_rawZ_ch0 : TCert 355 V353_0_rawZ_ch0 V353_0_ch0_tab := TCert.addScale cV353_0_0 tcert_bezMon353_0 (TCert.addScale cV353_0_1 tcert_bezMon353_1 (TCert.addScale cV353_0_2 tcert_bezMon353_2 (TCert.addScale cV353_0_3 tcert_bezMon353_3 (TCert.addScale cV353_0_4 tcert_bezMon353_4 (TCert.addScale cV353_0_5 tcert_bezMon353_5 (TCert.addScale cV353_0_6 tcert_bezMon353_6 (TCert.addScale cV353_0_7 tcert_bezMon353_7 (TCert.addScale cV353_0_8 tcert_bezMon353_8 (TCert.addScale cV353_0_9 tcert_bezMon353_9 (TCert.addScale cV353_0_10 tcert_bezMon353_10 (TCert.addScale cV353_0_11 tcert_bezMon353_11 (TCert.addScale cV353_0_12 tcert_bezMon353_12 (TCert.addScale cV353_0_13 tcert_bezMon353_13 (TCert.addScale cV353_0_14 tcert_bezMon353_14 (TCert.addScale cV353_0_15 tcert_bezMon353_15 (TCert.addScale cV353_0_16 tcert_bezMon353_16 (TCert.addScale cV353_0_17 tcert_bezMon353_17 (TCert.addScale cV353_0_18 tcert_bezMon353_18 (TCert.addScale cV353_0_19 tcert_bezMon353_19 (TCert.addScale cV353_0_20 tcert_bezMon353_20 (TCert.addScale cV353_0_21 tcert_bezMon353_21 (TCert.addScale cV353_0_22 tcert_bezMon353_22 (TCert.addScale cV353_0_23 tcert_bezMon353_23 (TCert.addScale cV353_0_24 tcert_bezMon353_24 (TCert.zero 355)))))))))))))))))))))))))

private def V353_0_rawZ_ch1 : ℤ⟦X⟧ := C cV353_0_25 * bezMonZ353_25 + (C cV353_0_26 * bezMonZ353_26 + (C cV353_0_27 * bezMonZ353_27 + (C cV353_0_28 * bezMonZ353_28 + (C cV353_0_29 * bezMonZ353_29 + (C cV353_0_30 * bezMonZ353_30 + (C cV353_0_31 * bezMonZ353_31 + (C cV353_0_32 * bezMonZ353_32 + (C cV353_0_33 * bezMonZ353_33 + (C cV353_0_34 * bezMonZ353_34 + (C cV353_0_35 * bezMonZ353_35 + (C cV353_0_36 * bezMonZ353_36 + (C cV353_0_37 * bezMonZ353_37 + (C cV353_0_38 * bezMonZ353_38 + (C cV353_0_39 * bezMonZ353_39 + (C cV353_0_40 * bezMonZ353_40 + (C cV353_0_41 * bezMonZ353_41 + (C cV353_0_42 * bezMonZ353_42 + (C cV353_0_43 * bezMonZ353_43 + (C cV353_0_44 * bezMonZ353_44 + (C cV353_0_45 * bezMonZ353_45 + (C cV353_0_46 * bezMonZ353_46 + (C cV353_0_47 * bezMonZ353_47 + (C cV353_0_48 * bezMonZ353_48 + (C cV353_0_49 * bezMonZ353_49 + (0)))))))))))))))))))))))))
private def V353_0_rawFD_ch1 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cV353_0_25 : ℚ) bezMonFD353_25).add ((FrickeDualMF.smul (cV353_0_26 : ℚ) bezMonFD353_26).add (FrickeDualMF.smul (cV353_0_27 : ℚ) bezMonFD353_27))).add ((FrickeDualMF.smul (cV353_0_28 : ℚ) bezMonFD353_28).add ((FrickeDualMF.smul (cV353_0_29 : ℚ) bezMonFD353_29).add (FrickeDualMF.smul (cV353_0_30 : ℚ) bezMonFD353_30)))).add (((FrickeDualMF.smul (cV353_0_31 : ℚ) bezMonFD353_31).add ((FrickeDualMF.smul (cV353_0_32 : ℚ) bezMonFD353_32).add (FrickeDualMF.smul (cV353_0_33 : ℚ) bezMonFD353_33))).add ((FrickeDualMF.smul (cV353_0_34 : ℚ) bezMonFD353_34).add ((FrickeDualMF.smul (cV353_0_35 : ℚ) bezMonFD353_35).add (FrickeDualMF.smul (cV353_0_36 : ℚ) bezMonFD353_36))))).add ((((FrickeDualMF.smul (cV353_0_37 : ℚ) bezMonFD353_37).add ((FrickeDualMF.smul (cV353_0_38 : ℚ) bezMonFD353_38).add (FrickeDualMF.smul (cV353_0_39 : ℚ) bezMonFD353_39))).add ((FrickeDualMF.smul (cV353_0_40 : ℚ) bezMonFD353_40).add ((FrickeDualMF.smul (cV353_0_41 : ℚ) bezMonFD353_41).add (FrickeDualMF.smul (cV353_0_42 : ℚ) bezMonFD353_42)))).add (((FrickeDualMF.smul (cV353_0_43 : ℚ) bezMonFD353_43).add ((FrickeDualMF.smul (cV353_0_44 : ℚ) bezMonFD353_44).add (FrickeDualMF.smul (cV353_0_45 : ℚ) bezMonFD353_45))).add (((FrickeDualMF.smul (cV353_0_46 : ℚ) bezMonFD353_46).add (FrickeDualMF.smul (cV353_0_47 : ℚ) bezMonFD353_47)).add ((FrickeDualMF.smul (cV353_0_48 : ℚ) bezMonFD353_48).add (FrickeDualMF.smul (cV353_0_49 : ℚ) bezMonFD353_49)))))
private theorem map_V353_0_rawZ_ch1 : PowerSeries.map (Int.castRingHom ℂ) V353_0_rawZ_ch1 = qExpansion 1 V353_0_rawFD_ch1.form := by
  simp only [V353_0_rawZ_ch1, V353_0_rawFD_ch1, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_25, map_bezMonZ353_26, map_bezMonZ353_27, map_bezMonZ353_28, map_bezMonZ353_29, map_bezMonZ353_30, map_bezMonZ353_31, map_bezMonZ353_32, map_bezMonZ353_33, map_bezMonZ353_34, map_bezMonZ353_35, map_bezMonZ353_36, map_bezMonZ353_37, map_bezMonZ353_38, map_bezMonZ353_39, map_bezMonZ353_40, map_bezMonZ353_41, map_bezMonZ353_42, map_bezMonZ353_43, map_bezMonZ353_44, map_bezMonZ353_45, map_bezMonZ353_46, map_bezMonZ353_47, map_bezMonZ353_48, map_bezMonZ353_49]
  abel
private theorem tcert_V353_0_rawZ_ch1 : TCert 355 V353_0_rawZ_ch1 V353_0_ch1_tab := TCert.addScale cV353_0_25 tcert_bezMon353_25 (TCert.addScale cV353_0_26 tcert_bezMon353_26 (TCert.addScale cV353_0_27 tcert_bezMon353_27 (TCert.addScale cV353_0_28 tcert_bezMon353_28 (TCert.addScale cV353_0_29 tcert_bezMon353_29 (TCert.addScale cV353_0_30 tcert_bezMon353_30 (TCert.addScale cV353_0_31 tcert_bezMon353_31 (TCert.addScale cV353_0_32 tcert_bezMon353_32 (TCert.addScale cV353_0_33 tcert_bezMon353_33 (TCert.addScale cV353_0_34 tcert_bezMon353_34 (TCert.addScale cV353_0_35 tcert_bezMon353_35 (TCert.addScale cV353_0_36 tcert_bezMon353_36 (TCert.addScale cV353_0_37 tcert_bezMon353_37 (TCert.addScale cV353_0_38 tcert_bezMon353_38 (TCert.addScale cV353_0_39 tcert_bezMon353_39 (TCert.addScale cV353_0_40 tcert_bezMon353_40 (TCert.addScale cV353_0_41 tcert_bezMon353_41 (TCert.addScale cV353_0_42 tcert_bezMon353_42 (TCert.addScale cV353_0_43 tcert_bezMon353_43 (TCert.addScale cV353_0_44 tcert_bezMon353_44 (TCert.addScale cV353_0_45 tcert_bezMon353_45 (TCert.addScale cV353_0_46 tcert_bezMon353_46 (TCert.addScale cV353_0_47 tcert_bezMon353_47 (TCert.addScale cV353_0_48 tcert_bezMon353_48 (TCert.addScale cV353_0_49 tcert_bezMon353_49 (TCert.zero 355)))))))))))))))))))))))))

private def V353_0_rawZ_ch2 : ℤ⟦X⟧ := C cV353_0_50 * bezMonZ353_50 + (C cV353_0_51 * bezMonZ353_51 + (C cV353_0_52 * bezMonZ353_52 + (C cV353_0_53 * bezMonZ353_53 + (C cV353_0_54 * bezMonZ353_54 + (C cV353_0_55 * bezMonZ353_55 + (C cV353_0_56 * bezMonZ353_56 + (C cV353_0_57 * bezMonZ353_57 + (C cV353_0_58 * bezMonZ353_58 + (C cV353_0_59 * bezMonZ353_59 + (C cV353_0_60 * bezMonZ353_60 + (C cV353_0_61 * bezMonZ353_61 + (C cV353_0_62 * bezMonZ353_62 + (C cV353_0_63 * bezMonZ353_63 + (C cV353_0_64 * bezMonZ353_64 + (C cV353_0_65 * bezMonZ353_65 + (C cV353_0_66 * bezMonZ353_66 + (C cV353_0_67 * bezMonZ353_67 + (C cV353_0_68 * bezMonZ353_68 + (C cV353_0_69 * bezMonZ353_69 + (C cV353_0_70 * bezMonZ353_70 + (C cV353_0_71 * bezMonZ353_71 + (C cV353_0_72 * bezMonZ353_72 + (C cV353_0_73 * bezMonZ353_73 + (C cV353_0_74 * bezMonZ353_74 + (0)))))))))))))))))))))))))
private def V353_0_rawFD_ch2 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cV353_0_50 : ℚ) bezMonFD353_50).add ((FrickeDualMF.smul (cV353_0_51 : ℚ) bezMonFD353_51).add (FrickeDualMF.smul (cV353_0_52 : ℚ) bezMonFD353_52))).add ((FrickeDualMF.smul (cV353_0_53 : ℚ) bezMonFD353_53).add ((FrickeDualMF.smul (cV353_0_54 : ℚ) bezMonFD353_54).add (FrickeDualMF.smul (cV353_0_55 : ℚ) bezMonFD353_55)))).add (((FrickeDualMF.smul (cV353_0_56 : ℚ) bezMonFD353_56).add ((FrickeDualMF.smul (cV353_0_57 : ℚ) bezMonFD353_57).add (FrickeDualMF.smul (cV353_0_58 : ℚ) bezMonFD353_58))).add ((FrickeDualMF.smul (cV353_0_59 : ℚ) bezMonFD353_59).add ((FrickeDualMF.smul (cV353_0_60 : ℚ) bezMonFD353_60).add (FrickeDualMF.smul (cV353_0_61 : ℚ) bezMonFD353_61))))).add ((((FrickeDualMF.smul (cV353_0_62 : ℚ) bezMonFD353_62).add ((FrickeDualMF.smul (cV353_0_63 : ℚ) bezMonFD353_63).add (FrickeDualMF.smul (cV353_0_64 : ℚ) bezMonFD353_64))).add ((FrickeDualMF.smul (cV353_0_65 : ℚ) bezMonFD353_65).add ((FrickeDualMF.smul (cV353_0_66 : ℚ) bezMonFD353_66).add (FrickeDualMF.smul (cV353_0_67 : ℚ) bezMonFD353_67)))).add (((FrickeDualMF.smul (cV353_0_68 : ℚ) bezMonFD353_68).add ((FrickeDualMF.smul (cV353_0_69 : ℚ) bezMonFD353_69).add (FrickeDualMF.smul (cV353_0_70 : ℚ) bezMonFD353_70))).add (((FrickeDualMF.smul (cV353_0_71 : ℚ) bezMonFD353_71).add (FrickeDualMF.smul (cV353_0_72 : ℚ) bezMonFD353_72)).add ((FrickeDualMF.smul (cV353_0_73 : ℚ) bezMonFD353_73).add (FrickeDualMF.smul (cV353_0_74 : ℚ) bezMonFD353_74)))))
private theorem map_V353_0_rawZ_ch2 : PowerSeries.map (Int.castRingHom ℂ) V353_0_rawZ_ch2 = qExpansion 1 V353_0_rawFD_ch2.form := by
  simp only [V353_0_rawZ_ch2, V353_0_rawFD_ch2, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_50, map_bezMonZ353_51, map_bezMonZ353_52, map_bezMonZ353_53, map_bezMonZ353_54, map_bezMonZ353_55, map_bezMonZ353_56, map_bezMonZ353_57, map_bezMonZ353_58, map_bezMonZ353_59, map_bezMonZ353_60, map_bezMonZ353_61, map_bezMonZ353_62, map_bezMonZ353_63, map_bezMonZ353_64, map_bezMonZ353_65, map_bezMonZ353_66, map_bezMonZ353_67, map_bezMonZ353_68, map_bezMonZ353_69, map_bezMonZ353_70, map_bezMonZ353_71, map_bezMonZ353_72, map_bezMonZ353_73, map_bezMonZ353_74]
  abel
private theorem tcert_V353_0_rawZ_ch2 : TCert 355 V353_0_rawZ_ch2 V353_0_ch2_tab := TCert.addScale cV353_0_50 tcert_bezMon353_50 (TCert.addScale cV353_0_51 tcert_bezMon353_51 (TCert.addScale cV353_0_52 tcert_bezMon353_52 (TCert.addScale cV353_0_53 tcert_bezMon353_53 (TCert.addScale cV353_0_54 tcert_bezMon353_54 (TCert.addScale cV353_0_55 tcert_bezMon353_55 (TCert.addScale cV353_0_56 tcert_bezMon353_56 (TCert.addScale cV353_0_57 tcert_bezMon353_57 (TCert.addScale cV353_0_58 tcert_bezMon353_58 (TCert.addScale cV353_0_59 tcert_bezMon353_59 (TCert.addScale cV353_0_60 tcert_bezMon353_60 (TCert.addScale cV353_0_61 tcert_bezMon353_61 (TCert.addScale cV353_0_62 tcert_bezMon353_62 (TCert.addScale cV353_0_63 tcert_bezMon353_63 (TCert.addScale cV353_0_64 tcert_bezMon353_64 (TCert.addScale cV353_0_65 tcert_bezMon353_65 (TCert.addScale cV353_0_66 tcert_bezMon353_66 (TCert.addScale cV353_0_67 tcert_bezMon353_67 (TCert.addScale cV353_0_68 tcert_bezMon353_68 (TCert.addScale cV353_0_69 tcert_bezMon353_69 (TCert.addScale cV353_0_70 tcert_bezMon353_70 (TCert.addScale cV353_0_71 tcert_bezMon353_71 (TCert.addScale cV353_0_72 tcert_bezMon353_72 (TCert.addScale cV353_0_73 tcert_bezMon353_73 (TCert.addScale cV353_0_74 tcert_bezMon353_74 (TCert.zero 355)))))))))))))))))))))))))

private def V353_0_rawZ_ch3 : ℤ⟦X⟧ := C cV353_0_75 * bezMonZ353_75 + (C cV353_0_76 * bezMonZ353_76 + (C cV353_0_77 * bezMonZ353_77 + (C cV353_0_78 * bezMonZ353_78 + (C cV353_0_79 * bezMonZ353_79 + (C cV353_0_80 * bezMonZ353_80 + (C cV353_0_81 * bezMonZ353_81 + (C cV353_0_82 * bezMonZ353_82 + (C cV353_0_83 * bezMonZ353_83 + (C cV353_0_84 * bezMonZ353_84 + (C cV353_0_85 * bezMonZ353_85 + (C cV353_0_86 * bezMonZ353_86 + (C cV353_0_87 * bezMonZ353_87 + (C cV353_0_88 * bezMonZ353_89 + (C cV353_0_89 * bezMonZ353_90 + (C cV353_0_90 * bezMonZ353_91 + (C cV353_0_91 * bezMonZ353_92 + (C cV353_0_92 * bezMonZ353_93 + (C cV353_0_93 * bezMonZ353_94 + (C cV353_0_94 * bezMonZ353_95 + (C cV353_0_95 * bezMonZ353_96 + (C cV353_0_96 * bezMonZ353_97 + (C cV353_0_97 * bezMonZ353_98 + (C cV353_0_98 * bezMonZ353_99 + (C cV353_0_99 * bezMonZ353_100 + (0)))))))))))))))))))))))))
private def V353_0_rawFD_ch3 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cV353_0_75 : ℚ) bezMonFD353_75).add ((FrickeDualMF.smul (cV353_0_76 : ℚ) bezMonFD353_76).add (FrickeDualMF.smul (cV353_0_77 : ℚ) bezMonFD353_77))).add ((FrickeDualMF.smul (cV353_0_78 : ℚ) bezMonFD353_78).add ((FrickeDualMF.smul (cV353_0_79 : ℚ) bezMonFD353_79).add (FrickeDualMF.smul (cV353_0_80 : ℚ) bezMonFD353_80)))).add (((FrickeDualMF.smul (cV353_0_81 : ℚ) bezMonFD353_81).add ((FrickeDualMF.smul (cV353_0_82 : ℚ) bezMonFD353_82).add (FrickeDualMF.smul (cV353_0_83 : ℚ) bezMonFD353_83))).add ((FrickeDualMF.smul (cV353_0_84 : ℚ) bezMonFD353_84).add ((FrickeDualMF.smul (cV353_0_85 : ℚ) bezMonFD353_85).add (FrickeDualMF.smul (cV353_0_86 : ℚ) bezMonFD353_86))))).add ((((FrickeDualMF.smul (cV353_0_87 : ℚ) bezMonFD353_87).add ((FrickeDualMF.smul (cV353_0_88 : ℚ) bezMonFD353_89).add (FrickeDualMF.smul (cV353_0_89 : ℚ) bezMonFD353_90))).add ((FrickeDualMF.smul (cV353_0_90 : ℚ) bezMonFD353_91).add ((FrickeDualMF.smul (cV353_0_91 : ℚ) bezMonFD353_92).add (FrickeDualMF.smul (cV353_0_92 : ℚ) bezMonFD353_93)))).add (((FrickeDualMF.smul (cV353_0_93 : ℚ) bezMonFD353_94).add ((FrickeDualMF.smul (cV353_0_94 : ℚ) bezMonFD353_95).add (FrickeDualMF.smul (cV353_0_95 : ℚ) bezMonFD353_96))).add (((FrickeDualMF.smul (cV353_0_96 : ℚ) bezMonFD353_97).add (FrickeDualMF.smul (cV353_0_97 : ℚ) bezMonFD353_98)).add ((FrickeDualMF.smul (cV353_0_98 : ℚ) bezMonFD353_99).add (FrickeDualMF.smul (cV353_0_99 : ℚ) bezMonFD353_100)))))
private theorem map_V353_0_rawZ_ch3 : PowerSeries.map (Int.castRingHom ℂ) V353_0_rawZ_ch3 = qExpansion 1 V353_0_rawFD_ch3.form := by
  simp only [V353_0_rawZ_ch3, V353_0_rawFD_ch3, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_75, map_bezMonZ353_76, map_bezMonZ353_77, map_bezMonZ353_78, map_bezMonZ353_79, map_bezMonZ353_80, map_bezMonZ353_81, map_bezMonZ353_82, map_bezMonZ353_83, map_bezMonZ353_84, map_bezMonZ353_85, map_bezMonZ353_86, map_bezMonZ353_87, map_bezMonZ353_89, map_bezMonZ353_90, map_bezMonZ353_91, map_bezMonZ353_92, map_bezMonZ353_93, map_bezMonZ353_94, map_bezMonZ353_95, map_bezMonZ353_96, map_bezMonZ353_97, map_bezMonZ353_98, map_bezMonZ353_99, map_bezMonZ353_100]
  abel
private theorem tcert_V353_0_rawZ_ch3 : TCert 355 V353_0_rawZ_ch3 V353_0_ch3_tab := TCert.addScale cV353_0_75 tcert_bezMon353_75 (TCert.addScale cV353_0_76 tcert_bezMon353_76 (TCert.addScale cV353_0_77 tcert_bezMon353_77 (TCert.addScale cV353_0_78 tcert_bezMon353_78 (TCert.addScale cV353_0_79 tcert_bezMon353_79 (TCert.addScale cV353_0_80 tcert_bezMon353_80 (TCert.addScale cV353_0_81 tcert_bezMon353_81 (TCert.addScale cV353_0_82 tcert_bezMon353_82 (TCert.addScale cV353_0_83 tcert_bezMon353_83 (TCert.addScale cV353_0_84 tcert_bezMon353_84 (TCert.addScale cV353_0_85 tcert_bezMon353_85 (TCert.addScale cV353_0_86 tcert_bezMon353_86 (TCert.addScale cV353_0_87 tcert_bezMon353_87 (TCert.addScale cV353_0_88 tcert_bezMon353_89 (TCert.addScale cV353_0_89 tcert_bezMon353_90 (TCert.addScale cV353_0_90 tcert_bezMon353_91 (TCert.addScale cV353_0_91 tcert_bezMon353_92 (TCert.addScale cV353_0_92 tcert_bezMon353_93 (TCert.addScale cV353_0_93 tcert_bezMon353_94 (TCert.addScale cV353_0_94 tcert_bezMon353_95 (TCert.addScale cV353_0_95 tcert_bezMon353_96 (TCert.addScale cV353_0_96 tcert_bezMon353_97 (TCert.addScale cV353_0_97 tcert_bezMon353_98 (TCert.addScale cV353_0_98 tcert_bezMon353_99 (TCert.addScale cV353_0_99 tcert_bezMon353_100 (TCert.zero 355)))))))))))))))))))))))))

private def V353_0_rawZ_ch4 : ℤ⟦X⟧ := C cV353_0_100 * bezMonZ353_101 + (C cV353_0_101 * bezMonZ353_102 + (C cV353_0_102 * bezMonZ353_103 + (C cV353_0_103 * bezMonZ353_104 + (C cV353_0_104 * bezMonZ353_105 + (C cV353_0_105 * bezMonZ353_106 + (C cV353_0_106 * bezMonZ353_107 + (C cV353_0_107 * bezMonZ353_108 + (C cV353_0_108 * bezMonZ353_109 + (C cV353_0_109 * bezMonZ353_110 + (C cV353_0_110 * bezMonZ353_111 + (C cV353_0_111 * bezMonZ353_112 + (C cV353_0_112 * bezMonZ353_113 + (C cV353_0_113 * bezMonZ353_114 + (C cV353_0_114 * bezMonZ353_115 + (C cV353_0_115 * bezMonZ353_116 + (C cV353_0_116 * bezMonZ353_117 + (C cV353_0_117 * bezMonZ353_118 + (0))))))))))))))))))
private def V353_0_rawFD_ch4 : FrickeDualMF 353 8 := ((((FrickeDualMF.smul (cV353_0_100 : ℚ) bezMonFD353_101).add (FrickeDualMF.smul (cV353_0_101 : ℚ) bezMonFD353_102)).add ((FrickeDualMF.smul (cV353_0_102 : ℚ) bezMonFD353_103).add (FrickeDualMF.smul (cV353_0_103 : ℚ) bezMonFD353_104))).add (((FrickeDualMF.smul (cV353_0_104 : ℚ) bezMonFD353_105).add (FrickeDualMF.smul (cV353_0_105 : ℚ) bezMonFD353_106)).add ((FrickeDualMF.smul (cV353_0_106 : ℚ) bezMonFD353_107).add ((FrickeDualMF.smul (cV353_0_107 : ℚ) bezMonFD353_108).add (FrickeDualMF.smul (cV353_0_108 : ℚ) bezMonFD353_109))))).add ((((FrickeDualMF.smul (cV353_0_109 : ℚ) bezMonFD353_110).add (FrickeDualMF.smul (cV353_0_110 : ℚ) bezMonFD353_111)).add ((FrickeDualMF.smul (cV353_0_111 : ℚ) bezMonFD353_112).add (FrickeDualMF.smul (cV353_0_112 : ℚ) bezMonFD353_113))).add (((FrickeDualMF.smul (cV353_0_113 : ℚ) bezMonFD353_114).add (FrickeDualMF.smul (cV353_0_114 : ℚ) bezMonFD353_115)).add ((FrickeDualMF.smul (cV353_0_115 : ℚ) bezMonFD353_116).add ((FrickeDualMF.smul (cV353_0_116 : ℚ) bezMonFD353_117).add (FrickeDualMF.smul (cV353_0_117 : ℚ) bezMonFD353_118)))))
private theorem map_V353_0_rawZ_ch4 : PowerSeries.map (Int.castRingHom ℂ) V353_0_rawZ_ch4 = qExpansion 1 V353_0_rawFD_ch4.form := by
  simp only [V353_0_rawZ_ch4, V353_0_rawFD_ch4, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_bezMonZ353_101, map_bezMonZ353_102, map_bezMonZ353_103, map_bezMonZ353_104, map_bezMonZ353_105, map_bezMonZ353_106, map_bezMonZ353_107, map_bezMonZ353_108, map_bezMonZ353_109, map_bezMonZ353_110, map_bezMonZ353_111, map_bezMonZ353_112, map_bezMonZ353_113, map_bezMonZ353_114, map_bezMonZ353_115, map_bezMonZ353_116, map_bezMonZ353_117, map_bezMonZ353_118]
  abel
private theorem tcert_V353_0_rawZ_ch4 : TCert 355 V353_0_rawZ_ch4 V353_0_ch4_tab := TCert.addScale cV353_0_100 tcert_bezMon353_101 (TCert.addScale cV353_0_101 tcert_bezMon353_102 (TCert.addScale cV353_0_102 tcert_bezMon353_103 (TCert.addScale cV353_0_103 tcert_bezMon353_104 (TCert.addScale cV353_0_104 tcert_bezMon353_105 (TCert.addScale cV353_0_105 tcert_bezMon353_106 (TCert.addScale cV353_0_106 tcert_bezMon353_107 (TCert.addScale cV353_0_107 tcert_bezMon353_108 (TCert.addScale cV353_0_108 tcert_bezMon353_109 (TCert.addScale cV353_0_109 tcert_bezMon353_110 (TCert.addScale cV353_0_110 tcert_bezMon353_111 (TCert.addScale cV353_0_111 tcert_bezMon353_112 (TCert.addScale cV353_0_112 tcert_bezMon353_113 (TCert.addScale cV353_0_113 tcert_bezMon353_114 (TCert.addScale cV353_0_114 tcert_bezMon353_115 (TCert.addScale cV353_0_115 tcert_bezMon353_116 (TCert.addScale cV353_0_116 tcert_bezMon353_117 (TCert.addScale cV353_0_117 tcert_bezMon353_118 (TCert.zero 355))))))))))))))))))

private def V353_0_rawZ : ℤ⟦X⟧ := ((V353_0_rawZ_ch0) + (V353_0_rawZ_ch1)) + ((V353_0_rawZ_ch2) + ((V353_0_rawZ_ch3) + (V353_0_rawZ_ch4)))
private def V353_0_raw_fd : FrickeDualMF 353 8 := ((V353_0_rawFD_ch0).add (V353_0_rawFD_ch1)).add ((V353_0_rawFD_ch2).add ((V353_0_rawFD_ch3).add (V353_0_rawFD_ch4)))
def V353_0_fd : FrickeDualMF 353 8 := FrickeDualMF.smul ((Dbez353 : ℚ)⁻¹) V353_0_raw_fd
private theorem map_V353_0_rawZ : PowerSeries.map (Int.castRingHom ℂ) V353_0_rawZ = qExpansion 1 V353_0_raw_fd.form := by
  simp only [V353_0_rawZ, V353_0_raw_fd, FrickeDualMF.add, map_add, qExpansion_addN, map_V353_0_rawZ_ch0, map_V353_0_rawZ_ch1, map_V353_0_rawZ_ch2, map_V353_0_rawZ_ch3, map_V353_0_rawZ_ch4]
private theorem tcert_V353_0_rawZ : TCert 355 V353_0_rawZ V353_0_tab := ((tcert_V353_0_rawZ_ch0).add (tcert_V353_0_rawZ_ch1)).add ((tcert_V353_0_rawZ_ch2).add ((tcert_V353_0_rawZ_ch3).add (tcert_V353_0_rawZ_ch4)))

private def D353_dchkZ_ch0 : ℤ⟦X⟧ := C (-400119499) * (e4Z) + (C (-7261) * ((C (15527402881 : ℤ) * e4NZ 353)) + (C (-149119243) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_0)) + (C (-167703357) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_1)) + (C 58147601 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_2)) + (C (-235734660) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_3)) + (C 158455220 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_4)) + (C (-407784899) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_5)) + (C 33931972 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_6)) + (C 200963000 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_7)) + (C (-153229558) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_8)) + (C 114865609 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_9)) + (C 12841636 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_10)) + (C (-55329535) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_11)) + (C 225206348 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_12)) + (C 52698965 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_13)) + (C 92622865 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_14)) + (C 37596010 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_15)) + (C (-82022136) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_16)) + (C (-29481118) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_17)) + (C 247336037 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_18)) + (C 376877358 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_30)) + (C 206089863 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_31)) + (C 97481601 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_32)) + (C 104888628 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_33)) + (0)))))))))))))))))))))))))
private theorem tcert_D353_dchkZ_ch0 : TCert 355 D353_dchkZ_ch0 D353_dual_ch0 := (TCert.addScale (-400119499) ((tcert_mono tcert_e4_353 (by omega))) (TCert.addScale (-7261) (((tcert_mono tcert_e4N_353 (by omega)).C_mul (15527402881 : ℤ))) (TCert.addScale (-149119243) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-167703357) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 58147601 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-235734660) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_3 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 158455220 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_4 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-407784899) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_5 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 33931972 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_6 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 200963000 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_7 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-153229558) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_8 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 114865609 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_9 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 12841636 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_10 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-55329535) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_11 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 225206348 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_12 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 52698965 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_13 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 92622865 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_14 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 37596010 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_15 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-82022136) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_16 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-29481118) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_17 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 247336037 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_18 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 376877358 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_30 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 206089863 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_31 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 97481601 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_32 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 104888628 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_33 (by omega)).C_mul (-(353 : ℤ)))) (TCert.zero 355)))))))))))))))))))))))))).congr D353_dual_ch0_ok
private def D353_dchkZ_ch1 : ℤ⟦X⟧ := C (-61012800) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_34)) + (C (-82150068) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_35)) + (C (-230503563) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_36)) + (C 11274963 * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_37)) + (C (-149614470) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_38)) + (C (-241885752) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_39)) + (C (-193497066) * (((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_40)) + (C 27144092 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_1)) + (C (-207484425) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_2)) + (C (-136799207) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_3)) + (C 139745808 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_4)) + (C 236640490 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_5)) + (C (-11614540) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_6)) + (C (-325686266) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_7)) + (C 503025556 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_8)) + (C (-32590758) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_9)) + (C (-126069482) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_10)) + (C 160959298 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_11)) + (C 102961643 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_12)) + (C 315467303 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_13)) + (C (-175472557) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_14)) + (C (-163888018) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_15)) + (C 216077344 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_16)) + (C (-117026990) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_17)) + (C (-19880785) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_18)) + (0)))))))))))))))))))))))))
private theorem tcert_D353_dchkZ_ch1 : TCert 355 D353_dchkZ_ch1 D353_dual_ch1 := (TCert.addScale (-61012800) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_34 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-82150068) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_35 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-230503563) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_36 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 11274963 ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_37 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-149614470) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_38 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-241885752) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_39 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-193497066) ((((tcert_mono tcert_th353_0 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_40 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 27144092 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-207484425) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-136799207) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_3 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 139745808 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_4 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 236640490 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_5 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-11614540) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_6 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-325686266) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_7 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 503025556 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_8 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-32590758) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_9 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-126069482) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_10 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 160959298 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_11 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 102961643 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_12 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 315467303 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_13 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-175472557) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_14 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-163888018) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_15 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 216077344 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_16 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-117026990) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_17 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-19880785) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_18 (by omega)).C_mul (-(353 : ℤ)))) (TCert.zero 355)))))))))))))))))))))))))).congr D353_dual_ch1_ok
private def D353_dchkZ_ch2 : ℤ⟦X⟧ := C 401575668 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_30)) + (C 54569712 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_31)) + (C 83110278 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_32)) + (C 175845693 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_33)) + (C (-354197778) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_34)) + (C 176302296 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_35)) + (C (-181308567) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_36)) + (C 211589709 * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_37)) + (C (-489698391) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_38)) + (C (-107860902) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_39)) + (C (-132864501) * (((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_40)) + (C (-150612350) * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_2)) + (C 414712917 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_3)) + (C (-480891834) * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_4)) + (C 369981083 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_5)) + (C 37274276 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_6)) + (C (-200155166) * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_7)) + (C 62139888 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_8)) + (C 363772185 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_9)) + (C 203376044 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_10)) + (C 239394959 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_11)) + (C 4768771 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_12)) + (C 130299654 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_30)) + (C (-324132339) * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_31)) + (C 44759235 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_32)) + (0)))))))))))))))))))))))))
private theorem tcert_D353_dchkZ_ch2 : TCert 355 D353_dchkZ_ch2 D353_dual_ch2 := (TCert.addScale 401575668 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_30 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 54569712 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_31 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 83110278 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_32 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 175845693 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_33 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-354197778) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_34 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 176302296 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_35 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-181308567) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_36 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 211589709 ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_37 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-489698391) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_38 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-107860902) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_39 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-132864501) ((((tcert_mono tcert_th353_1 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_40 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-150612350) ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 414712917 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_3 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-480891834) ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_4 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 369981083 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_5 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 37274276 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_6 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-200155166) ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_7 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 62139888 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_8 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 363772185 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_9 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 203376044 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_10 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 239394959 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_11 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 4768771 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_12 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 130299654 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_30 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-324132339) ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_31 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 44759235 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_32 (by omega)).C_mul (-(353 : ℤ)))) (TCert.zero 355)))))))))))))))))))))))))).congr D353_dual_ch2_ok
private def D353_dchkZ_ch3 : ℤ⟦X⟧ := C 39433401 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_33)) + (C (-224395176) * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_34)) + (C (-104759802) * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_35)) + (C 49862598 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_36)) + (C 12611424 * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_37)) + (C (-254368515) * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_38)) + (C (-9291228) * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_39)) + (C (-112343265) * (((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_40)) + (C 162848016 * (((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_30)) + (C (-109861050) * (((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_31)) + (C 139678632 * (((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_32)) + (C 55727076 * (((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_33)) + (C (-2223156) * (((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_34)) + (C 27739308 * (((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_35)) + (0))))))))))))))
private theorem tcert_D353_dchkZ_ch3 : TCert 355 D353_dchkZ_ch3 D353_dual_ch3 := (TCert.addScale 39433401 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_33 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-224395176) ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_34 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-104759802) ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_35 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 49862598 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_36 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 12611424 ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_37 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-254368515) ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_38 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-9291228) ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_39 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-112343265) ((((tcert_mono tcert_th353_2 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_40 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 162848016 ((((tcert_mono tcert_th353_3 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_30 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-109861050) ((((tcert_mono tcert_th353_3 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_31 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 139678632 ((((tcert_mono tcert_th353_3 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_32 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 55727076 ((((tcert_mono tcert_th353_3 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_33 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale (-2223156) ((((tcert_mono tcert_th353_3 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_34 (by omega)).C_mul (-(353 : ℤ)))) (TCert.addScale 27739308 ((((tcert_mono tcert_th353_3 (by omega)).C_mul (-(353 : ℤ)))).mul ((tcert_mono tcert_th353_35 (by omega)).C_mul (-(353 : ℤ)))) (TCert.zero 355))))))))))))))).congr D353_dual_ch3_ok
private def D353_dchkZ : ℤ⟦X⟧ := ((D353_dchkZ_ch0) + (D353_dchkZ_ch1)) + ((D353_dchkZ_ch2) + (D353_dchkZ_ch3))
private theorem tcert_DT353_0 : TCert 355 D353_dualZ DT353_0_tab := by
  have h := (((tcert_D353_dchkZ_ch0).add (tcert_D353_dchkZ_ch1)).add ((tcert_D353_dchkZ_ch2).add (tcert_D353_dchkZ_ch3))).congr DT353_0_ok
  exact (show D353_dchkZ = D353_dualZ from rfl) ▸ h

private theorem tcert_etaRhs353 : TCert 355 (etaSymZ 353) etaRhs353_tab :=
  (tcert_etaSym (tcert_mono tcert_pent353 (by omega)) (tcert_mono tcert_pentN353 (by omega))).congr etaRhs353_ok

private def bezLhsMF_353 : ModularForm (Γ 353) 12 := (ModularForm.mcast (by norm_num) (U353_raw_fd.form.mul D353_fd.form)) + (ModularForm.mcast (by norm_num) (V353_0_raw_fd.form.mul D353_fd.dual))
private def bezRhsMF_353 : ModularForm (Γ 353) 12 := ((Dbez353 : ℤ) : ℂ) • (etaSymFormN 353 (by norm_num))

private theorem bezout_sturm_353 : bezLhsMF_353 = bezRhsMF_353 := by
  have hw : (Γ 353).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 353
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_353] at hi
  have hiM : i ≤ 355 := le_trans (by simpa using hi) (by norm_num)
  have hzero := ((((tcert_U353_rawZ.mul (tcert_mono tcert_D353Z (by omega)))).add ((tcert_V353_0_rawZ.mul tcert_DT353_0))).sub (tcert_etaRhs353.C_mul Dbez353)).coeff_eq_zero bezout_zero_353 i hiM
  rw [map_sub, sub_eq_zero] at hzero
  have hL : qExpansion 1 bezLhsMF_353 = PowerSeries.map (Int.castRingHom ℂ) ((U353_rawZ * D353Z) + (V353_0_rawZ * (D353_dualZ))) := by
    simp only [bezLhsMF_353, qExpansion_addN, ModularForm.qExpansion_mcast, qExpansion_mul',
      map_add, map_mul, map_U353_rawZ, map_D353Z, map_V353_0_rawZ, map_D353_dualZ]
  have hR : qExpansion 1 bezRhsMF_353 = PowerSeries.map (Int.castRingHom ℂ) (C Dbez353 * (etaSymZ 353)) := by
    rw [bezRhsMF_353, qExpansion_smulN, ← map_etaSymZ 353 (by norm_num), map_mul, PowerSeries.map_C]; simp
  rw [hw, hL, hR, PowerSeries.coeff_map, PowerSeries.coeff_map, hzero]

/-- **Weight-12 Fricke Bézout identity for `353a1`**. -/
theorem bezout_353_eq (τ : ℍ) :
    U353_fd.form τ * D353_fd.form τ + V353_0_fd.form τ * D353_fd.dual τ =
      etaSymFormN 353 (by norm_num) τ := by
  have h := congrFun (congrArg DFunLike.coe bezout_sturm_353) τ
  have hD : ((Dbez353 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr Dbez353_ne_zero
  simp only [bezLhsMF_353, bezRhsMF_353, FunLike.coe_add, FunLike.coe_smul,
    ModularForm.coe_mul, ModularForm.mcast_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul] at h
  simp only [U353_fd, V353_0_fd, FrickeDualMF.smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Rat.cast_inv, Rat.cast_intCast]
  field_simp [hD]; linear_combination h

end

end TauTrack.Level353
