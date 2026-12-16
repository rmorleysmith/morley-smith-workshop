/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Newform353
import TauTrack.Level353.EtaCert353
import TauTrack.Level353.X0353_Raw
import TauTrack.PrimeLevel.PolyTruncExtraBridge
import TauTrack.PrimeLevel.SqrtWeightInstance
import TauTrack.BSDLadder.ThetaParam

/-!
# `X₀(353)` modular parametrisation and weight-20 Weierstrass identity for `353a1`
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup PowerSeries
open TauTrack.Siegel TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker
open TauTrack.BSDLadder.Newform389 (rep)
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom.DeltaFormN
open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge
open TauTrack.HeegnerDenom.WeightTwelve TauTrack.PrimeLevel TauTrack.PrimeLevel.PolyTruncExtraBridge
open scoped MatrixGroups ModularForm

local notation "𝒟" => Derivative.normalizedDerivOfComplex

namespace TauTrack.Level353

noncomputable section

private theorem fact_prime_x0_353 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_x0_353

private abbrev Γ0N_353 : Subgroup (GL (Fin 2) ℝ) := (Gamma0 353).map (mapGL ℝ)

def x0MonZ353_0 : ℤ⟦X⟧ := e4NZ 353
def x0MonFD353_0 : FrickeDualMF 353 4 := (FrickeDualMF.E4N 353)
private theorem map_x0MonZ353_0 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_0 = qExpansion 1 x0MonFD353_0.form := by
  simp only [x0MonZ353_0, x0MonFD353_0, map_e4NZ 353]
  rfl
private theorem tcert_x0Mon353_0 : TCert 591 x0MonZ353_0 x0Mon353_0 :=
  (tcert_mono tcert_e4N_353 (by omega))

def x0MonZ353_1 : ℤ⟦X⟧ := e4Z
def x0MonFD353_1 : FrickeDualMF 353 4 := (FrickeDualMF.E4 353)
private theorem map_x0MonZ353_1 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_1 = qExpansion 1 x0MonFD353_1.form := by
  simp only [x0MonZ353_1, x0MonFD353_1, map_e4Z 353]
  rfl
private theorem tcert_x0Mon353_1 : TCert 591 x0MonZ353_1 x0Mon353_1 :=
  (tcert_mono tcert_e4_353 (by omega))

def x0MonZ353_2 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_0
def x0MonFD353_2 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_0))
private theorem map_x0MonZ353_2 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_2 = qExpansion 1 x0MonFD353_2.form := by
  simp only [x0MonZ353_2, x0MonFD353_2, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_2 : TCert 591 x0MonZ353_2 x0Mon353_2 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).congr x0Mon353_2_ok

def x0MonZ353_3 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_1
def x0MonFD353_3 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_1))
private theorem map_x0MonZ353_3 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_3 = qExpansion 1 x0MonFD353_3.form := by
  simp only [x0MonZ353_3, x0MonFD353_3, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_3 : TCert 591 x0MonZ353_3 x0Mon353_3 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr x0Mon353_3_ok

def x0MonZ353_4 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_2
def x0MonFD353_4 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_2))
private theorem map_x0MonZ353_4 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_4 = qExpansion 1 x0MonFD353_4.form := by
  simp only [x0MonZ353_4, x0MonFD353_4, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_4 : TCert 591 x0MonZ353_4 x0Mon353_4 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr x0Mon353_4_ok

def x0MonZ353_5 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_3
def x0MonFD353_5 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_3))
private theorem map_x0MonZ353_5 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_5 = qExpansion 1 x0MonFD353_5.form := by
  simp only [x0MonZ353_5, x0MonFD353_5, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_5 : TCert 591 x0MonZ353_5 x0Mon353_5 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr x0Mon353_5_ok

def x0MonZ353_6 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_4
def x0MonFD353_6 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_4))
private theorem map_x0MonZ353_6 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_6 = qExpansion 1 x0MonFD353_6.form := by
  simp only [x0MonZ353_6, x0MonFD353_6, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_6 : TCert 591 x0MonZ353_6 x0Mon353_6 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr x0Mon353_6_ok

def x0MonZ353_7 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_5
def x0MonFD353_7 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_5))
private theorem map_x0MonZ353_7 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_7 = qExpansion 1 x0MonFD353_7.form := by
  simp only [x0MonZ353_7, x0MonFD353_7, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_7 : TCert 591 x0MonZ353_7 x0Mon353_7 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr x0Mon353_7_ok

def x0MonZ353_8 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_6
def x0MonFD353_8 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_6))
private theorem map_x0MonZ353_8 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_8 = qExpansion 1 x0MonFD353_8.form := by
  simp only [x0MonZ353_8, x0MonFD353_8, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_8 : TCert 591 x0MonZ353_8 x0Mon353_8 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr x0Mon353_8_ok

def x0MonZ353_9 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_7
def x0MonFD353_9 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_7))
private theorem map_x0MonZ353_9 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_9 = qExpansion 1 x0MonFD353_9.form := by
  simp only [x0MonZ353_9, x0MonFD353_9, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_9 : TCert 591 x0MonZ353_9 x0Mon353_9 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr x0Mon353_9_ok

def x0MonZ353_10 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_8
def x0MonFD353_10 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_8))
private theorem map_x0MonZ353_10 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_10 = qExpansion 1 x0MonFD353_10.form := by
  simp only [x0MonZ353_10, x0MonFD353_10, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_10 : TCert 591 x0MonZ353_10 x0Mon353_10 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr x0Mon353_10_ok

def x0MonZ353_11 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_9
def x0MonFD353_11 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_9))
private theorem map_x0MonZ353_11 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_11 = qExpansion 1 x0MonFD353_11.form := by
  simp only [x0MonZ353_11, x0MonFD353_11, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_11 : TCert 591 x0MonZ353_11 x0Mon353_11 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr x0Mon353_11_ok

def x0MonZ353_12 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_10
def x0MonFD353_12 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_10))
private theorem map_x0MonZ353_12 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_12 = qExpansion 1 x0MonFD353_12.form := by
  simp only [x0MonZ353_12, x0MonFD353_12, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_12 : TCert 591 x0MonZ353_12 x0Mon353_12 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr x0Mon353_12_ok

def x0MonZ353_13 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_11
def x0MonFD353_13 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_11))
private theorem map_x0MonZ353_13 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_13 = qExpansion 1 x0MonFD353_13.form := by
  simp only [x0MonZ353_13, x0MonFD353_13, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_13 : TCert 591 x0MonZ353_13 x0Mon353_13 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr x0Mon353_13_ok

def x0MonZ353_14 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_12
def x0MonFD353_14 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_12))
private theorem map_x0MonZ353_14 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_14 = qExpansion 1 x0MonFD353_14.form := by
  simp only [x0MonZ353_14, x0MonFD353_14, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_14 : TCert 591 x0MonZ353_14 x0Mon353_14 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr x0Mon353_14_ok

def x0MonZ353_15 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_13
def x0MonFD353_15 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_13))
private theorem map_x0MonZ353_15 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_15 = qExpansion 1 x0MonFD353_15.form := by
  simp only [x0MonZ353_15, x0MonFD353_15, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_15 : TCert 591 x0MonZ353_15 x0Mon353_15 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr x0Mon353_15_ok

def x0MonZ353_16 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_14
def x0MonFD353_16 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_14))
private theorem map_x0MonZ353_16 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_16 = qExpansion 1 x0MonFD353_16.form := by
  simp only [x0MonZ353_16, x0MonFD353_16, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_16 : TCert 591 x0MonZ353_16 x0Mon353_16 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr x0Mon353_16_ok

def x0MonZ353_17 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_15
def x0MonFD353_17 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_15))
private theorem map_x0MonZ353_17 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_17 = qExpansion 1 x0MonFD353_17.form := by
  simp only [x0MonZ353_17, x0MonFD353_17, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_17 : TCert 591 x0MonZ353_17 x0Mon353_17 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr x0Mon353_17_ok

def x0MonZ353_18 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_16
def x0MonFD353_18 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_16))
private theorem map_x0MonZ353_18 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_18 = qExpansion 1 x0MonFD353_18.form := by
  simp only [x0MonZ353_18, x0MonFD353_18, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_18 : TCert 591 x0MonZ353_18 x0Mon353_18 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr x0Mon353_18_ok

def x0MonZ353_19 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_17
def x0MonFD353_19 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_17))
private theorem map_x0MonZ353_19 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_19 = qExpansion 1 x0MonFD353_19.form := by
  simp only [x0MonZ353_19, x0MonFD353_19, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_19 : TCert 591 x0MonZ353_19 x0Mon353_19 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr x0Mon353_19_ok

def x0MonZ353_20 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_18
def x0MonFD353_20 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_18))
private theorem map_x0MonZ353_20 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_20 = qExpansion 1 x0MonFD353_20.form := by
  simp only [x0MonZ353_20, x0MonFD353_20, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_20 : TCert 591 x0MonZ353_20 x0Mon353_20 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr x0Mon353_20_ok

def x0MonZ353_21 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_19
def x0MonFD353_21 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_19))
private theorem map_x0MonZ353_21 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_21 = qExpansion 1 x0MonFD353_21.form := by
  simp only [x0MonZ353_21, x0MonFD353_21, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_21 : TCert 591 x0MonZ353_21 x0Mon353_21 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr x0Mon353_21_ok

def x0MonZ353_22 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_20
def x0MonFD353_22 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_20))
private theorem map_x0MonZ353_22 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_22 = qExpansion 1 x0MonFD353_22.form := by
  simp only [x0MonZ353_22, x0MonFD353_22, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_22 : TCert 591 x0MonZ353_22 x0Mon353_22 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr x0Mon353_22_ok

def x0MonZ353_23 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_21
def x0MonFD353_23 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_21))
private theorem map_x0MonZ353_23 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_23 = qExpansion 1 x0MonFD353_23.form := by
  simp only [x0MonZ353_23, x0MonFD353_23, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_23 : TCert 591 x0MonZ353_23 x0Mon353_23 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr x0Mon353_23_ok

def x0MonZ353_24 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_22
def x0MonFD353_24 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_22))
private theorem map_x0MonZ353_24 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_24 = qExpansion 1 x0MonFD353_24.form := by
  simp only [x0MonZ353_24, x0MonFD353_24, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_24 : TCert 591 x0MonZ353_24 x0Mon353_24 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr x0Mon353_24_ok

def x0MonZ353_25 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_23
def x0MonFD353_25 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_23))
private theorem map_x0MonZ353_25 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_25 = qExpansion 1 x0MonFD353_25.form := by
  simp only [x0MonZ353_25, x0MonFD353_25, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_25 : TCert 591 x0MonZ353_25 x0Mon353_25 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr x0Mon353_25_ok

def x0MonZ353_26 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_24
def x0MonFD353_26 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_24))
private theorem map_x0MonZ353_26 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_26 = qExpansion 1 x0MonFD353_26.form := by
  simp only [x0MonZ353_26, x0MonFD353_26, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_26 : TCert 591 x0MonZ353_26 x0Mon353_26 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr x0Mon353_26_ok

def x0MonZ353_27 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_25
def x0MonFD353_27 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_25))
private theorem map_x0MonZ353_27 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_27 = qExpansion 1 x0MonFD353_27.form := by
  simp only [x0MonZ353_27, x0MonFD353_27, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_27 : TCert 591 x0MonZ353_27 x0Mon353_27 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr x0Mon353_27_ok

def x0MonZ353_28 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_26
def x0MonFD353_28 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_26))
private theorem map_x0MonZ353_28 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_28 = qExpansion 1 x0MonFD353_28.form := by
  simp only [x0MonZ353_28, x0MonFD353_28, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_28 : TCert 591 x0MonZ353_28 x0Mon353_28 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr x0Mon353_28_ok

def x0MonZ353_29 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_27
def x0MonFD353_29 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_27))
private theorem map_x0MonZ353_29 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_29 = qExpansion 1 x0MonFD353_29.form := by
  simp only [x0MonZ353_29, x0MonFD353_29, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_29 : TCert 591 x0MonZ353_29 x0Mon353_29 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr x0Mon353_29_ok

def x0MonZ353_30 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_28
def x0MonFD353_30 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_28))
private theorem map_x0MonZ353_30 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_30 = qExpansion 1 x0MonFD353_30.form := by
  simp only [x0MonZ353_30, x0MonFD353_30, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_30 : TCert 591 x0MonZ353_30 x0Mon353_30 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr x0Mon353_30_ok

def x0MonZ353_31 : ℤ⟦X⟧ := (thetaZ g353_0) * thetaZ g353_29
def x0MonFD353_31 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_0).mul (thFD_353_29))
private theorem map_x0MonZ353_31 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_31 = qExpansion 1 x0MonFD353_31.form := by
  simp only [x0MonZ353_31, x0MonFD353_31, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_31 : TCert 591 x0MonZ353_31 x0Mon353_31 :=
  (((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr x0Mon353_31_ok

def x0MonZ353_32 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_1
def x0MonFD353_32 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_1))
private theorem map_x0MonZ353_32 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_32 = qExpansion 1 x0MonFD353_32.form := by
  simp only [x0MonZ353_32, x0MonFD353_32, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_32 : TCert 591 x0MonZ353_32 x0Mon353_32 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).congr x0Mon353_32_ok

def x0MonZ353_33 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_2
def x0MonFD353_33 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_2))
private theorem map_x0MonZ353_33 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_33 = qExpansion 1 x0MonFD353_33.form := by
  simp only [x0MonZ353_33, x0MonFD353_33, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_33 : TCert 591 x0MonZ353_33 x0Mon353_33 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr x0Mon353_33_ok

def x0MonZ353_34 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_3
def x0MonFD353_34 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_3))
private theorem map_x0MonZ353_34 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_34 = qExpansion 1 x0MonFD353_34.form := by
  simp only [x0MonZ353_34, x0MonFD353_34, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_34 : TCert 591 x0MonZ353_34 x0Mon353_34 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr x0Mon353_34_ok

def x0MonZ353_35 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_4
def x0MonFD353_35 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_4))
private theorem map_x0MonZ353_35 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_35 = qExpansion 1 x0MonFD353_35.form := by
  simp only [x0MonZ353_35, x0MonFD353_35, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_35 : TCert 591 x0MonZ353_35 x0Mon353_35 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr x0Mon353_35_ok

def x0MonZ353_36 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_5
def x0MonFD353_36 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_5))
private theorem map_x0MonZ353_36 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_36 = qExpansion 1 x0MonFD353_36.form := by
  simp only [x0MonZ353_36, x0MonFD353_36, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_36 : TCert 591 x0MonZ353_36 x0Mon353_36 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr x0Mon353_36_ok

def x0MonZ353_37 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_6
def x0MonFD353_37 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_6))
private theorem map_x0MonZ353_37 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_37 = qExpansion 1 x0MonFD353_37.form := by
  simp only [x0MonZ353_37, x0MonFD353_37, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_37 : TCert 591 x0MonZ353_37 x0Mon353_37 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr x0Mon353_37_ok

def x0MonZ353_38 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_7
def x0MonFD353_38 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_7))
private theorem map_x0MonZ353_38 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_38 = qExpansion 1 x0MonFD353_38.form := by
  simp only [x0MonZ353_38, x0MonFD353_38, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_38 : TCert 591 x0MonZ353_38 x0Mon353_38 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr x0Mon353_38_ok

def x0MonZ353_39 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_8
def x0MonFD353_39 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_8))
private theorem map_x0MonZ353_39 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_39 = qExpansion 1 x0MonFD353_39.form := by
  simp only [x0MonZ353_39, x0MonFD353_39, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_39 : TCert 591 x0MonZ353_39 x0Mon353_39 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr x0Mon353_39_ok

def x0MonZ353_40 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_9
def x0MonFD353_40 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_9))
private theorem map_x0MonZ353_40 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_40 = qExpansion 1 x0MonFD353_40.form := by
  simp only [x0MonZ353_40, x0MonFD353_40, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_40 : TCert 591 x0MonZ353_40 x0Mon353_40 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr x0Mon353_40_ok

def x0MonZ353_41 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_10
def x0MonFD353_41 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_10))
private theorem map_x0MonZ353_41 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_41 = qExpansion 1 x0MonFD353_41.form := by
  simp only [x0MonZ353_41, x0MonFD353_41, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_41 : TCert 591 x0MonZ353_41 x0Mon353_41 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr x0Mon353_41_ok

def x0MonZ353_42 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_11
def x0MonFD353_42 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_11))
private theorem map_x0MonZ353_42 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_42 = qExpansion 1 x0MonFD353_42.form := by
  simp only [x0MonZ353_42, x0MonFD353_42, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_42 : TCert 591 x0MonZ353_42 x0Mon353_42 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr x0Mon353_42_ok

def x0MonZ353_43 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_12
def x0MonFD353_43 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_12))
private theorem map_x0MonZ353_43 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_43 = qExpansion 1 x0MonFD353_43.form := by
  simp only [x0MonZ353_43, x0MonFD353_43, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_43 : TCert 591 x0MonZ353_43 x0Mon353_43 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr x0Mon353_43_ok

def x0MonZ353_44 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_13
def x0MonFD353_44 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_13))
private theorem map_x0MonZ353_44 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_44 = qExpansion 1 x0MonFD353_44.form := by
  simp only [x0MonZ353_44, x0MonFD353_44, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_44 : TCert 591 x0MonZ353_44 x0Mon353_44 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr x0Mon353_44_ok

def x0MonZ353_45 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_14
def x0MonFD353_45 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_14))
private theorem map_x0MonZ353_45 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_45 = qExpansion 1 x0MonFD353_45.form := by
  simp only [x0MonZ353_45, x0MonFD353_45, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_45 : TCert 591 x0MonZ353_45 x0Mon353_45 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr x0Mon353_45_ok

def x0MonZ353_46 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_15
def x0MonFD353_46 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_15))
private theorem map_x0MonZ353_46 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_46 = qExpansion 1 x0MonFD353_46.form := by
  simp only [x0MonZ353_46, x0MonFD353_46, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_46 : TCert 591 x0MonZ353_46 x0Mon353_46 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_15 (by omega))).congr x0Mon353_46_ok

def x0MonZ353_47 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_16
def x0MonFD353_47 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_16))
private theorem map_x0MonZ353_47 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_47 = qExpansion 1 x0MonFD353_47.form := by
  simp only [x0MonZ353_47, x0MonFD353_47, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_47 : TCert 591 x0MonZ353_47 x0Mon353_47 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_16 (by omega))).congr x0Mon353_47_ok

def x0MonZ353_48 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_17
def x0MonFD353_48 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_17))
private theorem map_x0MonZ353_48 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_48 = qExpansion 1 x0MonFD353_48.form := by
  simp only [x0MonZ353_48, x0MonFD353_48, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_48 : TCert 591 x0MonZ353_48 x0Mon353_48 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_17 (by omega))).congr x0Mon353_48_ok

def x0MonZ353_49 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_18
def x0MonFD353_49 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_18))
private theorem map_x0MonZ353_49 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_49 = qExpansion 1 x0MonFD353_49.form := by
  simp only [x0MonZ353_49, x0MonFD353_49, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_49 : TCert 591 x0MonZ353_49 x0Mon353_49 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_18 (by omega))).congr x0Mon353_49_ok

def x0MonZ353_50 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_19
def x0MonFD353_50 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_19))
private theorem map_x0MonZ353_50 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_50 = qExpansion 1 x0MonFD353_50.form := by
  simp only [x0MonZ353_50, x0MonFD353_50, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_50 : TCert 591 x0MonZ353_50 x0Mon353_50 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr x0Mon353_50_ok

def x0MonZ353_51 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_20
def x0MonFD353_51 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_20))
private theorem map_x0MonZ353_51 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_51 = qExpansion 1 x0MonFD353_51.form := by
  simp only [x0MonZ353_51, x0MonFD353_51, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_51 : TCert 591 x0MonZ353_51 x0Mon353_51 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr x0Mon353_51_ok

def x0MonZ353_52 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_21
def x0MonFD353_52 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_21))
private theorem map_x0MonZ353_52 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_52 = qExpansion 1 x0MonFD353_52.form := by
  simp only [x0MonZ353_52, x0MonFD353_52, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_52 : TCert 591 x0MonZ353_52 x0Mon353_52 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr x0Mon353_52_ok

def x0MonZ353_53 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_22
def x0MonFD353_53 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_22))
private theorem map_x0MonZ353_53 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_53 = qExpansion 1 x0MonFD353_53.form := by
  simp only [x0MonZ353_53, x0MonFD353_53, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_53 : TCert 591 x0MonZ353_53 x0Mon353_53 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr x0Mon353_53_ok

def x0MonZ353_54 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_23
def x0MonFD353_54 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_23))
private theorem map_x0MonZ353_54 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_54 = qExpansion 1 x0MonFD353_54.form := by
  simp only [x0MonZ353_54, x0MonFD353_54, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_54 : TCert 591 x0MonZ353_54 x0Mon353_54 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr x0Mon353_54_ok

def x0MonZ353_55 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_24
def x0MonFD353_55 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_24))
private theorem map_x0MonZ353_55 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_55 = qExpansion 1 x0MonFD353_55.form := by
  simp only [x0MonZ353_55, x0MonFD353_55, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_55 : TCert 591 x0MonZ353_55 x0Mon353_55 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr x0Mon353_55_ok

def x0MonZ353_56 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_25
def x0MonFD353_56 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_25))
private theorem map_x0MonZ353_56 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_56 = qExpansion 1 x0MonFD353_56.form := by
  simp only [x0MonZ353_56, x0MonFD353_56, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_56 : TCert 591 x0MonZ353_56 x0Mon353_56 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr x0Mon353_56_ok

def x0MonZ353_57 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_26
def x0MonFD353_57 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_26))
private theorem map_x0MonZ353_57 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_57 = qExpansion 1 x0MonFD353_57.form := by
  simp only [x0MonZ353_57, x0MonFD353_57, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_57 : TCert 591 x0MonZ353_57 x0Mon353_57 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr x0Mon353_57_ok

def x0MonZ353_58 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_27
def x0MonFD353_58 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_27))
private theorem map_x0MonZ353_58 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_58 = qExpansion 1 x0MonFD353_58.form := by
  simp only [x0MonZ353_58, x0MonFD353_58, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_58 : TCert 591 x0MonZ353_58 x0Mon353_58 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr x0Mon353_58_ok

def x0MonZ353_59 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_28
def x0MonFD353_59 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_28))
private theorem map_x0MonZ353_59 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_59 = qExpansion 1 x0MonFD353_59.form := by
  simp only [x0MonZ353_59, x0MonFD353_59, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_59 : TCert 591 x0MonZ353_59 x0Mon353_59 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr x0Mon353_59_ok

def x0MonZ353_60 : ℤ⟦X⟧ := (thetaZ g353_1) * thetaZ g353_29
def x0MonFD353_60 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_1).mul (thFD_353_29))
private theorem map_x0MonZ353_60 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_60 = qExpansion 1 x0MonFD353_60.form := by
  simp only [x0MonZ353_60, x0MonFD353_60, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_60 : TCert 591 x0MonZ353_60 x0Mon353_60 :=
  (((tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr x0Mon353_60_ok

def x0MonZ353_61 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_2
def x0MonFD353_61 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_2))
private theorem map_x0MonZ353_61 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_61 = qExpansion 1 x0MonFD353_61.form := by
  simp only [x0MonZ353_61, x0MonFD353_61, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_61 : TCert 591 x0MonZ353_61 x0Mon353_61 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_2 (by omega))).congr x0Mon353_61_ok

def x0MonZ353_62 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_3
def x0MonFD353_62 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_3))
private theorem map_x0MonZ353_62 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_62 = qExpansion 1 x0MonFD353_62.form := by
  simp only [x0MonZ353_62, x0MonFD353_62, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_62 : TCert 591 x0MonZ353_62 x0Mon353_62 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_3 (by omega))).congr x0Mon353_62_ok

def x0MonZ353_63 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_4
def x0MonFD353_63 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_4))
private theorem map_x0MonZ353_63 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_63 = qExpansion 1 x0MonFD353_63.form := by
  simp only [x0MonZ353_63, x0MonFD353_63, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_63 : TCert 591 x0MonZ353_63 x0Mon353_63 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_4 (by omega))).congr x0Mon353_63_ok

def x0MonZ353_64 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_5
def x0MonFD353_64 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_5))
private theorem map_x0MonZ353_64 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_64 = qExpansion 1 x0MonFD353_64.form := by
  simp only [x0MonZ353_64, x0MonFD353_64, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_64 : TCert 591 x0MonZ353_64 x0Mon353_64 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_5 (by omega))).congr x0Mon353_64_ok

def x0MonZ353_65 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_6
def x0MonFD353_65 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_6))
private theorem map_x0MonZ353_65 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_65 = qExpansion 1 x0MonFD353_65.form := by
  simp only [x0MonZ353_65, x0MonFD353_65, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_65 : TCert 591 x0MonZ353_65 x0Mon353_65 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_6 (by omega))).congr x0Mon353_65_ok

def x0MonZ353_66 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_7
def x0MonFD353_66 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_7))
private theorem map_x0MonZ353_66 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_66 = qExpansion 1 x0MonFD353_66.form := by
  simp only [x0MonZ353_66, x0MonFD353_66, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_66 : TCert 591 x0MonZ353_66 x0Mon353_66 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_7 (by omega))).congr x0Mon353_66_ok

def x0MonZ353_67 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_8
def x0MonFD353_67 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_8))
private theorem map_x0MonZ353_67 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_67 = qExpansion 1 x0MonFD353_67.form := by
  simp only [x0MonZ353_67, x0MonFD353_67, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_67 : TCert 591 x0MonZ353_67 x0Mon353_67 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_8 (by omega))).congr x0Mon353_67_ok

def x0MonZ353_68 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_9
def x0MonFD353_68 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_9))
private theorem map_x0MonZ353_68 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_68 = qExpansion 1 x0MonFD353_68.form := by
  simp only [x0MonZ353_68, x0MonFD353_68, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_68 : TCert 591 x0MonZ353_68 x0Mon353_68 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_9 (by omega))).congr x0Mon353_68_ok

def x0MonZ353_69 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_10
def x0MonFD353_69 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_10))
private theorem map_x0MonZ353_69 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_69 = qExpansion 1 x0MonFD353_69.form := by
  simp only [x0MonZ353_69, x0MonFD353_69, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_69 : TCert 591 x0MonZ353_69 x0Mon353_69 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_10 (by omega))).congr x0Mon353_69_ok

def x0MonZ353_70 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_11
def x0MonFD353_70 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_11))
private theorem map_x0MonZ353_70 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_70 = qExpansion 1 x0MonFD353_70.form := by
  simp only [x0MonZ353_70, x0MonFD353_70, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_70 : TCert 591 x0MonZ353_70 x0Mon353_70 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_11 (by omega))).congr x0Mon353_70_ok

def x0MonZ353_71 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_12
def x0MonFD353_71 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_12))
private theorem map_x0MonZ353_71 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_71 = qExpansion 1 x0MonFD353_71.form := by
  simp only [x0MonZ353_71, x0MonFD353_71, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_71 : TCert 591 x0MonZ353_71 x0Mon353_71 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_12 (by omega))).congr x0Mon353_71_ok

def x0MonZ353_72 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_19
def x0MonFD353_72 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_19))
private theorem map_x0MonZ353_72 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_72 = qExpansion 1 x0MonFD353_72.form := by
  simp only [x0MonZ353_72, x0MonFD353_72, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_72 : TCert 591 x0MonZ353_72 x0Mon353_72 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr x0Mon353_72_ok

def x0MonZ353_73 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_20
def x0MonFD353_73 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_20))
private theorem map_x0MonZ353_73 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_73 = qExpansion 1 x0MonFD353_73.form := by
  simp only [x0MonZ353_73, x0MonFD353_73, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_73 : TCert 591 x0MonZ353_73 x0Mon353_73 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr x0Mon353_73_ok

def x0MonZ353_74 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_21
def x0MonFD353_74 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_21))
private theorem map_x0MonZ353_74 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_74 = qExpansion 1 x0MonFD353_74.form := by
  simp only [x0MonZ353_74, x0MonFD353_74, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_74 : TCert 591 x0MonZ353_74 x0Mon353_74 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr x0Mon353_74_ok

def x0MonZ353_75 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_22
def x0MonFD353_75 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_22))
private theorem map_x0MonZ353_75 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_75 = qExpansion 1 x0MonFD353_75.form := by
  simp only [x0MonZ353_75, x0MonFD353_75, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_75 : TCert 591 x0MonZ353_75 x0Mon353_75 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr x0Mon353_75_ok

def x0MonZ353_76 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_23
def x0MonFD353_76 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_23))
private theorem map_x0MonZ353_76 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_76 = qExpansion 1 x0MonFD353_76.form := by
  simp only [x0MonZ353_76, x0MonFD353_76, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_76 : TCert 591 x0MonZ353_76 x0Mon353_76 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr x0Mon353_76_ok

def x0MonZ353_77 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_24
def x0MonFD353_77 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_24))
private theorem map_x0MonZ353_77 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_77 = qExpansion 1 x0MonFD353_77.form := by
  simp only [x0MonZ353_77, x0MonFD353_77, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_77 : TCert 591 x0MonZ353_77 x0Mon353_77 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr x0Mon353_77_ok

def x0MonZ353_78 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_25
def x0MonFD353_78 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_25))
private theorem map_x0MonZ353_78 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_78 = qExpansion 1 x0MonFD353_78.form := by
  simp only [x0MonZ353_78, x0MonFD353_78, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_78 : TCert 591 x0MonZ353_78 x0Mon353_78 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr x0Mon353_78_ok

def x0MonZ353_79 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_26
def x0MonFD353_79 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_26))
private theorem map_x0MonZ353_79 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_79 = qExpansion 1 x0MonFD353_79.form := by
  simp only [x0MonZ353_79, x0MonFD353_79, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_79 : TCert 591 x0MonZ353_79 x0Mon353_79 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr x0Mon353_79_ok

def x0MonZ353_80 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_27
def x0MonFD353_80 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_27))
private theorem map_x0MonZ353_80 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_80 = qExpansion 1 x0MonFD353_80.form := by
  simp only [x0MonZ353_80, x0MonFD353_80, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_80 : TCert 591 x0MonZ353_80 x0Mon353_80 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr x0Mon353_80_ok

def x0MonZ353_81 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_28
def x0MonFD353_81 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_28))
private theorem map_x0MonZ353_81 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_81 = qExpansion 1 x0MonFD353_81.form := by
  simp only [x0MonZ353_81, x0MonFD353_81, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_81 : TCert 591 x0MonZ353_81 x0Mon353_81 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr x0Mon353_81_ok

def x0MonZ353_82 : ℤ⟦X⟧ := (thetaZ g353_2) * thetaZ g353_29
def x0MonFD353_82 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_2).mul (thFD_353_29))
private theorem map_x0MonZ353_82 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_82 = qExpansion 1 x0MonFD353_82.form := by
  simp only [x0MonZ353_82, x0MonFD353_82, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_82 : TCert 591 x0MonZ353_82 x0Mon353_82 :=
  (((tcert_mono tcert_th353_2 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr x0Mon353_82_ok

def x0MonZ353_83 : ℤ⟦X⟧ := (thetaZ g353_3) * thetaZ g353_19
def x0MonFD353_83 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_3).mul (thFD_353_19))
private theorem map_x0MonZ353_83 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_83 = qExpansion 1 x0MonFD353_83.form := by
  simp only [x0MonZ353_83, x0MonFD353_83, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_83 : TCert 591 x0MonZ353_83 x0Mon353_83 :=
  (((tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr x0Mon353_83_ok

def x0MonZ353_84 : ℤ⟦X⟧ := (thetaZ g353_3) * thetaZ g353_20
def x0MonFD353_84 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_3).mul (thFD_353_20))
private theorem map_x0MonZ353_84 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_84 = qExpansion 1 x0MonFD353_84.form := by
  simp only [x0MonZ353_84, x0MonFD353_84, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_84 : TCert 591 x0MonZ353_84 x0Mon353_84 :=
  (((tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr x0Mon353_84_ok

def x0MonZ353_85 : ℤ⟦X⟧ := (thetaZ g353_3) * thetaZ g353_21
def x0MonFD353_85 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_3).mul (thFD_353_21))
private theorem map_x0MonZ353_85 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_85 = qExpansion 1 x0MonFD353_85.form := by
  simp only [x0MonZ353_85, x0MonFD353_85, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_85 : TCert 591 x0MonZ353_85 x0Mon353_85 :=
  (((tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr x0Mon353_85_ok

def x0MonZ353_86 : ℤ⟦X⟧ := (thetaZ g353_3) * thetaZ g353_22
def x0MonFD353_86 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_3).mul (thFD_353_22))
private theorem map_x0MonZ353_86 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_86 = qExpansion 1 x0MonFD353_86.form := by
  simp only [x0MonZ353_86, x0MonFD353_86, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_86 : TCert 591 x0MonZ353_86 x0Mon353_86 :=
  (((tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr x0Mon353_86_ok

def x0MonZ353_87 : ℤ⟦X⟧ := (thetaZ g353_3) * thetaZ g353_23
def x0MonFD353_87 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_3).mul (thFD_353_23))
private theorem map_x0MonZ353_87 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_87 = qExpansion 1 x0MonFD353_87.form := by
  simp only [x0MonZ353_87, x0MonFD353_87, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_87 : TCert 591 x0MonZ353_87 x0Mon353_87 :=
  (((tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr x0Mon353_87_ok

def x0MonZ353_88 : ℤ⟦X⟧ := (thetaZ g353_3) * thetaZ g353_24
def x0MonFD353_88 : FrickeDualMF 353 4 := FrickeDualMF.mcast (by norm_num) ((thFD_353_3).mul (thFD_353_24))
private theorem map_x0MonZ353_88 : PowerSeries.map (Int.castRingHom ℂ) x0MonZ353_88 = qExpansion 1 x0MonFD353_88.form := by
  simp only [x0MonZ353_88, x0MonFD353_88, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
  rfl
private theorem tcert_x0Mon353_88 : TCert 591 x0MonZ353_88 x0Mon353_88 :=
  (((tcert_mono tcert_th353_3 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr x0Mon353_88_ok

private lemma map_C_rat (n : ℤ) : PowerSeries.map (Int.castRingHom ℂ) (C n) = C ((n : ℚ) : ℂ) := by
  rw [PowerSeries.map_C]; simp
private lemma map_C_int (n : ℤ) : PowerSeries.map (Int.castRingHom ℂ) (C n) = C (n : ℂ) := by
  rw [PowerSeries.map_C]; simp

private def D353Z_ch0 : ℤ⟦X⟧ := C (-400119499) * x0MonZ353_0 + (C (-7261) * x0MonZ353_1 + (C (-149119243) * x0MonZ353_2 + (C (-167703357) * x0MonZ353_3 + (C 58147601 * x0MonZ353_4 + (C (-235734660) * x0MonZ353_5 + (C 158455220 * x0MonZ353_6 + (C (-407784899) * x0MonZ353_7 + (C 33931972 * x0MonZ353_8 + (C 200963000 * x0MonZ353_9 + (C (-153229558) * x0MonZ353_10 + (C 114865609 * x0MonZ353_11 + (C 12841636 * x0MonZ353_12 + (C (-55329535) * x0MonZ353_13 + (C 225206348 * x0MonZ353_14 + (C 52698965 * x0MonZ353_15 + (C 92622865 * x0MonZ353_16 + (C 37596010 * x0MonZ353_17 + (C (-82022136) * x0MonZ353_18 + (C (-29481118) * x0MonZ353_19 + (C 247336037 * x0MonZ353_20 + (C 376877358 * x0MonZ353_21 + (C 206089863 * x0MonZ353_22 + (C 97481601 * x0MonZ353_23 + (C 104888628 * x0MonZ353_24 + (0)))))))))))))))))))))))))
private def D353FD_ch0 : FrickeDualMF 353 4 := ((((FrickeDualMF.smul (((-400119499) : ℤ) : ℚ) x0MonFD353_0).add ((FrickeDualMF.smul (((-7261) : ℤ) : ℚ) x0MonFD353_1).add (FrickeDualMF.smul (((-149119243) : ℤ) : ℚ) x0MonFD353_2))).add ((FrickeDualMF.smul (((-167703357) : ℤ) : ℚ) x0MonFD353_3).add ((FrickeDualMF.smul ((58147601 : ℤ) : ℚ) x0MonFD353_4).add (FrickeDualMF.smul (((-235734660) : ℤ) : ℚ) x0MonFD353_5)))).add (((FrickeDualMF.smul ((158455220 : ℤ) : ℚ) x0MonFD353_6).add ((FrickeDualMF.smul (((-407784899) : ℤ) : ℚ) x0MonFD353_7).add (FrickeDualMF.smul ((33931972 : ℤ) : ℚ) x0MonFD353_8))).add ((FrickeDualMF.smul ((200963000 : ℤ) : ℚ) x0MonFD353_9).add ((FrickeDualMF.smul (((-153229558) : ℤ) : ℚ) x0MonFD353_10).add (FrickeDualMF.smul ((114865609 : ℤ) : ℚ) x0MonFD353_11))))).add ((((FrickeDualMF.smul ((12841636 : ℤ) : ℚ) x0MonFD353_12).add ((FrickeDualMF.smul (((-55329535) : ℤ) : ℚ) x0MonFD353_13).add (FrickeDualMF.smul ((225206348 : ℤ) : ℚ) x0MonFD353_14))).add ((FrickeDualMF.smul ((52698965 : ℤ) : ℚ) x0MonFD353_15).add ((FrickeDualMF.smul ((92622865 : ℤ) : ℚ) x0MonFD353_16).add (FrickeDualMF.smul ((37596010 : ℤ) : ℚ) x0MonFD353_17)))).add (((FrickeDualMF.smul (((-82022136) : ℤ) : ℚ) x0MonFD353_18).add ((FrickeDualMF.smul (((-29481118) : ℤ) : ℚ) x0MonFD353_19).add (FrickeDualMF.smul ((247336037 : ℤ) : ℚ) x0MonFD353_20))).add (((FrickeDualMF.smul ((376877358 : ℤ) : ℚ) x0MonFD353_21).add (FrickeDualMF.smul ((206089863 : ℤ) : ℚ) x0MonFD353_22)).add ((FrickeDualMF.smul ((97481601 : ℤ) : ℚ) x0MonFD353_23).add (FrickeDualMF.smul ((104888628 : ℤ) : ℚ) x0MonFD353_24)))))
private theorem map_D353Z_ch0 : PowerSeries.map (Int.castRingHom ℂ) D353Z_ch0 = qExpansion 1 D353FD_ch0.form := by
  simp only [D353Z_ch0, D353FD_ch0, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonZ353_0, map_x0MonZ353_1, map_x0MonZ353_2, map_x0MonZ353_3, map_x0MonZ353_4, map_x0MonZ353_5, map_x0MonZ353_6, map_x0MonZ353_7, map_x0MonZ353_8, map_x0MonZ353_9, map_x0MonZ353_10, map_x0MonZ353_11, map_x0MonZ353_12, map_x0MonZ353_13, map_x0MonZ353_14, map_x0MonZ353_15, map_x0MonZ353_16, map_x0MonZ353_17, map_x0MonZ353_18, map_x0MonZ353_19, map_x0MonZ353_20, map_x0MonZ353_21, map_x0MonZ353_22, map_x0MonZ353_23, map_x0MonZ353_24]
  abel
private theorem tcert_D353Z_ch0 : TCert 591 D353Z_ch0 D353_ch0 := (TCert.addScale (-400119499) tcert_x0Mon353_0 (TCert.addScale (-7261) tcert_x0Mon353_1 (TCert.addScale (-149119243) tcert_x0Mon353_2 (TCert.addScale (-167703357) tcert_x0Mon353_3 (TCert.addScale 58147601 tcert_x0Mon353_4 (TCert.addScale (-235734660) tcert_x0Mon353_5 (TCert.addScale 158455220 tcert_x0Mon353_6 (TCert.addScale (-407784899) tcert_x0Mon353_7 (TCert.addScale 33931972 tcert_x0Mon353_8 (TCert.addScale 200963000 tcert_x0Mon353_9 (TCert.addScale (-153229558) tcert_x0Mon353_10 (TCert.addScale 114865609 tcert_x0Mon353_11 (TCert.addScale 12841636 tcert_x0Mon353_12 (TCert.addScale (-55329535) tcert_x0Mon353_13 (TCert.addScale 225206348 tcert_x0Mon353_14 (TCert.addScale 52698965 tcert_x0Mon353_15 (TCert.addScale 92622865 tcert_x0Mon353_16 (TCert.addScale 37596010 tcert_x0Mon353_17 (TCert.addScale (-82022136) tcert_x0Mon353_18 (TCert.addScale (-29481118) tcert_x0Mon353_19 (TCert.addScale 247336037 tcert_x0Mon353_20 (TCert.addScale 376877358 tcert_x0Mon353_21 (TCert.addScale 206089863 tcert_x0Mon353_22 (TCert.addScale 97481601 tcert_x0Mon353_23 (TCert.addScale 104888628 tcert_x0Mon353_24 (TCert.zero 591)))))))))))))))))))))))))).congr D353_ch0_ok

private def D353Z_ch1 : ℤ⟦X⟧ := C (-61012800) * x0MonZ353_25 + (C (-82150068) * x0MonZ353_26 + (C (-230503563) * x0MonZ353_27 + (C 11274963 * x0MonZ353_28 + (C (-149614470) * x0MonZ353_29 + (C (-241885752) * x0MonZ353_30 + (C (-193497066) * x0MonZ353_31 + (C 27144092 * x0MonZ353_32 + (C (-207484425) * x0MonZ353_33 + (C (-136799207) * x0MonZ353_34 + (C 139745808 * x0MonZ353_35 + (C 236640490 * x0MonZ353_36 + (C (-11614540) * x0MonZ353_37 + (C (-325686266) * x0MonZ353_38 + (C 503025556 * x0MonZ353_39 + (C (-32590758) * x0MonZ353_40 + (C (-126069482) * x0MonZ353_41 + (C 160959298 * x0MonZ353_42 + (C 102961643 * x0MonZ353_43 + (C 315467303 * x0MonZ353_44 + (C (-175472557) * x0MonZ353_45 + (C (-163888018) * x0MonZ353_46 + (C 216077344 * x0MonZ353_47 + (C (-117026990) * x0MonZ353_48 + (C (-19880785) * x0MonZ353_49 + (0)))))))))))))))))))))))))
private def D353FD_ch1 : FrickeDualMF 353 4 := ((((FrickeDualMF.smul (((-61012800) : ℤ) : ℚ) x0MonFD353_25).add ((FrickeDualMF.smul (((-82150068) : ℤ) : ℚ) x0MonFD353_26).add (FrickeDualMF.smul (((-230503563) : ℤ) : ℚ) x0MonFD353_27))).add ((FrickeDualMF.smul ((11274963 : ℤ) : ℚ) x0MonFD353_28).add ((FrickeDualMF.smul (((-149614470) : ℤ) : ℚ) x0MonFD353_29).add (FrickeDualMF.smul (((-241885752) : ℤ) : ℚ) x0MonFD353_30)))).add (((FrickeDualMF.smul (((-193497066) : ℤ) : ℚ) x0MonFD353_31).add ((FrickeDualMF.smul ((27144092 : ℤ) : ℚ) x0MonFD353_32).add (FrickeDualMF.smul (((-207484425) : ℤ) : ℚ) x0MonFD353_33))).add ((FrickeDualMF.smul (((-136799207) : ℤ) : ℚ) x0MonFD353_34).add ((FrickeDualMF.smul ((139745808 : ℤ) : ℚ) x0MonFD353_35).add (FrickeDualMF.smul ((236640490 : ℤ) : ℚ) x0MonFD353_36))))).add ((((FrickeDualMF.smul (((-11614540) : ℤ) : ℚ) x0MonFD353_37).add ((FrickeDualMF.smul (((-325686266) : ℤ) : ℚ) x0MonFD353_38).add (FrickeDualMF.smul ((503025556 : ℤ) : ℚ) x0MonFD353_39))).add ((FrickeDualMF.smul (((-32590758) : ℤ) : ℚ) x0MonFD353_40).add ((FrickeDualMF.smul (((-126069482) : ℤ) : ℚ) x0MonFD353_41).add (FrickeDualMF.smul ((160959298 : ℤ) : ℚ) x0MonFD353_42)))).add (((FrickeDualMF.smul ((102961643 : ℤ) : ℚ) x0MonFD353_43).add ((FrickeDualMF.smul ((315467303 : ℤ) : ℚ) x0MonFD353_44).add (FrickeDualMF.smul (((-175472557) : ℤ) : ℚ) x0MonFD353_45))).add (((FrickeDualMF.smul (((-163888018) : ℤ) : ℚ) x0MonFD353_46).add (FrickeDualMF.smul ((216077344 : ℤ) : ℚ) x0MonFD353_47)).add ((FrickeDualMF.smul (((-117026990) : ℤ) : ℚ) x0MonFD353_48).add (FrickeDualMF.smul (((-19880785) : ℤ) : ℚ) x0MonFD353_49)))))
private theorem map_D353Z_ch1 : PowerSeries.map (Int.castRingHom ℂ) D353Z_ch1 = qExpansion 1 D353FD_ch1.form := by
  simp only [D353Z_ch1, D353FD_ch1, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonZ353_25, map_x0MonZ353_26, map_x0MonZ353_27, map_x0MonZ353_28, map_x0MonZ353_29, map_x0MonZ353_30, map_x0MonZ353_31, map_x0MonZ353_32, map_x0MonZ353_33, map_x0MonZ353_34, map_x0MonZ353_35, map_x0MonZ353_36, map_x0MonZ353_37, map_x0MonZ353_38, map_x0MonZ353_39, map_x0MonZ353_40, map_x0MonZ353_41, map_x0MonZ353_42, map_x0MonZ353_43, map_x0MonZ353_44, map_x0MonZ353_45, map_x0MonZ353_46, map_x0MonZ353_47, map_x0MonZ353_48, map_x0MonZ353_49]
  abel
private theorem tcert_D353Z_ch1 : TCert 591 D353Z_ch1 D353_ch1 := (TCert.addScale (-61012800) tcert_x0Mon353_25 (TCert.addScale (-82150068) tcert_x0Mon353_26 (TCert.addScale (-230503563) tcert_x0Mon353_27 (TCert.addScale 11274963 tcert_x0Mon353_28 (TCert.addScale (-149614470) tcert_x0Mon353_29 (TCert.addScale (-241885752) tcert_x0Mon353_30 (TCert.addScale (-193497066) tcert_x0Mon353_31 (TCert.addScale 27144092 tcert_x0Mon353_32 (TCert.addScale (-207484425) tcert_x0Mon353_33 (TCert.addScale (-136799207) tcert_x0Mon353_34 (TCert.addScale 139745808 tcert_x0Mon353_35 (TCert.addScale 236640490 tcert_x0Mon353_36 (TCert.addScale (-11614540) tcert_x0Mon353_37 (TCert.addScale (-325686266) tcert_x0Mon353_38 (TCert.addScale 503025556 tcert_x0Mon353_39 (TCert.addScale (-32590758) tcert_x0Mon353_40 (TCert.addScale (-126069482) tcert_x0Mon353_41 (TCert.addScale 160959298 tcert_x0Mon353_42 (TCert.addScale 102961643 tcert_x0Mon353_43 (TCert.addScale 315467303 tcert_x0Mon353_44 (TCert.addScale (-175472557) tcert_x0Mon353_45 (TCert.addScale (-163888018) tcert_x0Mon353_46 (TCert.addScale 216077344 tcert_x0Mon353_47 (TCert.addScale (-117026990) tcert_x0Mon353_48 (TCert.addScale (-19880785) tcert_x0Mon353_49 (TCert.zero 591)))))))))))))))))))))))))).congr D353_ch1_ok

private def D353Z_ch2 : ℤ⟦X⟧ := C 401575668 * x0MonZ353_50 + (C 54569712 * x0MonZ353_51 + (C 83110278 * x0MonZ353_52 + (C 175845693 * x0MonZ353_53 + (C (-354197778) * x0MonZ353_54 + (C 176302296 * x0MonZ353_55 + (C (-181308567) * x0MonZ353_56 + (C 211589709 * x0MonZ353_57 + (C (-489698391) * x0MonZ353_58 + (C (-107860902) * x0MonZ353_59 + (C (-132864501) * x0MonZ353_60 + (C (-150612350) * x0MonZ353_61 + (C 414712917 * x0MonZ353_62 + (C (-480891834) * x0MonZ353_63 + (C 369981083 * x0MonZ353_64 + (C 37274276 * x0MonZ353_65 + (C (-200155166) * x0MonZ353_66 + (C 62139888 * x0MonZ353_67 + (C 363772185 * x0MonZ353_68 + (C 203376044 * x0MonZ353_69 + (C 239394959 * x0MonZ353_70 + (C 4768771 * x0MonZ353_71 + (C 130299654 * x0MonZ353_72 + (C (-324132339) * x0MonZ353_73 + (C 44759235 * x0MonZ353_74 + (0)))))))))))))))))))))))))
private def D353FD_ch2 : FrickeDualMF 353 4 := ((((FrickeDualMF.smul ((401575668 : ℤ) : ℚ) x0MonFD353_50).add ((FrickeDualMF.smul ((54569712 : ℤ) : ℚ) x0MonFD353_51).add (FrickeDualMF.smul ((83110278 : ℤ) : ℚ) x0MonFD353_52))).add ((FrickeDualMF.smul ((175845693 : ℤ) : ℚ) x0MonFD353_53).add ((FrickeDualMF.smul (((-354197778) : ℤ) : ℚ) x0MonFD353_54).add (FrickeDualMF.smul ((176302296 : ℤ) : ℚ) x0MonFD353_55)))).add (((FrickeDualMF.smul (((-181308567) : ℤ) : ℚ) x0MonFD353_56).add ((FrickeDualMF.smul ((211589709 : ℤ) : ℚ) x0MonFD353_57).add (FrickeDualMF.smul (((-489698391) : ℤ) : ℚ) x0MonFD353_58))).add ((FrickeDualMF.smul (((-107860902) : ℤ) : ℚ) x0MonFD353_59).add ((FrickeDualMF.smul (((-132864501) : ℤ) : ℚ) x0MonFD353_60).add (FrickeDualMF.smul (((-150612350) : ℤ) : ℚ) x0MonFD353_61))))).add ((((FrickeDualMF.smul ((414712917 : ℤ) : ℚ) x0MonFD353_62).add ((FrickeDualMF.smul (((-480891834) : ℤ) : ℚ) x0MonFD353_63).add (FrickeDualMF.smul ((369981083 : ℤ) : ℚ) x0MonFD353_64))).add ((FrickeDualMF.smul ((37274276 : ℤ) : ℚ) x0MonFD353_65).add ((FrickeDualMF.smul (((-200155166) : ℤ) : ℚ) x0MonFD353_66).add (FrickeDualMF.smul ((62139888 : ℤ) : ℚ) x0MonFD353_67)))).add (((FrickeDualMF.smul ((363772185 : ℤ) : ℚ) x0MonFD353_68).add ((FrickeDualMF.smul ((203376044 : ℤ) : ℚ) x0MonFD353_69).add (FrickeDualMF.smul ((239394959 : ℤ) : ℚ) x0MonFD353_70))).add (((FrickeDualMF.smul ((4768771 : ℤ) : ℚ) x0MonFD353_71).add (FrickeDualMF.smul ((130299654 : ℤ) : ℚ) x0MonFD353_72)).add ((FrickeDualMF.smul (((-324132339) : ℤ) : ℚ) x0MonFD353_73).add (FrickeDualMF.smul ((44759235 : ℤ) : ℚ) x0MonFD353_74)))))
private theorem map_D353Z_ch2 : PowerSeries.map (Int.castRingHom ℂ) D353Z_ch2 = qExpansion 1 D353FD_ch2.form := by
  simp only [D353Z_ch2, D353FD_ch2, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonZ353_50, map_x0MonZ353_51, map_x0MonZ353_52, map_x0MonZ353_53, map_x0MonZ353_54, map_x0MonZ353_55, map_x0MonZ353_56, map_x0MonZ353_57, map_x0MonZ353_58, map_x0MonZ353_59, map_x0MonZ353_60, map_x0MonZ353_61, map_x0MonZ353_62, map_x0MonZ353_63, map_x0MonZ353_64, map_x0MonZ353_65, map_x0MonZ353_66, map_x0MonZ353_67, map_x0MonZ353_68, map_x0MonZ353_69, map_x0MonZ353_70, map_x0MonZ353_71, map_x0MonZ353_72, map_x0MonZ353_73, map_x0MonZ353_74]
  abel
private theorem tcert_D353Z_ch2 : TCert 591 D353Z_ch2 D353_ch2 := (TCert.addScale 401575668 tcert_x0Mon353_50 (TCert.addScale 54569712 tcert_x0Mon353_51 (TCert.addScale 83110278 tcert_x0Mon353_52 (TCert.addScale 175845693 tcert_x0Mon353_53 (TCert.addScale (-354197778) tcert_x0Mon353_54 (TCert.addScale 176302296 tcert_x0Mon353_55 (TCert.addScale (-181308567) tcert_x0Mon353_56 (TCert.addScale 211589709 tcert_x0Mon353_57 (TCert.addScale (-489698391) tcert_x0Mon353_58 (TCert.addScale (-107860902) tcert_x0Mon353_59 (TCert.addScale (-132864501) tcert_x0Mon353_60 (TCert.addScale (-150612350) tcert_x0Mon353_61 (TCert.addScale 414712917 tcert_x0Mon353_62 (TCert.addScale (-480891834) tcert_x0Mon353_63 (TCert.addScale 369981083 tcert_x0Mon353_64 (TCert.addScale 37274276 tcert_x0Mon353_65 (TCert.addScale (-200155166) tcert_x0Mon353_66 (TCert.addScale 62139888 tcert_x0Mon353_67 (TCert.addScale 363772185 tcert_x0Mon353_68 (TCert.addScale 203376044 tcert_x0Mon353_69 (TCert.addScale 239394959 tcert_x0Mon353_70 (TCert.addScale 4768771 tcert_x0Mon353_71 (TCert.addScale 130299654 tcert_x0Mon353_72 (TCert.addScale (-324132339) tcert_x0Mon353_73 (TCert.addScale 44759235 tcert_x0Mon353_74 (TCert.zero 591)))))))))))))))))))))))))).congr D353_ch2_ok

private def D353Z_ch3 : ℤ⟦X⟧ := C 39433401 * x0MonZ353_75 + (C (-224395176) * x0MonZ353_76 + (C (-104759802) * x0MonZ353_77 + (C 49862598 * x0MonZ353_78 + (C 12611424 * x0MonZ353_79 + (C (-254368515) * x0MonZ353_80 + (C (-9291228) * x0MonZ353_81 + (C (-112343265) * x0MonZ353_82 + (C 162848016 * x0MonZ353_83 + (C (-109861050) * x0MonZ353_84 + (C 139678632 * x0MonZ353_85 + (C 55727076 * x0MonZ353_86 + (C (-2223156) * x0MonZ353_87 + (C 27739308 * x0MonZ353_88 + (0))))))))))))))
private def D353FD_ch3 : FrickeDualMF 353 4 := (((FrickeDualMF.smul ((39433401 : ℤ) : ℚ) x0MonFD353_75).add ((FrickeDualMF.smul (((-224395176) : ℤ) : ℚ) x0MonFD353_76).add (FrickeDualMF.smul (((-104759802) : ℤ) : ℚ) x0MonFD353_77))).add (((FrickeDualMF.smul ((49862598 : ℤ) : ℚ) x0MonFD353_78).add (FrickeDualMF.smul ((12611424 : ℤ) : ℚ) x0MonFD353_79)).add ((FrickeDualMF.smul (((-254368515) : ℤ) : ℚ) x0MonFD353_80).add (FrickeDualMF.smul (((-9291228) : ℤ) : ℚ) x0MonFD353_81)))).add (((FrickeDualMF.smul (((-112343265) : ℤ) : ℚ) x0MonFD353_82).add ((FrickeDualMF.smul ((162848016 : ℤ) : ℚ) x0MonFD353_83).add (FrickeDualMF.smul (((-109861050) : ℤ) : ℚ) x0MonFD353_84))).add (((FrickeDualMF.smul ((139678632 : ℤ) : ℚ) x0MonFD353_85).add (FrickeDualMF.smul ((55727076 : ℤ) : ℚ) x0MonFD353_86)).add ((FrickeDualMF.smul (((-2223156) : ℤ) : ℚ) x0MonFD353_87).add (FrickeDualMF.smul ((27739308 : ℤ) : ℚ) x0MonFD353_88))))
private theorem map_D353Z_ch3 : PowerSeries.map (Int.castRingHom ℂ) D353Z_ch3 = qExpansion 1 D353FD_ch3.form := by
  simp only [D353Z_ch3, D353FD_ch3, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonZ353_75, map_x0MonZ353_76, map_x0MonZ353_77, map_x0MonZ353_78, map_x0MonZ353_79, map_x0MonZ353_80, map_x0MonZ353_81, map_x0MonZ353_82, map_x0MonZ353_83, map_x0MonZ353_84, map_x0MonZ353_85, map_x0MonZ353_86, map_x0MonZ353_87, map_x0MonZ353_88]
  abel
private theorem tcert_D353Z_ch3 : TCert 591 D353Z_ch3 D353_ch3 := (TCert.addScale 39433401 tcert_x0Mon353_75 (TCert.addScale (-224395176) tcert_x0Mon353_76 (TCert.addScale (-104759802) tcert_x0Mon353_77 (TCert.addScale 49862598 tcert_x0Mon353_78 (TCert.addScale 12611424 tcert_x0Mon353_79 (TCert.addScale (-254368515) tcert_x0Mon353_80 (TCert.addScale (-9291228) tcert_x0Mon353_81 (TCert.addScale (-112343265) tcert_x0Mon353_82 (TCert.addScale 162848016 tcert_x0Mon353_83 (TCert.addScale (-109861050) tcert_x0Mon353_84 (TCert.addScale 139678632 tcert_x0Mon353_85 (TCert.addScale 55727076 tcert_x0Mon353_86 (TCert.addScale (-2223156) tcert_x0Mon353_87 (TCert.addScale 27739308 tcert_x0Mon353_88 (TCert.zero 591))))))))))))))).congr D353_ch3_ok

def D353Z : ℤ⟦X⟧ := ((D353Z_ch0) + (D353Z_ch1)) + ((D353Z_ch2) + (D353Z_ch3))
def D353_fd : FrickeDualMF 353 4 := ((D353FD_ch0).add (D353FD_ch1)).add ((D353FD_ch2).add (D353FD_ch3))
abbrev D353MF : ModularForm Γ0N_353 4 := D353_fd.form
theorem map_D353Z : PowerSeries.map (Int.castRingHom ℂ) D353Z = qExpansion 1 D353MF := by
  simp only [D353Z, D353MF, D353_fd, FrickeDualMF.add, map_add, qExpansion_addN,
    map_D353Z_ch0, map_D353Z_ch1, map_D353Z_ch2, map_D353Z_ch3]
theorem tcert_D353Z : TCert 591 D353Z D353_tab := (((tcert_D353Z_ch0).add (tcert_D353Z_ch1)).add ((tcert_D353Z_ch2).add (tcert_D353Z_ch3))).congr D353_tab_ok

private def A353Z_ch0 : ℤ⟦X⟧ := C (-1675492614) * x0MonZ353_0 + (C 3654 * x0MonZ353_1 + (C (-16954349) * x0MonZ353_2 + (C (-131530068) * x0MonZ353_3 + (C 392701041 * x0MonZ353_4 + (C 263316930 * x0MonZ353_5 + (C (-26968913) * x0MonZ353_6 + (C 721524307 * x0MonZ353_7 + (C 230656113 * x0MonZ353_8 + (C 713327474 * x0MonZ353_9 + (C (-49625417) * x0MonZ353_10 + (C (-236246140) * x0MonZ353_11 + (C 7612461 * x0MonZ353_12 + (C (-11495273) * x0MonZ353_13 + (C 187402137 * x0MonZ353_14 + (C (-125423540) * x0MonZ353_15 + (C (-163212085) * x0MonZ353_16 + (C 46836751 * x0MonZ353_17 + (C (-42674966) * x0MonZ353_18 + (C 433012955 * x0MonZ353_19 + (C 182357389 * x0MonZ353_20 + (C (-868369659) * x0MonZ353_21 + (C 71129541 * x0MonZ353_22 + (C (-93015183) * x0MonZ353_23 + (C 197579235 * x0MonZ353_24 + (0)))))))))))))))))))))))))
private def A353FD_ch0 : FrickeDualMF 353 4 := ((((FrickeDualMF.smul (((-1675492614) : ℤ) : ℚ) x0MonFD353_0).add ((FrickeDualMF.smul ((3654 : ℤ) : ℚ) x0MonFD353_1).add (FrickeDualMF.smul (((-16954349) : ℤ) : ℚ) x0MonFD353_2))).add ((FrickeDualMF.smul (((-131530068) : ℤ) : ℚ) x0MonFD353_3).add ((FrickeDualMF.smul ((392701041 : ℤ) : ℚ) x0MonFD353_4).add (FrickeDualMF.smul ((263316930 : ℤ) : ℚ) x0MonFD353_5)))).add (((FrickeDualMF.smul (((-26968913) : ℤ) : ℚ) x0MonFD353_6).add ((FrickeDualMF.smul ((721524307 : ℤ) : ℚ) x0MonFD353_7).add (FrickeDualMF.smul ((230656113 : ℤ) : ℚ) x0MonFD353_8))).add ((FrickeDualMF.smul ((713327474 : ℤ) : ℚ) x0MonFD353_9).add ((FrickeDualMF.smul (((-49625417) : ℤ) : ℚ) x0MonFD353_10).add (FrickeDualMF.smul (((-236246140) : ℤ) : ℚ) x0MonFD353_11))))).add ((((FrickeDualMF.smul ((7612461 : ℤ) : ℚ) x0MonFD353_12).add ((FrickeDualMF.smul (((-11495273) : ℤ) : ℚ) x0MonFD353_13).add (FrickeDualMF.smul ((187402137 : ℤ) : ℚ) x0MonFD353_14))).add ((FrickeDualMF.smul (((-125423540) : ℤ) : ℚ) x0MonFD353_15).add ((FrickeDualMF.smul (((-163212085) : ℤ) : ℚ) x0MonFD353_16).add (FrickeDualMF.smul ((46836751 : ℤ) : ℚ) x0MonFD353_17)))).add (((FrickeDualMF.smul (((-42674966) : ℤ) : ℚ) x0MonFD353_18).add ((FrickeDualMF.smul ((433012955 : ℤ) : ℚ) x0MonFD353_19).add (FrickeDualMF.smul ((182357389 : ℤ) : ℚ) x0MonFD353_20))).add (((FrickeDualMF.smul (((-868369659) : ℤ) : ℚ) x0MonFD353_21).add (FrickeDualMF.smul ((71129541 : ℤ) : ℚ) x0MonFD353_22)).add ((FrickeDualMF.smul (((-93015183) : ℤ) : ℚ) x0MonFD353_23).add (FrickeDualMF.smul ((197579235 : ℤ) : ℚ) x0MonFD353_24)))))
private theorem map_A353Z_ch0 : PowerSeries.map (Int.castRingHom ℂ) A353Z_ch0 = qExpansion 1 A353FD_ch0.form := by
  simp only [A353Z_ch0, A353FD_ch0, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonZ353_0, map_x0MonZ353_1, map_x0MonZ353_2, map_x0MonZ353_3, map_x0MonZ353_4, map_x0MonZ353_5, map_x0MonZ353_6, map_x0MonZ353_7, map_x0MonZ353_8, map_x0MonZ353_9, map_x0MonZ353_10, map_x0MonZ353_11, map_x0MonZ353_12, map_x0MonZ353_13, map_x0MonZ353_14, map_x0MonZ353_15, map_x0MonZ353_16, map_x0MonZ353_17, map_x0MonZ353_18, map_x0MonZ353_19, map_x0MonZ353_20, map_x0MonZ353_21, map_x0MonZ353_22, map_x0MonZ353_23, map_x0MonZ353_24]
  abel
private theorem tcert_A353Z_ch0 : TCert 591 A353Z_ch0 A353_ch0 := (TCert.addScale (-1675492614) tcert_x0Mon353_0 (TCert.addScale 3654 tcert_x0Mon353_1 (TCert.addScale (-16954349) tcert_x0Mon353_2 (TCert.addScale (-131530068) tcert_x0Mon353_3 (TCert.addScale 392701041 tcert_x0Mon353_4 (TCert.addScale 263316930 tcert_x0Mon353_5 (TCert.addScale (-26968913) tcert_x0Mon353_6 (TCert.addScale 721524307 tcert_x0Mon353_7 (TCert.addScale 230656113 tcert_x0Mon353_8 (TCert.addScale 713327474 tcert_x0Mon353_9 (TCert.addScale (-49625417) tcert_x0Mon353_10 (TCert.addScale (-236246140) tcert_x0Mon353_11 (TCert.addScale 7612461 tcert_x0Mon353_12 (TCert.addScale (-11495273) tcert_x0Mon353_13 (TCert.addScale 187402137 tcert_x0Mon353_14 (TCert.addScale (-125423540) tcert_x0Mon353_15 (TCert.addScale (-163212085) tcert_x0Mon353_16 (TCert.addScale 46836751 tcert_x0Mon353_17 (TCert.addScale (-42674966) tcert_x0Mon353_18 (TCert.addScale 433012955 tcert_x0Mon353_19 (TCert.addScale 182357389 tcert_x0Mon353_20 (TCert.addScale (-868369659) tcert_x0Mon353_21 (TCert.addScale 71129541 tcert_x0Mon353_22 (TCert.addScale (-93015183) tcert_x0Mon353_23 (TCert.addScale 197579235 tcert_x0Mon353_24 (TCert.zero 591)))))))))))))))))))))))))).congr A353_ch0_ok

private def A353Z_ch1 : ℤ⟦X⟧ := C 223219452 * x0MonZ353_25 + (C (-173345673) * x0MonZ353_26 + (C (-26392332) * x0MonZ353_27 + (C (-492664455) * x0MonZ353_28 + (C (-141015207) * x0MonZ353_29 + (C 527812341 * x0MonZ353_30 + (C (-64650192) * x0MonZ353_31 + (C (-202517347) * x0MonZ353_32 + (C (-30327595) * x0MonZ353_33 + (C 219008957 * x0MonZ353_34 + (C 421289258 * x0MonZ353_35 + (C 91233204 * x0MonZ353_36 + (C 725633933 * x0MonZ353_37 + (C 228337836 * x0MonZ353_38 + (C 384172940 * x0MonZ353_39 + (C (-36726046) * x0MonZ353_40 + (C 375666536 * x0MonZ353_41 + (C 42309303 * x0MonZ353_42 + (C 400315795 * x0MonZ353_43 + (C (-254383698) * x0MonZ353_44 + (C 129341629 * x0MonZ353_45 + (C (-117840293) * x0MonZ353_46 + (C 314303368 * x0MonZ353_47 + (C 1186870307 * x0MonZ353_48 + (C 403578399 * x0MonZ353_49 + (0)))))))))))))))))))))))))
private def A353FD_ch1 : FrickeDualMF 353 4 := ((((FrickeDualMF.smul ((223219452 : ℤ) : ℚ) x0MonFD353_25).add ((FrickeDualMF.smul (((-173345673) : ℤ) : ℚ) x0MonFD353_26).add (FrickeDualMF.smul (((-26392332) : ℤ) : ℚ) x0MonFD353_27))).add ((FrickeDualMF.smul (((-492664455) : ℤ) : ℚ) x0MonFD353_28).add ((FrickeDualMF.smul (((-141015207) : ℤ) : ℚ) x0MonFD353_29).add (FrickeDualMF.smul ((527812341 : ℤ) : ℚ) x0MonFD353_30)))).add (((FrickeDualMF.smul (((-64650192) : ℤ) : ℚ) x0MonFD353_31).add ((FrickeDualMF.smul (((-202517347) : ℤ) : ℚ) x0MonFD353_32).add (FrickeDualMF.smul (((-30327595) : ℤ) : ℚ) x0MonFD353_33))).add ((FrickeDualMF.smul ((219008957 : ℤ) : ℚ) x0MonFD353_34).add ((FrickeDualMF.smul ((421289258 : ℤ) : ℚ) x0MonFD353_35).add (FrickeDualMF.smul ((91233204 : ℤ) : ℚ) x0MonFD353_36))))).add ((((FrickeDualMF.smul ((725633933 : ℤ) : ℚ) x0MonFD353_37).add ((FrickeDualMF.smul ((228337836 : ℤ) : ℚ) x0MonFD353_38).add (FrickeDualMF.smul ((384172940 : ℤ) : ℚ) x0MonFD353_39))).add ((FrickeDualMF.smul (((-36726046) : ℤ) : ℚ) x0MonFD353_40).add ((FrickeDualMF.smul ((375666536 : ℤ) : ℚ) x0MonFD353_41).add (FrickeDualMF.smul ((42309303 : ℤ) : ℚ) x0MonFD353_42)))).add (((FrickeDualMF.smul ((400315795 : ℤ) : ℚ) x0MonFD353_43).add ((FrickeDualMF.smul (((-254383698) : ℤ) : ℚ) x0MonFD353_44).add (FrickeDualMF.smul ((129341629 : ℤ) : ℚ) x0MonFD353_45))).add (((FrickeDualMF.smul (((-117840293) : ℤ) : ℚ) x0MonFD353_46).add (FrickeDualMF.smul ((314303368 : ℤ) : ℚ) x0MonFD353_47)).add ((FrickeDualMF.smul ((1186870307 : ℤ) : ℚ) x0MonFD353_48).add (FrickeDualMF.smul ((403578399 : ℤ) : ℚ) x0MonFD353_49)))))
private theorem map_A353Z_ch1 : PowerSeries.map (Int.castRingHom ℂ) A353Z_ch1 = qExpansion 1 A353FD_ch1.form := by
  simp only [A353Z_ch1, A353FD_ch1, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonZ353_25, map_x0MonZ353_26, map_x0MonZ353_27, map_x0MonZ353_28, map_x0MonZ353_29, map_x0MonZ353_30, map_x0MonZ353_31, map_x0MonZ353_32, map_x0MonZ353_33, map_x0MonZ353_34, map_x0MonZ353_35, map_x0MonZ353_36, map_x0MonZ353_37, map_x0MonZ353_38, map_x0MonZ353_39, map_x0MonZ353_40, map_x0MonZ353_41, map_x0MonZ353_42, map_x0MonZ353_43, map_x0MonZ353_44, map_x0MonZ353_45, map_x0MonZ353_46, map_x0MonZ353_47, map_x0MonZ353_48, map_x0MonZ353_49]
  abel
private theorem tcert_A353Z_ch1 : TCert 591 A353Z_ch1 A353_ch1 := (TCert.addScale 223219452 tcert_x0Mon353_25 (TCert.addScale (-173345673) tcert_x0Mon353_26 (TCert.addScale (-26392332) tcert_x0Mon353_27 (TCert.addScale (-492664455) tcert_x0Mon353_28 (TCert.addScale (-141015207) tcert_x0Mon353_29 (TCert.addScale 527812341 tcert_x0Mon353_30 (TCert.addScale (-64650192) tcert_x0Mon353_31 (TCert.addScale (-202517347) tcert_x0Mon353_32 (TCert.addScale (-30327595) tcert_x0Mon353_33 (TCert.addScale 219008957 tcert_x0Mon353_34 (TCert.addScale 421289258 tcert_x0Mon353_35 (TCert.addScale 91233204 tcert_x0Mon353_36 (TCert.addScale 725633933 tcert_x0Mon353_37 (TCert.addScale 228337836 tcert_x0Mon353_38 (TCert.addScale 384172940 tcert_x0Mon353_39 (TCert.addScale (-36726046) tcert_x0Mon353_40 (TCert.addScale 375666536 tcert_x0Mon353_41 (TCert.addScale 42309303 tcert_x0Mon353_42 (TCert.addScale 400315795 tcert_x0Mon353_43 (TCert.addScale (-254383698) tcert_x0Mon353_44 (TCert.addScale 129341629 tcert_x0Mon353_45 (TCert.addScale (-117840293) tcert_x0Mon353_46 (TCert.addScale 314303368 tcert_x0Mon353_47 (TCert.addScale 1186870307 tcert_x0Mon353_48 (TCert.addScale 403578399 tcert_x0Mon353_49 (TCert.zero 591)))))))))))))))))))))))))).congr A353_ch1_ok

private def A353Z_ch2 : ℤ⟦X⟧ := C (-980677320) * x0MonZ353_50 + (C 584350485 * x0MonZ353_51 + (C (-381583629) * x0MonZ353_52 + (C (-858094605) * x0MonZ353_53 + (C 476724213 * x0MonZ353_54 + (C 231596055 * x0MonZ353_55 + (C (-106261296) * x0MonZ353_56 + (C (-991423053) * x0MonZ353_57 + (C 750119634 * x0MonZ353_58 + (C (-583823097) * x0MonZ353_59 + (C (-377364924) * x0MonZ353_60 + (C 108999500 * x0MonZ353_61 + (C (-72867895) * x0MonZ353_62 + (C 158533407 * x0MonZ353_63 + (C 127054501 * x0MonZ353_64 + (C (-41116138) * x0MonZ353_65 + (C (-58613042) * x0MonZ353_66 + (C 171362365 * x0MonZ353_67 + (C 150083682 * x0MonZ353_68 + (C (-34281765) * x0MonZ353_69 + (C 88470888 * x0MonZ353_70 + (C (-67572126) * x0MonZ353_71 + (C (-1035466014) * x0MonZ353_72 + (C (-83415291) * x0MonZ353_73 + (C 90401904 * x0MonZ353_74 + (0)))))))))))))))))))))))))
private def A353FD_ch2 : FrickeDualMF 353 4 := ((((FrickeDualMF.smul (((-980677320) : ℤ) : ℚ) x0MonFD353_50).add ((FrickeDualMF.smul ((584350485 : ℤ) : ℚ) x0MonFD353_51).add (FrickeDualMF.smul (((-381583629) : ℤ) : ℚ) x0MonFD353_52))).add ((FrickeDualMF.smul (((-858094605) : ℤ) : ℚ) x0MonFD353_53).add ((FrickeDualMF.smul ((476724213 : ℤ) : ℚ) x0MonFD353_54).add (FrickeDualMF.smul ((231596055 : ℤ) : ℚ) x0MonFD353_55)))).add (((FrickeDualMF.smul (((-106261296) : ℤ) : ℚ) x0MonFD353_56).add ((FrickeDualMF.smul (((-991423053) : ℤ) : ℚ) x0MonFD353_57).add (FrickeDualMF.smul ((750119634 : ℤ) : ℚ) x0MonFD353_58))).add ((FrickeDualMF.smul (((-583823097) : ℤ) : ℚ) x0MonFD353_59).add ((FrickeDualMF.smul (((-377364924) : ℤ) : ℚ) x0MonFD353_60).add (FrickeDualMF.smul ((108999500 : ℤ) : ℚ) x0MonFD353_61))))).add ((((FrickeDualMF.smul (((-72867895) : ℤ) : ℚ) x0MonFD353_62).add ((FrickeDualMF.smul ((158533407 : ℤ) : ℚ) x0MonFD353_63).add (FrickeDualMF.smul ((127054501 : ℤ) : ℚ) x0MonFD353_64))).add ((FrickeDualMF.smul (((-41116138) : ℤ) : ℚ) x0MonFD353_65).add ((FrickeDualMF.smul (((-58613042) : ℤ) : ℚ) x0MonFD353_66).add (FrickeDualMF.smul ((171362365 : ℤ) : ℚ) x0MonFD353_67)))).add (((FrickeDualMF.smul ((150083682 : ℤ) : ℚ) x0MonFD353_68).add ((FrickeDualMF.smul (((-34281765) : ℤ) : ℚ) x0MonFD353_69).add (FrickeDualMF.smul ((88470888 : ℤ) : ℚ) x0MonFD353_70))).add (((FrickeDualMF.smul (((-67572126) : ℤ) : ℚ) x0MonFD353_71).add (FrickeDualMF.smul (((-1035466014) : ℤ) : ℚ) x0MonFD353_72)).add ((FrickeDualMF.smul (((-83415291) : ℤ) : ℚ) x0MonFD353_73).add (FrickeDualMF.smul ((90401904 : ℤ) : ℚ) x0MonFD353_74)))))
private theorem map_A353Z_ch2 : PowerSeries.map (Int.castRingHom ℂ) A353Z_ch2 = qExpansion 1 A353FD_ch2.form := by
  simp only [A353Z_ch2, A353FD_ch2, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonZ353_50, map_x0MonZ353_51, map_x0MonZ353_52, map_x0MonZ353_53, map_x0MonZ353_54, map_x0MonZ353_55, map_x0MonZ353_56, map_x0MonZ353_57, map_x0MonZ353_58, map_x0MonZ353_59, map_x0MonZ353_60, map_x0MonZ353_61, map_x0MonZ353_62, map_x0MonZ353_63, map_x0MonZ353_64, map_x0MonZ353_65, map_x0MonZ353_66, map_x0MonZ353_67, map_x0MonZ353_68, map_x0MonZ353_69, map_x0MonZ353_70, map_x0MonZ353_71, map_x0MonZ353_72, map_x0MonZ353_73, map_x0MonZ353_74]
  abel
private theorem tcert_A353Z_ch2 : TCert 591 A353Z_ch2 A353_ch2 := (TCert.addScale (-980677320) tcert_x0Mon353_50 (TCert.addScale 584350485 tcert_x0Mon353_51 (TCert.addScale (-381583629) tcert_x0Mon353_52 (TCert.addScale (-858094605) tcert_x0Mon353_53 (TCert.addScale 476724213 tcert_x0Mon353_54 (TCert.addScale 231596055 tcert_x0Mon353_55 (TCert.addScale (-106261296) tcert_x0Mon353_56 (TCert.addScale (-991423053) tcert_x0Mon353_57 (TCert.addScale 750119634 tcert_x0Mon353_58 (TCert.addScale (-583823097) tcert_x0Mon353_59 (TCert.addScale (-377364924) tcert_x0Mon353_60 (TCert.addScale 108999500 tcert_x0Mon353_61 (TCert.addScale (-72867895) tcert_x0Mon353_62 (TCert.addScale 158533407 tcert_x0Mon353_63 (TCert.addScale 127054501 tcert_x0Mon353_64 (TCert.addScale (-41116138) tcert_x0Mon353_65 (TCert.addScale (-58613042) tcert_x0Mon353_66 (TCert.addScale 171362365 tcert_x0Mon353_67 (TCert.addScale 150083682 tcert_x0Mon353_68 (TCert.addScale (-34281765) tcert_x0Mon353_69 (TCert.addScale 88470888 tcert_x0Mon353_70 (TCert.addScale (-67572126) tcert_x0Mon353_71 (TCert.addScale (-1035466014) tcert_x0Mon353_72 (TCert.addScale (-83415291) tcert_x0Mon353_73 (TCert.addScale 90401904 tcert_x0Mon353_74 (TCert.zero 591)))))))))))))))))))))))))).congr A353_ch2_ok

private def A353Z_ch3 : ℤ⟦X⟧ := C (-118913661) * x0MonZ353_75 + (C 359069370 * x0MonZ353_76 + (C 150173634 * x0MonZ353_77 + (C 312395112 * x0MonZ353_78 + (C (-853943754) * x0MonZ353_79 + (C 229546527 * x0MonZ353_80 + (C 189224460 * x0MonZ353_81 + (C 624524640 * x0MonZ353_82 + (C (-1794220311) * x0MonZ353_83 + (C (-362904315) * x0MonZ353_84 + (C (-590547738) * x0MonZ353_85 + (C 668105673 * x0MonZ353_86 + (C 182633763 * x0MonZ353_87 + (C (-385943640) * x0MonZ353_88 + (0))))))))))))))
private def A353FD_ch3 : FrickeDualMF 353 4 := (((FrickeDualMF.smul (((-118913661) : ℤ) : ℚ) x0MonFD353_75).add ((FrickeDualMF.smul ((359069370 : ℤ) : ℚ) x0MonFD353_76).add (FrickeDualMF.smul ((150173634 : ℤ) : ℚ) x0MonFD353_77))).add (((FrickeDualMF.smul ((312395112 : ℤ) : ℚ) x0MonFD353_78).add (FrickeDualMF.smul (((-853943754) : ℤ) : ℚ) x0MonFD353_79)).add ((FrickeDualMF.smul ((229546527 : ℤ) : ℚ) x0MonFD353_80).add (FrickeDualMF.smul ((189224460 : ℤ) : ℚ) x0MonFD353_81)))).add (((FrickeDualMF.smul ((624524640 : ℤ) : ℚ) x0MonFD353_82).add ((FrickeDualMF.smul (((-1794220311) : ℤ) : ℚ) x0MonFD353_83).add (FrickeDualMF.smul (((-362904315) : ℤ) : ℚ) x0MonFD353_84))).add (((FrickeDualMF.smul (((-590547738) : ℤ) : ℚ) x0MonFD353_85).add (FrickeDualMF.smul ((668105673 : ℤ) : ℚ) x0MonFD353_86)).add ((FrickeDualMF.smul ((182633763 : ℤ) : ℚ) x0MonFD353_87).add (FrickeDualMF.smul (((-385943640) : ℤ) : ℚ) x0MonFD353_88))))
private theorem map_A353Z_ch3 : PowerSeries.map (Int.castRingHom ℂ) A353Z_ch3 = qExpansion 1 A353FD_ch3.form := by
  simp only [A353Z_ch3, A353FD_ch3, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonZ353_75, map_x0MonZ353_76, map_x0MonZ353_77, map_x0MonZ353_78, map_x0MonZ353_79, map_x0MonZ353_80, map_x0MonZ353_81, map_x0MonZ353_82, map_x0MonZ353_83, map_x0MonZ353_84, map_x0MonZ353_85, map_x0MonZ353_86, map_x0MonZ353_87, map_x0MonZ353_88]
  abel
private theorem tcert_A353Z_ch3 : TCert 591 A353Z_ch3 A353_ch3 := (TCert.addScale (-118913661) tcert_x0Mon353_75 (TCert.addScale 359069370 tcert_x0Mon353_76 (TCert.addScale 150173634 tcert_x0Mon353_77 (TCert.addScale 312395112 tcert_x0Mon353_78 (TCert.addScale (-853943754) tcert_x0Mon353_79 (TCert.addScale 229546527 tcert_x0Mon353_80 (TCert.addScale 189224460 tcert_x0Mon353_81 (TCert.addScale 624524640 tcert_x0Mon353_82 (TCert.addScale (-1794220311) tcert_x0Mon353_83 (TCert.addScale (-362904315) tcert_x0Mon353_84 (TCert.addScale (-590547738) tcert_x0Mon353_85 (TCert.addScale 668105673 tcert_x0Mon353_86 (TCert.addScale 182633763 tcert_x0Mon353_87 (TCert.addScale (-385943640) tcert_x0Mon353_88 (TCert.zero 591))))))))))))))).congr A353_ch3_ok

def A353Z : ℤ⟦X⟧ := ((A353Z_ch0) + (A353Z_ch1)) + ((A353Z_ch2) + (A353Z_ch3))
def A353_fd : FrickeDualMF 353 4 := ((A353FD_ch0).add (A353FD_ch1)).add ((A353FD_ch2).add (A353FD_ch3))
abbrev A353MF : ModularForm Γ0N_353 4 := A353_fd.form
theorem map_A353Z : PowerSeries.map (Int.castRingHom ℂ) A353Z = qExpansion 1 A353MF := by
  simp only [A353Z, A353MF, A353_fd, FrickeDualMF.add, map_add, qExpansion_addN,
    map_A353Z_ch0, map_A353Z_ch1, map_A353Z_ch2, map_A353Z_ch3]
theorem tcert_A353Z : TCert 591 A353Z A353_tab := (((tcert_A353Z_ch0).add (tcert_A353Z_ch1)).add ((tcert_A353Z_ch2).add (tcert_A353Z_ch3))).congr A353_tab_ok

private lemma map_C_negN_353 : PowerSeries.map (Int.castRingHom ℂ) (C (-(353 : ℤ))) = C (((-(353 : ℚ) : ℚ) : ℂ)) := by rw [PowerSeries.map_C]; simp
private lemma map_C_N4_353 : PowerSeries.map (Int.castRingHom ℂ) (C ((353 : ℤ) ^ 4)) = C ((((353 : ℚ) ^ 4 : ℚ) : ℂ)) := by rw [PowerSeries.map_C]; exact congrArg C (by norm_num)
private def x0MonDualZ353_0 : ℤ⟦X⟧ := e4Z
private theorem map_x0MonDualZ353_0 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_0 = qExpansion 1 x0MonFD353_0.dual := by
  simp only [x0MonDualZ353_0, x0MonFD353_0, FrickeDualMF.E4N, map_e4Z 353]
private def x0MonDualZ353_1 : ℤ⟦X⟧ := (C ((353 : ℤ) ^ 4) * e4NZ 353)
private theorem map_x0MonDualZ353_1 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_1 = qExpansion 1 x0MonFD353_1.dual := by
  simp only [x0MonDualZ353_1, x0MonFD353_1, FrickeDualMF.E4, map_mul, map_C_N4_353, qExpansion_smulN, map_e4NZ 353]
  rfl
private def x0MonDualZ353_2 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_0)
private theorem map_x0MonDualZ353_2 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_2 = qExpansion 1 x0MonFD353_2.dual := by
  simp only [x0MonDualZ353_2, x0MonFD353_2, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_3 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_1)
private theorem map_x0MonDualZ353_3 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_3 = qExpansion 1 x0MonFD353_3.dual := by
  simp only [x0MonDualZ353_3, x0MonFD353_3, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_1, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_4 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_2)
private theorem map_x0MonDualZ353_4 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_4 = qExpansion 1 x0MonFD353_4.dual := by
  simp only [x0MonDualZ353_4, x0MonFD353_4, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_2, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_5 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_3)
private theorem map_x0MonDualZ353_5 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_5 = qExpansion 1 x0MonFD353_5.dual := by
  simp only [x0MonDualZ353_5, x0MonFD353_5, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_3, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_6 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_4)
private theorem map_x0MonDualZ353_6 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_6 = qExpansion 1 x0MonFD353_6.dual := by
  simp only [x0MonDualZ353_6, x0MonFD353_6, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_4, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_7 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_5)
private theorem map_x0MonDualZ353_7 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_7 = qExpansion 1 x0MonFD353_7.dual := by
  simp only [x0MonDualZ353_7, x0MonFD353_7, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_5, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_8 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_6)
private theorem map_x0MonDualZ353_8 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_8 = qExpansion 1 x0MonFD353_8.dual := by
  simp only [x0MonDualZ353_8, x0MonFD353_8, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_6, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_9 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_7)
private theorem map_x0MonDualZ353_9 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_9 = qExpansion 1 x0MonFD353_9.dual := by
  simp only [x0MonDualZ353_9, x0MonFD353_9, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_7, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_10 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_8)
private theorem map_x0MonDualZ353_10 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_10 = qExpansion 1 x0MonFD353_10.dual := by
  simp only [x0MonDualZ353_10, x0MonFD353_10, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_8, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_11 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_9)
private theorem map_x0MonDualZ353_11 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_11 = qExpansion 1 x0MonFD353_11.dual := by
  simp only [x0MonDualZ353_11, x0MonFD353_11, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_9, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_12 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_10)
private theorem map_x0MonDualZ353_12 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_12 = qExpansion 1 x0MonFD353_12.dual := by
  simp only [x0MonDualZ353_12, x0MonFD353_12, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_10, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_13 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_11)
private theorem map_x0MonDualZ353_13 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_13 = qExpansion 1 x0MonFD353_13.dual := by
  simp only [x0MonDualZ353_13, x0MonFD353_13, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_11, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_14 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_12)
private theorem map_x0MonDualZ353_14 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_14 = qExpansion 1 x0MonFD353_14.dual := by
  simp only [x0MonDualZ353_14, x0MonFD353_14, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_12, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_15 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_13)
private theorem map_x0MonDualZ353_15 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_15 = qExpansion 1 x0MonFD353_15.dual := by
  simp only [x0MonDualZ353_15, x0MonFD353_15, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_13, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_16 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_14)
private theorem map_x0MonDualZ353_16 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_16 = qExpansion 1 x0MonFD353_16.dual := by
  simp only [x0MonDualZ353_16, x0MonFD353_16, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_14, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_17 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_15)
private theorem map_x0MonDualZ353_17 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_17 = qExpansion 1 x0MonFD353_17.dual := by
  simp only [x0MonDualZ353_17, x0MonFD353_17, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_15, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_18 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_16)
private theorem map_x0MonDualZ353_18 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_18 = qExpansion 1 x0MonFD353_18.dual := by
  simp only [x0MonDualZ353_18, x0MonFD353_18, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_16, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_19 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_17)
private theorem map_x0MonDualZ353_19 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_19 = qExpansion 1 x0MonFD353_19.dual := by
  simp only [x0MonDualZ353_19, x0MonFD353_19, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_17, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_20 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_18)
private theorem map_x0MonDualZ353_20 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_20 = qExpansion 1 x0MonFD353_20.dual := by
  simp only [x0MonDualZ353_20, x0MonFD353_20, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_18, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_21 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_30)
private theorem map_x0MonDualZ353_21 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_21 = qExpansion 1 x0MonFD353_21.dual := by
  simp only [x0MonDualZ353_21, x0MonFD353_21, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_19, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_22 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_31)
private theorem map_x0MonDualZ353_22 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_22 = qExpansion 1 x0MonFD353_22.dual := by
  simp only [x0MonDualZ353_22, x0MonFD353_22, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_20, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_23 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_32)
private theorem map_x0MonDualZ353_23 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_23 = qExpansion 1 x0MonFD353_23.dual := by
  simp only [x0MonDualZ353_23, x0MonFD353_23, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_21, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_24 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_33)
private theorem map_x0MonDualZ353_24 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_24 = qExpansion 1 x0MonFD353_24.dual := by
  simp only [x0MonDualZ353_24, x0MonFD353_24, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_22, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_25 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_34)
private theorem map_x0MonDualZ353_25 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_25 = qExpansion 1 x0MonFD353_25.dual := by
  simp only [x0MonDualZ353_25, x0MonFD353_25, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_23, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_26 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_35)
private theorem map_x0MonDualZ353_26 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_26 = qExpansion 1 x0MonFD353_26.dual := by
  simp only [x0MonDualZ353_26, x0MonFD353_26, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_24, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_27 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_36)
private theorem map_x0MonDualZ353_27 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_27 = qExpansion 1 x0MonFD353_27.dual := by
  simp only [x0MonDualZ353_27, x0MonFD353_27, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_25, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_28 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_37)
private theorem map_x0MonDualZ353_28 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_28 = qExpansion 1 x0MonFD353_28.dual := by
  simp only [x0MonDualZ353_28, x0MonFD353_28, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_26, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_29 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_38)
private theorem map_x0MonDualZ353_29 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_29 = qExpansion 1 x0MonFD353_29.dual := by
  simp only [x0MonDualZ353_29, x0MonFD353_29, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_27, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_30 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_39)
private theorem map_x0MonDualZ353_30 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_30 = qExpansion 1 x0MonFD353_30.dual := by
  simp only [x0MonDualZ353_30, x0MonFD353_30, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_28, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_31 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_0)) * (C (-(353 : ℤ)) * thetaZ g353_40)
private theorem map_x0MonDualZ353_31 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_31 = qExpansion 1 x0MonFD353_31.dual := by
  simp only [x0MonDualZ353_31, x0MonFD353_31, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_0, thFD_353_29, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_32 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_1)
private theorem map_x0MonDualZ353_32 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_32 = qExpansion 1 x0MonFD353_32.dual := by
  simp only [x0MonDualZ353_32, x0MonFD353_32, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_33 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_2)
private theorem map_x0MonDualZ353_33 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_33 = qExpansion 1 x0MonFD353_33.dual := by
  simp only [x0MonDualZ353_33, x0MonFD353_33, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_2, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_34 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_3)
private theorem map_x0MonDualZ353_34 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_34 = qExpansion 1 x0MonFD353_34.dual := by
  simp only [x0MonDualZ353_34, x0MonFD353_34, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_3, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_35 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_4)
private theorem map_x0MonDualZ353_35 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_35 = qExpansion 1 x0MonFD353_35.dual := by
  simp only [x0MonDualZ353_35, x0MonFD353_35, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_4, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_36 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_5)
private theorem map_x0MonDualZ353_36 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_36 = qExpansion 1 x0MonFD353_36.dual := by
  simp only [x0MonDualZ353_36, x0MonFD353_36, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_5, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_37 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_6)
private theorem map_x0MonDualZ353_37 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_37 = qExpansion 1 x0MonFD353_37.dual := by
  simp only [x0MonDualZ353_37, x0MonFD353_37, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_6, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_38 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_7)
private theorem map_x0MonDualZ353_38 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_38 = qExpansion 1 x0MonFD353_38.dual := by
  simp only [x0MonDualZ353_38, x0MonFD353_38, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_7, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_39 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_8)
private theorem map_x0MonDualZ353_39 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_39 = qExpansion 1 x0MonFD353_39.dual := by
  simp only [x0MonDualZ353_39, x0MonFD353_39, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_8, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_40 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_9)
private theorem map_x0MonDualZ353_40 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_40 = qExpansion 1 x0MonFD353_40.dual := by
  simp only [x0MonDualZ353_40, x0MonFD353_40, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_9, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_41 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_10)
private theorem map_x0MonDualZ353_41 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_41 = qExpansion 1 x0MonFD353_41.dual := by
  simp only [x0MonDualZ353_41, x0MonFD353_41, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_10, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_42 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_11)
private theorem map_x0MonDualZ353_42 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_42 = qExpansion 1 x0MonFD353_42.dual := by
  simp only [x0MonDualZ353_42, x0MonFD353_42, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_11, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_43 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_12)
private theorem map_x0MonDualZ353_43 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_43 = qExpansion 1 x0MonFD353_43.dual := by
  simp only [x0MonDualZ353_43, x0MonFD353_43, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_12, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_44 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_13)
private theorem map_x0MonDualZ353_44 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_44 = qExpansion 1 x0MonFD353_44.dual := by
  simp only [x0MonDualZ353_44, x0MonFD353_44, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_13, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_45 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_14)
private theorem map_x0MonDualZ353_45 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_45 = qExpansion 1 x0MonFD353_45.dual := by
  simp only [x0MonDualZ353_45, x0MonFD353_45, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_14, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_46 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_15)
private theorem map_x0MonDualZ353_46 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_46 = qExpansion 1 x0MonFD353_46.dual := by
  simp only [x0MonDualZ353_46, x0MonFD353_46, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_15, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_47 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_16)
private theorem map_x0MonDualZ353_47 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_47 = qExpansion 1 x0MonFD353_47.dual := by
  simp only [x0MonDualZ353_47, x0MonFD353_47, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_16, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_48 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_17)
private theorem map_x0MonDualZ353_48 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_48 = qExpansion 1 x0MonFD353_48.dual := by
  simp only [x0MonDualZ353_48, x0MonFD353_48, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_17, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_49 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_18)
private theorem map_x0MonDualZ353_49 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_49 = qExpansion 1 x0MonFD353_49.dual := by
  simp only [x0MonDualZ353_49, x0MonFD353_49, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_18, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_50 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_30)
private theorem map_x0MonDualZ353_50 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_50 = qExpansion 1 x0MonFD353_50.dual := by
  simp only [x0MonDualZ353_50, x0MonFD353_50, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_19, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_51 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_31)
private theorem map_x0MonDualZ353_51 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_51 = qExpansion 1 x0MonFD353_51.dual := by
  simp only [x0MonDualZ353_51, x0MonFD353_51, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_20, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_52 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_32)
private theorem map_x0MonDualZ353_52 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_52 = qExpansion 1 x0MonFD353_52.dual := by
  simp only [x0MonDualZ353_52, x0MonFD353_52, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_21, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_53 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_33)
private theorem map_x0MonDualZ353_53 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_53 = qExpansion 1 x0MonFD353_53.dual := by
  simp only [x0MonDualZ353_53, x0MonFD353_53, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_22, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_54 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_34)
private theorem map_x0MonDualZ353_54 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_54 = qExpansion 1 x0MonFD353_54.dual := by
  simp only [x0MonDualZ353_54, x0MonFD353_54, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_23, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_55 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_35)
private theorem map_x0MonDualZ353_55 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_55 = qExpansion 1 x0MonFD353_55.dual := by
  simp only [x0MonDualZ353_55, x0MonFD353_55, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_24, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_56 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_36)
private theorem map_x0MonDualZ353_56 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_56 = qExpansion 1 x0MonFD353_56.dual := by
  simp only [x0MonDualZ353_56, x0MonFD353_56, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_25, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_57 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_37)
private theorem map_x0MonDualZ353_57 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_57 = qExpansion 1 x0MonFD353_57.dual := by
  simp only [x0MonDualZ353_57, x0MonFD353_57, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_26, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_58 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_38)
private theorem map_x0MonDualZ353_58 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_58 = qExpansion 1 x0MonFD353_58.dual := by
  simp only [x0MonDualZ353_58, x0MonFD353_58, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_27, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_59 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_39)
private theorem map_x0MonDualZ353_59 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_59 = qExpansion 1 x0MonFD353_59.dual := by
  simp only [x0MonDualZ353_59, x0MonFD353_59, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_28, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_60 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_1)) * (C (-(353 : ℤ)) * thetaZ g353_40)
private theorem map_x0MonDualZ353_60 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_60 = qExpansion 1 x0MonFD353_60.dual := by
  simp only [x0MonDualZ353_60, x0MonFD353_60, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_1, thFD_353_29, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_61 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_2)
private theorem map_x0MonDualZ353_61 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_61 = qExpansion 1 x0MonFD353_61.dual := by
  simp only [x0MonDualZ353_61, x0MonFD353_61, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_62 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_3)
private theorem map_x0MonDualZ353_62 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_62 = qExpansion 1 x0MonFD353_62.dual := by
  simp only [x0MonDualZ353_62, x0MonFD353_62, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_3, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_63 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_4)
private theorem map_x0MonDualZ353_63 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_63 = qExpansion 1 x0MonFD353_63.dual := by
  simp only [x0MonDualZ353_63, x0MonFD353_63, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_4, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_64 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_5)
private theorem map_x0MonDualZ353_64 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_64 = qExpansion 1 x0MonFD353_64.dual := by
  simp only [x0MonDualZ353_64, x0MonFD353_64, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_5, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_65 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_6)
private theorem map_x0MonDualZ353_65 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_65 = qExpansion 1 x0MonFD353_65.dual := by
  simp only [x0MonDualZ353_65, x0MonFD353_65, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_6, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_66 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_7)
private theorem map_x0MonDualZ353_66 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_66 = qExpansion 1 x0MonFD353_66.dual := by
  simp only [x0MonDualZ353_66, x0MonFD353_66, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_7, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_67 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_8)
private theorem map_x0MonDualZ353_67 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_67 = qExpansion 1 x0MonFD353_67.dual := by
  simp only [x0MonDualZ353_67, x0MonFD353_67, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_8, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_68 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_9)
private theorem map_x0MonDualZ353_68 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_68 = qExpansion 1 x0MonFD353_68.dual := by
  simp only [x0MonDualZ353_68, x0MonFD353_68, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_9, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_69 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_10)
private theorem map_x0MonDualZ353_69 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_69 = qExpansion 1 x0MonFD353_69.dual := by
  simp only [x0MonDualZ353_69, x0MonFD353_69, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_10, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_70 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_11)
private theorem map_x0MonDualZ353_70 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_70 = qExpansion 1 x0MonFD353_70.dual := by
  simp only [x0MonDualZ353_70, x0MonFD353_70, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_11, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_71 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_12)
private theorem map_x0MonDualZ353_71 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_71 = qExpansion 1 x0MonFD353_71.dual := by
  simp only [x0MonDualZ353_71, x0MonFD353_71, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_12, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_72 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_30)
private theorem map_x0MonDualZ353_72 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_72 = qExpansion 1 x0MonFD353_72.dual := by
  simp only [x0MonDualZ353_72, x0MonFD353_72, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_19, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_73 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_31)
private theorem map_x0MonDualZ353_73 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_73 = qExpansion 1 x0MonFD353_73.dual := by
  simp only [x0MonDualZ353_73, x0MonFD353_73, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_20, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_74 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_32)
private theorem map_x0MonDualZ353_74 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_74 = qExpansion 1 x0MonFD353_74.dual := by
  simp only [x0MonDualZ353_74, x0MonFD353_74, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_21, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_75 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_33)
private theorem map_x0MonDualZ353_75 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_75 = qExpansion 1 x0MonFD353_75.dual := by
  simp only [x0MonDualZ353_75, x0MonFD353_75, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_22, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_76 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_34)
private theorem map_x0MonDualZ353_76 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_76 = qExpansion 1 x0MonFD353_76.dual := by
  simp only [x0MonDualZ353_76, x0MonFD353_76, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_23, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_77 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_35)
private theorem map_x0MonDualZ353_77 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_77 = qExpansion 1 x0MonFD353_77.dual := by
  simp only [x0MonDualZ353_77, x0MonFD353_77, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_24, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_78 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_36)
private theorem map_x0MonDualZ353_78 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_78 = qExpansion 1 x0MonFD353_78.dual := by
  simp only [x0MonDualZ353_78, x0MonFD353_78, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_25, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_79 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_37)
private theorem map_x0MonDualZ353_79 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_79 = qExpansion 1 x0MonFD353_79.dual := by
  simp only [x0MonDualZ353_79, x0MonFD353_79, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_26, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_80 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_38)
private theorem map_x0MonDualZ353_80 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_80 = qExpansion 1 x0MonFD353_80.dual := by
  simp only [x0MonDualZ353_80, x0MonFD353_80, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_27, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_81 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_39)
private theorem map_x0MonDualZ353_81 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_81 = qExpansion 1 x0MonFD353_81.dual := by
  simp only [x0MonDualZ353_81, x0MonFD353_81, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_28, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_82 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_2)) * (C (-(353 : ℤ)) * thetaZ g353_40)
private theorem map_x0MonDualZ353_82 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_82 = qExpansion 1 x0MonFD353_82.dual := by
  simp only [x0MonDualZ353_82, x0MonFD353_82, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_2, thFD_353_29, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_83 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_30)
private theorem map_x0MonDualZ353_83 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_83 = qExpansion 1 x0MonFD353_83.dual := by
  simp only [x0MonDualZ353_83, x0MonFD353_83, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_3, thFD_353_19, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_84 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_31)
private theorem map_x0MonDualZ353_84 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_84 = qExpansion 1 x0MonFD353_84.dual := by
  simp only [x0MonDualZ353_84, x0MonFD353_84, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_3, thFD_353_20, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_85 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_32)
private theorem map_x0MonDualZ353_85 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_85 = qExpansion 1 x0MonFD353_85.dual := by
  simp only [x0MonDualZ353_85, x0MonFD353_85, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_3, thFD_353_21, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_86 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_33)
private theorem map_x0MonDualZ353_86 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_86 = qExpansion 1 x0MonFD353_86.dual := by
  simp only [x0MonDualZ353_86, x0MonFD353_86, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_3, thFD_353_22, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_87 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_34)
private theorem map_x0MonDualZ353_87 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_87 = qExpansion 1 x0MonFD353_87.dual := by
  simp only [x0MonDualZ353_87, x0MonFD353_87, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_3, thFD_353_23, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl
private def x0MonDualZ353_88 : ℤ⟦X⟧ := ((C (-(353 : ℤ)) * thetaZ g353_3)) * (C (-(353 : ℤ)) * thetaZ g353_35)
private theorem map_x0MonDualZ353_88 : PowerSeries.map (Int.castRingHom ℂ) x0MonDualZ353_88 = qExpansion 1 x0MonFD353_88.dual := by
  simp only [x0MonDualZ353_88, x0MonFD353_88, FrickeDualMF.mul, FrickeDualMF.mcast, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, thFD_353_3, thFD_353_24, FrickeDualMF.ofThetaIsom, FrickeDualMF.ofIntQExp, map_C_negN_353, qExpansion_smulN, map_thetaZ]
  rfl

private def D353_dualZ_ch0 : ℤ⟦X⟧ := C (-400119499) * x0MonDualZ353_0 + (C (-7261) * x0MonDualZ353_1 + (C (-149119243) * x0MonDualZ353_2 + (C (-167703357) * x0MonDualZ353_3 + (C 58147601 * x0MonDualZ353_4 + (C (-235734660) * x0MonDualZ353_5 + (C 158455220 * x0MonDualZ353_6 + (C (-407784899) * x0MonDualZ353_7 + (C 33931972 * x0MonDualZ353_8 + (C 200963000 * x0MonDualZ353_9 + (C (-153229558) * x0MonDualZ353_10 + (C 114865609 * x0MonDualZ353_11 + (C 12841636 * x0MonDualZ353_12 + (C (-55329535) * x0MonDualZ353_13 + (C 225206348 * x0MonDualZ353_14 + (C 52698965 * x0MonDualZ353_15 + (C 92622865 * x0MonDualZ353_16 + (C 37596010 * x0MonDualZ353_17 + (C (-82022136) * x0MonDualZ353_18 + (C (-29481118) * x0MonDualZ353_19 + (C 247336037 * x0MonDualZ353_20 + (C 376877358 * x0MonDualZ353_21 + (C 206089863 * x0MonDualZ353_22 + (C 97481601 * x0MonDualZ353_23 + (C 104888628 * x0MonDualZ353_24 + (0)))))))))))))))))))))))))
private theorem map_D353_dualZ_ch0 : PowerSeries.map (Int.castRingHom ℂ) D353_dualZ_ch0 = qExpansion 1 D353FD_ch0.dual := by
  simp only [D353_dualZ_ch0, D353FD_ch0, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonDualZ353_0, map_x0MonDualZ353_1, map_x0MonDualZ353_2, map_x0MonDualZ353_3, map_x0MonDualZ353_4, map_x0MonDualZ353_5, map_x0MonDualZ353_6, map_x0MonDualZ353_7, map_x0MonDualZ353_8, map_x0MonDualZ353_9, map_x0MonDualZ353_10, map_x0MonDualZ353_11, map_x0MonDualZ353_12, map_x0MonDualZ353_13, map_x0MonDualZ353_14, map_x0MonDualZ353_15, map_x0MonDualZ353_16, map_x0MonDualZ353_17, map_x0MonDualZ353_18, map_x0MonDualZ353_19, map_x0MonDualZ353_20, map_x0MonDualZ353_21, map_x0MonDualZ353_22, map_x0MonDualZ353_23, map_x0MonDualZ353_24]
  abel

private def D353_dualZ_ch1 : ℤ⟦X⟧ := C (-61012800) * x0MonDualZ353_25 + (C (-82150068) * x0MonDualZ353_26 + (C (-230503563) * x0MonDualZ353_27 + (C 11274963 * x0MonDualZ353_28 + (C (-149614470) * x0MonDualZ353_29 + (C (-241885752) * x0MonDualZ353_30 + (C (-193497066) * x0MonDualZ353_31 + (C 27144092 * x0MonDualZ353_32 + (C (-207484425) * x0MonDualZ353_33 + (C (-136799207) * x0MonDualZ353_34 + (C 139745808 * x0MonDualZ353_35 + (C 236640490 * x0MonDualZ353_36 + (C (-11614540) * x0MonDualZ353_37 + (C (-325686266) * x0MonDualZ353_38 + (C 503025556 * x0MonDualZ353_39 + (C (-32590758) * x0MonDualZ353_40 + (C (-126069482) * x0MonDualZ353_41 + (C 160959298 * x0MonDualZ353_42 + (C 102961643 * x0MonDualZ353_43 + (C 315467303 * x0MonDualZ353_44 + (C (-175472557) * x0MonDualZ353_45 + (C (-163888018) * x0MonDualZ353_46 + (C 216077344 * x0MonDualZ353_47 + (C (-117026990) * x0MonDualZ353_48 + (C (-19880785) * x0MonDualZ353_49 + (0)))))))))))))))))))))))))
private theorem map_D353_dualZ_ch1 : PowerSeries.map (Int.castRingHom ℂ) D353_dualZ_ch1 = qExpansion 1 D353FD_ch1.dual := by
  simp only [D353_dualZ_ch1, D353FD_ch1, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonDualZ353_25, map_x0MonDualZ353_26, map_x0MonDualZ353_27, map_x0MonDualZ353_28, map_x0MonDualZ353_29, map_x0MonDualZ353_30, map_x0MonDualZ353_31, map_x0MonDualZ353_32, map_x0MonDualZ353_33, map_x0MonDualZ353_34, map_x0MonDualZ353_35, map_x0MonDualZ353_36, map_x0MonDualZ353_37, map_x0MonDualZ353_38, map_x0MonDualZ353_39, map_x0MonDualZ353_40, map_x0MonDualZ353_41, map_x0MonDualZ353_42, map_x0MonDualZ353_43, map_x0MonDualZ353_44, map_x0MonDualZ353_45, map_x0MonDualZ353_46, map_x0MonDualZ353_47, map_x0MonDualZ353_48, map_x0MonDualZ353_49]
  abel

private def D353_dualZ_ch2 : ℤ⟦X⟧ := C 401575668 * x0MonDualZ353_50 + (C 54569712 * x0MonDualZ353_51 + (C 83110278 * x0MonDualZ353_52 + (C 175845693 * x0MonDualZ353_53 + (C (-354197778) * x0MonDualZ353_54 + (C 176302296 * x0MonDualZ353_55 + (C (-181308567) * x0MonDualZ353_56 + (C 211589709 * x0MonDualZ353_57 + (C (-489698391) * x0MonDualZ353_58 + (C (-107860902) * x0MonDualZ353_59 + (C (-132864501) * x0MonDualZ353_60 + (C (-150612350) * x0MonDualZ353_61 + (C 414712917 * x0MonDualZ353_62 + (C (-480891834) * x0MonDualZ353_63 + (C 369981083 * x0MonDualZ353_64 + (C 37274276 * x0MonDualZ353_65 + (C (-200155166) * x0MonDualZ353_66 + (C 62139888 * x0MonDualZ353_67 + (C 363772185 * x0MonDualZ353_68 + (C 203376044 * x0MonDualZ353_69 + (C 239394959 * x0MonDualZ353_70 + (C 4768771 * x0MonDualZ353_71 + (C 130299654 * x0MonDualZ353_72 + (C (-324132339) * x0MonDualZ353_73 + (C 44759235 * x0MonDualZ353_74 + (0)))))))))))))))))))))))))
private theorem map_D353_dualZ_ch2 : PowerSeries.map (Int.castRingHom ℂ) D353_dualZ_ch2 = qExpansion 1 D353FD_ch2.dual := by
  simp only [D353_dualZ_ch2, D353FD_ch2, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonDualZ353_50, map_x0MonDualZ353_51, map_x0MonDualZ353_52, map_x0MonDualZ353_53, map_x0MonDualZ353_54, map_x0MonDualZ353_55, map_x0MonDualZ353_56, map_x0MonDualZ353_57, map_x0MonDualZ353_58, map_x0MonDualZ353_59, map_x0MonDualZ353_60, map_x0MonDualZ353_61, map_x0MonDualZ353_62, map_x0MonDualZ353_63, map_x0MonDualZ353_64, map_x0MonDualZ353_65, map_x0MonDualZ353_66, map_x0MonDualZ353_67, map_x0MonDualZ353_68, map_x0MonDualZ353_69, map_x0MonDualZ353_70, map_x0MonDualZ353_71, map_x0MonDualZ353_72, map_x0MonDualZ353_73, map_x0MonDualZ353_74]
  abel

private def D353_dualZ_ch3 : ℤ⟦X⟧ := C 39433401 * x0MonDualZ353_75 + (C (-224395176) * x0MonDualZ353_76 + (C (-104759802) * x0MonDualZ353_77 + (C 49862598 * x0MonDualZ353_78 + (C 12611424 * x0MonDualZ353_79 + (C (-254368515) * x0MonDualZ353_80 + (C (-9291228) * x0MonDualZ353_81 + (C (-112343265) * x0MonDualZ353_82 + (C 162848016 * x0MonDualZ353_83 + (C (-109861050) * x0MonDualZ353_84 + (C 139678632 * x0MonDualZ353_85 + (C 55727076 * x0MonDualZ353_86 + (C (-2223156) * x0MonDualZ353_87 + (C 27739308 * x0MonDualZ353_88 + (0))))))))))))))
private theorem map_D353_dualZ_ch3 : PowerSeries.map (Int.castRingHom ℂ) D353_dualZ_ch3 = qExpansion 1 D353FD_ch3.dual := by
  simp only [D353_dualZ_ch3, D353FD_ch3, FrickeDualMF.add, FrickeDualMF.smul, map_add, map_mul, map_C_rat, qExpansion_addN, qExpansion_smulN, add_zero, map_x0MonDualZ353_75, map_x0MonDualZ353_76, map_x0MonDualZ353_77, map_x0MonDualZ353_78, map_x0MonDualZ353_79, map_x0MonDualZ353_80, map_x0MonDualZ353_81, map_x0MonDualZ353_82, map_x0MonDualZ353_83, map_x0MonDualZ353_84, map_x0MonDualZ353_85, map_x0MonDualZ353_86, map_x0MonDualZ353_87, map_x0MonDualZ353_88]
  abel

def D353_dualZ : ℤ⟦X⟧ := ((D353_dualZ_ch0) + (D353_dualZ_ch1)) + ((D353_dualZ_ch2) + (D353_dualZ_ch3))
theorem map_D353_dualZ : PowerSeries.map (Int.castRingHom ℂ) D353_dualZ = qExpansion 1 D353_fd.dual := by
  simp only [D353_dualZ, D353_fd, FrickeDualMF.add, map_add, qExpansion_addN,
    map_D353_dualZ_ch0, map_D353_dualZ_ch1, map_D353_dualZ_ch2, map_D353_dualZ_ch3]

def phiS353Z : ℤ⟦X⟧ := C 1 * thetaZ g353_0 + (C (-1) * thetaZ g353_1 + (C (-2) * thetaZ g353_2 + (C 2 * thetaZ g353_3 + (C 2 * thetaZ g353_4 + (C (-2) * thetaZ g353_5 + (C (-2) * thetaZ g353_6 + (C 2 * thetaZ g353_7 + (C 2 * thetaZ g353_8 + (C 2 * thetaZ g353_9 + (C (-3) * thetaZ g353_10 + (C 2 * thetaZ g353_11 + (C (-1) * thetaZ g353_12 + (C (-2) * thetaZ g353_13 + (C 1 * thetaZ g353_14 + (C (-3) * thetaZ g353_15 + (C (-1) * thetaZ g353_16 + (C 2 * thetaZ g353_17 + (C 1 * thetaZ g353_18 + (0)))))))))))))))))))
theorem tcert_phiS353Z : TCert 591 phiS353Z phiS353_tab := (TCert.addScale 1 (tcert_mono tcert_th353_0 (by omega)) (TCert.addScale (-1) (tcert_mono tcert_th353_1 (by omega)) (TCert.addScale (-2) (tcert_mono tcert_th353_2 (by omega)) (TCert.addScale 2 (tcert_mono tcert_th353_3 (by omega)) (TCert.addScale 2 (tcert_mono tcert_th353_4 (by omega)) (TCert.addScale (-2) (tcert_mono tcert_th353_5 (by omega)) (TCert.addScale (-2) (tcert_mono tcert_th353_6 (by omega)) (TCert.addScale 2 (tcert_mono tcert_th353_7 (by omega)) (TCert.addScale 2 (tcert_mono tcert_th353_8 (by omega)) (TCert.addScale 2 (tcert_mono tcert_th353_9 (by omega)) (TCert.addScale (-3) (tcert_mono tcert_th353_10 (by omega)) (TCert.addScale 2 (tcert_mono tcert_th353_11 (by omega)) (TCert.addScale (-1) (tcert_mono tcert_th353_12 (by omega)) (TCert.addScale (-2) (tcert_mono tcert_th353_13 (by omega)) (TCert.addScale 1 (tcert_mono tcert_th353_14 (by omega)) (TCert.addScale (-3) (tcert_mono tcert_th353_15 (by omega)) (TCert.addScale (-1) (tcert_mono tcert_th353_16 (by omega)) (TCert.addScale 2 (tcert_mono tcert_th353_17 (by omega)) (TCert.addScale 1 (tcert_mono tcert_th353_18 (by omega)) (TCert.zero 591)))))))))))))))))))).congr phiS353_tab_ok

theorem phiS353Z_eq_mk_R : phiS353Z = PowerSeries.mk brandt353.R := by
  ext m
  rw [PowerSeries.coeff_mk, BrandtPlaneEigen.R]
  have hr_eq : brandt353.r = 19 := rfl
  rw [hr_eq]
  have hrange : Finset.range 19 = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ) := by decide
  rw [hrange]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [phiS353Z, map_add, map_zero, coeff_C_mul, coeff_thetaZ]
  have hv0 : brandt353.vv 0 = 1 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr0 : rep (brandt353.Gs 0) (2 * m) = g353_0.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 0 = g353_0.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_0 (2 * m)]; push_cast; rfl
  have hv1 : brandt353.vv 1 = (-1) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr1 : rep (brandt353.Gs 1) (2 * m) = g353_1.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 1 = g353_1.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_1 (2 * m)]; push_cast; rfl
  have hv2 : brandt353.vv 2 = (-2) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr2 : rep (brandt353.Gs 2) (2 * m) = g353_2.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 2 = g353_2.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_2 (2 * m)]; push_cast; rfl
  have hv3 : brandt353.vv 3 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr3 : rep (brandt353.Gs 3) (2 * m) = g353_3.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 3 = g353_3.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_3 (2 * m)]; push_cast; rfl
  have hv4 : brandt353.vv 4 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr4 : rep (brandt353.Gs 4) (2 * m) = g353_4.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 4 = g353_4.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_4 (2 * m)]; push_cast; rfl
  have hv5 : brandt353.vv 5 = (-2) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr5 : rep (brandt353.Gs 5) (2 * m) = g353_5.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 5 = g353_5.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_5 (2 * m)]; push_cast; rfl
  have hv6 : brandt353.vv 6 = (-2) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr6 : rep (brandt353.Gs 6) (2 * m) = g353_6.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 6 = g353_6.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_6 (2 * m)]; push_cast; rfl
  have hv7 : brandt353.vv 7 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr7 : rep (brandt353.Gs 7) (2 * m) = g353_7.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 7 = g353_7.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_7 (2 * m)]; push_cast; rfl
  have hv8 : brandt353.vv 8 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr8 : rep (brandt353.Gs 8) (2 * m) = g353_8.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 8 = g353_8.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_8 (2 * m)]; push_cast; rfl
  have hv9 : brandt353.vv 9 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr9 : rep (brandt353.Gs 9) (2 * m) = g353_9.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 9 = g353_9.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_9 (2 * m)]; push_cast; rfl
  have hv10 : brandt353.vv 10 = (-3) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr10 : rep (brandt353.Gs 10) (2 * m) = g353_10.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 10 = g353_10.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_10 (2 * m)]; push_cast; rfl
  have hv11 : brandt353.vv 11 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr11 : rep (brandt353.Gs 11) (2 * m) = g353_11.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 11 = g353_11.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_11 (2 * m)]; push_cast; rfl
  have hv12 : brandt353.vv 12 = (-1) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr12 : rep (brandt353.Gs 12) (2 * m) = g353_12.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 12 = g353_12.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_12 (2 * m)]; push_cast; rfl
  have hv13 : brandt353.vv 13 = (-2) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr13 : rep (brandt353.Gs 13) (2 * m) = g353_13.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 13 = g353_13.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_13 (2 * m)]; push_cast; rfl
  have hv14 : brandt353.vv 14 = 1 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr14 : rep (brandt353.Gs 14) (2 * m) = g353_14.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 14 = g353_14.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_14 (2 * m)]; push_cast; rfl
  have hv15 : brandt353.vv 15 = (-3) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr15 : rep (brandt353.Gs 15) (2 * m) = g353_15.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 15 = g353_15.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_15 (2 * m)]; push_cast; rfl
  have hv16 : brandt353.vv 16 = (-1) := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr16 : rep (brandt353.Gs 16) (2 * m) = g353_16.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 16 = g353_16.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_16 (2 * m)]; push_cast; rfl
  have hv17 : brandt353.vv 17 = 2 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr17 : rep (brandt353.Gs 17) (2 * m) = g353_17.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 17 = g353_17.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_17 (2 * m)]; push_cast; rfl
  have hv18 : brandt353.vv 18 = 1 := by simp [BrandtPlaneEigen.vv, brandt353, vFn353, vList353]
  have hr18 : rep (brandt353.Gs 18) (2 * m) = g353_18.lattice.representationNumber (2 * m) := by
    have hG : brandt353.Gs 18 = g353_18.G := by simp [BrandtPlaneEigen.Gs, brandt353, genusLat353]
    rw [hG, ← EvenQuatGram.representationNumber_eq_rep g353_18 (2 * m)]; push_cast; rfl
  rw [hv0, hr0, hv1, hr1, hv2, hr2, hv3, hr3, hv4, hr4, hv5, hr5, hv6, hr6, hv7, hr7, hv8, hr8, hv9, hr9, hv10, hr10, hv11, hr11, hv12, hr12, hv13, hr13, hv14, hr14, hv15, hr15, hv16, hr16, hv17, hr17, hv18, hr18]
  ring

def phi353MF : ModularForm Γ0N_353 2 := (2 : ℂ) • CuspForm.toModularFormₗ cusp353

theorem coe_phi353MF (τ : ℍ) : phi353MF τ = 2 * cusp353 τ := rfl

theorem map_phiInt353 : PowerSeries.map (Int.castRingHom ℂ) phiInt353 = qExpansion 1 phi353MF := by
  ext m
  rw [PowerSeries.coeff_map, eq_intCast, coeff_phiInt353_eq m, phi353MF, qExpansion_smulN,
    PowerSeries.coeff_C_mul]
  rfl

theorem map_phiS353Z : PowerSeries.map (Int.castRingHom ℂ) phiS353Z = qExpansion 1 ⇑((3 : ℂ) • phi353MF) := by
  have h1 : PowerSeries.map (Int.castRingHom ℂ) (C brandt353.d * brandt353.phiInt) =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk brandt353.R) := by
    rw [brandt353.C_d_mul_phiInt two_mul_d_dvd_R353]
  rw [phiS353Z_eq_mk_R, ← h1, map_mul, PowerSeries.map_C, show brandt353.phiInt = phiInt353 from rfl,
    map_phiInt353, qExpansion_smulN]
  simp [brandt353]

open TauTrack.BSDLadder.X0ThirtySeven (cartier_theta_eq)

def hD353Z : ℤ⟦X⟧ := D353Z * Szpiro.Cartier.theta A353Z - A353Z * Szpiro.Cartier.theta D353Z
abbrev F353Z : ℤ⟦X⟧ := D353Z
abbrev h353Z : ℤ⟦X⟧ := hD353Z
abbrev F353MF : ModularForm (Γ 353) 4 := D353MF
def hD353MF : ModularForm (Γ 353) 10 :=
  ModularForm.mcast (by norm_num) (D353MF.mul (Derivative.serreDerivativeMF 4 A353MF Γ_le)) -
    ModularForm.mcast (by norm_num) (A353MF.mul (Derivative.serreDerivativeMF 4 D353MF Γ_le))
abbrev h353MF : ModularForm (Γ 353) 10 := hD353MF

open Derivative in
theorem coe_h353MF : ⇑h353MF = ⇑D353MF * D ⇑A353MF - ⇑A353MF * D ⇑D353MF := by
  funext τ
  simp only [h353MF, hD353MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change D353MF τ * serreDerivative 4 A353MF τ - A353MF τ * serreDerivative 4 D353MF τ = _
  simp only [serreDerivative_apply]; ring

theorem qExpansion_h353MF : qExpansion 1 h353MF =
    qExpansion 1 D353MF * TauTrack.theta (qExpansion 1 A353MF) -
      qExpansion 1 A353MF * TauTrack.theta (qExpansion 1 D353MF) := by
  have hf := isQNice D353MF
  have hg := isQNice A353MF
  rw [coe_h353MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt hg.deriv.analyticAt,
    UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt, qExpansion_D hg, qExpansion_D hf]

theorem map_h353Z : PowerSeries.map (Int.castRingHom ℂ) h353Z = qExpansion 1 h353MF := by
  rw [h353Z, hD353Z, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_D353Z, map_A353Z, qExpansion_h353MF, cartier_theta_eq, cartier_theta_eq]

theorem tcert_hD353Z : TCert 591 hD353Z hD353_tab :=
  ((tcert_D353Z.mul tcert_A353Z.theta).sub (tcert_A353Z.mul tcert_D353Z.theta)).congr hD353_tab_ok

def inner353Z : ℤ⟦X⟧ :=
  4 * A353Z ^ 3 + C 17 * A353Z ^ 2 * D353Z +
    C 16 * A353Z * D353Z ^ 2 + C 68 * D353Z ^ 3

private theorem tcert_inner353Z : TCert 591 inner353Z inner353_tab := by
  have hD2 : TCert 591 (D353Z * D353Z) D2_353_tab := (tcert_D353Z.mul tcert_D353Z).congr D2_353_ok
  have hA2 : TCert 591 (A353Z * A353Z) A2_353_tab := (tcert_A353Z.mul tcert_A353Z).congr A2_353_ok
  have hsum := (((((hA2.mul tcert_A353Z).C_mul 4).add ((hA2.mul tcert_D353Z).C_mul 17)).add
    ((tcert_A353Z.mul hD2).C_mul 16)).add ((hD2.mul tcert_D353Z).C_mul 68)).congr inner353_ok
  have heq : C 4 * (A353Z * A353Z * A353Z) + C 17 * (A353Z * A353Z * D353Z) +
      C 16 * (A353Z * (D353Z * D353Z)) +
      C 68 * (D353Z * D353Z * D353Z) = inner353Z := by
    rw [inner353Z]; simp only [map_ofNat]; ring
  rwa [heq] at hsum

private theorem coeffs353 : ∀ n ≤ 591,
    coeff n (C 36 * h353Z ^ 2) = coeff n (phiS353Z ^ 2 * (D353Z * inner353Z)) := by
  intro n hn
  have hP2 : TCert 591 (phiS353Z * phiS353Z) phi2_353_tab := (tcert_phiS353Z.mul tcert_phiS353Z).congr phi2_353_ok
  have hS := (((tcert_hD353Z.mul tcert_hD353Z).C_mul 36).sub (hP2.mul (tcert_D353Z.mul tcert_inner353Z))).coeff_eq_zero x0_zero_353 n hn
  have h1 : C 36 * (hD353Z * hD353Z) - phiS353Z * phiS353Z * (D353Z * inner353Z) =
      C 36 * h353Z ^ 2 - phiS353Z ^ 2 * (D353Z * inner353Z) := by ring
  rw [h1, map_sub, sub_eq_zero] at hS
  exact hS

def i353MF : ModularForm (Γ 353) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (A353MF.mul (A353MF.mul A353MF)) +
    ((17 : ℤ) : ℂ) • ModularForm.mcast (by norm_num) ((A353MF.mul A353MF).mul D353MF) +
    ((16 : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (A353MF.mul (D353MF.mul D353MF)) +
    ((68 : ℤ) : ℂ) • ModularForm.mcast (by norm_num) (D353MF.mul (D353MF.mul D353MF))

def lhs20_353 : ModularForm (Γ 353) 20 :=
  (36 : ℂ) • ModularForm.mcast (by norm_num) (h353MF.mul h353MF)

def rhs20_353 : ModularForm (Γ 353) 20 :=
  ModularForm.mcast (by norm_num) ((((3 : ℂ) • phi353MF).mul ((3 : ℂ) • phi353MF)).mul (D353MF.mul i353MF))

private theorem qExpansion_lhs_353 : qExpansion 1 lhs20_353 = PowerSeries.map (Int.castRingHom ℂ) (C 36 * h353Z ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20_353, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_C, map_h353Z, smul_eq_C_mul]
  simp only [eq_intCast, Int.cast_ofNat]; ring

private theorem qExpansion_i_353 : qExpansion 1 i353MF = PowerSeries.map (Int.castRingHom ℂ) inner353Z := by
  rw [qExpansion_eq_qExpansionAt, i353MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt, ModularForm.qExpansion_mcast,
    qExpansion_mul', smul_eq_C_mul, ← map_A353Z, ← map_D353Z]
  have h4 : PowerSeries.map (Int.castRingHom ℂ) (4 : ℤ⟦X⟧) = C (4 : ℂ) := by rw [map_ofNat]; exact (map_ofNat C 4).symm
  simp only [inner353Z, map_add, map_mul, map_pow, map_C_int, h4]
  ring

private theorem qExpansion_rhs_353 : qExpansion 1 rhs20_353 = PowerSeries.map (Int.castRingHom ℂ) (phiS353Z ^ 2 * (D353Z * inner353Z)) := by
  rw [rhs20_353, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul', qExpansion_mul',
    qExpansion_i_353, ← map_phiS353Z, ← map_D353Z, map_mul, map_mul, map_pow]
  ring

/-- **Weight-20 Weierstrass identity in `M_20(Γ₀(353))`**. -/
theorem sturm20_353 : lhs20_353 = rhs20_353 := by
  have hw : (Γ 353).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 353
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_353] at hi
  have hiM : i ≤ 591 := le_trans (by simpa using hi) (by norm_num)
  rw [hw, qExpansion_lhs_353, qExpansion_rhs_353, coeff_map, coeff_map, coeffs353 i hiM]

theorem rel_scaled_353 :
    4 * (C brandt353.d) ^ 2 * (F353Z * Szpiro.Cartier.theta A353Z - A353Z * Szpiro.Cartier.theta F353Z) ^ 2 =
      phiS353Z ^ 2 * (F353Z * (4 * A353Z ^ 3 + C 17 * A353Z ^ 2 * F353Z +
        C 16 * A353Z * F353Z ^ 2 + C 68 * F353Z ^ 3)) := by
  have hred : C 36 * h353Z ^ 2 = phiS353Z ^ 2 * (D353Z * inner353Z) := by
    apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [← qExpansion_lhs_353, ← qExpansion_rhs_353, sturm20_353]
  have hd : brandt353.d = 3 := rfl
  rw [hd]
  have hc : (4 : ℤ⟦X⟧) * (C (3 : ℤ)) ^ 2 = C (36 : ℤ) := by
    rw [← map_pow, show (4 : ℤ⟦X⟧) = C 4 from rfl, ← map_mul]; norm_num
  change (4 : ℤ⟦X⟧) * (C (3 : ℤ)) ^ 2 * h353Z ^ 2 = phiS353Z ^ 2 * (D353Z * inner353Z)
  rw [hc]; exact hred

theorem coeff_F353_zero : coeff 0 F353Z = 0 := by rw [tcert_D353Z 0 (by omega)]; decide
theorem coeff_F353_one : coeff 1 F353Z = 0 := by rw [tcert_D353Z 1 (by omega)]; decide
theorem coeff_F353_two : coeff 2 F353Z = 14018400 := by rw [tcert_D353Z 2 (by omega)]; decide
theorem coeff_A353_zero : coeff 0 A353Z = 14018400 := by rw [tcert_A353Z 0 (by omega)]; decide
theorem coeff_h353_two : coeff 2 h353Z = (-393031077120000) := by rw [tcert_hD353Z 2 (by omega)]; decide

end

end TauTrack.Level353
