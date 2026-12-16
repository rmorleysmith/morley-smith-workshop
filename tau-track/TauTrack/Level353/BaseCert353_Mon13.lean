/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.Level353.BaseCert353_Mon13_Raw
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

private theorem fact_prime_cmMon_353_13 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_cmMon_353_13

def cmMonZ353_455 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_13
def cmMonMF353_455 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_13.thetaForm))
theorem map_cmMonZ353_455 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_455 = qExpansion 1 cmMonMF353_455 := by
  simp only [cmMonZ353_455, cmMonMF353_455, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_455 : TCert 414 cmMonZ353_455 cmMon353_455 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_13 (by omega))).congr cmMon353_455_ok

def cmMonZ353_456 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_14
def cmMonMF353_456 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_14.thetaForm))
theorem map_cmMonZ353_456 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_456 = qExpansion 1 cmMonMF353_456 := by
  simp only [cmMonZ353_456, cmMonMF353_456, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_456 : TCert 414 cmMonZ353_456 cmMon353_456 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_14 (by omega))).congr cmMon353_456_ok

def cmMonZ353_457 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_19
def cmMonMF353_457 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_457 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_457 = qExpansion 1 cmMonMF353_457 := by
  simp only [cmMonZ353_457, cmMonMF353_457, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_457 : TCert 414 cmMonZ353_457 cmMon353_457 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_457_ok

def cmMonZ353_458 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_20
def cmMonMF353_458 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_20.thetaForm))
theorem map_cmMonZ353_458 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_458 = qExpansion 1 cmMonMF353_458 := by
  simp only [cmMonZ353_458, cmMonMF353_458, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_458 : TCert 414 cmMonZ353_458 cmMon353_458 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_20 (by omega))).congr cmMon353_458_ok

def cmMonZ353_459 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_21
def cmMonMF353_459 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_21.thetaForm))
theorem map_cmMonZ353_459 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_459 = qExpansion 1 cmMonMF353_459 := by
  simp only [cmMonZ353_459, cmMonMF353_459, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_459 : TCert 414 cmMonZ353_459 cmMon353_459 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_21 (by omega))).congr cmMon353_459_ok

def cmMonZ353_460 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_22
def cmMonMF353_460 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_22.thetaForm))
theorem map_cmMonZ353_460 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_460 = qExpansion 1 cmMonMF353_460 := by
  simp only [cmMonZ353_460, cmMonMF353_460, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_460 : TCert 414 cmMonZ353_460 cmMon353_460 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_22 (by omega))).congr cmMon353_460_ok

def cmMonZ353_461 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_23
def cmMonMF353_461 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_23.thetaForm))
theorem map_cmMonZ353_461 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_461 = qExpansion 1 cmMonMF353_461 := by
  simp only [cmMonZ353_461, cmMonMF353_461, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_461 : TCert 414 cmMonZ353_461 cmMon353_461 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_23 (by omega))).congr cmMon353_461_ok

def cmMonZ353_462 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_24
def cmMonMF353_462 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_24.thetaForm))
theorem map_cmMonZ353_462 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_462 = qExpansion 1 cmMonMF353_462 := by
  simp only [cmMonZ353_462, cmMonMF353_462, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_462 : TCert 414 cmMonZ353_462 cmMon353_462 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_24 (by omega))).congr cmMon353_462_ok

def cmMonZ353_463 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_25
def cmMonMF353_463 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_25.thetaForm))
theorem map_cmMonZ353_463 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_463 = qExpansion 1 cmMonMF353_463 := by
  simp only [cmMonZ353_463, cmMonMF353_463, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_463 : TCert 414 cmMonZ353_463 cmMon353_463 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_25 (by omega))).congr cmMon353_463_ok

def cmMonZ353_464 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_26
def cmMonMF353_464 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_26.thetaForm))
theorem map_cmMonZ353_464 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_464 = qExpansion 1 cmMonMF353_464 := by
  simp only [cmMonZ353_464, cmMonMF353_464, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_464 : TCert 414 cmMonZ353_464 cmMon353_464 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_26 (by omega))).congr cmMon353_464_ok

def cmMonZ353_465 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_27
def cmMonMF353_465 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_27.thetaForm))
theorem map_cmMonZ353_465 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_465 = qExpansion 1 cmMonMF353_465 := by
  simp only [cmMonZ353_465, cmMonMF353_465, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_465 : TCert 414 cmMonZ353_465 cmMon353_465 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_27 (by omega))).congr cmMon353_465_ok

def cmMonZ353_466 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_28
def cmMonMF353_466 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_28.thetaForm))
theorem map_cmMonZ353_466 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_466 = qExpansion 1 cmMonMF353_466 := by
  simp only [cmMonZ353_466, cmMonMF353_466, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_466 : TCert 414 cmMonZ353_466 cmMon353_466 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_28 (by omega))).congr cmMon353_466_ok

def cmMonZ353_467 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_29
def cmMonMF353_467 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_0.thetaForm)).mul (g353_29.thetaForm))
theorem map_cmMonZ353_467 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_467 = qExpansion 1 cmMonMF353_467 := by
  simp only [cmMonZ353_467, cmMonMF353_467, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_467 : TCert 414 cmMonZ353_467 cmMon353_467 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_29 (by omega))).congr cmMon353_467_ok

def cmMonZ353_468 : ℤ⟦X⟧ := (((thetaZ g353_0) * thetaZ g353_0) * thetaZ g353_1) * thetaZ g353_19
def cmMonMF353_468 : ModularForm (Γ 353) 8 := ModularForm.mcast (by norm_num) ((((g353_0.thetaForm).mul (g353_0.thetaForm)).mul (g353_1.thetaForm)).mul (g353_19.thetaForm))
theorem map_cmMonZ353_468 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_468 = qExpansion 1 cmMonMF353_468 := by
  simp only [cmMonZ353_468, cmMonMF353_468, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]
theorem tcert_cmMon353_468 : TCert 414 cmMonZ353_468 cmMon353_468 :=
  (((((tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_0 (by omega))).mul (tcert_mono tcert_th353_1 (by omega))).mul (tcert_mono tcert_th353_19 (by omega))).congr cmMon353_468_ok

def cmMonZ353_469 : ℤ⟦X⟧ := thetaZ g353_0
def cmMonMF353_469 : ModularForm (Γ 353) 2 := g353_0.thetaForm
theorem map_cmMonZ353_469 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_469 = qExpansion 1 cmMonMF353_469 := by
  simp only [cmMonZ353_469, cmMonMF353_469, map_thetaZ]
theorem tcert_cmMon353_469 : TCert 414 cmMonZ353_469 cmMon353_469 :=
  (tcert_mono tcert_th353_0 (by omega))

def cmMonZ353_470 : ℤ⟦X⟧ := thetaZ g353_1
def cmMonMF353_470 : ModularForm (Γ 353) 2 := g353_1.thetaForm
theorem map_cmMonZ353_470 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_470 = qExpansion 1 cmMonMF353_470 := by
  simp only [cmMonZ353_470, cmMonMF353_470, map_thetaZ]
theorem tcert_cmMon353_470 : TCert 414 cmMonZ353_470 cmMon353_470 :=
  (tcert_mono tcert_th353_1 (by omega))

def cmMonZ353_471 : ℤ⟦X⟧ := thetaZ g353_2
def cmMonMF353_471 : ModularForm (Γ 353) 2 := g353_2.thetaForm
theorem map_cmMonZ353_471 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_471 = qExpansion 1 cmMonMF353_471 := by
  simp only [cmMonZ353_471, cmMonMF353_471, map_thetaZ]
theorem tcert_cmMon353_471 : TCert 414 cmMonZ353_471 cmMon353_471 :=
  (tcert_mono tcert_th353_2 (by omega))

def cmMonZ353_472 : ℤ⟦X⟧ := thetaZ g353_3
def cmMonMF353_472 : ModularForm (Γ 353) 2 := g353_3.thetaForm
theorem map_cmMonZ353_472 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_472 = qExpansion 1 cmMonMF353_472 := by
  simp only [cmMonZ353_472, cmMonMF353_472, map_thetaZ]
theorem tcert_cmMon353_472 : TCert 414 cmMonZ353_472 cmMon353_472 :=
  (tcert_mono tcert_th353_3 (by omega))

def cmMonZ353_473 : ℤ⟦X⟧ := thetaZ g353_4
def cmMonMF353_473 : ModularForm (Γ 353) 2 := g353_4.thetaForm
theorem map_cmMonZ353_473 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_473 = qExpansion 1 cmMonMF353_473 := by
  simp only [cmMonZ353_473, cmMonMF353_473, map_thetaZ]
theorem tcert_cmMon353_473 : TCert 414 cmMonZ353_473 cmMon353_473 :=
  (tcert_mono tcert_th353_4 (by omega))

def cmMonZ353_474 : ℤ⟦X⟧ := thetaZ g353_5
def cmMonMF353_474 : ModularForm (Γ 353) 2 := g353_5.thetaForm
theorem map_cmMonZ353_474 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_474 = qExpansion 1 cmMonMF353_474 := by
  simp only [cmMonZ353_474, cmMonMF353_474, map_thetaZ]
theorem tcert_cmMon353_474 : TCert 414 cmMonZ353_474 cmMon353_474 :=
  (tcert_mono tcert_th353_5 (by omega))

def cmMonZ353_475 : ℤ⟦X⟧ := thetaZ g353_6
def cmMonMF353_475 : ModularForm (Γ 353) 2 := g353_6.thetaForm
theorem map_cmMonZ353_475 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_475 = qExpansion 1 cmMonMF353_475 := by
  simp only [cmMonZ353_475, cmMonMF353_475, map_thetaZ]
theorem tcert_cmMon353_475 : TCert 414 cmMonZ353_475 cmMon353_475 :=
  (tcert_mono tcert_th353_6 (by omega))

def cmMonZ353_476 : ℤ⟦X⟧ := thetaZ g353_7
def cmMonMF353_476 : ModularForm (Γ 353) 2 := g353_7.thetaForm
theorem map_cmMonZ353_476 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_476 = qExpansion 1 cmMonMF353_476 := by
  simp only [cmMonZ353_476, cmMonMF353_476, map_thetaZ]
theorem tcert_cmMon353_476 : TCert 414 cmMonZ353_476 cmMon353_476 :=
  (tcert_mono tcert_th353_7 (by omega))

def cmMonZ353_477 : ℤ⟦X⟧ := thetaZ g353_8
def cmMonMF353_477 : ModularForm (Γ 353) 2 := g353_8.thetaForm
theorem map_cmMonZ353_477 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_477 = qExpansion 1 cmMonMF353_477 := by
  simp only [cmMonZ353_477, cmMonMF353_477, map_thetaZ]
theorem tcert_cmMon353_477 : TCert 414 cmMonZ353_477 cmMon353_477 :=
  (tcert_mono tcert_th353_8 (by omega))

def cmMonZ353_478 : ℤ⟦X⟧ := thetaZ g353_9
def cmMonMF353_478 : ModularForm (Γ 353) 2 := g353_9.thetaForm
theorem map_cmMonZ353_478 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_478 = qExpansion 1 cmMonMF353_478 := by
  simp only [cmMonZ353_478, cmMonMF353_478, map_thetaZ]
theorem tcert_cmMon353_478 : TCert 414 cmMonZ353_478 cmMon353_478 :=
  (tcert_mono tcert_th353_9 (by omega))

def cmMonZ353_479 : ℤ⟦X⟧ := thetaZ g353_10
def cmMonMF353_479 : ModularForm (Γ 353) 2 := g353_10.thetaForm
theorem map_cmMonZ353_479 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_479 = qExpansion 1 cmMonMF353_479 := by
  simp only [cmMonZ353_479, cmMonMF353_479, map_thetaZ]
theorem tcert_cmMon353_479 : TCert 414 cmMonZ353_479 cmMon353_479 :=
  (tcert_mono tcert_th353_10 (by omega))

def cmMonZ353_480 : ℤ⟦X⟧ := thetaZ g353_11
def cmMonMF353_480 : ModularForm (Γ 353) 2 := g353_11.thetaForm
theorem map_cmMonZ353_480 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_480 = qExpansion 1 cmMonMF353_480 := by
  simp only [cmMonZ353_480, cmMonMF353_480, map_thetaZ]
theorem tcert_cmMon353_480 : TCert 414 cmMonZ353_480 cmMon353_480 :=
  (tcert_mono tcert_th353_11 (by omega))

def cmMonZ353_481 : ℤ⟦X⟧ := thetaZ g353_12
def cmMonMF353_481 : ModularForm (Γ 353) 2 := g353_12.thetaForm
theorem map_cmMonZ353_481 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_481 = qExpansion 1 cmMonMF353_481 := by
  simp only [cmMonZ353_481, cmMonMF353_481, map_thetaZ]
theorem tcert_cmMon353_481 : TCert 414 cmMonZ353_481 cmMon353_481 :=
  (tcert_mono tcert_th353_12 (by omega))

def cmMonZ353_482 : ℤ⟦X⟧ := thetaZ g353_13
def cmMonMF353_482 : ModularForm (Γ 353) 2 := g353_13.thetaForm
theorem map_cmMonZ353_482 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_482 = qExpansion 1 cmMonMF353_482 := by
  simp only [cmMonZ353_482, cmMonMF353_482, map_thetaZ]
theorem tcert_cmMon353_482 : TCert 414 cmMonZ353_482 cmMon353_482 :=
  (tcert_mono tcert_th353_13 (by omega))

def cmMonZ353_483 : ℤ⟦X⟧ := thetaZ g353_19
def cmMonMF353_483 : ModularForm (Γ 353) 2 := g353_19.thetaForm
theorem map_cmMonZ353_483 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_483 = qExpansion 1 cmMonMF353_483 := by
  simp only [cmMonZ353_483, cmMonMF353_483, map_thetaZ]
theorem tcert_cmMon353_483 : TCert 414 cmMonZ353_483 cmMon353_483 :=
  (tcert_mono tcert_th353_19 (by omega))

def cmMonZ353_484 : ℤ⟦X⟧ := thetaZ g353_20
def cmMonMF353_484 : ModularForm (Γ 353) 2 := g353_20.thetaForm
theorem map_cmMonZ353_484 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_484 = qExpansion 1 cmMonMF353_484 := by
  simp only [cmMonZ353_484, cmMonMF353_484, map_thetaZ]
theorem tcert_cmMon353_484 : TCert 414 cmMonZ353_484 cmMon353_484 :=
  (tcert_mono tcert_th353_20 (by omega))

def cmMonZ353_485 : ℤ⟦X⟧ := thetaZ g353_21
def cmMonMF353_485 : ModularForm (Γ 353) 2 := g353_21.thetaForm
theorem map_cmMonZ353_485 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_485 = qExpansion 1 cmMonMF353_485 := by
  simp only [cmMonZ353_485, cmMonMF353_485, map_thetaZ]
theorem tcert_cmMon353_485 : TCert 414 cmMonZ353_485 cmMon353_485 :=
  (tcert_mono tcert_th353_21 (by omega))

def cmMonZ353_486 : ℤ⟦X⟧ := thetaZ g353_22
def cmMonMF353_486 : ModularForm (Γ 353) 2 := g353_22.thetaForm
theorem map_cmMonZ353_486 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_486 = qExpansion 1 cmMonMF353_486 := by
  simp only [cmMonZ353_486, cmMonMF353_486, map_thetaZ]
theorem tcert_cmMon353_486 : TCert 414 cmMonZ353_486 cmMon353_486 :=
  (tcert_mono tcert_th353_22 (by omega))

def cmMonZ353_487 : ℤ⟦X⟧ := thetaZ g353_23
def cmMonMF353_487 : ModularForm (Γ 353) 2 := g353_23.thetaForm
theorem map_cmMonZ353_487 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_487 = qExpansion 1 cmMonMF353_487 := by
  simp only [cmMonZ353_487, cmMonMF353_487, map_thetaZ]
theorem tcert_cmMon353_487 : TCert 414 cmMonZ353_487 cmMon353_487 :=
  (tcert_mono tcert_th353_23 (by omega))

def cmMonZ353_488 : ℤ⟦X⟧ := thetaZ g353_24
def cmMonMF353_488 : ModularForm (Γ 353) 2 := g353_24.thetaForm
theorem map_cmMonZ353_488 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_488 = qExpansion 1 cmMonMF353_488 := by
  simp only [cmMonZ353_488, cmMonMF353_488, map_thetaZ]
theorem tcert_cmMon353_488 : TCert 414 cmMonZ353_488 cmMon353_488 :=
  (tcert_mono tcert_th353_24 (by omega))

def cmMonZ353_489 : ℤ⟦X⟧ := thetaZ g353_25
def cmMonMF353_489 : ModularForm (Γ 353) 2 := g353_25.thetaForm
theorem map_cmMonZ353_489 : PowerSeries.map (Int.castRingHom ℂ) cmMonZ353_489 = qExpansion 1 cmMonMF353_489 := by
  simp only [cmMonZ353_489, cmMonMF353_489, map_thetaZ]
theorem tcert_cmMon353_489 : TCert 414 cmMonZ353_489 cmMon353_489 :=
  (tcert_mono tcert_th353_25 (by omega))

end

end TauTrack.Level353
