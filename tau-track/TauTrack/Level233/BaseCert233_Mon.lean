/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.X0233
import TauTrack.Level233.EtaCert233
import TauTrack.Level233.BaseCert233_Mon_Raw
import TauTrack.HeegnerDenom.PolyTruncBridge
import TauTrack.HeegnerDenom.CmIdealFourteen

/-!
# Shared `TCert` certificates and `q`-expansion maps for weight-14 CM ideal of `233a1`
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

noncomputable section

namespace TauTrack.Level233

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge
open TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.CmIdealFourteen
open TauTrack.HeegnerBridge.Instances

private theorem fact_prime_233_cm_mon : Fact (Nat.Prime 233) := ⟨prime_233⟩
attribute [local instance] fact_prime_233_cm_mon

private theorem agree_thC_233 {k : ℕ} (hk : k < 27) :
    AgreeTo 273 (thetaZ (lat233 k)) (zN (shC_233 k)) := fun n hn ↦ by
  have htake (l : List ℕ) : zN (l.take 274) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 274)]
  simpa [shC_233, htake] using agree233_sturm k hk n (by omega)

theorem tcert_thC_233_0 : TCert 273 (thetaZ g233_0) thC_val_233_0 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 0) (by decide))).congr thC_233_0_eq
theorem tcert_thC_233_1 : TCert 273 (thetaZ g233_1) thC_val_233_1 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 1) (by decide))).congr thC_233_1_eq
theorem tcert_thC_233_2 : TCert 273 (thetaZ g233_2) thC_val_233_2 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 2) (by decide))).congr thC_233_2_eq
theorem tcert_thC_233_3 : TCert 273 (thetaZ g233_3) thC_val_233_3 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 3) (by decide))).congr thC_233_3_eq
theorem tcert_thC_233_4 : TCert 273 (thetaZ g233_4) thC_val_233_4 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 4) (by decide))).congr thC_233_4_eq
theorem tcert_thC_233_5 : TCert 273 (thetaZ g233_5) thC_val_233_5 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 5) (by decide))).congr thC_233_5_eq
theorem tcert_thC_233_6 : TCert 273 (thetaZ g233_6) thC_val_233_6 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 6) (by decide))).congr thC_233_6_eq
theorem tcert_thC_233_7 : TCert 273 (thetaZ g233_7) thC_val_233_7 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 7) (by decide))).congr thC_233_7_eq
theorem tcert_thC_233_8 : TCert 273 (thetaZ g233_8) thC_val_233_8 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 8) (by decide))).congr thC_233_8_eq
theorem tcert_thC_233_9 : TCert 273 (thetaZ g233_9) thC_val_233_9 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 9) (by decide))).congr thC_233_9_eq
theorem tcert_thC_233_10 : TCert 273 (thetaZ g233_10) thC_val_233_10 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 10) (by decide))).congr thC_233_10_eq
theorem tcert_thC_233_11 : TCert 273 (thetaZ g233_11) thC_val_233_11 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 11) (by decide))).congr thC_233_11_eq
theorem tcert_thC_233_12 : TCert 273 (thetaZ g233_12) thC_val_233_12 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 12) (by decide))).congr thC_233_12_eq
theorem tcert_thC_233_13 : TCert 273 (thetaZ g233_13) thC_val_233_13 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 13) (by decide))).congr thC_233_13_eq
theorem tcert_thC_233_14 : TCert 273 (thetaZ g233_14) thC_val_233_14 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 14) (by decide))).congr thC_233_14_eq
theorem tcert_thC_233_15 : TCert 273 (thetaZ g233_15) thC_val_233_15 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 15) (by decide))).congr thC_233_15_eq
theorem tcert_thC_233_16 : TCert 273 (thetaZ g233_16) thC_val_233_16 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 16) (by decide))).congr thC_233_16_eq
theorem tcert_thC_233_17 : TCert 273 (thetaZ g233_17) thC_val_233_17 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 17) (by decide))).congr thC_233_17_eq
theorem tcert_thC_233_18 : TCert 273 (thetaZ g233_18) thC_val_233_18 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 18) (by decide))).congr thC_233_18_eq
theorem tcert_thC_233_19 : TCert 273 (thetaZ g233_19) thC_val_233_19 := (TCert.of_agreeTo_zN (agree_thC_233 (k := 19) (by decide))).congr thC_233_19_eq
theorem tcert_dthC_233_0 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_0)) dthC_val_233_0 := (tcert_thC_233_0.theta).congr dthC_233_0_eq
theorem tcert_dthC_233_1 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_1)) dthC_val_233_1 := (tcert_thC_233_1.theta).congr dthC_233_1_eq
theorem tcert_dthC_233_2 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_2)) dthC_val_233_2 := (tcert_thC_233_2.theta).congr dthC_233_2_eq
theorem tcert_dthC_233_3 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_3)) dthC_val_233_3 := (tcert_thC_233_3.theta).congr dthC_233_3_eq
theorem tcert_dthC_233_4 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_4)) dthC_val_233_4 := (tcert_thC_233_4.theta).congr dthC_233_4_eq
theorem tcert_dthC_233_5 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_5)) dthC_val_233_5 := (tcert_thC_233_5.theta).congr dthC_233_5_eq
theorem tcert_dthC_233_6 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_6)) dthC_val_233_6 := (tcert_thC_233_6.theta).congr dthC_233_6_eq
theorem tcert_dthC_233_7 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_7)) dthC_val_233_7 := (tcert_thC_233_7.theta).congr dthC_233_7_eq
theorem tcert_dthC_233_8 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_8)) dthC_val_233_8 := (tcert_thC_233_8.theta).congr dthC_233_8_eq
theorem tcert_dthC_233_9 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_9)) dthC_val_233_9 := (tcert_thC_233_9.theta).congr dthC_233_9_eq
theorem tcert_dthC_233_10 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_10)) dthC_val_233_10 := (tcert_thC_233_10.theta).congr dthC_233_10_eq
theorem tcert_dthC_233_11 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_11)) dthC_val_233_11 := (tcert_thC_233_11.theta).congr dthC_233_11_eq
theorem tcert_dthC_233_12 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_12)) dthC_val_233_12 := (tcert_thC_233_12.theta).congr dthC_233_12_eq
theorem tcert_dthC_233_13 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_13)) dthC_val_233_13 := (tcert_thC_233_13.theta).congr dthC_233_13_eq
theorem tcert_dthC_233_14 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_14)) dthC_val_233_14 := (tcert_thC_233_14.theta).congr dthC_233_14_eq
theorem tcert_dthC_233_15 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_15)) dthC_val_233_15 := (tcert_thC_233_15.theta).congr dthC_233_15_eq
theorem tcert_dthC_233_16 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_16)) dthC_val_233_16 := (tcert_thC_233_16.theta).congr dthC_233_16_eq
theorem tcert_dthC_233_17 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_17)) dthC_val_233_17 := (tcert_thC_233_17.theta).congr dthC_233_17_eq
theorem tcert_dthC_233_18 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_18)) dthC_val_233_18 := (tcert_thC_233_18.theta).congr dthC_233_18_eq
theorem tcert_dthC_233_19 : TCert 273 (Szpiro.Cartier.theta (thetaZ g233_19)) dthC_val_233_19 := (tcert_thC_233_19.theta).congr dthC_233_19_eq

theorem tcert_e4C_233 : TCert 273 (e4Z) e4C_val_233 :=
  (TCert.of_agreeTo_zT (fun n hn ↦ by
    have htake : zT (e4Tab233.take 274) n = zT e4Tab233 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 274)]
    simpa [htake] using agreeZ_e4_233 n (by omega))).congr e4C_233_eq
theorem tcert_e4NC_233 : TCert 273 (e4NZ 233) e4NC_val_233 :=
  (TCert.of_agreeTo_zT (fun n hn ↦ by
    have htake : zT (e4NTab233.take 274) n = zT e4NTab233 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 274)]
    simpa [htake] using agreeZ_e4N_233 n (by omega))).congr e4NC_233_eq
theorem tcert_e6C_233 : TCert 273 (e6Z) e6C_val_233 :=
  (TCert.of_agreeTo_zT (fun n hn ↦ by
    have htake : zT (e6Tab233.take 274) n = zT e6Tab233 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 274)]
    simpa [htake] using agreeZ_e6_233 n (by omega))).congr e6C_233_eq
theorem tcert_e6NC_233 : TCert 273 (e6NZ 233) e6NC_val_233 :=
  (TCert.of_agreeTo_zT (fun n hn ↦ by
    have htake : zT (e6NTab233.take 274) n = zT e6NTab233 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 274)]
    simpa [htake] using agreeZ_e6N_233 n (by omega))).congr e6NC_233_eq
theorem tcert_pentC_233 : TCert 273 (PowerSeries.pentagonalSeries ℤ) pentC_val_233 :=
  (TCert.of_agreeTo_zT (fun n hn ↦ by
    have htake : zT (pentTab233.take 274) n = zT pentTab233 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 274)]
    simpa [htake] using agreeZ_pent233 n (by omega))).congr pentC_233_eq
theorem tcert_de4C_233 : TCert 273 (Szpiro.Cartier.theta e4Z) de4C_val_233 :=
  (TCert.of_agreeTo_zT (fun n hn ↦ by
    have htake : zT (de4Tab233.take 274) n = zT de4Tab233 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 274)]
    simpa [htake] using agreeZ_de4_233 n (by omega))).congr de4C_233_eq
theorem tcert_de4NC_233 : TCert 273 (Szpiro.Cartier.theta (e4NZ 233)) de4NC_val_233 :=
  (TCert.of_agreeTo_zT (fun n hn ↦ by
    have htake : zT (de4NTab233.take 274) n = zT de4NTab233 n := by
      simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 274)]
    simpa [htake] using agreeZ_de4N_233 n (by omega))).congr de4NC_233_eq

def E4_2Z_233 : ℤ⟦X⟧ := e4Z * e4Z
def E4_3Z_233 : ℤ⟦X⟧ := E4_2Z_233 * e4Z
def E4E6Z_233 : ℤ⟦X⟧ := e4Z * e6Z
def E42E6Z_233 : ℤ⟦X⟧ := E4_2Z_233 * e6Z
def ZDelZ_233 : ℤ⟦X⟧ := E4_3Z_233 - C 8000 * deltaZ

def E4_2MF_233 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((e4Form 233).mul (e4Form 233))
def E4_3MF_233 : ModularForm (Γ 233) 12 := ModularForm.mcast (by norm_num) (E4_2MF_233.mul (e4Form 233))
def E4E6MF_233 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) ((e4Form 233).mul (e6Form 233))
def E42E6MF_233 : ModularForm (Γ 233) 14 := ModularForm.mcast (by norm_num) (E4_2MF_233.mul (e6Form 233))
def ZDelMF_233 : ModularForm (Γ 233) 12 := E4_3MF_233 - (8000 : ℂ) • deltaFormN 233

theorem tcert_E4_2C_233 : TCert 273 E4_2Z_233 tabE4_2C_val_233 := (tcert_e4C_233.mul tcert_e4C_233).congr tabE4_2C_233_eq
theorem tcert_E4_3C_233 : TCert 273 E4_3Z_233 tabE4_3C_val_233 := (tcert_E4_2C_233.mul tcert_e4C_233).congr tabE4_3C_233_eq
theorem tcert_E4E6C_233 : TCert 273 E4E6Z_233 tabE4E6C_val_233 := (tcert_e4C_233.mul tcert_e6C_233).congr tabE4E6C_233_eq
theorem tcert_E42E6C_233 : TCert 273 E42E6Z_233 tabE42E6C_val_233 := (tcert_E4_2C_233.mul tcert_e6C_233).congr tabE42E6C_233_eq
theorem tcert_DelC_233 : TCert 273 deltaZ tabDelC_val_233 := by
  have hp2 : TCert 273 (PowerSeries.pentagonalSeries ℤ ^ 2) tabP2C_val_233 := by
    rw [sq]; exact (tcert_pentC_233.mul tcert_pentC_233).congr tabP2C_233_eq
  have hp4 : TCert 273 (PowerSeries.pentagonalSeries ℤ ^ 4) tabP4C_val_233 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact (hp2.mul hp2).congr tabP4C_233_eq
  have hp8 : TCert 273 (PowerSeries.pentagonalSeries ℤ ^ 8) tabP8C_val_233 := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]; exact (hp4.mul hp4).congr tabP8C_233_eq
  have hp12 : TCert 273 (PowerSeries.pentagonalSeries ℤ ^ 12) tabP12C_val_233 := by
    rw [show (12 : ℕ) = 8 + 4 by rfl, pow_add]; exact (hp8.mul hp4).congr tabP12C_233_eq
  have hp24 : TCert 273 (PowerSeries.pentagonalSeries ℤ ^ 24) tabP24C_val_233 := by
    rw [show (24 : ℕ) = 12 + 12 by rfl, pow_add]; exact (hp12.mul hp12).congr tabP24C_233_eq
  have hdel : deltaZ = PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24 := by simp [deltaZ]
  rw [hdel]; exact (hp24.X_pow_mul).congr tabDelC_233_eq
theorem tcert_ZDelC_233 : TCert 273 ZDelZ_233 tabZDelC_val_233 :=
  (tcert_E4_3C_233.sub (TCert.C_mul (8000) tcert_DelC_233)).congr tabZDelC_233_eq

theorem tcert_E4SubP40_233 : TCert 273 (e4Z - C (39889) * e4NZ 233) tabE4SubP40_233 :=
  (tcert_e4C_233.sub (TCert.C_mul (39889) tcert_e4NC_233)).congr tabE4SubP40_233_eq
theorem tcert_Dp41E4N_233 : TCert 273 (C (52080) * e4NZ 233) tabDp41E4N_233 :=
  (TCert.C_mul (52080) tcert_e4NC_233).congr tabDp41E4N_233_eq
theorem tcert_E6SubP60_233 : TCert 273 (e6Z - C (5531113) * e6NZ 233) tabE6SubP60_233 :=
  (tcert_e6C_233.sub (TCert.C_mul (5531113) tcert_e6NC_233)).congr tabE6SubP60_233_eq
theorem tcert_Dp61E6N_233 : TCert 273 (C (16088040) * e6NZ 233) tabDp61E6N_233 :=
  (TCert.C_mul (16088040) tcert_e6NC_233).congr tabDp61E6N_233_eq
theorem tcert_E4SubP4im_233 : TCert 273 (e4Z - C (39889) * e4NZ 233) tabE4SubP4im_233 :=
  (tcert_e4C_233.sub (TCert.C_mul (39889) tcert_e4NC_233)).congr tabE4SubP4im_233_eq
theorem tcert_P41E4N_233 : TCert 273 (C (-26040) * e4NZ 233) tabP41E4N_233 :=
  (TCert.C_mul (-26040) tcert_e4NC_233).congr tabP41E4N_233_eq
theorem tcert_E6SubP6im_233 : TCert 273 (e6Z - C (5531113) * e6NZ 233) tabE6SubP6im_233 :=
  (tcert_e6C_233.sub (TCert.C_mul (5531113) tcert_e6NC_233)).congr tabE6SubP6im_233_eq
theorem tcert_P61E6N_233 : TCert 273 (C (-8044020) * e6NZ 233) tabP61E6N_233 :=
  (TCert.C_mul (-8044020) tcert_e6NC_233).congr tabP61E6N_233_eq

theorem map_E4_2Z_233 : PowerSeries.map (Int.castRingHom ℂ) E4_2Z_233 = qExpansion 1 E4_2MF_233 := by
  rw [E4_2Z_233, map_mul, map_e4Z 233, E4_2MF_233, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_E4_3Z_233 : PowerSeries.map (Int.castRingHom ℂ) E4_3Z_233 = qExpansion 1 E4_3MF_233 := by
  rw [E4_3Z_233, map_mul, map_E4_2Z_233, map_e4Z 233, E4_3MF_233, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_E4E6Z_233 : PowerSeries.map (Int.castRingHom ℂ) E4E6Z_233 = qExpansion 1 E4E6MF_233 := by
  rw [E4E6Z_233, map_mul, map_e4Z 233, map_e6Z 233, E4E6MF_233, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_E42E6Z_233 : PowerSeries.map (Int.castRingHom ℂ) E42E6Z_233 = qExpansion 1 E42E6MF_233 := by
  rw [E42E6Z_233, map_mul, map_E4_2Z_233, map_e6Z 233, E42E6MF_233, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem qExp_mf_add_233 {w : ℤ} (A B : ModularForm (Γ 233) w) :
    qExpansion 1 (⇑(A + B)) = qExpansion 1 (⇑A) + qExpansion 1 (⇑B) := by
  have hA := ModularFormClass.analyticAt_cuspFunction_zero A one_pos (one_mem_strictPeriods_Gamma0_map 233)
  have hB := ModularFormClass.analyticAt_cuspFunction_zero B one_pos (one_mem_strictPeriods_Gamma0_map 233)
  exact UpperHalfPlane.qExpansion_add hA hB

theorem qExp_mf_sub_233 {w : ℤ} (A B : ModularForm (Γ 233) w) :
    qExpansion 1 (⇑(A - B)) = qExpansion 1 (⇑A) - qExpansion 1 (⇑B) := by
  have hA := ModularFormClass.analyticAt_cuspFunction_zero A one_pos (one_mem_strictPeriods_Gamma0_map 233)
  have hB := ModularFormClass.analyticAt_cuspFunction_zero B one_pos (one_mem_strictPeriods_Gamma0_map 233)
  exact UpperHalfPlane.qExpansion_sub hA hB

theorem qExp_mf_smul_233 {w : ℤ} (c : ℂ) (A : ModularForm (Γ 233) w) :
    qExpansion 1 (⇑(c • A)) = c • qExpansion 1 (⇑A) := by
  have hA := ModularFormClass.analyticAt_cuspFunction_zero A one_pos (one_mem_strictPeriods_Gamma0_map 233)
  exact UpperHalfPlane.qExpansion_smul hA c

theorem qExp_mf_zero_233 {w : ℤ} :
    qExpansion 1 (⇑(0 : ModularForm (Γ 233) w)) = 0 := by
  rw [qExpansion_eq_qExpansionAt (0 : ModularForm (Γ 233) w), map_zero]

theorem map_ZDelZ_233 : PowerSeries.map (Int.castRingHom ℂ) ZDelZ_233 = qExpansion 1 ZDelMF_233 := by
  rw [ZDelZ_233, ZDelMF_233, qExp_mf_sub_233, qExp_mf_smul_233, map_sub, map_mul, map_C, map_E4_3Z_233, map_deltaZ 233, smul_eq_C_mul]
  simp only [eq_intCast, Int.cast_ofNat]

private theorem tcert_fgC_233_0 : TCert 273 bZ_233_0 tabFgC_233_0 := tcert_e4C_233
private theorem tcert_dfgC_233_0 : TCert 273 (Szpiro.Cartier.theta bZ_233_0) tabDFgC_233_0 := tcert_de4C_233
private theorem tcert_fgC_233_1 : TCert 273 bZ_233_1 tabFgC_233_1 := tcert_e4NC_233
private theorem tcert_dfgC_233_1 : TCert 273 (Szpiro.Cartier.theta bZ_233_1) tabDFgC_233_1 := tcert_de4NC_233
private theorem tcert_fgC_233_2 : TCert 273 bZ_233_2 tabFgC_233_2 := (tcert_thC_233_0.mul tcert_thC_233_0).congr tabFgC_233_2_eq
private theorem tcert_dfgC_233_2 : TCert 273 (Szpiro.Cartier.theta bZ_233_2) tabDFgC_233_2 := by
  rw [bZ_233_2, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_0).add (tcert_thC_233_0.mul tcert_dthC_233_0)).congr tabDFgC_233_2_eq
private theorem tcert_fgC_233_3 : TCert 273 bZ_233_3 tabFgC_233_3 := (tcert_thC_233_0.mul tcert_thC_233_1).congr tabFgC_233_3_eq
private theorem tcert_dfgC_233_3 : TCert 273 (Szpiro.Cartier.theta bZ_233_3) tabDFgC_233_3 := by
  rw [bZ_233_3, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_1).add (tcert_thC_233_0.mul tcert_dthC_233_1)).congr tabDFgC_233_3_eq
private theorem tcert_fgC_233_4 : TCert 273 bZ_233_4 tabFgC_233_4 := (tcert_thC_233_0.mul tcert_thC_233_2).congr tabFgC_233_4_eq
private theorem tcert_dfgC_233_4 : TCert 273 (Szpiro.Cartier.theta bZ_233_4) tabDFgC_233_4 := by
  rw [bZ_233_4, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_2).add (tcert_thC_233_0.mul tcert_dthC_233_2)).congr tabDFgC_233_4_eq
private theorem tcert_fgC_233_5 : TCert 273 bZ_233_5 tabFgC_233_5 := (tcert_thC_233_0.mul tcert_thC_233_3).congr tabFgC_233_5_eq
private theorem tcert_dfgC_233_5 : TCert 273 (Szpiro.Cartier.theta bZ_233_5) tabDFgC_233_5 := by
  rw [bZ_233_5, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_3).add (tcert_thC_233_0.mul tcert_dthC_233_3)).congr tabDFgC_233_5_eq
private theorem tcert_fgC_233_6 : TCert 273 bZ_233_6 tabFgC_233_6 := (tcert_thC_233_0.mul tcert_thC_233_4).congr tabFgC_233_6_eq
private theorem tcert_dfgC_233_6 : TCert 273 (Szpiro.Cartier.theta bZ_233_6) tabDFgC_233_6 := by
  rw [bZ_233_6, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_4).add (tcert_thC_233_0.mul tcert_dthC_233_4)).congr tabDFgC_233_6_eq
private theorem tcert_fgC_233_7 : TCert 273 bZ_233_7 tabFgC_233_7 := (tcert_thC_233_0.mul tcert_thC_233_5).congr tabFgC_233_7_eq
private theorem tcert_dfgC_233_7 : TCert 273 (Szpiro.Cartier.theta bZ_233_7) tabDFgC_233_7 := by
  rw [bZ_233_7, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_5).add (tcert_thC_233_0.mul tcert_dthC_233_5)).congr tabDFgC_233_7_eq
private theorem tcert_fgC_233_8 : TCert 273 bZ_233_8 tabFgC_233_8 := (tcert_thC_233_0.mul tcert_thC_233_6).congr tabFgC_233_8_eq
private theorem tcert_dfgC_233_8 : TCert 273 (Szpiro.Cartier.theta bZ_233_8) tabDFgC_233_8 := by
  rw [bZ_233_8, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_6).add (tcert_thC_233_0.mul tcert_dthC_233_6)).congr tabDFgC_233_8_eq
private theorem tcert_fgC_233_9 : TCert 273 bZ_233_9 tabFgC_233_9 := (tcert_thC_233_0.mul tcert_thC_233_7).congr tabFgC_233_9_eq
private theorem tcert_dfgC_233_9 : TCert 273 (Szpiro.Cartier.theta bZ_233_9) tabDFgC_233_9 := by
  rw [bZ_233_9, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_7).add (tcert_thC_233_0.mul tcert_dthC_233_7)).congr tabDFgC_233_9_eq
private theorem tcert_fgC_233_10 : TCert 273 bZ_233_10 tabFgC_233_10 := (tcert_thC_233_0.mul tcert_thC_233_8).congr tabFgC_233_10_eq
private theorem tcert_dfgC_233_10 : TCert 273 (Szpiro.Cartier.theta bZ_233_10) tabDFgC_233_10 := by
  rw [bZ_233_10, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_8).add (tcert_thC_233_0.mul tcert_dthC_233_8)).congr tabDFgC_233_10_eq
private theorem tcert_fgC_233_11 : TCert 273 bZ_233_11 tabFgC_233_11 := (tcert_thC_233_0.mul tcert_thC_233_9).congr tabFgC_233_11_eq
private theorem tcert_dfgC_233_11 : TCert 273 (Szpiro.Cartier.theta bZ_233_11) tabDFgC_233_11 := by
  rw [bZ_233_11, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_9).add (tcert_thC_233_0.mul tcert_dthC_233_9)).congr tabDFgC_233_11_eq
private theorem tcert_fgC_233_12 : TCert 273 bZ_233_12 tabFgC_233_12 := (tcert_thC_233_0.mul tcert_thC_233_10).congr tabFgC_233_12_eq
private theorem tcert_dfgC_233_12 : TCert 273 (Szpiro.Cartier.theta bZ_233_12) tabDFgC_233_12 := by
  rw [bZ_233_12, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_10).add (tcert_thC_233_0.mul tcert_dthC_233_10)).congr tabDFgC_233_12_eq
private theorem tcert_fgC_233_13 : TCert 273 bZ_233_13 tabFgC_233_13 := (tcert_thC_233_0.mul tcert_thC_233_11).congr tabFgC_233_13_eq
private theorem tcert_dfgC_233_13 : TCert 273 (Szpiro.Cartier.theta bZ_233_13) tabDFgC_233_13 := by
  rw [bZ_233_13, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_11).add (tcert_thC_233_0.mul tcert_dthC_233_11)).congr tabDFgC_233_13_eq
private theorem tcert_fgC_233_14 : TCert 273 bZ_233_14 tabFgC_233_14 := (tcert_thC_233_0.mul tcert_thC_233_12).congr tabFgC_233_14_eq
private theorem tcert_dfgC_233_14 : TCert 273 (Szpiro.Cartier.theta bZ_233_14) tabDFgC_233_14 := by
  rw [bZ_233_14, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_12).add (tcert_thC_233_0.mul tcert_dthC_233_12)).congr tabDFgC_233_14_eq
private theorem tcert_fgC_233_15 : TCert 273 bZ_233_15 tabFgC_233_15 := (tcert_thC_233_0.mul tcert_thC_233_13).congr tabFgC_233_15_eq
private theorem tcert_dfgC_233_15 : TCert 273 (Szpiro.Cartier.theta bZ_233_15) tabDFgC_233_15 := by
  rw [bZ_233_15, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_13).add (tcert_thC_233_0.mul tcert_dthC_233_13)).congr tabDFgC_233_15_eq
private theorem tcert_fgC_233_16 : TCert 273 bZ_233_16 tabFgC_233_16 := (tcert_thC_233_0.mul tcert_thC_233_14).congr tabFgC_233_16_eq
private theorem tcert_dfgC_233_16 : TCert 273 (Szpiro.Cartier.theta bZ_233_16) tabDFgC_233_16 := by
  rw [bZ_233_16, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_14).add (tcert_thC_233_0.mul tcert_dthC_233_14)).congr tabDFgC_233_16_eq
private theorem tcert_fgC_233_17 : TCert 273 bZ_233_17 tabFgC_233_17 := (tcert_thC_233_0.mul tcert_thC_233_15).congr tabFgC_233_17_eq
private theorem tcert_dfgC_233_17 : TCert 273 (Szpiro.Cartier.theta bZ_233_17) tabDFgC_233_17 := by
  rw [bZ_233_17, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_15).add (tcert_thC_233_0.mul tcert_dthC_233_15)).congr tabDFgC_233_17_eq
private theorem tcert_fgC_233_18 : TCert 273 bZ_233_18 tabFgC_233_18 := (tcert_thC_233_0.mul tcert_thC_233_16).congr tabFgC_233_18_eq
private theorem tcert_dfgC_233_18 : TCert 273 (Szpiro.Cartier.theta bZ_233_18) tabDFgC_233_18 := by
  rw [bZ_233_18, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_16).add (tcert_thC_233_0.mul tcert_dthC_233_16)).congr tabDFgC_233_18_eq
private theorem tcert_fgC_233_19 : TCert 273 bZ_233_19 tabFgC_233_19 := (tcert_thC_233_0.mul tcert_thC_233_17).congr tabFgC_233_19_eq
private theorem tcert_dfgC_233_19 : TCert 273 (Szpiro.Cartier.theta bZ_233_19) tabDFgC_233_19 := by
  rw [bZ_233_19, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_17).add (tcert_thC_233_0.mul tcert_dthC_233_17)).congr tabDFgC_233_19_eq
private theorem tcert_fgC_233_20 : TCert 273 bZ_233_20 tabFgC_233_20 := (tcert_thC_233_0.mul tcert_thC_233_18).congr tabFgC_233_20_eq
private theorem tcert_dfgC_233_20 : TCert 273 (Szpiro.Cartier.theta bZ_233_20) tabDFgC_233_20 := by
  rw [bZ_233_20, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_18).add (tcert_thC_233_0.mul tcert_dthC_233_18)).congr tabDFgC_233_20_eq
private theorem tcert_fgC_233_21 : TCert 273 bZ_233_21 tabFgC_233_21 := (tcert_thC_233_0.mul tcert_thC_233_19).congr tabFgC_233_21_eq
private theorem tcert_dfgC_233_21 : TCert 273 (Szpiro.Cartier.theta bZ_233_21) tabDFgC_233_21 := by
  rw [bZ_233_21, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_0.mul tcert_thC_233_19).add (tcert_thC_233_0.mul tcert_dthC_233_19)).congr tabDFgC_233_21_eq
private theorem tcert_fgC_233_22 : TCert 273 bZ_233_22 tabFgC_233_22 := (tcert_thC_233_1.mul tcert_thC_233_1).congr tabFgC_233_22_eq
private theorem tcert_dfgC_233_22 : TCert 273 (Szpiro.Cartier.theta bZ_233_22) tabDFgC_233_22 := by
  rw [bZ_233_22, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_1).add (tcert_thC_233_1.mul tcert_dthC_233_1)).congr tabDFgC_233_22_eq
private theorem tcert_fgC_233_23 : TCert 273 bZ_233_23 tabFgC_233_23 := (tcert_thC_233_1.mul tcert_thC_233_2).congr tabFgC_233_23_eq
private theorem tcert_dfgC_233_23 : TCert 273 (Szpiro.Cartier.theta bZ_233_23) tabDFgC_233_23 := by
  rw [bZ_233_23, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_2).add (tcert_thC_233_1.mul tcert_dthC_233_2)).congr tabDFgC_233_23_eq
private theorem tcert_fgC_233_24 : TCert 273 bZ_233_24 tabFgC_233_24 := (tcert_thC_233_1.mul tcert_thC_233_3).congr tabFgC_233_24_eq
private theorem tcert_dfgC_233_24 : TCert 273 (Szpiro.Cartier.theta bZ_233_24) tabDFgC_233_24 := by
  rw [bZ_233_24, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_3).add (tcert_thC_233_1.mul tcert_dthC_233_3)).congr tabDFgC_233_24_eq
private theorem tcert_fgC_233_25 : TCert 273 bZ_233_25 tabFgC_233_25 := (tcert_thC_233_1.mul tcert_thC_233_4).congr tabFgC_233_25_eq
private theorem tcert_dfgC_233_25 : TCert 273 (Szpiro.Cartier.theta bZ_233_25) tabDFgC_233_25 := by
  rw [bZ_233_25, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_4).add (tcert_thC_233_1.mul tcert_dthC_233_4)).congr tabDFgC_233_25_eq
private theorem tcert_fgC_233_26 : TCert 273 bZ_233_26 tabFgC_233_26 := (tcert_thC_233_1.mul tcert_thC_233_5).congr tabFgC_233_26_eq
private theorem tcert_dfgC_233_26 : TCert 273 (Szpiro.Cartier.theta bZ_233_26) tabDFgC_233_26 := by
  rw [bZ_233_26, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_5).add (tcert_thC_233_1.mul tcert_dthC_233_5)).congr tabDFgC_233_26_eq
private theorem tcert_fgC_233_27 : TCert 273 bZ_233_27 tabFgC_233_27 := (tcert_thC_233_1.mul tcert_thC_233_6).congr tabFgC_233_27_eq
private theorem tcert_dfgC_233_27 : TCert 273 (Szpiro.Cartier.theta bZ_233_27) tabDFgC_233_27 := by
  rw [bZ_233_27, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_6).add (tcert_thC_233_1.mul tcert_dthC_233_6)).congr tabDFgC_233_27_eq
private theorem tcert_fgC_233_28 : TCert 273 bZ_233_28 tabFgC_233_28 := (tcert_thC_233_1.mul tcert_thC_233_7).congr tabFgC_233_28_eq
private theorem tcert_dfgC_233_28 : TCert 273 (Szpiro.Cartier.theta bZ_233_28) tabDFgC_233_28 := by
  rw [bZ_233_28, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_7).add (tcert_thC_233_1.mul tcert_dthC_233_7)).congr tabDFgC_233_28_eq
private theorem tcert_fgC_233_29 : TCert 273 bZ_233_29 tabFgC_233_29 := (tcert_thC_233_1.mul tcert_thC_233_8).congr tabFgC_233_29_eq
private theorem tcert_dfgC_233_29 : TCert 273 (Szpiro.Cartier.theta bZ_233_29) tabDFgC_233_29 := by
  rw [bZ_233_29, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_8).add (tcert_thC_233_1.mul tcert_dthC_233_8)).congr tabDFgC_233_29_eq
private theorem tcert_fgC_233_30 : TCert 273 bZ_233_30 tabFgC_233_30 := (tcert_thC_233_1.mul tcert_thC_233_9).congr tabFgC_233_30_eq
private theorem tcert_dfgC_233_30 : TCert 273 (Szpiro.Cartier.theta bZ_233_30) tabDFgC_233_30 := by
  rw [bZ_233_30, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_9).add (tcert_thC_233_1.mul tcert_dthC_233_9)).congr tabDFgC_233_30_eq
private theorem tcert_fgC_233_31 : TCert 273 bZ_233_31 tabFgC_233_31 := (tcert_thC_233_1.mul tcert_thC_233_10).congr tabFgC_233_31_eq
private theorem tcert_dfgC_233_31 : TCert 273 (Szpiro.Cartier.theta bZ_233_31) tabDFgC_233_31 := by
  rw [bZ_233_31, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_10).add (tcert_thC_233_1.mul tcert_dthC_233_10)).congr tabDFgC_233_31_eq
private theorem tcert_fgC_233_32 : TCert 273 bZ_233_32 tabFgC_233_32 := (tcert_thC_233_1.mul tcert_thC_233_11).congr tabFgC_233_32_eq
private theorem tcert_dfgC_233_32 : TCert 273 (Szpiro.Cartier.theta bZ_233_32) tabDFgC_233_32 := by
  rw [bZ_233_32, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_11).add (tcert_thC_233_1.mul tcert_dthC_233_11)).congr tabDFgC_233_32_eq
private theorem tcert_fgC_233_33 : TCert 273 bZ_233_33 tabFgC_233_33 := (tcert_thC_233_1.mul tcert_thC_233_12).congr tabFgC_233_33_eq
private theorem tcert_dfgC_233_33 : TCert 273 (Szpiro.Cartier.theta bZ_233_33) tabDFgC_233_33 := by
  rw [bZ_233_33, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_12).add (tcert_thC_233_1.mul tcert_dthC_233_12)).congr tabDFgC_233_33_eq
private theorem tcert_fgC_233_34 : TCert 273 bZ_233_34 tabFgC_233_34 := (tcert_thC_233_1.mul tcert_thC_233_13).congr tabFgC_233_34_eq
private theorem tcert_dfgC_233_34 : TCert 273 (Szpiro.Cartier.theta bZ_233_34) tabDFgC_233_34 := by
  rw [bZ_233_34, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_13).add (tcert_thC_233_1.mul tcert_dthC_233_13)).congr tabDFgC_233_34_eq
private theorem tcert_fgC_233_35 : TCert 273 bZ_233_35 tabFgC_233_35 := (tcert_thC_233_1.mul tcert_thC_233_14).congr tabFgC_233_35_eq
private theorem tcert_dfgC_233_35 : TCert 273 (Szpiro.Cartier.theta bZ_233_35) tabDFgC_233_35 := by
  rw [bZ_233_35, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_14).add (tcert_thC_233_1.mul tcert_dthC_233_14)).congr tabDFgC_233_35_eq
private theorem tcert_fgC_233_36 : TCert 273 bZ_233_36 tabFgC_233_36 := (tcert_thC_233_1.mul tcert_thC_233_15).congr tabFgC_233_36_eq
private theorem tcert_dfgC_233_36 : TCert 273 (Szpiro.Cartier.theta bZ_233_36) tabDFgC_233_36 := by
  rw [bZ_233_36, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_15).add (tcert_thC_233_1.mul tcert_dthC_233_15)).congr tabDFgC_233_36_eq
private theorem tcert_fgC_233_37 : TCert 273 bZ_233_37 tabFgC_233_37 := (tcert_thC_233_1.mul tcert_thC_233_16).congr tabFgC_233_37_eq
private theorem tcert_dfgC_233_37 : TCert 273 (Szpiro.Cartier.theta bZ_233_37) tabDFgC_233_37 := by
  rw [bZ_233_37, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_16).add (tcert_thC_233_1.mul tcert_dthC_233_16)).congr tabDFgC_233_37_eq
private theorem tcert_fgC_233_38 : TCert 273 bZ_233_38 tabFgC_233_38 := (tcert_thC_233_1.mul tcert_thC_233_17).congr tabFgC_233_38_eq
private theorem tcert_dfgC_233_38 : TCert 273 (Szpiro.Cartier.theta bZ_233_38) tabDFgC_233_38 := by
  rw [bZ_233_38, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_17).add (tcert_thC_233_1.mul tcert_dthC_233_17)).congr tabDFgC_233_38_eq
private theorem tcert_fgC_233_39 : TCert 273 bZ_233_39 tabFgC_233_39 := (tcert_thC_233_1.mul tcert_thC_233_18).congr tabFgC_233_39_eq
private theorem tcert_dfgC_233_39 : TCert 273 (Szpiro.Cartier.theta bZ_233_39) tabDFgC_233_39 := by
  rw [bZ_233_39, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_18).add (tcert_thC_233_1.mul tcert_dthC_233_18)).congr tabDFgC_233_39_eq
private theorem tcert_fgC_233_40 : TCert 273 bZ_233_40 tabFgC_233_40 := (tcert_thC_233_1.mul tcert_thC_233_19).congr tabFgC_233_40_eq
private theorem tcert_dfgC_233_40 : TCert 273 (Szpiro.Cartier.theta bZ_233_40) tabDFgC_233_40 := by
  rw [bZ_233_40, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_1.mul tcert_thC_233_19).add (tcert_thC_233_1.mul tcert_dthC_233_19)).congr tabDFgC_233_40_eq
private theorem tcert_fgC_233_41 : TCert 273 bZ_233_41 tabFgC_233_41 := (tcert_thC_233_2.mul tcert_thC_233_2).congr tabFgC_233_41_eq
private theorem tcert_dfgC_233_41 : TCert 273 (Szpiro.Cartier.theta bZ_233_41) tabDFgC_233_41 := by
  rw [bZ_233_41, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_2).add (tcert_thC_233_2.mul tcert_dthC_233_2)).congr tabDFgC_233_41_eq
private theorem tcert_fgC_233_42 : TCert 273 bZ_233_42 tabFgC_233_42 := (tcert_thC_233_2.mul tcert_thC_233_3).congr tabFgC_233_42_eq
private theorem tcert_dfgC_233_42 : TCert 273 (Szpiro.Cartier.theta bZ_233_42) tabDFgC_233_42 := by
  rw [bZ_233_42, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_3).add (tcert_thC_233_2.mul tcert_dthC_233_3)).congr tabDFgC_233_42_eq
private theorem tcert_fgC_233_43 : TCert 273 bZ_233_43 tabFgC_233_43 := (tcert_thC_233_2.mul tcert_thC_233_4).congr tabFgC_233_43_eq
private theorem tcert_dfgC_233_43 : TCert 273 (Szpiro.Cartier.theta bZ_233_43) tabDFgC_233_43 := by
  rw [bZ_233_43, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_4).add (tcert_thC_233_2.mul tcert_dthC_233_4)).congr tabDFgC_233_43_eq
private theorem tcert_fgC_233_44 : TCert 273 bZ_233_44 tabFgC_233_44 := (tcert_thC_233_2.mul tcert_thC_233_5).congr tabFgC_233_44_eq
private theorem tcert_dfgC_233_44 : TCert 273 (Szpiro.Cartier.theta bZ_233_44) tabDFgC_233_44 := by
  rw [bZ_233_44, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_5).add (tcert_thC_233_2.mul tcert_dthC_233_5)).congr tabDFgC_233_44_eq
private theorem tcert_fgC_233_45 : TCert 273 bZ_233_45 tabFgC_233_45 := (tcert_thC_233_2.mul tcert_thC_233_6).congr tabFgC_233_45_eq
private theorem tcert_dfgC_233_45 : TCert 273 (Szpiro.Cartier.theta bZ_233_45) tabDFgC_233_45 := by
  rw [bZ_233_45, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_6).add (tcert_thC_233_2.mul tcert_dthC_233_6)).congr tabDFgC_233_45_eq
private theorem tcert_fgC_233_46 : TCert 273 bZ_233_46 tabFgC_233_46 := (tcert_thC_233_2.mul tcert_thC_233_7).congr tabFgC_233_46_eq
private theorem tcert_dfgC_233_46 : TCert 273 (Szpiro.Cartier.theta bZ_233_46) tabDFgC_233_46 := by
  rw [bZ_233_46, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_7).add (tcert_thC_233_2.mul tcert_dthC_233_7)).congr tabDFgC_233_46_eq
private theorem tcert_fgC_233_47 : TCert 273 bZ_233_47 tabFgC_233_47 := (tcert_thC_233_2.mul tcert_thC_233_8).congr tabFgC_233_47_eq
private theorem tcert_dfgC_233_47 : TCert 273 (Szpiro.Cartier.theta bZ_233_47) tabDFgC_233_47 := by
  rw [bZ_233_47, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_8).add (tcert_thC_233_2.mul tcert_dthC_233_8)).congr tabDFgC_233_47_eq
private theorem tcert_fgC_233_48 : TCert 273 bZ_233_48 tabFgC_233_48 := (tcert_thC_233_2.mul tcert_thC_233_13).congr tabFgC_233_48_eq
private theorem tcert_dfgC_233_48 : TCert 273 (Szpiro.Cartier.theta bZ_233_48) tabDFgC_233_48 := by
  rw [bZ_233_48, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_13).add (tcert_thC_233_2.mul tcert_dthC_233_13)).congr tabDFgC_233_48_eq
private theorem tcert_fgC_233_49 : TCert 273 bZ_233_49 tabFgC_233_49 := (tcert_thC_233_2.mul tcert_thC_233_14).congr tabFgC_233_49_eq
private theorem tcert_dfgC_233_49 : TCert 273 (Szpiro.Cartier.theta bZ_233_49) tabDFgC_233_49 := by
  rw [bZ_233_49, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_14).add (tcert_thC_233_2.mul tcert_dthC_233_14)).congr tabDFgC_233_49_eq
private theorem tcert_fgC_233_50 : TCert 273 bZ_233_50 tabFgC_233_50 := (tcert_thC_233_2.mul tcert_thC_233_15).congr tabFgC_233_50_eq
private theorem tcert_dfgC_233_50 : TCert 273 (Szpiro.Cartier.theta bZ_233_50) tabDFgC_233_50 := by
  rw [bZ_233_50, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_15).add (tcert_thC_233_2.mul tcert_dthC_233_15)).congr tabDFgC_233_50_eq
private theorem tcert_fgC_233_51 : TCert 273 bZ_233_51 tabFgC_233_51 := (tcert_thC_233_2.mul tcert_thC_233_16).congr tabFgC_233_51_eq
private theorem tcert_dfgC_233_51 : TCert 273 (Szpiro.Cartier.theta bZ_233_51) tabDFgC_233_51 := by
  rw [bZ_233_51, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_16).add (tcert_thC_233_2.mul tcert_dthC_233_16)).congr tabDFgC_233_51_eq
private theorem tcert_fgC_233_52 : TCert 273 bZ_233_52 tabFgC_233_52 := (tcert_thC_233_2.mul tcert_thC_233_17).congr tabFgC_233_52_eq
private theorem tcert_dfgC_233_52 : TCert 273 (Szpiro.Cartier.theta bZ_233_52) tabDFgC_233_52 := by
  rw [bZ_233_52, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_17).add (tcert_thC_233_2.mul tcert_dthC_233_17)).congr tabDFgC_233_52_eq
private theorem tcert_fgC_233_53 : TCert 273 bZ_233_53 tabFgC_233_53 := (tcert_thC_233_2.mul tcert_thC_233_18).congr tabFgC_233_53_eq
private theorem tcert_dfgC_233_53 : TCert 273 (Szpiro.Cartier.theta bZ_233_53) tabDFgC_233_53 := by
  rw [bZ_233_53, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_18).add (tcert_thC_233_2.mul tcert_dthC_233_18)).congr tabDFgC_233_53_eq
private theorem tcert_fgC_233_54 : TCert 273 bZ_233_54 tabFgC_233_54 := (tcert_thC_233_2.mul tcert_thC_233_19).congr tabFgC_233_54_eq
private theorem tcert_dfgC_233_54 : TCert 273 (Szpiro.Cartier.theta bZ_233_54) tabDFgC_233_54 := by
  rw [bZ_233_54, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_2.mul tcert_thC_233_19).add (tcert_thC_233_2.mul tcert_dthC_233_19)).congr tabDFgC_233_54_eq
private theorem tcert_fgC_233_55 : TCert 273 bZ_233_55 tabFgC_233_55 := (tcert_thC_233_3.mul tcert_thC_233_13).congr tabFgC_233_55_eq
private theorem tcert_dfgC_233_55 : TCert 273 (Szpiro.Cartier.theta bZ_233_55) tabDFgC_233_55 := by
  rw [bZ_233_55, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_3.mul tcert_thC_233_13).add (tcert_thC_233_3.mul tcert_dthC_233_13)).congr tabDFgC_233_55_eq
private theorem tcert_fgC_233_56 : TCert 273 bZ_233_56 tabFgC_233_56 := (tcert_thC_233_3.mul tcert_thC_233_14).congr tabFgC_233_56_eq
private theorem tcert_dfgC_233_56 : TCert 273 (Szpiro.Cartier.theta bZ_233_56) tabDFgC_233_56 := by
  rw [bZ_233_56, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_3.mul tcert_thC_233_14).add (tcert_thC_233_3.mul tcert_dthC_233_14)).congr tabDFgC_233_56_eq
private theorem tcert_fgC_233_57 : TCert 273 bZ_233_57 tabFgC_233_57 := (tcert_thC_233_3.mul tcert_thC_233_15).congr tabFgC_233_57_eq
private theorem tcert_dfgC_233_57 : TCert 273 (Szpiro.Cartier.theta bZ_233_57) tabDFgC_233_57 := by
  rw [bZ_233_57, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_3.mul tcert_thC_233_15).add (tcert_thC_233_3.mul tcert_dthC_233_15)).congr tabDFgC_233_57_eq
private theorem tcert_fgC_233_58 : TCert 273 bZ_233_58 tabFgC_233_58 := (tcert_thC_233_3.mul tcert_thC_233_16).congr tabFgC_233_58_eq
private theorem tcert_dfgC_233_58 : TCert 273 (Szpiro.Cartier.theta bZ_233_58) tabDFgC_233_58 := by
  rw [bZ_233_58, Szpiro.Cartier.theta_mul]
  exact ((tcert_dthC_233_3.mul tcert_thC_233_16).add (tcert_thC_233_3.mul tcert_dthC_233_16)).congr tabDFgC_233_58_eq
theorem tcert_Fc_233 : TCert 273 F233 tabFc_val_233 := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((TCert.C_mul (86304725571531) tcert_fgC_233_0)).add (TCert.C_mul (6641809533417380349) tcert_fgC_233_1)).add (TCert.C_mul (10167350247738245520) tcert_fgC_233_2)).add (TCert.C_mul (14560821035861453630) tcert_fgC_233_3)).add (TCert.C_mul (-36331942060429053370) tcert_fgC_233_4)).add (TCert.C_mul (-26935925818019601302) tcert_fgC_233_5)).add (TCert.C_mul (3169559405261372632) tcert_fgC_233_6)).add (TCert.C_mul (-7384545411436143178) tcert_fgC_233_7)).add (TCert.C_mul (14325939268575417990) tcert_fgC_233_8)).add (TCert.C_mul (24449835834904359286) tcert_fgC_233_9)).add (TCert.C_mul (13576893769933768334) tcert_fgC_233_10)).add (TCert.C_mul (-3183050342035875608) tcert_fgC_233_11)).add (TCert.C_mul (-5102828260449473080) tcert_fgC_233_12)).add (TCert.C_mul (18919259993042377092) tcert_fgC_233_13)).add (TCert.C_mul (-22754316517387634606) tcert_fgC_233_14)).add (TCert.C_mul (-6136104237283427400) tcert_fgC_233_15)).add (TCert.C_mul (3355703152912277160) tcert_fgC_233_16)).add (TCert.C_mul (7854435567901183464) tcert_fgC_233_17)).add (TCert.C_mul (-3483128439365841588) tcert_fgC_233_18)).add (TCert.C_mul (9300258235438047024) tcert_fgC_233_19)).add (TCert.C_mul (8381737873391787744) tcert_fgC_233_20)).add (TCert.C_mul (-7628657406873243468) tcert_fgC_233_21)).add (TCert.C_mul (-1540134841873291100) tcert_fgC_233_22)).add (TCert.C_mul (-54059059964706405598) tcert_fgC_233_23)).add (TCert.C_mul (-29768889032200038544) tcert_fgC_233_24)).add (TCert.C_mul (7314678537887878836) tcert_fgC_233_25)).add (TCert.C_mul (-8253170334164820778) tcert_fgC_233_26)).add (TCert.C_mul (47224446072697463840) tcert_fgC_233_27)).add (TCert.C_mul (20342412915770745770) tcert_fgC_233_28)).add (TCert.C_mul (21029002467966183798) tcert_fgC_233_29)).add (TCert.C_mul (-7806709913312047648) tcert_fgC_233_30)).add (TCert.C_mul (7639555899969950204) tcert_fgC_233_31)).add (TCert.C_mul (17552200993966935480) tcert_fgC_233_32)).add (TCert.C_mul (-35162521147960100310) tcert_fgC_233_33)).add (TCert.C_mul (924285760799499840) tcert_fgC_233_34)).add (TCert.C_mul (2019311282657063304) tcert_fgC_233_35)).add (TCert.C_mul (-2591180263216672344) tcert_fgC_233_36)).add (TCert.C_mul (3024093332552271840) tcert_fgC_233_37)).add (TCert.C_mul (54133662188956560) tcert_fgC_233_38)).add (TCert.C_mul (-5057573043785486028) tcert_fgC_233_39)).add (TCert.C_mul (3912306191304748356) tcert_fgC_233_40)).add (TCert.C_mul (12469848815514803202) tcert_fgC_233_41)).add (TCert.C_mul (16615813260411639738) tcert_fgC_233_42)).add (TCert.C_mul (21647960443123556508) tcert_fgC_233_43)).add (TCert.C_mul (8013707211569453232) tcert_fgC_233_44)).add (TCert.C_mul (-7321006670854966266) tcert_fgC_233_45)).add (TCert.C_mul (-27203076069781761132) tcert_fgC_233_46)).add (TCert.C_mul (2036275994448530316) tcert_fgC_233_47)).add (TCert.C_mul (15374793164962563108) tcert_fgC_233_48)).add (TCert.C_mul (-4717015228292431344) tcert_fgC_233_49)).add (TCert.C_mul (-4047672661621395156) tcert_fgC_233_50)).add (TCert.C_mul (-11987059920969302148) tcert_fgC_233_51)).add (TCert.C_mul (6105756256404134568) tcert_fgC_233_52)).add (TCert.C_mul (-33743194080035187300) tcert_fgC_233_53)).add (TCert.C_mul (26879441736154211064) tcert_fgC_233_54)).add (TCert.C_mul (-9991206026078217276) tcert_fgC_233_55)).add (TCert.C_mul (-10690891989105101592) tcert_fgC_233_56)).add (TCert.C_mul (9886441737708715956) tcert_fgC_233_57)).add (TCert.C_mul (-11889296279925029112) tcert_fgC_233_58)).congr tabFc_233_eq
theorem tcert_Gc_233 : TCert 273 G233 tabGc_val_233 := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((TCert.C_mul (140273063968455) tcert_fgC_233_0)).add (TCert.C_mul (1256944437636178185) tcert_fgC_233_1)).add (TCert.C_mul (-9111562196011022610) tcert_fgC_233_2)).add (TCert.C_mul (5382038690322238226) tcert_fgC_233_3)).add (TCert.C_mul (29841564233512175225) tcert_fgC_233_4)).add (TCert.C_mul (-21325479495012762587) tcert_fgC_233_5)).add (TCert.C_mul (-21346845508994727713) tcert_fgC_233_6)).add (TCert.C_mul (-27596755357798910074) tcert_fgC_233_7)).add (TCert.C_mul (-4009145259262263741) tcert_fgC_233_8)).add (TCert.C_mul (-726679524638117834) tcert_fgC_233_9)).add (TCert.C_mul (20962314228555766856) tcert_fgC_233_10)).add (TCert.C_mul (-7115085172002684641) tcert_fgC_233_11)).add (TCert.C_mul (24515741701972847666) tcert_fgC_233_12)).add (TCert.C_mul (15833014305593050662) tcert_fgC_233_13)).add (TCert.C_mul (-624414606661736393) tcert_fgC_233_14)).add (TCert.C_mul (5173908711435455904) tcert_fgC_233_15)).add (TCert.C_mul (-2432071291198578408) tcert_fgC_233_16)).add (TCert.C_mul (1056250229238270000) tcert_fgC_233_17)).add (TCert.C_mul (2833313523803739432) tcert_fgC_233_18)).add (TCert.C_mul (-3958329736040368464) tcert_fgC_233_19)).add (TCert.C_mul (1859959976221446336) tcert_fgC_233_20)).add (TCert.C_mul (2518228320213990096) tcert_fgC_233_21)).add (TCert.C_mul (-12932456202659052308) tcert_fgC_233_22)).add (TCert.C_mul (8528641588469660483) tcert_fgC_233_23)).add (TCert.C_mul (78511649936976403607) tcert_fgC_233_24)).add (TCert.C_mul (-16343901905925444078) tcert_fgC_233_25)).add (TCert.C_mul (10537967985434139476) tcert_fgC_233_26)).add (TCert.C_mul (-60511358612494645789) tcert_fgC_233_27)).add (TCert.C_mul (-2120060254552608250) tcert_fgC_233_28)).add (TCert.C_mul (-28660920785747871735) tcert_fgC_233_29)).add (TCert.C_mul (6614298997337819033) tcert_fgC_233_30)).add (TCert.C_mul (3513521353435595942) tcert_fgC_233_31)).add (TCert.C_mul (20062884455992916610) tcert_fgC_233_32)).add (TCert.C_mul (4036130551721162895) tcert_fgC_233_33)).add (TCert.C_mul (36134073457980984) tcert_fgC_233_34)).add (TCert.C_mul (3847013934629753016) tcert_fgC_233_35)).add (TCert.C_mul (-5499918803899246320) tcert_fgC_233_36)).add (TCert.C_mul (-1002159989124278688) tcert_fgC_233_37)).add (TCert.C_mul (427188292795486800) tcert_fgC_233_38)).add (TCert.C_mul (-6323336263515145608) tcert_fgC_233_39)).add (TCert.C_mul (5370514545128973696) tcert_fgC_233_40)).add (TCert.C_mul (3580383172853842968) tcert_fgC_233_41)).add (TCert.C_mul (82144404537157022298) tcert_fgC_233_42)).add (TCert.C_mul (-15844955465629842105) tcert_fgC_233_43)).add (TCert.C_mul (23918286600002179974) tcert_fgC_233_44)).add (TCert.C_mul (-42807100403468590110) tcert_fgC_233_45)).add (TCert.C_mul (-5351281456031686194) tcert_fgC_233_46)).add (TCert.C_mul (-49955609232713142279) tcert_fgC_233_47)).add (TCert.C_mul (-9465005170781405568) tcert_fgC_233_48)).add (TCert.C_mul (8958555435181734936) tcert_fgC_233_49)).add (TCert.C_mul (-10244702725462292976) tcert_fgC_233_50)).add (TCert.C_mul (4358553554203734672) tcert_fgC_233_51)).add (TCert.C_mul (421795680407351424) tcert_fgC_233_52)).add (TCert.C_mul (-9477417347941556520) tcert_fgC_233_53)).add (TCert.C_mul (-9090618835975467408) tcert_fgC_233_54)).add (TCert.C_mul (1493014089318895656) tcert_fgC_233_55)).add (TCert.C_mul (2864150394615096264) tcert_fgC_233_56)).add (TCert.C_mul (614301992802104832) tcert_fgC_233_57)).add (TCert.C_mul (2804361800214922632) tcert_fgC_233_58)).congr tabGc_233_eq
theorem tcert_dFc_233 : TCert 273 (Szpiro.Cartier.theta F233) tabDFc_val_233 := by
  rw [F233]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
  exact ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((TCert.C_mul (86304725571531) tcert_dfgC_233_0)).add (TCert.C_mul (6641809533417380349) tcert_dfgC_233_1)).add (TCert.C_mul (10167350247738245520) tcert_dfgC_233_2)).add (TCert.C_mul (14560821035861453630) tcert_dfgC_233_3)).add (TCert.C_mul (-36331942060429053370) tcert_dfgC_233_4)).add (TCert.C_mul (-26935925818019601302) tcert_dfgC_233_5)).add (TCert.C_mul (3169559405261372632) tcert_dfgC_233_6)).add (TCert.C_mul (-7384545411436143178) tcert_dfgC_233_7)).add (TCert.C_mul (14325939268575417990) tcert_dfgC_233_8)).add (TCert.C_mul (24449835834904359286) tcert_dfgC_233_9)).add (TCert.C_mul (13576893769933768334) tcert_dfgC_233_10)).add (TCert.C_mul (-3183050342035875608) tcert_dfgC_233_11)).add (TCert.C_mul (-5102828260449473080) tcert_dfgC_233_12)).add (TCert.C_mul (18919259993042377092) tcert_dfgC_233_13)).add (TCert.C_mul (-22754316517387634606) tcert_dfgC_233_14)).add (TCert.C_mul (-6136104237283427400) tcert_dfgC_233_15)).add (TCert.C_mul (3355703152912277160) tcert_dfgC_233_16)).add (TCert.C_mul (7854435567901183464) tcert_dfgC_233_17)).add (TCert.C_mul (-3483128439365841588) tcert_dfgC_233_18)).add (TCert.C_mul (9300258235438047024) tcert_dfgC_233_19)).add (TCert.C_mul (8381737873391787744) tcert_dfgC_233_20)).add (TCert.C_mul (-7628657406873243468) tcert_dfgC_233_21)).add (TCert.C_mul (-1540134841873291100) tcert_dfgC_233_22)).add (TCert.C_mul (-54059059964706405598) tcert_dfgC_233_23)).add (TCert.C_mul (-29768889032200038544) tcert_dfgC_233_24)).add (TCert.C_mul (7314678537887878836) tcert_dfgC_233_25)).add (TCert.C_mul (-8253170334164820778) tcert_dfgC_233_26)).add (TCert.C_mul (47224446072697463840) tcert_dfgC_233_27)).add (TCert.C_mul (20342412915770745770) tcert_dfgC_233_28)).add (TCert.C_mul (21029002467966183798) tcert_dfgC_233_29)).add (TCert.C_mul (-7806709913312047648) tcert_dfgC_233_30)).add (TCert.C_mul (7639555899969950204) tcert_dfgC_233_31)).add (TCert.C_mul (17552200993966935480) tcert_dfgC_233_32)).add (TCert.C_mul (-35162521147960100310) tcert_dfgC_233_33)).add (TCert.C_mul (924285760799499840) tcert_dfgC_233_34)).add (TCert.C_mul (2019311282657063304) tcert_dfgC_233_35)).add (TCert.C_mul (-2591180263216672344) tcert_dfgC_233_36)).add (TCert.C_mul (3024093332552271840) tcert_dfgC_233_37)).add (TCert.C_mul (54133662188956560) tcert_dfgC_233_38)).add (TCert.C_mul (-5057573043785486028) tcert_dfgC_233_39)).add (TCert.C_mul (3912306191304748356) tcert_dfgC_233_40)).add (TCert.C_mul (12469848815514803202) tcert_dfgC_233_41)).add (TCert.C_mul (16615813260411639738) tcert_dfgC_233_42)).add (TCert.C_mul (21647960443123556508) tcert_dfgC_233_43)).add (TCert.C_mul (8013707211569453232) tcert_dfgC_233_44)).add (TCert.C_mul (-7321006670854966266) tcert_dfgC_233_45)).add (TCert.C_mul (-27203076069781761132) tcert_dfgC_233_46)).add (TCert.C_mul (2036275994448530316) tcert_dfgC_233_47)).add (TCert.C_mul (15374793164962563108) tcert_dfgC_233_48)).add (TCert.C_mul (-4717015228292431344) tcert_dfgC_233_49)).add (TCert.C_mul (-4047672661621395156) tcert_dfgC_233_50)).add (TCert.C_mul (-11987059920969302148) tcert_dfgC_233_51)).add (TCert.C_mul (6105756256404134568) tcert_dfgC_233_52)).add (TCert.C_mul (-33743194080035187300) tcert_dfgC_233_53)).add (TCert.C_mul (26879441736154211064) tcert_dfgC_233_54)).add (TCert.C_mul (-9991206026078217276) tcert_dfgC_233_55)).add (TCert.C_mul (-10690891989105101592) tcert_dfgC_233_56)).add (TCert.C_mul (9886441737708715956) tcert_dfgC_233_57)).add (TCert.C_mul (-11889296279925029112) tcert_dfgC_233_58)).congr tabDFc_233_eq
theorem tcert_dGc_233 : TCert 273 (Szpiro.Cartier.theta G233) tabDGc_val_233 := by
  rw [G233]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
  exact ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((TCert.C_mul (140273063968455) tcert_dfgC_233_0)).add (TCert.C_mul (1256944437636178185) tcert_dfgC_233_1)).add (TCert.C_mul (-9111562196011022610) tcert_dfgC_233_2)).add (TCert.C_mul (5382038690322238226) tcert_dfgC_233_3)).add (TCert.C_mul (29841564233512175225) tcert_dfgC_233_4)).add (TCert.C_mul (-21325479495012762587) tcert_dfgC_233_5)).add (TCert.C_mul (-21346845508994727713) tcert_dfgC_233_6)).add (TCert.C_mul (-27596755357798910074) tcert_dfgC_233_7)).add (TCert.C_mul (-4009145259262263741) tcert_dfgC_233_8)).add (TCert.C_mul (-726679524638117834) tcert_dfgC_233_9)).add (TCert.C_mul (20962314228555766856) tcert_dfgC_233_10)).add (TCert.C_mul (-7115085172002684641) tcert_dfgC_233_11)).add (TCert.C_mul (24515741701972847666) tcert_dfgC_233_12)).add (TCert.C_mul (15833014305593050662) tcert_dfgC_233_13)).add (TCert.C_mul (-624414606661736393) tcert_dfgC_233_14)).add (TCert.C_mul (5173908711435455904) tcert_dfgC_233_15)).add (TCert.C_mul (-2432071291198578408) tcert_dfgC_233_16)).add (TCert.C_mul (1056250229238270000) tcert_dfgC_233_17)).add (TCert.C_mul (2833313523803739432) tcert_dfgC_233_18)).add (TCert.C_mul (-3958329736040368464) tcert_dfgC_233_19)).add (TCert.C_mul (1859959976221446336) tcert_dfgC_233_20)).add (TCert.C_mul (2518228320213990096) tcert_dfgC_233_21)).add (TCert.C_mul (-12932456202659052308) tcert_dfgC_233_22)).add (TCert.C_mul (8528641588469660483) tcert_dfgC_233_23)).add (TCert.C_mul (78511649936976403607) tcert_dfgC_233_24)).add (TCert.C_mul (-16343901905925444078) tcert_dfgC_233_25)).add (TCert.C_mul (10537967985434139476) tcert_dfgC_233_26)).add (TCert.C_mul (-60511358612494645789) tcert_dfgC_233_27)).add (TCert.C_mul (-2120060254552608250) tcert_dfgC_233_28)).add (TCert.C_mul (-28660920785747871735) tcert_dfgC_233_29)).add (TCert.C_mul (6614298997337819033) tcert_dfgC_233_30)).add (TCert.C_mul (3513521353435595942) tcert_dfgC_233_31)).add (TCert.C_mul (20062884455992916610) tcert_dfgC_233_32)).add (TCert.C_mul (4036130551721162895) tcert_dfgC_233_33)).add (TCert.C_mul (36134073457980984) tcert_dfgC_233_34)).add (TCert.C_mul (3847013934629753016) tcert_dfgC_233_35)).add (TCert.C_mul (-5499918803899246320) tcert_dfgC_233_36)).add (TCert.C_mul (-1002159989124278688) tcert_dfgC_233_37)).add (TCert.C_mul (427188292795486800) tcert_dfgC_233_38)).add (TCert.C_mul (-6323336263515145608) tcert_dfgC_233_39)).add (TCert.C_mul (5370514545128973696) tcert_dfgC_233_40)).add (TCert.C_mul (3580383172853842968) tcert_dfgC_233_41)).add (TCert.C_mul (82144404537157022298) tcert_dfgC_233_42)).add (TCert.C_mul (-15844955465629842105) tcert_dfgC_233_43)).add (TCert.C_mul (23918286600002179974) tcert_dfgC_233_44)).add (TCert.C_mul (-42807100403468590110) tcert_dfgC_233_45)).add (TCert.C_mul (-5351281456031686194) tcert_dfgC_233_46)).add (TCert.C_mul (-49955609232713142279) tcert_dfgC_233_47)).add (TCert.C_mul (-9465005170781405568) tcert_dfgC_233_48)).add (TCert.C_mul (8958555435181734936) tcert_dfgC_233_49)).add (TCert.C_mul (-10244702725462292976) tcert_dfgC_233_50)).add (TCert.C_mul (4358553554203734672) tcert_dfgC_233_51)).add (TCert.C_mul (421795680407351424) tcert_dfgC_233_52)).add (TCert.C_mul (-9477417347941556520) tcert_dfgC_233_53)).add (TCert.C_mul (-9090618835975467408) tcert_dfgC_233_54)).add (TCert.C_mul (1493014089318895656) tcert_dfgC_233_55)).add (TCert.C_mul (2864150394615096264) tcert_dfgC_233_56)).add (TCert.C_mul (614301992802104832) tcert_dfgC_233_57)).add (TCert.C_mul (2804361800214922632) tcert_dfgC_233_58)).congr tabDGc_233_eq
theorem tcert_Phic_233 : TCert 273 phi233 tabPhic_val_233 := ((((((((((((((TCert.C_mul (1) tcert_thC_233_0)).add (TCert.C_mul (1) tcert_thC_233_1)).add (TCert.C_mul (-2) tcert_thC_233_2)).add (TCert.C_mul (2) tcert_thC_233_3)).add (TCert.C_mul (-6) tcert_thC_233_4)).add (TCert.C_mul (2) tcert_thC_233_5)).add (TCert.C_mul (2) tcert_thC_233_6)).add (TCert.C_mul (2) tcert_thC_233_7)).add (TCert.C_mul (-1) tcert_thC_233_8)).add (TCert.C_mul (-2) tcert_thC_233_9)).add (TCert.C_mul (3) tcert_thC_233_10)).add (TCert.C_mul (-3) tcert_thC_233_11)).add (TCert.C_mul (1) tcert_thC_233_12)).congr tabPhic_233_eq
theorem tcert_Hc_233 : TCert 273 h233 tabHc_val_233 := ((tcert_Fc_233.mul tcert_dGc_233).sub (tcert_Gc_233.mul tcert_dFc_233)).congr tabHc_233_eq

def targZ_233_F : ℤ⟦X⟧ := F233 * E4E6Z_233
def targMF_233_F : ModularForm (Γ 233) 14 := ModularForm.mcast (by norm_num) (F233MF.mul E4E6MF_233)
theorem tcert_targ_233_F : TCert 273 targZ_233_F tabTarg_233_F_val := (tcert_Fc_233.mul tcert_E4E6C_233).congr tabTarg_233_F_eq
theorem map_targ_233_F : PowerSeries.map (Int.castRingHom ℂ) targZ_233_F = qExpansion 1 targMF_233_F := by
  rw [targZ_233_F, map_mul, map_F233, map_E4E6Z_233, targMF_233_F, ModularForm.qExpansion_mcast, qExpansion_mul']
def targZ_233_G : ℤ⟦X⟧ := G233 * E4E6Z_233
def targMF_233_G : ModularForm (Γ 233) 14 := ModularForm.mcast (by norm_num) (G233MF.mul E4E6MF_233)
theorem tcert_targ_233_G : TCert 273 targZ_233_G tabTarg_233_G_val := (tcert_Gc_233.mul tcert_E4E6C_233).congr tabTarg_233_G_eq
theorem map_targ_233_G : PowerSeries.map (Int.castRingHom ℂ) targZ_233_G = qExpansion 1 targMF_233_G := by
  rw [targZ_233_G, map_mul, map_G233, map_E4E6Z_233, targMF_233_G, ModularForm.qExpansion_mcast, qExpansion_mul']
def targZ_233_phi : ℤ⟦X⟧ := phi233 * E4_3Z_233
def targMF_233_phi : ModularForm (Γ 233) 14 := ModularForm.mcast (by norm_num) (phi233MF.mul E4_3MF_233)
theorem tcert_targ_233_phi : TCert 273 targZ_233_phi tabTarg_233_phi_val := (tcert_Phic_233.mul tcert_E4_3C_233).congr tabTarg_233_phi_eq
theorem map_targ_233_phi : PowerSeries.map (Int.castRingHom ℂ) targZ_233_phi = qExpansion 1 targMF_233_phi := by
  rw [targZ_233_phi, map_mul, map_phi233, map_E4_3Z_233, targMF_233_phi, ModularForm.qExpansion_mcast, qExpansion_mul']
def targZ_233_H : ℤ⟦X⟧ := h233 * e4Z
def targMF_233_H : ModularForm (Γ 233) 14 := ModularForm.mcast (by norm_num) (h233MF.mul (e4Form 233))
theorem tcert_targ_233_H : TCert 273 targZ_233_H tabTarg_233_H_val := (tcert_Hc_233.mul tcert_e4C_233).congr tabTarg_233_H_eq
theorem map_targ_233_H : PowerSeries.map (Int.castRingHom ℂ) targZ_233_H = qExpansion 1 targMF_233_H := by
  rw [targZ_233_H, map_mul, map_h233, map_e4Z 233, targMF_233_H, ModularForm.qExpansion_mcast, qExpansion_mul']

def M10Z_233_0 : ℤ⟦X⟧ := ((thetaZ g233_0) * thetaZ g233_0) * e6Z
def M10MF_233_0 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (e6Form 233))
theorem tcert_M10_233_0 : TCert 273 M10Z_233_0 tabM10_233_0 := (((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_e6C_233).congr tabM10_233_0_eq
theorem map_M10_233_0 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_0 = qExpansion 1 M10MF_233_0 := by
  rw [M10Z_233_0, M10MF_233_0]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e6Z 233]
def M10Z_233_1 : ℤ⟦X⟧ := ((thetaZ g233_0) * thetaZ g233_0) * e6NZ 233
def M10MF_233_1 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (e6NForm 233))
theorem tcert_M10_233_1 : TCert 273 M10Z_233_1 tabM10_233_1 := (((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_e6NC_233).congr tabM10_233_1_eq
theorem map_M10_233_1 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_1 = qExpansion 1 M10MF_233_1 := by
  rw [M10Z_233_1, M10MF_233_1]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e6NZ 233]
def M10Z_233_2 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * e4Z
def M10MF_233_2 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (e4Form 233))
theorem tcert_M10_233_2 : TCert 273 M10Z_233_2 tabM10_233_2 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_e4C_233).congr tabM10_233_2_eq
theorem map_M10_233_2 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_2 = qExpansion 1 M10MF_233_2 := by
  rw [M10Z_233_2, M10MF_233_2]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4Z 233]
def M10Z_233_3 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * e4NZ 233
def M10MF_233_3 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (e4NForm 233))
theorem tcert_M10_233_3 : TCert 273 M10Z_233_3 tabM10_233_3 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_e4NC_233).congr tabM10_233_3_eq
theorem map_M10_233_3 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_3 = qExpansion 1 M10MF_233_3 := by
  rw [M10Z_233_3, M10MF_233_3]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4NZ 233]
def M10Z_233_4 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0
def M10MF_233_4 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm))
theorem tcert_M10_233_4 : TCert 273 M10Z_233_4 tabM10_233_4 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).congr tabM10_233_4_eq
theorem map_M10_233_4 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_4 = qExpansion 1 M10MF_233_4 := by
  rw [M10Z_233_4, M10MF_233_4]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_5 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1
def M10MF_233_5 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm))
theorem tcert_M10_233_5 : TCert 273 M10Z_233_5 tabM10_233_5 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).congr tabM10_233_5_eq
theorem map_M10_233_5 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_5 = qExpansion 1 M10MF_233_5 := by
  rw [M10Z_233_5, M10MF_233_5]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_6 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2
def M10MF_233_6 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M10_233_6 : TCert 273 M10Z_233_6 tabM10_233_6 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).congr tabM10_233_6_eq
theorem map_M10_233_6 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_6 = qExpansion 1 M10MF_233_6 := by
  rw [M10Z_233_6, M10MF_233_6]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_7 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3
def M10MF_233_7 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M10_233_7 : TCert 273 M10Z_233_7 tabM10_233_7 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).congr tabM10_233_7_eq
theorem map_M10_233_7 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_7 = qExpansion 1 M10MF_233_7 := by
  rw [M10Z_233_7, M10MF_233_7]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_8 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_4
def M10MF_233_8 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M10_233_8 : TCert 273 M10Z_233_8 tabM10_233_8 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_4).congr tabM10_233_8_eq
theorem map_M10_233_8 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_8 = qExpansion 1 M10MF_233_8 := by
  rw [M10Z_233_8, M10MF_233_8]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_9 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_5
def M10MF_233_9 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M10_233_9 : TCert 273 M10Z_233_9 tabM10_233_9 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_5).congr tabM10_233_9_eq
theorem map_M10_233_9 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_9 = qExpansion 1 M10MF_233_9 := by
  rw [M10Z_233_9, M10MF_233_9]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_10 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_6
def M10MF_233_10 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M10_233_10 : TCert 273 M10Z_233_10 tabM10_233_10 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_6).congr tabM10_233_10_eq
theorem map_M10_233_10 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_10 = qExpansion 1 M10MF_233_10 := by
  rw [M10Z_233_10, M10MF_233_10]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_11 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_7
def M10MF_233_11 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M10_233_11 : TCert 273 M10Z_233_11 tabM10_233_11 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_7).congr tabM10_233_11_eq
theorem map_M10_233_11 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_11 = qExpansion 1 M10MF_233_11 := by
  rw [M10Z_233_11, M10MF_233_11]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_12 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_8
def M10MF_233_12 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M10_233_12 : TCert 273 M10Z_233_12 tabM10_233_12 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_8).congr tabM10_233_12_eq
theorem map_M10_233_12 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_12 = qExpansion 1 M10MF_233_12 := by
  rw [M10Z_233_12, M10MF_233_12]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_13 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_9
def M10MF_233_13 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_9.thetaForm))
theorem tcert_M10_233_13 : TCert 273 M10Z_233_13 tabM10_233_13 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_9).congr tabM10_233_13_eq
theorem map_M10_233_13 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_13 = qExpansion 1 M10MF_233_13 := by
  rw [M10Z_233_13, M10MF_233_13]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_14 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_10
def M10MF_233_14 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_10.thetaForm))
theorem tcert_M10_233_14 : TCert 273 M10Z_233_14 tabM10_233_14 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_10).congr tabM10_233_14_eq
theorem map_M10_233_14 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_14 = qExpansion 1 M10MF_233_14 := by
  rw [M10Z_233_14, M10MF_233_14]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_15 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_11
def M10MF_233_15 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_11.thetaForm))
theorem tcert_M10_233_15 : TCert 273 M10Z_233_15 tabM10_233_15 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_11).congr tabM10_233_15_eq
theorem map_M10_233_15 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_15 = qExpansion 1 M10MF_233_15 := by
  rw [M10Z_233_15, M10MF_233_15]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_16 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_12
def M10MF_233_16 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_12.thetaForm))
theorem tcert_M10_233_16 : TCert 273 M10Z_233_16 tabM10_233_16 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_12).congr tabM10_233_16_eq
theorem map_M10_233_16 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_16 = qExpansion 1 M10MF_233_16 := by
  rw [M10Z_233_16, M10MF_233_16]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_17 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_13
def M10MF_233_17 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_17 : TCert 273 M10Z_233_17 tabM10_233_17 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_13).congr tabM10_233_17_eq
theorem map_M10_233_17 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_17 = qExpansion 1 M10MF_233_17 := by
  rw [M10Z_233_17, M10MF_233_17]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_18 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_14
def M10MF_233_18 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_18 : TCert 273 M10Z_233_18 tabM10_233_18 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_14).congr tabM10_233_18_eq
theorem map_M10_233_18 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_18 = qExpansion 1 M10MF_233_18 := by
  rw [M10Z_233_18, M10MF_233_18]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_19 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_15
def M10MF_233_19 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_19 : TCert 273 M10Z_233_19 tabM10_233_19 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_15).congr tabM10_233_19_eq
theorem map_M10_233_19 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_19 = qExpansion 1 M10MF_233_19 := by
  rw [M10Z_233_19, M10MF_233_19]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_20 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_16
def M10MF_233_20 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_20 : TCert 273 M10Z_233_20 tabM10_233_20 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_16).congr tabM10_233_20_eq
theorem map_M10_233_20 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_20 = qExpansion 1 M10MF_233_20 := by
  rw [M10Z_233_20, M10MF_233_20]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_21 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_17
def M10MF_233_21 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M10_233_21 : TCert 273 M10Z_233_21 tabM10_233_21 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_17).congr tabM10_233_21_eq
theorem map_M10_233_21 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_21 = qExpansion 1 M10MF_233_21 := by
  rw [M10Z_233_21, M10MF_233_21]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_22 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_18
def M10MF_233_22 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M10_233_22 : TCert 273 M10Z_233_22 tabM10_233_22 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_18).congr tabM10_233_22_eq
theorem map_M10_233_22 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_22 = qExpansion 1 M10MF_233_22 := by
  rw [M10Z_233_22, M10MF_233_22]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_23 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_19
def M10MF_233_23 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M10_233_23 : TCert 273 M10Z_233_23 tabM10_233_23 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_19).congr tabM10_233_23_eq
theorem map_M10_233_23 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_23 = qExpansion 1 M10MF_233_23 := by
  rw [M10Z_233_23, M10MF_233_23]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_24 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1
def M10MF_233_24 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm))
theorem tcert_M10_233_24 : TCert 273 M10Z_233_24 tabM10_233_24 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).congr tabM10_233_24_eq
theorem map_M10_233_24 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_24 = qExpansion 1 M10MF_233_24 := by
  rw [M10Z_233_24, M10MF_233_24]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_25 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2
def M10MF_233_25 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M10_233_25 : TCert 273 M10Z_233_25 tabM10_233_25 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).congr tabM10_233_25_eq
theorem map_M10_233_25 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_25 = qExpansion 1 M10MF_233_25 := by
  rw [M10Z_233_25, M10MF_233_25]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_26 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_3
def M10MF_233_26 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M10_233_26 : TCert 273 M10Z_233_26 tabM10_233_26 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_3).congr tabM10_233_26_eq
theorem map_M10_233_26 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_26 = qExpansion 1 M10MF_233_26 := by
  rw [M10Z_233_26, M10MF_233_26]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_27 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_4
def M10MF_233_27 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M10_233_27 : TCert 273 M10Z_233_27 tabM10_233_27 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_4).congr tabM10_233_27_eq
theorem map_M10_233_27 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_27 = qExpansion 1 M10MF_233_27 := by
  rw [M10Z_233_27, M10MF_233_27]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_28 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_5
def M10MF_233_28 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M10_233_28 : TCert 273 M10Z_233_28 tabM10_233_28 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_5).congr tabM10_233_28_eq
theorem map_M10_233_28 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_28 = qExpansion 1 M10MF_233_28 := by
  rw [M10Z_233_28, M10MF_233_28]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_29 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_6
def M10MF_233_29 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M10_233_29 : TCert 273 M10Z_233_29 tabM10_233_29 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_6).congr tabM10_233_29_eq
theorem map_M10_233_29 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_29 = qExpansion 1 M10MF_233_29 := by
  rw [M10Z_233_29, M10MF_233_29]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_30 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_7
def M10MF_233_30 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M10_233_30 : TCert 273 M10Z_233_30 tabM10_233_30 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_7).congr tabM10_233_30_eq
theorem map_M10_233_30 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_30 = qExpansion 1 M10MF_233_30 := by
  rw [M10Z_233_30, M10MF_233_30]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_31 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_8
def M10MF_233_31 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M10_233_31 : TCert 273 M10Z_233_31 tabM10_233_31 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_8).congr tabM10_233_31_eq
theorem map_M10_233_31 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_31 = qExpansion 1 M10MF_233_31 := by
  rw [M10Z_233_31, M10MF_233_31]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_32 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_9
def M10MF_233_32 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_9.thetaForm))
theorem tcert_M10_233_32 : TCert 273 M10Z_233_32 tabM10_233_32 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_9).congr tabM10_233_32_eq
theorem map_M10_233_32 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_32 = qExpansion 1 M10MF_233_32 := by
  rw [M10Z_233_32, M10MF_233_32]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_33 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_10
def M10MF_233_33 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_10.thetaForm))
theorem tcert_M10_233_33 : TCert 273 M10Z_233_33 tabM10_233_33 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_10).congr tabM10_233_33_eq
theorem map_M10_233_33 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_33 = qExpansion 1 M10MF_233_33 := by
  rw [M10Z_233_33, M10MF_233_33]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_34 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_11
def M10MF_233_34 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_11.thetaForm))
theorem tcert_M10_233_34 : TCert 273 M10Z_233_34 tabM10_233_34 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_11).congr tabM10_233_34_eq
theorem map_M10_233_34 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_34 = qExpansion 1 M10MF_233_34 := by
  rw [M10Z_233_34, M10MF_233_34]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_35 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_12
def M10MF_233_35 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_12.thetaForm))
theorem tcert_M10_233_35 : TCert 273 M10Z_233_35 tabM10_233_35 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_12).congr tabM10_233_35_eq
theorem map_M10_233_35 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_35 = qExpansion 1 M10MF_233_35 := by
  rw [M10Z_233_35, M10MF_233_35]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_36 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_13
def M10MF_233_36 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_36 : TCert 273 M10Z_233_36 tabM10_233_36 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_13).congr tabM10_233_36_eq
theorem map_M10_233_36 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_36 = qExpansion 1 M10MF_233_36 := by
  rw [M10Z_233_36, M10MF_233_36]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_37 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_14
def M10MF_233_37 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_37 : TCert 273 M10Z_233_37 tabM10_233_37 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_14).congr tabM10_233_37_eq
theorem map_M10_233_37 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_37 = qExpansion 1 M10MF_233_37 := by
  rw [M10Z_233_37, M10MF_233_37]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_38 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_15
def M10MF_233_38 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_38 : TCert 273 M10Z_233_38 tabM10_233_38 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_15).congr tabM10_233_38_eq
theorem map_M10_233_38 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_38 = qExpansion 1 M10MF_233_38 := by
  rw [M10Z_233_38, M10MF_233_38]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_39 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_16
def M10MF_233_39 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_39 : TCert 273 M10Z_233_39 tabM10_233_39 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_16).congr tabM10_233_39_eq
theorem map_M10_233_39 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_39 = qExpansion 1 M10MF_233_39 := by
  rw [M10Z_233_39, M10MF_233_39]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_40 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_17
def M10MF_233_40 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M10_233_40 : TCert 273 M10Z_233_40 tabM10_233_40 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_17).congr tabM10_233_40_eq
theorem map_M10_233_40 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_40 = qExpansion 1 M10MF_233_40 := by
  rw [M10Z_233_40, M10MF_233_40]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_41 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_18
def M10MF_233_41 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M10_233_41 : TCert 273 M10Z_233_41 tabM10_233_41 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_18).congr tabM10_233_41_eq
theorem map_M10_233_41 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_41 = qExpansion 1 M10MF_233_41 := by
  rw [M10Z_233_41, M10MF_233_41]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_42 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_19
def M10MF_233_42 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M10_233_42 : TCert 273 M10Z_233_42 tabM10_233_42 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_19).congr tabM10_233_42_eq
theorem map_M10_233_42 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_42 = qExpansion 1 M10MF_233_42 := by
  rw [M10Z_233_42, M10MF_233_42]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_43 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_2
def M10MF_233_43 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M10_233_43 : TCert 273 M10Z_233_43 tabM10_233_43 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_2).congr tabM10_233_43_eq
theorem map_M10_233_43 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_43 = qExpansion 1 M10MF_233_43 := by
  rw [M10Z_233_43, M10MF_233_43]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_44 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_3
def M10MF_233_44 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M10_233_44 : TCert 273 M10Z_233_44 tabM10_233_44 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_3).congr tabM10_233_44_eq
theorem map_M10_233_44 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_44 = qExpansion 1 M10MF_233_44 := by
  rw [M10Z_233_44, M10MF_233_44]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_45 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_4
def M10MF_233_45 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M10_233_45 : TCert 273 M10Z_233_45 tabM10_233_45 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_4).congr tabM10_233_45_eq
theorem map_M10_233_45 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_45 = qExpansion 1 M10MF_233_45 := by
  rw [M10Z_233_45, M10MF_233_45]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_46 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_5
def M10MF_233_46 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M10_233_46 : TCert 273 M10Z_233_46 tabM10_233_46 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_5).congr tabM10_233_46_eq
theorem map_M10_233_46 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_46 = qExpansion 1 M10MF_233_46 := by
  rw [M10Z_233_46, M10MF_233_46]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_47 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_6
def M10MF_233_47 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M10_233_47 : TCert 273 M10Z_233_47 tabM10_233_47 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_6).congr tabM10_233_47_eq
theorem map_M10_233_47 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_47 = qExpansion 1 M10MF_233_47 := by
  rw [M10Z_233_47, M10MF_233_47]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_48 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_7
def M10MF_233_48 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M10_233_48 : TCert 273 M10Z_233_48 tabM10_233_48 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_7).congr tabM10_233_48_eq
theorem map_M10_233_48 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_48 = qExpansion 1 M10MF_233_48 := by
  rw [M10Z_233_48, M10MF_233_48]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_49 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_8
def M10MF_233_49 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M10_233_49 : TCert 273 M10Z_233_49 tabM10_233_49 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_8).congr tabM10_233_49_eq
theorem map_M10_233_49 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_49 = qExpansion 1 M10MF_233_49 := by
  rw [M10Z_233_49, M10MF_233_49]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_50 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_13
def M10MF_233_50 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_50 : TCert 273 M10Z_233_50 tabM10_233_50 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_13).congr tabM10_233_50_eq
theorem map_M10_233_50 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_50 = qExpansion 1 M10MF_233_50 := by
  rw [M10Z_233_50, M10MF_233_50]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_51 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_14
def M10MF_233_51 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_51 : TCert 273 M10Z_233_51 tabM10_233_51 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_14).congr tabM10_233_51_eq
theorem map_M10_233_51 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_51 = qExpansion 1 M10MF_233_51 := by
  rw [M10Z_233_51, M10MF_233_51]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_52 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_15
def M10MF_233_52 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_52 : TCert 273 M10Z_233_52 tabM10_233_52 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_15).congr tabM10_233_52_eq
theorem map_M10_233_52 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_52 = qExpansion 1 M10MF_233_52 := by
  rw [M10Z_233_52, M10MF_233_52]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_53 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_16
def M10MF_233_53 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_53 : TCert 273 M10Z_233_53 tabM10_233_53 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_16).congr tabM10_233_53_eq
theorem map_M10_233_53 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_53 = qExpansion 1 M10MF_233_53 := by
  rw [M10Z_233_53, M10MF_233_53]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_54 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_17
def M10MF_233_54 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M10_233_54 : TCert 273 M10Z_233_54 tabM10_233_54 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_17).congr tabM10_233_54_eq
theorem map_M10_233_54 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_54 = qExpansion 1 M10MF_233_54 := by
  rw [M10Z_233_54, M10MF_233_54]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_55 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_18
def M10MF_233_55 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M10_233_55 : TCert 273 M10Z_233_55 tabM10_233_55 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_18).congr tabM10_233_55_eq
theorem map_M10_233_55 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_55 = qExpansion 1 M10MF_233_55 := by
  rw [M10Z_233_55, M10MF_233_55]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_56 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_19
def M10MF_233_56 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M10_233_56 : TCert 273 M10Z_233_56 tabM10_233_56 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_19).congr tabM10_233_56_eq
theorem map_M10_233_56 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_56 = qExpansion 1 M10MF_233_56 := by
  rw [M10Z_233_56, M10MF_233_56]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_57 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3) * thetaZ g233_13
def M10MF_233_57 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_3.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_57 : TCert 273 M10Z_233_57 tabM10_233_57 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).mul tcert_thC_233_13).congr tabM10_233_57_eq
theorem map_M10_233_57 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_57 = qExpansion 1 M10MF_233_57 := by
  rw [M10Z_233_57, M10MF_233_57]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_58 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3) * thetaZ g233_14
def M10MF_233_58 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_3.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_58 : TCert 273 M10Z_233_58 tabM10_233_58 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).mul tcert_thC_233_14).congr tabM10_233_58_eq
theorem map_M10_233_58 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_58 = qExpansion 1 M10MF_233_58 := by
  rw [M10Z_233_58, M10MF_233_58]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_59 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3) * thetaZ g233_15
def M10MF_233_59 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_3.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_59 : TCert 273 M10Z_233_59 tabM10_233_59 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).mul tcert_thC_233_15).congr tabM10_233_59_eq
theorem map_M10_233_59 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_59 = qExpansion 1 M10MF_233_59 := by
  rw [M10Z_233_59, M10MF_233_59]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_60 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3) * thetaZ g233_16
def M10MF_233_60 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_3.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_60 : TCert 273 M10Z_233_60 tabM10_233_60 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).mul tcert_thC_233_16).congr tabM10_233_60_eq
theorem map_M10_233_60 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_60 = qExpansion 1 M10MF_233_60 := by
  rw [M10Z_233_60, M10MF_233_60]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_61 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * e4Z
def M10MF_233_61 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (e4Form 233))
theorem tcert_M10_233_61 : TCert 273 M10Z_233_61 tabM10_233_61 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_e4C_233).congr tabM10_233_61_eq
theorem map_M10_233_61 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_61 = qExpansion 1 M10MF_233_61 := by
  rw [M10Z_233_61, M10MF_233_61]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4Z 233]
def M10Z_233_62 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * e4NZ 233
def M10MF_233_62 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (e4NForm 233))
theorem tcert_M10_233_62 : TCert 273 M10Z_233_62 tabM10_233_62 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_e4NC_233).congr tabM10_233_62_eq
theorem map_M10_233_62 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_62 = qExpansion 1 M10MF_233_62 := by
  rw [M10Z_233_62, M10MF_233_62]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4NZ 233]
def M10Z_233_63 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1
def M10MF_233_63 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm))
theorem tcert_M10_233_63 : TCert 273 M10Z_233_63 tabM10_233_63 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).congr tabM10_233_63_eq
theorem map_M10_233_63 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_63 = qExpansion 1 M10MF_233_63 := by
  rw [M10Z_233_63, M10MF_233_63]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_64 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2
def M10MF_233_64 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M10_233_64 : TCert 273 M10Z_233_64 tabM10_233_64 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).congr tabM10_233_64_eq
theorem map_M10_233_64 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_64 = qExpansion 1 M10MF_233_64 := by
  rw [M10Z_233_64, M10MF_233_64]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_65 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3
def M10MF_233_65 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M10_233_65 : TCert 273 M10Z_233_65 tabM10_233_65 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).congr tabM10_233_65_eq
theorem map_M10_233_65 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_65 = qExpansion 1 M10MF_233_65 := by
  rw [M10Z_233_65, M10MF_233_65]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_66 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_4
def M10MF_233_66 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M10_233_66 : TCert 273 M10Z_233_66 tabM10_233_66 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_4).congr tabM10_233_66_eq
theorem map_M10_233_66 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_66 = qExpansion 1 M10MF_233_66 := by
  rw [M10Z_233_66, M10MF_233_66]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_67 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_5
def M10MF_233_67 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M10_233_67 : TCert 273 M10Z_233_67 tabM10_233_67 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_5).congr tabM10_233_67_eq
theorem map_M10_233_67 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_67 = qExpansion 1 M10MF_233_67 := by
  rw [M10Z_233_67, M10MF_233_67]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_68 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_6
def M10MF_233_68 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M10_233_68 : TCert 273 M10Z_233_68 tabM10_233_68 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_6).congr tabM10_233_68_eq
theorem map_M10_233_68 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_68 = qExpansion 1 M10MF_233_68 := by
  rw [M10Z_233_68, M10MF_233_68]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_69 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_7
def M10MF_233_69 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M10_233_69 : TCert 273 M10Z_233_69 tabM10_233_69 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_7).congr tabM10_233_69_eq
theorem map_M10_233_69 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_69 = qExpansion 1 M10MF_233_69 := by
  rw [M10Z_233_69, M10MF_233_69]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_70 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_8
def M10MF_233_70 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M10_233_70 : TCert 273 M10Z_233_70 tabM10_233_70 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_8).congr tabM10_233_70_eq
theorem map_M10_233_70 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_70 = qExpansion 1 M10MF_233_70 := by
  rw [M10Z_233_70, M10MF_233_70]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_71 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_9
def M10MF_233_71 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_9.thetaForm))
theorem tcert_M10_233_71 : TCert 273 M10Z_233_71 tabM10_233_71 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_9).congr tabM10_233_71_eq
theorem map_M10_233_71 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_71 = qExpansion 1 M10MF_233_71 := by
  rw [M10Z_233_71, M10MF_233_71]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_72 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_10
def M10MF_233_72 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_10.thetaForm))
theorem tcert_M10_233_72 : TCert 273 M10Z_233_72 tabM10_233_72 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_10).congr tabM10_233_72_eq
theorem map_M10_233_72 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_72 = qExpansion 1 M10MF_233_72 := by
  rw [M10Z_233_72, M10MF_233_72]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_73 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_11
def M10MF_233_73 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_11.thetaForm))
theorem tcert_M10_233_73 : TCert 273 M10Z_233_73 tabM10_233_73 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_11).congr tabM10_233_73_eq
theorem map_M10_233_73 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_73 = qExpansion 1 M10MF_233_73 := by
  rw [M10Z_233_73, M10MF_233_73]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_74 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_12
def M10MF_233_74 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_12.thetaForm))
theorem tcert_M10_233_74 : TCert 273 M10Z_233_74 tabM10_233_74 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_12).congr tabM10_233_74_eq
theorem map_M10_233_74 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_74 = qExpansion 1 M10MF_233_74 := by
  rw [M10Z_233_74, M10MF_233_74]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_75 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_13
def M10MF_233_75 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_75 : TCert 273 M10Z_233_75 tabM10_233_75 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_13).congr tabM10_233_75_eq
theorem map_M10_233_75 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_75 = qExpansion 1 M10MF_233_75 := by
  rw [M10Z_233_75, M10MF_233_75]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_76 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_14
def M10MF_233_76 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_76 : TCert 273 M10Z_233_76 tabM10_233_76 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_14).congr tabM10_233_76_eq
theorem map_M10_233_76 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_76 = qExpansion 1 M10MF_233_76 := by
  rw [M10Z_233_76, M10MF_233_76]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_77 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_15
def M10MF_233_77 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_77 : TCert 273 M10Z_233_77 tabM10_233_77 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_15).congr tabM10_233_77_eq
theorem map_M10_233_77 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_77 = qExpansion 1 M10MF_233_77 := by
  rw [M10Z_233_77, M10MF_233_77]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_78 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_16
def M10MF_233_78 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_78 : TCert 273 M10Z_233_78 tabM10_233_78 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_16).congr tabM10_233_78_eq
theorem map_M10_233_78 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_78 = qExpansion 1 M10MF_233_78 := by
  rw [M10Z_233_78, M10MF_233_78]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_79 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_17
def M10MF_233_79 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M10_233_79 : TCert 273 M10Z_233_79 tabM10_233_79 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_17).congr tabM10_233_79_eq
theorem map_M10_233_79 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_79 = qExpansion 1 M10MF_233_79 := by
  rw [M10Z_233_79, M10MF_233_79]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_80 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_18
def M10MF_233_80 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M10_233_80 : TCert 273 M10Z_233_80 tabM10_233_80 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_18).congr tabM10_233_80_eq
theorem map_M10_233_80 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_80 = qExpansion 1 M10MF_233_80 := by
  rw [M10Z_233_80, M10MF_233_80]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_81 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_19
def M10MF_233_81 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M10_233_81 : TCert 273 M10Z_233_81 tabM10_233_81 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_19).congr tabM10_233_81_eq
theorem map_M10_233_81 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_81 = qExpansion 1 M10MF_233_81 := by
  rw [M10Z_233_81, M10MF_233_81]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_82 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_2
def M10MF_233_82 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M10_233_82 : TCert 273 M10Z_233_82 tabM10_233_82 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_2).congr tabM10_233_82_eq
theorem map_M10_233_82 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_82 = qExpansion 1 M10MF_233_82 := by
  rw [M10Z_233_82, M10MF_233_82]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_83 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_3
def M10MF_233_83 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M10_233_83 : TCert 273 M10Z_233_83 tabM10_233_83 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_3).congr tabM10_233_83_eq
theorem map_M10_233_83 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_83 = qExpansion 1 M10MF_233_83 := by
  rw [M10Z_233_83, M10MF_233_83]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_84 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_4
def M10MF_233_84 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M10_233_84 : TCert 273 M10Z_233_84 tabM10_233_84 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_4).congr tabM10_233_84_eq
theorem map_M10_233_84 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_84 = qExpansion 1 M10MF_233_84 := by
  rw [M10Z_233_84, M10MF_233_84]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_85 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_5
def M10MF_233_85 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M10_233_85 : TCert 273 M10Z_233_85 tabM10_233_85 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_5).congr tabM10_233_85_eq
theorem map_M10_233_85 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_85 = qExpansion 1 M10MF_233_85 := by
  rw [M10Z_233_85, M10MF_233_85]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_86 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_6
def M10MF_233_86 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M10_233_86 : TCert 273 M10Z_233_86 tabM10_233_86 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_6).congr tabM10_233_86_eq
theorem map_M10_233_86 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_86 = qExpansion 1 M10MF_233_86 := by
  rw [M10Z_233_86, M10MF_233_86]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_87 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_13
def M10MF_233_87 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_87 : TCert 273 M10Z_233_87 tabM10_233_87 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_13).congr tabM10_233_87_eq
theorem map_M10_233_87 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_87 = qExpansion 1 M10MF_233_87 := by
  rw [M10Z_233_87, M10MF_233_87]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_88 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_14
def M10MF_233_88 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_88 : TCert 273 M10Z_233_88 tabM10_233_88 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_14).congr tabM10_233_88_eq
theorem map_M10_233_88 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_88 = qExpansion 1 M10MF_233_88 := by
  rw [M10Z_233_88, M10MF_233_88]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_89 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_15
def M10MF_233_89 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_89 : TCert 273 M10Z_233_89 tabM10_233_89 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_15).congr tabM10_233_89_eq
theorem map_M10_233_89 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_89 = qExpansion 1 M10MF_233_89 := by
  rw [M10Z_233_89, M10MF_233_89]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_90 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_16
def M10MF_233_90 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_90 : TCert 273 M10Z_233_90 tabM10_233_90 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_16).congr tabM10_233_90_eq
theorem map_M10_233_90 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_90 = qExpansion 1 M10MF_233_90 := by
  rw [M10Z_233_90, M10MF_233_90]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_91 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_17
def M10MF_233_91 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M10_233_91 : TCert 273 M10Z_233_91 tabM10_233_91 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_17).congr tabM10_233_91_eq
theorem map_M10_233_91 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_91 = qExpansion 1 M10MF_233_91 := by
  rw [M10Z_233_91, M10MF_233_91]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_92 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_18
def M10MF_233_92 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M10_233_92 : TCert 273 M10Z_233_92 tabM10_233_92 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_18).congr tabM10_233_92_eq
theorem map_M10_233_92 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_92 = qExpansion 1 M10MF_233_92 := by
  rw [M10Z_233_92, M10MF_233_92]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_93 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_19
def M10MF_233_93 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M10_233_93 : TCert 273 M10Z_233_93 tabM10_233_93 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_19).congr tabM10_233_93_eq
theorem map_M10_233_93 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_93 = qExpansion 1 M10MF_233_93 := by
  rw [M10Z_233_93, M10MF_233_93]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_94 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_13
def M10MF_233_94 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_94 : TCert 273 M10Z_233_94 tabM10_233_94 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_13).congr tabM10_233_94_eq
theorem map_M10_233_94 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_94 = qExpansion 1 M10MF_233_94 := by
  rw [M10Z_233_94, M10MF_233_94]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_95 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_14
def M10MF_233_95 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_95 : TCert 273 M10Z_233_95 tabM10_233_95 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_14).congr tabM10_233_95_eq
theorem map_M10_233_95 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_95 = qExpansion 1 M10MF_233_95 := by
  rw [M10Z_233_95, M10MF_233_95]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_96 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_15
def M10MF_233_96 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_96 : TCert 273 M10Z_233_96 tabM10_233_96 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_15).congr tabM10_233_96_eq
theorem map_M10_233_96 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_96 = qExpansion 1 M10MF_233_96 := by
  rw [M10Z_233_96, M10MF_233_96]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_97 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_16
def M10MF_233_97 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_97 : TCert 273 M10Z_233_97 tabM10_233_97 := (((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_16).congr tabM10_233_97_eq
theorem map_M10_233_97 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_97 = qExpansion 1 M10MF_233_97 := by
  rw [M10Z_233_97, M10MF_233_97]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_98 : ℤ⟦X⟧ := ((thetaZ g233_0) * thetaZ g233_1) * e6Z
def M10MF_233_98 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (e6Form 233))
theorem tcert_M10_233_98 : TCert 273 M10Z_233_98 tabM10_233_98 := (((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_e6C_233).congr tabM10_233_98_eq
theorem map_M10_233_98 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_98 = qExpansion 1 M10MF_233_98 := by
  rw [M10Z_233_98, M10MF_233_98]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e6Z 233]
def M10Z_233_99 : ℤ⟦X⟧ := ((thetaZ g233_0) * thetaZ g233_1) * e6NZ 233
def M10MF_233_99 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (e6NForm 233))
theorem tcert_M10_233_99 : TCert 273 M10Z_233_99 tabM10_233_99 := (((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_e6NC_233).congr tabM10_233_99_eq
theorem map_M10_233_99 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_99 = qExpansion 1 M10MF_233_99 := by
  rw [M10Z_233_99, M10MF_233_99]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e6NZ 233]
def M10Z_233_100 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * e4Z
def M10MF_233_100 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (e4Form 233))
theorem tcert_M10_233_100 : TCert 273 M10Z_233_100 tabM10_233_100 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_e4C_233).congr tabM10_233_100_eq
theorem map_M10_233_100 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_100 = qExpansion 1 M10MF_233_100 := by
  rw [M10Z_233_100, M10MF_233_100]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4Z 233]
def M10Z_233_101 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * e4NZ 233
def M10MF_233_101 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (e4NForm 233))
theorem tcert_M10_233_101 : TCert 273 M10Z_233_101 tabM10_233_101 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_e4NC_233).congr tabM10_233_101_eq
theorem map_M10_233_101 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_101 = qExpansion 1 M10MF_233_101 := by
  rw [M10Z_233_101, M10MF_233_101]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4NZ 233]
def M10Z_233_102 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1
def M10MF_233_102 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm))
theorem tcert_M10_233_102 : TCert 273 M10Z_233_102 tabM10_233_102 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).congr tabM10_233_102_eq
theorem map_M10_233_102 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_102 = qExpansion 1 M10MF_233_102 := by
  rw [M10Z_233_102, M10MF_233_102]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_103 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2
def M10MF_233_103 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M10_233_103 : TCert 273 M10Z_233_103 tabM10_233_103 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).congr tabM10_233_103_eq
theorem map_M10_233_103 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_103 = qExpansion 1 M10MF_233_103 := by
  rw [M10Z_233_103, M10MF_233_103]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_104 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3
def M10MF_233_104 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M10_233_104 : TCert 273 M10Z_233_104 tabM10_233_104 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).congr tabM10_233_104_eq
theorem map_M10_233_104 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_104 = qExpansion 1 M10MF_233_104 := by
  rw [M10Z_233_104, M10MF_233_104]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_105 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_4
def M10MF_233_105 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M10_233_105 : TCert 273 M10Z_233_105 tabM10_233_105 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_4).congr tabM10_233_105_eq
theorem map_M10_233_105 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_105 = qExpansion 1 M10MF_233_105 := by
  rw [M10Z_233_105, M10MF_233_105]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_106 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_5
def M10MF_233_106 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M10_233_106 : TCert 273 M10Z_233_106 tabM10_233_106 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_5).congr tabM10_233_106_eq
theorem map_M10_233_106 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_106 = qExpansion 1 M10MF_233_106 := by
  rw [M10Z_233_106, M10MF_233_106]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_107 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_6
def M10MF_233_107 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M10_233_107 : TCert 273 M10Z_233_107 tabM10_233_107 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_6).congr tabM10_233_107_eq
theorem map_M10_233_107 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_107 = qExpansion 1 M10MF_233_107 := by
  rw [M10Z_233_107, M10MF_233_107]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_108 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_7
def M10MF_233_108 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M10_233_108 : TCert 273 M10Z_233_108 tabM10_233_108 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_7).congr tabM10_233_108_eq
theorem map_M10_233_108 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_108 = qExpansion 1 M10MF_233_108 := by
  rw [M10Z_233_108, M10MF_233_108]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_109 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_8
def M10MF_233_109 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M10_233_109 : TCert 273 M10Z_233_109 tabM10_233_109 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_8).congr tabM10_233_109_eq
theorem map_M10_233_109 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_109 = qExpansion 1 M10MF_233_109 := by
  rw [M10Z_233_109, M10MF_233_109]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_110 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_9
def M10MF_233_110 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_9.thetaForm))
theorem tcert_M10_233_110 : TCert 273 M10Z_233_110 tabM10_233_110 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_9).congr tabM10_233_110_eq
theorem map_M10_233_110 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_110 = qExpansion 1 M10MF_233_110 := by
  rw [M10Z_233_110, M10MF_233_110]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_111 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_10
def M10MF_233_111 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_10.thetaForm))
theorem tcert_M10_233_111 : TCert 273 M10Z_233_111 tabM10_233_111 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_10).congr tabM10_233_111_eq
theorem map_M10_233_111 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_111 = qExpansion 1 M10MF_233_111 := by
  rw [M10Z_233_111, M10MF_233_111]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_112 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_11
def M10MF_233_112 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_11.thetaForm))
theorem tcert_M10_233_112 : TCert 273 M10Z_233_112 tabM10_233_112 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_11).congr tabM10_233_112_eq
theorem map_M10_233_112 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_112 = qExpansion 1 M10MF_233_112 := by
  rw [M10Z_233_112, M10MF_233_112]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_113 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_12
def M10MF_233_113 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_12.thetaForm))
theorem tcert_M10_233_113 : TCert 273 M10Z_233_113 tabM10_233_113 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_12).congr tabM10_233_113_eq
theorem map_M10_233_113 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_113 = qExpansion 1 M10MF_233_113 := by
  rw [M10Z_233_113, M10MF_233_113]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_114 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_13
def M10MF_233_114 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_114 : TCert 273 M10Z_233_114 tabM10_233_114 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_13).congr tabM10_233_114_eq
theorem map_M10_233_114 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_114 = qExpansion 1 M10MF_233_114 := by
  rw [M10Z_233_114, M10MF_233_114]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_115 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_14
def M10MF_233_115 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_115 : TCert 273 M10Z_233_115 tabM10_233_115 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_14).congr tabM10_233_115_eq
theorem map_M10_233_115 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_115 = qExpansion 1 M10MF_233_115 := by
  rw [M10Z_233_115, M10MF_233_115]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_116 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_15
def M10MF_233_116 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_116 : TCert 273 M10Z_233_116 tabM10_233_116 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_15).congr tabM10_233_116_eq
theorem map_M10_233_116 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_116 = qExpansion 1 M10MF_233_116 := by
  rw [M10Z_233_116, M10MF_233_116]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_117 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_16
def M10MF_233_117 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_117 : TCert 273 M10Z_233_117 tabM10_233_117 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_16).congr tabM10_233_117_eq
theorem map_M10_233_117 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_117 = qExpansion 1 M10MF_233_117 := by
  rw [M10Z_233_117, M10MF_233_117]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_118 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_17
def M10MF_233_118 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M10_233_118 : TCert 273 M10Z_233_118 tabM10_233_118 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_17).congr tabM10_233_118_eq
theorem map_M10_233_118 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_118 = qExpansion 1 M10MF_233_118 := by
  rw [M10Z_233_118, M10MF_233_118]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_119 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_18
def M10MF_233_119 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M10_233_119 : TCert 273 M10Z_233_119 tabM10_233_119 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_18).congr tabM10_233_119_eq
theorem map_M10_233_119 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_119 = qExpansion 1 M10MF_233_119 := by
  rw [M10Z_233_119, M10MF_233_119]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_120 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_19
def M10MF_233_120 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M10_233_120 : TCert 273 M10Z_233_120 tabM10_233_120 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_19).congr tabM10_233_120_eq
theorem map_M10_233_120 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_120 = qExpansion 1 M10MF_233_120 := by
  rw [M10Z_233_120, M10MF_233_120]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_121 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_2
def M10MF_233_121 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M10_233_121 : TCert 273 M10Z_233_121 tabM10_233_121 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_2).congr tabM10_233_121_eq
theorem map_M10_233_121 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_121 = qExpansion 1 M10MF_233_121 := by
  rw [M10Z_233_121, M10MF_233_121]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_122 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_3
def M10MF_233_122 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M10_233_122 : TCert 273 M10Z_233_122 tabM10_233_122 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_3).congr tabM10_233_122_eq
theorem map_M10_233_122 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_122 = qExpansion 1 M10MF_233_122 := by
  rw [M10Z_233_122, M10MF_233_122]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_123 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_4
def M10MF_233_123 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M10_233_123 : TCert 273 M10Z_233_123 tabM10_233_123 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_4).congr tabM10_233_123_eq
theorem map_M10_233_123 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_123 = qExpansion 1 M10MF_233_123 := by
  rw [M10Z_233_123, M10MF_233_123]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_124 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_5
def M10MF_233_124 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M10_233_124 : TCert 273 M10Z_233_124 tabM10_233_124 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_5).congr tabM10_233_124_eq
theorem map_M10_233_124 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_124 = qExpansion 1 M10MF_233_124 := by
  rw [M10Z_233_124, M10MF_233_124]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_125 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_6
def M10MF_233_125 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M10_233_125 : TCert 273 M10Z_233_125 tabM10_233_125 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_6).congr tabM10_233_125_eq
theorem map_M10_233_125 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_125 = qExpansion 1 M10MF_233_125 := by
  rw [M10Z_233_125, M10MF_233_125]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_126 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_13
def M10MF_233_126 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_126 : TCert 273 M10Z_233_126 tabM10_233_126 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_13).congr tabM10_233_126_eq
theorem map_M10_233_126 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_126 = qExpansion 1 M10MF_233_126 := by
  rw [M10Z_233_126, M10MF_233_126]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_127 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_14
def M10MF_233_127 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_127 : TCert 273 M10Z_233_127 tabM10_233_127 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_14).congr tabM10_233_127_eq
theorem map_M10_233_127 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_127 = qExpansion 1 M10MF_233_127 := by
  rw [M10Z_233_127, M10MF_233_127]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_128 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_15
def M10MF_233_128 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_128 : TCert 273 M10Z_233_128 tabM10_233_128 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_15).congr tabM10_233_128_eq
theorem map_M10_233_128 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_128 = qExpansion 1 M10MF_233_128 := by
  rw [M10Z_233_128, M10MF_233_128]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_129 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_16
def M10MF_233_129 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_129 : TCert 273 M10Z_233_129 tabM10_233_129 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_16).congr tabM10_233_129_eq
theorem map_M10_233_129 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_129 = qExpansion 1 M10MF_233_129 := by
  rw [M10Z_233_129, M10MF_233_129]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_130 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_17
def M10MF_233_130 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M10_233_130 : TCert 273 M10Z_233_130 tabM10_233_130 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_17).congr tabM10_233_130_eq
theorem map_M10_233_130 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_130 = qExpansion 1 M10MF_233_130 := by
  rw [M10Z_233_130, M10MF_233_130]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_131 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_18
def M10MF_233_131 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M10_233_131 : TCert 273 M10Z_233_131 tabM10_233_131 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_18).congr tabM10_233_131_eq
theorem map_M10_233_131 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_131 = qExpansion 1 M10MF_233_131 := by
  rw [M10Z_233_131, M10MF_233_131]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_132 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_19
def M10MF_233_132 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M10_233_132 : TCert 273 M10Z_233_132 tabM10_233_132 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_19).congr tabM10_233_132_eq
theorem map_M10_233_132 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_132 = qExpansion 1 M10MF_233_132 := by
  rw [M10Z_233_132, M10MF_233_132]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_133 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_13
def M10MF_233_133 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_133 : TCert 273 M10Z_233_133 tabM10_233_133 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_13).congr tabM10_233_133_eq
theorem map_M10_233_133 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_133 = qExpansion 1 M10MF_233_133 := by
  rw [M10Z_233_133, M10MF_233_133]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_134 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_14
def M10MF_233_134 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_134 : TCert 273 M10Z_233_134 tabM10_233_134 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_14).congr tabM10_233_134_eq
theorem map_M10_233_134 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_134 = qExpansion 1 M10MF_233_134 := by
  rw [M10Z_233_134, M10MF_233_134]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_135 : ℤ⟦X⟧ := ((((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_15
def M10MF_233_135 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_135 : TCert 273 M10Z_233_135 tabM10_233_135 := (((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_15).congr tabM10_233_135_eq
theorem map_M10_233_135 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_135 = qExpansion 1 M10MF_233_135 := by
  rw [M10Z_233_135, M10MF_233_135]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_136 : ℤ⟦X⟧ := ((thetaZ g233_0) * e4Z) * e4Z
def M10MF_233_136 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((g233_0.thetaForm).mul (e4Form 233)).mul (e4Form 233))
theorem tcert_M10_233_136 : TCert 273 M10Z_233_136 tabM10_233_136 := (((tcert_thC_233_0).mul tcert_e4C_233).mul tcert_e4C_233).congr tabM10_233_136_eq
theorem map_M10_233_136 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_136 = qExpansion 1 M10MF_233_136 := by
  rw [M10Z_233_136, M10MF_233_136]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4Z 233]
def M10Z_233_137 : ℤ⟦X⟧ := ((thetaZ g233_0) * e4Z) * e4NZ 233
def M10MF_233_137 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((g233_0.thetaForm).mul (e4Form 233)).mul (e4NForm 233))
theorem tcert_M10_233_137 : TCert 273 M10Z_233_137 tabM10_233_137 := (((tcert_thC_233_0).mul tcert_e4C_233).mul tcert_e4NC_233).congr tabM10_233_137_eq
theorem map_M10_233_137 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_137 = qExpansion 1 M10MF_233_137 := by
  rw [M10Z_233_137, M10MF_233_137]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4Z 233, map_e4NZ 233]
def M10Z_233_138 : ℤ⟦X⟧ := ((thetaZ g233_1) * thetaZ g233_1) * e6Z
def M10MF_233_138 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (e6Form 233))
theorem tcert_M10_233_138 : TCert 273 M10Z_233_138 tabM10_233_138 := (((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_e6C_233).congr tabM10_233_138_eq
theorem map_M10_233_138 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_138 = qExpansion 1 M10MF_233_138 := by
  rw [M10Z_233_138, M10MF_233_138]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e6Z 233]
def M10Z_233_139 : ℤ⟦X⟧ := ((thetaZ g233_1) * thetaZ g233_1) * e6NZ 233
def M10MF_233_139 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (e6NForm 233))
theorem tcert_M10_233_139 : TCert 273 M10Z_233_139 tabM10_233_139 := (((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_e6NC_233).congr tabM10_233_139_eq
theorem map_M10_233_139 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_139 = qExpansion 1 M10MF_233_139 := by
  rw [M10Z_233_139, M10MF_233_139]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e6NZ 233]
def M10Z_233_140 : ℤ⟦X⟧ := (((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * e4Z
def M10MF_233_140 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) ((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (e4Form 233))
theorem tcert_M10_233_140 : TCert 273 M10Z_233_140 tabM10_233_140 := ((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_e4C_233).congr tabM10_233_140_eq
theorem map_M10_233_140 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_140 = qExpansion 1 M10MF_233_140 := by
  rw [M10Z_233_140, M10MF_233_140]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4Z 233]
def M10Z_233_141 : ℤ⟦X⟧ := (((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * e4NZ 233
def M10MF_233_141 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) ((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (e4NForm 233))
theorem tcert_M10_233_141 : TCert 273 M10Z_233_141 tabM10_233_141 := ((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_e4NC_233).congr tabM10_233_141_eq
theorem map_M10_233_141 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_141 = qExpansion 1 M10MF_233_141 := by
  rw [M10Z_233_141, M10MF_233_141]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4NZ 233]
def M10Z_233_142 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1
def M10MF_233_142 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm))
theorem tcert_M10_233_142 : TCert 273 M10Z_233_142 tabM10_233_142 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).congr tabM10_233_142_eq
theorem map_M10_233_142 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_142 = qExpansion 1 M10MF_233_142 := by
  rw [M10Z_233_142, M10MF_233_142]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_143 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2
def M10MF_233_143 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M10_233_143 : TCert 273 M10Z_233_143 tabM10_233_143 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).congr tabM10_233_143_eq
theorem map_M10_233_143 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_143 = qExpansion 1 M10MF_233_143 := by
  rw [M10Z_233_143, M10MF_233_143]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_144 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3
def M10MF_233_144 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M10_233_144 : TCert 273 M10Z_233_144 tabM10_233_144 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).congr tabM10_233_144_eq
theorem map_M10_233_144 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_144 = qExpansion 1 M10MF_233_144 := by
  rw [M10Z_233_144, M10MF_233_144]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_145 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_4
def M10MF_233_145 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M10_233_145 : TCert 273 M10Z_233_145 tabM10_233_145 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_4).congr tabM10_233_145_eq
theorem map_M10_233_145 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_145 = qExpansion 1 M10MF_233_145 := by
  rw [M10Z_233_145, M10MF_233_145]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_146 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_5
def M10MF_233_146 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M10_233_146 : TCert 273 M10Z_233_146 tabM10_233_146 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_5).congr tabM10_233_146_eq
theorem map_M10_233_146 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_146 = qExpansion 1 M10MF_233_146 := by
  rw [M10Z_233_146, M10MF_233_146]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_147 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_6
def M10MF_233_147 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M10_233_147 : TCert 273 M10Z_233_147 tabM10_233_147 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_6).congr tabM10_233_147_eq
theorem map_M10_233_147 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_147 = qExpansion 1 M10MF_233_147 := by
  rw [M10Z_233_147, M10MF_233_147]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_148 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_7
def M10MF_233_148 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M10_233_148 : TCert 273 M10Z_233_148 tabM10_233_148 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_7).congr tabM10_233_148_eq
theorem map_M10_233_148 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_148 = qExpansion 1 M10MF_233_148 := by
  rw [M10Z_233_148, M10MF_233_148]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_149 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_8
def M10MF_233_149 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M10_233_149 : TCert 273 M10Z_233_149 tabM10_233_149 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_8).congr tabM10_233_149_eq
theorem map_M10_233_149 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_149 = qExpansion 1 M10MF_233_149 := by
  rw [M10Z_233_149, M10MF_233_149]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_150 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_9
def M10MF_233_150 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_9.thetaForm))
theorem tcert_M10_233_150 : TCert 273 M10Z_233_150 tabM10_233_150 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_9).congr tabM10_233_150_eq
theorem map_M10_233_150 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_150 = qExpansion 1 M10MF_233_150 := by
  rw [M10Z_233_150, M10MF_233_150]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_151 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_10
def M10MF_233_151 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_10.thetaForm))
theorem tcert_M10_233_151 : TCert 273 M10Z_233_151 tabM10_233_151 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_10).congr tabM10_233_151_eq
theorem map_M10_233_151 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_151 = qExpansion 1 M10MF_233_151 := by
  rw [M10Z_233_151, M10MF_233_151]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_152 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_11
def M10MF_233_152 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_11.thetaForm))
theorem tcert_M10_233_152 : TCert 273 M10Z_233_152 tabM10_233_152 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_11).congr tabM10_233_152_eq
theorem map_M10_233_152 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_152 = qExpansion 1 M10MF_233_152 := by
  rw [M10Z_233_152, M10MF_233_152]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_153 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_12
def M10MF_233_153 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_12.thetaForm))
theorem tcert_M10_233_153 : TCert 273 M10Z_233_153 tabM10_233_153 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_12).congr tabM10_233_153_eq
theorem map_M10_233_153 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_153 = qExpansion 1 M10MF_233_153 := by
  rw [M10Z_233_153, M10MF_233_153]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_154 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_13
def M10MF_233_154 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_154 : TCert 273 M10Z_233_154 tabM10_233_154 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_13).congr tabM10_233_154_eq
theorem map_M10_233_154 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_154 = qExpansion 1 M10MF_233_154 := by
  rw [M10Z_233_154, M10MF_233_154]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_155 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_14
def M10MF_233_155 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_155 : TCert 273 M10Z_233_155 tabM10_233_155 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_14).congr tabM10_233_155_eq
theorem map_M10_233_155 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_155 = qExpansion 1 M10MF_233_155 := by
  rw [M10Z_233_155, M10MF_233_155]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_156 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_15
def M10MF_233_156 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_156 : TCert 273 M10Z_233_156 tabM10_233_156 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_15).congr tabM10_233_156_eq
theorem map_M10_233_156 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_156 = qExpansion 1 M10MF_233_156 := by
  rw [M10Z_233_156, M10MF_233_156]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_157 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_16
def M10MF_233_157 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_157 : TCert 273 M10Z_233_157 tabM10_233_157 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_16).congr tabM10_233_157_eq
theorem map_M10_233_157 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_157 = qExpansion 1 M10MF_233_157 := by
  rw [M10Z_233_157, M10MF_233_157]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_158 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_17
def M10MF_233_158 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M10_233_158 : TCert 273 M10Z_233_158 tabM10_233_158 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_17).congr tabM10_233_158_eq
theorem map_M10_233_158 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_158 = qExpansion 1 M10MF_233_158 := by
  rw [M10Z_233_158, M10MF_233_158]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_159 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_18
def M10MF_233_159 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M10_233_159 : TCert 273 M10Z_233_159 tabM10_233_159 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_18).congr tabM10_233_159_eq
theorem map_M10_233_159 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_159 = qExpansion 1 M10MF_233_159 := by
  rw [M10Z_233_159, M10MF_233_159]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_160 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_19
def M10MF_233_160 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M10_233_160 : TCert 273 M10Z_233_160 tabM10_233_160 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_19).congr tabM10_233_160_eq
theorem map_M10_233_160 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_160 = qExpansion 1 M10MF_233_160 := by
  rw [M10Z_233_160, M10MF_233_160]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_161 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_2
def M10MF_233_161 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M10_233_161 : TCert 273 M10Z_233_161 tabM10_233_161 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_2).congr tabM10_233_161_eq
theorem map_M10_233_161 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_161 = qExpansion 1 M10MF_233_161 := by
  rw [M10Z_233_161, M10MF_233_161]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_162 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_3
def M10MF_233_162 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M10_233_162 : TCert 273 M10Z_233_162 tabM10_233_162 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_3).congr tabM10_233_162_eq
theorem map_M10_233_162 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_162 = qExpansion 1 M10MF_233_162 := by
  rw [M10Z_233_162, M10MF_233_162]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_163 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_4
def M10MF_233_163 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M10_233_163 : TCert 273 M10Z_233_163 tabM10_233_163 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_4).congr tabM10_233_163_eq
theorem map_M10_233_163 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_163 = qExpansion 1 M10MF_233_163 := by
  rw [M10Z_233_163, M10MF_233_163]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_164 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_5
def M10MF_233_164 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M10_233_164 : TCert 273 M10Z_233_164 tabM10_233_164 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_5).congr tabM10_233_164_eq
theorem map_M10_233_164 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_164 = qExpansion 1 M10MF_233_164 := by
  rw [M10Z_233_164, M10MF_233_164]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_165 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_6
def M10MF_233_165 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M10_233_165 : TCert 273 M10Z_233_165 tabM10_233_165 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_6).congr tabM10_233_165_eq
theorem map_M10_233_165 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_165 = qExpansion 1 M10MF_233_165 := by
  rw [M10Z_233_165, M10MF_233_165]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_166 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_13
def M10MF_233_166 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_166 : TCert 273 M10Z_233_166 tabM10_233_166 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_13).congr tabM10_233_166_eq
theorem map_M10_233_166 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_166 = qExpansion 1 M10MF_233_166 := by
  rw [M10Z_233_166, M10MF_233_166]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_167 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_14
def M10MF_233_167 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_167 : TCert 273 M10Z_233_167 tabM10_233_167 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_14).congr tabM10_233_167_eq
theorem map_M10_233_167 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_167 = qExpansion 1 M10MF_233_167 := by
  rw [M10Z_233_167, M10MF_233_167]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_168 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_15
def M10MF_233_168 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_168 : TCert 273 M10Z_233_168 tabM10_233_168 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_15).congr tabM10_233_168_eq
theorem map_M10_233_168 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_168 = qExpansion 1 M10MF_233_168 := by
  rw [M10Z_233_168, M10MF_233_168]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_169 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_16
def M10MF_233_169 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M10_233_169 : TCert 273 M10Z_233_169 tabM10_233_169 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_16).congr tabM10_233_169_eq
theorem map_M10_233_169 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_169 = qExpansion 1 M10MF_233_169 := by
  rw [M10Z_233_169, M10MF_233_169]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_170 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_17
def M10MF_233_170 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M10_233_170 : TCert 273 M10Z_233_170 tabM10_233_170 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_17).congr tabM10_233_170_eq
theorem map_M10_233_170 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_170 = qExpansion 1 M10MF_233_170 := by
  rw [M10Z_233_170, M10MF_233_170]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_171 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_18
def M10MF_233_171 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M10_233_171 : TCert 273 M10Z_233_171 tabM10_233_171 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_18).congr tabM10_233_171_eq
theorem map_M10_233_171 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_171 = qExpansion 1 M10MF_233_171 := by
  rw [M10Z_233_171, M10MF_233_171]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_172 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2) * thetaZ g233_19
def M10MF_233_172 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M10_233_172 : TCert 273 M10Z_233_172 tabM10_233_172 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).mul tcert_thC_233_19).congr tabM10_233_172_eq
theorem map_M10_233_172 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_172 = qExpansion 1 M10MF_233_172 := by
  rw [M10Z_233_172, M10MF_233_172]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_173 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_13
def M10MF_233_173 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M10_233_173 : TCert 273 M10Z_233_173 tabM10_233_173 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_13).congr tabM10_233_173_eq
theorem map_M10_233_173 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_173 = qExpansion 1 M10MF_233_173 := by
  rw [M10Z_233_173, M10MF_233_173]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_174 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_14
def M10MF_233_174 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M10_233_174 : TCert 273 M10Z_233_174 tabM10_233_174 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_14).congr tabM10_233_174_eq
theorem map_M10_233_174 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_174 = qExpansion 1 M10MF_233_174 := by
  rw [M10Z_233_174, M10MF_233_174]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M10Z_233_175 : ℤ⟦X⟧ := ((((thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3) * thetaZ g233_15
def M10MF_233_175 : ModularForm (Γ 233) 10 := ModularForm.mcast (by norm_num) (((((g233_1.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M10_233_175 : TCert 273 M10Z_233_175 tabM10_233_175 := (((((tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).mul tcert_thC_233_15).congr tabM10_233_175_eq
theorem map_M10_233_175 : PowerSeries.map (Int.castRingHom ℂ) M10Z_233_175 = qExpansion 1 M10MF_233_175 := by
  rw [M10Z_233_175, M10MF_233_175]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_0 : ℤ⟦X⟧ := (thetaZ g233_0) * e6Z
def M8MF_233_0 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((g233_0.thetaForm).mul (e6Form 233))
theorem tcert_M8_233_0 : TCert 273 M8Z_233_0 tabM8_233_0 := ((tcert_thC_233_0).mul tcert_e6C_233).congr tabM8_233_0_eq
theorem map_M8_233_0 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_0 = qExpansion 1 M8MF_233_0 := by
  rw [M8Z_233_0, M8MF_233_0]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e6Z 233]
def M8Z_233_1 : ℤ⟦X⟧ := (thetaZ g233_0) * e6NZ 233
def M8MF_233_1 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((g233_0.thetaForm).mul (e6NForm 233))
theorem tcert_M8_233_1 : TCert 273 M8Z_233_1 tabM8_233_1 := ((tcert_thC_233_0).mul tcert_e6NC_233).congr tabM8_233_1_eq
theorem map_M8_233_1 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_1 = qExpansion 1 M8MF_233_1 := by
  rw [M8Z_233_1, M8MF_233_1]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e6NZ 233]
def M8Z_233_2 : ℤ⟦X⟧ := ((thetaZ g233_0) * thetaZ g233_0) * e4Z
def M8MF_233_2 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) (((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (e4Form 233))
theorem tcert_M8_233_2 : TCert 273 M8Z_233_2 tabM8_233_2 := (((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_e4C_233).congr tabM8_233_2_eq
theorem map_M8_233_2 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_2 = qExpansion 1 M8MF_233_2 := by
  rw [M8Z_233_2, M8MF_233_2]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4Z 233]
def M8Z_233_4 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0
def M8MF_233_4 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_0.thetaForm))
theorem tcert_M8_233_4 : TCert 273 M8Z_233_4 tabM8_233_4 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).congr tabM8_233_4_eq
theorem map_M8_233_4 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_4 = qExpansion 1 M8MF_233_4 := by
  rw [M8Z_233_4, M8MF_233_4]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_5 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1
def M8MF_233_5 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_1.thetaForm))
theorem tcert_M8_233_5 : TCert 273 M8Z_233_5 tabM8_233_5 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).congr tabM8_233_5_eq
theorem map_M8_233_5 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_5 = qExpansion 1 M8MF_233_5 := by
  rw [M8Z_233_5, M8MF_233_5]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_6 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2
def M8MF_233_6 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M8_233_6 : TCert 273 M8Z_233_6 tabM8_233_6 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).congr tabM8_233_6_eq
theorem map_M8_233_6 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_6 = qExpansion 1 M8MF_233_6 := by
  rw [M8Z_233_6, M8MF_233_6]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_7 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3
def M8MF_233_7 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M8_233_7 : TCert 273 M8Z_233_7 tabM8_233_7 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).congr tabM8_233_7_eq
theorem map_M8_233_7 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_7 = qExpansion 1 M8MF_233_7 := by
  rw [M8Z_233_7, M8MF_233_7]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_8 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_4
def M8MF_233_8 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M8_233_8 : TCert 273 M8Z_233_8 tabM8_233_8 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_4).congr tabM8_233_8_eq
theorem map_M8_233_8 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_8 = qExpansion 1 M8MF_233_8 := by
  rw [M8Z_233_8, M8MF_233_8]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_9 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_5
def M8MF_233_9 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M8_233_9 : TCert 273 M8Z_233_9 tabM8_233_9 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_5).congr tabM8_233_9_eq
theorem map_M8_233_9 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_9 = qExpansion 1 M8MF_233_9 := by
  rw [M8Z_233_9, M8MF_233_9]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_10 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_6
def M8MF_233_10 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M8_233_10 : TCert 273 M8Z_233_10 tabM8_233_10 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_6).congr tabM8_233_10_eq
theorem map_M8_233_10 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_10 = qExpansion 1 M8MF_233_10 := by
  rw [M8Z_233_10, M8MF_233_10]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_11 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_7
def M8MF_233_11 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M8_233_11 : TCert 273 M8Z_233_11 tabM8_233_11 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_7).congr tabM8_233_11_eq
theorem map_M8_233_11 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_11 = qExpansion 1 M8MF_233_11 := by
  rw [M8Z_233_11, M8MF_233_11]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_12 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_8
def M8MF_233_12 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M8_233_12 : TCert 273 M8Z_233_12 tabM8_233_12 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_8).congr tabM8_233_12_eq
theorem map_M8_233_12 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_12 = qExpansion 1 M8MF_233_12 := by
  rw [M8Z_233_12, M8MF_233_12]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_13 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_9
def M8MF_233_13 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_9.thetaForm))
theorem tcert_M8_233_13 : TCert 273 M8Z_233_13 tabM8_233_13 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_9).congr tabM8_233_13_eq
theorem map_M8_233_13 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_13 = qExpansion 1 M8MF_233_13 := by
  rw [M8Z_233_13, M8MF_233_13]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_14 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_10
def M8MF_233_14 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_10.thetaForm))
theorem tcert_M8_233_14 : TCert 273 M8Z_233_14 tabM8_233_14 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_10).congr tabM8_233_14_eq
theorem map_M8_233_14 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_14 = qExpansion 1 M8MF_233_14 := by
  rw [M8Z_233_14, M8MF_233_14]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_15 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_11
def M8MF_233_15 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_11.thetaForm))
theorem tcert_M8_233_15 : TCert 273 M8Z_233_15 tabM8_233_15 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_11).congr tabM8_233_15_eq
theorem map_M8_233_15 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_15 = qExpansion 1 M8MF_233_15 := by
  rw [M8Z_233_15, M8MF_233_15]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_16 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_12
def M8MF_233_16 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_12.thetaForm))
theorem tcert_M8_233_16 : TCert 273 M8Z_233_16 tabM8_233_16 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_12).congr tabM8_233_16_eq
theorem map_M8_233_16 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_16 = qExpansion 1 M8MF_233_16 := by
  rw [M8Z_233_16, M8MF_233_16]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_17 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_13
def M8MF_233_17 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M8_233_17 : TCert 273 M8Z_233_17 tabM8_233_17 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_13).congr tabM8_233_17_eq
theorem map_M8_233_17 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_17 = qExpansion 1 M8MF_233_17 := by
  rw [M8Z_233_17, M8MF_233_17]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_18 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_14
def M8MF_233_18 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M8_233_18 : TCert 273 M8Z_233_18 tabM8_233_18 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_14).congr tabM8_233_18_eq
theorem map_M8_233_18 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_18 = qExpansion 1 M8MF_233_18 := by
  rw [M8Z_233_18, M8MF_233_18]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_19 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_15
def M8MF_233_19 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M8_233_19 : TCert 273 M8Z_233_19 tabM8_233_19 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_15).congr tabM8_233_19_eq
theorem map_M8_233_19 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_19 = qExpansion 1 M8MF_233_19 := by
  rw [M8Z_233_19, M8MF_233_19]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_20 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_16
def M8MF_233_20 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M8_233_20 : TCert 273 M8Z_233_20 tabM8_233_20 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_16).congr tabM8_233_20_eq
theorem map_M8_233_20 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_20 = qExpansion 1 M8MF_233_20 := by
  rw [M8Z_233_20, M8MF_233_20]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_21 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_17
def M8MF_233_21 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M8_233_21 : TCert 273 M8Z_233_21 tabM8_233_21 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_17).congr tabM8_233_21_eq
theorem map_M8_233_21 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_21 = qExpansion 1 M8MF_233_21 := by
  rw [M8Z_233_21, M8MF_233_21]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_22 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_18
def M8MF_233_22 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M8_233_22 : TCert 273 M8Z_233_22 tabM8_233_22 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_18).congr tabM8_233_22_eq
theorem map_M8_233_22 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_22 = qExpansion 1 M8MF_233_22 := by
  rw [M8Z_233_22, M8MF_233_22]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_23 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_19
def M8MF_233_23 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_0.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M8_233_23 : TCert 273 M8Z_233_23 tabM8_233_23 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_19).congr tabM8_233_23_eq
theorem map_M8_233_23 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_23 = qExpansion 1 M8MF_233_23 := by
  rw [M8Z_233_23, M8MF_233_23]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_24 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1
def M8MF_233_24 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm))
theorem tcert_M8_233_24 : TCert 273 M8Z_233_24 tabM8_233_24 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).congr tabM8_233_24_eq
theorem map_M8_233_24 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_24 = qExpansion 1 M8MF_233_24 := by
  rw [M8Z_233_24, M8MF_233_24]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_25 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_2
def M8MF_233_25 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M8_233_25 : TCert 273 M8Z_233_25 tabM8_233_25 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_2).congr tabM8_233_25_eq
theorem map_M8_233_25 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_25 = qExpansion 1 M8MF_233_25 := by
  rw [M8Z_233_25, M8MF_233_25]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_26 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_3
def M8MF_233_26 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M8_233_26 : TCert 273 M8Z_233_26 tabM8_233_26 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_3).congr tabM8_233_26_eq
theorem map_M8_233_26 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_26 = qExpansion 1 M8MF_233_26 := by
  rw [M8Z_233_26, M8MF_233_26]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_27 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_4
def M8MF_233_27 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M8_233_27 : TCert 273 M8Z_233_27 tabM8_233_27 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_4).congr tabM8_233_27_eq
theorem map_M8_233_27 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_27 = qExpansion 1 M8MF_233_27 := by
  rw [M8Z_233_27, M8MF_233_27]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_28 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_5
def M8MF_233_28 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M8_233_28 : TCert 273 M8Z_233_28 tabM8_233_28 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_5).congr tabM8_233_28_eq
theorem map_M8_233_28 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_28 = qExpansion 1 M8MF_233_28 := by
  rw [M8Z_233_28, M8MF_233_28]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_29 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_6
def M8MF_233_29 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M8_233_29 : TCert 273 M8Z_233_29 tabM8_233_29 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_6).congr tabM8_233_29_eq
theorem map_M8_233_29 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_29 = qExpansion 1 M8MF_233_29 := by
  rw [M8Z_233_29, M8MF_233_29]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_30 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_7
def M8MF_233_30 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M8_233_30 : TCert 273 M8Z_233_30 tabM8_233_30 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_7).congr tabM8_233_30_eq
theorem map_M8_233_30 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_30 = qExpansion 1 M8MF_233_30 := by
  rw [M8Z_233_30, M8MF_233_30]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_31 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_8
def M8MF_233_31 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M8_233_31 : TCert 273 M8Z_233_31 tabM8_233_31 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_8).congr tabM8_233_31_eq
theorem map_M8_233_31 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_31 = qExpansion 1 M8MF_233_31 := by
  rw [M8Z_233_31, M8MF_233_31]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_32 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_9
def M8MF_233_32 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_9.thetaForm))
theorem tcert_M8_233_32 : TCert 273 M8Z_233_32 tabM8_233_32 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_9).congr tabM8_233_32_eq
theorem map_M8_233_32 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_32 = qExpansion 1 M8MF_233_32 := by
  rw [M8Z_233_32, M8MF_233_32]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_33 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_10
def M8MF_233_33 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_10.thetaForm))
theorem tcert_M8_233_33 : TCert 273 M8Z_233_33 tabM8_233_33 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_10).congr tabM8_233_33_eq
theorem map_M8_233_33 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_33 = qExpansion 1 M8MF_233_33 := by
  rw [M8Z_233_33, M8MF_233_33]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_34 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_11
def M8MF_233_34 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_11.thetaForm))
theorem tcert_M8_233_34 : TCert 273 M8Z_233_34 tabM8_233_34 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_11).congr tabM8_233_34_eq
theorem map_M8_233_34 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_34 = qExpansion 1 M8MF_233_34 := by
  rw [M8Z_233_34, M8MF_233_34]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_35 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_12
def M8MF_233_35 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_12.thetaForm))
theorem tcert_M8_233_35 : TCert 273 M8Z_233_35 tabM8_233_35 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_12).congr tabM8_233_35_eq
theorem map_M8_233_35 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_35 = qExpansion 1 M8MF_233_35 := by
  rw [M8Z_233_35, M8MF_233_35]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_36 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_13
def M8MF_233_36 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M8_233_36 : TCert 273 M8Z_233_36 tabM8_233_36 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_13).congr tabM8_233_36_eq
theorem map_M8_233_36 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_36 = qExpansion 1 M8MF_233_36 := by
  rw [M8Z_233_36, M8MF_233_36]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_37 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_14
def M8MF_233_37 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M8_233_37 : TCert 273 M8Z_233_37 tabM8_233_37 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_14).congr tabM8_233_37_eq
theorem map_M8_233_37 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_37 = qExpansion 1 M8MF_233_37 := by
  rw [M8Z_233_37, M8MF_233_37]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_38 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_15
def M8MF_233_38 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M8_233_38 : TCert 273 M8Z_233_38 tabM8_233_38 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_15).congr tabM8_233_38_eq
theorem map_M8_233_38 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_38 = qExpansion 1 M8MF_233_38 := by
  rw [M8Z_233_38, M8MF_233_38]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_39 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_16
def M8MF_233_39 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M8_233_39 : TCert 273 M8Z_233_39 tabM8_233_39 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_16).congr tabM8_233_39_eq
theorem map_M8_233_39 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_39 = qExpansion 1 M8MF_233_39 := by
  rw [M8Z_233_39, M8MF_233_39]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_40 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_17
def M8MF_233_40 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M8_233_40 : TCert 273 M8Z_233_40 tabM8_233_40 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_17).congr tabM8_233_40_eq
theorem map_M8_233_40 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_40 = qExpansion 1 M8MF_233_40 := by
  rw [M8Z_233_40, M8MF_233_40]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_41 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_18
def M8MF_233_41 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M8_233_41 : TCert 273 M8Z_233_41 tabM8_233_41 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_18).congr tabM8_233_41_eq
theorem map_M8_233_41 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_41 = qExpansion 1 M8MF_233_41 := by
  rw [M8Z_233_41, M8MF_233_41]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_42 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_19
def M8MF_233_42 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_1.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M8_233_42 : TCert 273 M8Z_233_42 tabM8_233_42 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_19).congr tabM8_233_42_eq
theorem map_M8_233_42 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_42 = qExpansion 1 M8MF_233_42 := by
  rw [M8Z_233_42, M8MF_233_42]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_43 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_2
def M8MF_233_43 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M8_233_43 : TCert 273 M8Z_233_43 tabM8_233_43 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_2).congr tabM8_233_43_eq
theorem map_M8_233_43 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_43 = qExpansion 1 M8MF_233_43 := by
  rw [M8Z_233_43, M8MF_233_43]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_44 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_3
def M8MF_233_44 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M8_233_44 : TCert 273 M8Z_233_44 tabM8_233_44 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_3).congr tabM8_233_44_eq
theorem map_M8_233_44 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_44 = qExpansion 1 M8MF_233_44 := by
  rw [M8Z_233_44, M8MF_233_44]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_45 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_4
def M8MF_233_45 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M8_233_45 : TCert 273 M8Z_233_45 tabM8_233_45 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_4).congr tabM8_233_45_eq
theorem map_M8_233_45 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_45 = qExpansion 1 M8MF_233_45 := by
  rw [M8Z_233_45, M8MF_233_45]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_46 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_5
def M8MF_233_46 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M8_233_46 : TCert 273 M8Z_233_46 tabM8_233_46 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_5).congr tabM8_233_46_eq
theorem map_M8_233_46 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_46 = qExpansion 1 M8MF_233_46 := by
  rw [M8Z_233_46, M8MF_233_46]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_47 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_6
def M8MF_233_47 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M8_233_47 : TCert 273 M8Z_233_47 tabM8_233_47 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_6).congr tabM8_233_47_eq
theorem map_M8_233_47 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_47 = qExpansion 1 M8MF_233_47 := by
  rw [M8Z_233_47, M8MF_233_47]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_48 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_7
def M8MF_233_48 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M8_233_48 : TCert 273 M8Z_233_48 tabM8_233_48 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_7).congr tabM8_233_48_eq
theorem map_M8_233_48 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_48 = qExpansion 1 M8MF_233_48 := by
  rw [M8Z_233_48, M8MF_233_48]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_49 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_8
def M8MF_233_49 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M8_233_49 : TCert 273 M8Z_233_49 tabM8_233_49 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_8).congr tabM8_233_49_eq
theorem map_M8_233_49 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_49 = qExpansion 1 M8MF_233_49 := by
  rw [M8Z_233_49, M8MF_233_49]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_50 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_13
def M8MF_233_50 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M8_233_50 : TCert 273 M8Z_233_50 tabM8_233_50 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_13).congr tabM8_233_50_eq
theorem map_M8_233_50 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_50 = qExpansion 1 M8MF_233_50 := by
  rw [M8Z_233_50, M8MF_233_50]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_51 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_14
def M8MF_233_51 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M8_233_51 : TCert 273 M8Z_233_51 tabM8_233_51 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_14).congr tabM8_233_51_eq
theorem map_M8_233_51 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_51 = qExpansion 1 M8MF_233_51 := by
  rw [M8Z_233_51, M8MF_233_51]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_52 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_15
def M8MF_233_52 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M8_233_52 : TCert 273 M8Z_233_52 tabM8_233_52 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_15).congr tabM8_233_52_eq
theorem map_M8_233_52 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_52 = qExpansion 1 M8MF_233_52 := by
  rw [M8Z_233_52, M8MF_233_52]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_53 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_16
def M8MF_233_53 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M8_233_53 : TCert 273 M8Z_233_53 tabM8_233_53 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_16).congr tabM8_233_53_eq
theorem map_M8_233_53 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_53 = qExpansion 1 M8MF_233_53 := by
  rw [M8Z_233_53, M8MF_233_53]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_54 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_17
def M8MF_233_54 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_17.thetaForm))
theorem tcert_M8_233_54 : TCert 273 M8Z_233_54 tabM8_233_54 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_17).congr tabM8_233_54_eq
theorem map_M8_233_54 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_54 = qExpansion 1 M8MF_233_54 := by
  rw [M8Z_233_54, M8MF_233_54]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_55 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_18
def M8MF_233_55 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_18.thetaForm))
theorem tcert_M8_233_55 : TCert 273 M8Z_233_55 tabM8_233_55 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_18).congr tabM8_233_55_eq
theorem map_M8_233_55 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_55 = qExpansion 1 M8MF_233_55 := by
  rw [M8Z_233_55, M8MF_233_55]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_56 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_2) * thetaZ g233_19
def M8MF_233_56 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_2.thetaForm)).mul (g233_19.thetaForm))
theorem tcert_M8_233_56 : TCert 273 M8Z_233_56 tabM8_233_56 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_2).mul tcert_thC_233_19).congr tabM8_233_56_eq
theorem map_M8_233_56 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_56 = qExpansion 1 M8MF_233_56 := by
  rw [M8Z_233_56, M8MF_233_56]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_57 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3) * thetaZ g233_13
def M8MF_233_57 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_3.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M8_233_57 : TCert 273 M8Z_233_57 tabM8_233_57 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).mul tcert_thC_233_13).congr tabM8_233_57_eq
theorem map_M8_233_57 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_57 = qExpansion 1 M8MF_233_57 := by
  rw [M8Z_233_57, M8MF_233_57]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_58 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3) * thetaZ g233_14
def M8MF_233_58 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_3.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M8_233_58 : TCert 273 M8Z_233_58 tabM8_233_58 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).mul tcert_thC_233_14).congr tabM8_233_58_eq
theorem map_M8_233_58 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_58 = qExpansion 1 M8MF_233_58 := by
  rw [M8Z_233_58, M8MF_233_58]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_59 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3) * thetaZ g233_15
def M8MF_233_59 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_3.thetaForm)).mul (g233_15.thetaForm))
theorem tcert_M8_233_59 : TCert 273 M8Z_233_59 tabM8_233_59 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).mul tcert_thC_233_15).congr tabM8_233_59_eq
theorem map_M8_233_59 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_59 = qExpansion 1 M8MF_233_59 := by
  rw [M8Z_233_59, M8MF_233_59]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_60 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_0) * thetaZ g233_3) * thetaZ g233_16
def M8MF_233_60 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_0.thetaForm)).mul (g233_3.thetaForm)).mul (g233_16.thetaForm))
theorem tcert_M8_233_60 : TCert 273 M8Z_233_60 tabM8_233_60 := ((((tcert_thC_233_0).mul tcert_thC_233_0).mul tcert_thC_233_3).mul tcert_thC_233_16).congr tabM8_233_60_eq
theorem map_M8_233_60 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_60 = qExpansion 1 M8MF_233_60 := by
  rw [M8Z_233_60, M8MF_233_60]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_61 : ℤ⟦X⟧ := ((thetaZ g233_0) * thetaZ g233_1) * e4Z
def M8MF_233_61 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) (((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (e4Form 233))
theorem tcert_M8_233_61 : TCert 273 M8Z_233_61 tabM8_233_61 := (((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_e4C_233).congr tabM8_233_61_eq
theorem map_M8_233_61 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_61 = qExpansion 1 M8MF_233_61 := by
  rw [M8Z_233_61, M8MF_233_61]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ, map_e4Z 233]
def M8Z_233_63 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_1
def M8MF_233_63 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_1.thetaForm))
theorem tcert_M8_233_63 : TCert 273 M8Z_233_63 tabM8_233_63 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_1).congr tabM8_233_63_eq
theorem map_M8_233_63 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_63 = qExpansion 1 M8MF_233_63 := by
  rw [M8Z_233_63, M8MF_233_63]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_64 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_2
def M8MF_233_64 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_2.thetaForm))
theorem tcert_M8_233_64 : TCert 273 M8Z_233_64 tabM8_233_64 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_2).congr tabM8_233_64_eq
theorem map_M8_233_64 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_64 = qExpansion 1 M8MF_233_64 := by
  rw [M8Z_233_64, M8MF_233_64]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_65 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_3
def M8MF_233_65 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_3.thetaForm))
theorem tcert_M8_233_65 : TCert 273 M8Z_233_65 tabM8_233_65 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_3).congr tabM8_233_65_eq
theorem map_M8_233_65 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_65 = qExpansion 1 M8MF_233_65 := by
  rw [M8Z_233_65, M8MF_233_65]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_66 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_4
def M8MF_233_66 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_4.thetaForm))
theorem tcert_M8_233_66 : TCert 273 M8Z_233_66 tabM8_233_66 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_4).congr tabM8_233_66_eq
theorem map_M8_233_66 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_66 = qExpansion 1 M8MF_233_66 := by
  rw [M8Z_233_66, M8MF_233_66]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_67 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_5
def M8MF_233_67 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_5.thetaForm))
theorem tcert_M8_233_67 : TCert 273 M8Z_233_67 tabM8_233_67 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_5).congr tabM8_233_67_eq
theorem map_M8_233_67 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_67 = qExpansion 1 M8MF_233_67 := by
  rw [M8Z_233_67, M8MF_233_67]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_68 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_6
def M8MF_233_68 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_6.thetaForm))
theorem tcert_M8_233_68 : TCert 273 M8Z_233_68 tabM8_233_68 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_6).congr tabM8_233_68_eq
theorem map_M8_233_68 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_68 = qExpansion 1 M8MF_233_68 := by
  rw [M8Z_233_68, M8MF_233_68]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_69 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_7
def M8MF_233_69 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_7.thetaForm))
theorem tcert_M8_233_69 : TCert 273 M8Z_233_69 tabM8_233_69 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_7).congr tabM8_233_69_eq
theorem map_M8_233_69 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_69 = qExpansion 1 M8MF_233_69 := by
  rw [M8Z_233_69, M8MF_233_69]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_70 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_8
def M8MF_233_70 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_8.thetaForm))
theorem tcert_M8_233_70 : TCert 273 M8Z_233_70 tabM8_233_70 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_8).congr tabM8_233_70_eq
theorem map_M8_233_70 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_70 = qExpansion 1 M8MF_233_70 := by
  rw [M8Z_233_70, M8MF_233_70]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_71 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_9
def M8MF_233_71 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_9.thetaForm))
theorem tcert_M8_233_71 : TCert 273 M8Z_233_71 tabM8_233_71 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_9).congr tabM8_233_71_eq
theorem map_M8_233_71 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_71 = qExpansion 1 M8MF_233_71 := by
  rw [M8Z_233_71, M8MF_233_71]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_72 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_10
def M8MF_233_72 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_10.thetaForm))
theorem tcert_M8_233_72 : TCert 273 M8Z_233_72 tabM8_233_72 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_10).congr tabM8_233_72_eq
theorem map_M8_233_72 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_72 = qExpansion 1 M8MF_233_72 := by
  rw [M8Z_233_72, M8MF_233_72]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_73 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_11
def M8MF_233_73 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_11.thetaForm))
theorem tcert_M8_233_73 : TCert 273 M8Z_233_73 tabM8_233_73 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_11).congr tabM8_233_73_eq
theorem map_M8_233_73 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_73 = qExpansion 1 M8MF_233_73 := by
  rw [M8Z_233_73, M8MF_233_73]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_74 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_12
def M8MF_233_74 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_12.thetaForm))
theorem tcert_M8_233_74 : TCert 273 M8Z_233_74 tabM8_233_74 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_12).congr tabM8_233_74_eq
theorem map_M8_233_74 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_74 = qExpansion 1 M8MF_233_74 := by
  rw [M8Z_233_74, M8MF_233_74]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_75 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_13
def M8MF_233_75 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_13.thetaForm))
theorem tcert_M8_233_75 : TCert 273 M8Z_233_75 tabM8_233_75 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_13).congr tabM8_233_75_eq
theorem map_M8_233_75 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_75 = qExpansion 1 M8MF_233_75 := by
  rw [M8Z_233_75, M8MF_233_75]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M8Z_233_76 : ℤ⟦X⟧ := (((thetaZ g233_0) * thetaZ g233_1) * thetaZ g233_1) * thetaZ g233_14
def M8MF_233_76 : ModularForm (Γ 233) 8 := ModularForm.mcast (by norm_num) ((((g233_0.thetaForm).mul (g233_1.thetaForm)).mul (g233_1.thetaForm)).mul (g233_14.thetaForm))
theorem tcert_M8_233_76 : TCert 273 M8Z_233_76 tabM8_233_76 := ((((tcert_thC_233_0).mul tcert_thC_233_1).mul tcert_thC_233_1).mul tcert_thC_233_14).congr tabM8_233_76_eq
theorem map_M8_233_76 : PowerSeries.map (Int.castRingHom ℂ) M8Z_233_76 = qExpansion 1 M8MF_233_76 := by
  rw [M8Z_233_76, M8MF_233_76]
  simp only [map_mul, ModularForm.qExpansion_mcast, qExpansion_mul', map_thetaZ]
def M2Z_233_0 : ℤ⟦X⟧ := thetaZ g233_0
def M2MF_233_0 : ModularForm (Γ 233) 2 := g233_0.thetaForm
theorem tcert_M2_233_0 : TCert 273 M2Z_233_0 tabM2_233_0 := tcert_thC_233_0
theorem map_M2_233_0 : PowerSeries.map (Int.castRingHom ℂ) M2Z_233_0 = qExpansion 1 M2MF_233_0 := by
  rw [M2Z_233_0, M2MF_233_0]
  simp only [map_thetaZ]
def M2Z_233_1 : ℤ⟦X⟧ := thetaZ g233_1
def M2MF_233_1 : ModularForm (Γ 233) 2 := g233_1.thetaForm
theorem tcert_M2_233_1 : TCert 273 M2Z_233_1 tabM2_233_1 := tcert_thC_233_1
theorem map_M2_233_1 : PowerSeries.map (Int.castRingHom ℂ) M2Z_233_1 = qExpansion 1 M2MF_233_1 := by
  rw [M2Z_233_1, M2MF_233_1]
  simp only [map_thetaZ]

end TauTrack.Level233
