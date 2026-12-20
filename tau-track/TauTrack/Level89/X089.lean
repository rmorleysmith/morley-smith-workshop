/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.Newform89
public import TauTrack.Level89.X089_Raw
public import TauTrack.BSDLadder.ThetaParam
public import TauTrack.Level89.EtaCert89

/-!
# `X₀(89)` covers `89b1`: weight-4 parametrization and weight-20 Weierstrass identity
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level89

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT cartier_theta_eq)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.DeltaFormN

theorem agreeX0_89 : ∀ k < 10, AgreeTo 150 (thetaZ (lat89 k)) (zN (shX0_89 k)) := by
  intro k hk n hn
  have htake (l : List ℕ) : zN (l.take 151) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 151)]
  simpa [shX0_89, htake] using agree89_sturm k hk n (by omega)

/-! ## Basis elements and integral series -/

noncomputable def bZ_89_0 : ℤ⟦X⟧ := e4Z
noncomputable def bZ_89_1 : ℤ⟦X⟧ := e4NZ 89
noncomputable def bZ_89_2 : ℤ⟦X⟧ := thetaZ g89_0 * thetaZ g89_0
noncomputable def bZ_89_3 : ℤ⟦X⟧ := thetaZ g89_0 * thetaZ g89_1
noncomputable def bZ_89_4 : ℤ⟦X⟧ := thetaZ g89_0 * thetaZ g89_2
noncomputable def bZ_89_5 : ℤ⟦X⟧ := thetaZ g89_0 * thetaZ g89_4
noncomputable def bZ_89_6 : ℤ⟦X⟧ := thetaZ g89_0 * thetaZ g89_5
noncomputable def bZ_89_7 : ℤ⟦X⟧ := thetaZ g89_0 * thetaZ g89_6
noncomputable def bZ_89_8 : ℤ⟦X⟧ := thetaZ g89_0 * thetaZ g89_7
noncomputable def bZ_89_9 : ℤ⟦X⟧ := thetaZ g89_0 * thetaZ g89_8
noncomputable def bZ_89_10 : ℤ⟦X⟧ := thetaZ g89_1 * thetaZ g89_1
noncomputable def bZ_89_11 : ℤ⟦X⟧ := thetaZ g89_1 * thetaZ g89_2
noncomputable def bZ_89_12 : ℤ⟦X⟧ := thetaZ g89_1 * thetaZ g89_4
noncomputable def bZ_89_13 : ℤ⟦X⟧ := thetaZ g89_1 * thetaZ g89_5
noncomputable def bZ_89_14 : ℤ⟦X⟧ := thetaZ g89_1 * thetaZ g89_6
noncomputable def bZ_89_15 : ℤ⟦X⟧ := thetaZ g89_1 * thetaZ g89_7
noncomputable def bZ_89_16 : ℤ⟦X⟧ := thetaZ g89_1 * thetaZ g89_8
noncomputable def bZ_89_17 : ℤ⟦X⟧ := thetaZ g89_2 * thetaZ g89_2
noncomputable def bZ_89_18 : ℤ⟦X⟧ := thetaZ g89_2 * thetaZ g89_8
noncomputable def bZ_89_19 : ℤ⟦X⟧ := thetaZ g89_4 * thetaZ g89_8
noncomputable def bZ_89_20 : ℤ⟦X⟧ := thetaZ g89_5 * thetaZ g89_8
noncomputable def bZ_89_21 : ℤ⟦X⟧ := thetaZ g89_6 * thetaZ g89_8
noncomputable def bZ_89_22 : ℤ⟦X⟧ := thetaZ g89_7 * thetaZ g89_8

noncomputable def phi89 : ℤ⟦X⟧ := (((((((C 1 * thetaZ g89_0) + C 1 * thetaZ g89_1) + C (-1) * thetaZ g89_2) + C (-1) * thetaZ g89_3) + C (-1) * thetaZ g89_4) + C 1 * thetaZ g89_5) + C 1 * thetaZ g89_6) + C (-1) * thetaZ g89_7
noncomputable def F89 : ℤ⟦X⟧ := ((((((((((((((((((((((C 21 * bZ_89_0) + C 784179 * bZ_89_1) + C (-43788) * bZ_89_2) + C (-4950) * bZ_89_3) + C 77904 * bZ_89_4) + C (-124296) * bZ_89_5) + C (-212779) * bZ_89_6) + C 41842 * bZ_89_7) + C (-36425) * bZ_89_8) + C 90054 * bZ_89_9) + C 254126 * bZ_89_10) + C 33492 * bZ_89_11) + C (-475910) * bZ_89_12) + C (-162919) * bZ_89_13) + C 164012 * bZ_89_14) + C (-35933) * bZ_89_15) + C 189708 * bZ_89_16) + C (-40304) * bZ_89_17) + C (-95238) * bZ_89_18) + C (-289954) * bZ_89_19) + C (-135144) * bZ_89_20) + C (-62624) * bZ_89_21) + C 84926 * bZ_89_22
noncomputable def G89 : ℤ⟦X⟧ := ((((((((((((((((((((((C 199 * bZ_89_0) + C 958441 * bZ_89_1) + C (-53825) * bZ_89_2) + C 96300 * bZ_89_3) + C 1822 * bZ_89_4) + C (-168839) * bZ_89_5) + C (-130337) * bZ_89_6) + C 75552 * bZ_89_7) + C (-160372) * bZ_89_8) + C 7094 * bZ_89_9) + C 26703 * bZ_89_10) + C (-98832) * bZ_89_11) + C (-64569) * bZ_89_12) + C (-63033) * bZ_89_13) + C (-97168) * bZ_89_14) + C (-64074) * bZ_89_15) + C (-61090) * bZ_89_16) + C 34184 * bZ_89_17) + C (-31302) * bZ_89_18) + C (-160916) * bZ_89_19) + C 64582 * bZ_89_20) + C (-86286) * bZ_89_21) + C 130206 * bZ_89_22
noncomputable def h89 : ℤ⟦X⟧ := F89 * Szpiro.Cartier.theta G89 - G89 * Szpiro.Cartier.theta F89
noncomputable def inner89 : ℤ⟦X⟧ :=
  4 * G89 ^ 3 + C 5 * G89 ^ 2 * F89 + C 16 * G89 * F89 ^ 2 + C 20 * F89 ^ 3

private theorem cert_thX0_89 {k : ℕ} (hk : k < 10) :
    Cert BBx0_89 150 (thetaZ (lat89 k)) (Ex0_89 k) (Mx0_89 k) :=
  cert_of_agree_pure BBx0_89 (agreeX0_89 k hk) (length_shX0_89 k hk)

private theorem cert_dthX0_89 {k : ℕ} (hk : k < 10) :
    Cert BBx0_89 150 (Szpiro.Cartier.theta (thetaZ (lat89 k))) (DEx0_89 k) (DMx0_89 k) :=
  cert_theta_of_agree_pure BBx0_89 (agreeX0_89 k hk) (length_shX0_89 k hk)

private theorem agree_e4X0_89 : AgreeTo 150 e4Z (zT e4X0_89) := fun n hn ↦ by
  have htake : zT (e4Tab89.take 151) n = zT e4Tab89 n := by
    simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 151)]
  simpa [e4X0_89, htake] using agreeZ_e4_89 n (by omega)

private theorem cert_e4X0_89 : Cert BBx0_89 150 e4Z Ee4_89 Me4_89 :=
  cert_of_agree_zT_pure BBx0_89 agree_e4X0_89 length_e4X0_89

private theorem cert_de4X0_89 : Cert BBx0_89 150 (Szpiro.Cartier.theta e4Z) DEe4_89 DMe4_89 :=
  cert_of_agree_zT_pure BBx0_89 agreeZ_de4_89 de4Tab89_len

private theorem agree_e4NX0_89 : AgreeTo 150 (e4NZ 89) (zT e4NX0_89) := fun n hn ↦ by
  have htake : zT (e4NTab89.take 151) n = zT e4NTab89 n := by
    simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 151)]
  simpa [e4NX0_89, htake] using agreeZ_e4N_89 n (by omega)

private theorem cert_e4NX0_89 : Cert BBx0_89 150 (e4NZ 89) Ee4N_89 Me4N_89 :=
  cert_of_agree_zT_pure BBx0_89 agree_e4NX0_89 length_e4NX0_89

private theorem cert_de4NX0_89 : Cert BBx0_89 150 (Szpiro.Cartier.theta (e4NZ 89)) DEe4N_89 DMe4N_89 :=
  cert_of_agree_zT_pure BBx0_89 agreeZ_de4N_89 de4NTab89_len

private theorem cert_b_89_0 : Cert BBx0_89 150 bZ_89_0 eB_89_0 mB_89_0 := cert_e4X0_89
private theorem cert_db_89_0 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_0) deB_89_0 dmB_89_0 := cert_de4X0_89
private theorem cert_b_89_1 : Cert BBx0_89 150 bZ_89_1 eB_89_1 mB_89_1 := cert_e4NX0_89
private theorem cert_db_89_1 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_1) deB_89_1 dmB_89_1 := cert_de4NX0_89
private theorem cert_b_89_2 : Cert BBx0_89 150 bZ_89_2 eB_89_2 mB_89_2 :=
  cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 0) (by decide))
private theorem cert_db_89_2 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_2) deB_89_2 dmB_89_2 := by
  rw [bZ_89_2, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 0) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_dthX0_89 (k := 0) (by decide)))
private theorem cert_b_89_3 : Cert BBx0_89 150 bZ_89_3 eB_89_3 mB_89_3 :=
  cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 1) (by decide))
private theorem cert_db_89_3 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_3) deB_89_3 dmB_89_3 := by
  rw [bZ_89_3, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 1) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_dthX0_89 (k := 1) (by decide)))
private theorem cert_b_89_4 : Cert BBx0_89 150 bZ_89_4 eB_89_4 mB_89_4 :=
  cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 2) (by decide))
private theorem cert_db_89_4 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_4) deB_89_4 dmB_89_4 := by
  rw [bZ_89_4, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 2) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_dthX0_89 (k := 2) (by decide)))
private theorem cert_b_89_5 : Cert BBx0_89 150 bZ_89_5 eB_89_5 mB_89_5 :=
  cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 4) (by decide))
private theorem cert_db_89_5 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_5) deB_89_5 dmB_89_5 := by
  rw [bZ_89_5, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 4) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_dthX0_89 (k := 4) (by decide)))
private theorem cert_b_89_6 : Cert BBx0_89 150 bZ_89_6 eB_89_6 mB_89_6 :=
  cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 5) (by decide))
private theorem cert_db_89_6 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_6) deB_89_6 dmB_89_6 := by
  rw [bZ_89_6, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 5) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_dthX0_89 (k := 5) (by decide)))
private theorem cert_b_89_7 : Cert BBx0_89 150 bZ_89_7 eB_89_7 mB_89_7 :=
  cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 6) (by decide))
private theorem cert_db_89_7 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_7) deB_89_7 dmB_89_7 := by
  rw [bZ_89_7, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 6) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_dthX0_89 (k := 6) (by decide)))
private theorem cert_b_89_8 : Cert BBx0_89 150 bZ_89_8 eB_89_8 mB_89_8 :=
  cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 7) (by decide))
private theorem cert_db_89_8 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_8) deB_89_8 dmB_89_8 := by
  rw [bZ_89_8, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 7) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_dthX0_89 (k := 7) (by decide)))
private theorem cert_b_89_9 : Cert BBx0_89 150 bZ_89_9 eB_89_9 mB_89_9 :=
  cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 8) (by decide))
private theorem cert_db_89_9 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_9) deB_89_9 dmB_89_9 := by
  rw [bZ_89_9, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 0) (by decide)) (cert_thX0_89 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 0) (by decide)) (cert_dthX0_89 (k := 8) (by decide)))
private theorem cert_b_89_10 : Cert BBx0_89 150 bZ_89_10 eB_89_10 mB_89_10 :=
  cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 1) (by decide))
private theorem cert_db_89_10 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_10) deB_89_10 dmB_89_10 := by
  rw [bZ_89_10, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 1) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_dthX0_89 (k := 1) (by decide)))
private theorem cert_b_89_11 : Cert BBx0_89 150 bZ_89_11 eB_89_11 mB_89_11 :=
  cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 2) (by decide))
private theorem cert_db_89_11 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_11) deB_89_11 dmB_89_11 := by
  rw [bZ_89_11, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 2) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_dthX0_89 (k := 2) (by decide)))
private theorem cert_b_89_12 : Cert BBx0_89 150 bZ_89_12 eB_89_12 mB_89_12 :=
  cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 4) (by decide))
private theorem cert_db_89_12 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_12) deB_89_12 dmB_89_12 := by
  rw [bZ_89_12, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 4) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_dthX0_89 (k := 4) (by decide)))
private theorem cert_b_89_13 : Cert BBx0_89 150 bZ_89_13 eB_89_13 mB_89_13 :=
  cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 5) (by decide))
private theorem cert_db_89_13 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_13) deB_89_13 dmB_89_13 := by
  rw [bZ_89_13, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 5) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_dthX0_89 (k := 5) (by decide)))
private theorem cert_b_89_14 : Cert BBx0_89 150 bZ_89_14 eB_89_14 mB_89_14 :=
  cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 6) (by decide))
private theorem cert_db_89_14 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_14) deB_89_14 dmB_89_14 := by
  rw [bZ_89_14, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 6) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_dthX0_89 (k := 6) (by decide)))
private theorem cert_b_89_15 : Cert BBx0_89 150 bZ_89_15 eB_89_15 mB_89_15 :=
  cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 7) (by decide))
private theorem cert_db_89_15 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_15) deB_89_15 dmB_89_15 := by
  rw [bZ_89_15, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 7) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_dthX0_89 (k := 7) (by decide)))
private theorem cert_b_89_16 : Cert BBx0_89 150 bZ_89_16 eB_89_16 mB_89_16 :=
  cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 8) (by decide))
private theorem cert_db_89_16 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_16) deB_89_16 dmB_89_16 := by
  rw [bZ_89_16, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 1) (by decide)) (cert_thX0_89 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 1) (by decide)) (cert_dthX0_89 (k := 8) (by decide)))
private theorem cert_b_89_17 : Cert BBx0_89 150 bZ_89_17 eB_89_17 mB_89_17 :=
  cert_mul_modP (cert_thX0_89 (k := 2) (by decide)) (cert_thX0_89 (k := 2) (by decide))
private theorem cert_db_89_17 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_17) deB_89_17 dmB_89_17 := by
  rw [bZ_89_17, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 2) (by decide)) (cert_thX0_89 (k := 2) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 2) (by decide)) (cert_dthX0_89 (k := 2) (by decide)))
private theorem cert_b_89_18 : Cert BBx0_89 150 bZ_89_18 eB_89_18 mB_89_18 :=
  cert_mul_modP (cert_thX0_89 (k := 2) (by decide)) (cert_thX0_89 (k := 8) (by decide))
private theorem cert_db_89_18 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_18) deB_89_18 dmB_89_18 := by
  rw [bZ_89_18, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 2) (by decide)) (cert_thX0_89 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 2) (by decide)) (cert_dthX0_89 (k := 8) (by decide)))
private theorem cert_b_89_19 : Cert BBx0_89 150 bZ_89_19 eB_89_19 mB_89_19 :=
  cert_mul_modP (cert_thX0_89 (k := 4) (by decide)) (cert_thX0_89 (k := 8) (by decide))
private theorem cert_db_89_19 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_19) deB_89_19 dmB_89_19 := by
  rw [bZ_89_19, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 4) (by decide)) (cert_thX0_89 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 4) (by decide)) (cert_dthX0_89 (k := 8) (by decide)))
private theorem cert_b_89_20 : Cert BBx0_89 150 bZ_89_20 eB_89_20 mB_89_20 :=
  cert_mul_modP (cert_thX0_89 (k := 5) (by decide)) (cert_thX0_89 (k := 8) (by decide))
private theorem cert_db_89_20 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_20) deB_89_20 dmB_89_20 := by
  rw [bZ_89_20, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 5) (by decide)) (cert_thX0_89 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 5) (by decide)) (cert_dthX0_89 (k := 8) (by decide)))
private theorem cert_b_89_21 : Cert BBx0_89 150 bZ_89_21 eB_89_21 mB_89_21 :=
  cert_mul_modP (cert_thX0_89 (k := 6) (by decide)) (cert_thX0_89 (k := 8) (by decide))
private theorem cert_db_89_21 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_21) deB_89_21 dmB_89_21 := by
  rw [bZ_89_21, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 6) (by decide)) (cert_thX0_89 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 6) (by decide)) (cert_dthX0_89 (k := 8) (by decide)))
private theorem cert_b_89_22 : Cert BBx0_89 150 bZ_89_22 eB_89_22 mB_89_22 :=
  cert_mul_modP (cert_thX0_89 (k := 7) (by decide)) (cert_thX0_89 (k := 8) (by decide))
private theorem cert_db_89_22 : Cert BBx0_89 150 (Szpiro.Cartier.theta bZ_89_22) deB_89_22 dmB_89_22 := by
  rw [bZ_89_22, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_89 (k := 7) (by decide)) (cert_thX0_89 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_89 (k := 7) (by decide)) (cert_dthX0_89 (k := 8) (by decide)))

private theorem cert_cmul_pos {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C c * f) (c * e) (c * m) := by
  simpa only [abs_of_nonneg hc] using h.C_mul c

private theorem cert_cmul_neg {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C (-c) * f) ((-c) * e) (c * m) := by
  simpa only [abs_neg, abs_of_nonneg hc] using h.C_mul (-c)

private theorem cert_S89 :
    Cert BBx0_89 150 (4 * h89 ^ 2 - phi89 ^ 2 * (F89 * inner89)) eS_89 mS_89 := by
  have hF : Cert BBx0_89 150 F89 eF_89 mF_89 :=
    cert_mod_eq ((((((((((((((((((((((((cert_cmul_pos (cert_b_89_0) 21 (Int.natCast_nonneg 21))).add (cert_cmul_pos (cert_b_89_1) 784179 (Int.natCast_nonneg 784179))).add (cert_cmul_neg (cert_b_89_2) 43788 (Int.natCast_nonneg 43788))).add (cert_cmul_neg (cert_b_89_3) 4950 (Int.natCast_nonneg 4950))).add (cert_cmul_pos (cert_b_89_4) 77904 (Int.natCast_nonneg 77904))).add (cert_cmul_neg (cert_b_89_5) 124296 (Int.natCast_nonneg 124296))).add (cert_cmul_neg (cert_b_89_6) 212779 (Int.natCast_nonneg 212779))).add (cert_cmul_pos (cert_b_89_7) 41842 (Int.natCast_nonneg 41842))).add (cert_cmul_neg (cert_b_89_8) 36425 (Int.natCast_nonneg 36425))).add (cert_cmul_pos (cert_b_89_9) 90054 (Int.natCast_nonneg 90054))).add (cert_cmul_pos (cert_b_89_10) 254126 (Int.natCast_nonneg 254126))).add (cert_cmul_pos (cert_b_89_11) 33492 (Int.natCast_nonneg 33492))).add (cert_cmul_neg (cert_b_89_12) 475910 (Int.natCast_nonneg 475910))).add (cert_cmul_neg (cert_b_89_13) 162919 (Int.natCast_nonneg 162919))).add (cert_cmul_pos (cert_b_89_14) 164012 (Int.natCast_nonneg 164012))).add (cert_cmul_neg (cert_b_89_15) 35933 (Int.natCast_nonneg 35933))).add (cert_cmul_pos (cert_b_89_16) 189708 (Int.natCast_nonneg 189708))).add (cert_cmul_neg (cert_b_89_17) 40304 (Int.natCast_nonneg 40304))).add (cert_cmul_neg (cert_b_89_18) 95238 (Int.natCast_nonneg 95238))).add (cert_cmul_neg (cert_b_89_19) 289954 (Int.natCast_nonneg 289954))).add (cert_cmul_neg (cert_b_89_20) 135144 (Int.natCast_nonneg 135144))).add (cert_cmul_neg (cert_b_89_21) 62624 (Int.natCast_nonneg 62624))).add (cert_cmul_pos (cert_b_89_22) 84926 (Int.natCast_nonneg 84926)))
  have hG : Cert BBx0_89 150 G89 eG_89 mG_89 :=
    cert_mod_eq ((((((((((((((((((((((((cert_cmul_pos (cert_b_89_0) 199 (Int.natCast_nonneg 199))).add (cert_cmul_pos (cert_b_89_1) 958441 (Int.natCast_nonneg 958441))).add (cert_cmul_neg (cert_b_89_2) 53825 (Int.natCast_nonneg 53825))).add (cert_cmul_pos (cert_b_89_3) 96300 (Int.natCast_nonneg 96300))).add (cert_cmul_pos (cert_b_89_4) 1822 (Int.natCast_nonneg 1822))).add (cert_cmul_neg (cert_b_89_5) 168839 (Int.natCast_nonneg 168839))).add (cert_cmul_neg (cert_b_89_6) 130337 (Int.natCast_nonneg 130337))).add (cert_cmul_pos (cert_b_89_7) 75552 (Int.natCast_nonneg 75552))).add (cert_cmul_neg (cert_b_89_8) 160372 (Int.natCast_nonneg 160372))).add (cert_cmul_pos (cert_b_89_9) 7094 (Int.natCast_nonneg 7094))).add (cert_cmul_pos (cert_b_89_10) 26703 (Int.natCast_nonneg 26703))).add (cert_cmul_neg (cert_b_89_11) 98832 (Int.natCast_nonneg 98832))).add (cert_cmul_neg (cert_b_89_12) 64569 (Int.natCast_nonneg 64569))).add (cert_cmul_neg (cert_b_89_13) 63033 (Int.natCast_nonneg 63033))).add (cert_cmul_neg (cert_b_89_14) 97168 (Int.natCast_nonneg 97168))).add (cert_cmul_neg (cert_b_89_15) 64074 (Int.natCast_nonneg 64074))).add (cert_cmul_neg (cert_b_89_16) 61090 (Int.natCast_nonneg 61090))).add (cert_cmul_pos (cert_b_89_17) 34184 (Int.natCast_nonneg 34184))).add (cert_cmul_neg (cert_b_89_18) 31302 (Int.natCast_nonneg 31302))).add (cert_cmul_neg (cert_b_89_19) 160916 (Int.natCast_nonneg 160916))).add (cert_cmul_pos (cert_b_89_20) 64582 (Int.natCast_nonneg 64582))).add (cert_cmul_neg (cert_b_89_21) 86286 (Int.natCast_nonneg 86286))).add (cert_cmul_pos (cert_b_89_22) 130206 (Int.natCast_nonneg 130206)))
  have hDF : Cert BBx0_89 150 (Szpiro.Cartier.theta F89) deF_89 dmF_89 := by
    rw [F89]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq ((((((((((((((((((((((((cert_cmul_pos (cert_db_89_0) 21 (Int.natCast_nonneg 21))).add (cert_cmul_pos (cert_db_89_1) 784179 (Int.natCast_nonneg 784179))).add (cert_cmul_neg (cert_db_89_2) 43788 (Int.natCast_nonneg 43788))).add (cert_cmul_neg (cert_db_89_3) 4950 (Int.natCast_nonneg 4950))).add (cert_cmul_pos (cert_db_89_4) 77904 (Int.natCast_nonneg 77904))).add (cert_cmul_neg (cert_db_89_5) 124296 (Int.natCast_nonneg 124296))).add (cert_cmul_neg (cert_db_89_6) 212779 (Int.natCast_nonneg 212779))).add (cert_cmul_pos (cert_db_89_7) 41842 (Int.natCast_nonneg 41842))).add (cert_cmul_neg (cert_db_89_8) 36425 (Int.natCast_nonneg 36425))).add (cert_cmul_pos (cert_db_89_9) 90054 (Int.natCast_nonneg 90054))).add (cert_cmul_pos (cert_db_89_10) 254126 (Int.natCast_nonneg 254126))).add (cert_cmul_pos (cert_db_89_11) 33492 (Int.natCast_nonneg 33492))).add (cert_cmul_neg (cert_db_89_12) 475910 (Int.natCast_nonneg 475910))).add (cert_cmul_neg (cert_db_89_13) 162919 (Int.natCast_nonneg 162919))).add (cert_cmul_pos (cert_db_89_14) 164012 (Int.natCast_nonneg 164012))).add (cert_cmul_neg (cert_db_89_15) 35933 (Int.natCast_nonneg 35933))).add (cert_cmul_pos (cert_db_89_16) 189708 (Int.natCast_nonneg 189708))).add (cert_cmul_neg (cert_db_89_17) 40304 (Int.natCast_nonneg 40304))).add (cert_cmul_neg (cert_db_89_18) 95238 (Int.natCast_nonneg 95238))).add (cert_cmul_neg (cert_db_89_19) 289954 (Int.natCast_nonneg 289954))).add (cert_cmul_neg (cert_db_89_20) 135144 (Int.natCast_nonneg 135144))).add (cert_cmul_neg (cert_db_89_21) 62624 (Int.natCast_nonneg 62624))).add (cert_cmul_pos (cert_db_89_22) 84926 (Int.natCast_nonneg 84926)))
  have hDG : Cert BBx0_89 150 (Szpiro.Cartier.theta G89) deG_89 dmG_89 := by
    rw [G89]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq ((((((((((((((((((((((((cert_cmul_pos (cert_db_89_0) 199 (Int.natCast_nonneg 199))).add (cert_cmul_pos (cert_db_89_1) 958441 (Int.natCast_nonneg 958441))).add (cert_cmul_neg (cert_db_89_2) 53825 (Int.natCast_nonneg 53825))).add (cert_cmul_pos (cert_db_89_3) 96300 (Int.natCast_nonneg 96300))).add (cert_cmul_pos (cert_db_89_4) 1822 (Int.natCast_nonneg 1822))).add (cert_cmul_neg (cert_db_89_5) 168839 (Int.natCast_nonneg 168839))).add (cert_cmul_neg (cert_db_89_6) 130337 (Int.natCast_nonneg 130337))).add (cert_cmul_pos (cert_db_89_7) 75552 (Int.natCast_nonneg 75552))).add (cert_cmul_neg (cert_db_89_8) 160372 (Int.natCast_nonneg 160372))).add (cert_cmul_pos (cert_db_89_9) 7094 (Int.natCast_nonneg 7094))).add (cert_cmul_pos (cert_db_89_10) 26703 (Int.natCast_nonneg 26703))).add (cert_cmul_neg (cert_db_89_11) 98832 (Int.natCast_nonneg 98832))).add (cert_cmul_neg (cert_db_89_12) 64569 (Int.natCast_nonneg 64569))).add (cert_cmul_neg (cert_db_89_13) 63033 (Int.natCast_nonneg 63033))).add (cert_cmul_neg (cert_db_89_14) 97168 (Int.natCast_nonneg 97168))).add (cert_cmul_neg (cert_db_89_15) 64074 (Int.natCast_nonneg 64074))).add (cert_cmul_neg (cert_db_89_16) 61090 (Int.natCast_nonneg 61090))).add (cert_cmul_pos (cert_db_89_17) 34184 (Int.natCast_nonneg 34184))).add (cert_cmul_neg (cert_db_89_18) 31302 (Int.natCast_nonneg 31302))).add (cert_cmul_neg (cert_db_89_19) 160916 (Int.natCast_nonneg 160916))).add (cert_cmul_pos (cert_db_89_20) 64582 (Int.natCast_nonneg 64582))).add (cert_cmul_neg (cert_db_89_21) 86286 (Int.natCast_nonneg 86286))).add (cert_cmul_pos (cert_db_89_22) 130206 (Int.natCast_nonneg 130206)))
  have hH : Cert BBx0_89 150 h89 eH_89 mH_89 :=
    cert_mod_eq ((cert_mul_modP hF hDG).sub (cert_mul_modP hG hDF))
  have hP : Cert BBx0_89 150 phi89 ePhi_89 mPhi_89 :=
    cert_mod_eq (((((((((cert_cmul_pos (cert_thX0_89 (k := 0) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_89 (k := 1) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_89 (k := 2) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_89 (k := 3) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_89 (k := 4) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_89 (k := 5) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_89 (k := 6) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_89 (k := 7) (by decide)) 1 (Int.natCast_nonneg 1)))
  have hG2 : Cert BBx0_89 150 (G89 * G89) eG2_89 mG2_89 := cert_mul_modP hG hG
  have hF2 : Cert BBx0_89 150 (F89 * F89) eF2_89 mF2_89 := cert_mul_modP hF hF
  have h1 := (cert_cmul_pos (cert_mul_modP hG2 hG) 4 (Int.natCast_nonneg 4))
  have h2 := (cert_cmul_pos (cert_mul_modP hG2 hF) 5 (Int.natCast_nonneg 5))
  have h3 := (cert_cmul_pos (cert_mul_modP hG hF2) 16 (Int.natCast_nonneg 16))
  have h4 := (cert_cmul_pos (cert_mul_modP hF2 hF) 20 (Int.natCast_nonneg 20))
  have hI : Cert BBx0_89 150 inner89 eI_89 mI_89 := by
    have h := cert_mod_eq (((h1.add h2).add h3).add h4)
    have heq : C 4 * (G89 * G89 * G89) + C 5 * (G89 * G89 * F89) +
        C 16 * (G89 * (F89 * F89)) + C 20 * (F89 * F89 * F89) = inner89 := by
      rw [inner89]; simp only [map_ofNat]; ring
    rwa [heq] at h
  have hS : C 4 * (h89 * h89) - (phi89 * phi89) * (F89 * inner89) =
      4 * h89 ^ 2 - phi89 ^ 2 * (F89 * inner89) := by simp only [map_ofNat]; ring
  rw [← hS]
  exact ((cert_cmul_pos (cert_mul_modP hH hH) 4 (Int.natCast_nonneg 4))).sub (cert_mul_modP (cert_mul_modP hP hP) (cert_mul_modP hF hI))

theorem coeffs89 : ∀ n ≤ 150,
    coeff n (4 * h89 ^ 2) = coeff n (phi89 ^ 2 * (F89 * inner89)) := by
  intro n hn
  have h := cert_S89.coeff_eq_zero eS_89_mod mS_89_lt n hn
  rw [map_sub, sub_eq_zero] at h
  exact h

/-! ## Modular forms on `Γ₀(89)` and Sturm's bound -/

noncomputable section Forms

def bMF_89_0 : ModularForm (Γ 89) 4 := e4Form 89
def bMF_89_1 : ModularForm (Γ 89) 4 := e4NForm 89
def bMF_89_2 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_0.thetaForm)
def bMF_89_3 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_1.thetaForm)
def bMF_89_4 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_2.thetaForm)
def bMF_89_5 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_4.thetaForm)
def bMF_89_6 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_5.thetaForm)
def bMF_89_7 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_6.thetaForm)
def bMF_89_8 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_7.thetaForm)
def bMF_89_9 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_0.thetaForm.mul g89_8.thetaForm)
def bMF_89_10 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_1.thetaForm)
def bMF_89_11 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_2.thetaForm)
def bMF_89_12 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_4.thetaForm)
def bMF_89_13 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_5.thetaForm)
def bMF_89_14 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_6.thetaForm)
def bMF_89_15 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_7.thetaForm)
def bMF_89_16 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_1.thetaForm.mul g89_8.thetaForm)
def bMF_89_17 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_2.thetaForm.mul g89_2.thetaForm)
def bMF_89_18 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_2.thetaForm.mul g89_8.thetaForm)
def bMF_89_19 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_4.thetaForm.mul g89_8.thetaForm)
def bMF_89_20 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_5.thetaForm.mul g89_8.thetaForm)
def bMF_89_21 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_6.thetaForm.mul g89_8.thetaForm)
def bMF_89_22 : ModularForm (Γ 89) 4 := ModularForm.mcast (by norm_num) (g89_7.thetaForm.mul g89_8.thetaForm)

theorem map_bZ_89_0 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_0 = qExpansion 1 bMF_89_0 := map_e4Z 89
theorem map_bZ_89_1 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_1 = qExpansion 1 bMF_89_1 := map_e4NZ 89
theorem map_bZ_89_2 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_2 = qExpansion 1 bMF_89_2 := by
  simp only [bZ_89_2, map_mul, map_thetaZ, bMF_89_2, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_3 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_3 = qExpansion 1 bMF_89_3 := by
  simp only [bZ_89_3, map_mul, map_thetaZ, bMF_89_3, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_4 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_4 = qExpansion 1 bMF_89_4 := by
  simp only [bZ_89_4, map_mul, map_thetaZ, bMF_89_4, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_5 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_5 = qExpansion 1 bMF_89_5 := by
  simp only [bZ_89_5, map_mul, map_thetaZ, bMF_89_5, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_6 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_6 = qExpansion 1 bMF_89_6 := by
  simp only [bZ_89_6, map_mul, map_thetaZ, bMF_89_6, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_7 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_7 = qExpansion 1 bMF_89_7 := by
  simp only [bZ_89_7, map_mul, map_thetaZ, bMF_89_7, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_8 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_8 = qExpansion 1 bMF_89_8 := by
  simp only [bZ_89_8, map_mul, map_thetaZ, bMF_89_8, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_9 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_9 = qExpansion 1 bMF_89_9 := by
  simp only [bZ_89_9, map_mul, map_thetaZ, bMF_89_9, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_10 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_10 = qExpansion 1 bMF_89_10 := by
  simp only [bZ_89_10, map_mul, map_thetaZ, bMF_89_10, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_11 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_11 = qExpansion 1 bMF_89_11 := by
  simp only [bZ_89_11, map_mul, map_thetaZ, bMF_89_11, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_12 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_12 = qExpansion 1 bMF_89_12 := by
  simp only [bZ_89_12, map_mul, map_thetaZ, bMF_89_12, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_13 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_13 = qExpansion 1 bMF_89_13 := by
  simp only [bZ_89_13, map_mul, map_thetaZ, bMF_89_13, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_14 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_14 = qExpansion 1 bMF_89_14 := by
  simp only [bZ_89_14, map_mul, map_thetaZ, bMF_89_14, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_15 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_15 = qExpansion 1 bMF_89_15 := by
  simp only [bZ_89_15, map_mul, map_thetaZ, bMF_89_15, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_16 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_16 = qExpansion 1 bMF_89_16 := by
  simp only [bZ_89_16, map_mul, map_thetaZ, bMF_89_16, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_17 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_17 = qExpansion 1 bMF_89_17 := by
  simp only [bZ_89_17, map_mul, map_thetaZ, bMF_89_17, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_18 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_18 = qExpansion 1 bMF_89_18 := by
  simp only [bZ_89_18, map_mul, map_thetaZ, bMF_89_18, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_19 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_19 = qExpansion 1 bMF_89_19 := by
  simp only [bZ_89_19, map_mul, map_thetaZ, bMF_89_19, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_20 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_20 = qExpansion 1 bMF_89_20 := by
  simp only [bZ_89_20, map_mul, map_thetaZ, bMF_89_20, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_21 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_21 = qExpansion 1 bMF_89_21 := by
  simp only [bZ_89_21, map_mul, map_thetaZ, bMF_89_21, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_89_22 : PowerSeries.map (Int.castRingHom ℂ) bZ_89_22 = qExpansion 1 bMF_89_22 := by
  simp only [bZ_89_22, map_mul, map_thetaZ, bMF_89_22, ModularForm.qExpansion_mcast, qExpansion_mul']

def F89MF : ModularForm (Γ 89) 4 := (((((((((((((((((((((((21 : ℂ) • bMF_89_0) + (784179 : ℂ) • bMF_89_1) + ((-43788) : ℂ) • bMF_89_2) + ((-4950) : ℂ) • bMF_89_3) + (77904 : ℂ) • bMF_89_4) + ((-124296) : ℂ) • bMF_89_5) + ((-212779) : ℂ) • bMF_89_6) + (41842 : ℂ) • bMF_89_7) + ((-36425) : ℂ) • bMF_89_8) + (90054 : ℂ) • bMF_89_9) + (254126 : ℂ) • bMF_89_10) + (33492 : ℂ) • bMF_89_11) + ((-475910) : ℂ) • bMF_89_12) + ((-162919) : ℂ) • bMF_89_13) + (164012 : ℂ) • bMF_89_14) + ((-35933) : ℂ) • bMF_89_15) + (189708 : ℂ) • bMF_89_16) + ((-40304) : ℂ) • bMF_89_17) + ((-95238) : ℂ) • bMF_89_18) + ((-289954) : ℂ) • bMF_89_19) + ((-135144) : ℂ) • bMF_89_20) + ((-62624) : ℂ) • bMF_89_21) + (84926 : ℂ) • bMF_89_22
def G89MF : ModularForm (Γ 89) 4 := (((((((((((((((((((((((199 : ℂ) • bMF_89_0) + (958441 : ℂ) • bMF_89_1) + ((-53825) : ℂ) • bMF_89_2) + (96300 : ℂ) • bMF_89_3) + (1822 : ℂ) • bMF_89_4) + ((-168839) : ℂ) • bMF_89_5) + ((-130337) : ℂ) • bMF_89_6) + (75552 : ℂ) • bMF_89_7) + ((-160372) : ℂ) • bMF_89_8) + (7094 : ℂ) • bMF_89_9) + (26703 : ℂ) • bMF_89_10) + ((-98832) : ℂ) • bMF_89_11) + ((-64569) : ℂ) • bMF_89_12) + ((-63033) : ℂ) • bMF_89_13) + ((-97168) : ℂ) • bMF_89_14) + ((-64074) : ℂ) • bMF_89_15) + ((-61090) : ℂ) • bMF_89_16) + (34184 : ℂ) • bMF_89_17) + ((-31302) : ℂ) • bMF_89_18) + ((-160916) : ℂ) • bMF_89_19) + (64582 : ℂ) • bMF_89_20) + ((-86286) : ℂ) • bMF_89_21) + (130206 : ℂ) • bMF_89_22
def phi89MF : ModularForm (Γ 89) 2 := ((((((((1 : ℂ) • g89_0.thetaForm) + (1 : ℂ) • g89_1.thetaForm) + ((-1) : ℂ) • g89_2.thetaForm) + ((-1) : ℂ) • g89_3.thetaForm) + ((-1) : ℂ) • g89_4.thetaForm) + (1 : ℂ) • g89_5.thetaForm) + (1 : ℂ) • g89_6.thetaForm) + ((-1) : ℂ) • g89_7.thetaForm

theorem coe_phi89MF (τ : ℍ) : phi89MF τ = 2 * cusp89 τ := by
  change ((1 : ℂ) * g89_0.thetaForm τ + (1 : ℂ) * g89_1.thetaForm τ + ((-1) : ℂ) * g89_2.thetaForm τ + ((-1) : ℂ) * g89_3.thetaForm τ + ((-1) : ℂ) * g89_4.thetaForm τ + (1 : ℂ) * g89_5.thetaForm τ + (1 : ℂ) * g89_6.thetaForm τ + ((-1) : ℂ) * g89_7.thetaForm τ) =
    2 * (((1 / 2 : ℂ) * (g89_0.thetaForm τ - g89_7.thetaForm τ)) + ((1 / 2 : ℂ) * (g89_1.thetaForm τ - g89_7.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g89_2.thetaForm τ - g89_7.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g89_3.thetaForm τ - g89_7.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g89_4.thetaForm τ - g89_7.thetaForm τ)) + ((1 / 2 : ℂ) * (g89_5.thetaForm τ - g89_7.thetaForm τ)) + ((1 / 2 : ℂ) * (g89_6.thetaForm τ - g89_7.thetaForm τ)))
  ring

theorem map_F89 : PowerSeries.map (Int.castRingHom ℂ) F89 = qExpansion 1 F89MF := by
  rw [F89, qExpansion_eq_qExpansionAt F89MF, F89MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_89_0, map_bZ_89_1, map_bZ_89_2, map_bZ_89_3, map_bZ_89_4, map_bZ_89_5, map_bZ_89_6, map_bZ_89_7, map_bZ_89_8, map_bZ_89_9, map_bZ_89_10, map_bZ_89_11, map_bZ_89_12, map_bZ_89_13, map_bZ_89_14, map_bZ_89_15, map_bZ_89_16, map_bZ_89_17, map_bZ_89_18, map_bZ_89_19, map_bZ_89_20, map_bZ_89_21, map_bZ_89_22]
  simp

theorem map_G89 : PowerSeries.map (Int.castRingHom ℂ) G89 = qExpansion 1 G89MF := by
  rw [G89, qExpansion_eq_qExpansionAt G89MF, G89MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_89_0, map_bZ_89_1, map_bZ_89_2, map_bZ_89_3, map_bZ_89_4, map_bZ_89_5, map_bZ_89_6, map_bZ_89_7, map_bZ_89_8, map_bZ_89_9, map_bZ_89_10, map_bZ_89_11, map_bZ_89_12, map_bZ_89_13, map_bZ_89_14, map_bZ_89_15, map_bZ_89_16, map_bZ_89_17, map_bZ_89_18, map_bZ_89_19, map_bZ_89_20, map_bZ_89_21, map_bZ_89_22]
  simp

theorem map_phi89 : PowerSeries.map (Int.castRingHom ℂ) phi89 = qExpansion 1 phi89MF := by
  rw [phi89, qExpansion_eq_qExpansionAt phi89MF, phi89MF]
  simp only [map_add, map_mul, map_C, map_smul, map_thetaZ, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

def h89MF : ModularForm (Γ 89) 10 :=
  ModularForm.mcast (by norm_num) (F89MF.mul (Derivative.serreDerivativeMF 4 G89MF Γ_le)) -
    ModularForm.mcast (by norm_num) (G89MF.mul (Derivative.serreDerivativeMF 4 F89MF Γ_le))

open Derivative in
theorem coe_h89MF : ⇑h89MF = ⇑F89MF * D ⇑G89MF - ⇑G89MF * D ⇑F89MF := by
  funext τ
  simp only [h89MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change F89MF τ * serreDerivative 4 G89MF τ - G89MF τ * serreDerivative 4 F89MF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_h89MF : qExpansion 1 h89MF =
    qExpansion 1 F89MF * TauTrack.theta (qExpansion 1 G89MF) -
      qExpansion 1 G89MF * TauTrack.theta (qExpansion 1 F89MF) := by
  have hf := isQNice F89MF
  have hg := isQNice G89MF
  rw [coe_h89MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_h89 : PowerSeries.map (Int.castRingHom ℂ) h89 = qExpansion 1 h89MF := by
  rw [h89, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F89, map_G89, qExpansion_h89MF, cartier_theta_eq, cartier_theta_eq]

def i89MF : ModularForm (Γ 89) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (G89MF.mul (G89MF.mul G89MF)) +
    (5 : ℂ) • ModularForm.mcast (by norm_num) ((G89MF.mul G89MF).mul F89MF) +
    (16 : ℂ) • ModularForm.mcast (by norm_num) (G89MF.mul (F89MF.mul F89MF)) +
    (20 : ℂ) • ModularForm.mcast (by norm_num) (F89MF.mul (F89MF.mul F89MF))

def lhs20_89 : ModularForm (Γ 89) 20 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (h89MF.mul h89MF)

def rhs20_89 : ModularForm (Γ 89) 20 :=
  ModularForm.mcast (by norm_num) ((phi89MF.mul phi89MF).mul (F89MF.mul i89MF))

theorem qExpansion_lhs20_89 :
    qExpansion 1 lhs20_89 = PowerSeries.map (Int.castRingHom ℂ) (4 * h89 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20_89, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_h89, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_i89MF :
    qExpansion 1 i89MF = PowerSeries.map (Int.castRingHom ℂ) inner89 := by
  rw [qExpansion_eq_qExpansionAt, i89MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]
  simp only [inner89, map_mul, map_add, map_pow, map_ofNat, map_F89, map_G89]
  ring

theorem qExpansion_rhs20_89 :
    qExpansion 1 rhs20_89 = PowerSeries.map (Int.castRingHom ℂ) (phi89 ^ 2 * (F89 * inner89)) := by
  rw [rhs20_89, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',
    qExpansion_mul', qExpansion_i89MF, map_mul, map_mul, map_pow, map_phi89, map_F89]
  ring

/-- **The weight-20 Weierstrass identity in `M_20(Γ₀(89))`** (Sturm bound 150). -/
theorem sturm20_89 : lhs20_89 = rhs20_89 := by
  have hw : (Γ 89).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 89
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_89] at hi
  have hiM : i ≤ 150 := by simpa using hi
  rw [hw, qExpansion_lhs20_89, qExpansion_rhs20_89, coeff_map, coeff_map, coeffs89 i hiM]

/-- **The weight-20 Weierstrass identity in `ℤ⟦q⟧`.** -/
theorem rel89 :
    4 * (F89 * Szpiro.Cartier.theta G89 - G89 * Szpiro.Cartier.theta F89) ^ 2 =
      phi89 ^ 2 * (F89 * (4 * G89 ^ 3 + C 5 * G89 ^ 2 * F89 +
        C 16 * G89 * F89 ^ 2 + C 20 * F89 ^ 3)) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  change PowerSeries.map (Int.castRingHom ℂ) (4 * h89 ^ 2) =
    PowerSeries.map (Int.castRingHom ℂ) (phi89 ^ 2 * (F89 * inner89))
  rw [← qExpansion_lhs20_89, ← qExpansion_rhs20_89, sturm20_89]

end Forms

/-! ## Low coefficients -/

private theorem coeff_mul_two (A B : ℤ⟦X⟧) :
    coeff 2 (A * B) = coeff 0 A * coeff 2 B + coeff 1 A * coeff 1 B + coeff 2 A * coeff 0 B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i A * coeff j B)]
  simp [Finset.sum_range_succ]

private theorem coeff_mul_one (A B : ℤ⟦X⟧) :
    coeff 1 (A * B) = coeff 0 A * coeff 1 B + coeff 1 A * coeff 0 B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i A * coeff j B)]
  simp [Finset.sum_range_succ]

private theorem coeff_mul_zero (A B : ℤ⟦X⟧) :
    coeff 0 (A * B) = coeff 0 A * coeff 0 B := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private theorem coeff_bZ_89_0_0 : coeff 0 bZ_89_0 = 1 := by
  rw [bZ_89_0, agreeZ_e4_89 0 (by norm_num)]; decide
private theorem coeff_bZ_89_0_1 : coeff 1 bZ_89_0 = 240 := by
  rw [bZ_89_0, agreeZ_e4_89 1 (by norm_num)]; decide
private theorem coeff_bZ_89_0_2 : coeff 2 bZ_89_0 = 2160 := by
  rw [bZ_89_0, agreeZ_e4_89 2 (by norm_num)]; decide
private theorem coeff_bZ_89_1_0 : coeff 0 bZ_89_1 = 1 := by
  rw [bZ_89_1, agreeZ_e4N_89 0 (by norm_num)]; decide
private theorem coeff_bZ_89_1_1 : coeff 1 bZ_89_1 = 0 := by
  rw [bZ_89_1, agreeZ_e4N_89 1 (by norm_num)]; decide
private theorem coeff_bZ_89_1_2 : coeff 2 bZ_89_1 = 0 := by
  rw [bZ_89_1, agreeZ_e4N_89 2 (by norm_num)]; decide
private theorem coeff_bZ_89_2_0 : coeff 0 bZ_89_2 = 1 := by
  rw [bZ_89_2, coeff_mul_zero, agree89_0 0 (by norm_num)]; decide
private theorem coeff_bZ_89_2_1 : coeff 1 bZ_89_2 = 0 := by
  rw [bZ_89_2, coeff_mul_one, agree89_0 0 (by norm_num), agree89_0 1 (by norm_num)]; decide
private theorem coeff_bZ_89_2_2 : coeff 2 bZ_89_2 = 12 := by
  rw [bZ_89_2, coeff_mul_two, agree89_0 0 (by norm_num), agree89_0 1 (by norm_num), agree89_0 2 (by norm_num)]; decide
private theorem coeff_bZ_89_3_0 : coeff 0 bZ_89_3 = 1 := by
  rw [bZ_89_3, coeff_mul_zero, agree89_0 0 (by norm_num), agree89_1 0 (by norm_num)]; decide
private theorem coeff_bZ_89_3_1 : coeff 1 bZ_89_3 = 2 := by
  rw [bZ_89_3, coeff_mul_one, agree89_0 0 (by norm_num), agree89_1 0 (by norm_num), agree89_0 1 (by norm_num), agree89_1 1 (by norm_num)]; decide
private theorem coeff_bZ_89_3_2 : coeff 2 bZ_89_3 = 6 := by
  rw [bZ_89_3, coeff_mul_two, agree89_0 0 (by norm_num), agree89_1 0 (by norm_num), agree89_0 1 (by norm_num), agree89_1 1 (by norm_num), agree89_0 2 (by norm_num), agree89_1 2 (by norm_num)]; decide
private theorem coeff_bZ_89_4_0 : coeff 0 bZ_89_4 = 1 := by
  rw [bZ_89_4, coeff_mul_zero, agree89_0 0 (by norm_num), agree89_2 0 (by norm_num)]; decide
private theorem coeff_bZ_89_4_1 : coeff 1 bZ_89_4 = 0 := by
  rw [bZ_89_4, coeff_mul_one, agree89_0 0 (by norm_num), agree89_2 0 (by norm_num), agree89_0 1 (by norm_num), agree89_2 1 (by norm_num)]; decide
private theorem coeff_bZ_89_4_2 : coeff 2 bZ_89_4 = 8 := by
  rw [bZ_89_4, coeff_mul_two, agree89_0 0 (by norm_num), agree89_2 0 (by norm_num), agree89_0 1 (by norm_num), agree89_2 1 (by norm_num), agree89_0 2 (by norm_num), agree89_2 2 (by norm_num)]; decide
private theorem coeff_bZ_89_5_0 : coeff 0 bZ_89_5 = 1 := by
  rw [bZ_89_5, coeff_mul_zero, agree89_0 0 (by norm_num), agree89_4 0 (by norm_num)]; decide
private theorem coeff_bZ_89_5_1 : coeff 1 bZ_89_5 = 0 := by
  rw [bZ_89_5, coeff_mul_one, agree89_0 0 (by norm_num), agree89_4 0 (by norm_num), agree89_0 1 (by norm_num), agree89_4 1 (by norm_num)]; decide
private theorem coeff_bZ_89_5_2 : coeff 2 bZ_89_5 = 6 := by
  rw [bZ_89_5, coeff_mul_two, agree89_0 0 (by norm_num), agree89_4 0 (by norm_num), agree89_0 1 (by norm_num), agree89_4 1 (by norm_num), agree89_0 2 (by norm_num), agree89_4 2 (by norm_num)]; decide
private theorem coeff_bZ_89_6_0 : coeff 0 bZ_89_6 = 1 := by
  rw [bZ_89_6, coeff_mul_zero, agree89_0 0 (by norm_num), agree89_5 0 (by norm_num)]; decide
private theorem coeff_bZ_89_6_1 : coeff 1 bZ_89_6 = 0 := by
  rw [bZ_89_6, coeff_mul_one, agree89_0 0 (by norm_num), agree89_5 0 (by norm_num), agree89_0 1 (by norm_num), agree89_5 1 (by norm_num)]; decide
private theorem coeff_bZ_89_6_2 : coeff 2 bZ_89_6 = 6 := by
  rw [bZ_89_6, coeff_mul_two, agree89_0 0 (by norm_num), agree89_5 0 (by norm_num), agree89_0 1 (by norm_num), agree89_5 1 (by norm_num), agree89_0 2 (by norm_num), agree89_5 2 (by norm_num)]; decide
private theorem coeff_bZ_89_7_0 : coeff 0 bZ_89_7 = 1 := by
  rw [bZ_89_7, coeff_mul_zero, agree89_0 0 (by norm_num), agree89_6 0 (by norm_num)]; decide
private theorem coeff_bZ_89_7_1 : coeff 1 bZ_89_7 = 0 := by
  rw [bZ_89_7, coeff_mul_one, agree89_0 0 (by norm_num), agree89_6 0 (by norm_num), agree89_0 1 (by norm_num), agree89_6 1 (by norm_num)]; decide
private theorem coeff_bZ_89_7_2 : coeff 2 bZ_89_7 = 6 := by
  rw [bZ_89_7, coeff_mul_two, agree89_0 0 (by norm_num), agree89_6 0 (by norm_num), agree89_0 1 (by norm_num), agree89_6 1 (by norm_num), agree89_0 2 (by norm_num), agree89_6 2 (by norm_num)]; decide
private theorem coeff_bZ_89_8_0 : coeff 0 bZ_89_8 = 1 := by
  rw [bZ_89_8, coeff_mul_zero, agree89_0 0 (by norm_num), agree89_7 0 (by norm_num)]; decide
private theorem coeff_bZ_89_8_1 : coeff 1 bZ_89_8 = 0 := by
  rw [bZ_89_8, coeff_mul_one, agree89_0 0 (by norm_num), agree89_7 0 (by norm_num), agree89_0 1 (by norm_num), agree89_7 1 (by norm_num)]; decide
private theorem coeff_bZ_89_8_2 : coeff 2 bZ_89_8 = 6 := by
  rw [bZ_89_8, coeff_mul_two, agree89_0 0 (by norm_num), agree89_7 0 (by norm_num), agree89_0 1 (by norm_num), agree89_7 1 (by norm_num), agree89_0 2 (by norm_num), agree89_7 2 (by norm_num)]; decide
private theorem coeff_bZ_89_9_0 : coeff 0 bZ_89_9 = 1 := by
  rw [bZ_89_9, coeff_mul_zero, agree89_0 0 (by norm_num), agree89_8 0 (by norm_num)]; decide
private theorem coeff_bZ_89_9_1 : coeff 1 bZ_89_9 = 2 := by
  rw [bZ_89_9, coeff_mul_one, agree89_0 0 (by norm_num), agree89_8 0 (by norm_num), agree89_0 1 (by norm_num), agree89_8 1 (by norm_num)]; decide
private theorem coeff_bZ_89_9_2 : coeff 2 bZ_89_9 = 6 := by
  rw [bZ_89_9, coeff_mul_two, agree89_0 0 (by norm_num), agree89_8 0 (by norm_num), agree89_0 1 (by norm_num), agree89_8 1 (by norm_num), agree89_0 2 (by norm_num), agree89_8 2 (by norm_num)]; decide
private theorem coeff_bZ_89_10_0 : coeff 0 bZ_89_10 = 1 := by
  rw [bZ_89_10, coeff_mul_zero, agree89_1 0 (by norm_num)]; decide
private theorem coeff_bZ_89_10_1 : coeff 1 bZ_89_10 = 4 := by
  rw [bZ_89_10, coeff_mul_one, agree89_1 0 (by norm_num), agree89_1 1 (by norm_num)]; decide
private theorem coeff_bZ_89_10_2 : coeff 2 bZ_89_10 = 4 := by
  rw [bZ_89_10, coeff_mul_two, agree89_1 0 (by norm_num), agree89_1 1 (by norm_num), agree89_1 2 (by norm_num)]; decide
private theorem coeff_bZ_89_11_0 : coeff 0 bZ_89_11 = 1 := by
  rw [bZ_89_11, coeff_mul_zero, agree89_1 0 (by norm_num), agree89_2 0 (by norm_num)]; decide
private theorem coeff_bZ_89_11_1 : coeff 1 bZ_89_11 = 2 := by
  rw [bZ_89_11, coeff_mul_one, agree89_1 0 (by norm_num), agree89_2 0 (by norm_num), agree89_1 1 (by norm_num), agree89_2 1 (by norm_num)]; decide
private theorem coeff_bZ_89_11_2 : coeff 2 bZ_89_11 = 2 := by
  rw [bZ_89_11, coeff_mul_two, agree89_1 0 (by norm_num), agree89_2 0 (by norm_num), agree89_1 1 (by norm_num), agree89_2 1 (by norm_num), agree89_1 2 (by norm_num), agree89_2 2 (by norm_num)]; decide
private theorem coeff_bZ_89_12_0 : coeff 0 bZ_89_12 = 1 := by
  rw [bZ_89_12, coeff_mul_zero, agree89_1 0 (by norm_num), agree89_4 0 (by norm_num)]; decide
private theorem coeff_bZ_89_12_1 : coeff 1 bZ_89_12 = 2 := by
  rw [bZ_89_12, coeff_mul_one, agree89_1 0 (by norm_num), agree89_4 0 (by norm_num), agree89_1 1 (by norm_num), agree89_4 1 (by norm_num)]; decide
private theorem coeff_bZ_89_12_2 : coeff 2 bZ_89_12 = 0 := by
  rw [bZ_89_12, coeff_mul_two, agree89_1 0 (by norm_num), agree89_4 0 (by norm_num), agree89_1 1 (by norm_num), agree89_4 1 (by norm_num), agree89_1 2 (by norm_num), agree89_4 2 (by norm_num)]; decide
private theorem coeff_bZ_89_13_0 : coeff 0 bZ_89_13 = 1 := by
  rw [bZ_89_13, coeff_mul_zero, agree89_1 0 (by norm_num), agree89_5 0 (by norm_num)]; decide
private theorem coeff_bZ_89_13_1 : coeff 1 bZ_89_13 = 2 := by
  rw [bZ_89_13, coeff_mul_one, agree89_1 0 (by norm_num), agree89_5 0 (by norm_num), agree89_1 1 (by norm_num), agree89_5 1 (by norm_num)]; decide
private theorem coeff_bZ_89_13_2 : coeff 2 bZ_89_13 = 0 := by
  rw [bZ_89_13, coeff_mul_two, agree89_1 0 (by norm_num), agree89_5 0 (by norm_num), agree89_1 1 (by norm_num), agree89_5 1 (by norm_num), agree89_1 2 (by norm_num), agree89_5 2 (by norm_num)]; decide
private theorem coeff_bZ_89_14_0 : coeff 0 bZ_89_14 = 1 := by
  rw [bZ_89_14, coeff_mul_zero, agree89_1 0 (by norm_num), agree89_6 0 (by norm_num)]; decide
private theorem coeff_bZ_89_14_1 : coeff 1 bZ_89_14 = 2 := by
  rw [bZ_89_14, coeff_mul_one, agree89_1 0 (by norm_num), agree89_6 0 (by norm_num), agree89_1 1 (by norm_num), agree89_6 1 (by norm_num)]; decide
private theorem coeff_bZ_89_14_2 : coeff 2 bZ_89_14 = 0 := by
  rw [bZ_89_14, coeff_mul_two, agree89_1 0 (by norm_num), agree89_6 0 (by norm_num), agree89_1 1 (by norm_num), agree89_6 1 (by norm_num), agree89_1 2 (by norm_num), agree89_6 2 (by norm_num)]; decide
private theorem coeff_bZ_89_15_0 : coeff 0 bZ_89_15 = 1 := by
  rw [bZ_89_15, coeff_mul_zero, agree89_1 0 (by norm_num), agree89_7 0 (by norm_num)]; decide
private theorem coeff_bZ_89_15_1 : coeff 1 bZ_89_15 = 2 := by
  rw [bZ_89_15, coeff_mul_one, agree89_1 0 (by norm_num), agree89_7 0 (by norm_num), agree89_1 1 (by norm_num), agree89_7 1 (by norm_num)]; decide
private theorem coeff_bZ_89_15_2 : coeff 2 bZ_89_15 = 0 := by
  rw [bZ_89_15, coeff_mul_two, agree89_1 0 (by norm_num), agree89_7 0 (by norm_num), agree89_1 1 (by norm_num), agree89_7 1 (by norm_num), agree89_1 2 (by norm_num), agree89_7 2 (by norm_num)]; decide
private theorem coeff_bZ_89_16_0 : coeff 0 bZ_89_16 = 1 := by
  rw [bZ_89_16, coeff_mul_zero, agree89_1 0 (by norm_num), agree89_8 0 (by norm_num)]; decide
private theorem coeff_bZ_89_16_1 : coeff 1 bZ_89_16 = 4 := by
  rw [bZ_89_16, coeff_mul_one, agree89_1 0 (by norm_num), agree89_8 0 (by norm_num), agree89_1 1 (by norm_num), agree89_8 1 (by norm_num)]; decide
private theorem coeff_bZ_89_16_2 : coeff 2 bZ_89_16 = 4 := by
  rw [bZ_89_16, coeff_mul_two, agree89_1 0 (by norm_num), agree89_8 0 (by norm_num), agree89_1 1 (by norm_num), agree89_8 1 (by norm_num), agree89_1 2 (by norm_num), agree89_8 2 (by norm_num)]; decide
private theorem coeff_bZ_89_17_0 : coeff 0 bZ_89_17 = 1 := by
  rw [bZ_89_17, coeff_mul_zero, agree89_2 0 (by norm_num)]; decide
private theorem coeff_bZ_89_17_1 : coeff 1 bZ_89_17 = 0 := by
  rw [bZ_89_17, coeff_mul_one, agree89_2 0 (by norm_num), agree89_2 1 (by norm_num)]; decide
private theorem coeff_bZ_89_17_2 : coeff 2 bZ_89_17 = 4 := by
  rw [bZ_89_17, coeff_mul_two, agree89_2 0 (by norm_num), agree89_2 1 (by norm_num), agree89_2 2 (by norm_num)]; decide
private theorem coeff_bZ_89_18_0 : coeff 0 bZ_89_18 = 1 := by
  rw [bZ_89_18, coeff_mul_zero, agree89_2 0 (by norm_num), agree89_8 0 (by norm_num)]; decide
private theorem coeff_bZ_89_18_1 : coeff 1 bZ_89_18 = 2 := by
  rw [bZ_89_18, coeff_mul_one, agree89_2 0 (by norm_num), agree89_8 0 (by norm_num), agree89_2 1 (by norm_num), agree89_8 1 (by norm_num)]; decide
private theorem coeff_bZ_89_18_2 : coeff 2 bZ_89_18 = 2 := by
  rw [bZ_89_18, coeff_mul_two, agree89_2 0 (by norm_num), agree89_8 0 (by norm_num), agree89_2 1 (by norm_num), agree89_8 1 (by norm_num), agree89_2 2 (by norm_num), agree89_8 2 (by norm_num)]; decide
private theorem coeff_bZ_89_19_0 : coeff 0 bZ_89_19 = 1 := by
  rw [bZ_89_19, coeff_mul_zero, agree89_4 0 (by norm_num), agree89_8 0 (by norm_num)]; decide
private theorem coeff_bZ_89_19_1 : coeff 1 bZ_89_19 = 2 := by
  rw [bZ_89_19, coeff_mul_one, agree89_4 0 (by norm_num), agree89_8 0 (by norm_num), agree89_4 1 (by norm_num), agree89_8 1 (by norm_num)]; decide
private theorem coeff_bZ_89_19_2 : coeff 2 bZ_89_19 = 0 := by
  rw [bZ_89_19, coeff_mul_two, agree89_4 0 (by norm_num), agree89_8 0 (by norm_num), agree89_4 1 (by norm_num), agree89_8 1 (by norm_num), agree89_4 2 (by norm_num), agree89_8 2 (by norm_num)]; decide
private theorem coeff_bZ_89_20_0 : coeff 0 bZ_89_20 = 1 := by
  rw [bZ_89_20, coeff_mul_zero, agree89_5 0 (by norm_num), agree89_8 0 (by norm_num)]; decide
private theorem coeff_bZ_89_20_1 : coeff 1 bZ_89_20 = 2 := by
  rw [bZ_89_20, coeff_mul_one, agree89_5 0 (by norm_num), agree89_8 0 (by norm_num), agree89_5 1 (by norm_num), agree89_8 1 (by norm_num)]; decide
private theorem coeff_bZ_89_20_2 : coeff 2 bZ_89_20 = 0 := by
  rw [bZ_89_20, coeff_mul_two, agree89_5 0 (by norm_num), agree89_8 0 (by norm_num), agree89_5 1 (by norm_num), agree89_8 1 (by norm_num), agree89_5 2 (by norm_num), agree89_8 2 (by norm_num)]; decide
private theorem coeff_bZ_89_21_0 : coeff 0 bZ_89_21 = 1 := by
  rw [bZ_89_21, coeff_mul_zero, agree89_6 0 (by norm_num), agree89_8 0 (by norm_num)]; decide
private theorem coeff_bZ_89_21_1 : coeff 1 bZ_89_21 = 2 := by
  rw [bZ_89_21, coeff_mul_one, agree89_6 0 (by norm_num), agree89_8 0 (by norm_num), agree89_6 1 (by norm_num), agree89_8 1 (by norm_num)]; decide
private theorem coeff_bZ_89_21_2 : coeff 2 bZ_89_21 = 0 := by
  rw [bZ_89_21, coeff_mul_two, agree89_6 0 (by norm_num), agree89_8 0 (by norm_num), agree89_6 1 (by norm_num), agree89_8 1 (by norm_num), agree89_6 2 (by norm_num), agree89_8 2 (by norm_num)]; decide
private theorem coeff_bZ_89_22_0 : coeff 0 bZ_89_22 = 1 := by
  rw [bZ_89_22, coeff_mul_zero, agree89_7 0 (by norm_num), agree89_8 0 (by norm_num)]; decide
private theorem coeff_bZ_89_22_1 : coeff 1 bZ_89_22 = 2 := by
  rw [bZ_89_22, coeff_mul_one, agree89_7 0 (by norm_num), agree89_8 0 (by norm_num), agree89_7 1 (by norm_num), agree89_8 1 (by norm_num)]; decide
private theorem coeff_bZ_89_22_2 : coeff 2 bZ_89_22 = 0 := by
  rw [bZ_89_22, coeff_mul_two, agree89_7 0 (by norm_num), agree89_8 0 (by norm_num), agree89_7 1 (by norm_num), agree89_8 1 (by norm_num), agree89_7 2 (by norm_num), agree89_8 2 (by norm_num)]; decide

theorem coeff_F89_zero : coeff 0 F89 = 0 := by
  rw [F89]
  simp only [map_add, coeff_C_mul, coeff_bZ_89_0_0, coeff_bZ_89_1_0, coeff_bZ_89_2_0, coeff_bZ_89_3_0, coeff_bZ_89_4_0, coeff_bZ_89_5_0, coeff_bZ_89_6_0, coeff_bZ_89_7_0, coeff_bZ_89_8_0, coeff_bZ_89_9_0, coeff_bZ_89_10_0, coeff_bZ_89_11_0, coeff_bZ_89_12_0, coeff_bZ_89_13_0, coeff_bZ_89_14_0, coeff_bZ_89_15_0, coeff_bZ_89_16_0, coeff_bZ_89_17_0, coeff_bZ_89_18_0, coeff_bZ_89_19_0, coeff_bZ_89_20_0, coeff_bZ_89_21_0, coeff_bZ_89_22_0]
  norm_num

theorem coeff_F89_one : coeff 1 F89 = 0 := by
  rw [F89]
  simp only [map_add, coeff_C_mul, coeff_bZ_89_0_1, coeff_bZ_89_1_1, coeff_bZ_89_2_1, coeff_bZ_89_3_1, coeff_bZ_89_4_1, coeff_bZ_89_5_1, coeff_bZ_89_6_1, coeff_bZ_89_7_1, coeff_bZ_89_8_1, coeff_bZ_89_9_1, coeff_bZ_89_10_1, coeff_bZ_89_11_1, coeff_bZ_89_12_1, coeff_bZ_89_13_1, coeff_bZ_89_14_1, coeff_bZ_89_15_1, coeff_bZ_89_16_1, coeff_bZ_89_17_1, coeff_bZ_89_18_1, coeff_bZ_89_19_1, coeff_bZ_89_20_1, coeff_bZ_89_21_1, coeff_bZ_89_22_1]
  norm_num

theorem coeff_F89_two : coeff 2 F89 = 154440 := by
  rw [F89]
  simp only [map_add, coeff_C_mul, coeff_bZ_89_0_2, coeff_bZ_89_1_2, coeff_bZ_89_2_2, coeff_bZ_89_3_2, coeff_bZ_89_4_2, coeff_bZ_89_5_2, coeff_bZ_89_6_2, coeff_bZ_89_7_2, coeff_bZ_89_8_2, coeff_bZ_89_9_2, coeff_bZ_89_10_2, coeff_bZ_89_11_2, coeff_bZ_89_12_2, coeff_bZ_89_13_2, coeff_bZ_89_14_2, coeff_bZ_89_15_2, coeff_bZ_89_16_2, coeff_bZ_89_17_2, coeff_bZ_89_18_2, coeff_bZ_89_19_2, coeff_bZ_89_20_2, coeff_bZ_89_21_2, coeff_bZ_89_22_2]
  norm_num

theorem coeff_G89_zero : coeff 0 G89 = 154440 := by
  rw [G89]
  simp only [map_add, coeff_C_mul, coeff_bZ_89_0_0, coeff_bZ_89_1_0, coeff_bZ_89_2_0, coeff_bZ_89_3_0, coeff_bZ_89_4_0, coeff_bZ_89_5_0, coeff_bZ_89_6_0, coeff_bZ_89_7_0, coeff_bZ_89_8_0, coeff_bZ_89_9_0, coeff_bZ_89_10_0, coeff_bZ_89_11_0, coeff_bZ_89_12_0, coeff_bZ_89_13_0, coeff_bZ_89_14_0, coeff_bZ_89_15_0, coeff_bZ_89_16_0, coeff_bZ_89_17_0, coeff_bZ_89_18_0, coeff_bZ_89_19_0, coeff_bZ_89_20_0, coeff_bZ_89_21_0, coeff_bZ_89_22_0]
  norm_num

theorem coeff_h89_two : coeff 2 h89 = -47703427200 := by
  rw [h89, map_sub, coeff_mul_two, coeff_mul_two,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    coeff_F89_zero, coeff_F89_one, coeff_F89_two, coeff_G89_zero]
  norm_num

theorem coeff_phi89_eq (m : ℕ) :
    ((coeff m phi89 : ℤ) : ℂ) = 2 * (qExpansion 1 cusp89).coeff m := by
  rw [phi89]
  simp only [map_add, coeff_C_mul, coeff_thetaZ]
  rw [qExpansion_cusp89_coeff]
  push_cast
  ring

end TauTrack.Level89
