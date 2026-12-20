/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.Newform113
public import TauTrack.Level113.X0113_Raw
public import TauTrack.BSDLadder.ThetaParam
public import TauTrack.Level113.EtaCert113

/-!
# `X₀(113)` covers `113a1`: weight-4 parametrization and weight-20 Weierstrass identity
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level113

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT cartier_theta_eq)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.DeltaFormN

theorem agreeX0_113 : ∀ k < 16, AgreeTo 190 (thetaZ (lat113 k)) (zN (shX0_113 k)) := by
  intro k hk n hn
  have htake (l : List ℕ) : zN (l.take 191) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 191)]
  simpa [shX0_113, htake] using agree113_sturm k hk n (by omega)

/-! ## Basis elements and integral series -/

noncomputable def bZ_113_0 : ℤ⟦X⟧ := e4Z
noncomputable def bZ_113_1 : ℤ⟦X⟧ := e4NZ 113
noncomputable def bZ_113_2 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_0
noncomputable def bZ_113_3 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_1
noncomputable def bZ_113_4 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_2
noncomputable def bZ_113_5 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_4
noncomputable def bZ_113_6 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_5
noncomputable def bZ_113_7 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_7
noncomputable def bZ_113_8 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_8
noncomputable def bZ_113_9 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_10
noncomputable def bZ_113_10 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_11
noncomputable def bZ_113_11 : ℤ⟦X⟧ := thetaZ g113_0 * thetaZ g113_12
noncomputable def bZ_113_12 : ℤ⟦X⟧ := thetaZ g113_1 * thetaZ g113_1
noncomputable def bZ_113_13 : ℤ⟦X⟧ := thetaZ g113_1 * thetaZ g113_2
noncomputable def bZ_113_14 : ℤ⟦X⟧ := thetaZ g113_1 * thetaZ g113_4
noncomputable def bZ_113_15 : ℤ⟦X⟧ := thetaZ g113_1 * thetaZ g113_5
noncomputable def bZ_113_16 : ℤ⟦X⟧ := thetaZ g113_1 * thetaZ g113_7
noncomputable def bZ_113_17 : ℤ⟦X⟧ := thetaZ g113_1 * thetaZ g113_8
noncomputable def bZ_113_18 : ℤ⟦X⟧ := thetaZ g113_1 * thetaZ g113_10
noncomputable def bZ_113_19 : ℤ⟦X⟧ := thetaZ g113_1 * thetaZ g113_11
noncomputable def bZ_113_20 : ℤ⟦X⟧ := thetaZ g113_1 * thetaZ g113_12
noncomputable def bZ_113_21 : ℤ⟦X⟧ := thetaZ g113_2 * thetaZ g113_2
noncomputable def bZ_113_22 : ℤ⟦X⟧ := thetaZ g113_2 * thetaZ g113_4
noncomputable def bZ_113_23 : ℤ⟦X⟧ := thetaZ g113_2 * thetaZ g113_5
noncomputable def bZ_113_24 : ℤ⟦X⟧ := thetaZ g113_2 * thetaZ g113_10
noncomputable def bZ_113_25 : ℤ⟦X⟧ := thetaZ g113_2 * thetaZ g113_11
noncomputable def bZ_113_26 : ℤ⟦X⟧ := thetaZ g113_2 * thetaZ g113_12
noncomputable def bZ_113_27 : ℤ⟦X⟧ := thetaZ g113_4 * thetaZ g113_10
noncomputable def bZ_113_28 : ℤ⟦X⟧ := thetaZ g113_4 * thetaZ g113_11

noncomputable def phi113 : ℤ⟦X⟧ := (((((((((C (-1) * thetaZ g113_0) + C 1 * thetaZ g113_1) + C 1 * thetaZ g113_2) + C 1 * thetaZ g113_3) + C (-1) * thetaZ g113_4) + C (-1) * thetaZ g113_5) + C (-1) * thetaZ g113_6) + C (-1) * thetaZ g113_7) + C 1 * thetaZ g113_8) + C 1 * thetaZ g113_9
noncomputable def F113 : ℤ⟦X⟧ := ((((((((((((((((((((((((((((C 69 * bZ_113_0) + C 1264131 * bZ_113_1) + C 69055 * bZ_113_2) + C 116250 * bZ_113_3) + C 211254 * bZ_113_4) + C 134397 * bZ_113_5) + C 194899 * bZ_113_6) + C (-109563) * bZ_113_7) + C (-76357) * bZ_113_8) + C 103967 * bZ_113_9) + C (-42278) * bZ_113_10) + C (-67797) * bZ_113_11) + C 214980 * bZ_113_12) + C 74325 * bZ_113_13) + C (-203459) * bZ_113_14) + C (-243331) * bZ_113_15) + C 11923 * bZ_113_16) + C (-263641) * bZ_113_17) + C (-172747) * bZ_113_18) + C (-79028) * bZ_113_19) + C 193380 * bZ_113_20) + C (-456874) * bZ_113_21) + C (-591844) * bZ_113_22) + C (-519732) * bZ_113_23) + C (-16485) * bZ_113_24) + C (-83369) * bZ_113_25) + C 228121 * bZ_113_26) + C 213353 * bZ_113_27) + C (-103599) * bZ_113_28
noncomputable def G113 : ℤ⟦X⟧ := ((((((((((((((((((((((((((((C (-254) * bZ_113_0) + C (-2477186) * bZ_113_1) + C (-91545) * bZ_113_2) + C (-231129) * bZ_113_3) + C (-36576) * bZ_113_4) + C 21754 * bZ_113_5) + C (-6631) * bZ_113_6) + C 89712 * bZ_113_7) + C 112594 * bZ_113_8) + C 193317 * bZ_113_9) + C (-244633) * bZ_113_10) + C 16082 * bZ_113_11) + C (-414130) * bZ_113_12) + C (-209537) * bZ_113_13) + C 285228 * bZ_113_14) + C 462896 * bZ_113_15) + C (-192382) * bZ_113_16) + C 264360 * bZ_113_17) + C 176338 * bZ_113_18) + C 39168 * bZ_113_19) + C 38744 * bZ_113_20) + C 293110 * bZ_113_21) + C 375173 * bZ_113_22) + C 318395 * bZ_113_23) + C 70764 * bZ_113_24) + C 403565 * bZ_113_25) + C 267550 * bZ_113_26) + C 315763 * bZ_113_27) + C 255250 * bZ_113_28
noncomputable def h113 : ℤ⟦X⟧ := F113 * Szpiro.Cartier.theta G113 - G113 * Szpiro.Cartier.theta F113
noncomputable def inner113 : ℤ⟦X⟧ :=
  4 * G113 ^ 3 + C (-7) * G113 ^ 2 * F113 + C 16 * G113 * F113 ^ 2 + C (-28) * F113 ^ 3

private theorem cert_thX0_113 {k : ℕ} (hk : k < 16) :
    Cert BBx0_113 190 (thetaZ (lat113 k)) (Ex0_113 k) (Mx0_113 k) :=
  cert_of_agree_pure BBx0_113 (agreeX0_113 k hk) (length_shX0_113 k hk)

private theorem cert_dthX0_113 {k : ℕ} (hk : k < 16) :
    Cert BBx0_113 190 (Szpiro.Cartier.theta (thetaZ (lat113 k))) (DEx0_113 k) (DMx0_113 k) :=
  cert_theta_of_agree_pure BBx0_113 (agreeX0_113 k hk) (length_shX0_113 k hk)

private theorem agree_e4X0_113 : AgreeTo 190 e4Z (zT e4X0_113) := fun n hn ↦ by
  have htake : zT (e4Tab113.take 191) n = zT e4Tab113 n := by
    simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 191)]
  simpa [e4X0_113, htake] using agreeZ_e4_113 n (by omega)

private theorem cert_e4X0_113 : Cert BBx0_113 190 e4Z Ee4_113 Me4_113 :=
  cert_of_agree_zT_pure BBx0_113 agree_e4X0_113 length_e4X0_113

private theorem cert_de4X0_113 : Cert BBx0_113 190 (Szpiro.Cartier.theta e4Z) DEe4_113 DMe4_113 :=
  cert_of_agree_zT_pure BBx0_113 agreeZ_de4_113 de4Tab113_len

private theorem agree_e4NX0_113 : AgreeTo 190 (e4NZ 113) (zT e4NX0_113) := fun n hn ↦ by
  have htake : zT (e4NTab113.take 191) n = zT e4NTab113 n := by
    simp only [zT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 191)]
  simpa [e4NX0_113, htake] using agreeZ_e4N_113 n (by omega)

private theorem cert_e4NX0_113 : Cert BBx0_113 190 (e4NZ 113) Ee4N_113 Me4N_113 :=
  cert_of_agree_zT_pure BBx0_113 agree_e4NX0_113 length_e4NX0_113

private theorem cert_de4NX0_113 : Cert BBx0_113 190 (Szpiro.Cartier.theta (e4NZ 113)) DEe4N_113 DMe4N_113 :=
  cert_of_agree_zT_pure BBx0_113 agreeZ_de4N_113 de4NTab113_len

private theorem cert_b_113_0 : Cert BBx0_113 190 bZ_113_0 eB_113_0 mB_113_0 := cert_e4X0_113
private theorem cert_db_113_0 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_0) deB_113_0 dmB_113_0 := cert_de4X0_113
private theorem cert_b_113_1 : Cert BBx0_113 190 bZ_113_1 eB_113_1 mB_113_1 := cert_e4NX0_113
private theorem cert_db_113_1 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_1) deB_113_1 dmB_113_1 := cert_de4NX0_113
private theorem cert_b_113_2 : Cert BBx0_113 190 bZ_113_2 eB_113_2 mB_113_2 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 0) (by decide))
private theorem cert_db_113_2 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_2) deB_113_2 dmB_113_2 := by
  rw [bZ_113_2, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 0) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 0) (by decide)))
private theorem cert_b_113_3 : Cert BBx0_113 190 bZ_113_3 eB_113_3 mB_113_3 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 1) (by decide))
private theorem cert_db_113_3 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_3) deB_113_3 dmB_113_3 := by
  rw [bZ_113_3, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 1) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 1) (by decide)))
private theorem cert_b_113_4 : Cert BBx0_113 190 bZ_113_4 eB_113_4 mB_113_4 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 2) (by decide))
private theorem cert_db_113_4 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_4) deB_113_4 dmB_113_4 := by
  rw [bZ_113_4, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 2) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 2) (by decide)))
private theorem cert_b_113_5 : Cert BBx0_113 190 bZ_113_5 eB_113_5 mB_113_5 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 4) (by decide))
private theorem cert_db_113_5 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_5) deB_113_5 dmB_113_5 := by
  rw [bZ_113_5, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 4) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 4) (by decide)))
private theorem cert_b_113_6 : Cert BBx0_113 190 bZ_113_6 eB_113_6 mB_113_6 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 5) (by decide))
private theorem cert_db_113_6 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_6) deB_113_6 dmB_113_6 := by
  rw [bZ_113_6, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 5) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 5) (by decide)))
private theorem cert_b_113_7 : Cert BBx0_113 190 bZ_113_7 eB_113_7 mB_113_7 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 7) (by decide))
private theorem cert_db_113_7 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_7) deB_113_7 dmB_113_7 := by
  rw [bZ_113_7, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 7) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 7) (by decide)))
private theorem cert_b_113_8 : Cert BBx0_113 190 bZ_113_8 eB_113_8 mB_113_8 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 8) (by decide))
private theorem cert_db_113_8 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_8) deB_113_8 dmB_113_8 := by
  rw [bZ_113_8, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 8) (by decide)))
private theorem cert_b_113_9 : Cert BBx0_113 190 bZ_113_9 eB_113_9 mB_113_9 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 10) (by decide))
private theorem cert_db_113_9 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_9) deB_113_9 dmB_113_9 := by
  rw [bZ_113_9, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 10) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 10) (by decide)))
private theorem cert_b_113_10 : Cert BBx0_113 190 bZ_113_10 eB_113_10 mB_113_10 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 11) (by decide))
private theorem cert_db_113_10 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_10) deB_113_10 dmB_113_10 := by
  rw [bZ_113_10, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 11) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 11) (by decide)))
private theorem cert_b_113_11 : Cert BBx0_113 190 bZ_113_11 eB_113_11 mB_113_11 :=
  cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 12) (by decide))
private theorem cert_db_113_11 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_11) deB_113_11 dmB_113_11 := by
  rw [bZ_113_11, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 0) (by decide)) (cert_thX0_113 (k := 12) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 0) (by decide)) (cert_dthX0_113 (k := 12) (by decide)))
private theorem cert_b_113_12 : Cert BBx0_113 190 bZ_113_12 eB_113_12 mB_113_12 :=
  cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 1) (by decide))
private theorem cert_db_113_12 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_12) deB_113_12 dmB_113_12 := by
  rw [bZ_113_12, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 1) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_dthX0_113 (k := 1) (by decide)))
private theorem cert_b_113_13 : Cert BBx0_113 190 bZ_113_13 eB_113_13 mB_113_13 :=
  cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 2) (by decide))
private theorem cert_db_113_13 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_13) deB_113_13 dmB_113_13 := by
  rw [bZ_113_13, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 2) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_dthX0_113 (k := 2) (by decide)))
private theorem cert_b_113_14 : Cert BBx0_113 190 bZ_113_14 eB_113_14 mB_113_14 :=
  cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 4) (by decide))
private theorem cert_db_113_14 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_14) deB_113_14 dmB_113_14 := by
  rw [bZ_113_14, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 4) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_dthX0_113 (k := 4) (by decide)))
private theorem cert_b_113_15 : Cert BBx0_113 190 bZ_113_15 eB_113_15 mB_113_15 :=
  cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 5) (by decide))
private theorem cert_db_113_15 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_15) deB_113_15 dmB_113_15 := by
  rw [bZ_113_15, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 5) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_dthX0_113 (k := 5) (by decide)))
private theorem cert_b_113_16 : Cert BBx0_113 190 bZ_113_16 eB_113_16 mB_113_16 :=
  cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 7) (by decide))
private theorem cert_db_113_16 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_16) deB_113_16 dmB_113_16 := by
  rw [bZ_113_16, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 7) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_dthX0_113 (k := 7) (by decide)))
private theorem cert_b_113_17 : Cert BBx0_113 190 bZ_113_17 eB_113_17 mB_113_17 :=
  cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 8) (by decide))
private theorem cert_db_113_17 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_17) deB_113_17 dmB_113_17 := by
  rw [bZ_113_17, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 8) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_dthX0_113 (k := 8) (by decide)))
private theorem cert_b_113_18 : Cert BBx0_113 190 bZ_113_18 eB_113_18 mB_113_18 :=
  cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 10) (by decide))
private theorem cert_db_113_18 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_18) deB_113_18 dmB_113_18 := by
  rw [bZ_113_18, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 10) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_dthX0_113 (k := 10) (by decide)))
private theorem cert_b_113_19 : Cert BBx0_113 190 bZ_113_19 eB_113_19 mB_113_19 :=
  cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 11) (by decide))
private theorem cert_db_113_19 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_19) deB_113_19 dmB_113_19 := by
  rw [bZ_113_19, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 11) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_dthX0_113 (k := 11) (by decide)))
private theorem cert_b_113_20 : Cert BBx0_113 190 bZ_113_20 eB_113_20 mB_113_20 :=
  cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 12) (by decide))
private theorem cert_db_113_20 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_20) deB_113_20 dmB_113_20 := by
  rw [bZ_113_20, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 1) (by decide)) (cert_thX0_113 (k := 12) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 1) (by decide)) (cert_dthX0_113 (k := 12) (by decide)))
private theorem cert_b_113_21 : Cert BBx0_113 190 bZ_113_21 eB_113_21 mB_113_21 :=
  cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 2) (by decide))
private theorem cert_db_113_21 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_21) deB_113_21 dmB_113_21 := by
  rw [bZ_113_21, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 2) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_dthX0_113 (k := 2) (by decide)))
private theorem cert_b_113_22 : Cert BBx0_113 190 bZ_113_22 eB_113_22 mB_113_22 :=
  cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 4) (by decide))
private theorem cert_db_113_22 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_22) deB_113_22 dmB_113_22 := by
  rw [bZ_113_22, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 4) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_dthX0_113 (k := 4) (by decide)))
private theorem cert_b_113_23 : Cert BBx0_113 190 bZ_113_23 eB_113_23 mB_113_23 :=
  cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 5) (by decide))
private theorem cert_db_113_23 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_23) deB_113_23 dmB_113_23 := by
  rw [bZ_113_23, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 5) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_dthX0_113 (k := 5) (by decide)))
private theorem cert_b_113_24 : Cert BBx0_113 190 bZ_113_24 eB_113_24 mB_113_24 :=
  cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 10) (by decide))
private theorem cert_db_113_24 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_24) deB_113_24 dmB_113_24 := by
  rw [bZ_113_24, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 10) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_dthX0_113 (k := 10) (by decide)))
private theorem cert_b_113_25 : Cert BBx0_113 190 bZ_113_25 eB_113_25 mB_113_25 :=
  cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 11) (by decide))
private theorem cert_db_113_25 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_25) deB_113_25 dmB_113_25 := by
  rw [bZ_113_25, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 11) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_dthX0_113 (k := 11) (by decide)))
private theorem cert_b_113_26 : Cert BBx0_113 190 bZ_113_26 eB_113_26 mB_113_26 :=
  cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 12) (by decide))
private theorem cert_db_113_26 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_26) deB_113_26 dmB_113_26 := by
  rw [bZ_113_26, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 2) (by decide)) (cert_thX0_113 (k := 12) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 2) (by decide)) (cert_dthX0_113 (k := 12) (by decide)))
private theorem cert_b_113_27 : Cert BBx0_113 190 bZ_113_27 eB_113_27 mB_113_27 :=
  cert_mul_modP (cert_thX0_113 (k := 4) (by decide)) (cert_thX0_113 (k := 10) (by decide))
private theorem cert_db_113_27 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_27) deB_113_27 dmB_113_27 := by
  rw [bZ_113_27, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 4) (by decide)) (cert_thX0_113 (k := 10) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 4) (by decide)) (cert_dthX0_113 (k := 10) (by decide)))
private theorem cert_b_113_28 : Cert BBx0_113 190 bZ_113_28 eB_113_28 mB_113_28 :=
  cert_mul_modP (cert_thX0_113 (k := 4) (by decide)) (cert_thX0_113 (k := 11) (by decide))
private theorem cert_db_113_28 : Cert BBx0_113 190 (Szpiro.Cartier.theta bZ_113_28) deB_113_28 dmB_113_28 := by
  rw [bZ_113_28, Szpiro.Cartier.theta_mul]
  exact (cert_mul_modP (cert_dthX0_113 (k := 4) (by decide)) (cert_thX0_113 (k := 11) (by decide))).add
    (cert_mul_modP (cert_thX0_113 (k := 4) (by decide)) (cert_dthX0_113 (k := 11) (by decide)))

private theorem cert_cmul_pos {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C c * f) (c * e) (c * m) := by
  simpa only [abs_of_nonneg hc] using h.C_mul c

private theorem cert_cmul_neg {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C (-c) * f) ((-c) * e) (c * m) := by
  simpa only [abs_neg, abs_of_nonneg hc] using h.C_mul (-c)

private theorem cert_S113 :
    Cert BBx0_113 190 (4 * h113 ^ 2 - phi113 ^ 2 * (F113 * inner113)) eS_113 mS_113 := by
  have hF : Cert BBx0_113 190 F113 eF_113 mF_113 :=
    cert_mod_eq ((((((((((((((((((((((((((((((cert_cmul_pos (cert_b_113_0) 69 (Int.natCast_nonneg 69))).add (cert_cmul_pos (cert_b_113_1) 1264131 (Int.natCast_nonneg 1264131))).add (cert_cmul_pos (cert_b_113_2) 69055 (Int.natCast_nonneg 69055))).add (cert_cmul_pos (cert_b_113_3) 116250 (Int.natCast_nonneg 116250))).add (cert_cmul_pos (cert_b_113_4) 211254 (Int.natCast_nonneg 211254))).add (cert_cmul_pos (cert_b_113_5) 134397 (Int.natCast_nonneg 134397))).add (cert_cmul_pos (cert_b_113_6) 194899 (Int.natCast_nonneg 194899))).add (cert_cmul_neg (cert_b_113_7) 109563 (Int.natCast_nonneg 109563))).add (cert_cmul_neg (cert_b_113_8) 76357 (Int.natCast_nonneg 76357))).add (cert_cmul_pos (cert_b_113_9) 103967 (Int.natCast_nonneg 103967))).add (cert_cmul_neg (cert_b_113_10) 42278 (Int.natCast_nonneg 42278))).add (cert_cmul_neg (cert_b_113_11) 67797 (Int.natCast_nonneg 67797))).add (cert_cmul_pos (cert_b_113_12) 214980 (Int.natCast_nonneg 214980))).add (cert_cmul_pos (cert_b_113_13) 74325 (Int.natCast_nonneg 74325))).add (cert_cmul_neg (cert_b_113_14) 203459 (Int.natCast_nonneg 203459))).add (cert_cmul_neg (cert_b_113_15) 243331 (Int.natCast_nonneg 243331))).add (cert_cmul_pos (cert_b_113_16) 11923 (Int.natCast_nonneg 11923))).add (cert_cmul_neg (cert_b_113_17) 263641 (Int.natCast_nonneg 263641))).add (cert_cmul_neg (cert_b_113_18) 172747 (Int.natCast_nonneg 172747))).add (cert_cmul_neg (cert_b_113_19) 79028 (Int.natCast_nonneg 79028))).add (cert_cmul_pos (cert_b_113_20) 193380 (Int.natCast_nonneg 193380))).add (cert_cmul_neg (cert_b_113_21) 456874 (Int.natCast_nonneg 456874))).add (cert_cmul_neg (cert_b_113_22) 591844 (Int.natCast_nonneg 591844))).add (cert_cmul_neg (cert_b_113_23) 519732 (Int.natCast_nonneg 519732))).add (cert_cmul_neg (cert_b_113_24) 16485 (Int.natCast_nonneg 16485))).add (cert_cmul_neg (cert_b_113_25) 83369 (Int.natCast_nonneg 83369))).add (cert_cmul_pos (cert_b_113_26) 228121 (Int.natCast_nonneg 228121))).add (cert_cmul_pos (cert_b_113_27) 213353 (Int.natCast_nonneg 213353))).add (cert_cmul_neg (cert_b_113_28) 103599 (Int.natCast_nonneg 103599)))
  have hG : Cert BBx0_113 190 G113 eG_113 mG_113 :=
    cert_mod_eq ((((((((((((((((((((((((((((((cert_cmul_neg (cert_b_113_0) 254 (Int.natCast_nonneg 254))).add (cert_cmul_neg (cert_b_113_1) 2477186 (Int.natCast_nonneg 2477186))).add (cert_cmul_neg (cert_b_113_2) 91545 (Int.natCast_nonneg 91545))).add (cert_cmul_neg (cert_b_113_3) 231129 (Int.natCast_nonneg 231129))).add (cert_cmul_neg (cert_b_113_4) 36576 (Int.natCast_nonneg 36576))).add (cert_cmul_pos (cert_b_113_5) 21754 (Int.natCast_nonneg 21754))).add (cert_cmul_neg (cert_b_113_6) 6631 (Int.natCast_nonneg 6631))).add (cert_cmul_pos (cert_b_113_7) 89712 (Int.natCast_nonneg 89712))).add (cert_cmul_pos (cert_b_113_8) 112594 (Int.natCast_nonneg 112594))).add (cert_cmul_pos (cert_b_113_9) 193317 (Int.natCast_nonneg 193317))).add (cert_cmul_neg (cert_b_113_10) 244633 (Int.natCast_nonneg 244633))).add (cert_cmul_pos (cert_b_113_11) 16082 (Int.natCast_nonneg 16082))).add (cert_cmul_neg (cert_b_113_12) 414130 (Int.natCast_nonneg 414130))).add (cert_cmul_neg (cert_b_113_13) 209537 (Int.natCast_nonneg 209537))).add (cert_cmul_pos (cert_b_113_14) 285228 (Int.natCast_nonneg 285228))).add (cert_cmul_pos (cert_b_113_15) 462896 (Int.natCast_nonneg 462896))).add (cert_cmul_neg (cert_b_113_16) 192382 (Int.natCast_nonneg 192382))).add (cert_cmul_pos (cert_b_113_17) 264360 (Int.natCast_nonneg 264360))).add (cert_cmul_pos (cert_b_113_18) 176338 (Int.natCast_nonneg 176338))).add (cert_cmul_pos (cert_b_113_19) 39168 (Int.natCast_nonneg 39168))).add (cert_cmul_pos (cert_b_113_20) 38744 (Int.natCast_nonneg 38744))).add (cert_cmul_pos (cert_b_113_21) 293110 (Int.natCast_nonneg 293110))).add (cert_cmul_pos (cert_b_113_22) 375173 (Int.natCast_nonneg 375173))).add (cert_cmul_pos (cert_b_113_23) 318395 (Int.natCast_nonneg 318395))).add (cert_cmul_pos (cert_b_113_24) 70764 (Int.natCast_nonneg 70764))).add (cert_cmul_pos (cert_b_113_25) 403565 (Int.natCast_nonneg 403565))).add (cert_cmul_pos (cert_b_113_26) 267550 (Int.natCast_nonneg 267550))).add (cert_cmul_pos (cert_b_113_27) 315763 (Int.natCast_nonneg 315763))).add (cert_cmul_pos (cert_b_113_28) 255250 (Int.natCast_nonneg 255250)))
  have hDF : Cert BBx0_113 190 (Szpiro.Cartier.theta F113) deF_113 dmF_113 := by
    rw [F113]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq ((((((((((((((((((((((((((((((cert_cmul_pos (cert_db_113_0) 69 (Int.natCast_nonneg 69))).add (cert_cmul_pos (cert_db_113_1) 1264131 (Int.natCast_nonneg 1264131))).add (cert_cmul_pos (cert_db_113_2) 69055 (Int.natCast_nonneg 69055))).add (cert_cmul_pos (cert_db_113_3) 116250 (Int.natCast_nonneg 116250))).add (cert_cmul_pos (cert_db_113_4) 211254 (Int.natCast_nonneg 211254))).add (cert_cmul_pos (cert_db_113_5) 134397 (Int.natCast_nonneg 134397))).add (cert_cmul_pos (cert_db_113_6) 194899 (Int.natCast_nonneg 194899))).add (cert_cmul_neg (cert_db_113_7) 109563 (Int.natCast_nonneg 109563))).add (cert_cmul_neg (cert_db_113_8) 76357 (Int.natCast_nonneg 76357))).add (cert_cmul_pos (cert_db_113_9) 103967 (Int.natCast_nonneg 103967))).add (cert_cmul_neg (cert_db_113_10) 42278 (Int.natCast_nonneg 42278))).add (cert_cmul_neg (cert_db_113_11) 67797 (Int.natCast_nonneg 67797))).add (cert_cmul_pos (cert_db_113_12) 214980 (Int.natCast_nonneg 214980))).add (cert_cmul_pos (cert_db_113_13) 74325 (Int.natCast_nonneg 74325))).add (cert_cmul_neg (cert_db_113_14) 203459 (Int.natCast_nonneg 203459))).add (cert_cmul_neg (cert_db_113_15) 243331 (Int.natCast_nonneg 243331))).add (cert_cmul_pos (cert_db_113_16) 11923 (Int.natCast_nonneg 11923))).add (cert_cmul_neg (cert_db_113_17) 263641 (Int.natCast_nonneg 263641))).add (cert_cmul_neg (cert_db_113_18) 172747 (Int.natCast_nonneg 172747))).add (cert_cmul_neg (cert_db_113_19) 79028 (Int.natCast_nonneg 79028))).add (cert_cmul_pos (cert_db_113_20) 193380 (Int.natCast_nonneg 193380))).add (cert_cmul_neg (cert_db_113_21) 456874 (Int.natCast_nonneg 456874))).add (cert_cmul_neg (cert_db_113_22) 591844 (Int.natCast_nonneg 591844))).add (cert_cmul_neg (cert_db_113_23) 519732 (Int.natCast_nonneg 519732))).add (cert_cmul_neg (cert_db_113_24) 16485 (Int.natCast_nonneg 16485))).add (cert_cmul_neg (cert_db_113_25) 83369 (Int.natCast_nonneg 83369))).add (cert_cmul_pos (cert_db_113_26) 228121 (Int.natCast_nonneg 228121))).add (cert_cmul_pos (cert_db_113_27) 213353 (Int.natCast_nonneg 213353))).add (cert_cmul_neg (cert_db_113_28) 103599 (Int.natCast_nonneg 103599)))
  have hDG : Cert BBx0_113 190 (Szpiro.Cartier.theta G113) deG_113 dmG_113 := by
    rw [G113]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq ((((((((((((((((((((((((((((((cert_cmul_neg (cert_db_113_0) 254 (Int.natCast_nonneg 254))).add (cert_cmul_neg (cert_db_113_1) 2477186 (Int.natCast_nonneg 2477186))).add (cert_cmul_neg (cert_db_113_2) 91545 (Int.natCast_nonneg 91545))).add (cert_cmul_neg (cert_db_113_3) 231129 (Int.natCast_nonneg 231129))).add (cert_cmul_neg (cert_db_113_4) 36576 (Int.natCast_nonneg 36576))).add (cert_cmul_pos (cert_db_113_5) 21754 (Int.natCast_nonneg 21754))).add (cert_cmul_neg (cert_db_113_6) 6631 (Int.natCast_nonneg 6631))).add (cert_cmul_pos (cert_db_113_7) 89712 (Int.natCast_nonneg 89712))).add (cert_cmul_pos (cert_db_113_8) 112594 (Int.natCast_nonneg 112594))).add (cert_cmul_pos (cert_db_113_9) 193317 (Int.natCast_nonneg 193317))).add (cert_cmul_neg (cert_db_113_10) 244633 (Int.natCast_nonneg 244633))).add (cert_cmul_pos (cert_db_113_11) 16082 (Int.natCast_nonneg 16082))).add (cert_cmul_neg (cert_db_113_12) 414130 (Int.natCast_nonneg 414130))).add (cert_cmul_neg (cert_db_113_13) 209537 (Int.natCast_nonneg 209537))).add (cert_cmul_pos (cert_db_113_14) 285228 (Int.natCast_nonneg 285228))).add (cert_cmul_pos (cert_db_113_15) 462896 (Int.natCast_nonneg 462896))).add (cert_cmul_neg (cert_db_113_16) 192382 (Int.natCast_nonneg 192382))).add (cert_cmul_pos (cert_db_113_17) 264360 (Int.natCast_nonneg 264360))).add (cert_cmul_pos (cert_db_113_18) 176338 (Int.natCast_nonneg 176338))).add (cert_cmul_pos (cert_db_113_19) 39168 (Int.natCast_nonneg 39168))).add (cert_cmul_pos (cert_db_113_20) 38744 (Int.natCast_nonneg 38744))).add (cert_cmul_pos (cert_db_113_21) 293110 (Int.natCast_nonneg 293110))).add (cert_cmul_pos (cert_db_113_22) 375173 (Int.natCast_nonneg 375173))).add (cert_cmul_pos (cert_db_113_23) 318395 (Int.natCast_nonneg 318395))).add (cert_cmul_pos (cert_db_113_24) 70764 (Int.natCast_nonneg 70764))).add (cert_cmul_pos (cert_db_113_25) 403565 (Int.natCast_nonneg 403565))).add (cert_cmul_pos (cert_db_113_26) 267550 (Int.natCast_nonneg 267550))).add (cert_cmul_pos (cert_db_113_27) 315763 (Int.natCast_nonneg 315763))).add (cert_cmul_pos (cert_db_113_28) 255250 (Int.natCast_nonneg 255250)))
  have hH : Cert BBx0_113 190 h113 eH_113 mH_113 :=
    cert_mod_eq ((cert_mul_modP hF hDG).sub (cert_mul_modP hG hDF))
  have hP : Cert BBx0_113 190 phi113 ePhi_113 mPhi_113 :=
    cert_mod_eq (((((((((((cert_cmul_neg (cert_thX0_113 (k := 0) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_113 (k := 1) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_113 (k := 2) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_113 (k := 3) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_113 (k := 4) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_113 (k := 5) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_113 (k := 6) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_113 (k := 7) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_113 (k := 8) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_113 (k := 9) (by decide)) 1 (Int.natCast_nonneg 1)))
  have hG2 : Cert BBx0_113 190 (G113 * G113) eG2_113 mG2_113 := cert_mul_modP hG hG
  have hF2 : Cert BBx0_113 190 (F113 * F113) eF2_113 mF2_113 := cert_mul_modP hF hF
  have h1 := (cert_cmul_pos (cert_mul_modP hG2 hG) 4 (Int.natCast_nonneg 4))
  have h2 := (cert_cmul_neg (cert_mul_modP hG2 hF) 7 (Int.natCast_nonneg 7))
  have h3 := (cert_cmul_pos (cert_mul_modP hG hF2) 16 (Int.natCast_nonneg 16))
  have h4 := (cert_cmul_neg (cert_mul_modP hF2 hF) 28 (Int.natCast_nonneg 28))
  have hI : Cert BBx0_113 190 inner113 eI_113 mI_113 := by
    have h := cert_mod_eq (((h1.add h2).add h3).add h4)
    have heq : C 4 * (G113 * G113 * G113) + C (-7) * (G113 * G113 * F113) +
        C 16 * (G113 * (F113 * F113)) + C (-28) * (F113 * F113 * F113) = inner113 := by
      rw [inner113]; simp only [map_ofNat]; ring
    rwa [heq] at h
  have hS : C 4 * (h113 * h113) - (phi113 * phi113) * (F113 * inner113) =
      4 * h113 ^ 2 - phi113 ^ 2 * (F113 * inner113) := by simp only [map_ofNat]; ring
  rw [← hS]
  exact ((cert_cmul_pos (cert_mul_modP hH hH) 4 (Int.natCast_nonneg 4))).sub (cert_mul_modP (cert_mul_modP hP hP) (cert_mul_modP hF hI))

theorem coeffs113 : ∀ n ≤ 190,
    coeff n (4 * h113 ^ 2) = coeff n (phi113 ^ 2 * (F113 * inner113)) := by
  intro n hn
  have h := cert_S113.coeff_eq_zero eS_113_mod mS_113_lt n hn
  rw [map_sub, sub_eq_zero] at h
  exact h

/-! ## Modular forms on `Γ₀(113)` and Sturm's bound -/

noncomputable section Forms

def bMF_113_0 : ModularForm (Γ 113) 4 := e4Form 113
def bMF_113_1 : ModularForm (Γ 113) 4 := e4NForm 113
def bMF_113_2 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_0.thetaForm)
def bMF_113_3 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_1.thetaForm)
def bMF_113_4 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_2.thetaForm)
def bMF_113_5 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_4.thetaForm)
def bMF_113_6 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_5.thetaForm)
def bMF_113_7 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_7.thetaForm)
def bMF_113_8 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_8.thetaForm)
def bMF_113_9 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_10.thetaForm)
def bMF_113_10 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_11.thetaForm)
def bMF_113_11 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_0.thetaForm.mul g113_12.thetaForm)
def bMF_113_12 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_1.thetaForm)
def bMF_113_13 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_2.thetaForm)
def bMF_113_14 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_4.thetaForm)
def bMF_113_15 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_5.thetaForm)
def bMF_113_16 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_7.thetaForm)
def bMF_113_17 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_8.thetaForm)
def bMF_113_18 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_10.thetaForm)
def bMF_113_19 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_11.thetaForm)
def bMF_113_20 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_1.thetaForm.mul g113_12.thetaForm)
def bMF_113_21 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_2.thetaForm)
def bMF_113_22 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_4.thetaForm)
def bMF_113_23 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_5.thetaForm)
def bMF_113_24 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_10.thetaForm)
def bMF_113_25 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_11.thetaForm)
def bMF_113_26 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_2.thetaForm.mul g113_12.thetaForm)
def bMF_113_27 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_4.thetaForm.mul g113_10.thetaForm)
def bMF_113_28 : ModularForm (Γ 113) 4 := ModularForm.mcast (by norm_num) (g113_4.thetaForm.mul g113_11.thetaForm)

theorem map_bZ_113_0 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_0 = qExpansion 1 bMF_113_0 := map_e4Z 113
theorem map_bZ_113_1 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_1 = qExpansion 1 bMF_113_1 := map_e4NZ 113
theorem map_bZ_113_2 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_2 = qExpansion 1 bMF_113_2 := by
  simp only [bZ_113_2, map_mul, map_thetaZ, bMF_113_2, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_3 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_3 = qExpansion 1 bMF_113_3 := by
  simp only [bZ_113_3, map_mul, map_thetaZ, bMF_113_3, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_4 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_4 = qExpansion 1 bMF_113_4 := by
  simp only [bZ_113_4, map_mul, map_thetaZ, bMF_113_4, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_5 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_5 = qExpansion 1 bMF_113_5 := by
  simp only [bZ_113_5, map_mul, map_thetaZ, bMF_113_5, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_6 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_6 = qExpansion 1 bMF_113_6 := by
  simp only [bZ_113_6, map_mul, map_thetaZ, bMF_113_6, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_7 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_7 = qExpansion 1 bMF_113_7 := by
  simp only [bZ_113_7, map_mul, map_thetaZ, bMF_113_7, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_8 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_8 = qExpansion 1 bMF_113_8 := by
  simp only [bZ_113_8, map_mul, map_thetaZ, bMF_113_8, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_9 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_9 = qExpansion 1 bMF_113_9 := by
  simp only [bZ_113_9, map_mul, map_thetaZ, bMF_113_9, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_10 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_10 = qExpansion 1 bMF_113_10 := by
  simp only [bZ_113_10, map_mul, map_thetaZ, bMF_113_10, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_11 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_11 = qExpansion 1 bMF_113_11 := by
  simp only [bZ_113_11, map_mul, map_thetaZ, bMF_113_11, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_12 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_12 = qExpansion 1 bMF_113_12 := by
  simp only [bZ_113_12, map_mul, map_thetaZ, bMF_113_12, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_13 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_13 = qExpansion 1 bMF_113_13 := by
  simp only [bZ_113_13, map_mul, map_thetaZ, bMF_113_13, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_14 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_14 = qExpansion 1 bMF_113_14 := by
  simp only [bZ_113_14, map_mul, map_thetaZ, bMF_113_14, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_15 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_15 = qExpansion 1 bMF_113_15 := by
  simp only [bZ_113_15, map_mul, map_thetaZ, bMF_113_15, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_16 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_16 = qExpansion 1 bMF_113_16 := by
  simp only [bZ_113_16, map_mul, map_thetaZ, bMF_113_16, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_17 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_17 = qExpansion 1 bMF_113_17 := by
  simp only [bZ_113_17, map_mul, map_thetaZ, bMF_113_17, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_18 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_18 = qExpansion 1 bMF_113_18 := by
  simp only [bZ_113_18, map_mul, map_thetaZ, bMF_113_18, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_19 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_19 = qExpansion 1 bMF_113_19 := by
  simp only [bZ_113_19, map_mul, map_thetaZ, bMF_113_19, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_20 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_20 = qExpansion 1 bMF_113_20 := by
  simp only [bZ_113_20, map_mul, map_thetaZ, bMF_113_20, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_21 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_21 = qExpansion 1 bMF_113_21 := by
  simp only [bZ_113_21, map_mul, map_thetaZ, bMF_113_21, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_22 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_22 = qExpansion 1 bMF_113_22 := by
  simp only [bZ_113_22, map_mul, map_thetaZ, bMF_113_22, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_23 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_23 = qExpansion 1 bMF_113_23 := by
  simp only [bZ_113_23, map_mul, map_thetaZ, bMF_113_23, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_24 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_24 = qExpansion 1 bMF_113_24 := by
  simp only [bZ_113_24, map_mul, map_thetaZ, bMF_113_24, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_25 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_25 = qExpansion 1 bMF_113_25 := by
  simp only [bZ_113_25, map_mul, map_thetaZ, bMF_113_25, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_26 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_26 = qExpansion 1 bMF_113_26 := by
  simp only [bZ_113_26, map_mul, map_thetaZ, bMF_113_26, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_27 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_27 = qExpansion 1 bMF_113_27 := by
  simp only [bZ_113_27, map_mul, map_thetaZ, bMF_113_27, ModularForm.qExpansion_mcast, qExpansion_mul']
theorem map_bZ_113_28 : PowerSeries.map (Int.castRingHom ℂ) bZ_113_28 = qExpansion 1 bMF_113_28 := by
  simp only [bZ_113_28, map_mul, map_thetaZ, bMF_113_28, ModularForm.qExpansion_mcast, qExpansion_mul']

def F113MF : ModularForm (Γ 113) 4 := (((((((((((((((((((((((((((((69 : ℂ) • bMF_113_0) + (1264131 : ℂ) • bMF_113_1) + (69055 : ℂ) • bMF_113_2) + (116250 : ℂ) • bMF_113_3) + (211254 : ℂ) • bMF_113_4) + (134397 : ℂ) • bMF_113_5) + (194899 : ℂ) • bMF_113_6) + ((-109563) : ℂ) • bMF_113_7) + ((-76357) : ℂ) • bMF_113_8) + (103967 : ℂ) • bMF_113_9) + ((-42278) : ℂ) • bMF_113_10) + ((-67797) : ℂ) • bMF_113_11) + (214980 : ℂ) • bMF_113_12) + (74325 : ℂ) • bMF_113_13) + ((-203459) : ℂ) • bMF_113_14) + ((-243331) : ℂ) • bMF_113_15) + (11923 : ℂ) • bMF_113_16) + ((-263641) : ℂ) • bMF_113_17) + ((-172747) : ℂ) • bMF_113_18) + ((-79028) : ℂ) • bMF_113_19) + (193380 : ℂ) • bMF_113_20) + ((-456874) : ℂ) • bMF_113_21) + ((-591844) : ℂ) • bMF_113_22) + ((-519732) : ℂ) • bMF_113_23) + ((-16485) : ℂ) • bMF_113_24) + ((-83369) : ℂ) • bMF_113_25) + (228121 : ℂ) • bMF_113_26) + (213353 : ℂ) • bMF_113_27) + ((-103599) : ℂ) • bMF_113_28
def G113MF : ModularForm (Γ 113) 4 := ((((((((((((((((((((((((((((((-254) : ℂ) • bMF_113_0) + ((-2477186) : ℂ) • bMF_113_1) + ((-91545) : ℂ) • bMF_113_2) + ((-231129) : ℂ) • bMF_113_3) + ((-36576) : ℂ) • bMF_113_4) + (21754 : ℂ) • bMF_113_5) + ((-6631) : ℂ) • bMF_113_6) + (89712 : ℂ) • bMF_113_7) + (112594 : ℂ) • bMF_113_8) + (193317 : ℂ) • bMF_113_9) + ((-244633) : ℂ) • bMF_113_10) + (16082 : ℂ) • bMF_113_11) + ((-414130) : ℂ) • bMF_113_12) + ((-209537) : ℂ) • bMF_113_13) + (285228 : ℂ) • bMF_113_14) + (462896 : ℂ) • bMF_113_15) + ((-192382) : ℂ) • bMF_113_16) + (264360 : ℂ) • bMF_113_17) + (176338 : ℂ) • bMF_113_18) + (39168 : ℂ) • bMF_113_19) + (38744 : ℂ) • bMF_113_20) + (293110 : ℂ) • bMF_113_21) + (375173 : ℂ) • bMF_113_22) + (318395 : ℂ) • bMF_113_23) + (70764 : ℂ) • bMF_113_24) + (403565 : ℂ) • bMF_113_25) + (267550 : ℂ) • bMF_113_26) + (315763 : ℂ) • bMF_113_27) + (255250 : ℂ) • bMF_113_28
def phi113MF : ModularForm (Γ 113) 2 := (((((((((((-1) : ℂ) • g113_0.thetaForm) + (1 : ℂ) • g113_1.thetaForm) + (1 : ℂ) • g113_2.thetaForm) + (1 : ℂ) • g113_3.thetaForm) + ((-1) : ℂ) • g113_4.thetaForm) + ((-1) : ℂ) • g113_5.thetaForm) + ((-1) : ℂ) • g113_6.thetaForm) + ((-1) : ℂ) • g113_7.thetaForm) + (1 : ℂ) • g113_8.thetaForm) + (1 : ℂ) • g113_9.thetaForm

theorem coe_phi113MF (τ : ℍ) : phi113MF τ = 2 * cusp113 τ := by
  change (((-1) : ℂ) * g113_0.thetaForm τ + (1 : ℂ) * g113_1.thetaForm τ + (1 : ℂ) * g113_2.thetaForm τ + (1 : ℂ) * g113_3.thetaForm τ + ((-1) : ℂ) * g113_4.thetaForm τ + ((-1) : ℂ) * g113_5.thetaForm τ + ((-1) : ℂ) * g113_6.thetaForm τ + ((-1) : ℂ) * g113_7.thetaForm τ + (1 : ℂ) * g113_8.thetaForm τ + (1 : ℂ) * g113_9.thetaForm τ) =
    2 * (((-1) : ℂ) * ((1 / 2 : ℂ) * (g113_0.thetaForm τ - g113_9.thetaForm τ)) + ((1 / 2 : ℂ) * (g113_1.thetaForm τ - g113_9.thetaForm τ)) + ((1 / 2 : ℂ) * (g113_2.thetaForm τ - g113_9.thetaForm τ)) + ((1 / 2 : ℂ) * (g113_3.thetaForm τ - g113_9.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g113_4.thetaForm τ - g113_9.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g113_5.thetaForm τ - g113_9.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g113_6.thetaForm τ - g113_9.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g113_7.thetaForm τ - g113_9.thetaForm τ)) + ((1 / 2 : ℂ) * (g113_8.thetaForm τ - g113_9.thetaForm τ)))
  ring

theorem map_F113 : PowerSeries.map (Int.castRingHom ℂ) F113 = qExpansion 1 F113MF := by
  rw [F113, qExpansion_eq_qExpansionAt F113MF, F113MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_113_0, map_bZ_113_1, map_bZ_113_2, map_bZ_113_3, map_bZ_113_4, map_bZ_113_5, map_bZ_113_6, map_bZ_113_7, map_bZ_113_8, map_bZ_113_9, map_bZ_113_10, map_bZ_113_11, map_bZ_113_12, map_bZ_113_13, map_bZ_113_14, map_bZ_113_15, map_bZ_113_16, map_bZ_113_17, map_bZ_113_18, map_bZ_113_19, map_bZ_113_20, map_bZ_113_21, map_bZ_113_22, map_bZ_113_23, map_bZ_113_24, map_bZ_113_25, map_bZ_113_26, map_bZ_113_27, map_bZ_113_28]
  simp

theorem map_G113 : PowerSeries.map (Int.castRingHom ℂ) G113 = qExpansion 1 G113MF := by
  rw [G113, qExpansion_eq_qExpansionAt G113MF, G113MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_113_0, map_bZ_113_1, map_bZ_113_2, map_bZ_113_3, map_bZ_113_4, map_bZ_113_5, map_bZ_113_6, map_bZ_113_7, map_bZ_113_8, map_bZ_113_9, map_bZ_113_10, map_bZ_113_11, map_bZ_113_12, map_bZ_113_13, map_bZ_113_14, map_bZ_113_15, map_bZ_113_16, map_bZ_113_17, map_bZ_113_18, map_bZ_113_19, map_bZ_113_20, map_bZ_113_21, map_bZ_113_22, map_bZ_113_23, map_bZ_113_24, map_bZ_113_25, map_bZ_113_26, map_bZ_113_27, map_bZ_113_28]
  simp

theorem map_phi113 : PowerSeries.map (Int.castRingHom ℂ) phi113 = qExpansion 1 phi113MF := by
  rw [phi113, qExpansion_eq_qExpansionAt phi113MF, phi113MF]
  simp only [map_add, map_mul, map_C, map_smul, map_thetaZ, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

def h113MF : ModularForm (Γ 113) 10 :=
  ModularForm.mcast (by norm_num) (F113MF.mul (Derivative.serreDerivativeMF 4 G113MF Γ_le)) -
    ModularForm.mcast (by norm_num) (G113MF.mul (Derivative.serreDerivativeMF 4 F113MF Γ_le))

open Derivative in
theorem coe_h113MF : ⇑h113MF = ⇑F113MF * D ⇑G113MF - ⇑G113MF * D ⇑F113MF := by
  funext τ
  simp only [h113MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change F113MF τ * serreDerivative 4 G113MF τ - G113MF τ * serreDerivative 4 F113MF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_h113MF : qExpansion 1 h113MF =
    qExpansion 1 F113MF * TauTrack.theta (qExpansion 1 G113MF) -
      qExpansion 1 G113MF * TauTrack.theta (qExpansion 1 F113MF) := by
  have hf := isQNice F113MF
  have hg := isQNice G113MF
  rw [coe_h113MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_h113 : PowerSeries.map (Int.castRingHom ℂ) h113 = qExpansion 1 h113MF := by
  rw [h113, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F113, map_G113, qExpansion_h113MF, cartier_theta_eq, cartier_theta_eq]

def i113MF : ModularForm (Γ 113) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (G113MF.mul (G113MF.mul G113MF)) +
    ((-7) : ℂ) • ModularForm.mcast (by norm_num) ((G113MF.mul G113MF).mul F113MF) +
    (16 : ℂ) • ModularForm.mcast (by norm_num) (G113MF.mul (F113MF.mul F113MF)) +
    ((-28) : ℂ) • ModularForm.mcast (by norm_num) (F113MF.mul (F113MF.mul F113MF))

def lhs20_113 : ModularForm (Γ 113) 20 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (h113MF.mul h113MF)

def rhs20_113 : ModularForm (Γ 113) 20 :=
  ModularForm.mcast (by norm_num) ((phi113MF.mul phi113MF).mul (F113MF.mul i113MF))

theorem qExpansion_lhs20_113 :
    qExpansion 1 lhs20_113 = PowerSeries.map (Int.castRingHom ℂ) (4 * h113 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20_113, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_h113, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_i113MF :
    qExpansion 1 i113MF = PowerSeries.map (Int.castRingHom ℂ) inner113 := by
  rw [qExpansion_eq_qExpansionAt, i113MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]
  simp only [inner113, map_mul, map_add, map_pow, map_neg, map_ofNat, map_F113, map_G113]
  ring

theorem qExpansion_rhs20_113 :
    qExpansion 1 rhs20_113 = PowerSeries.map (Int.castRingHom ℂ) (phi113 ^ 2 * (F113 * inner113)) := by
  rw [rhs20_113, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',
    qExpansion_mul', qExpansion_i113MF, map_mul, map_mul, map_pow, map_phi113, map_F113]
  ring

/-- **The weight-20 Weierstrass identity in `M_20(Γ₀(113))`** (Sturm bound 190). -/
theorem sturm20_113 : lhs20_113 = rhs20_113 := by
  have hw : (Γ 113).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 113
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_113] at hi
  have hiM : i ≤ 190 := by simpa using hi
  rw [hw, qExpansion_lhs20_113, qExpansion_rhs20_113, coeff_map, coeff_map, coeffs113 i hiM]

/-- **The weight-20 Weierstrass identity in `ℤ⟦q⟧`.** -/
theorem rel113 :
    4 * (F113 * Szpiro.Cartier.theta G113 - G113 * Szpiro.Cartier.theta F113) ^ 2 =
      phi113 ^ 2 * (F113 * (4 * G113 ^ 3 + C (-7) * G113 ^ 2 * F113 +
        C 16 * G113 * F113 ^ 2 + C (-28) * F113 ^ 3)) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  change PowerSeries.map (Int.castRingHom ℂ) (4 * h113 ^ 2) =
    PowerSeries.map (Int.castRingHom ℂ) (phi113 ^ 2 * (F113 * inner113))
  rw [← qExpansion_lhs20_113, ← qExpansion_rhs20_113, sturm20_113]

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

private theorem coeff_bZ_113_0_0 : coeff 0 bZ_113_0 = 1 := by
  rw [bZ_113_0, agreeZ_e4_113 0 (by norm_num)]; decide
private theorem coeff_bZ_113_0_1 : coeff 1 bZ_113_0 = 240 := by
  rw [bZ_113_0, agreeZ_e4_113 1 (by norm_num)]; decide
private theorem coeff_bZ_113_0_2 : coeff 2 bZ_113_0 = 2160 := by
  rw [bZ_113_0, agreeZ_e4_113 2 (by norm_num)]; decide
private theorem coeff_bZ_113_1_0 : coeff 0 bZ_113_1 = 1 := by
  rw [bZ_113_1, agreeZ_e4N_113 0 (by norm_num)]; decide
private theorem coeff_bZ_113_1_1 : coeff 1 bZ_113_1 = 0 := by
  rw [bZ_113_1, agreeZ_e4N_113 1 (by norm_num)]; decide
private theorem coeff_bZ_113_1_2 : coeff 2 bZ_113_1 = 0 := by
  rw [bZ_113_1, agreeZ_e4N_113 2 (by norm_num)]; decide
private theorem coeff_bZ_113_2_0 : coeff 0 bZ_113_2 = 1 := by
  rw [bZ_113_2, coeff_mul_zero, agree113_0 0 (by norm_num)]; decide
private theorem coeff_bZ_113_2_1 : coeff 1 bZ_113_2 = 0 := by
  rw [bZ_113_2, coeff_mul_one, agree113_0 0 (by norm_num), agree113_0 1 (by norm_num)]; decide
private theorem coeff_bZ_113_2_2 : coeff 2 bZ_113_2 = 12 := by
  rw [bZ_113_2, coeff_mul_two, agree113_0 0 (by norm_num), agree113_0 1 (by norm_num), agree113_0 2 (by norm_num)]; decide
private theorem coeff_bZ_113_3_0 : coeff 0 bZ_113_3 = 1 := by
  rw [bZ_113_3, coeff_mul_zero, agree113_0 0 (by norm_num), agree113_1 0 (by norm_num)]; decide
private theorem coeff_bZ_113_3_1 : coeff 1 bZ_113_3 = 2 := by
  rw [bZ_113_3, coeff_mul_one, agree113_0 0 (by norm_num), agree113_1 0 (by norm_num), agree113_0 1 (by norm_num), agree113_1 1 (by norm_num)]; decide
private theorem coeff_bZ_113_3_2 : coeff 2 bZ_113_3 = 6 := by
  rw [bZ_113_3, coeff_mul_two, agree113_0 0 (by norm_num), agree113_1 0 (by norm_num), agree113_0 1 (by norm_num), agree113_1 1 (by norm_num), agree113_0 2 (by norm_num), agree113_1 2 (by norm_num)]; decide
private theorem coeff_bZ_113_4_0 : coeff 0 bZ_113_4 = 1 := by
  rw [bZ_113_4, coeff_mul_zero, agree113_0 0 (by norm_num), agree113_2 0 (by norm_num)]; decide
private theorem coeff_bZ_113_4_1 : coeff 1 bZ_113_4 = 0 := by
  rw [bZ_113_4, coeff_mul_one, agree113_0 0 (by norm_num), agree113_2 0 (by norm_num), agree113_0 1 (by norm_num), agree113_2 1 (by norm_num)]; decide
private theorem coeff_bZ_113_4_2 : coeff 2 bZ_113_4 = 8 := by
  rw [bZ_113_4, coeff_mul_two, agree113_0 0 (by norm_num), agree113_2 0 (by norm_num), agree113_0 1 (by norm_num), agree113_2 1 (by norm_num), agree113_0 2 (by norm_num), agree113_2 2 (by norm_num)]; decide
private theorem coeff_bZ_113_5_0 : coeff 0 bZ_113_5 = 1 := by
  rw [bZ_113_5, coeff_mul_zero, agree113_0 0 (by norm_num), agree113_4 0 (by norm_num)]; decide
private theorem coeff_bZ_113_5_1 : coeff 1 bZ_113_5 = 0 := by
  rw [bZ_113_5, coeff_mul_one, agree113_0 0 (by norm_num), agree113_4 0 (by norm_num), agree113_0 1 (by norm_num), agree113_4 1 (by norm_num)]; decide
private theorem coeff_bZ_113_5_2 : coeff 2 bZ_113_5 = 6 := by
  rw [bZ_113_5, coeff_mul_two, agree113_0 0 (by norm_num), agree113_4 0 (by norm_num), agree113_0 1 (by norm_num), agree113_4 1 (by norm_num), agree113_0 2 (by norm_num), agree113_4 2 (by norm_num)]; decide
private theorem coeff_bZ_113_6_0 : coeff 0 bZ_113_6 = 1 := by
  rw [bZ_113_6, coeff_mul_zero, agree113_0 0 (by norm_num), agree113_5 0 (by norm_num)]; decide
private theorem coeff_bZ_113_6_1 : coeff 1 bZ_113_6 = 0 := by
  rw [bZ_113_6, coeff_mul_one, agree113_0 0 (by norm_num), agree113_5 0 (by norm_num), agree113_0 1 (by norm_num), agree113_5 1 (by norm_num)]; decide
private theorem coeff_bZ_113_6_2 : coeff 2 bZ_113_6 = 6 := by
  rw [bZ_113_6, coeff_mul_two, agree113_0 0 (by norm_num), agree113_5 0 (by norm_num), agree113_0 1 (by norm_num), agree113_5 1 (by norm_num), agree113_0 2 (by norm_num), agree113_5 2 (by norm_num)]; decide
private theorem coeff_bZ_113_7_0 : coeff 0 bZ_113_7 = 1 := by
  rw [bZ_113_7, coeff_mul_zero, agree113_0 0 (by norm_num), agree113_7 0 (by norm_num)]; decide
private theorem coeff_bZ_113_7_1 : coeff 1 bZ_113_7 = 0 := by
  rw [bZ_113_7, coeff_mul_one, agree113_0 0 (by norm_num), agree113_7 0 (by norm_num), agree113_0 1 (by norm_num), agree113_7 1 (by norm_num)]; decide
private theorem coeff_bZ_113_7_2 : coeff 2 bZ_113_7 = 6 := by
  rw [bZ_113_7, coeff_mul_two, agree113_0 0 (by norm_num), agree113_7 0 (by norm_num), agree113_0 1 (by norm_num), agree113_7 1 (by norm_num), agree113_0 2 (by norm_num), agree113_7 2 (by norm_num)]; decide
private theorem coeff_bZ_113_8_0 : coeff 0 bZ_113_8 = 1 := by
  rw [bZ_113_8, coeff_mul_zero, agree113_0 0 (by norm_num), agree113_8 0 (by norm_num)]; decide
private theorem coeff_bZ_113_8_1 : coeff 1 bZ_113_8 = 0 := by
  rw [bZ_113_8, coeff_mul_one, agree113_0 0 (by norm_num), agree113_8 0 (by norm_num), agree113_0 1 (by norm_num), agree113_8 1 (by norm_num)]; decide
private theorem coeff_bZ_113_8_2 : coeff 2 bZ_113_8 = 6 := by
  rw [bZ_113_8, coeff_mul_two, agree113_0 0 (by norm_num), agree113_8 0 (by norm_num), agree113_0 1 (by norm_num), agree113_8 1 (by norm_num), agree113_0 2 (by norm_num), agree113_8 2 (by norm_num)]; decide
private theorem coeff_bZ_113_9_0 : coeff 0 bZ_113_9 = 1 := by
  rw [bZ_113_9, coeff_mul_zero, agree113_0 0 (by norm_num), agree113_10 0 (by norm_num)]; decide
private theorem coeff_bZ_113_9_1 : coeff 1 bZ_113_9 = 2 := by
  rw [bZ_113_9, coeff_mul_one, agree113_0 0 (by norm_num), agree113_10 0 (by norm_num), agree113_0 1 (by norm_num), agree113_10 1 (by norm_num)]; decide
private theorem coeff_bZ_113_9_2 : coeff 2 bZ_113_9 = 6 := by
  rw [bZ_113_9, coeff_mul_two, agree113_0 0 (by norm_num), agree113_10 0 (by norm_num), agree113_0 1 (by norm_num), agree113_10 1 (by norm_num), agree113_0 2 (by norm_num), agree113_10 2 (by norm_num)]; decide
private theorem coeff_bZ_113_10_0 : coeff 0 bZ_113_10 = 1 := by
  rw [bZ_113_10, coeff_mul_zero, agree113_0 0 (by norm_num), agree113_11 0 (by norm_num)]; decide
private theorem coeff_bZ_113_10_1 : coeff 1 bZ_113_10 = 0 := by
  rw [bZ_113_10, coeff_mul_one, agree113_0 0 (by norm_num), agree113_11 0 (by norm_num), agree113_0 1 (by norm_num), agree113_11 1 (by norm_num)]; decide
private theorem coeff_bZ_113_10_2 : coeff 2 bZ_113_10 = 8 := by
  rw [bZ_113_10, coeff_mul_two, agree113_0 0 (by norm_num), agree113_11 0 (by norm_num), agree113_0 1 (by norm_num), agree113_11 1 (by norm_num), agree113_0 2 (by norm_num), agree113_11 2 (by norm_num)]; decide
private theorem coeff_bZ_113_11_0 : coeff 0 bZ_113_11 = 1 := by
  rw [bZ_113_11, coeff_mul_zero, agree113_0 0 (by norm_num), agree113_12 0 (by norm_num)]; decide
private theorem coeff_bZ_113_11_1 : coeff 1 bZ_113_11 = 0 := by
  rw [bZ_113_11, coeff_mul_one, agree113_0 0 (by norm_num), agree113_12 0 (by norm_num), agree113_0 1 (by norm_num), agree113_12 1 (by norm_num)]; decide
private theorem coeff_bZ_113_11_2 : coeff 2 bZ_113_11 = 6 := by
  rw [bZ_113_11, coeff_mul_two, agree113_0 0 (by norm_num), agree113_12 0 (by norm_num), agree113_0 1 (by norm_num), agree113_12 1 (by norm_num), agree113_0 2 (by norm_num), agree113_12 2 (by norm_num)]; decide
private theorem coeff_bZ_113_12_0 : coeff 0 bZ_113_12 = 1 := by
  rw [bZ_113_12, coeff_mul_zero, agree113_1 0 (by norm_num)]; decide
private theorem coeff_bZ_113_12_1 : coeff 1 bZ_113_12 = 4 := by
  rw [bZ_113_12, coeff_mul_one, agree113_1 0 (by norm_num), agree113_1 1 (by norm_num)]; decide
private theorem coeff_bZ_113_12_2 : coeff 2 bZ_113_12 = 4 := by
  rw [bZ_113_12, coeff_mul_two, agree113_1 0 (by norm_num), agree113_1 1 (by norm_num), agree113_1 2 (by norm_num)]; decide
private theorem coeff_bZ_113_13_0 : coeff 0 bZ_113_13 = 1 := by
  rw [bZ_113_13, coeff_mul_zero, agree113_1 0 (by norm_num), agree113_2 0 (by norm_num)]; decide
private theorem coeff_bZ_113_13_1 : coeff 1 bZ_113_13 = 2 := by
  rw [bZ_113_13, coeff_mul_one, agree113_1 0 (by norm_num), agree113_2 0 (by norm_num), agree113_1 1 (by norm_num), agree113_2 1 (by norm_num)]; decide
private theorem coeff_bZ_113_13_2 : coeff 2 bZ_113_13 = 2 := by
  rw [bZ_113_13, coeff_mul_two, agree113_1 0 (by norm_num), agree113_2 0 (by norm_num), agree113_1 1 (by norm_num), agree113_2 1 (by norm_num), agree113_1 2 (by norm_num), agree113_2 2 (by norm_num)]; decide
private theorem coeff_bZ_113_14_0 : coeff 0 bZ_113_14 = 1 := by
  rw [bZ_113_14, coeff_mul_zero, agree113_1 0 (by norm_num), agree113_4 0 (by norm_num)]; decide
private theorem coeff_bZ_113_14_1 : coeff 1 bZ_113_14 = 2 := by
  rw [bZ_113_14, coeff_mul_one, agree113_1 0 (by norm_num), agree113_4 0 (by norm_num), agree113_1 1 (by norm_num), agree113_4 1 (by norm_num)]; decide
private theorem coeff_bZ_113_14_2 : coeff 2 bZ_113_14 = 0 := by
  rw [bZ_113_14, coeff_mul_two, agree113_1 0 (by norm_num), agree113_4 0 (by norm_num), agree113_1 1 (by norm_num), agree113_4 1 (by norm_num), agree113_1 2 (by norm_num), agree113_4 2 (by norm_num)]; decide
private theorem coeff_bZ_113_15_0 : coeff 0 bZ_113_15 = 1 := by
  rw [bZ_113_15, coeff_mul_zero, agree113_1 0 (by norm_num), agree113_5 0 (by norm_num)]; decide
private theorem coeff_bZ_113_15_1 : coeff 1 bZ_113_15 = 2 := by
  rw [bZ_113_15, coeff_mul_one, agree113_1 0 (by norm_num), agree113_5 0 (by norm_num), agree113_1 1 (by norm_num), agree113_5 1 (by norm_num)]; decide
private theorem coeff_bZ_113_15_2 : coeff 2 bZ_113_15 = 0 := by
  rw [bZ_113_15, coeff_mul_two, agree113_1 0 (by norm_num), agree113_5 0 (by norm_num), agree113_1 1 (by norm_num), agree113_5 1 (by norm_num), agree113_1 2 (by norm_num), agree113_5 2 (by norm_num)]; decide
private theorem coeff_bZ_113_16_0 : coeff 0 bZ_113_16 = 1 := by
  rw [bZ_113_16, coeff_mul_zero, agree113_1 0 (by norm_num), agree113_7 0 (by norm_num)]; decide
private theorem coeff_bZ_113_16_1 : coeff 1 bZ_113_16 = 2 := by
  rw [bZ_113_16, coeff_mul_one, agree113_1 0 (by norm_num), agree113_7 0 (by norm_num), agree113_1 1 (by norm_num), agree113_7 1 (by norm_num)]; decide
private theorem coeff_bZ_113_16_2 : coeff 2 bZ_113_16 = 0 := by
  rw [bZ_113_16, coeff_mul_two, agree113_1 0 (by norm_num), agree113_7 0 (by norm_num), agree113_1 1 (by norm_num), agree113_7 1 (by norm_num), agree113_1 2 (by norm_num), agree113_7 2 (by norm_num)]; decide
private theorem coeff_bZ_113_17_0 : coeff 0 bZ_113_17 = 1 := by
  rw [bZ_113_17, coeff_mul_zero, agree113_1 0 (by norm_num), agree113_8 0 (by norm_num)]; decide
private theorem coeff_bZ_113_17_1 : coeff 1 bZ_113_17 = 2 := by
  rw [bZ_113_17, coeff_mul_one, agree113_1 0 (by norm_num), agree113_8 0 (by norm_num), agree113_1 1 (by norm_num), agree113_8 1 (by norm_num)]; decide
private theorem coeff_bZ_113_17_2 : coeff 2 bZ_113_17 = 0 := by
  rw [bZ_113_17, coeff_mul_two, agree113_1 0 (by norm_num), agree113_8 0 (by norm_num), agree113_1 1 (by norm_num), agree113_8 1 (by norm_num), agree113_1 2 (by norm_num), agree113_8 2 (by norm_num)]; decide
private theorem coeff_bZ_113_18_0 : coeff 0 bZ_113_18 = 1 := by
  rw [bZ_113_18, coeff_mul_zero, agree113_1 0 (by norm_num), agree113_10 0 (by norm_num)]; decide
private theorem coeff_bZ_113_18_1 : coeff 1 bZ_113_18 = 4 := by
  rw [bZ_113_18, coeff_mul_one, agree113_1 0 (by norm_num), agree113_10 0 (by norm_num), agree113_1 1 (by norm_num), agree113_10 1 (by norm_num)]; decide
private theorem coeff_bZ_113_18_2 : coeff 2 bZ_113_18 = 4 := by
  rw [bZ_113_18, coeff_mul_two, agree113_1 0 (by norm_num), agree113_10 0 (by norm_num), agree113_1 1 (by norm_num), agree113_10 1 (by norm_num), agree113_1 2 (by norm_num), agree113_10 2 (by norm_num)]; decide
private theorem coeff_bZ_113_19_0 : coeff 0 bZ_113_19 = 1 := by
  rw [bZ_113_19, coeff_mul_zero, agree113_1 0 (by norm_num), agree113_11 0 (by norm_num)]; decide
private theorem coeff_bZ_113_19_1 : coeff 1 bZ_113_19 = 2 := by
  rw [bZ_113_19, coeff_mul_one, agree113_1 0 (by norm_num), agree113_11 0 (by norm_num), agree113_1 1 (by norm_num), agree113_11 1 (by norm_num)]; decide
private theorem coeff_bZ_113_19_2 : coeff 2 bZ_113_19 = 2 := by
  rw [bZ_113_19, coeff_mul_two, agree113_1 0 (by norm_num), agree113_11 0 (by norm_num), agree113_1 1 (by norm_num), agree113_11 1 (by norm_num), agree113_1 2 (by norm_num), agree113_11 2 (by norm_num)]; decide
private theorem coeff_bZ_113_20_0 : coeff 0 bZ_113_20 = 1 := by
  rw [bZ_113_20, coeff_mul_zero, agree113_1 0 (by norm_num), agree113_12 0 (by norm_num)]; decide
private theorem coeff_bZ_113_20_1 : coeff 1 bZ_113_20 = 2 := by
  rw [bZ_113_20, coeff_mul_one, agree113_1 0 (by norm_num), agree113_12 0 (by norm_num), agree113_1 1 (by norm_num), agree113_12 1 (by norm_num)]; decide
private theorem coeff_bZ_113_20_2 : coeff 2 bZ_113_20 = 0 := by
  rw [bZ_113_20, coeff_mul_two, agree113_1 0 (by norm_num), agree113_12 0 (by norm_num), agree113_1 1 (by norm_num), agree113_12 1 (by norm_num), agree113_1 2 (by norm_num), agree113_12 2 (by norm_num)]; decide
private theorem coeff_bZ_113_21_0 : coeff 0 bZ_113_21 = 1 := by
  rw [bZ_113_21, coeff_mul_zero, agree113_2 0 (by norm_num)]; decide
private theorem coeff_bZ_113_21_1 : coeff 1 bZ_113_21 = 0 := by
  rw [bZ_113_21, coeff_mul_one, agree113_2 0 (by norm_num), agree113_2 1 (by norm_num)]; decide
private theorem coeff_bZ_113_21_2 : coeff 2 bZ_113_21 = 4 := by
  rw [bZ_113_21, coeff_mul_two, agree113_2 0 (by norm_num), agree113_2 1 (by norm_num), agree113_2 2 (by norm_num)]; decide
private theorem coeff_bZ_113_22_0 : coeff 0 bZ_113_22 = 1 := by
  rw [bZ_113_22, coeff_mul_zero, agree113_2 0 (by norm_num), agree113_4 0 (by norm_num)]; decide
private theorem coeff_bZ_113_22_1 : coeff 1 bZ_113_22 = 0 := by
  rw [bZ_113_22, coeff_mul_one, agree113_2 0 (by norm_num), agree113_4 0 (by norm_num), agree113_2 1 (by norm_num), agree113_4 1 (by norm_num)]; decide
private theorem coeff_bZ_113_22_2 : coeff 2 bZ_113_22 = 2 := by
  rw [bZ_113_22, coeff_mul_two, agree113_2 0 (by norm_num), agree113_4 0 (by norm_num), agree113_2 1 (by norm_num), agree113_4 1 (by norm_num), agree113_2 2 (by norm_num), agree113_4 2 (by norm_num)]; decide
private theorem coeff_bZ_113_23_0 : coeff 0 bZ_113_23 = 1 := by
  rw [bZ_113_23, coeff_mul_zero, agree113_2 0 (by norm_num), agree113_5 0 (by norm_num)]; decide
private theorem coeff_bZ_113_23_1 : coeff 1 bZ_113_23 = 0 := by
  rw [bZ_113_23, coeff_mul_one, agree113_2 0 (by norm_num), agree113_5 0 (by norm_num), agree113_2 1 (by norm_num), agree113_5 1 (by norm_num)]; decide
private theorem coeff_bZ_113_23_2 : coeff 2 bZ_113_23 = 2 := by
  rw [bZ_113_23, coeff_mul_two, agree113_2 0 (by norm_num), agree113_5 0 (by norm_num), agree113_2 1 (by norm_num), agree113_5 1 (by norm_num), agree113_2 2 (by norm_num), agree113_5 2 (by norm_num)]; decide
private theorem coeff_bZ_113_24_0 : coeff 0 bZ_113_24 = 1 := by
  rw [bZ_113_24, coeff_mul_zero, agree113_2 0 (by norm_num), agree113_10 0 (by norm_num)]; decide
private theorem coeff_bZ_113_24_1 : coeff 1 bZ_113_24 = 2 := by
  rw [bZ_113_24, coeff_mul_one, agree113_2 0 (by norm_num), agree113_10 0 (by norm_num), agree113_2 1 (by norm_num), agree113_10 1 (by norm_num)]; decide
private theorem coeff_bZ_113_24_2 : coeff 2 bZ_113_24 = 2 := by
  rw [bZ_113_24, coeff_mul_two, agree113_2 0 (by norm_num), agree113_10 0 (by norm_num), agree113_2 1 (by norm_num), agree113_10 1 (by norm_num), agree113_2 2 (by norm_num), agree113_10 2 (by norm_num)]; decide
private theorem coeff_bZ_113_25_0 : coeff 0 bZ_113_25 = 1 := by
  rw [bZ_113_25, coeff_mul_zero, agree113_2 0 (by norm_num), agree113_11 0 (by norm_num)]; decide
private theorem coeff_bZ_113_25_1 : coeff 1 bZ_113_25 = 0 := by
  rw [bZ_113_25, coeff_mul_one, agree113_2 0 (by norm_num), agree113_11 0 (by norm_num), agree113_2 1 (by norm_num), agree113_11 1 (by norm_num)]; decide
private theorem coeff_bZ_113_25_2 : coeff 2 bZ_113_25 = 4 := by
  rw [bZ_113_25, coeff_mul_two, agree113_2 0 (by norm_num), agree113_11 0 (by norm_num), agree113_2 1 (by norm_num), agree113_11 1 (by norm_num), agree113_2 2 (by norm_num), agree113_11 2 (by norm_num)]; decide
private theorem coeff_bZ_113_26_0 : coeff 0 bZ_113_26 = 1 := by
  rw [bZ_113_26, coeff_mul_zero, agree113_2 0 (by norm_num), agree113_12 0 (by norm_num)]; decide
private theorem coeff_bZ_113_26_1 : coeff 1 bZ_113_26 = 0 := by
  rw [bZ_113_26, coeff_mul_one, agree113_2 0 (by norm_num), agree113_12 0 (by norm_num), agree113_2 1 (by norm_num), agree113_12 1 (by norm_num)]; decide
private theorem coeff_bZ_113_26_2 : coeff 2 bZ_113_26 = 2 := by
  rw [bZ_113_26, coeff_mul_two, agree113_2 0 (by norm_num), agree113_12 0 (by norm_num), agree113_2 1 (by norm_num), agree113_12 1 (by norm_num), agree113_2 2 (by norm_num), agree113_12 2 (by norm_num)]; decide
private theorem coeff_bZ_113_27_0 : coeff 0 bZ_113_27 = 1 := by
  rw [bZ_113_27, coeff_mul_zero, agree113_4 0 (by norm_num), agree113_10 0 (by norm_num)]; decide
private theorem coeff_bZ_113_27_1 : coeff 1 bZ_113_27 = 2 := by
  rw [bZ_113_27, coeff_mul_one, agree113_4 0 (by norm_num), agree113_10 0 (by norm_num), agree113_4 1 (by norm_num), agree113_10 1 (by norm_num)]; decide
private theorem coeff_bZ_113_27_2 : coeff 2 bZ_113_27 = 0 := by
  rw [bZ_113_27, coeff_mul_two, agree113_4 0 (by norm_num), agree113_10 0 (by norm_num), agree113_4 1 (by norm_num), agree113_10 1 (by norm_num), agree113_4 2 (by norm_num), agree113_10 2 (by norm_num)]; decide
private theorem coeff_bZ_113_28_0 : coeff 0 bZ_113_28 = 1 := by
  rw [bZ_113_28, coeff_mul_zero, agree113_4 0 (by norm_num), agree113_11 0 (by norm_num)]; decide
private theorem coeff_bZ_113_28_1 : coeff 1 bZ_113_28 = 0 := by
  rw [bZ_113_28, coeff_mul_one, agree113_4 0 (by norm_num), agree113_11 0 (by norm_num), agree113_4 1 (by norm_num), agree113_11 1 (by norm_num)]; decide
private theorem coeff_bZ_113_28_2 : coeff 2 bZ_113_28 = 2 := by
  rw [bZ_113_28, coeff_mul_two, agree113_4 0 (by norm_num), agree113_11 0 (by norm_num), agree113_4 1 (by norm_num), agree113_11 1 (by norm_num), agree113_4 2 (by norm_num), agree113_11 2 (by norm_num)]; decide

theorem coeff_F113_zero : coeff 0 F113 = 0 := by
  rw [F113]
  simp only [map_add, coeff_C_mul, coeff_bZ_113_0_0, coeff_bZ_113_1_0, coeff_bZ_113_2_0, coeff_bZ_113_3_0, coeff_bZ_113_4_0, coeff_bZ_113_5_0, coeff_bZ_113_6_0, coeff_bZ_113_7_0, coeff_bZ_113_8_0, coeff_bZ_113_9_0, coeff_bZ_113_10_0, coeff_bZ_113_11_0, coeff_bZ_113_12_0, coeff_bZ_113_13_0, coeff_bZ_113_14_0, coeff_bZ_113_15_0, coeff_bZ_113_16_0, coeff_bZ_113_17_0, coeff_bZ_113_18_0, coeff_bZ_113_19_0, coeff_bZ_113_20_0, coeff_bZ_113_21_0, coeff_bZ_113_22_0, coeff_bZ_113_23_0, coeff_bZ_113_24_0, coeff_bZ_113_25_0, coeff_bZ_113_26_0, coeff_bZ_113_27_0, coeff_bZ_113_28_0]
  norm_num

theorem coeff_F113_one : coeff 1 F113 = 0 := by
  rw [F113]
  simp only [map_add, coeff_C_mul, coeff_bZ_113_0_1, coeff_bZ_113_1_1, coeff_bZ_113_2_1, coeff_bZ_113_3_1, coeff_bZ_113_4_1, coeff_bZ_113_5_1, coeff_bZ_113_6_1, coeff_bZ_113_7_1, coeff_bZ_113_8_1, coeff_bZ_113_9_1, coeff_bZ_113_10_1, coeff_bZ_113_11_1, coeff_bZ_113_12_1, coeff_bZ_113_13_1, coeff_bZ_113_14_1, coeff_bZ_113_15_1, coeff_bZ_113_16_1, coeff_bZ_113_17_1, coeff_bZ_113_18_1, coeff_bZ_113_19_1, coeff_bZ_113_20_1, coeff_bZ_113_21_1, coeff_bZ_113_22_1, coeff_bZ_113_23_1, coeff_bZ_113_24_1, coeff_bZ_113_25_1, coeff_bZ_113_26_1, coeff_bZ_113_27_1, coeff_bZ_113_28_1]
  norm_num

theorem coeff_F113_two : coeff 2 F113 = 95760 := by
  rw [F113]
  simp only [map_add, coeff_C_mul, coeff_bZ_113_0_2, coeff_bZ_113_1_2, coeff_bZ_113_2_2, coeff_bZ_113_3_2, coeff_bZ_113_4_2, coeff_bZ_113_5_2, coeff_bZ_113_6_2, coeff_bZ_113_7_2, coeff_bZ_113_8_2, coeff_bZ_113_9_2, coeff_bZ_113_10_2, coeff_bZ_113_11_2, coeff_bZ_113_12_2, coeff_bZ_113_13_2, coeff_bZ_113_14_2, coeff_bZ_113_15_2, coeff_bZ_113_16_2, coeff_bZ_113_17_2, coeff_bZ_113_18_2, coeff_bZ_113_19_2, coeff_bZ_113_20_2, coeff_bZ_113_21_2, coeff_bZ_113_22_2, coeff_bZ_113_23_2, coeff_bZ_113_24_2, coeff_bZ_113_25_2, coeff_bZ_113_26_2, coeff_bZ_113_27_2, coeff_bZ_113_28_2]
  norm_num

theorem coeff_G113_zero : coeff 0 G113 = 95760 := by
  rw [G113]
  simp only [map_add, coeff_C_mul, coeff_bZ_113_0_0, coeff_bZ_113_1_0, coeff_bZ_113_2_0, coeff_bZ_113_3_0, coeff_bZ_113_4_0, coeff_bZ_113_5_0, coeff_bZ_113_6_0, coeff_bZ_113_7_0, coeff_bZ_113_8_0, coeff_bZ_113_9_0, coeff_bZ_113_10_0, coeff_bZ_113_11_0, coeff_bZ_113_12_0, coeff_bZ_113_13_0, coeff_bZ_113_14_0, coeff_bZ_113_15_0, coeff_bZ_113_16_0, coeff_bZ_113_17_0, coeff_bZ_113_18_0, coeff_bZ_113_19_0, coeff_bZ_113_20_0, coeff_bZ_113_21_0, coeff_bZ_113_22_0, coeff_bZ_113_23_0, coeff_bZ_113_24_0, coeff_bZ_113_25_0, coeff_bZ_113_26_0, coeff_bZ_113_27_0, coeff_bZ_113_28_0]
  norm_num

theorem coeff_h113_two : coeff 2 h113 = -18339955200 := by
  rw [h113, map_sub, coeff_mul_two, coeff_mul_two,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    coeff_F113_zero, coeff_F113_one, coeff_F113_two, coeff_G113_zero]
  norm_num

theorem coeff_phi113_eq (m : ℕ) :
    ((coeff m phi113 : ℤ) : ℂ) = 2 * (qExpansion 1 cusp113).coeff m := by
  rw [phi113]
  simp only [map_add, coeff_C_mul, coeff_thetaZ]
  rw [qExpansion_cusp113_coeff]
  push_cast
  ring

end TauTrack.Level113
