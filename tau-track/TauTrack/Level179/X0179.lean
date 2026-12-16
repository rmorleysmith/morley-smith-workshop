/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Newform179
import TauTrack.Level179.X0179_Raw
import TauTrack.BSDLadder.ThetaParam

/-!
# `X₀(179)` covers `179a1`: weight-2 parametrization and weight-12 Weierstrass identity
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level179

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT cartier_theta_eq)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge

theorem agreeX0_179 : ∀ k < 19, AgreeTo 180 (thetaZ (lat179 k)) (zN (shX0_179 k)) := by
  intro k hk n hn
  have htake (l : List ℕ) : zN (l.take 181) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 181)]
  simpa [shX0_179, htake] using agree179_sturm k hk n (by omega)

/-! ## Basis elements and integral series -/

noncomputable def bZ_179_0 : ℤ⟦X⟧ := thetaZ g179_0
noncomputable def bZ_179_1 : ℤ⟦X⟧ := thetaZ g179_1
noncomputable def bZ_179_2 : ℤ⟦X⟧ := thetaZ g179_2
noncomputable def bZ_179_3 : ℤ⟦X⟧ := thetaZ g179_3
noncomputable def bZ_179_4 : ℤ⟦X⟧ := thetaZ g179_4
noncomputable def bZ_179_5 : ℤ⟦X⟧ := thetaZ g179_5
noncomputable def bZ_179_6 : ℤ⟦X⟧ := thetaZ g179_6
noncomputable def bZ_179_7 : ℤ⟦X⟧ := thetaZ g179_7
noncomputable def bZ_179_8 : ℤ⟦X⟧ := thetaZ g179_8
noncomputable def bZ_179_9 : ℤ⟦X⟧ := thetaZ g179_9
noncomputable def bZ_179_10 : ℤ⟦X⟧ := thetaZ g179_10
noncomputable def bZ_179_11 : ℤ⟦X⟧ := thetaZ g179_11
noncomputable def bZ_179_12 : ℤ⟦X⟧ := thetaZ g179_12

noncomputable def phi179 : ℤ⟦X⟧ := ((((((C 1 * thetaZ g179_0) + C 1 * thetaZ g179_1) + C (-2) * thetaZ g179_2) + C (-1) * thetaZ g179_3) + C (-1) * thetaZ g179_4) + C 1 * thetaZ g179_5) + C 1 * thetaZ g179_6
noncomputable def F179 : ℤ⟦X⟧ := (((((((((((C 2 * bZ_179_0) + C 2 * bZ_179_1) + C 2 * bZ_179_2) + C 14 * bZ_179_3) + C 2 * bZ_179_4) + C (-14) * bZ_179_6) + C (-1) * bZ_179_7) + C 6 * bZ_179_8) + C (-16) * bZ_179_9) + C 1 * bZ_179_10) + C 1 * bZ_179_11) + C 1 * bZ_179_12
noncomputable def G179 : ℤ⟦X⟧ := ((((((((((C (-4) * bZ_179_0) + C (-14) * bZ_179_1) + C 4 * bZ_179_3) + C 6 * bZ_179_5) + C 8 * bZ_179_6) + C 7 * bZ_179_7) + C (-3) * bZ_179_8) + C 9 * bZ_179_9) + C (-3) * bZ_179_10) + C (-1) * bZ_179_11) + C (-5) * bZ_179_12
noncomputable def h179 : ℤ⟦X⟧ := F179 * Szpiro.Cartier.theta G179 - G179 * Szpiro.Cartier.theta F179
noncomputable def inner179 : ℤ⟦X⟧ :=
  4 * G179 ^ 3 + C 0 * G179 ^ 2 * F179 + C (-4) * G179 * F179 ^ 2 + C (-3) * F179 ^ 3

private theorem cert_thX0_179 {k : ℕ} (hk : k < 19) :
    Cert BBx0_179 180 (thetaZ (lat179 k)) (Ex0_179 k) (Mx0_179 k) :=
  cert_of_agree_pure BBx0_179 (agreeX0_179 k hk) (length_shX0_179 k hk)

private theorem cert_dthX0_179 {k : ℕ} (hk : k < 19) :
    Cert BBx0_179 180 (Szpiro.Cartier.theta (thetaZ (lat179 k))) (DEx0_179 k) (DMx0_179 k) :=
  cert_theta_of_agree_pure BBx0_179 (agreeX0_179 k hk) (length_shX0_179 k hk)

private theorem cert_b_179_0 : Cert BBx0_179 180 bZ_179_0 eB_179_0 mB_179_0 := cert_thX0_179 (k := 0) (by decide)
private theorem cert_db_179_0 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_0) deB_179_0 dmB_179_0 := cert_dthX0_179 (k := 0) (by decide)
private theorem cert_b_179_1 : Cert BBx0_179 180 bZ_179_1 eB_179_1 mB_179_1 := cert_thX0_179 (k := 1) (by decide)
private theorem cert_db_179_1 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_1) deB_179_1 dmB_179_1 := cert_dthX0_179 (k := 1) (by decide)
private theorem cert_b_179_2 : Cert BBx0_179 180 bZ_179_2 eB_179_2 mB_179_2 := cert_thX0_179 (k := 2) (by decide)
private theorem cert_db_179_2 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_2) deB_179_2 dmB_179_2 := cert_dthX0_179 (k := 2) (by decide)
private theorem cert_b_179_3 : Cert BBx0_179 180 bZ_179_3 eB_179_3 mB_179_3 := cert_thX0_179 (k := 3) (by decide)
private theorem cert_db_179_3 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_3) deB_179_3 dmB_179_3 := cert_dthX0_179 (k := 3) (by decide)
private theorem cert_b_179_4 : Cert BBx0_179 180 bZ_179_4 eB_179_4 mB_179_4 := cert_thX0_179 (k := 4) (by decide)
private theorem cert_db_179_4 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_4) deB_179_4 dmB_179_4 := cert_dthX0_179 (k := 4) (by decide)
private theorem cert_b_179_5 : Cert BBx0_179 180 bZ_179_5 eB_179_5 mB_179_5 := cert_thX0_179 (k := 5) (by decide)
private theorem cert_db_179_5 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_5) deB_179_5 dmB_179_5 := cert_dthX0_179 (k := 5) (by decide)
private theorem cert_b_179_6 : Cert BBx0_179 180 bZ_179_6 eB_179_6 mB_179_6 := cert_thX0_179 (k := 6) (by decide)
private theorem cert_db_179_6 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_6) deB_179_6 dmB_179_6 := cert_dthX0_179 (k := 6) (by decide)
private theorem cert_b_179_7 : Cert BBx0_179 180 bZ_179_7 eB_179_7 mB_179_7 := cert_thX0_179 (k := 7) (by decide)
private theorem cert_db_179_7 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_7) deB_179_7 dmB_179_7 := cert_dthX0_179 (k := 7) (by decide)
private theorem cert_b_179_8 : Cert BBx0_179 180 bZ_179_8 eB_179_8 mB_179_8 := cert_thX0_179 (k := 8) (by decide)
private theorem cert_db_179_8 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_8) deB_179_8 dmB_179_8 := cert_dthX0_179 (k := 8) (by decide)
private theorem cert_b_179_9 : Cert BBx0_179 180 bZ_179_9 eB_179_9 mB_179_9 := cert_thX0_179 (k := 9) (by decide)
private theorem cert_db_179_9 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_9) deB_179_9 dmB_179_9 := cert_dthX0_179 (k := 9) (by decide)
private theorem cert_b_179_10 : Cert BBx0_179 180 bZ_179_10 eB_179_10 mB_179_10 := cert_thX0_179 (k := 10) (by decide)
private theorem cert_db_179_10 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_10) deB_179_10 dmB_179_10 := cert_dthX0_179 (k := 10) (by decide)
private theorem cert_b_179_11 : Cert BBx0_179 180 bZ_179_11 eB_179_11 mB_179_11 := cert_thX0_179 (k := 11) (by decide)
private theorem cert_db_179_11 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_11) deB_179_11 dmB_179_11 := cert_dthX0_179 (k := 11) (by decide)
private theorem cert_b_179_12 : Cert BBx0_179 180 bZ_179_12 eB_179_12 mB_179_12 := cert_thX0_179 (k := 12) (by decide)
private theorem cert_db_179_12 : Cert BBx0_179 180 (Szpiro.Cartier.theta bZ_179_12) deB_179_12 dmB_179_12 := cert_dthX0_179 (k := 12) (by decide)

private theorem cert_cmul_pos {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C c * f) (c * e) (c * m) := by
  simpa only [abs_of_nonneg hc] using h.C_mul c

private theorem cert_cmul_neg {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C (-c) * f) ((-c) * e) (c * m) := by
  simpa only [abs_neg, abs_of_nonneg hc] using h.C_mul (-c)

private theorem cert_S179 :
    Cert BBx0_179 180 (4 * h179 ^ 2 - phi179 ^ 2 * (F179 * inner179)) eS_179 mS_179 := by
  have hF : Cert BBx0_179 180 F179 eF_179 mF_179 :=
    cert_mod_eq (((((((((((((cert_cmul_pos (cert_b_179_0) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_b_179_1) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_b_179_2) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_b_179_3) 14 (Int.natCast_nonneg 14))).add (cert_cmul_pos (cert_b_179_4) 2 (Int.natCast_nonneg 2))).add (cert_cmul_neg (cert_b_179_6) 14 (Int.natCast_nonneg 14))).add (cert_cmul_neg (cert_b_179_7) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_b_179_8) 6 (Int.natCast_nonneg 6))).add (cert_cmul_neg (cert_b_179_9) 16 (Int.natCast_nonneg 16))).add (cert_cmul_pos (cert_b_179_10) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_b_179_11) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_b_179_12) 1 (Int.natCast_nonneg 1)))
  have hG : Cert BBx0_179 180 G179 eG_179 mG_179 :=
    cert_mod_eq ((((((((((((cert_cmul_neg (cert_b_179_0) 4 (Int.natCast_nonneg 4))).add (cert_cmul_neg (cert_b_179_1) 14 (Int.natCast_nonneg 14))).add (cert_cmul_pos (cert_b_179_3) 4 (Int.natCast_nonneg 4))).add (cert_cmul_pos (cert_b_179_5) 6 (Int.natCast_nonneg 6))).add (cert_cmul_pos (cert_b_179_6) 8 (Int.natCast_nonneg 8))).add (cert_cmul_pos (cert_b_179_7) 7 (Int.natCast_nonneg 7))).add (cert_cmul_neg (cert_b_179_8) 3 (Int.natCast_nonneg 3))).add (cert_cmul_pos (cert_b_179_9) 9 (Int.natCast_nonneg 9))).add (cert_cmul_neg (cert_b_179_10) 3 (Int.natCast_nonneg 3))).add (cert_cmul_neg (cert_b_179_11) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_b_179_12) 5 (Int.natCast_nonneg 5)))
  have hDF : Cert BBx0_179 180 (Szpiro.Cartier.theta F179) deF_179 dmF_179 := by
    rw [F179]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq (((((((((((((cert_cmul_pos (cert_db_179_0) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_db_179_1) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_db_179_2) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_db_179_3) 14 (Int.natCast_nonneg 14))).add (cert_cmul_pos (cert_db_179_4) 2 (Int.natCast_nonneg 2))).add (cert_cmul_neg (cert_db_179_6) 14 (Int.natCast_nonneg 14))).add (cert_cmul_neg (cert_db_179_7) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_db_179_8) 6 (Int.natCast_nonneg 6))).add (cert_cmul_neg (cert_db_179_9) 16 (Int.natCast_nonneg 16))).add (cert_cmul_pos (cert_db_179_10) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_db_179_11) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_db_179_12) 1 (Int.natCast_nonneg 1)))
  have hDG : Cert BBx0_179 180 (Szpiro.Cartier.theta G179) deG_179 dmG_179 := by
    rw [G179]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq ((((((((((((cert_cmul_neg (cert_db_179_0) 4 (Int.natCast_nonneg 4))).add (cert_cmul_neg (cert_db_179_1) 14 (Int.natCast_nonneg 14))).add (cert_cmul_pos (cert_db_179_3) 4 (Int.natCast_nonneg 4))).add (cert_cmul_pos (cert_db_179_5) 6 (Int.natCast_nonneg 6))).add (cert_cmul_pos (cert_db_179_6) 8 (Int.natCast_nonneg 8))).add (cert_cmul_pos (cert_db_179_7) 7 (Int.natCast_nonneg 7))).add (cert_cmul_neg (cert_db_179_8) 3 (Int.natCast_nonneg 3))).add (cert_cmul_pos (cert_db_179_9) 9 (Int.natCast_nonneg 9))).add (cert_cmul_neg (cert_db_179_10) 3 (Int.natCast_nonneg 3))).add (cert_cmul_neg (cert_db_179_11) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_db_179_12) 5 (Int.natCast_nonneg 5)))
  have hH : Cert BBx0_179 180 h179 eH_179 mH_179 :=
    cert_mod_eq ((cert_mul_modP hF hDG).sub (cert_mul_modP hG hDF))
  have hP : Cert BBx0_179 180 phi179 ePhi_179 mPhi_179 :=
    cert_mod_eq ((((((((cert_cmul_pos (cert_thX0_179 (k := 0) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_179 (k := 1) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_179 (k := 2) (by decide)) 2 (Int.natCast_nonneg 2))).add (cert_cmul_neg (cert_thX0_179 (k := 3) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_179 (k := 4) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_179 (k := 5) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_179 (k := 6) (by decide)) 1 (Int.natCast_nonneg 1)))
  have hG2 : Cert BBx0_179 180 (G179 * G179) eG2_179 mG2_179 := cert_mul_modP hG hG
  have hF2 : Cert BBx0_179 180 (F179 * F179) eF2_179 mF2_179 := cert_mul_modP hF hF
  have h1 := (cert_cmul_pos (cert_mul_modP hG2 hG) 4 (Int.natCast_nonneg 4))
  have h2 := (cert_cmul_pos (cert_mul_modP hG2 hF) 0 (Int.natCast_nonneg 0))
  have h3 := (cert_cmul_neg (cert_mul_modP hG hF2) 4 (Int.natCast_nonneg 4))
  have h4 := (cert_cmul_neg (cert_mul_modP hF2 hF) 3 (Int.natCast_nonneg 3))
  have hI : Cert BBx0_179 180 inner179 eI_179 mI_179 := by
    have h := cert_mod_eq (((h1.add h2).add h3).add h4)
    have heq : C 4 * (G179 * G179 * G179) + C 0 * (G179 * G179 * F179) +
        C (-4) * (G179 * (F179 * F179)) + C (-3) * (F179 * F179 * F179) = inner179 := by
      rw [inner179]; simp only [map_ofNat]; ring
    rwa [heq] at h
  have hS : C 4 * (h179 * h179) - (phi179 * phi179) * (F179 * inner179) =
      4 * h179 ^ 2 - phi179 ^ 2 * (F179 * inner179) := by simp only [map_ofNat]; ring
  rw [← hS]
  exact ((cert_cmul_pos (cert_mul_modP hH hH) 4 (Int.natCast_nonneg 4))).sub (cert_mul_modP (cert_mul_modP hP hP) (cert_mul_modP hF hI))

theorem coeffs179 : ∀ n ≤ 180,
    coeff n (4 * h179 ^ 2) = coeff n (phi179 ^ 2 * (F179 * inner179)) := by
  intro n hn
  have h := cert_S179.coeff_eq_zero eS_179_mod mS_179_lt n hn
  rw [map_sub, sub_eq_zero] at h
  exact h

/-! ## Modular forms on `Γ₀(179)` and Sturm's bound -/

noncomputable section Forms

def bMF_179_0 : ModularForm (Γ 179) 2 := g179_0.thetaForm
def bMF_179_1 : ModularForm (Γ 179) 2 := g179_1.thetaForm
def bMF_179_2 : ModularForm (Γ 179) 2 := g179_2.thetaForm
def bMF_179_3 : ModularForm (Γ 179) 2 := g179_3.thetaForm
def bMF_179_4 : ModularForm (Γ 179) 2 := g179_4.thetaForm
def bMF_179_5 : ModularForm (Γ 179) 2 := g179_5.thetaForm
def bMF_179_6 : ModularForm (Γ 179) 2 := g179_6.thetaForm
def bMF_179_7 : ModularForm (Γ 179) 2 := g179_7.thetaForm
def bMF_179_8 : ModularForm (Γ 179) 2 := g179_8.thetaForm
def bMF_179_9 : ModularForm (Γ 179) 2 := g179_9.thetaForm
def bMF_179_10 : ModularForm (Γ 179) 2 := g179_10.thetaForm
def bMF_179_11 : ModularForm (Γ 179) 2 := g179_11.thetaForm
def bMF_179_12 : ModularForm (Γ 179) 2 := g179_12.thetaForm

theorem map_bZ_179_0 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_0 = qExpansion 1 bMF_179_0 := map_thetaZ g179_0
theorem map_bZ_179_1 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_1 = qExpansion 1 bMF_179_1 := map_thetaZ g179_1
theorem map_bZ_179_2 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_2 = qExpansion 1 bMF_179_2 := map_thetaZ g179_2
theorem map_bZ_179_3 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_3 = qExpansion 1 bMF_179_3 := map_thetaZ g179_3
theorem map_bZ_179_4 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_4 = qExpansion 1 bMF_179_4 := map_thetaZ g179_4
theorem map_bZ_179_5 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_5 = qExpansion 1 bMF_179_5 := map_thetaZ g179_5
theorem map_bZ_179_6 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_6 = qExpansion 1 bMF_179_6 := map_thetaZ g179_6
theorem map_bZ_179_7 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_7 = qExpansion 1 bMF_179_7 := map_thetaZ g179_7
theorem map_bZ_179_8 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_8 = qExpansion 1 bMF_179_8 := map_thetaZ g179_8
theorem map_bZ_179_9 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_9 = qExpansion 1 bMF_179_9 := map_thetaZ g179_9
theorem map_bZ_179_10 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_10 = qExpansion 1 bMF_179_10 := map_thetaZ g179_10
theorem map_bZ_179_11 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_11 = qExpansion 1 bMF_179_11 := map_thetaZ g179_11
theorem map_bZ_179_12 : PowerSeries.map (Int.castRingHom ℂ) bZ_179_12 = qExpansion 1 bMF_179_12 := map_thetaZ g179_12

def F179MF : ModularForm (Γ 179) 2 := ((((((((((((2 : ℂ) • bMF_179_0) + (2 : ℂ) • bMF_179_1) + (2 : ℂ) • bMF_179_2) + (14 : ℂ) • bMF_179_3) + (2 : ℂ) • bMF_179_4) + ((-14) : ℂ) • bMF_179_6) + ((-1) : ℂ) • bMF_179_7) + (6 : ℂ) • bMF_179_8) + ((-16) : ℂ) • bMF_179_9) + (1 : ℂ) • bMF_179_10) + (1 : ℂ) • bMF_179_11) + (1 : ℂ) • bMF_179_12
def G179MF : ModularForm (Γ 179) 2 := ((((((((((((-4) : ℂ) • bMF_179_0) + ((-14) : ℂ) • bMF_179_1) + (4 : ℂ) • bMF_179_3) + (6 : ℂ) • bMF_179_5) + (8 : ℂ) • bMF_179_6) + (7 : ℂ) • bMF_179_7) + ((-3) : ℂ) • bMF_179_8) + (9 : ℂ) • bMF_179_9) + ((-3) : ℂ) • bMF_179_10) + ((-1) : ℂ) • bMF_179_11) + ((-5) : ℂ) • bMF_179_12
def phi179MF : ModularForm (Γ 179) 2 := (((((((1 : ℂ) • g179_0.thetaForm) + (1 : ℂ) • g179_1.thetaForm) + ((-2) : ℂ) • g179_2.thetaForm) + ((-1) : ℂ) • g179_3.thetaForm) + ((-1) : ℂ) • g179_4.thetaForm) + (1 : ℂ) • g179_5.thetaForm) + (1 : ℂ) • g179_6.thetaForm

theorem coe_phi179MF (τ : ℍ) : phi179MF τ = 2 * cusp179 τ := by
  change ((1 : ℂ) * g179_0.thetaForm τ + (1 : ℂ) * g179_1.thetaForm τ + ((-2) : ℂ) * g179_2.thetaForm τ + ((-1) : ℂ) * g179_3.thetaForm τ + ((-1) : ℂ) * g179_4.thetaForm τ + (1 : ℂ) * g179_5.thetaForm τ + (1 : ℂ) * g179_6.thetaForm τ) =
    2 * (((1 / 2 : ℂ) * (g179_0.thetaForm τ - g179_6.thetaForm τ)) + ((1 / 2 : ℂ) * (g179_1.thetaForm τ - g179_6.thetaForm τ)) + ((-2) : ℂ) * ((1 / 2 : ℂ) * (g179_2.thetaForm τ - g179_6.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g179_3.thetaForm τ - g179_6.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g179_4.thetaForm τ - g179_6.thetaForm τ)) + ((1 / 2 : ℂ) * (g179_5.thetaForm τ - g179_6.thetaForm τ)))
  ring

theorem map_F179 : PowerSeries.map (Int.castRingHom ℂ) F179 = qExpansion 1 F179MF := by
  rw [F179, qExpansion_eq_qExpansionAt F179MF, F179MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_179_0, map_bZ_179_1, map_bZ_179_2, map_bZ_179_3, map_bZ_179_4, map_bZ_179_6, map_bZ_179_7, map_bZ_179_8, map_bZ_179_9, map_bZ_179_10, map_bZ_179_11, map_bZ_179_12]
  simp

theorem map_G179 : PowerSeries.map (Int.castRingHom ℂ) G179 = qExpansion 1 G179MF := by
  rw [G179, qExpansion_eq_qExpansionAt G179MF, G179MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_179_0, map_bZ_179_1, map_bZ_179_3, map_bZ_179_5, map_bZ_179_6, map_bZ_179_7, map_bZ_179_8, map_bZ_179_9, map_bZ_179_10, map_bZ_179_11, map_bZ_179_12]
  simp

theorem map_phi179 : PowerSeries.map (Int.castRingHom ℂ) phi179 = qExpansion 1 phi179MF := by
  rw [phi179, qExpansion_eq_qExpansionAt phi179MF, phi179MF]
  simp only [map_add, map_mul, map_C, map_smul, map_thetaZ, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

def h179MF : ModularForm (Γ 179) 6 :=
  ModularForm.mcast (by norm_num) (F179MF.mul (Derivative.serreDerivativeMF 2 G179MF Γ_le)) -
    ModularForm.mcast (by norm_num) (G179MF.mul (Derivative.serreDerivativeMF 2 F179MF Γ_le))

open Derivative in
theorem coe_h179MF : ⇑h179MF = ⇑F179MF * D ⇑G179MF - ⇑G179MF * D ⇑F179MF := by
  funext τ
  simp only [h179MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change F179MF τ * serreDerivative 2 G179MF τ - G179MF τ * serreDerivative 2 F179MF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_h179MF : qExpansion 1 h179MF =
    qExpansion 1 F179MF * TauTrack.theta (qExpansion 1 G179MF) -
      qExpansion 1 G179MF * TauTrack.theta (qExpansion 1 F179MF) := by
  have hf := isQNice F179MF
  have hg := isQNice G179MF
  rw [coe_h179MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_h179 : PowerSeries.map (Int.castRingHom ℂ) h179 = qExpansion 1 h179MF := by
  rw [h179, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F179, map_G179, qExpansion_h179MF, cartier_theta_eq, cartier_theta_eq]

def i179MF : ModularForm (Γ 179) 6 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (G179MF.mul (G179MF.mul G179MF)) +
    (0 : ℂ) • ModularForm.mcast (by norm_num) ((G179MF.mul G179MF).mul F179MF) +
    ((-4) : ℂ) • ModularForm.mcast (by norm_num) (G179MF.mul (F179MF.mul F179MF)) +
    ((-3) : ℂ) • ModularForm.mcast (by norm_num) (F179MF.mul (F179MF.mul F179MF))

def lhs12_179 : ModularForm (Γ 179) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (h179MF.mul h179MF)

def rhs12_179 : ModularForm (Γ 179) 12 :=
  ModularForm.mcast (by norm_num) ((phi179MF.mul phi179MF).mul (F179MF.mul i179MF))

theorem qExpansion_lhs12_179 :
    qExpansion 1 lhs12_179 = PowerSeries.map (Int.castRingHom ℂ) (4 * h179 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs12_179, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_h179, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_i179MF :
    qExpansion 1 i179MF = PowerSeries.map (Int.castRingHom ℂ) inner179 := by
  rw [qExpansion_eq_qExpansionAt, i179MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]
  simp only [inner179, map_mul, map_add, map_pow, map_neg, map_zero, map_ofNat, map_F179, map_G179]
  ring

theorem qExpansion_rhs12_179 :
    qExpansion 1 rhs12_179 = PowerSeries.map (Int.castRingHom ℂ) (phi179 ^ 2 * (F179 * inner179)) := by
  rw [rhs12_179, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',
    qExpansion_mul', qExpansion_i179MF, map_mul, map_mul, map_pow, map_phi179, map_F179]
  ring

/-- **The weight-12 Weierstrass identity in `M_12(Γ₀(179))`** (Sturm bound 180). -/
theorem sturm12_179 : lhs12_179 = rhs12_179 := by
  have hw : (Γ 179).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 179
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_179] at hi
  have hiM : i ≤ 180 := by simpa using hi
  rw [hw, qExpansion_lhs12_179, qExpansion_rhs12_179, coeff_map, coeff_map, coeffs179 i hiM]

/-- **The weight-12 Weierstrass identity in `ℤ⟦q⟧`.** -/
theorem rel179 :
    4 * (F179 * Szpiro.Cartier.theta G179 - G179 * Szpiro.Cartier.theta F179) ^ 2 =
      phi179 ^ 2 * (F179 * (4 * G179 ^ 3 + C 0 * G179 ^ 2 * F179 +
        C (-4) * G179 * F179 ^ 2 + C (-3) * F179 ^ 3)) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  change PowerSeries.map (Int.castRingHom ℂ) (4 * h179 ^ 2) =
    PowerSeries.map (Int.castRingHom ℂ) (phi179 ^ 2 * (F179 * inner179))
  rw [← qExpansion_lhs12_179, ← qExpansion_rhs12_179, sturm12_179]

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

private theorem coeff_bZ_179_0_0 : coeff 0 bZ_179_0 = 1 := by
  rw [bZ_179_0, agree179_0 0 (by norm_num)]; decide
private theorem coeff_bZ_179_0_1 : coeff 1 bZ_179_0 = 0 := by
  rw [bZ_179_0, agree179_0 1 (by norm_num)]; decide
private theorem coeff_bZ_179_0_2 : coeff 2 bZ_179_0 = 4 := by
  rw [bZ_179_0, agree179_0 2 (by norm_num)]; decide
private theorem coeff_bZ_179_1_0 : coeff 0 bZ_179_1 = 1 := by
  rw [bZ_179_1, agree179_1 0 (by norm_num)]; decide
private theorem coeff_bZ_179_1_1 : coeff 1 bZ_179_1 = 2 := by
  rw [bZ_179_1, agree179_1 1 (by norm_num)]; decide
private theorem coeff_bZ_179_1_2 : coeff 2 bZ_179_1 = 0 := by
  rw [bZ_179_1, agree179_1 2 (by norm_num)]; decide
private theorem coeff_bZ_179_2_0 : coeff 0 bZ_179_2 = 1 := by
  rw [bZ_179_2, agree179_2 0 (by norm_num)]; decide
private theorem coeff_bZ_179_2_1 : coeff 1 bZ_179_2 = 0 := by
  rw [bZ_179_2, agree179_2 1 (by norm_num)]; decide
private theorem coeff_bZ_179_2_2 : coeff 2 bZ_179_2 = 0 := by
  rw [bZ_179_2, agree179_2 2 (by norm_num)]; decide
private theorem coeff_bZ_179_3_0 : coeff 0 bZ_179_3 = 1 := by
  rw [bZ_179_3, agree179_3 0 (by norm_num)]; decide
private theorem coeff_bZ_179_3_1 : coeff 1 bZ_179_3 = 0 := by
  rw [bZ_179_3, agree179_3 1 (by norm_num)]; decide
private theorem coeff_bZ_179_3_2 : coeff 2 bZ_179_3 = 0 := by
  rw [bZ_179_3, agree179_3 2 (by norm_num)]; decide
private theorem coeff_bZ_179_4_0 : coeff 0 bZ_179_4 = 1 := by
  rw [bZ_179_4, agree179_4 0 (by norm_num)]; decide
private theorem coeff_bZ_179_4_1 : coeff 1 bZ_179_4 = 0 := by
  rw [bZ_179_4, agree179_4 1 (by norm_num)]; decide
private theorem coeff_bZ_179_4_2 : coeff 2 bZ_179_4 = 0 := by
  rw [bZ_179_4, agree179_4 2 (by norm_num)]; decide
private theorem coeff_bZ_179_5_0 : coeff 0 bZ_179_5 = 1 := by
  rw [bZ_179_5, agree179_5 0 (by norm_num)]; decide
private theorem coeff_bZ_179_5_1 : coeff 1 bZ_179_5 = 0 := by
  rw [bZ_179_5, agree179_5 1 (by norm_num)]; decide
private theorem coeff_bZ_179_5_2 : coeff 2 bZ_179_5 = 0 := by
  rw [bZ_179_5, agree179_5 2 (by norm_num)]; decide
private theorem coeff_bZ_179_6_0 : coeff 0 bZ_179_6 = 1 := by
  rw [bZ_179_6, agree179_6 0 (by norm_num)]; decide
private theorem coeff_bZ_179_6_1 : coeff 1 bZ_179_6 = 0 := by
  rw [bZ_179_6, agree179_6 1 (by norm_num)]; decide
private theorem coeff_bZ_179_6_2 : coeff 2 bZ_179_6 = 0 := by
  rw [bZ_179_6, agree179_6 2 (by norm_num)]; decide
private theorem coeff_bZ_179_7_0 : coeff 0 bZ_179_7 = 1 := by
  rw [bZ_179_7, agree179_7 0 (by norm_num)]; decide
private theorem coeff_bZ_179_7_1 : coeff 1 bZ_179_7 = 4 := by
  rw [bZ_179_7, agree179_7 1 (by norm_num)]; decide
private theorem coeff_bZ_179_7_2 : coeff 2 bZ_179_7 = 4 := by
  rw [bZ_179_7, agree179_7 2 (by norm_num)]; decide
private theorem coeff_bZ_179_8_0 : coeff 0 bZ_179_8 = 1 := by
  rw [bZ_179_8, agree179_8 0 (by norm_num)]; decide
private theorem coeff_bZ_179_8_1 : coeff 1 bZ_179_8 = 0 := by
  rw [bZ_179_8, agree179_8 1 (by norm_num)]; decide
private theorem coeff_bZ_179_8_2 : coeff 2 bZ_179_8 = 0 := by
  rw [bZ_179_8, agree179_8 2 (by norm_num)]; decide
private theorem coeff_bZ_179_9_0 : coeff 0 bZ_179_9 = 1 := by
  rw [bZ_179_9, agree179_9 0 (by norm_num)]; decide
private theorem coeff_bZ_179_9_1 : coeff 1 bZ_179_9 = 0 := by
  rw [bZ_179_9, agree179_9 1 (by norm_num)]; decide
private theorem coeff_bZ_179_9_2 : coeff 2 bZ_179_9 = 0 := by
  rw [bZ_179_9, agree179_9 2 (by norm_num)]; decide
private theorem coeff_bZ_179_10_0 : coeff 0 bZ_179_10 = 1 := by
  rw [bZ_179_10, agree179_10 0 (by norm_num)]; decide
private theorem coeff_bZ_179_10_1 : coeff 1 bZ_179_10 = 0 := by
  rw [bZ_179_10, agree179_10 1 (by norm_num)]; decide
private theorem coeff_bZ_179_10_2 : coeff 2 bZ_179_10 = 0 := by
  rw [bZ_179_10, agree179_10 2 (by norm_num)]; decide
private theorem coeff_bZ_179_11_0 : coeff 0 bZ_179_11 = 1 := by
  rw [bZ_179_11, agree179_11 0 (by norm_num)]; decide
private theorem coeff_bZ_179_11_1 : coeff 1 bZ_179_11 = 0 := by
  rw [bZ_179_11, agree179_11 1 (by norm_num)]; decide
private theorem coeff_bZ_179_11_2 : coeff 2 bZ_179_11 = 0 := by
  rw [bZ_179_11, agree179_11 2 (by norm_num)]; decide
private theorem coeff_bZ_179_12_0 : coeff 0 bZ_179_12 = 1 := by
  rw [bZ_179_12, agree179_12 0 (by norm_num)]; decide
private theorem coeff_bZ_179_12_1 : coeff 1 bZ_179_12 = 0 := by
  rw [bZ_179_12, agree179_12 1 (by norm_num)]; decide
private theorem coeff_bZ_179_12_2 : coeff 2 bZ_179_12 = 0 := by
  rw [bZ_179_12, agree179_12 2 (by norm_num)]; decide

theorem coeff_F179_zero : coeff 0 F179 = 0 := by
  rw [F179]
  simp only [map_add, coeff_C_mul, coeff_bZ_179_0_0, coeff_bZ_179_1_0, coeff_bZ_179_2_0, coeff_bZ_179_3_0, coeff_bZ_179_4_0, coeff_bZ_179_6_0, coeff_bZ_179_7_0, coeff_bZ_179_8_0, coeff_bZ_179_9_0, coeff_bZ_179_10_0, coeff_bZ_179_11_0, coeff_bZ_179_12_0]
  norm_num

theorem coeff_F179_one : coeff 1 F179 = 0 := by
  rw [F179]
  simp only [map_add, coeff_C_mul, coeff_bZ_179_0_1, coeff_bZ_179_1_1, coeff_bZ_179_2_1, coeff_bZ_179_3_1, coeff_bZ_179_4_1, coeff_bZ_179_6_1, coeff_bZ_179_7_1, coeff_bZ_179_8_1, coeff_bZ_179_9_1, coeff_bZ_179_10_1, coeff_bZ_179_11_1, coeff_bZ_179_12_1]
  norm_num

theorem coeff_F179_two : coeff 2 F179 = 4 := by
  rw [F179]
  simp only [map_add, coeff_C_mul, coeff_bZ_179_0_2, coeff_bZ_179_1_2, coeff_bZ_179_2_2, coeff_bZ_179_3_2, coeff_bZ_179_4_2, coeff_bZ_179_6_2, coeff_bZ_179_7_2, coeff_bZ_179_8_2, coeff_bZ_179_9_2, coeff_bZ_179_10_2, coeff_bZ_179_11_2, coeff_bZ_179_12_2]
  norm_num

theorem coeff_G179_zero : coeff 0 G179 = 4 := by
  rw [G179]
  simp only [map_add, coeff_C_mul, coeff_bZ_179_0_0, coeff_bZ_179_1_0, coeff_bZ_179_3_0, coeff_bZ_179_5_0, coeff_bZ_179_6_0, coeff_bZ_179_7_0, coeff_bZ_179_8_0, coeff_bZ_179_9_0, coeff_bZ_179_10_0, coeff_bZ_179_11_0, coeff_bZ_179_12_0]
  norm_num

theorem coeff_h179_two : coeff 2 h179 = -32 := by
  rw [h179, map_sub, coeff_mul_two, coeff_mul_two,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    coeff_F179_zero, coeff_F179_one, coeff_F179_two, coeff_G179_zero]
  norm_num

theorem coeff_phi179_eq (m : ℕ) :
    ((coeff m phi179 : ℤ) : ℂ) = 2 * (qExpansion 1 cusp179).coeff m := by
  rw [phi179]
  simp only [map_add, coeff_C_mul, coeff_thetaZ]
  rw [qExpansion_cusp179_coeff]
  push_cast
  ring

end TauTrack.Level179
