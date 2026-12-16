/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.Newform139
import TauTrack.Level139.X0139_Raw
import TauTrack.BSDLadder.ThetaParam

/-!
# `X₀(139)` covers `139a1`: weight-2 parametrization and weight-12 Weierstrass identity
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level139

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT cartier_theta_eq)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge

theorem agreeX0_139 : ∀ k < 14, AgreeTo 140 (thetaZ (lat139 k)) (zN (shX0_139 k)) := by
  intro k hk n hn
  have htake (l : List ℕ) : zN (l.take 141) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 141)]
  simpa [shX0_139, htake] using agree139_sturm k hk n (by omega)

/-! ## Basis elements and integral series -/

noncomputable def bZ_139_0 : ℤ⟦X⟧ := thetaZ g139_0
noncomputable def bZ_139_2 : ℤ⟦X⟧ := thetaZ g139_2
noncomputable def bZ_139_3 : ℤ⟦X⟧ := thetaZ g139_3
noncomputable def bZ_139_4 : ℤ⟦X⟧ := thetaZ g139_4
noncomputable def bZ_139_5 : ℤ⟦X⟧ := thetaZ g139_5
noncomputable def bZ_139_6 : ℤ⟦X⟧ := thetaZ g139_6
noncomputable def bZ_139_7 : ℤ⟦X⟧ := thetaZ g139_7
noncomputable def bZ_139_8 : ℤ⟦X⟧ := thetaZ g139_8
noncomputable def bZ_139_9 : ℤ⟦X⟧ := thetaZ g139_9

noncomputable def phi139 : ℤ⟦X⟧ := (((((C 1 * thetaZ g139_0) + C (-1) * thetaZ g139_1) + C 1 * thetaZ g139_2) + C (-1) * thetaZ g139_3) + C (-1) * thetaZ g139_4) + C 1 * thetaZ g139_5
noncomputable def F139 : ℤ⟦X⟧ := ((((((((C 4 * bZ_139_0) + C 4 * bZ_139_2) + C 2 * bZ_139_3) + C (-2) * bZ_139_4) + C (-8) * bZ_139_5) + C (-2) * bZ_139_6) + C 1 * bZ_139_7) + C (-1) * bZ_139_8) + C 2 * bZ_139_9
noncomputable def G139 : ℤ⟦X⟧ := ((((((((C (-4) * bZ_139_0) + C (-4) * bZ_139_2) + C (-6) * bZ_139_3) + C 10 * bZ_139_4) + C 12 * bZ_139_5) + C 1 * bZ_139_6) + C (-1) * bZ_139_7) + C (-3) * bZ_139_8) + C (-1) * bZ_139_9
noncomputable def h139 : ℤ⟦X⟧ := F139 * Szpiro.Cartier.theta G139 - G139 * Szpiro.Cartier.theta F139
noncomputable def inner139 : ℤ⟦X⟧ :=
  4 * G139 ^ 3 + C 5 * G139 ^ 2 * F139 + C (-12) * G139 * F139 ^ 2 + C (-16) * F139 ^ 3

private theorem cert_thX0_139 {k : ℕ} (hk : k < 14) :
    Cert BBx0_139 140 (thetaZ (lat139 k)) (Ex0_139 k) (Mx0_139 k) :=
  cert_of_agree_pure BBx0_139 (agreeX0_139 k hk) (length_shX0_139 k hk)

private theorem cert_dthX0_139 {k : ℕ} (hk : k < 14) :
    Cert BBx0_139 140 (Szpiro.Cartier.theta (thetaZ (lat139 k))) (DEx0_139 k) (DMx0_139 k) :=
  cert_theta_of_agree_pure BBx0_139 (agreeX0_139 k hk) (length_shX0_139 k hk)

private theorem cert_b_139_0 : Cert BBx0_139 140 bZ_139_0 eB_139_0 mB_139_0 := cert_thX0_139 (k := 0) (by decide)
private theorem cert_db_139_0 : Cert BBx0_139 140 (Szpiro.Cartier.theta bZ_139_0) deB_139_0 dmB_139_0 := cert_dthX0_139 (k := 0) (by decide)
private theorem cert_b_139_2 : Cert BBx0_139 140 bZ_139_2 eB_139_2 mB_139_2 := cert_thX0_139 (k := 2) (by decide)
private theorem cert_db_139_2 : Cert BBx0_139 140 (Szpiro.Cartier.theta bZ_139_2) deB_139_2 dmB_139_2 := cert_dthX0_139 (k := 2) (by decide)
private theorem cert_b_139_3 : Cert BBx0_139 140 bZ_139_3 eB_139_3 mB_139_3 := cert_thX0_139 (k := 3) (by decide)
private theorem cert_db_139_3 : Cert BBx0_139 140 (Szpiro.Cartier.theta bZ_139_3) deB_139_3 dmB_139_3 := cert_dthX0_139 (k := 3) (by decide)
private theorem cert_b_139_4 : Cert BBx0_139 140 bZ_139_4 eB_139_4 mB_139_4 := cert_thX0_139 (k := 4) (by decide)
private theorem cert_db_139_4 : Cert BBx0_139 140 (Szpiro.Cartier.theta bZ_139_4) deB_139_4 dmB_139_4 := cert_dthX0_139 (k := 4) (by decide)
private theorem cert_b_139_5 : Cert BBx0_139 140 bZ_139_5 eB_139_5 mB_139_5 := cert_thX0_139 (k := 5) (by decide)
private theorem cert_db_139_5 : Cert BBx0_139 140 (Szpiro.Cartier.theta bZ_139_5) deB_139_5 dmB_139_5 := cert_dthX0_139 (k := 5) (by decide)
private theorem cert_b_139_6 : Cert BBx0_139 140 bZ_139_6 eB_139_6 mB_139_6 := cert_thX0_139 (k := 6) (by decide)
private theorem cert_db_139_6 : Cert BBx0_139 140 (Szpiro.Cartier.theta bZ_139_6) deB_139_6 dmB_139_6 := cert_dthX0_139 (k := 6) (by decide)
private theorem cert_b_139_7 : Cert BBx0_139 140 bZ_139_7 eB_139_7 mB_139_7 := cert_thX0_139 (k := 7) (by decide)
private theorem cert_db_139_7 : Cert BBx0_139 140 (Szpiro.Cartier.theta bZ_139_7) deB_139_7 dmB_139_7 := cert_dthX0_139 (k := 7) (by decide)
private theorem cert_b_139_8 : Cert BBx0_139 140 bZ_139_8 eB_139_8 mB_139_8 := cert_thX0_139 (k := 8) (by decide)
private theorem cert_db_139_8 : Cert BBx0_139 140 (Szpiro.Cartier.theta bZ_139_8) deB_139_8 dmB_139_8 := cert_dthX0_139 (k := 8) (by decide)
private theorem cert_b_139_9 : Cert BBx0_139 140 bZ_139_9 eB_139_9 mB_139_9 := cert_thX0_139 (k := 9) (by decide)
private theorem cert_db_139_9 : Cert BBx0_139 140 (Szpiro.Cartier.theta bZ_139_9) deB_139_9 dmB_139_9 := cert_dthX0_139 (k := 9) (by decide)

private theorem cert_cmul_pos {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C c * f) (c * e) (c * m) := by
  simpa only [abs_of_nonneg hc] using h.C_mul c

private theorem cert_cmul_neg {B : ℤ} {M : ℕ} {f : ℤ⟦X⟧} {e m : ℤ}
    (h : Cert B M f e m) (c : ℤ) (hc : 0 ≤ c) :
    Cert B M (C (-c) * f) ((-c) * e) (c * m) := by
  simpa only [abs_neg, abs_of_nonneg hc] using h.C_mul (-c)

private theorem cert_S139 :
    Cert BBx0_139 140 (4 * h139 ^ 2 - phi139 ^ 2 * (F139 * inner139)) eS_139 mS_139 := by
  have hF : Cert BBx0_139 140 F139 eF_139 mF_139 :=
    cert_mod_eq ((((((((((cert_cmul_pos (cert_b_139_0) 4 (Int.natCast_nonneg 4))).add (cert_cmul_pos (cert_b_139_2) 4 (Int.natCast_nonneg 4))).add (cert_cmul_pos (cert_b_139_3) 2 (Int.natCast_nonneg 2))).add (cert_cmul_neg (cert_b_139_4) 2 (Int.natCast_nonneg 2))).add (cert_cmul_neg (cert_b_139_5) 8 (Int.natCast_nonneg 8))).add (cert_cmul_neg (cert_b_139_6) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_b_139_7) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_b_139_8) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_b_139_9) 2 (Int.natCast_nonneg 2)))
  have hG : Cert BBx0_139 140 G139 eG_139 mG_139 :=
    cert_mod_eq ((((((((((cert_cmul_neg (cert_b_139_0) 4 (Int.natCast_nonneg 4))).add (cert_cmul_neg (cert_b_139_2) 4 (Int.natCast_nonneg 4))).add (cert_cmul_neg (cert_b_139_3) 6 (Int.natCast_nonneg 6))).add (cert_cmul_pos (cert_b_139_4) 10 (Int.natCast_nonneg 10))).add (cert_cmul_pos (cert_b_139_5) 12 (Int.natCast_nonneg 12))).add (cert_cmul_pos (cert_b_139_6) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_b_139_7) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_b_139_8) 3 (Int.natCast_nonneg 3))).add (cert_cmul_neg (cert_b_139_9) 1 (Int.natCast_nonneg 1)))
  have hDF : Cert BBx0_139 140 (Szpiro.Cartier.theta F139) deF_139 dmF_139 := by
    rw [F139]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq ((((((((((cert_cmul_pos (cert_db_139_0) 4 (Int.natCast_nonneg 4))).add (cert_cmul_pos (cert_db_139_2) 4 (Int.natCast_nonneg 4))).add (cert_cmul_pos (cert_db_139_3) 2 (Int.natCast_nonneg 2))).add (cert_cmul_neg (cert_db_139_4) 2 (Int.natCast_nonneg 2))).add (cert_cmul_neg (cert_db_139_5) 8 (Int.natCast_nonneg 8))).add (cert_cmul_neg (cert_db_139_6) 2 (Int.natCast_nonneg 2))).add (cert_cmul_pos (cert_db_139_7) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_db_139_8) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_db_139_9) 2 (Int.natCast_nonneg 2)))
  have hDG : Cert BBx0_139 140 (Szpiro.Cartier.theta G139) deG_139 dmG_139 := by
    rw [G139]; simp only [Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul]
    exact cert_mod_eq ((((((((((cert_cmul_neg (cert_db_139_0) 4 (Int.natCast_nonneg 4))).add (cert_cmul_neg (cert_db_139_2) 4 (Int.natCast_nonneg 4))).add (cert_cmul_neg (cert_db_139_3) 6 (Int.natCast_nonneg 6))).add (cert_cmul_pos (cert_db_139_4) 10 (Int.natCast_nonneg 10))).add (cert_cmul_pos (cert_db_139_5) 12 (Int.natCast_nonneg 12))).add (cert_cmul_pos (cert_db_139_6) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_db_139_7) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_db_139_8) 3 (Int.natCast_nonneg 3))).add (cert_cmul_neg (cert_db_139_9) 1 (Int.natCast_nonneg 1)))
  have hH : Cert BBx0_139 140 h139 eH_139 mH_139 :=
    cert_mod_eq ((cert_mul_modP hF hDG).sub (cert_mul_modP hG hDF))
  have hP : Cert BBx0_139 140 phi139 ePhi_139 mPhi_139 :=
    cert_mod_eq (((((((cert_cmul_pos (cert_thX0_139 (k := 0) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_139 (k := 1) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_139 (k := 2) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_139 (k := 3) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_neg (cert_thX0_139 (k := 4) (by decide)) 1 (Int.natCast_nonneg 1))).add (cert_cmul_pos (cert_thX0_139 (k := 5) (by decide)) 1 (Int.natCast_nonneg 1)))
  have hG2 : Cert BBx0_139 140 (G139 * G139) eG2_139 mG2_139 := cert_mul_modP hG hG
  have hF2 : Cert BBx0_139 140 (F139 * F139) eF2_139 mF2_139 := cert_mul_modP hF hF
  have h1 := (cert_cmul_pos (cert_mul_modP hG2 hG) 4 (Int.natCast_nonneg 4))
  have h2 := (cert_cmul_pos (cert_mul_modP hG2 hF) 5 (Int.natCast_nonneg 5))
  have h3 := (cert_cmul_neg (cert_mul_modP hG hF2) 12 (Int.natCast_nonneg 12))
  have h4 := (cert_cmul_neg (cert_mul_modP hF2 hF) 16 (Int.natCast_nonneg 16))
  have hI : Cert BBx0_139 140 inner139 eI_139 mI_139 := by
    have h := cert_mod_eq (((h1.add h2).add h3).add h4)
    have heq : C 4 * (G139 * G139 * G139) + C 5 * (G139 * G139 * F139) +
        C (-12) * (G139 * (F139 * F139)) + C (-16) * (F139 * F139 * F139) = inner139 := by
      rw [inner139]; simp only [map_ofNat]; ring
    rwa [heq] at h
  have hS : C 4 * (h139 * h139) - (phi139 * phi139) * (F139 * inner139) =
      4 * h139 ^ 2 - phi139 ^ 2 * (F139 * inner139) := by simp only [map_ofNat]; ring
  rw [← hS]
  exact ((cert_cmul_pos (cert_mul_modP hH hH) 4 (Int.natCast_nonneg 4))).sub (cert_mul_modP (cert_mul_modP hP hP) (cert_mul_modP hF hI))

theorem coeffs139 : ∀ n ≤ 140,
    coeff n (4 * h139 ^ 2) = coeff n (phi139 ^ 2 * (F139 * inner139)) := by
  intro n hn
  have h := cert_S139.coeff_eq_zero eS_139_mod mS_139_lt n hn
  rw [map_sub, sub_eq_zero] at h
  exact h

/-! ## Modular forms on `Γ₀(139)` and Sturm's bound -/

noncomputable section Forms

def bMF_139_0 : ModularForm (Γ 139) 2 := g139_0.thetaForm
def bMF_139_2 : ModularForm (Γ 139) 2 := g139_2.thetaForm
def bMF_139_3 : ModularForm (Γ 139) 2 := g139_3.thetaForm
def bMF_139_4 : ModularForm (Γ 139) 2 := g139_4.thetaForm
def bMF_139_5 : ModularForm (Γ 139) 2 := g139_5.thetaForm
def bMF_139_6 : ModularForm (Γ 139) 2 := g139_6.thetaForm
def bMF_139_7 : ModularForm (Γ 139) 2 := g139_7.thetaForm
def bMF_139_8 : ModularForm (Γ 139) 2 := g139_8.thetaForm
def bMF_139_9 : ModularForm (Γ 139) 2 := g139_9.thetaForm

theorem map_bZ_139_0 : PowerSeries.map (Int.castRingHom ℂ) bZ_139_0 = qExpansion 1 bMF_139_0 := map_thetaZ g139_0
theorem map_bZ_139_2 : PowerSeries.map (Int.castRingHom ℂ) bZ_139_2 = qExpansion 1 bMF_139_2 := map_thetaZ g139_2
theorem map_bZ_139_3 : PowerSeries.map (Int.castRingHom ℂ) bZ_139_3 = qExpansion 1 bMF_139_3 := map_thetaZ g139_3
theorem map_bZ_139_4 : PowerSeries.map (Int.castRingHom ℂ) bZ_139_4 = qExpansion 1 bMF_139_4 := map_thetaZ g139_4
theorem map_bZ_139_5 : PowerSeries.map (Int.castRingHom ℂ) bZ_139_5 = qExpansion 1 bMF_139_5 := map_thetaZ g139_5
theorem map_bZ_139_6 : PowerSeries.map (Int.castRingHom ℂ) bZ_139_6 = qExpansion 1 bMF_139_6 := map_thetaZ g139_6
theorem map_bZ_139_7 : PowerSeries.map (Int.castRingHom ℂ) bZ_139_7 = qExpansion 1 bMF_139_7 := map_thetaZ g139_7
theorem map_bZ_139_8 : PowerSeries.map (Int.castRingHom ℂ) bZ_139_8 = qExpansion 1 bMF_139_8 := map_thetaZ g139_8
theorem map_bZ_139_9 : PowerSeries.map (Int.castRingHom ℂ) bZ_139_9 = qExpansion 1 bMF_139_9 := map_thetaZ g139_9

def F139MF : ModularForm (Γ 139) 2 := (((((((((4 : ℂ) • bMF_139_0) + (4 : ℂ) • bMF_139_2) + (2 : ℂ) • bMF_139_3) + ((-2) : ℂ) • bMF_139_4) + ((-8) : ℂ) • bMF_139_5) + ((-2) : ℂ) • bMF_139_6) + (1 : ℂ) • bMF_139_7) + ((-1) : ℂ) • bMF_139_8) + (2 : ℂ) • bMF_139_9
def G139MF : ModularForm (Γ 139) 2 := ((((((((((-4) : ℂ) • bMF_139_0) + ((-4) : ℂ) • bMF_139_2) + ((-6) : ℂ) • bMF_139_3) + (10 : ℂ) • bMF_139_4) + (12 : ℂ) • bMF_139_5) + (1 : ℂ) • bMF_139_6) + ((-1) : ℂ) • bMF_139_7) + ((-3) : ℂ) • bMF_139_8) + ((-1) : ℂ) • bMF_139_9
def phi139MF : ModularForm (Γ 139) 2 := ((((((1 : ℂ) • g139_0.thetaForm) + ((-1) : ℂ) • g139_1.thetaForm) + (1 : ℂ) • g139_2.thetaForm) + ((-1) : ℂ) • g139_3.thetaForm) + ((-1) : ℂ) • g139_4.thetaForm) + (1 : ℂ) • g139_5.thetaForm

theorem coe_phi139MF (τ : ℍ) : phi139MF τ = 2 * cusp139 τ := by
  change ((1 : ℂ) * g139_0.thetaForm τ + ((-1) : ℂ) * g139_1.thetaForm τ + (1 : ℂ) * g139_2.thetaForm τ + ((-1) : ℂ) * g139_3.thetaForm τ + ((-1) : ℂ) * g139_4.thetaForm τ + (1 : ℂ) * g139_5.thetaForm τ) =
    2 * (((1 / 2 : ℂ) * (g139_0.thetaForm τ - g139_5.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g139_1.thetaForm τ - g139_5.thetaForm τ)) + ((1 / 2 : ℂ) * (g139_2.thetaForm τ - g139_5.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g139_3.thetaForm τ - g139_5.thetaForm τ)) + ((-1) : ℂ) * ((1 / 2 : ℂ) * (g139_4.thetaForm τ - g139_5.thetaForm τ)))
  ring

theorem map_F139 : PowerSeries.map (Int.castRingHom ℂ) F139 = qExpansion 1 F139MF := by
  rw [F139, qExpansion_eq_qExpansionAt F139MF, F139MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_139_0, map_bZ_139_2, map_bZ_139_3, map_bZ_139_4, map_bZ_139_5, map_bZ_139_6, map_bZ_139_7, map_bZ_139_8, map_bZ_139_9]
  simp

theorem map_G139 : PowerSeries.map (Int.castRingHom ℂ) G139 = qExpansion 1 G139MF := by
  rw [G139, qExpansion_eq_qExpansionAt G139MF, G139MF]
  simp only [map_add, map_mul, map_C, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul,
    map_bZ_139_0, map_bZ_139_2, map_bZ_139_3, map_bZ_139_4, map_bZ_139_5, map_bZ_139_6, map_bZ_139_7, map_bZ_139_8, map_bZ_139_9]
  simp

theorem map_phi139 : PowerSeries.map (Int.castRingHom ℂ) phi139 = qExpansion 1 phi139MF := by
  rw [phi139, qExpansion_eq_qExpansionAt phi139MF, phi139MF]
  simp only [map_add, map_mul, map_C, map_smul, map_thetaZ, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

def h139MF : ModularForm (Γ 139) 6 :=
  ModularForm.mcast (by norm_num) (F139MF.mul (Derivative.serreDerivativeMF 2 G139MF Γ_le)) -
    ModularForm.mcast (by norm_num) (G139MF.mul (Derivative.serreDerivativeMF 2 F139MF Γ_le))

open Derivative in
theorem coe_h139MF : ⇑h139MF = ⇑F139MF * D ⇑G139MF - ⇑G139MF * D ⇑F139MF := by
  funext τ
  simp only [h139MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change F139MF τ * serreDerivative 2 G139MF τ - G139MF τ * serreDerivative 2 F139MF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_h139MF : qExpansion 1 h139MF =
    qExpansion 1 F139MF * TauTrack.theta (qExpansion 1 G139MF) -
      qExpansion 1 G139MF * TauTrack.theta (qExpansion 1 F139MF) := by
  have hf := isQNice F139MF
  have hg := isQNice G139MF
  rw [coe_h139MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_h139 : PowerSeries.map (Int.castRingHom ℂ) h139 = qExpansion 1 h139MF := by
  rw [h139, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F139, map_G139, qExpansion_h139MF, cartier_theta_eq, cartier_theta_eq]

def i139MF : ModularForm (Γ 139) 6 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (G139MF.mul (G139MF.mul G139MF)) +
    (5 : ℂ) • ModularForm.mcast (by norm_num) ((G139MF.mul G139MF).mul F139MF) +
    ((-12) : ℂ) • ModularForm.mcast (by norm_num) (G139MF.mul (F139MF.mul F139MF)) +
    ((-16) : ℂ) • ModularForm.mcast (by norm_num) (F139MF.mul (F139MF.mul F139MF))

def lhs12_139 : ModularForm (Γ 139) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (h139MF.mul h139MF)

def rhs12_139 : ModularForm (Γ 139) 12 :=
  ModularForm.mcast (by norm_num) ((phi139MF.mul phi139MF).mul (F139MF.mul i139MF))

theorem qExpansion_lhs12_139 :
    qExpansion 1 lhs12_139 = PowerSeries.map (Int.castRingHom ℂ) (4 * h139 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs12_139, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_h139, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_i139MF :
    qExpansion 1 i139MF = PowerSeries.map (Int.castRingHom ℂ) inner139 := by
  rw [qExpansion_eq_qExpansionAt, i139MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]
  simp only [inner139, map_mul, map_add, map_pow, map_neg, map_ofNat, map_F139, map_G139]
  ring

theorem qExpansion_rhs12_139 :
    qExpansion 1 rhs12_139 = PowerSeries.map (Int.castRingHom ℂ) (phi139 ^ 2 * (F139 * inner139)) := by
  rw [rhs12_139, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',
    qExpansion_mul', qExpansion_i139MF, map_mul, map_mul, map_pow, map_phi139, map_F139]
  ring

/-- **The weight-12 Weierstrass identity in `M_12(Γ₀(139))`** (Sturm bound 140). -/
theorem sturm12_139 : lhs12_139 = rhs12_139 := by
  have hw : (Γ 139).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 139
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_139] at hi
  have hiM : i ≤ 140 := by simpa using hi
  rw [hw, qExpansion_lhs12_139, qExpansion_rhs12_139, coeff_map, coeff_map, coeffs139 i hiM]

/-- **The weight-12 Weierstrass identity in `ℤ⟦q⟧`.** -/
theorem rel139 :
    4 * (F139 * Szpiro.Cartier.theta G139 - G139 * Szpiro.Cartier.theta F139) ^ 2 =
      phi139 ^ 2 * (F139 * (4 * G139 ^ 3 + C 5 * G139 ^ 2 * F139 +
        C (-12) * G139 * F139 ^ 2 + C (-16) * F139 ^ 3)) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  change PowerSeries.map (Int.castRingHom ℂ) (4 * h139 ^ 2) =
    PowerSeries.map (Int.castRingHom ℂ) (phi139 ^ 2 * (F139 * inner139))
  rw [← qExpansion_lhs12_139, ← qExpansion_rhs12_139, sturm12_139]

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

private theorem coeff_bZ_139_0_0 : coeff 0 bZ_139_0 = 1 := by
  rw [bZ_139_0, agree139_0 0 (by norm_num)]; decide
private theorem coeff_bZ_139_0_1 : coeff 1 bZ_139_0 = 2 := by
  rw [bZ_139_0, agree139_0 1 (by norm_num)]; decide
private theorem coeff_bZ_139_0_2 : coeff 2 bZ_139_0 = 0 := by
  rw [bZ_139_0, agree139_0 2 (by norm_num)]; decide
private theorem coeff_bZ_139_2_0 : coeff 0 bZ_139_2 = 1 := by
  rw [bZ_139_2, agree139_2 0 (by norm_num)]; decide
private theorem coeff_bZ_139_2_1 : coeff 1 bZ_139_2 = 0 := by
  rw [bZ_139_2, agree139_2 1 (by norm_num)]; decide
private theorem coeff_bZ_139_2_2 : coeff 2 bZ_139_2 = 2 := by
  rw [bZ_139_2, agree139_2 2 (by norm_num)]; decide
private theorem coeff_bZ_139_3_0 : coeff 0 bZ_139_3 = 1 := by
  rw [bZ_139_3, agree139_3 0 (by norm_num)]; decide
private theorem coeff_bZ_139_3_1 : coeff 1 bZ_139_3 = 0 := by
  rw [bZ_139_3, agree139_3 1 (by norm_num)]; decide
private theorem coeff_bZ_139_3_2 : coeff 2 bZ_139_3 = 0 := by
  rw [bZ_139_3, agree139_3 2 (by norm_num)]; decide
private theorem coeff_bZ_139_4_0 : coeff 0 bZ_139_4 = 1 := by
  rw [bZ_139_4, agree139_4 0 (by norm_num)]; decide
private theorem coeff_bZ_139_4_1 : coeff 1 bZ_139_4 = 0 := by
  rw [bZ_139_4, agree139_4 1 (by norm_num)]; decide
private theorem coeff_bZ_139_4_2 : coeff 2 bZ_139_4 = 0 := by
  rw [bZ_139_4, agree139_4 2 (by norm_num)]; decide
private theorem coeff_bZ_139_5_0 : coeff 0 bZ_139_5 = 1 := by
  rw [bZ_139_5, agree139_5 0 (by norm_num)]; decide
private theorem coeff_bZ_139_5_1 : coeff 1 bZ_139_5 = 0 := by
  rw [bZ_139_5, agree139_5 1 (by norm_num)]; decide
private theorem coeff_bZ_139_5_2 : coeff 2 bZ_139_5 = 0 := by
  rw [bZ_139_5, agree139_5 2 (by norm_num)]; decide
private theorem coeff_bZ_139_6_0 : coeff 0 bZ_139_6 = 1 := by
  rw [bZ_139_6, agree139_6 0 (by norm_num)]; decide
private theorem coeff_bZ_139_6_1 : coeff 1 bZ_139_6 = 4 := by
  rw [bZ_139_6, agree139_6 1 (by norm_num)]; decide
private theorem coeff_bZ_139_6_2 : coeff 2 bZ_139_6 = 4 := by
  rw [bZ_139_6, agree139_6 2 (by norm_num)]; decide
private theorem coeff_bZ_139_7_0 : coeff 0 bZ_139_7 = 1 := by
  rw [bZ_139_7, agree139_7 0 (by norm_num)]; decide
private theorem coeff_bZ_139_7_1 : coeff 1 bZ_139_7 = 0 := by
  rw [bZ_139_7, agree139_7 1 (by norm_num)]; decide
private theorem coeff_bZ_139_7_2 : coeff 2 bZ_139_7 = 4 := by
  rw [bZ_139_7, agree139_7 2 (by norm_num)]; decide
private theorem coeff_bZ_139_8_0 : coeff 0 bZ_139_8 = 1 := by
  rw [bZ_139_8, agree139_8 0 (by norm_num)]; decide
private theorem coeff_bZ_139_8_1 : coeff 1 bZ_139_8 = 0 := by
  rw [bZ_139_8, agree139_8 1 (by norm_num)]; decide
private theorem coeff_bZ_139_8_2 : coeff 2 bZ_139_8 = 0 := by
  rw [bZ_139_8, agree139_8 2 (by norm_num)]; decide
private theorem coeff_bZ_139_9_0 : coeff 0 bZ_139_9 = 1 := by
  rw [bZ_139_9, agree139_9 0 (by norm_num)]; decide
private theorem coeff_bZ_139_9_1 : coeff 1 bZ_139_9 = 0 := by
  rw [bZ_139_9, agree139_9 1 (by norm_num)]; decide
private theorem coeff_bZ_139_9_2 : coeff 2 bZ_139_9 = 0 := by
  rw [bZ_139_9, agree139_9 2 (by norm_num)]; decide

theorem coeff_F139_zero : coeff 0 F139 = 0 := by
  rw [F139]
  simp only [map_add, coeff_C_mul, coeff_bZ_139_0_0, coeff_bZ_139_2_0, coeff_bZ_139_3_0, coeff_bZ_139_4_0, coeff_bZ_139_5_0, coeff_bZ_139_6_0, coeff_bZ_139_7_0, coeff_bZ_139_8_0, coeff_bZ_139_9_0]
  norm_num

theorem coeff_F139_one : coeff 1 F139 = 0 := by
  rw [F139]
  simp only [map_add, coeff_C_mul, coeff_bZ_139_0_1, coeff_bZ_139_2_1, coeff_bZ_139_3_1, coeff_bZ_139_4_1, coeff_bZ_139_5_1, coeff_bZ_139_6_1, coeff_bZ_139_7_1, coeff_bZ_139_8_1, coeff_bZ_139_9_1]
  norm_num

theorem coeff_F139_two : coeff 2 F139 = 4 := by
  rw [F139]
  simp only [map_add, coeff_C_mul, coeff_bZ_139_0_2, coeff_bZ_139_2_2, coeff_bZ_139_3_2, coeff_bZ_139_4_2, coeff_bZ_139_5_2, coeff_bZ_139_6_2, coeff_bZ_139_7_2, coeff_bZ_139_8_2, coeff_bZ_139_9_2]
  norm_num

theorem coeff_G139_zero : coeff 0 G139 = 4 := by
  rw [G139]
  simp only [map_add, coeff_C_mul, coeff_bZ_139_0_0, coeff_bZ_139_2_0, coeff_bZ_139_3_0, coeff_bZ_139_4_0, coeff_bZ_139_5_0, coeff_bZ_139_6_0, coeff_bZ_139_7_0, coeff_bZ_139_8_0, coeff_bZ_139_9_0]
  norm_num

theorem coeff_h139_two : coeff 2 h139 = -32 := by
  rw [h139, map_sub, coeff_mul_two, coeff_mul_two,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    coeff_F139_zero, coeff_F139_one, coeff_F139_two, coeff_G139_zero]
  norm_num

theorem coeff_phi139_eq (m : ℕ) :
    ((coeff m phi139 : ℤ) : ℂ) = 2 * (qExpansion 1 cusp139).coeff m := by
  rw [phi139]
  simp only [map_add, coeff_C_mul, coeff_thetaZ]
  rw [qExpansion_cusp139_coeff]
  push_cast
  ring

end TauTrack.Level139
