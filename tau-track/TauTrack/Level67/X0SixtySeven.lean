/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level67.Newform67
public import TauTrack.BSDLadder.ThetaParam
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.NumberTheory.ModularForms.QExpansion
import all Mathlib.RingTheory.PowerSeries.Basic
import all TauTrack.BSDLadder.KroneckerTheta
import all TauTrack.BSDLadder.X0ThirtySevenCurve
import all TauTrack.Level67.Lattices67
import Aesop.Search.Queue

/-!
# `X₀(67)` covers 67a1: weight-4 theta parametrization and weight-20 Weierstrass identity

Let `θ_j = Σ r_j(2m) qᵐ ∈ ℤ⟦q⟧` (`j = 0, …, 5`) be the theta series of the six level-67
quaternion lattices (`Lattices67.lean`, `Theta67.lean`):

* `φ₆₇ = −2θ₁ + θ₃ + θ₅ = 4 f₆₇` (weight 2);
* `F₆₇ = 6θ₀² − 12θ₀θ₁ − 2θ₀θ₃ − 6θ₀θ₅ + 6θ₁² + 2θ₁θ₃ + 6θ₁θ₅ = 32 q³ + 64 q⁴ + ⋯` (weight 4);
* `G₆₇ = −20θ₀² + 27θ₀θ₁ − 4θ₀θ₂ − 2θ₀θ₃ + 4θ₀θ₄ + 15θ₀θ₅ − 7θ₁² − 4θ₁θ₃ − 9θ₁θ₅`
  `+ 4θ₂² − 2θ₂θ₃ − 4θ₂θ₄ + 2θ₂θ₅ = 32 q − 128 q⁴ + ⋯` (weight 4), with `x = G₆₇ / F₆₇`.

With `θ = q d/dq`, `h₆₇ = F₆₇ · θG₆₇ − G₆₇ · θF₆₇` (weight 10), and
`I₆₇ = 4 G₆₇³ + 4 G₆₇² F₆₇ − 48 G₆₇ F₆₇² − 83 F₆₇³` (weight 12; the cubic of
`67a1 : y² + y = x³ + x² − 12x − 21`, `b₂ = 4`, `2b₄ = −48`, `b₆ = −83`):

* `sturm20_67`: **`16 h₆₇² = φ₆₇² · F₆₇ · I₆₇`** in `M₂₀(Γ₀(67))`, from a Kronecker
  certificate up to Sturm's bound `⌊20 · 68 / 12⌋ = 113` at base `2¹⁶⁰`.
* `rel67`: the same weight-20 identity in `ℤ⟦q⟧`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level67

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT cartier_theta_eq)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)

/-! ## Truncated shell tables up to `q^113` -/

/-- Truncated shell table of `lat67 k` up to `q^113` (`length = 114`). -/
def sh67_113 (k : ℕ) : List ℕ := (sh67 k).take 114

theorem agree67_113 : ∀ k < 6, AgreeTo 113 (thetaZ (lat67 k)) (zN (sh67_113 k)) := by
  intro k hk n hn
  have htake (l : List ℕ) : zN (l.take 114) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 114)]
  simpa [sh67_113, htake] using agree67_all k hk n (by omega)

set_option maxRecDepth 100000 in
theorem length_sh67_113 : ∀ k < 6, (sh67_113 k).length = 114 := by decide +kernel

/-! ## Integral series -/

/-- `φ₆₇ = −2θ₁ + θ₃ + θ₅ = 4 f₆₇` in `ℤ⟦q⟧`. -/
noncomputable def phi67 : ℤ⟦X⟧ :=
  C (-2) * thetaZ g67_1 + thetaZ g67_3 + thetaZ g67_5

/-- `F₆₇ = 6θ₀² − 12θ₀θ₁ − 2θ₀θ₃ − 6θ₀θ₅ + 6θ₁² + 2θ₁θ₃ + 6θ₁θ₅ = 32 q³ + 64 q⁴ + ⋯`. -/
noncomputable def F67 : ℤ⟦X⟧ :=
  C 6 * (thetaZ g67_0 * thetaZ g67_0) + C (-12) * (thetaZ g67_0 * thetaZ g67_1) +
    C (-2) * (thetaZ g67_0 * thetaZ g67_3) + C (-6) * (thetaZ g67_0 * thetaZ g67_5) +
    C 6 * (thetaZ g67_1 * thetaZ g67_1) + C 2 * (thetaZ g67_1 * thetaZ g67_3) +
    C 6 * (thetaZ g67_1 * thetaZ g67_5)

/-- `G₆₇ = −20θ₀² + 27θ₀θ₁ − ⋯ + 2θ₂θ₅ = 32 q − 128 q⁴ + ⋯`. -/
noncomputable def G67 : ℤ⟦X⟧ :=
  C (-20) * (thetaZ g67_0 * thetaZ g67_0) + C 27 * (thetaZ g67_0 * thetaZ g67_1) +
    C (-4) * (thetaZ g67_0 * thetaZ g67_2) + C (-2) * (thetaZ g67_0 * thetaZ g67_3) +
    C 4 * (thetaZ g67_0 * thetaZ g67_4) + C 15 * (thetaZ g67_0 * thetaZ g67_5) +
    C (-7) * (thetaZ g67_1 * thetaZ g67_1) + C (-4) * (thetaZ g67_1 * thetaZ g67_3) +
    C (-9) * (thetaZ g67_1 * thetaZ g67_5) + C 4 * (thetaZ g67_2 * thetaZ g67_2) +
    C (-2) * (thetaZ g67_2 * thetaZ g67_3) + C (-4) * (thetaZ g67_2 * thetaZ g67_4) +
    C 2 * (thetaZ g67_2 * thetaZ g67_5)

/-- `h₆₇ = F₆₇ · θG₆₇ − G₆₇ · θF₆₇` in `ℤ⟦q⟧`. -/
noncomputable def h67 : ℤ⟦X⟧ :=
  F67 * Szpiro.Cartier.theta G67 - G67 * Szpiro.Cartier.theta F67

/-- `I₆₇ = 4 G₆₇³ + 4 G₆₇² F₆₇ − 48 G₆₇ F₆₇² − 83 F₆₇³` in `ℤ⟦q⟧`. -/
noncomputable def inner67 : ℤ⟦X⟧ :=
  4 * G67 ^ 3 + C 4 * G67 ^ 2 * F67 + C (-48) * G67 * F67 ^ 2 + C (-83) * F67 ^ 3

/-! ## Kronecker certificate up to `q^113` at base `2¹⁶⁰` -/

/-- Evaluation base `2¹⁶⁰` for the weight-20 Kronecker certificate. -/
def BB67 : ℤ := 2 ^ 160

def E67 (k : ℕ) : ℤ := packI BB67 (sh67_113 k)
def Mn67 (k : ℕ) : ℤ := packI 1 (sh67_113 k)
def DE67 (k : ℕ) : ℤ := packD BB67 0 (sh67_113 k)
def DM67 (k : ℕ) : ℤ := packD 1 0 (sh67_113 k)

def eP67 (i j : ℕ) : ℤ := E67 i * E67 j
def mP67 (i j : ℕ) : ℤ := Mn67 i * Mn67 j
def deP67 (i j : ℕ) : ℤ := DE67 i * E67 j + E67 i * DE67 j
def dmP67 (i j : ℕ) : ℤ := DM67 i * Mn67 j + Mn67 i * DM67 j

def eF67 : ℤ :=
  6 * eP67 0 0 + (-12) * eP67 0 1 + (-2) * eP67 0 3 + (-6) * eP67 0 5 +
    6 * eP67 1 1 + 2 * eP67 1 3 + 6 * eP67 1 5

def eG67 : ℤ :=
  (-20) * eP67 0 0 + 27 * eP67 0 1 + (-4) * eP67 0 2 + (-2) * eP67 0 3 +
    4 * eP67 0 4 + 15 * eP67 0 5 + (-7) * eP67 1 1 + (-4) * eP67 1 3 +
    (-9) * eP67 1 5 + 4 * eP67 2 2 + (-2) * eP67 2 3 + (-4) * eP67 2 4 + 2 * eP67 2 5

def deF67 : ℤ :=
  6 * deP67 0 0 + (-12) * deP67 0 1 + (-2) * deP67 0 3 + (-6) * deP67 0 5 +
    6 * deP67 1 1 + 2 * deP67 1 3 + 6 * deP67 1 5

def deG67 : ℤ :=
  (-20) * deP67 0 0 + 27 * deP67 0 1 + (-4) * deP67 0 2 + (-2) * deP67 0 3 +
    4 * deP67 0 4 + 15 * deP67 0 5 + (-7) * deP67 1 1 + (-4) * deP67 1 3 +
    (-9) * deP67 1 5 + 4 * deP67 2 2 + (-2) * deP67 2 3 + (-4) * deP67 2 4 + 2 * deP67 2 5

def eH67 : ℤ := eF67 * deG67 - eG67 * deF67
def ePhi67 : ℤ := (-2) * E67 1 + E67 3 + E67 5

def eS67 : ℤ :=
  16 * (eH67 * eH67) - ePhi67 * ePhi67 * (eF67 * (4 * (eG67 * eG67 * eG67) +
    4 * (eG67 * eG67 * eF67) + (-48) * (eG67 * (eF67 * eF67)) +
    (-83) * (eF67 * eF67 * eF67)))

def mF67 : ℤ :=
  |6| * mP67 0 0 + |-12| * mP67 0 1 + |-2| * mP67 0 3 + |-6| * mP67 0 5 +
    |6| * mP67 1 1 + |2| * mP67 1 3 + |6| * mP67 1 5

def mG67 : ℤ :=
  |-20| * mP67 0 0 + |27| * mP67 0 1 + |-4| * mP67 0 2 + |-2| * mP67 0 3 +
    |4| * mP67 0 4 + |15| * mP67 0 5 + |-7| * mP67 1 1 + |-4| * mP67 1 3 +
    |-9| * mP67 1 5 + |4| * mP67 2 2 + |-2| * mP67 2 3 + |-4| * mP67 2 4 + |2| * mP67 2 5

def dmF67 : ℤ :=
  |6| * dmP67 0 0 + |-12| * dmP67 0 1 + |-2| * dmP67 0 3 + |-6| * dmP67 0 5 +
    |6| * dmP67 1 1 + |2| * dmP67 1 3 + |6| * dmP67 1 5

def dmG67 : ℤ :=
  |-20| * dmP67 0 0 + |27| * dmP67 0 1 + |-4| * dmP67 0 2 + |-2| * dmP67 0 3 +
    |4| * dmP67 0 4 + |15| * dmP67 0 5 + |-7| * dmP67 1 1 + |-4| * dmP67 1 3 +
    |-9| * dmP67 1 5 + |4| * dmP67 2 2 + |-2| * dmP67 2 3 + |-4| * dmP67 2 4 + |2| * dmP67 2 5

def mH67 : ℤ := mF67 * dmG67 + mG67 * dmF67
def mPhi67 : ℤ := |-2| * Mn67 1 + Mn67 3 + Mn67 5

def mS67 : ℤ :=
  |16| * (mH67 * mH67) + mPhi67 * mPhi67 * (mF67 * (|4| * (mG67 * mG67 * mG67) +
    |4| * (mG67 * mG67 * mF67) + |-48| * (mG67 * (mF67 * mF67)) +
    |-83| * (mF67 * mF67 * mF67)))

set_option maxRecDepth 100000 in
theorem eS67_mod : eS67 % BB67 ^ 114 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem mS67_lt : mS67 < BB67 := by decide +kernel

private theorem cert_th67 {k : ℕ} (hk : k < 6) :
    Cert BB67 113 (thetaZ (lat67 k)) (E67 k) (Mn67 k) :=
  cert_of_agree BB67 (agree67_113 k hk) (length_sh67_113 k hk)

private theorem cert_dth67 {k : ℕ} (hk : k < 6) :
    Cert BB67 113 (Szpiro.Cartier.theta (thetaZ (lat67 k))) (DE67 k) (DM67 k) :=
  cert_theta_of_agree BB67 (agree67_113 k hk) (length_sh67_113 k hk)

private theorem cert_prod67 {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    Cert BB67 113 (thetaZ (lat67 i) * thetaZ (lat67 j)) (eP67 i j) (mP67 i j) :=
  (cert_th67 hi).mul (cert_th67 hj)

private theorem cert_dprod67 {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    Cert BB67 113 (Szpiro.Cartier.theta (thetaZ (lat67 i) * thetaZ (lat67 j)))
      (deP67 i j) (dmP67 i j) := by
  rw [Szpiro.Cartier.theta_mul]
  exact ((cert_dth67 hi).mul (cert_th67 hj)).add ((cert_th67 hi).mul (cert_dth67 hj))

private theorem cert_S67 :
    Cert BB67 113 (16 * h67 ^ 2 - phi67 ^ 2 * (F67 * inner67)) eS67 mS67 := by
  have hF : Cert BB67 113 F67 eF67 mF67 :=
    (((((((cert_prod67 (i := 0) (j := 0) (by decide) (by decide)).C_mul 6).add
      ((cert_prod67 (i := 0) (j := 1) (by decide) (by decide)).C_mul (-12))).add
      ((cert_prod67 (i := 0) (j := 3) (by decide) (by decide)).C_mul (-2))).add
      ((cert_prod67 (i := 0) (j := 5) (by decide) (by decide)).C_mul (-6))).add
      ((cert_prod67 (i := 1) (j := 1) (by decide) (by decide)).C_mul 6)).add
      ((cert_prod67 (i := 1) (j := 3) (by decide) (by decide)).C_mul 2)).add
      ((cert_prod67 (i := 1) (j := 5) (by decide) (by decide)).C_mul 6)
  have hG : Cert BB67 113 G67 eG67 mG67 :=
    (((((((((((((cert_prod67 (i := 0) (j := 0) (by decide) (by decide)).C_mul (-20)).add
      ((cert_prod67 (i := 0) (j := 1) (by decide) (by decide)).C_mul 27)).add
      ((cert_prod67 (i := 0) (j := 2) (by decide) (by decide)).C_mul (-4))).add
      ((cert_prod67 (i := 0) (j := 3) (by decide) (by decide)).C_mul (-2))).add
      ((cert_prod67 (i := 0) (j := 4) (by decide) (by decide)).C_mul 4)).add
      ((cert_prod67 (i := 0) (j := 5) (by decide) (by decide)).C_mul 15)).add
      ((cert_prod67 (i := 1) (j := 1) (by decide) (by decide)).C_mul (-7))).add
      ((cert_prod67 (i := 1) (j := 3) (by decide) (by decide)).C_mul (-4))).add
      ((cert_prod67 (i := 1) (j := 5) (by decide) (by decide)).C_mul (-9))).add
      ((cert_prod67 (i := 2) (j := 2) (by decide) (by decide)).C_mul 4)).add
      ((cert_prod67 (i := 2) (j := 3) (by decide) (by decide)).C_mul (-2))).add
      ((cert_prod67 (i := 2) (j := 4) (by decide) (by decide)).C_mul (-4))).add
      ((cert_prod67 (i := 2) (j := 5) (by decide) (by decide)).C_mul 2)
  have hDF : Cert BB67 113 (Szpiro.Cartier.theta F67) deF67 dmF67 := by
    have h :=
      (((((((cert_dprod67 (i := 0) (j := 0) (by decide) (by decide)).C_mul 6).add
        ((cert_dprod67 (i := 0) (j := 1) (by decide) (by decide)).C_mul (-12))).add
        ((cert_dprod67 (i := 0) (j := 3) (by decide) (by decide)).C_mul (-2))).add
        ((cert_dprod67 (i := 0) (j := 5) (by decide) (by decide)).C_mul (-6))).add
        ((cert_dprod67 (i := 1) (j := 1) (by decide) (by decide)).C_mul 6)).add
        ((cert_dprod67 (i := 1) (j := 3) (by decide) (by decide)).C_mul 2)).add
        ((cert_dprod67 (i := 1) (j := 5) (by decide) (by decide)).C_mul 6)
    simpa only [F67, lat67, deF67, dmF67, Szpiro.Cartier.theta_C_mul,
      Szpiro.Cartier.theta_add] using h
  have hDG : Cert BB67 113 (Szpiro.Cartier.theta G67) deG67 dmG67 := by
    have h :=
      (((((((((((((cert_dprod67 (i := 0) (j := 0) (by decide) (by decide)).C_mul (-20)).add
        ((cert_dprod67 (i := 0) (j := 1) (by decide) (by decide)).C_mul 27)).add
        ((cert_dprod67 (i := 0) (j := 2) (by decide) (by decide)).C_mul (-4))).add
        ((cert_dprod67 (i := 0) (j := 3) (by decide) (by decide)).C_mul (-2))).add
        ((cert_dprod67 (i := 0) (j := 4) (by decide) (by decide)).C_mul 4)).add
        ((cert_dprod67 (i := 0) (j := 5) (by decide) (by decide)).C_mul 15)).add
        ((cert_dprod67 (i := 1) (j := 1) (by decide) (by decide)).C_mul (-7))).add
        ((cert_dprod67 (i := 1) (j := 3) (by decide) (by decide)).C_mul (-4))).add
        ((cert_dprod67 (i := 1) (j := 5) (by decide) (by decide)).C_mul (-9))).add
        ((cert_dprod67 (i := 2) (j := 2) (by decide) (by decide)).C_mul 4)).add
        ((cert_dprod67 (i := 2) (j := 3) (by decide) (by decide)).C_mul (-2))).add
        ((cert_dprod67 (i := 2) (j := 4) (by decide) (by decide)).C_mul (-4))).add
        ((cert_dprod67 (i := 2) (j := 5) (by decide) (by decide)).C_mul 2)
    simpa only [G67, lat67, deG67, dmG67, Szpiro.Cartier.theta_C_mul,
      Szpiro.Cartier.theta_add] using h
  have hH : Cert BB67 113 h67 eH67 mH67 := (hF.mul hDG).sub (hG.mul hDF)
  have hP : Cert BB67 113 phi67 ePhi67 mPhi67 :=
    (((cert_th67 (k := 1) (by decide)).C_mul (-2)).add
      (cert_th67 (k := 3) (by decide))).add (cert_th67 (k := 5) (by decide))
  have h1 := ((hG.mul hG).mul hG).C_mul 4
  have h2 := ((hG.mul hG).mul hF).C_mul 4
  have h3 := (hG.mul (hF.mul hF)).C_mul (-48)
  have h4 := ((hF.mul hF).mul hF).C_mul (-83)
  have hS : C 16 * (h67 * h67) - phi67 * phi67 * (F67 *
        (C 4 * (G67 * G67 * G67) + C 4 * (G67 * G67 * F67) +
          C (-48) * (G67 * (F67 * F67)) + C (-83) * (F67 * F67 * F67))) =
      16 * h67 ^ 2 - phi67 ^ 2 * (F67 * inner67) := by
    rw [inner67]
    simp only [map_ofNat]
    ring
  rw [← hS]
  exact ((hH.mul hH).C_mul 16).sub ((hP.mul hP).mul (hF.mul (((h1.add h2).add h3).add h4)))

theorem coeffs67 : ∀ n ≤ 113,
    coeff n (16 * h67 ^ 2) = coeff n (phi67 ^ 2 * (F67 * inner67)) := by
  intro n hn
  have h := cert_S67.coeff_eq_zero eS67_mod mS67_lt n hn
  rw [map_sub, sub_eq_zero] at h
  exact h

/-! ## Modular forms on `Γ₀(67)` and Sturm's bound -/

noncomputable section Forms

abbrev θ67MF (k : ℕ) : ModularForm (Γ 67) 2 := (lat67 k).thetaForm

abbrev p67MF (i j : ℕ) : ModularForm (Γ 67) 4 :=
  ModularForm.mcast (by norm_num) ((θ67MF i).mul (θ67MF j))

/-- `F₆₇` as a weight-4 modular form on `Γ₀(67)`. -/
def F67MF : ModularForm (Γ 67) 4 :=
  (6 : ℂ) • p67MF 0 0 + (-12 : ℂ) • p67MF 0 1 + (-2 : ℂ) • p67MF 0 3 + (-6 : ℂ) • p67MF 0 5 +
    (6 : ℂ) • p67MF 1 1 + (2 : ℂ) • p67MF 1 3 + (6 : ℂ) • p67MF 1 5

/-- `G₆₇` as a weight-4 modular form on `Γ₀(67)`. -/
def G67MF : ModularForm (Γ 67) 4 :=
  (-20 : ℂ) • p67MF 0 0 + (27 : ℂ) • p67MF 0 1 + (-4 : ℂ) • p67MF 0 2 + (-2 : ℂ) • p67MF 0 3 +
    (4 : ℂ) • p67MF 0 4 + (15 : ℂ) • p67MF 0 5 + (-7 : ℂ) • p67MF 1 1 + (-4 : ℂ) • p67MF 1 3 +
    (-9 : ℂ) • p67MF 1 5 + (4 : ℂ) • p67MF 2 2 + (-2 : ℂ) • p67MF 2 3 + (-4 : ℂ) • p67MF 2 4 +
    (2 : ℂ) • p67MF 2 5

/-- `φ₆₇ = −2θ₁ + θ₃ + θ₅ = 4 f₆₇` as a weight-2 modular form on `Γ₀(67)`. -/
def phi67MF : ModularForm (Γ 67) 2 :=
  (-2 : ℂ) • g67_1.thetaForm + g67_3.thetaForm + g67_5.thetaForm

theorem coe_phi67MF (τ : ℍ) : phi67MF τ = 4 * cusp67 τ := by
  change (-2 * g67_1.thetaForm τ + g67_3.thetaForm τ) + g67_5.thetaForm τ =
    4 * ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (g67_3.thetaForm τ - g67_1.thetaForm τ) +
      (1 / 2 : ℂ) * (g67_5.thetaForm τ - g67_1.thetaForm τ)))
  ring

private theorem qExpansion_p67MF (i j : ℕ) :
    qExpansion 1 (p67MF i j) =
      PowerSeries.map (Int.castRingHom ℂ) (thetaZ (lat67 i) * thetaZ (lat67 j)) := by
  rw [p67MF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ, map_thetaZ]

theorem map_F67 : PowerSeries.map (Int.castRingHom ℂ) F67 = qExpansion 1 F67MF := by
  rw [qExpansion_eq_qExpansionAt F67MF, F67MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt, qExpansion_p67MF, smul_eq_C_mul]
  rw [F67]
  simp only [map_add, map_mul, lat67, map_neg, map_ofNat]

theorem map_G67 : PowerSeries.map (Int.castRingHom ℂ) G67 = qExpansion 1 G67MF := by
  rw [qExpansion_eq_qExpansionAt G67MF, G67MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt, qExpansion_p67MF, smul_eq_C_mul]
  rw [G67]
  simp only [map_add, map_mul, lat67, map_neg, map_ofNat]

theorem map_phi67 : PowerSeries.map (Int.castRingHom ℂ) phi67 = qExpansion 1 phi67MF := by
  rw [phi67]
  simp only [map_add, map_mul, map_C, map_thetaZ]
  rw [qExpansion_eq_qExpansionAt phi67MF, phi67MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

/-- `h₆₇ = F₆₇ · ϑ₄ G₆₇ − G₆₇ · ϑ₄ F₆₇` as a weight-10 modular form on `Γ₀(67)`. -/
def h67MF : ModularForm (Γ 67) 10 :=
  ModularForm.mcast (by norm_num) (F67MF.mul (Derivative.serreDerivativeMF 4 G67MF Γ_le)) -
    ModularForm.mcast (by norm_num) (G67MF.mul (Derivative.serreDerivativeMF 4 F67MF Γ_le))

open Derivative in
theorem coe_h67MF : ⇑h67MF = ⇑F67MF * D ⇑G67MF - ⇑G67MF * D ⇑F67MF := by
  funext τ
  simp only [h67MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change F67MF τ * serreDerivative 4 G67MF τ - G67MF τ * serreDerivative 4 F67MF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_h67MF : qExpansion 1 h67MF =
    qExpansion 1 F67MF * TauTrack.theta (qExpansion 1 G67MF) -
      qExpansion 1 G67MF * TauTrack.theta (qExpansion 1 F67MF) := by
  have hf := isQNice F67MF
  have hg := isQNice G67MF
  rw [coe_h67MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_h67 : PowerSeries.map (Int.castRingHom ℂ) h67 = qExpansion 1 h67MF := by
  rw [h67, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F67, map_G67, qExpansion_h67MF, cartier_theta_eq, cartier_theta_eq]

/-- `I₆₇ = 4 G₆₇³ + 4 G₆₇² F₆₇ − 48 G₆₇ F₆₇² − 83 F₆₇³` of weight 12. -/
def i67MF : ModularForm (Γ 67) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (G67MF.mul (G67MF.mul G67MF)) +
    (4 : ℂ) • ModularForm.mcast (by norm_num) ((G67MF.mul G67MF).mul F67MF) +
    (-48 : ℂ) • ModularForm.mcast (by norm_num) (G67MF.mul (F67MF.mul F67MF)) +
    (-83 : ℂ) • ModularForm.mcast (by norm_num) (F67MF.mul (F67MF.mul F67MF))

/-- `16 h₆₇²` of weight 20. -/
def lhs20_67 : ModularForm (Γ 67) 20 :=
  (16 : ℂ) • ModularForm.mcast (by norm_num) (h67MF.mul h67MF)

/-- `φ₆₇² · F₆₇ · I₆₇` of weight 20. -/
def rhs20_67 : ModularForm (Γ 67) 20 :=
  ModularForm.mcast (by norm_num) ((phi67MF.mul phi67MF).mul (F67MF.mul i67MF))

theorem qExpansion_lhs20_67 :
    qExpansion 1 lhs20_67 = PowerSeries.map (Int.castRingHom ℂ) (16 * h67 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20_67, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_h67, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_i67MF :
    qExpansion 1 i67MF = PowerSeries.map (Int.castRingHom ℂ) inner67 := by
  rw [qExpansion_eq_qExpansionAt, i67MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]
  simp only [inner67, map_mul, map_add, map_pow, map_ofNat, map_F67, map_G67, PowerSeries.map_C]
  norm_num
  ring

theorem qExpansion_rhs20_67 :
    qExpansion 1 rhs20_67 = PowerSeries.map (Int.castRingHom ℂ) (phi67 ^ 2 * (F67 * inner67)) := by
  rw [rhs20_67, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',
    qExpansion_mul', qExpansion_i67MF, map_mul, map_mul, map_pow, map_phi67, map_F67]
  ring

/-- **The weight-20 identity `16 h₆₇² = φ₆₇² · F₆₇ · I₆₇` in `M₂₀(Γ₀(67))`**, by Sturm's bound
`⌊20 · 68 / 12⌋ = 113`. -/
theorem sturm20_67 : lhs20_67 = rhs20_67 := by
  have hw : (Γ 67).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 67
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_67] at hi
  have hi113 : i ≤ 113 := by simpa using hi
  rw [hw, qExpansion_lhs20_67, qExpansion_rhs20_67, coeff_map, coeff_map, coeffs67 i hi113]

/-- **The weight-20 identity `16 h₆₇² = φ₆₇² · F₆₇ · I₆₇` in `ℤ⟦q⟧`.** -/
theorem rel67 :
    16 * (F67 * Szpiro.Cartier.theta G67 - G67 * Szpiro.Cartier.theta F67) ^ 2 =
      phi67 ^ 2 * (F67 * (4 * G67 ^ 3 + C 4 * G67 ^ 2 * F67 +
        C (-48) * G67 * F67 ^ 2 + C (-83) * F67 ^ 3)) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  change PowerSeries.map (Int.castRingHom ℂ) (16 * h67 ^ 2) =
    PowerSeries.map (Int.castRingHom ℂ) (phi67 ^ 2 * (F67 * inner67))
  rw [← qExpansion_lhs20_67, ← qExpansion_rhs20_67, sturm20_67]

end Forms

/-! ## Low coefficients -/

private theorem coeff_theta_mul_zero {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    coeff 0 (thetaZ (lat67 i) * thetaZ (lat67 j)) = zN (sh67_113 i) 0 * zN (sh67_113 j) 0 := by
  rw [PowerSeries.coeff_mul, show Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} by decide,
    Finset.sum_singleton, agree67_113 i hi 0 (by norm_num), agree67_113 j hj 0 (by norm_num)]

private theorem coeff_theta_mul_one {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    coeff 1 (thetaZ (lat67 i) * thetaZ (lat67 j)) =
      zN (sh67_113 i) 0 * zN (sh67_113 j) 1 + zN (sh67_113 i) 1 * zN (sh67_113 j) 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    show Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} by decide, Finset.sum_singleton]
  simp only [agree67_113 i hi 0 (by norm_num), agree67_113 i hi 1 (by norm_num),
    agree67_113 j hj 0 (by norm_num), agree67_113 j hj 1 (by norm_num)]

private theorem coeff_theta_mul_two {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    coeff 2 (thetaZ (lat67 i) * thetaZ (lat67 j)) =
      zN (sh67_113 i) 0 * zN (sh67_113 j) 2 + zN (sh67_113 i) 1 * zN (sh67_113 j) 1 +
        zN (sh67_113 i) 2 * zN (sh67_113 j) 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    show Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} by decide, Finset.sum_singleton]
  simp only [agree67_113 i hi 0 (by norm_num), agree67_113 i hi 1 (by norm_num),
    agree67_113 i hi 2 (by norm_num), agree67_113 j hj 0 (by norm_num),
    agree67_113 j hj 1 (by norm_num), agree67_113 j hj 2 (by norm_num)]
  ring

private theorem coeff_theta_mul_three {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    coeff 3 (thetaZ (lat67 i) * thetaZ (lat67 j)) =
      zN (sh67_113 i) 0 * zN (sh67_113 j) 3 + zN (sh67_113 i) 1 * zN (sh67_113 j) 2 +
        zN (sh67_113 i) 2 * zN (sh67_113 j) 1 + zN (sh67_113 i) 3 * zN (sh67_113 j) 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ,
    show Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} by decide, Finset.sum_singleton]
  simp only [agree67_113 i hi 0 (by norm_num), agree67_113 i hi 1 (by norm_num),
    agree67_113 i hi 2 (by norm_num), agree67_113 i hi 3 (by norm_num),
    agree67_113 j hj 0 (by norm_num), agree67_113 j hj 1 (by norm_num),
    agree67_113 j hj 2 (by norm_num), agree67_113 j hj 3 (by norm_num)]
  ring

theorem coeff_F67_zero : coeff 0 F67 = 0 := by
  simp only [F67, map_add, coeff_C_mul]
  change 6 * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 0)) +
      (-12) * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 1)) +
      (-2) * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 3)) +
      (-6) * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 5)) +
      6 * coeff 0 (thetaZ (lat67 1) * thetaZ (lat67 1)) +
      2 * coeff 0 (thetaZ (lat67 1) * thetaZ (lat67 3)) +
      6 * coeff 0 (thetaZ (lat67 1) * thetaZ (lat67 5)) = 0
  rw [coeff_theta_mul_zero (i := 0) (j := 0) (by decide) (by decide),
    coeff_theta_mul_zero (i := 0) (j := 1) (by decide) (by decide),
    coeff_theta_mul_zero (i := 0) (j := 3) (by decide) (by decide),
    coeff_theta_mul_zero (i := 0) (j := 5) (by decide) (by decide),
    coeff_theta_mul_zero (i := 1) (j := 1) (by decide) (by decide),
    coeff_theta_mul_zero (i := 1) (j := 3) (by decide) (by decide),
    coeff_theta_mul_zero (i := 1) (j := 5) (by decide) (by decide)]
  decide

theorem coeff_F67_one : coeff 1 F67 = 0 := by
  simp only [F67, map_add, coeff_C_mul]
  change 6 * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 0)) +
      (-12) * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 1)) +
      (-2) * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 3)) +
      (-6) * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 5)) +
      6 * coeff 1 (thetaZ (lat67 1) * thetaZ (lat67 1)) +
      2 * coeff 1 (thetaZ (lat67 1) * thetaZ (lat67 3)) +
      6 * coeff 1 (thetaZ (lat67 1) * thetaZ (lat67 5)) = 0
  rw [coeff_theta_mul_one (i := 0) (j := 0) (by decide) (by decide),
    coeff_theta_mul_one (i := 0) (j := 1) (by decide) (by decide),
    coeff_theta_mul_one (i := 0) (j := 3) (by decide) (by decide),
    coeff_theta_mul_one (i := 0) (j := 5) (by decide) (by decide),
    coeff_theta_mul_one (i := 1) (j := 1) (by decide) (by decide),
    coeff_theta_mul_one (i := 1) (j := 3) (by decide) (by decide),
    coeff_theta_mul_one (i := 1) (j := 5) (by decide) (by decide)]
  decide

theorem coeff_F67_two : coeff 2 F67 = 0 := by
  simp only [F67, map_add, coeff_C_mul]
  change 6 * coeff 2 (thetaZ (lat67 0) * thetaZ (lat67 0)) +
      (-12) * coeff 2 (thetaZ (lat67 0) * thetaZ (lat67 1)) +
      (-2) * coeff 2 (thetaZ (lat67 0) * thetaZ (lat67 3)) +
      (-6) * coeff 2 (thetaZ (lat67 0) * thetaZ (lat67 5)) +
      6 * coeff 2 (thetaZ (lat67 1) * thetaZ (lat67 1)) +
      2 * coeff 2 (thetaZ (lat67 1) * thetaZ (lat67 3)) +
      6 * coeff 2 (thetaZ (lat67 1) * thetaZ (lat67 5)) = 0
  rw [coeff_theta_mul_two (i := 0) (j := 0) (by decide) (by decide),
    coeff_theta_mul_two (i := 0) (j := 1) (by decide) (by decide),
    coeff_theta_mul_two (i := 0) (j := 3) (by decide) (by decide),
    coeff_theta_mul_two (i := 0) (j := 5) (by decide) (by decide),
    coeff_theta_mul_two (i := 1) (j := 1) (by decide) (by decide),
    coeff_theta_mul_two (i := 1) (j := 3) (by decide) (by decide),
    coeff_theta_mul_two (i := 1) (j := 5) (by decide) (by decide)]
  decide

theorem coeff_F67_three : coeff 3 F67 = 32 := by
  simp only [F67, map_add, coeff_C_mul]
  change 6 * coeff 3 (thetaZ (lat67 0) * thetaZ (lat67 0)) +
      (-12) * coeff 3 (thetaZ (lat67 0) * thetaZ (lat67 1)) +
      (-2) * coeff 3 (thetaZ (lat67 0) * thetaZ (lat67 3)) +
      (-6) * coeff 3 (thetaZ (lat67 0) * thetaZ (lat67 5)) +
      6 * coeff 3 (thetaZ (lat67 1) * thetaZ (lat67 1)) +
      2 * coeff 3 (thetaZ (lat67 1) * thetaZ (lat67 3)) +
      6 * coeff 3 (thetaZ (lat67 1) * thetaZ (lat67 5)) = 32
  rw [coeff_theta_mul_three (i := 0) (j := 0) (by decide) (by decide),
    coeff_theta_mul_three (i := 0) (j := 1) (by decide) (by decide),
    coeff_theta_mul_three (i := 0) (j := 3) (by decide) (by decide),
    coeff_theta_mul_three (i := 0) (j := 5) (by decide) (by decide),
    coeff_theta_mul_three (i := 1) (j := 1) (by decide) (by decide),
    coeff_theta_mul_three (i := 1) (j := 3) (by decide) (by decide),
    coeff_theta_mul_three (i := 1) (j := 5) (by decide) (by decide)]
  decide

theorem coeff_G67_zero : coeff 0 G67 = 0 := by
  simp only [G67, map_add, coeff_C_mul]
  change (-20) * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 0)) +
      27 * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 1)) +
      (-4) * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 2)) +
      (-2) * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 3)) +
      4 * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 4)) +
      15 * coeff 0 (thetaZ (lat67 0) * thetaZ (lat67 5)) +
      (-7) * coeff 0 (thetaZ (lat67 1) * thetaZ (lat67 1)) +
      (-4) * coeff 0 (thetaZ (lat67 1) * thetaZ (lat67 3)) +
      (-9) * coeff 0 (thetaZ (lat67 1) * thetaZ (lat67 5)) +
      4 * coeff 0 (thetaZ (lat67 2) * thetaZ (lat67 2)) +
      (-2) * coeff 0 (thetaZ (lat67 2) * thetaZ (lat67 3)) +
      (-4) * coeff 0 (thetaZ (lat67 2) * thetaZ (lat67 4)) +
      2 * coeff 0 (thetaZ (lat67 2) * thetaZ (lat67 5)) = 0
  rw [coeff_theta_mul_zero (i := 0) (j := 0) (by decide) (by decide),
    coeff_theta_mul_zero (i := 0) (j := 1) (by decide) (by decide),
    coeff_theta_mul_zero (i := 0) (j := 2) (by decide) (by decide),
    coeff_theta_mul_zero (i := 0) (j := 3) (by decide) (by decide),
    coeff_theta_mul_zero (i := 0) (j := 4) (by decide) (by decide),
    coeff_theta_mul_zero (i := 0) (j := 5) (by decide) (by decide),
    coeff_theta_mul_zero (i := 1) (j := 1) (by decide) (by decide),
    coeff_theta_mul_zero (i := 1) (j := 3) (by decide) (by decide),
    coeff_theta_mul_zero (i := 1) (j := 5) (by decide) (by decide),
    coeff_theta_mul_zero (i := 2) (j := 2) (by decide) (by decide),
    coeff_theta_mul_zero (i := 2) (j := 3) (by decide) (by decide),
    coeff_theta_mul_zero (i := 2) (j := 4) (by decide) (by decide),
    coeff_theta_mul_zero (i := 2) (j := 5) (by decide) (by decide)]
  decide

theorem coeff_G67_one : coeff 1 G67 = 32 := by
  simp only [G67, map_add, coeff_C_mul]
  change (-20) * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 0)) +
      27 * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 1)) +
      (-4) * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 2)) +
      (-2) * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 3)) +
      4 * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 4)) +
      15 * coeff 1 (thetaZ (lat67 0) * thetaZ (lat67 5)) +
      (-7) * coeff 1 (thetaZ (lat67 1) * thetaZ (lat67 1)) +
      (-4) * coeff 1 (thetaZ (lat67 1) * thetaZ (lat67 3)) +
      (-9) * coeff 1 (thetaZ (lat67 1) * thetaZ (lat67 5)) +
      4 * coeff 1 (thetaZ (lat67 2) * thetaZ (lat67 2)) +
      (-2) * coeff 1 (thetaZ (lat67 2) * thetaZ (lat67 3)) +
      (-4) * coeff 1 (thetaZ (lat67 2) * thetaZ (lat67 4)) +
      2 * coeff 1 (thetaZ (lat67 2) * thetaZ (lat67 5)) = 32
  rw [coeff_theta_mul_one (i := 0) (j := 0) (by decide) (by decide),
    coeff_theta_mul_one (i := 0) (j := 1) (by decide) (by decide),
    coeff_theta_mul_one (i := 0) (j := 2) (by decide) (by decide),
    coeff_theta_mul_one (i := 0) (j := 3) (by decide) (by decide),
    coeff_theta_mul_one (i := 0) (j := 4) (by decide) (by decide),
    coeff_theta_mul_one (i := 0) (j := 5) (by decide) (by decide),
    coeff_theta_mul_one (i := 1) (j := 1) (by decide) (by decide),
    coeff_theta_mul_one (i := 1) (j := 3) (by decide) (by decide),
    coeff_theta_mul_one (i := 1) (j := 5) (by decide) (by decide),
    coeff_theta_mul_one (i := 2) (j := 2) (by decide) (by decide),
    coeff_theta_mul_one (i := 2) (j := 3) (by decide) (by decide),
    coeff_theta_mul_one (i := 2) (j := 4) (by decide) (by decide),
    coeff_theta_mul_one (i := 2) (j := 5) (by decide) (by decide)]
  decide

theorem coeff_phi67_eq (m : ℕ) :
    ((coeff m phi67 : ℤ) : ℂ) = 4 * (qExpansion 1 cusp67).coeff m := by
  rw [phi67, map_add, map_add, coeff_C_mul, coeff_thetaZ, coeff_thetaZ, coeff_thetaZ,
    qExpansion_cusp67_coeff]
  push_cast
  ring

end TauTrack.Level67
