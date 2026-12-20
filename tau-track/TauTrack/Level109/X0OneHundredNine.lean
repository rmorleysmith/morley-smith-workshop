/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level109.Newform109
public import TauTrack.BSDLadder.ThetaParam

/-!
# `X₀(109)` covers 109a1: weight-2 theta parametrization and weight-12 Weierstrass identity

Let `θ_j = Σ r_j(2m) qᵐ ∈ ℤ⟦q⟧` (`j = 0, …, 8`) be the theta series of the nine level-109
quaternion lattices (`Lattices109.lean`, `Theta109_A/B/C.lean`):

* `φ₁₀₉ = (θ₂ + θ₈) + 2θ₃ − 4θ₅ = 2 f₁₀₉` (weight 2);
* `F₁₀₉ = 2(θ₇ − θ₂) = 4q² − 4q⁴ − 4q⁵ + ⋯` (weight 2);
* `G₁₀₉ = 2(−2θ₀ + 2θ₂ + 2θ₃ + θ₇ − θ₈) = 4 − 4q + 8q⁴ + ⋯` (weight 2), with `x = G₁₀₉ / F₁₀₉`.

With `θ = q d/dq`, `h₁₀₉ = F₁₀₉ · θG₁₀₉ − G₁₀₉ · θF₁₀₉` (weight 6), and
`I₁₀₉ = 4 G₁₀₉³ − 3 G₁₀₉² F₁₀₉ − 32 G₁₀₉ F₁₀₉² − 28 F₁₀₉³` (weight 6; the cubic of
`109a1 : y² + xy = x³ − x² − 8x − 7`, `b₂ = −3`, `2b₄ = −32`, `b₆ = −28`):

* `sturm12_109`: **`4 h₁₀₉² = φ₁₀₉² · F₁₀₉ · I₁₀₉`** in `M₁₂(Γ₀(109))`, from a Kronecker
  certificate up to Sturm's bound `⌊12 · 110 / 12⌋ = 110` at base `2¹⁹²`.
* `rel109`: the same weight-12 identity in `ℤ⟦q⟧`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level109

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT cartier_theta_eq)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)

/-! ## Truncated shell tables up to `q^110` -/

/-- Truncated shell table of `lat109 k` up to `q^110` (`length = 111`). -/
def sh109_110 (k : ℕ) : List ℕ := (sh109 k).take 111

theorem agree109_110 : ∀ k < 9, AgreeTo 110 (thetaZ (lat109 k)) (zN (sh109_110 k)) := by
  intro k hk n hn
  have htake (l : List ℕ) : zN (l.take 111) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 111)]
  simpa [sh109_110, htake] using agree109_all k hk n (by omega)

set_option maxRecDepth 100000 in
theorem length_sh109_110 : ∀ k < 9, (sh109_110 k).length = 111 := by decide +kernel

/-! ## Integral series -/

/-- `φ₁₀₉ = (θ₂ + θ₈) + 2θ₃ − 4θ₅ = 2 f₁₀₉` in `ℤ⟦q⟧`. -/
noncomputable def phi109 : ℤ⟦X⟧ :=
  (thetaZ g109_2 + thetaZ g109_8) + C 2 * thetaZ g109_3 - C 4 * thetaZ g109_5

/-- `F₁₀₉ = 2(θ₇ − θ₂) = 4q² − 4q⁴ + ⋯` in `ℤ⟦q⟧`. -/
noncomputable def F109 : ℤ⟦X⟧ :=
  C 2 * (thetaZ g109_7 - thetaZ g109_2)

/-- `G₁₀₉ = 2(−2θ₀ + 2θ₂ + 2θ₃ + θ₇ − θ₈) = 4 − 4q + ⋯` in `ℤ⟦q⟧`. -/
noncomputable def G109 : ℤ⟦X⟧ :=
  C 2 * (((C (-2) * thetaZ g109_0 + C 2 * thetaZ g109_2) + C 2 * thetaZ g109_3) +
    (thetaZ g109_7 - thetaZ g109_8))

/-- `h₁₀₉ = F₁₀₉ · θG₁₀₉ − G₁₀₉ · θF₁₀₉` in `ℤ⟦q⟧`. -/
noncomputable def h109 : ℤ⟦X⟧ :=
  F109 * Szpiro.Cartier.theta G109 - G109 * Szpiro.Cartier.theta F109

/-- `I₁₀₉ = 4 G₁₀₉³ − 3 G₁₀₉² F₁₀₉ − 32 G₁₀₉ F₁₀₉² − 28 F₁₀₉³` in `ℤ⟦q⟧`. -/
noncomputable def inner109 : ℤ⟦X⟧ :=
  4 * G109 ^ 3 + C (-3) * G109 ^ 2 * F109 + C (-32) * G109 * F109 ^ 2 + C (-28) * F109 ^ 3

/-! ## Kronecker certificate up to `q^110` at base `2¹⁹²` -/

/-- Evaluation base `2¹⁹²` for the weight-12 Kronecker certificate. -/
def BB109 : ℤ := 2 ^ 192

def E109 (k : ℕ) : ℤ := packI BB109 (sh109_110 k)
def Mn109 (k : ℕ) : ℤ := packI 1 (sh109_110 k)
def DE109 (k : ℕ) : ℤ := packD BB109 0 (sh109_110 k)
def DM109 (k : ℕ) : ℤ := packD 1 0 (sh109_110 k)

def eF109 : ℤ := 2 * (E109 7 - E109 2)
def eG109 : ℤ := 2 * (((-2) * E109 0 + 2 * E109 2) + 2 * E109 3 + (E109 7 - E109 8))
def deF109 : ℤ := 2 * (DE109 7 - DE109 2)
def deG109 : ℤ := 2 * (((-2) * DE109 0 + 2 * DE109 2) + 2 * DE109 3 + (DE109 7 - DE109 8))
def eH109 : ℤ := eF109 * deG109 - eG109 * deF109
def ePhi109 : ℤ := (E109 2 + E109 8) + 2 * E109 3 - 4 * E109 5

def eS109 : ℤ :=
  4 * (eH109 * eH109) - ePhi109 * ePhi109 * (eF109 * (4 * (eG109 * eG109 * eG109) +
    (-3) * (eG109 * eG109 * eF109) + (-32) * (eG109 * (eF109 * eF109)) +
    (-28) * (eF109 * eF109 * eF109)))

def mF109 : ℤ := |2| * (Mn109 7 + Mn109 2)
def mG109 : ℤ := |2| * (((|-2| * Mn109 0 + |2| * Mn109 2) + |2| * Mn109 3) + (Mn109 7 + Mn109 8))
def dmF109 : ℤ := |2| * (DM109 7 + DM109 2)
def dmG109 : ℤ := |2| * (((|-2| * DM109 0 + |2| * DM109 2) + |2| * DM109 3) + (DM109 7 + DM109 8))
def mH109 : ℤ := mF109 * dmG109 + mG109 * dmF109
def mPhi109 : ℤ := ((Mn109 2 + Mn109 8) + |2| * Mn109 3) + |4| * Mn109 5

def mS109 : ℤ :=
  |4| * (mH109 * mH109) + mPhi109 * mPhi109 * (mF109 * (|4| * (mG109 * mG109 * mG109) +
    |-3| * (mG109 * mG109 * mF109) + |-32| * (mG109 * (mF109 * mF109)) +
    |-28| * (mF109 * mF109 * mF109)))

set_option maxRecDepth 100000 in
theorem eS109_mod : eS109 % BB109 ^ 111 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem mS109_lt : mS109 < BB109 := by decide +kernel

private theorem cert_th109 {k : ℕ} (hk : k < 9) :
    Cert BB109 110 (thetaZ (lat109 k)) (E109 k) (Mn109 k) :=
  cert_of_agree BB109 (agree109_110 k hk) (length_sh109_110 k hk)

private theorem cert_dth109 {k : ℕ} (hk : k < 9) :
    Cert BB109 110 (Szpiro.Cartier.theta (thetaZ (lat109 k))) (DE109 k) (DM109 k) :=
  cert_theta_of_agree BB109 (agree109_110 k hk) (length_sh109_110 k hk)

private theorem cert_S109 :
    Cert BB109 110 (4 * h109 ^ 2 - phi109 ^ 2 * (F109 * inner109)) eS109 mS109 := by
  have hF : Cert BB109 110 F109 eF109 mF109 :=
    ((cert_th109 (k := 7) (by decide)).sub (cert_th109 (k := 2) (by decide))).C_mul 2
  have hG : Cert BB109 110 G109 eG109 mG109 :=
    (((((cert_th109 (k := 0) (by decide)).C_mul (-2)).add
      ((cert_th109 (k := 2) (by decide)).C_mul 2)).add
      ((cert_th109 (k := 3) (by decide)).C_mul 2)).add
      ((cert_th109 (k := 7) (by decide)).sub (cert_th109 (k := 8) (by decide)))).C_mul 2
  have hDF : Cert BB109 110 (Szpiro.Cartier.theta F109) deF109 dmF109 := by
    have h := ((cert_dth109 (k := 7) (by decide)).sub (cert_dth109 (k := 2) (by decide))).C_mul 2
    simpa only [F109, lat109, deF109, dmF109, Szpiro.Cartier.theta_C_mul,
      Szpiro.Cartier.theta_sub] using h
  have hDG : Cert BB109 110 (Szpiro.Cartier.theta G109) deG109 dmG109 := by
    have h := (((((cert_dth109 (k := 0) (by decide)).C_mul (-2)).add
      ((cert_dth109 (k := 2) (by decide)).C_mul 2)).add
      ((cert_dth109 (k := 3) (by decide)).C_mul 2)).add
      ((cert_dth109 (k := 7) (by decide)).sub (cert_dth109 (k := 8) (by decide)))).C_mul 2
    simpa only [G109, lat109, deG109, dmG109, Szpiro.Cartier.theta_C_mul,
      Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_sub] using h
  have hH : Cert BB109 110 h109 eH109 mH109 := (hF.mul hDG).sub (hG.mul hDF)
  have hP : Cert BB109 110 phi109 ePhi109 mPhi109 :=
    (((cert_th109 (k := 2) (by decide)).add (cert_th109 (k := 8) (by decide))).add
      ((cert_th109 (k := 3) (by decide)).C_mul 2)).sub
      ((cert_th109 (k := 5) (by decide)).C_mul 4)
  have h1 := ((hG.mul hG).mul hG).C_mul 4
  have h2 := ((hG.mul hG).mul hF).C_mul (-3)
  have h3 := (hG.mul (hF.mul hF)).C_mul (-32)
  have h4 := ((hF.mul hF).mul hF).C_mul (-28)
  have hS : C 4 * (h109 * h109) - phi109 * phi109 * (F109 *
        (C 4 * (G109 * G109 * G109) + C (-3) * (G109 * G109 * F109) +
          C (-32) * (G109 * (F109 * F109)) + C (-28) * (F109 * F109 * F109))) =
      4 * h109 ^ 2 - phi109 ^ 2 * (F109 * inner109) := by
    rw [inner109]
    simp only [map_ofNat]
    ring
  rw [← hS]
  exact ((hH.mul hH).C_mul 4).sub ((hP.mul hP).mul (hF.mul (((h1.add h2).add h3).add h4)))

theorem coeffs109 : ∀ n ≤ 110,
    coeff n (4 * h109 ^ 2) = coeff n (phi109 ^ 2 * (F109 * inner109)) := by
  intro n hn
  have h := cert_S109.coeff_eq_zero eS109_mod mS109_lt n hn
  rw [map_sub, sub_eq_zero] at h
  exact h

/-! ## Modular forms on `Γ₀(109)` and Sturm's bound -/

noncomputable section Forms

/-- `F₁₀₉ = 2(θ₇ − θ₂)` as a weight-2 modular form on `Γ₀(109)`. -/
def F109MF : ModularForm (Γ 109) 2 :=
  (2 : ℂ) • (g109_7.thetaForm - g109_2.thetaForm)

/-- `G₁₀₉ = 2(−2θ₀ + 2θ₂ + 2θ₃ + θ₇ − θ₈)` as a weight-2 modular form on `Γ₀(109)`. -/
def G109MF : ModularForm (Γ 109) 2 :=
  (2 : ℂ) • ((((-2 : ℂ) • g109_0.thetaForm + (2 : ℂ) • g109_2.thetaForm) +
    (2 : ℂ) • g109_3.thetaForm) + (g109_7.thetaForm - g109_8.thetaForm))

/-- `φ₁₀₉ = (θ₂ + θ₈) + 2θ₃ − 4θ₅ = 2 f₁₀₉` as a weight-2 modular form on `Γ₀(109)`. -/
def phi109MF : ModularForm (Γ 109) 2 :=
  ((g109_2.thetaForm + g109_8.thetaForm) + (2 : ℂ) • g109_3.thetaForm) - (4 : ℂ) • g109_5.thetaForm

theorem coe_phi109MF (τ : ℍ) : phi109MF τ = 2 * cusp109 τ := by
  change ((g109_2.thetaForm τ + g109_8.thetaForm τ) + 2 * g109_3.thetaForm τ) -
      4 * g109_5.thetaForm τ =
    2 * (((1 / 2 : ℂ) * (g109_2.thetaForm τ - g109_5.thetaForm τ) +
      (1 / 2 : ℂ) * (g109_8.thetaForm τ - g109_5.thetaForm τ)) +
      2 * ((1 / 2 : ℂ) * (g109_3.thetaForm τ - g109_5.thetaForm τ)))
  ring

theorem map_F109 : PowerSeries.map (Int.castRingHom ℂ) F109 = qExpansion 1 F109MF := by
  rw [F109, map_mul, map_C, map_sub, map_thetaZ, map_thetaZ, qExpansion_eq_qExpansionAt F109MF,
    F109MF, map_smul, map_sub, ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt,
    smul_eq_C_mul]
  simp

theorem map_G109 : PowerSeries.map (Int.castRingHom ℂ) G109 = qExpansion 1 G109MF := by
  rw [G109]
  simp only [map_mul, map_add, map_sub, map_C, map_thetaZ]
  rw [qExpansion_eq_qExpansionAt G109MF, G109MF]
  simp only [map_smul, map_add, map_sub, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

theorem map_phi109 : PowerSeries.map (Int.castRingHom ℂ) phi109 = qExpansion 1 phi109MF := by
  rw [phi109]
  simp only [map_add, map_sub, map_mul, map_C, map_thetaZ]
  rw [qExpansion_eq_qExpansionAt phi109MF, phi109MF]
  simp only [map_add, map_sub, map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

/-- `h₁₀₉ = F₁₀₉ · ϑ₂ G₁₀₉ − G₁₀₉ · ϑ₂ F₁₀₉` as a weight-6 modular form on `Γ₀(109)`. -/
def h109MF : ModularForm (Γ 109) 6 :=
  ModularForm.mcast (by norm_num) (F109MF.mul (Derivative.serreDerivativeMF 2 G109MF Γ_le)) -
    ModularForm.mcast (by norm_num) (G109MF.mul (Derivative.serreDerivativeMF 2 F109MF Γ_le))

open Derivative in
theorem coe_h109MF : ⇑h109MF = ⇑F109MF * D ⇑G109MF - ⇑G109MF * D ⇑F109MF := by
  funext τ
  simp only [h109MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change F109MF τ * serreDerivative 2 G109MF τ - G109MF τ * serreDerivative 2 F109MF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_h109MF : qExpansion 1 h109MF =
    qExpansion 1 F109MF * TauTrack.theta (qExpansion 1 G109MF) -
      qExpansion 1 G109MF * TauTrack.theta (qExpansion 1 F109MF) := by
  have hf := isQNice F109MF
  have hg := isQNice G109MF
  rw [coe_h109MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_h109 : PowerSeries.map (Int.castRingHom ℂ) h109 = qExpansion 1 h109MF := by
  rw [h109, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F109, map_G109, qExpansion_h109MF, cartier_theta_eq, cartier_theta_eq]

/-- `I₁₀₉ = 4 G₁₀₉³ − 3 G₁₀₉² F₁₀₉ − 32 G₁₀₉ F₁₀₉² − 28 F₁₀₉³` of weight 6. -/
def i109MF : ModularForm (Γ 109) 6 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (G109MF.mul (G109MF.mul G109MF)) +
    (-3 : ℂ) • ModularForm.mcast (by norm_num) ((G109MF.mul G109MF).mul F109MF) +
    (-32 : ℂ) • ModularForm.mcast (by norm_num) (G109MF.mul (F109MF.mul F109MF)) +
    (-28 : ℂ) • ModularForm.mcast (by norm_num) (F109MF.mul (F109MF.mul F109MF))

/-- `4 h₁₀₉²` of weight 12. -/
def lhs12_109 : ModularForm (Γ 109) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (h109MF.mul h109MF)

/-- `φ₁₀₉² · F₁₀₉ · I₁₀₉` of weight 12. -/
def rhs12_109 : ModularForm (Γ 109) 12 :=
  ModularForm.mcast (by norm_num) ((phi109MF.mul phi109MF).mul (F109MF.mul i109MF))

theorem qExpansion_lhs12_109 :
    qExpansion 1 lhs12_109 = PowerSeries.map (Int.castRingHom ℂ) (4 * h109 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs12_109, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_h109, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_i109MF :
    qExpansion 1 i109MF = PowerSeries.map (Int.castRingHom ℂ) inner109 := by
  rw [qExpansion_eq_qExpansionAt, i109MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]
  simp only [inner109, map_mul, map_add, map_pow, map_ofNat, map_F109, map_G109, PowerSeries.map_C]
  norm_num
  ring

theorem qExpansion_rhs12_109 :
    qExpansion 1 rhs12_109 = PowerSeries.map (Int.castRingHom ℂ) (phi109 ^ 2 * (F109 * inner109)) := by
  rw [rhs12_109, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',
    qExpansion_mul', qExpansion_i109MF, map_mul, map_mul, map_pow, map_phi109, map_F109]
  ring

/-- **The weight-12 identity `4 h₁₀₉² = φ₁₀₉² · F₁₀₉ · I₁₀₉` in `M₁₂(Γ₀(109))`**, by Sturm's bound
`⌊12 · 110 / 12⌋ = 110`. -/
theorem sturm12_109 : lhs12_109 = rhs12_109 := by
  have hw : (Γ 109).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 109
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_109] at hi
  have hi110 : i ≤ 110 := by simpa using hi
  rw [hw, qExpansion_lhs12_109, qExpansion_rhs12_109, coeff_map, coeff_map, coeffs109 i hi110]

/-- **The weight-12 identity `4 h₁₀₉² = φ₁₀₉² · F₁₀₉ · I₁₀₉` in `ℤ⟦q⟧`.** -/
theorem rel109 :
    4 * (F109 * Szpiro.Cartier.theta G109 - G109 * Szpiro.Cartier.theta F109) ^ 2 =
      phi109 ^ 2 * (F109 * (4 * G109 ^ 3 + C (-3) * G109 ^ 2 * F109 +
        C (-32) * G109 * F109 ^ 2 + C (-28) * F109 ^ 3)) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  change PowerSeries.map (Int.castRingHom ℂ) (4 * h109 ^ 2) =
    PowerSeries.map (Int.castRingHom ℂ) (phi109 ^ 2 * (F109 * inner109))
  rw [← qExpansion_lhs12_109, ← qExpansion_rhs12_109, sturm12_109]

end Forms

/-! ## Low coefficients -/

theorem coeff_F109_zero : coeff 0 F109 = 0 := by
  rw [F109, coeff_C_mul, map_sub, agree109_7 0 (by norm_num), agree109_2 0 (by norm_num)]
  decide

theorem coeff_F109_one : coeff 1 F109 = 0 := by
  rw [F109, coeff_C_mul, map_sub, agree109_7 1 (by norm_num), agree109_2 1 (by norm_num)]
  decide

theorem coeff_F109_two : coeff 2 F109 = 4 := by
  rw [F109, coeff_C_mul, map_sub, agree109_7 2 (by norm_num), agree109_2 2 (by norm_num)]
  decide

theorem coeff_G109_zero : coeff 0 G109 = 4 := by
  rw [G109, coeff_C_mul, map_add, map_add, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    agree109_0 0 (by norm_num), agree109_2 0 (by norm_num), agree109_3 0 (by norm_num),
    agree109_7 0 (by norm_num), agree109_8 0 (by norm_num)]
  decide

theorem coeff_phi109_eq (m : ℕ) :
    ((coeff m phi109 : ℤ) : ℂ) = 2 * (qExpansion 1 cusp109).coeff m := by
  rw [phi109, map_sub, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_thetaZ, coeff_thetaZ,
    coeff_thetaZ, coeff_thetaZ, qExpansion_cusp109_coeff]
  push_cast
  ring

end TauTrack.Level109
