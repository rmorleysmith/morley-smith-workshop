/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level73.Newform73
public import TauTrack.BSDLadder.ThetaParam

/-!
# `X₀(73)` covers 73a1: the parametrization by theta series and its weight-20 identity

Let `θ_j = Σ r_j(2m) qᵐ ∈ ℤ⟦q⟧` (`j = 0, …, 4`) be the theta series of the five level-73
quaternion lattices `g73_0, …, g73_4` (`Lattices.lean`, `Theta73.lean`),
`φ₇₃ = (θ₀ − θ₁) + 2(θ₂ − θ₃) = 2 f₇₃`, and `F₇₃, G₇₃ ∈ M₄(Γ₀(73))` the quadratic theta
combinations with `F₇₃ = 4q³ − 7116q⁴ + ⋯`, `G₇₃ = 4q − 7120q² + ⋯`, and `x = G₇₃ / F₇₃`.

With `θ = q d/dq`, `h₇₃ = F₇₃ · θG₇₃ − G₇₃ · θF₇₃` (weight 10), and
`I₇₃ = 4 G₇₃³ − 3 G₇₃² F₇₃ + 16 G₇₃ F₇₃² − 12 F₇₃³` (weight 12; the cubic of
`73a1 : y² + xy = x³ − x² + 4x − 3`, `b₂ = −3`, `2b₄ = 16`, `b₆ = −12`):

* `sturm20_73`: **`4 h₇₃² = φ₇₃² · F₇₃ · I₇₃`** in `M₂₀(Γ₀(73))`, from a Kronecker certificate
  up to Sturm's bound `⌊20 · 74 / 12⌋ = 123` at base `2¹⁹²`.
* `rel73`: the same weight-20 identity in `ℤ⟦q⟧`.
* `coeff_F73_zero..three`, `coeff_G73_zero..one`, `coeff_phi73_eq`, `coe_phi73MF`.

Classical sources: M. Eichler (1955), A. Pizer (1980), J. Sturm (1987), B. Mazur and
H. P. F. Swinnerton-Dyer, *Arithmetic of Weil curves*, Invent. Math. 25 (1974) (recalled).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level73

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT cv cartier_theta_eq)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)

/-! ## Coefficients of `F₇₃` and `G₇₃` and truncated tables up to `q^123` -/

/-- Terms `(i, j, c)` of `F₇₃ = Σ c θᵢθⱼ = 4q³ − 7116q⁴ + ⋯`. -/
def cF73 : List (ℕ × ℕ × ℤ) :=
  [(0, 0, -1780), (0, 1, 6651), (0, 2, -1072), (0, 3, -4195), (0, 4, 1016),
   (1, 1, -6104), (1, 2, 2763), (1, 3, 6280), (1, 4, 362),
   (2, 2, -416), (2, 3, -3287), (2, 4, -980), (3, 4, 762)]

/-- Terms `(i, j, c)` of `G₇₃ = Σ c θᵢθⱼ = 4q − 7120q² + ⋯`. -/
def cG73 : List (ℕ × ℕ × ℤ) :=
  [(0, 0, 30), (0, 1, -929), (0, 2, 339), (0, 3, 676), (0, 4, -1016),
   (1, 1, 736), (1, 2, 3353), (1, 3, -9332), (1, 4, 5588),
   (2, 2, 5735), (2, 3, -1480), (2, 4, -3700)]

/-- Truncated shell table of `lat73 k` up to `q^123` (`length = 124`). -/
def sh73_123 (k : ℕ) : List ℕ :=
  ([sh73_0, sh73_1, sh73_2, sh73_3, sh73_4].getD k []).take 124

theorem agree73_123 : ∀ k < 5, AgreeTo 123 (thetaZ (lat73 k)) (zN (sh73_123 k)) := by
  intro k hk n hn
  have htake (l : List ℕ) : zN (l.take 124) n = zN l n := by
    simp only [zN, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < 124)]
  interval_cases k
  · simpa [lat73, sh73_123, htake] using agree73_0 n (by omega)
  · simpa [lat73, sh73_123, htake] using agree73_1 n (by omega)
  · simpa [lat73, sh73_123, htake] using agree73_2 n (by omega)
  · simpa [lat73, sh73_123, htake] using agree73_3 n (by omega)
  · simpa [lat73, sh73_123, htake] using agree73_4 n (by omega)

set_option maxRecDepth 100000 in
theorem length_sh73_123 : ∀ k < 5, (sh73_123 k).length = 124 := by decide +kernel

/-! ## Integral series -/

/-- `φ₇₃ = (θ₀ − θ₁) + 2(θ₂ − θ₃) = 2 f₇₃` in `ℤ⟦q⟧`. -/
noncomputable def phi73 : ℤ⟦X⟧ :=
  (thetaZ g73_0 - thetaZ g73_1) + C 2 * (thetaZ g73_2 - thetaZ g73_3)

/-- `F₇₃ = Σ c θᵢθⱼ` in `ℤ⟦q⟧`. -/
noncomputable def F73 : ℤ⟦X⟧ := pairSum lat73 cF73

/-- `G₇₃ = Σ c θᵢθⱼ` in `ℤ⟦q⟧`. -/
noncomputable def G73 : ℤ⟦X⟧ := pairSum lat73 cG73

/-- `h₇₃ = F₇₃ · θG₇₃ − G₇₃ · θF₇₃` in `ℤ⟦q⟧`. -/
noncomputable def h73 : ℤ⟦X⟧ :=
  F73 * Szpiro.Cartier.theta G73 - G73 * Szpiro.Cartier.theta F73

/-- `I₇₃ = 4 G₇₃³ − 3 G₇₃² F₇₃ + 16 G₇₃ F₇₃² − 12 F₇₃³` in `ℤ⟦q⟧`. -/
noncomputable def inner73 : ℤ⟦X⟧ :=
  4 * G73 ^ 3 + C (-3) * G73 ^ 2 * F73 + C 16 * G73 * F73 ^ 2 + C (-12) * F73 ^ 3

/-! ## Kronecker certificate up to `q^123` at base `2¹⁹²` -/

/-- Evaluation base `2¹⁹²` for the weight-20 Kronecker certificate. -/
def BB73 : ℤ := 2 ^ 192

def E73 (k : ℕ) : ℤ := packI BB73 (sh73_123 k)
def Mn73 (k : ℕ) : ℤ := packI 1 (sh73_123 k)
def DE73 (k : ℕ) : ℤ := packD BB73 0 (sh73_123 k)
def DM73 (k : ℕ) : ℤ := packD 1 0 (sh73_123 k)

def pairC73 (l : List (ℕ × ℕ × ℤ)) (n : ℕ) : ℤ :=
  (l.map fun t ↦ t.2.2 * cv (zN (sh73_123 t.1)) (zN (sh73_123 t.2.1)) n).sum

def pairE73 (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2.2 * (E73 t.1 * E73 t.2.1)).sum

def pairM73 (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2.2| * (Mn73 t.1 * Mn73 t.2.1)).sum

def pairDE73 (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2.2 * (DE73 t.1 * E73 t.2.1 + E73 t.1 * DE73 t.2.1)).sum

def pairDM73 (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2.2| * (DM73 t.1 * Mn73 t.2.1 + Mn73 t.1 * DM73 t.2.1)).sum

def eF73 : ℤ := pairE73 cF73
def eG73 : ℤ := pairE73 cG73
def eH73 : ℤ := eF73 * pairDE73 cG73 - eG73 * pairDE73 cF73
def ePhi73 : ℤ := (E73 0 - E73 1) + 2 * (E73 2 - E73 3)

def eS73 : ℤ :=
  4 * (eH73 * eH73) - ePhi73 * ePhi73 * (eF73 * (4 * (eG73 * eG73 * eG73) +
    (-3) * (eG73 * eG73 * eF73) + 16 * (eG73 * (eF73 * eF73)) + (-12) * (eF73 * eF73 * eF73)))

def mF73 : ℤ := pairM73 cF73
def mG73 : ℤ := pairM73 cG73
def mH73 : ℤ := mF73 * pairDM73 cG73 + mG73 * pairDM73 cF73
def mPhi73 : ℤ := (Mn73 0 + Mn73 1) + |2| * (Mn73 2 + Mn73 3)

def mS73 : ℤ :=
  |4| * (mH73 * mH73) + mPhi73 * mPhi73 * (mF73 * (|4| * (mG73 * mG73 * mG73) +
    |-3| * (mG73 * mG73 * mF73) + |16| * (mG73 * (mF73 * mF73)) + |-12| * (mF73 * mF73 * mF73)))

set_option maxRecDepth 100000 in
theorem eS73_mod : eS73 % BB73 ^ 124 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem mS73_lt : mS73 < BB73 := by decide +kernel

private theorem cert_th73 {k : ℕ} (hk : k < 5) :
    Cert BB73 123 (thetaZ (lat73 k)) (E73 k) (Mn73 k) :=
  cert_of_agree BB73 (agree73_123 k hk) (length_sh73_123 k hk)

private theorem cert_dth73 {k : ℕ} (hk : k < 5) :
    Cert BB73 123 (Szpiro.Cartier.theta (thetaZ (lat73 k))) (DE73 k) (DM73 k) :=
  cert_theta_of_agree BB73 (agree73_123 k hk) (length_sh73_123 k hk)

private theorem agree_pairSum73 (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < 5 ∧ t.2.1 < 5) :
    AgreeTo 123 (pairSum lat73 l) (pairC73 l) := by
  induction l with
  | nil =>
    intro n _
    simp [pairSum, pairC73]
  | cons t l ih =>
    intro n hn
    have ht := hl t List.mem_cons_self
    have h := ((agree73_123 _ ht.1).mul (agree73_123 _ ht.2)) n hn
    have hr := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) n hn
    simp only [pairSum, pairC73, List.map_cons, List.sum_cons, map_add, coeff_C_mul] at hr ⊢
    rw [h, hr]

private theorem cert_pairSum73 (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < 5 ∧ t.2.1 < 5) :
    Cert BB73 123 (pairSum lat73 l) (pairE73 l) (pairM73 l) := by
  induction l with
  | nil => exact Cert.zero BB73 123
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := ((cert_th73 ht.1).mul (cert_th73 ht.2)).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [TauTrack.BSDLadder.ThetaParam.pairSum_cons, pairE73, pairM73, List.map_cons,
      List.sum_cons, List.map_cons, List.sum_cons]
    exact h.add hr

private theorem cert_theta_pairSum73 (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < 5 ∧ t.2.1 < 5) :
    Cert BB73 123 (Szpiro.Cartier.theta (pairSum lat73 l)) (pairDE73 l) (pairDM73 l) := by
  induction l with
  | nil =>
    have h : Szpiro.Cartier.theta (pairSum lat73 []) = 0 := by
      have h0 := Szpiro.Cartier.theta_C_mul (0 : ℤ) (0 : ℤ⟦X⟧)
      simpa [pairSum] using h0
    rw [h]
    exact Cert.zero BB73 123
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := (((cert_dth73 ht.1).mul (cert_th73 ht.2)).add
      ((cert_th73 ht.1).mul (cert_dth73 ht.2))).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [TauTrack.BSDLadder.ThetaParam.pairSum_cons, Szpiro.Cartier.theta_add,
      Szpiro.Cartier.theta_C_mul, Szpiro.Cartier.theta_mul, pairDE73, pairDM73, List.map_cons,
      List.sum_cons, List.map_cons, List.sum_cons]
    exact h.add hr

private theorem cert_S73 :
    Cert BB73 123 (4 * h73 ^ 2 - phi73 ^ 2 * (F73 * inner73)) eS73 mS73 := by
  have hcF : ∀ t ∈ cF73, t.1 < 5 ∧ t.2.1 < 5 := by decide
  have hcG : ∀ t ∈ cG73, t.1 < 5 ∧ t.2.1 < 5 := by decide
  have hF := cert_pairSum73 cF73 hcF
  have hG := cert_pairSum73 cG73 hcG
  have hDF := cert_theta_pairSum73 cF73 hcF
  have hDG := cert_theta_pairSum73 cG73 hcG
  have hH : Cert BB73 123 h73 eH73 mH73 := (hF.mul hDG).sub (hG.mul hDF)
  have hP : Cert BB73 123 phi73 ePhi73 mPhi73 :=
    ((cert_th73 (k := 0) (by decide)).sub (cert_th73 (k := 1) (by decide))).add
      (((cert_th73 (k := 2) (by decide)).sub (cert_th73 (k := 3) (by decide))).C_mul 2)
  have h1 := ((hG.mul hG).mul hG).C_mul 4
  have h2 := ((hG.mul hG).mul hF).C_mul (-3)
  have h3 := (hG.mul (hF.mul hF)).C_mul 16
  have h4 := ((hF.mul hF).mul hF).C_mul (-12)
  have hS : C 4 * (h73 * h73) - phi73 * phi73 * (F73 *
        (C 4 * (G73 * G73 * G73) + C (-3) * (G73 * G73 * F73) +
          C 16 * (G73 * (F73 * F73)) + C (-12) * (F73 * F73 * F73))) =
      4 * h73 ^ 2 - phi73 ^ 2 * (F73 * inner73) := by
    rw [inner73]
    simp only [map_ofNat]
    ring
  rw [← hS]
  exact ((hH.mul hH).C_mul 4).sub ((hP.mul hP).mul (hF.mul (((h1.add h2).add h3).add h4)))

theorem coeffs73 : ∀ n ≤ 123,
    coeff n (4 * h73 ^ 2) = coeff n (phi73 ^ 2 * (F73 * inner73)) := by
  intro n hn
  have h := cert_S73.coeff_eq_zero eS73_mod mS73_lt n hn
  rw [map_sub, sub_eq_zero] at h
  exact h

/-! ## Modular forms on `Γ₀(73)` and Sturm's bound -/

noncomputable section Forms

/-- `F₇₃` as a weight-4 modular form on `Γ₀(73)`. -/
def F73MF : ModularForm (Γ 73) 4 := pairMF lat73 cF73

/-- `G₇₃` as a weight-4 modular form on `Γ₀(73)`. -/
def G73MF : ModularForm (Γ 73) 4 := pairMF lat73 cG73

/-- `φ₇₃ = (θ₀ − θ₁) + 2(θ₂ − θ₃) = 2 f₇₃` as a weight-2 modular form on `Γ₀(73)`. -/
def phi73MF : ModularForm (Γ 73) 2 :=
  (g73_0.thetaForm - g73_1.thetaForm) + (2 : ℂ) • (g73_2.thetaForm - g73_3.thetaForm)

theorem coe_phi73MF (τ : ℍ) : phi73MF τ = 2 * cusp73 τ := by
  change (g73_0.thetaForm τ - g73_1.thetaForm τ) + 2 * (g73_2.thetaForm τ - g73_3.thetaForm τ) =
    2 * ((1 / 2 : ℂ) * (g73_0.thetaForm τ - g73_1.thetaForm τ) +
      2 * ((1 / 2 : ℂ) * (g73_2.thetaForm τ - g73_3.thetaForm τ)))
  ring

theorem map_F73 : PowerSeries.map (Int.castRingHom ℂ) F73 = qExpansion 1 F73MF :=
  map_pairSum lat73 cF73

theorem map_G73 : PowerSeries.map (Int.castRingHom ℂ) G73 = qExpansion 1 G73MF :=
  map_pairSum lat73 cG73

theorem map_phi73 : PowerSeries.map (Int.castRingHom ℂ) phi73 = qExpansion 1 phi73MF := by
  rw [phi73, map_add, map_sub, map_mul, map_C, map_sub, map_thetaZ, map_thetaZ, map_thetaZ,
    map_thetaZ, qExpansion_eq_qExpansionAt phi73MF, phi73MF, map_add, map_sub, map_smul, map_sub,
    ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt,
    ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]
  simp

/-- `h₇₃ = F₇₃ · ϑ₄ G₇₃ − G₇₃ · ϑ₄ F₇₃` as a weight-10 modular form on `Γ₀(73)`. -/
def h73MF : ModularForm (Γ 73) 10 :=
  ModularForm.mcast (by norm_num) (F73MF.mul (Derivative.serreDerivativeMF 4 G73MF Γ_le)) -
    ModularForm.mcast (by norm_num) (G73MF.mul (Derivative.serreDerivativeMF 4 F73MF Γ_le))

open Derivative in
theorem coe_h73MF : ⇑h73MF = ⇑F73MF * D ⇑G73MF - ⇑G73MF * D ⇑F73MF := by
  funext τ
  simp only [h73MF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change F73MF τ * serreDerivative 4 G73MF τ - G73MF τ * serreDerivative 4 F73MF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_h73MF : qExpansion 1 h73MF =
    qExpansion 1 F73MF * TauTrack.theta (qExpansion 1 G73MF) -
      qExpansion 1 G73MF * TauTrack.theta (qExpansion 1 F73MF) := by
  have hf := isQNice F73MF
  have hg := isQNice G73MF
  rw [coe_h73MF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_h73 : PowerSeries.map (Int.castRingHom ℂ) h73 = qExpansion 1 h73MF := by
  rw [h73, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F73, map_G73, qExpansion_h73MF, cartier_theta_eq, cartier_theta_eq]

/-- `I₇₃ = 4 G₇₃³ − 3 G₇₃² F₇₃ + 16 G₇₃ F₇₃² − 12 F₇₃³` of weight 12. -/
def i73MF : ModularForm (Γ 73) 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (G73MF.mul (G73MF.mul G73MF)) +
    (-3 : ℂ) • ModularForm.mcast (by norm_num) ((G73MF.mul G73MF).mul F73MF) +
    (16 : ℂ) • ModularForm.mcast (by norm_num) (G73MF.mul (F73MF.mul F73MF)) +
    (-12 : ℂ) • ModularForm.mcast (by norm_num) (F73MF.mul (F73MF.mul F73MF))

/-- `4 h₇₃²` of weight 20. -/
def lhs20_73 : ModularForm (Γ 73) 20 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (h73MF.mul h73MF)

/-- `φ₇₃² · F₇₃ · I₇₃` of weight 20. -/
def rhs20_73 : ModularForm (Γ 73) 20 :=
  ModularForm.mcast (by norm_num) ((phi73MF.mul phi73MF).mul (F73MF.mul i73MF))

theorem qExpansion_lhs20_73 :
    qExpansion 1 lhs20_73 = PowerSeries.map (Int.castRingHom ℂ) (4 * h73 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20_73, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_pow, map_h73, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_i73MF :
    qExpansion 1 i73MF = PowerSeries.map (Int.castRingHom ℂ) inner73 := by
  rw [qExpansion_eq_qExpansionAt, i73MF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul', smul_eq_C_mul, map_ofNat C]
  simp only [inner73, map_mul, map_add, map_pow, map_ofNat, map_F73, map_G73, PowerSeries.map_C]
  norm_num
  ring

theorem qExpansion_rhs20_73 :
    qExpansion 1 rhs20_73 = PowerSeries.map (Int.castRingHom ℂ) (phi73 ^ 2 * (F73 * inner73)) := by
  rw [rhs20_73, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul',
    qExpansion_mul', qExpansion_i73MF, map_mul, map_mul, map_pow, map_phi73, map_F73]
  ring

/-- **The weight-20 identity `4 h₇₃² = φ₇₃² · F₇₃ · I₇₃` in `M₂₀(Γ₀(73))`**, by Sturm's bound
`⌊20 · 74 / 12⌋ = 123`. -/
theorem sturm20_73 : lhs20_73 = rhs20_73 := by
  have hw : (Γ 73).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 73
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ prime_73] at hi
  have hi123 : i ≤ 123 := by simpa using hi
  rw [hw, qExpansion_lhs20_73, qExpansion_rhs20_73, coeff_map, coeff_map, coeffs73 i hi123]

/-- **The weight-20 identity `4 h₇₃² = φ₇₃² · F₇₃ · I₇₃` in `ℤ⟦q⟧`.** -/
theorem rel73 :
    4 * (F73 * Szpiro.Cartier.theta G73 - G73 * Szpiro.Cartier.theta F73) ^ 2 =
      phi73 ^ 2 * (F73 * (4 * G73 ^ 3 + C (-3) * G73 ^ 2 * F73 +
        C 16 * G73 * F73 ^ 2 + C (-12) * F73 ^ 3)) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  change PowerSeries.map (Int.castRingHom ℂ) (4 * h73 ^ 2) =
    PowerSeries.map (Int.castRingHom ℂ) (phi73 ^ 2 * (F73 * inner73))
  rw [← qExpansion_lhs20_73, ← qExpansion_rhs20_73, sturm20_73]

end Forms

/-! ## Low coefficients -/

set_option maxRecDepth 100000 in
theorem pairC_cF73 : ∀ n ≤ 3, pairC73 cF73 n = zT [0, 0, 0, 4] n := by decide +kernel

set_option maxRecDepth 100000 in
theorem pairC_cG73 : ∀ n ≤ 1, pairC73 cG73 n = zT [0, 4] n := by decide +kernel

theorem coeff_F73_eq {n : ℕ} (hn : n ≤ 123) : coeff n F73 = pairC73 cF73 n :=
  agree_pairSum73 cF73 (by decide) n hn

theorem coeff_G73_eq {n : ℕ} (hn : n ≤ 123) : coeff n G73 = pairC73 cG73 n :=
  agree_pairSum73 cG73 (by decide) n hn

theorem coeff_F73_zero : coeff 0 F73 = 0 := by
  rw [coeff_F73_eq (by norm_num), pairC_cF73 0 (by norm_num)]; rfl

theorem coeff_F73_one : coeff 1 F73 = 0 := by
  rw [coeff_F73_eq (by norm_num), pairC_cF73 1 (by norm_num)]; rfl

theorem coeff_F73_two : coeff 2 F73 = 0 := by
  rw [coeff_F73_eq (by norm_num), pairC_cF73 2 (by norm_num)]; rfl

theorem coeff_F73_three : coeff 3 F73 = 4 := by
  rw [coeff_F73_eq (by norm_num), pairC_cF73 3 (by norm_num)]; rfl

theorem coeff_G73_zero : coeff 0 G73 = 0 := by
  rw [coeff_G73_eq (by norm_num), pairC_cG73 0 (by norm_num)]; rfl

theorem coeff_G73_one : coeff 1 G73 = 4 := by
  rw [coeff_G73_eq (by norm_num), pairC_cG73 1 (by norm_num)]; rfl

theorem coeff_phi73_eq (m : ℕ) :
    ((coeff m phi73 : ℤ) : ℂ) = 2 * (qExpansion 1 cusp73).coeff m := by
  rw [phi73, map_add, map_sub, coeff_C_mul, map_sub, coeff_thetaZ, coeff_thetaZ,
    coeff_thetaZ, coeff_thetaZ, qExpansion_cusp73_coeff]
  push_cast
  ring

end TauTrack.Level73
