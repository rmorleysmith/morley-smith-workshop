module

public import TauTrack.BSDLadder.Newform43

/-!
# `X₀(43)` and 43a1: the integral series of the parametrization, and the identity to `q⁷³`

Let `θ_j = Σ r_j(2m) qᵐ ∈ ℤ⟦q⟧` be the theta series of the lattices `I_2⁻¹ I_j`, `j = 0, 1, 2, 3`,
of level 43 (`thetaZ43`), `φ = θ_2 − θ_3 = 2f₄₃` (`phiZ43`), and

* `F = (θ_2 − θ_3)² = 4q² − 16q³ + ⋯` (`F43`, the terms `cF`),
* `G = −4θ_0² + 10θ_0θ_1 + 5θ_0θ_2 + 5θ_0θ_3 − 3θ_1θ_2 − 3θ_1θ_3 − 2θ_2² − 2θ_2θ_3 − 2θ_3²
     = 4 − 8q − 16q² + ⋯` (`G43`, the terms `cG`).

With `θ = q d/dq` put `h = F·θG − G·θF` (`hint43`) and `I = 4G³ + 4G²F + F³` (`inner43`).

* `Rel43`: the identity `4h² = φ²·F·I` in `ℤ⟦q⟧`. For `x = G/F` and `2y + 1 = h/(F²f)` it is the
  curve `(2y + 1)² = 4x³ + 4x² + 1`, that is `y² + y = x³ + x²` (43a1), and `θx = f·(2y + 1)`.
  Here `x = q⁻² + 2q⁻¹ + 4 + 7q + 13q² + ⋯`.
* `coeffs43`: **the identity for the coefficients `q⁰, …, q⁷³`**, the Sturm bound of
  `M₂₀(Γ₀(43))`. `X0FortyThreeCurve.rel43` deduces `Rel43`.
* `coeff_zero_F43`, `coeff_one_F43`, `coeff_two_F43`, `constantCoeff_G43`, `coeff_zero_phiZ43`,
  `coeff_one_phiZ43`: `F = 4q² + ⋯`, `G = 4 + ⋯`, `φ = 2q + ⋯`.

## Proof of `coeffs43`

The theta series up to `q⁷³` are the tables `sh43_j` (`Theta43.lean`). Put `B = 2¹³⁶`. Each `θ_j`
and `q dθ_j/dq` has a Kronecker certificate (`Kronecker.Cert`): its evaluation at `B` and its `ℓ¹`
norm, read off the table. Certificates pass through sums and products, so
`S = 4h² − φ²·F·I` has the certificate `(eS, mS)` (`cert_S`). The kernel checks `B⁷⁴ ∣ eS`
(`eS_mod`) and `mS < B` (`mS_lt`); hence the coefficients `q⁰, …, q⁷³` of `S` vanish.

`G` was found by exact linear algebra: `G = 4xf²` lies in the 9-dimensional span of the products
`θ_iθ_j`, where `x` solves `θx = f·(2y + 1)` on the curve; the identity was checked in exact
arithmetic up to `q³⁰⁰` (`scripts/numerics/level43_lean.py`).

Classical sources: M. Eichler (1955) and A. Pizer (1980) for the theta series of the maximal order
of level 43; B. Mazur and P. Swinnerton-Dyer, *Arithmetic of Weil curves*, Invent. Math. 25
(1974), for parametrizations by `X₀(N)` (`[memory]`). Templates: `X0ThreeEightyNineShells.lean`,
`Coeffs389/Proof.lean`.
-/

@[expose] public section

open PowerSeries

namespace TauTrack.BSDLadder.X0FortyThree

open TauTrack.Siegel TauTrack.GrossZagier.PrimeLevelDuality.Level43 TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The integral series -/

/-- The lattice `I_2⁻¹ I_k`, indexed by `ℕ` (`I_2⁻¹ I_3` past 3). -/
def lat : ℕ → EvenQuatGram 43
  | 0 => g_2_0
  | 1 => g_2_1
  | 2 => g_2_2
  | _ => g_2_3

/-- `θ_k` with integer coefficients: `Σ r_k(2m) qᵐ`. -/
noncomputable def thetaZ43 (k : ℕ) : ℤ⟦X⟧ := thetaZ (lat k)

/-- `φ = θ_2 − θ_3 = 2f₄₃`. -/
noncomputable def phiZ43 : ℤ⟦X⟧ := thetaZ43 2 - thetaZ43 3

/-- `Σ c θᵢθⱼ` over a list of triples `(i, j, c)`. -/
noncomputable def pairSum43 (l : List (ℕ × ℕ × ℤ)) : ℤ⟦X⟧ :=
  (l.map fun t ↦ C t.2.2 * (thetaZ43 t.1 * thetaZ43 t.2.1)).sum

/-- The terms `(i, j, cᵢⱼ)` of `F = (θ_2 − θ_3)²`. -/
def cF : List (ℕ × ℕ × ℤ) := [(2, 2, 1), (2, 3, -2), (3, 3, 1)]

/-- The terms `(i, j, dᵢⱼ)` of `G`. -/
def cG : List (ℕ × ℕ × ℤ) := [(0, 0, -4), (0, 1, 10), (0, 2, 5), (0, 3, 5), (1, 2, -3), (1, 3, -3),
  (2, 2, -2), (2, 3, -2), (3, 3, -2)]

/-- `F = φ² = 4q² − 16q³ + ⋯`, of weight 4. -/
noncomputable def F43 : ℤ⟦X⟧ := pairSum43 cF

/-- `G = 4 − 8q − 16q² + ⋯`, of weight 4; `x = G/F`. -/
noncomputable def G43 : ℤ⟦X⟧ := pairSum43 cG

/-- `h = F·θG − G·θF` (weight 10): `θx = h/F²`. -/
noncomputable def hint43 : ℤ⟦X⟧ :=
  F43 * Szpiro.Cartier.theta G43 - G43 * Szpiro.Cartier.theta F43

/-- `I = 4G³ + 4G²F + F³`. -/
noncomputable def inner43 : ℤ⟦X⟧ := 4 * G43 ^ 3 + 4 * G43 ^ 2 * F43 + F43 ^ 3

/-- **The weight-20 identity** `4h² = φ²·F·I` in `ℤ⟦q⟧`. -/
def Rel43 : Prop := 4 * hint43 ^ 2 = phiZ43 ^ 2 * (F43 * inner43)

/-! ## The tables -/

/-- The tables `r_k(2m)`, `m ≤ 73`, indexed by the lattice. -/
def sh43 (k : ℕ) : List ℕ := [sh43_0, sh43_1, sh43_2, sh43_3].getD k []

theorem agree43 {k : ℕ} (hk : k < 4) : AgreeTo 73 (thetaZ43 k) (zN (sh43 k)) := by
  interval_cases k
  exacts [agree43_0, agree43_1, agree43_2, agree43_3]

set_option maxRecDepth 100000 in
theorem length_sh43 : ∀ k < 4, (sh43 k).length = 73 + 1 := by decide +kernel

/-! ## Low coefficients -/

/-- The coefficients of `Σ c θᵢθⱼ` from the tables. -/
def pairC43 (l : List (ℕ × ℕ × ℤ)) (n : ℕ) : ℤ :=
  (l.map fun t ↦ t.2.2 * cv (zN (sh43 t.1)) (zN (sh43 t.2.1)) n).sum

theorem agree_pairSum43 (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < 4 ∧ t.2.1 < 4) :
    AgreeTo 73 (pairSum43 l) (pairC43 l) := by
  induction l with
  | nil =>
    intro n _
    simp [pairSum43, pairC43]
  | cons t l ih =>
    intro n hn
    have ht := hl t List.mem_cons_self
    have h := ((agree43 ht.1).mul (agree43 ht.2)) n hn
    have hr := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) n hn
    simp only [pairSum43, pairC43, List.map_cons, List.sum_cons, map_add, coeff_C_mul] at hr ⊢
    rw [h, hr]

theorem cF_lt : ∀ t ∈ cF, t.1 < 4 ∧ t.2.1 < 4 := by decide

theorem cG_lt : ∀ t ∈ cG, t.1 < 4 ∧ t.2.1 < 4 := by decide

set_option maxRecDepth 100000 in
theorem pairC43_cF : ∀ n ≤ 2, pairC43 cF n = zT [0, 0, 4] n := by decide +kernel

set_option maxRecDepth 100000 in
theorem pairC43_cG : pairC43 cG 0 = 4 := by decide +kernel

theorem coeff_zero_F43 : coeff 0 F43 = 0 := by
  rw [F43, agree_pairSum43 cF cF_lt 0 (by norm_num), pairC43_cF 0 (by norm_num)]
  rfl

theorem coeff_one_F43 : coeff 1 F43 = 0 := by
  rw [F43, agree_pairSum43 cF cF_lt 1 (by norm_num), pairC43_cF 1 (by norm_num)]
  rfl

theorem coeff_two_F43 : coeff 2 F43 = 4 := by
  rw [F43, agree_pairSum43 cF cF_lt 2 (by norm_num), pairC43_cF 2 (by norm_num)]
  rfl

theorem constantCoeff_G43 : constantCoeff G43 = 4 := by
  rw [← coeff_zero_eq_constantCoeff_apply, G43, agree_pairSum43 cG cG_lt 0 (by norm_num),
    pairC43_cG]

/-- The coefficients of `φ = 2f₄₃` are the differences `r_2(2m) − r_3(2m)`. -/
theorem coeff_phiZ43 (m : ℕ) : coeff m phiZ43 =
    (g_2_2.lattice.representationNumber (2 * m) : ℤ) -
      g_2_3.lattice.representationNumber (2 * m) := by
  rw [phiZ43, map_sub, thetaZ43, thetaZ43, coeff_thetaZ, coeff_thetaZ]
  rfl

/-- `φ = 2f₄₃`: the coefficients of `φ` are twice those of the newform. -/
theorem coeff_phiZ43_eq (m : ℕ) : ((coeff m phiZ43 : ℤ) : ℂ) =
    2 * (UpperHalfPlane.qExpansion 1 Newform43.newform43.toCuspForm).coeff m := by
  rw [Newform43.qExpansion_newform43_coeff, coeff_phiZ43]
  push_cast
  ring

theorem coeff_phiZ43_table (m : ℕ) (hm : m ≤ 73) : coeff m phiZ43 = 2 * an43.getD m 0 := by
  have h := coeff_phiZ43_eq m
  rw [Newform43.qExpansion_newform43_coeff_eq m hm] at h
  exact_mod_cast h

theorem coeff_zero_phiZ43 : coeff 0 phiZ43 = 0 := by
  rw [coeff_phiZ43_table 0 (by norm_num)]
  rfl

theorem coeff_one_phiZ43 : coeff 1 phiZ43 = 2 := by
  rw [coeff_phiZ43_table 1 (by norm_num)]
  rfl

/-! ## The base certificates -/

/-- The evaluation base `2¹³⁶`. -/
def BB : ℤ := 2 ^ 136

/-- `θ_k(B)`, truncated at `q⁷³`. -/
def E (k : ℕ) : ℤ := packI BB (sh43 k)

/-- The `ℓ¹` norm of `θ_k` up to `q⁷³`. -/
def M (k : ℕ) : ℤ := packI 1 (sh43 k)

/-- `(q dθ_k/dq)(B)`, truncated at `q⁷³`. -/
def DE (k : ℕ) : ℤ := packD BB 0 (sh43 k)

/-- The `ℓ¹` norm of `q dθ_k/dq` up to `q⁷³`. -/
def DM (k : ℕ) : ℤ := packD 1 0 (sh43 k)

theorem cert_th {k : ℕ} (hk : k < 4) : Cert BB 73 (thetaZ43 k) (E k) (M k) :=
  cert_of_agree BB (agree43 hk) (length_sh43 k hk)

theorem cert_dth {k : ℕ} (hk : k < 4) :
    Cert BB 73 (Szpiro.Cartier.theta (thetaZ43 k)) (DE k) (DM k) :=
  cert_theta_of_agree BB (agree43 hk) (length_sh43 k hk)

/-! ## Sums of products -/

/-- The evaluation of `Σ c θᵢθⱼ`. -/
def pairE (l : List (ℕ × ℕ × ℤ)) : ℤ := (l.map fun t ↦ t.2.2 * (E t.1 * E t.2.1)).sum

/-- The bound of `Σ c θᵢθⱼ`. -/
def pairM (l : List (ℕ × ℕ × ℤ)) : ℤ := (l.map fun t ↦ |t.2.2| * (M t.1 * M t.2.1)).sum

/-- The evaluation of `θ(Σ c θᵢθⱼ)`. -/
def pairDE (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2.2 * (DE t.1 * E t.2.1 + E t.1 * DE t.2.1)).sum

/-- The bound of `θ(Σ c θᵢθⱼ)`. -/
def pairDM (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2.2| * (DM t.1 * M t.2.1 + M t.1 * DM t.2.1)).sum

theorem pairSum43_cons (t : ℕ × ℕ × ℤ) (l : List (ℕ × ℕ × ℤ)) :
    pairSum43 (t :: l) = C t.2.2 * (thetaZ43 t.1 * thetaZ43 t.2.1) + pairSum43 l := by
  rw [pairSum43, pairSum43, List.map_cons, List.sum_cons]

theorem theta_zero : Szpiro.Cartier.theta (0 : ℤ⟦X⟧) = 0 := by
  have h := Szpiro.Cartier.theta_C_mul (0 : ℤ) (0 : ℤ⟦X⟧)
  simpa using h

theorem cert_pairSum43 (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < 4 ∧ t.2.1 < 4) :
    Cert BB 73 (pairSum43 l) (pairE l) (pairM l) := by
  induction l with
  | nil => exact Cert.zero BB 73
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := ((cert_th ht.1).mul (cert_th ht.2)).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [pairSum43_cons, pairE, pairM, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact h.add hr

theorem cert_theta_pairSum43 (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < 4 ∧ t.2.1 < 4) :
    Cert BB 73 (Szpiro.Cartier.theta (pairSum43 l)) (pairDE l) (pairDM l) := by
  induction l with
  | nil =>
    have h : Szpiro.Cartier.theta (pairSum43 []) = 0 := theta_zero
    rw [h]
    exact Cert.zero BB 73
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := (((cert_dth ht.1).mul (cert_th ht.2)).add
      ((cert_th ht.1).mul (cert_dth ht.2))).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [pairSum43_cons, Szpiro.Cartier.theta_add, Szpiro.Cartier.theta_C_mul,
      Szpiro.Cartier.theta_mul, pairDE, pairDM, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    exact h.add hr

/-! ## The certificate of the identity -/

/-- The evaluation of `F`. -/
def eF : ℤ := pairE cF

/-- The evaluation of `G`. -/
def eG : ℤ := pairE cG

/-- The evaluation of `h = F·θG − G·θF`. -/
def eH : ℤ := eF * pairDE cG - eG * pairDE cF

/-- The evaluation of `φ`. -/
def ePhi : ℤ := E 2 - E 3

/-- The evaluation of `S = 4h² − φ²·F·(4G³ + 4G²F + F³)`. -/
def eS : ℤ :=
  4 * (eH * eH) - ePhi * ePhi * (eF * (4 * (eG * eG * eG) + 4 * (eG * eG * eF) + eF * eF * eF))

/-- The bound of `F`. -/
def mF : ℤ := pairM cF

/-- The bound of `G`. -/
def mG : ℤ := pairM cG

/-- The bound of `h`. -/
def mH : ℤ := mF * pairDM cG + mG * pairDM cF

/-- The bound of `φ`. -/
def mPhi : ℤ := M 2 + M 3

/-- The bound of `S`. -/
def mS : ℤ :=
  |4| * (mH * mH) + mPhi * mPhi * (mF * (|4| * (mG * mG * mG) + |4| * (mG * mG * mF) +
    mF * mF * mF))

/-- `S = 4h² − φ²·F·I`, written with products of two factors. -/
noncomputable def S43 : ℤ⟦X⟧ :=
  C 4 * (hint43 * hint43) - phiZ43 * phiZ43 * (F43 * (C 4 * (G43 * G43 * G43) +
    C 4 * (G43 * G43 * F43) + F43 * F43 * F43))

theorem S43_eq : S43 = 4 * hint43 ^ 2 - phiZ43 ^ 2 * (F43 * inner43) := by
  rw [S43, inner43]
  simp only [map_ofNat]
  ring

theorem cert_S : Cert BB 73 S43 eS mS := by
  have hF : Cert BB 73 F43 eF mF := cert_pairSum43 cF cF_lt
  have hG : Cert BB 73 G43 eG mG := cert_pairSum43 cG cG_lt
  have hDF : Cert BB 73 (Szpiro.Cartier.theta F43) (pairDE cF) (pairDM cF) :=
    cert_theta_pairSum43 cF cF_lt
  have hDG : Cert BB 73 (Szpiro.Cartier.theta G43) (pairDE cG) (pairDM cG) :=
    cert_theta_pairSum43 cG cG_lt
  have hH : Cert BB 73 hint43 eH mH := (hF.mul hDG).sub (hG.mul hDF)
  have hP : Cert BB 73 phiZ43 ePhi mPhi :=
    (cert_th (by norm_num : 2 < 4)).sub (cert_th (by norm_num : 3 < 4))
  have h1 := ((hG.mul hG).mul hG).C_mul 4
  have h2 := ((hG.mul hG).mul hF).C_mul 4
  have h4 := (hF.mul hF).mul hF
  exact ((hH.mul hH).C_mul 4).sub ((hP.mul hP).mul (hF.mul ((h1.add h2).add h4)))

set_option maxRecDepth 100000 in
/-- **`B⁷⁴` divides the evaluation of `S`** (kernel). -/
theorem eS_mod : eS % BB ^ (73 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The `ℓ¹` bound of `S` is below `B`** (kernel). -/
theorem mS_lt : mS < BB := by decide +kernel

/-- **The weight-20 identity for the coefficients `q⁰, …, q⁷³`.** -/
theorem coeffs43 : ∀ n ≤ 73, coeff n (4 * hint43 ^ 2) = coeff n (phiZ43 ^ 2 * (F43 * inner43)) := by
  intro n hn
  have h := cert_S.coeff_eq_zero eS_mod mS_lt n hn
  rw [S43_eq, map_sub, sub_eq_zero] at h
  exact h

end TauTrack.BSDLadder.X0FortyThree
