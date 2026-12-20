/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level73.Cert73

/-!
# Certified level-73 CM evaluation identities (`E₄` relation and `2y + x` relation)

Proves two auxiliary modular-form identities on `Γ₀(73)` by Sturm's bound and Kronecker
certificates (reusing the `q^222` theta and pentagonal tables from `Theta73` and `Cert73`):

* `sturm26_Y73` (weight 26, Sturm bound 160, 14 terms):
  `8 t (73 + 13 t − 13 X − t X) · (2y + x) + X³ D(t) − t D*(t) + t X (657 + 111 t − 111 X − 9 t X) = 0`,
  where `X = 4x − 3` and `t = (η / η₇₃)²`, cleared by `F₇₃³ · φ₇₃ · η_{16, 8}`.
  Algebraically determines `y(τ₁)` from `(x(τ₁), t(τ₁))`.
* `sturm32_E4_73` (weight 32, Sturm bound 197, 75 terms):
  `E₄(z) · P₁(X, t) + E₄(73z) · P₂(X, t) = 0` of degree `4` in `X` and degree `8` in `t`,
  cleared by `F₇₃⁴ · η_{6, 18}`. Combined with `Cert73.apply_PXt73`, algebraically determines
  `x(τ₁)` at `τ₁ = (−12 + √−2) / 73` via Bézout elimination.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level73

open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances

private theorem fact_prime_73_bcert : Fact (Nat.Prime 73) := ⟨prime_73⟩
attribute [local instance] fact_prime_73_bcert

/-! ## Certificate A: weight-26 algebraic relation for `2y + x` (Sturm bound `160`) -/

/-- Terms `(isY, i, j, c)` of the weight-26 identity for `2y + x` (`X = 4x − 3`, `t = (η/η₇₃)²`),
cleared by `F₇₃³ · φ₇₃ · η_{16, 8}` (`r = 4 − j ∈ [1, 4]`). -/
def cY73 : List (Bool × ℕ × ℕ × ℤ) := [
  (true, 0, 1, 584), (true, 0, 2, 104), (true, 1, 1, -104), (true, 1, 2, -8),
  (false, 0, 1, -5329), (false, 0, 2, -1095), (false, 0, 3, -64),
  (false, 1, 1, 657), (false, 1, 2, 111), (false, 2, 1, -111), (false, 2, 2, -9),
  (false, 3, 0, 64), (false, 3, 1, 15), (false, 3, 2, 1)
]

theorem cY73_bound : ∀ t ∈ cY73, (t.1 = true → t.2.1 ≤ 1) ∧ t.2.1 ≤ 3 ∧ t.2.2.1 ≤ 3 := by decide

noncomputable def y73TermMF (t : Bool × ℕ × ℕ × ℤ)
    (ht : (t.1 = true → t.2.1 ≤ 1) ∧ t.2.1 ≤ 3 ∧ t.2.2.1 ≤ 3) : ModularForm (Γ 73) 26 :=
  match h : t.1 with
  | true =>
    (2 * t.2.2.2 : ℂ) • ModularForm.mcast (b := 26) (by have := ht.1 h; omega)
      ((h73MF.mul ((mfPow73 X4F73MF t.2.1).mul (mfPow73 F73MF (1 - t.2.1)))).mul
        (eta73 (4 - t.2.2.1) (by omega)))
  | false =>
    (t.2.2.2 : ℂ) • ModularForm.mcast (b := 26) (by omega)
      ((phi73MF.mul ((mfPow73 X4F73MF t.2.1).mul (mfPow73 F73MF (3 - t.2.1)))).mul
        (eta73 (4 - t.2.2.1) (by omega)))

noncomputable def y73TermPS (t : Bool × ℕ × ℕ × ℤ) : ℤ⟦X⟧ :=
  match t.1 with
  | true => C (2 * t.2.2.2) * (h73 * (X4F73PS ^ t.2.1 * F73 ^ (1 - t.2.1)) * eta73Z (4 - t.2.2.1))
  | false => C t.2.2.2 * (phi73 * (X4F73PS ^ t.2.1 * F73 ^ (3 - t.2.1)) * eta73Z (4 - t.2.2.1))

theorem map_y73Term (t : Bool × ℕ × ℕ × ℤ)
    (ht : (t.1 = true → t.2.1 ≤ 1) ∧ t.2.1 ≤ 3 ∧ t.2.2.1 ≤ 3) :
    PowerSeries.map (Int.castRingHom ℂ) (y73TermPS t) = qExpansion 1 (y73TermMF t ht) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · simp only [y73TermPS, y73TermMF, qExpansion_smul73, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPow73, map_mul, map_pow, map_C, map_phi73, map_X4F73, map_F73]
    rw [map_eta73Z (4 - j) (by omega)]
    simp
  · simp only [y73TermPS, y73TermMF, qExpansion_smul73, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPow73, map_mul, map_pow, map_C, map_h73, map_X4F73, map_F73]
    rw [map_eta73Z (4 - j) (by omega)]
    simp

noncomputable def y73SumMF : (l : List (Bool × ℕ × ℕ × ℤ)) →
    (∀ t ∈ l, (t.1 = true → t.2.1 ≤ 1) ∧ t.2.1 ≤ 3 ∧ t.2.2.1 ≤ 3) → ModularForm (Γ 73) 26
  | [], _ => 0
  | t :: l, hl =>
    y73TermMF t (hl t List.mem_cons_self) +
      y73SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))

noncomputable def y73SumPS (l : List (Bool × ℕ × ℕ × ℤ)) : ℤ⟦X⟧ :=
  (l.map y73TermPS).sum

theorem map_y73Sum (l : List (Bool × ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, (t.1 = true → t.2.1 ≤ 1) ∧ t.2.1 ≤ 3 ∧ t.2.2.1 ≤ 3) :
    PowerSeries.map (Int.castRingHom ℂ) (y73SumPS l) = qExpansion 1 (y73SumMF l hl) := by
  induction l with
  | nil =>
    simp only [y73SumPS, y73SumMF, List.map_nil, List.sum_nil, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    change PowerSeries.map (Int.castRingHom ℂ) (y73TermPS t + y73SumPS l) =
      qExpansion 1 ⇑(y73TermMF t (hl t List.mem_cons_self) +
        y73SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)))
    rw [map_add, qExpansion_add73, map_y73Term, ih]

private def B160 : ℤ := 2 ^ 256
private def eF_160 : ℤ := pairE73_N B160 160 cF73
private def eG_160 : ℤ := pairE73_N B160 160 cG73
private def eX_160 : ℤ := (4 * eG_160 - 3 * eF_160) % B160 ^ 161
private def eH_160 : ℤ :=
  (mulMod73 B160 160 eF_160 (pairDE73_N B160 160 cG73) -
    mulMod73 B160 160 eG_160 (pairDE73_N B160 160 cF73)) % B160 ^ 161
private def ePhi_160 : ℤ :=
  (E73_N B160 160 0 - E73_N B160 160 1) + 2 * (E73_N B160 160 2 - E73_N B160 160 3)
private def mF_160 : ℤ := pairM73_N 160 cF73
private def mX_160 : ℤ := |4| * pairM73_N 160 cG73 + |3| * mF_160
private def mH_160 : ℤ :=
  mF_160 * pairDM73_N 160 cG73 + pairM73_N 160 cG73 * pairDM73_N 160 cF73
private def mPhi_160 : ℤ :=
  (M73_N 160 0 + M73_N 160 1) + |2| * (M73_N 160 2 + M73_N 160 3)

private def y73TermE (t : Bool × ℕ × ℕ × ℤ) : ℤ :=
  match t.1 with
  | true =>
    (2 * t.2.2.2) * mulMod73 B160 160
      (mulMod73 B160 160 eH_160
        (mulMod73 B160 160 (powMod73 B160 160 eX_160 t.2.1) (powMod73 B160 160 eF_160 (1 - t.2.1))))
      (evEta73 B160 160 (4 - t.2.2.1))
  | false =>
    t.2.2.2 * mulMod73 B160 160
      (mulMod73 B160 160 ePhi_160
        (mulMod73 B160 160 (powMod73 B160 160 eX_160 t.2.1) (powMod73 B160 160 eF_160 (3 - t.2.1))))
      (evEta73 B160 160 (4 - t.2.2.1))

private def y73TermM (t : Bool × ℕ × ℕ × ℤ) : ℤ :=
  match t.1 with
  | true => |2 * t.2.2.2| * ((mH_160 * (mX_160 ^ t.2.1 * mF_160 ^ (1 - t.2.1))) * nuEta73 160 (4 - t.2.2.1))
  | false => |t.2.2.2| * ((mPhi_160 * (mX_160 ^ t.2.1 * mF_160 ^ (3 - t.2.1))) * nuEta73 160 (4 - t.2.2.1))

private def eS26_73 : ℤ := cY73.foldl (fun acc t ↦ (acc + y73TermE t) % B160 ^ 161) 0
private def mS26_73 : ℤ := (cY73.map y73TermM).sum

set_option maxRecDepth 200000 in
private theorem eS26_73_mod : eS26_73 % B160 ^ 161 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mS26_73_lt : mS26_73 < B160 := by decide +kernel

private theorem cert_y73Sum_aux (l : List (Bool × ℕ × ℕ × ℤ))
    {S0 : ℤ⟦X⟧} {e0 m0 : ℤ} (h0 : Cert B160 160 S0 e0 m0) :
    Cert B160 160 (S0 + y73SumPS l)
      (l.foldl (fun acc t ↦ (acc + y73TermE t) % B160 ^ 161) e0)
      (m0 + (l.map y73TermM).sum) := by
  have hF : Cert B160 160 F73 eF_160 mF_160 :=
    cert_pairSum73_N B160 (N := 160) (by norm_num) cF73 (by decide)
  have hG : Cert B160 160 G73 eG_160 (pairM73_N 160 cG73) :=
    cert_pairSum73_N B160 (N := 160) (by norm_num) cG73 (by decide)
  have hDF := cert_theta_pairSum73_N B160 (N := 160) (by norm_num) cF73 (by decide)
  have hDG := cert_theta_pairSum73_N B160 (N := 160) (by norm_num) cG73 (by decide)
  have hX : Cert B160 160 X4F73PS eX_160 mX_160 :=
    cert_emod73 ((hG.C_mul 4).sub (hF.C_mul 3))
  have hH : Cert B160 160 h73 eH_160 mH_160 :=
    cert_emod73 ((cert_mulMod73 hF hDG).sub (cert_mulMod73 hG hDF))
  have hP : Cert B160 160 phi73 ePhi_160 mPhi_160 :=
    ((cert_th73_N B160 (N := 160) (by norm_num) (k := 0) (by decide)).sub
      (cert_th73_N B160 (N := 160) (by norm_num) (k := 1) (by decide))).add
      (((cert_th73_N B160 (N := 160) (by norm_num) (k := 2) (by decide)).sub
        (cert_th73_N B160 (N := 160) (by norm_num) (k := 3) (by decide))).C_mul 2)
  induction l generalizing S0 e0 m0 with
  | nil => simpa [y73SumPS] using h0
  | cons t l ih =>
    have ht : Cert B160 160 (y73TermPS t) (y73TermE t) (y73TermM t) := by
      rcases t with ⟨b, i, j, c⟩
      cases b
      · exact (cert_mulMod73 (cert_mulMod73 hP (cert_mulMod73 (cert_powMod73 hX i)
          (cert_powMod73 hF (3 - i)))) (cert_eta73_N B160 (N := 160) (by norm_num) (4 - j))).C_mul c
      · exact (cert_mulMod73 (cert_mulMod73 hH (cert_mulMod73 (cert_powMod73 hX i)
          (cert_powMod73 hF (1 - i)))) (cert_eta73_N B160 (N := 160) (by norm_num) (4 - j))).C_mul (2 * c)
    have hrec := ih (cert_emod73 (h0.add ht))
    simpa only [y73SumPS, List.map_cons, List.sum_cons, List.foldl_cons, add_assoc] using hrec

/-- **Weight-26 Sturm identity** for `2y + x`. -/
theorem sturm26_Y73 : y73SumMF cY73 cY73_bound = 0 := by
  have hC : Cert B160 160 (y73SumPS cY73 - 0) eS26_73 mS26_73 := by
    rw [sub_zero]
    simpa only [zero_add, eS26_73, mS26_73] using cert_y73Sum_aux cY73 (Cert.zero B160 160)
  refine modularForm_eq_of_cert prime_73 (K := 160) (by decide)
    (A := y73SumPS cY73) (B := 0) (map_y73Sum cY73 cY73_bound) ?_ hC eS26_73_mod mS26_73_lt
  rw [map_zero, qExpansion_eq_qExpansionAt, map_zero]

private theorem y73TermMF_apply (t : Bool × ℕ × ℕ × ℤ)
    (ht : (t.1 = true → t.2.1 ≤ 1) ∧ t.2.1 ≤ 3 ∧ t.2.2.1 ≤ 3) (τ : ℍ) :
    y73TermMF t ht τ =
      if t.1 then
        (2 * (t.2.2.2 : ℂ)) * (h73MF τ * ((4 * G73MF τ - 3 * F73MF τ) ^ t.2.1 *
          F73MF τ ^ (1 - t.2.1)) *
          (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (4 - t.2.2.1)) *
            ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (4 - t.2.2.1))))
      else
        (t.2.2.2 : ℂ) * (phi73MF τ * ((4 * G73MF τ - 3 * F73MF τ) ^ t.2.1 *
          F73MF τ ^ (3 - t.2.1)) *
          (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (4 - t.2.2.1)) *
            ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (4 - t.2.2.1)))) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · change (c : ℂ) * ((phi73MF τ * (mfPow73 X4F73MF i τ * mfPow73 F73MF (3 - i) τ)) *
      eta73 (4 - j) (by omega) τ) = _
    rw [mfPow73_apply, mfPow73_apply, eta73_apply]
    have hX : X4F73MF τ = 4 * G73MF τ - 3 * F73MF τ := rfl
    simp [hX]
  · change (2 * (c : ℂ)) * ((h73MF τ * (mfPow73 X4F73MF i τ * mfPow73 F73MF (1 - i) τ)) *
      eta73 (4 - j) (by omega) τ) = _
    rw [mfPow73_apply, mfPow73_apply, eta73_apply]
    have hX : X4F73MF τ = 4 * G73MF τ - 3 * F73MF τ := rfl
    simp [hX]

/-- Pointwise evaluation of the weight-26 `2y + x` identity on `ℍ`. -/
theorem apply_Y73 (τ : ℍ) :
    let X := 4 * G73MF τ - 3 * F73MF τ
    let F := F73MF τ
    let H := h73MF τ
    let P := phi73MF τ
    let e1 := eta73 1 (by decide) τ
    let e2 := eta73 2 (by decide) τ
    let e3 := eta73 3 (by decide) τ
    let e4 := eta73 4 (by decide) τ
    (1168 : ℂ) * H * F * e3 + 208 * H * F * e2 - 208 * H * X * e3 - 16 * H * X * e2 -
      5329 * P * F ^ 3 * e3 - 1095 * P * F ^ 3 * e2 - 64 * P * F ^ 3 * e1 +
      657 * P * X * F ^ 2 * e3 + 111 * P * X * F ^ 2 * e2 -
      111 * P * X ^ 2 * F * e3 - 9 * P * X ^ 2 * F * e2 +
      64 * P * X ^ 3 * e4 + 15 * P * X ^ 3 * e3 + P * X ^ 3 * e2 = 0 := by
  have h0 := congrArg (fun M : ModularForm (Γ 73) 26 ↦ M τ) sturm26_Y73
  change y73SumMF cY73 cY73_bound τ = 0 at h0
  have hsum : ∀ (l : List (Bool × ℕ × ℕ × ℤ))
      (hl : ∀ t ∈ l, (t.1 = true → t.2.1 ≤ 1) ∧ t.2.1 ≤ 3 ∧ t.2.2.1 ≤ 3),
      y73SumMF l hl τ = (l.map fun t ↦
        if t.1 then
          (2 * (t.2.2.2 : ℂ)) * (h73MF τ * ((4 * G73MF τ - 3 * F73MF τ) ^ t.2.1 *
            F73MF τ ^ (1 - t.2.1)) *
            (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (4 - t.2.2.1)) *
              ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (4 - t.2.2.1))))
        else
          (t.2.2.2 : ℂ) * (phi73MF τ * ((4 * G73MF τ - 3 * F73MF τ) ^ t.2.1 *
            F73MF τ ^ (3 - t.2.1)) *
            (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (4 - t.2.2.1)) *
              ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (4 - t.2.2.1))))).sum := by
    intro l hl
    induction l with
    | nil => simp [y73SumMF]
    | cons t l ih =>
      change y73TermMF t (hl t List.mem_cons_self) τ +
        y73SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) τ = _
      rw [y73TermMF_apply, ih, List.map_cons, List.sum_cons]
  rw [hsum] at h0
  simp only [cY73, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte,
    Bool.false_eq_true, add_zero] at h0
  dsimp only
  rw [eta73_apply 1 (by decide) τ, eta73_apply 2 (by decide) τ, eta73_apply 3 (by decide) τ,
    eta73_apply 4 (by decide) τ]
  norm_num at h0 ⊢
  linear_combination h0

/-! ## Certificate B: weight-32 `E₄(z) / E₄(73z)` relation (Sturm bound `197`, 75 terms) -/

/-- Terms `(isE4, i, j, c)` of `E₄(z) · P₁(X, t) + E₄(73z) · P₂(X, t) = 0`, cleared by
`F₇₃⁴ · η_{6, 18}` (`r = 9 − j ∈ [1, 9]`). -/
def cE4_73 : List (Bool × ℕ × ℕ × ℤ) := [
  (true, 0, 1, -218776246229869596935431480963528980),
  (true, 0, 2, 367929594963769976078400332991734784),
  (true, 0, 3, 213345513531837434887540784929707456),
  (true, 0, 4, 45232678875589033354283142419360424),
  (true, 0, 5, 4623489808355789845452843674903040),
  (true, 0, 6, 254328058696706466120856950795534),
  (true, 0, 7, 7783387742271582428083393480698),
  (true, 0, 8, 30828529346529129341036514132),
  (true, 1, 1, -103354841890865606832511335333224619),
  (true, 1, 2, -125998656935349103572299273931748269),
  (true, 1, 3, -48024251357752309113311130551282891),
  (true, 1, 4, -6395283478224880339186789256551226),
  (true, 1, 5, -210707584120352918487366425844199),
  (true, 1, 6, 12998728263221566621876165850827),
  (true, 1, 7, 668590988236933559410166457157),
  (true, 1, 8, 5331123105693932445993036012),
  (true, 2, 1, 32955325331158021663056984251718913),
  (true, 2, 2, 29159612562318081266972282084046627),
  (true, 2, 3, 7099384508919826265327516106503137),
  (true, 2, 4, 510551599191845687231990974979282),
  (true, 2, 5, -13690418113080396728935708293675),
  (true, 2, 6, -1983089771137593466374373530205),
  (true, 2, 7, 10655598286091377726877667729),
  (true, 3, 0, 2638441542901251334557409843160564),
  (true, 3, 1, -10638657216079031428923624213715885),
  (true, 3, 2, -5158433037186385127378331147839099),
  (true, 3, 3, -808742582375680426324273020348361),
  (true, 3, 4, -41045589788825512871254225217134),
  (true, 3, 5, 558804502562264667131408617443),
  (true, 3, 6, 65192221901467392064139230533),
  (true, 3, 7, -670995251396942095323845973),
  (true, 4, 0, 2799032623043006969913223312072044),
  (true, 4, 1, 1338091721669397422158983133326315),
  (true, 4, 2, 184080784916516431393325258485989),
  (true, 4, 3, -9890757768368269315208024831853),
  (true, 4, 4, -5312216507915470900135268996274),
  (true, 4, 5, -591186613132785959068864390065),
  (true, 4, 6, -26108202987968405047106547585),
  (true, 4, 7, -83647329064235341725832155),
  (false, 0, 1, -25014350742067244199693620863795042923855),
  (false, 0, 2, -4267201143164415991533615924266722868049),
  (false, 0, 3, 312891426002771554681060676514799463559),
  (false, 0, 4, 143577249142470420932032943312818152006),
  (false, 0, 5, 15442281511431677499559798046112402555),
  (false, 0, 6, 699667175791396410708219404956921941),
  (false, 0, 7, 10048257712437137711885527735218327),
  (false, 0, 8, -28644178816990421880244308393492),
  (false, 1, 1, 872570144638601422909025493620623432779),
  (false, 1, 2, -733707934381261125486165516575777110611),
  (false, 1, 3, -291622742731286913359501673512249189149),
  (false, 1, 4, -33773703459281804110833276567316323934),
  (false, 1, 5, -1279302688901566062693030075907969721),
  (false, 1, 6, -1839491473247708913838337288289907),
  (false, 1, 7, 69626953365018127624022828722403),
  (false, 1, 8, 22305954417129424460221908),
  (false, 2, 1, 147001018068860989513516861509590445137),
  (false, 2, 2, 213495238628024887194341685351818450403),
  (false, 2, 3, 45480490924351703956695843352557051053),
  (false, 2, 4, 3272260024655453786825877233032091458),
  (false, 2, 5, 88015540996575430221871848789614025),
  (false, 2, 6, 2116525674289245865132458758911555),
  (false, 2, 7, -2151396281835442302736379180079),
  (false, 3, 0, -11731068400931098948819378191890557364),
  (false, 3, 1, -70372300477373160339425272984963939595),
  (false, 3, 2, -25904735448895293301056952138642418701),
  (false, 3, 3, -3166288814563340772442203247352771639),
  (false, 3, 4, -134484189096800594579931673577821226),
  (false, 3, 5, -1183249830776180995934777718704043),
  (false, 3, 6, -60294060646990595124043715422053),
  (false, 3, 7, 371384582060185899332502711573),
  (false, 4, 0, 34208495621851980198490322418412926036),
  (false, 4, 1, 12495695122555125618626327161349728830),
  (false, 4, 2, 2072311103713062472184633049663765486),
  (false, 4, 3, 176936102830852258666116680397744768),
  (false, 4, 4, 5912153985523178366404248746241504)
]

theorem cE4_73_bound : ∀ t ∈ cE4_73, t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 8 := by decide

noncomputable def e4TermMF (t : Bool × ℕ × ℕ × ℤ) (ht : t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 8) :
    ModularForm (Γ 73) 32 :=
  (t.2.2.2 : ℂ) • ModularForm.mcast (b := 32) (by omega)
    (((if t.1 then e4Form 73 else e4NForm 73).mul
        ((mfPow73 X4F73MF t.2.1).mul (mfPow73 F73MF (4 - t.2.1)))).mul
      (eta73 (9 - t.2.2.1) (by omega)))

noncomputable def e4TermPS (t : Bool × ℕ × ℕ × ℤ) : ℤ⟦X⟧ :=
  C t.2.2.2 * ((if t.1 then e4Z else e4NZ 73) * (X4F73PS ^ t.2.1 * F73 ^ (4 - t.2.1)) *
    eta73Z (9 - t.2.2.1))

theorem map_e4Term (t : Bool × ℕ × ℕ × ℤ) (ht : t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 8) :
    PowerSeries.map (Int.castRingHom ℂ) (e4TermPS t) = qExpansion 1 (e4TermMF t ht) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · simp only [e4TermPS, e4TermMF, Bool.false_eq_true, ↓reduceIte, qExpansion_smul73,
      ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mfPow73, map_mul, map_pow, map_C,
      map_X4F73, map_F73]
    rw [map_e4NZ 73, map_eta73Z (9 - j) (by omega)]
    simp
  · simp only [e4TermPS, e4TermMF, ↓reduceIte, qExpansion_smul73, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPow73, map_mul, map_pow, map_C, map_X4F73, map_F73]
    rw [map_e4Z 73, map_eta73Z (9 - j) (by omega)]
    simp

noncomputable def e4SumMF : (l : List (Bool × ℕ × ℕ × ℤ)) →
    (∀ t ∈ l, t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 8) → ModularForm (Γ 73) 32
  | [], _ => 0
  | t :: l, hl =>
    e4TermMF t (hl t List.mem_cons_self) +
      e4SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))

noncomputable def e4SumPS (l : List (Bool × ℕ × ℕ × ℤ)) : ℤ⟦X⟧ :=
  (l.map e4TermPS).sum

theorem map_e4Sum (l : List (Bool × ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 8) :
    PowerSeries.map (Int.castRingHom ℂ) (e4SumPS l) = qExpansion 1 (e4SumMF l hl) := by
  induction l with
  | nil =>
    simp only [e4SumPS, e4SumMF, List.map_nil, List.sum_nil, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    change PowerSeries.map (Int.castRingHom ℂ) (e4TermPS t + e4SumPS l) =
      qExpansion 1 ⇑(e4TermMF t (hl t List.mem_cons_self) +
        e4SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)))
    rw [map_add, qExpansion_add73, map_e4Term, ih]

private def B197 : ℤ := 2 ^ 416
private def eF_197 : ℤ := pairE73_N B197 197 cF73
private def eG_197 : ℤ := pairE73_N B197 197 cG73
private def eX_197 : ℤ := (4 * eG_197 - 3 * eF_197) % B197 ^ 198
private def eE4N_197 : ℤ := packZ B197 (expandList 73 198 (e4List 197))
private def mF_197 : ℤ := pairM73_N 197 cF73
private def mX_197 : ℤ := |4| * pairM73_N 197 cG73 + |3| * mF_197
private def mE4N_197 : ℤ := packZAbs (expandList 73 198 (e4List 197))

private def e4TermE (t : Bool × ℕ × ℕ × ℤ) : ℤ :=
  t.2.2.2 * mulMod73 B197 197
    (mulMod73 B197 197 (if t.1 then eE4_N B197 197 else eE4N_197)
      (mulMod73 B197 197 (powMod73 B197 197 eX_197 t.2.1) (powMod73 B197 197 eF_197 (4 - t.2.1))))
    (evEta73 B197 197 (9 - t.2.2.1))

private def e4TermM (t : Bool × ℕ × ℕ × ℤ) : ℤ :=
  |t.2.2.2| * (((if t.1 then mE4_N 197 else mE4N_197) *
      (mX_197 ^ t.2.1 * mF_197 ^ (4 - t.2.1))) * nuEta73 197 (9 - t.2.2.1))

private def eS32_73 : ℤ := cE4_73.foldl (fun acc t ↦ (acc + e4TermE t) % B197 ^ 198) 0
private def mS32_73 : ℤ := (cE4_73.map e4TermM).sum

set_option maxRecDepth 200000 in
private theorem eS32_73_mod : eS32_73 % B197 ^ 198 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mS32_73_lt : mS32_73 < B197 := by decide +kernel

private theorem cert_e4Sum_aux (l : List (Bool × ℕ × ℕ × ℤ))
    {S0 : ℤ⟦X⟧} {e0 m0 : ℤ} (h0 : Cert B197 197 S0 e0 m0) :
    Cert B197 197 (S0 + e4SumPS l)
      (l.foldl (fun acc t ↦ (acc + e4TermE t) % B197 ^ 198) e0)
      (m0 + (l.map e4TermM).sum) := by
  have hF : Cert B197 197 F73 eF_197 mF_197 :=
    cert_pairSum73_N B197 (N := 197) (by norm_num) cF73 (by decide)
  have hG : Cert B197 197 G73 eG_197 (pairM73_N 197 cG73) :=
    cert_pairSum73_N B197 (N := 197) (by norm_num) cG73 (by decide)
  have hX : Cert B197 197 X4F73PS eX_197 mX_197 :=
    cert_emod73 ((hG.C_mul 4).sub (hF.C_mul 3))
  have hE4 : Cert B197 197 e4Z (eE4_N B197 197) (mE4_N 197) := cert_e4_N B197 197
  have hE4N : Cert B197 197 (e4NZ 73) eE4N_197 mE4N_197 :=
    cert_of_agreeZ B197 (agreeZ_expand (by norm_num) (agreeZ_e4 197)) (length_expandList 73 198 _)
  induction l generalizing S0 e0 m0 with
  | nil => simpa [e4SumPS] using h0
  | cons t l ih =>
    have ht : Cert B197 197 (e4TermPS t) (e4TermE t) (e4TermM t) := by
      rcases t with ⟨b, i, j, c⟩
      cases b
      · exact (cert_mulMod73 (cert_mulMod73 hE4N (cert_mulMod73 (cert_powMod73 hX i)
          (cert_powMod73 hF (4 - i)))) (cert_eta73_N B197 (N := 197) (by norm_num) (9 - j))).C_mul c
      · exact (cert_mulMod73 (cert_mulMod73 hE4 (cert_mulMod73 (cert_powMod73 hX i)
          (cert_powMod73 hF (4 - i)))) (cert_eta73_N B197 (N := 197) (by norm_num) (9 - j))).C_mul c
    have hrec := ih (cert_emod73 (h0.add ht))
    simpa only [e4SumPS, List.map_cons, List.sum_cons, List.foldl_cons, add_assoc] using hrec

/-- **Weight-32 Sturm identity** relating `E₄(z)`, `E₄(73z)`, `X = 4x − 3`, and `t = (η/η₇₃)²`. -/
theorem sturm32_E4_73 : e4SumMF cE4_73 cE4_73_bound = 0 := by
  have hC : Cert B197 197 (e4SumPS cE4_73 - 0) eS32_73 mS32_73 := by
    rw [sub_zero]
    simpa only [zero_add, eS32_73, mS32_73] using cert_e4Sum_aux cE4_73 (Cert.zero B197 197)
  refine modularForm_eq_of_cert prime_73 (K := 197) (by decide)
    (A := e4SumPS cE4_73) (B := 0) (map_e4Sum cE4_73 cE4_73_bound) ?_ hC eS32_73_mod mS32_73_lt
  rw [map_zero, qExpansion_eq_qExpansionAt, map_zero]

private theorem e4TermMF_apply (t : Bool × ℕ × ℕ × ℤ) (ht : t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 8) (τ : ℍ) :
    e4TermMF t ht τ = (t.2.2.2 : ℂ) *
      ((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 73 • τ)) *
        ((4 * G73MF τ - 3 * F73MF τ) ^ t.2.1 * F73MF τ ^ (4 - t.2.1)) *
        (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (9 - t.2.2.1)) *
          ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (9 - t.2.2.1)))) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · change (c : ℂ) * (((e4NForm 73 τ) * (mfPow73 X4F73MF i τ * mfPow73 F73MF (4 - i) τ)) *
      eta73 (9 - j) (by omega) τ) = _
    rw [e4NForm_apply, mfPow73_apply, mfPow73_apply, eta73_apply]
    have hX : X4F73MF τ = 4 * G73MF τ - 3 * F73MF τ := rfl
    simp [hX]
  · change (c : ℂ) * (((e4Form 73 τ) * (mfPow73 X4F73MF i τ * mfPow73 F73MF (4 - i) τ)) *
      eta73 (9 - j) (by omega) τ) = _
    rw [e4Form_apply, mfPow73_apply, mfPow73_apply, eta73_apply]
    have hX : X4F73MF τ = 4 * G73MF τ - 3 * F73MF τ := rfl
    simp [hX]

/-- Pointwise evaluation of the weight-32 `E₄` identity on `ℍ`. -/
theorem apply_E4_73 (τ : ℍ) :
    (cE4_73.map fun t ↦ (t.2.2.2 : ℂ) *
      ((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 73 • τ)) *
        ((4 * G73MF τ - 3 * F73MF τ) ^ t.2.1 * F73MF τ ^ (4 - t.2.1)) *
        (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (9 - t.2.2.1)) *
          ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (9 - t.2.2.1))))).sum = 0 := by
  have h0 := congrArg (fun M : ModularForm (Γ 73) 32 ↦ M τ) sturm32_E4_73
  change e4SumMF cE4_73 cE4_73_bound τ = 0 at h0
  have hsum : ∀ (l : List (Bool × ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 8),
      e4SumMF l hl τ = (l.map fun t ↦ (t.2.2.2 : ℂ) *
        ((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 73 • τ)) *
          ((4 * G73MF τ - 3 * F73MF τ) ^ t.2.1 * F73MF τ ^ (4 - t.2.1)) *
          (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (9 - t.2.2.1)) *
            ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (9 - t.2.2.1))))).sum := by
    intro l hl
    induction l with
    | nil => simp [e4SumMF]
    | cons t l ih =>
      change e4TermMF t (hl t List.mem_cons_self) τ +
        e4SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) τ = _
      rw [e4TermMF_apply, ih, List.map_cons, List.sum_cons]
  rw [hsum] at h0
  exact h0

end TauTrack.Level73
