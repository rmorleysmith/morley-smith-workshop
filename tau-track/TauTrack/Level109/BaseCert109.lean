/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level109.Cert109_Eta
import TauTrack.Level109.BaseCert109_Raw

/-!
# Certified level-109 CM evaluation identities (`Y`-relation wt 24, `E₄`-relation wt 32)

Lifts the zero-import Kronecker certificates in `BaseCert109_Raw` to two modular-form identities
on `Γ₀(109)`:

* `sturm24_Y109` (weight 24, Sturm bound 220, 24 terms): `Y · P₁(x, t) + P₂(x, t) = 0` cleared by
  `F₁₀₉⁵ · φ₁₀₉ · η_{14, 10}`.
* `sturm32_E4_109` (weight 32, Sturm bound 293, 146 terms): `E₄(z) Q₁(x, t) + E₄(109 z) Q₂(x, t) = 0`
  cleared by `F₁₀₉⁸ · η_{6, 18}`.

Combined at `τ_K = (−159 + √−7) / 218`, these algebraically pin `x(τ_K) = 0` and `y(τ_K) = √−7`.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level109

open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge
open TauTrack.HeegnerDenom.DeltaFormN

private theorem fact_prime_109_bcert : Fact (Nat.Prime 109) := ⟨prime_109⟩
attribute [local instance] fact_prime_109_bcert

private theorem getD_range_map' {β : Type*} (n : ℕ) (f : ℕ → β) (b0 : β) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k b0 = f k := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

private theorem len_take_of_le {α : Type*} {l : List α} {n : ℕ} (h : n ≤ l.length) :
    (l.take n).length = n := by
  simp [h]

/-! ## Certificate A: weight-24 `Y`-relation (Sturm bound 220) -/

theorem cY109_bound : ∀ t ∈ cY109, (t.1 = true → t.2.1 ≤ 3) ∧ t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 4 := by
  decide

noncomputable def y109TermMF (t : Bool × ℕ × ℕ × ℤ)
    (ht : (t.1 = true → t.2.1 ≤ 3) ∧ t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 4) : ModularForm (Γ 109) 24 :=
  match h : t.1 with
  | true =>
    (2 * t.2.2.2 : ℂ) • ModularForm.mcast (b := 24) (by have := ht.1 h; omega)
      ((h109MF.mul ((mfPowN G109MF t.2.1).mul (mfPowN F109MF (3 - t.2.1)))).mul
        (eta109 (5 - t.2.2.1) (by omega)))
  | false =>
    (t.2.2.2 : ℂ) • ModularForm.mcast (b := 24) (by omega)
      ((phi109MF.mul ((mfPowN G109MF t.2.1).mul (mfPowN F109MF (5 - t.2.1)))).mul
        (eta109 (5 - t.2.2.1) (by omega)))

noncomputable def y109TermPS (t : Bool × ℕ × ℕ × ℤ) : ℤ⟦X⟧ :=
  match t.1 with
  | true => C (2 * t.2.2.2) * ((h109 * (G109 ^ t.2.1 * F109 ^ (3 - t.2.1))) * eta109Z (5 - t.2.2.1))
  | false => C t.2.2.2 * ((phi109 * (G109 ^ t.2.1 * F109 ^ (5 - t.2.1))) * eta109Z (5 - t.2.2.1))

theorem map_y109Term (t : Bool × ℕ × ℕ × ℤ)
    (ht : (t.1 = true → t.2.1 ≤ 3) ∧ t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 4) :
    PowerSeries.map (Int.castRingHom ℂ) (y109TermPS t) = qExpansion 1 (y109TermMF t ht) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · simp only [y109TermPS, y109TermMF, qExpansion_smulN, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C, map_phi109, map_G109, map_F109,
      map_eta109Z (5 - j) (by omega)]
    rfl
  · simp only [y109TermPS, y109TermMF, qExpansion_smulN, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C, map_h109, map_G109, map_F109,
      map_eta109Z (5 - j) (by omega)]
    rfl

noncomputable def y109SumMF : (l : List (Bool × ℕ × ℕ × ℤ)) →
    (∀ t ∈ l, (t.1 = true → t.2.1 ≤ 3) ∧ t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 4) → ModularForm (Γ 109) 24
  | [], _ => 0
  | t :: l, hl =>
    y109TermMF t (hl t List.mem_cons_self) +
      y109SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))

noncomputable def y109SumPS : List (Bool × ℕ × ℕ × ℤ) → ℤ⟦X⟧
  | [] => 0
  | t :: l => y109TermPS t + y109SumPS l

theorem map_y109Sum (l : List (Bool × ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, (t.1 = true → t.2.1 ≤ 3) ∧ t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 4) :
    PowerSeries.map (Int.castRingHom ℂ) (y109SumPS l) = qExpansion 1 (y109SumMF l hl) := by
  induction l with
  | nil =>
    simp only [y109SumPS, y109SumMF, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    change PowerSeries.map (Int.castRingHom ℂ) (y109TermPS t + y109SumPS l) =
      qExpansion 1 ⇑(y109TermMF t (hl t List.mem_cons_self) +
        y109SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)))
    rw [map_add, qExpansion_addN, map_y109Term, ih]

private theorem cert_Y109_pipeline_gen (B : ℤ) :
    Cert B 220 (y109SumPS cY109 - 0) (evalY109Pipeline B (B ^ 221)) nuY109Pipeline := by
  rw [sub_zero]
  let M : ℤ := B ^ 221
  set eTh : List ℤ := (List.range 9).map fun i ↦ packIP B ((sh109 i).take 221)
  set mTh : List ℤ := (List.range 9).map fun i ↦ packIP 1 ((sh109 i).take 221)
  set deTh : List ℤ := (List.range 9).map fun i ↦ packDP B 0 ((sh109 i).take 221)
  set dmTh : List ℤ := (List.range 9).map fun i ↦ packDP 1 0 ((sh109 i).take 221)
  have hTh : ∀ i < 9, Cert B 220 (thetaZ (lat109 i)) (eTh.getD i 0) (mTh.getD i 0) := by
    intro i hi
    rw [getD_range_map' 9 _ 0 hi, getD_range_map' 9 _ 0 hi]
    exact cert_of_agree_pure B (agreeTo_takeN (agree109_all i hi) (by omega))
      (len_take_of_le (by rw [sh109_len i hi]; omega))
  have hdTh : ∀ i < 9, Cert B 220 (Szpiro.Cartier.theta (thetaZ (lat109 i)))
      (deTh.getD i 0) (dmTh.getD i 0) := by
    intro i hi
    rw [getD_range_map' 9 _ 0 hi, getD_range_map' 9 _ 0 hi]
    exact cert_theta_of_agree_pure B (agreeTo_takeN (agree109_all i hi) (by omega))
      (len_take_of_le (by rw [sh109_len i hi]; omega))
  have hP := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 220) agreeZ_pent348 (by omega))
    (len_take_of_le (by rw [length_pentTab348]; omega))
  have hPN := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 220) agreeZ_pent109_348 (by omega))
    (len_take_of_le (by rw [length_pent109Tab348]; omega))
  set eEta := (List.range 6).map
    (evalEta109_K B M (packZP B (pentTab348.take 221)) (packZP B (pent109Tab348.take 221)))
  set mEta := (List.range 6).map
    (nuEta109_K (packZAbsP (pentTab348.take 221)) (packZAbsP (pent109Tab348.take 221)))
  have hEta : ∀ r < 6, Cert B 220 (eta109Z r) (eEta.getD r 0) (mEta.getD r 0) := by
    intro r hr
    rw [getD_range_map' 6 _ 0 hr, getD_range_map' 6 _ 0 hr]
    simpa only [evalEta109_K, nuEta109_K, eta109Z, M] using
      cert_etaTwoZ_pure (N := 109) (24 - 2 * r) (2 * r) (1 + 9 * r) hP hPN
  let eF : ℤ := 2 * (eTh.getD 7 0 - eTh.getD 2 0)
  let eG : ℤ := 2 * (((-2) * eTh.getD 0 0 + 2 * eTh.getD 2 0) + 2 * eTh.getD 3 0 +
    (eTh.getD 7 0 - eTh.getD 8 0))
  let deF : ℤ := 2 * (deTh.getD 7 0 - deTh.getD 2 0)
  let deG : ℤ := 2 * (((-2) * deTh.getD 0 0 + 2 * deTh.getD 2 0) + 2 * deTh.getD 3 0 +
    (deTh.getD 7 0 - deTh.getD 8 0))
  let eH : ℤ := (mulModP M eF deG - mulModP M eG deF) % M
  let ePhi : ℤ := (eTh.getD 2 0 + eTh.getD 8 0) + 2 * eTh.getD 3 0 - 4 * eTh.getD 5 0
  let mF : ℤ := 2 * (mTh.getD 7 0 + mTh.getD 2 0)
  let mG : ℤ := 2 * (((2 * mTh.getD 0 0 + 2 * mTh.getD 2 0) + 2 * mTh.getD 3 0) +
    (mTh.getD 7 0 + mTh.getD 8 0))
  let dmF : ℤ := 2 * (dmTh.getD 7 0 + dmTh.getD 2 0)
  let dmG : ℤ := 2 * (((2 * dmTh.getD 0 0 + 2 * dmTh.getD 2 0) + 2 * dmTh.getD 3 0) +
    (dmTh.getD 7 0 + dmTh.getD 8 0))
  let mH : ℤ := mF * dmG + mG * dmF
  let mPhi : ℤ := ((mTh.getD 2 0 + mTh.getD 8 0) + 2 * mTh.getD 3 0) + 4 * mTh.getD 5 0
  have hF : Cert B 220 F109 eF mF := by
    simpa only [F109, lat109, eF, mF, show |(2 : ℤ)| = 2 by decide] using
      ((hTh 7 (by decide)).sub (hTh 2 (by decide))).C_mul 2
  have hG : Cert B 220 G109 eG mG := by
    simpa only [G109, lat109, eG, mG, show |(2 : ℤ)| = 2 by decide, show |(-2 : ℤ)| = 2 by decide] using
      (((((hTh 0 (by decide)).C_mul (-2)).add ((hTh 2 (by decide)).C_mul 2)).add
        ((hTh 3 (by decide)).C_mul 2)).add ((hTh 7 (by decide)).sub (hTh 8 (by decide)))).C_mul 2
  have hdF : Cert B 220 (Szpiro.Cartier.theta F109) deF dmF := by
    simpa only [F109, lat109, deF, dmF, Szpiro.Cartier.theta_C_mul, Szpiro.Cartier.theta_sub,
      show |(2 : ℤ)| = 2 by decide] using ((hdTh 7 (by decide)).sub (hdTh 2 (by decide))).C_mul 2
  have hdG : Cert B 220 (Szpiro.Cartier.theta G109) deG dmG := by
    simpa only [G109, lat109, deG, dmG, Szpiro.Cartier.theta_C_mul, Szpiro.Cartier.theta_add,
      Szpiro.Cartier.theta_sub, show |(2 : ℤ)| = 2 by decide, show |(-2 : ℤ)| = 2 by decide] using
      (((((hdTh 0 (by decide)).C_mul (-2)).add ((hdTh 2 (by decide)).C_mul 2)).add
        ((hdTh 3 (by decide)).C_mul 2)).add ((hdTh 7 (by decide)).sub (hdTh 8 (by decide)))).C_mul 2
  have hH : Cert B 220 h109 eH mH :=
    cert_mod_eq ((cert_mul_modP hF hdG).sub (cert_mul_modP hG hdF))
  have hPhi : Cert B 220 phi109 ePhi mPhi := by
    simpa only [phi109, lat109, ePhi, mPhi, show |(2 : ℤ)| = 2 by decide, show |(4 : ℤ)| = 4 by decide] using
      ((((hTh 2 (by decide)).add (hTh 8 (by decide))).add ((hTh 3 (by decide)).C_mul 2)).sub
        ((hTh 5 (by decide)).C_mul 4))
  set eFp := (List.range 6).map (powModP M eF)
  set eGp := (List.range 6).map (powModP M eG)
  set mFp := (List.range 6).map (fun k ↦ mF ^ k)
  set mGp := (List.range 6).map (fun k ↦ mG ^ k)
  have hFp : ∀ k < 6, Cert B 220 (F109 ^ k) (eFp.getD k 0) (mFp.getD k 0) := fun k hk ↦ by
    rw [getD_range_map' 6 _ 0 hk, getD_range_map' 6 _ 0 hk]
    exact cert_pow_modP hF k
  have hGp : ∀ k < 6, Cert B 220 (G109 ^ k) (eGp.getD k 0) (mGp.getD k 0) := fun k hk ↦ by
    rw [getD_range_map' 6 _ 0 hk, getD_range_map' 6 _ 0 hk]
    exact cert_pow_modP hG k
  have hFold : ∀ (l : List (Bool × ℕ × ℕ × ℤ)),
      (∀ t ∈ l, (t.1 = true → t.2.1 ≤ 3) ∧ t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 4) →
      ∀ {S0 : ℤ⟦X⟧} {e0 m0 : ℤ}, Cert B 220 S0 e0 m0 →
      Cert B 220 (S0 + y109SumPS l)
        (l.foldl (fun acc t ↦
          let term := match t.1 with
            | true => (2 * t.2.2.2) * mulModP M
                (mulModP M eH (mulModP M (eGp.getD t.2.1 0) (eFp.getD (3 - t.2.1) 0)))
                (eEta.getD (5 - t.2.2.1) 0)
            | false => t.2.2.2 * mulModP M
                (mulModP M ePhi (mulModP M (eGp.getD t.2.1 0) (eFp.getD (5 - t.2.1) 0)))
                (eEta.getD (5 - t.2.2.1) 0)
          (acc + term) % M) e0)
        (l.foldl (fun acc t ↦
          let term := match t.1 with
            | true => ((2 * t.2.2.2).natAbs : ℤ) *
                ((mH * (mGp.getD t.2.1 0 * mFp.getD (3 - t.2.1) 0)) * mEta.getD (5 - t.2.2.1) 0)
            | false => (t.2.2.2.natAbs : ℤ) *
                ((mPhi * (mGp.getD t.2.1 0 * mFp.getD (5 - t.2.1) 0)) * mEta.getD (5 - t.2.2.1) 0)
          acc + term) m0) := by
    intro l hl
    induction l with
    | nil => intro S0 e0 m0 h0; simpa [y109SumPS] using h0
    | cons t rest ih =>
      intro S0 e0 m0 h0
      have hvt := hl t List.mem_cons_self
      rcases t with ⟨b, i, j, c⟩
      dsimp only at hvt
      cases b
      · have hT := (cert_mul_modP (cert_mul_modP hPhi
            (cert_mul_modP (hGp i (by omega)) (hFp (5 - i) (by omega))))
            (hEta (5 - j) (by omega))).C_mul c
        rw [← Int.natCast_natAbs c] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [y109SumPS, y109TermPS, List.foldl_cons, add_assoc] using hrec
      · have hT := (cert_mul_modP (cert_mul_modP hH
            (cert_mul_modP (hGp i (by omega)) (hFp (3 - i) (by omega))))
            (hEta (5 - j) (by omega))).C_mul (2 * c)
        rw [← Int.natCast_natAbs (2 * c)] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [y109SumPS, y109TermPS, List.foldl_cons, add_assoc] using hrec
  have h := hFold cY109 cY109_bound (Cert.zero B 220)
  rw [zero_add] at h
  exact h

/-- **Weight-24 Sturm identity** for `Y = 2y + x` on `Γ₀(109)`. -/
theorem sturm24_Y109 : y109SumMF cY109 cY109_bound = 0 := by
  refine modularForm_eq_of_cert prime_109 (K := 220) (by decide)
    (A := y109SumPS cY109) (B := 0) (map_y109Sum cY109 cY109_bound) ?_
    (cert_Y109_pipeline_gen B_Y109) eY109_raw_mod mY109_raw_lt
  rw [map_zero, qExpansion_eq_qExpansionAt, map_zero]

theorem y109TermMF_apply (t : Bool × ℕ × ℕ × ℤ)
    (ht : (t.1 = true → t.2.1 ≤ 3) ∧ t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 4) (τ : ℍ) :
    y109TermMF t ht τ =
      if t.1 then
        (2 * (t.2.2.2 : ℂ)) * ((h109MF τ * (G109MF τ ^ t.2.1 * F109MF τ ^ (3 - t.2.1))) *
          eta109 (5 - t.2.2.1) (by omega) τ)
      else
        (t.2.2.2 : ℂ) * ((phi109MF τ * (G109MF τ ^ t.2.1 * F109MF τ ^ (5 - t.2.1))) *
          eta109 (5 - t.2.2.1) (by omega) τ) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · change (c : ℂ) * ((phi109MF τ * (mfPowN G109MF i τ * mfPowN F109MF (5 - i) τ)) *
      eta109 (5 - j) (by omega) τ) = _
    simp only [mfPowN_apply, Bool.false_eq_true, ↓reduceIte]
  · change (2 * (c : ℂ)) * ((h109MF τ * (mfPowN G109MF i τ * mfPowN F109MF (3 - i) τ)) *
      eta109 (5 - j) (by omega) τ) = _
    simp only [mfPowN_apply, ↓reduceIte]

theorem apply_Y109_sum (l : List (Bool × ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, (t.1 = true → t.2.1 ≤ 3) ∧ t.2.1 ≤ 5 ∧ t.2.2.1 ≤ 4) (τ : ℍ) :
    y109SumMF l hl τ =
      (l.map fun t ↦
        if t.1 then
          (2 * (t.2.2.2 : ℂ)) * ((h109MF τ * (G109MF τ ^ t.2.1 * F109MF τ ^ (3 - t.2.1))) *
            (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (5 - t.2.2.1)) *
              ModularForm.eta (109 * (τ : ℂ)) ^ (2 * (5 - t.2.2.1))))
        else
          (t.2.2.2 : ℂ) * ((phi109MF τ * (G109MF τ ^ t.2.1 * F109MF τ ^ (5 - t.2.1))) *
            (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (5 - t.2.2.1)) *
              ModularForm.eta (109 * (τ : ℂ)) ^ (2 * (5 - t.2.2.1))))).sum := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    change y109TermMF t (hl t List.mem_cons_self) τ +
        y109SumMF rest (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) τ = _
    rw [y109TermMF_apply, eta109_apply, ih, List.map_cons, List.sum_cons]

/-- Pointwise evaluation of `sturm24_Y109` on `ℍ`. -/
theorem apply_Y109 (τ : ℍ) :
    (cY109.map fun t ↦
      if t.1 then
        (2 * (t.2.2.2 : ℂ)) * ((h109MF τ * (G109MF τ ^ t.2.1 * F109MF τ ^ (3 - t.2.1))) *
          (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (5 - t.2.2.1)) *
            ModularForm.eta (109 * (τ : ℂ)) ^ (2 * (5 - t.2.2.1))))
      else
        (t.2.2.2 : ℂ) * ((phi109MF τ * (G109MF τ ^ t.2.1 * F109MF τ ^ (5 - t.2.1))) *
          (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (5 - t.2.2.1)) *
            ModularForm.eta (109 * (τ : ℂ)) ^ (2 * (5 - t.2.2.1))))).sum = 0 := by
  rw [← apply_Y109_sum cY109 cY109_bound τ, sturm24_Y109]
  rfl

/-! ## Certificate B: weight-32 `E₄`-relation (Sturm bound 293) -/

set_option maxRecDepth 20000 in
theorem cE109_bound : ∀ t ∈ cE109, t.2.1 ≤ 8 ∧ t.2.2.1 ≤ 8 := by decide +kernel

noncomputable def e4_109TermMF (t : Bool × ℕ × ℕ × ℤ) (ht : t.2.1 ≤ 8 ∧ t.2.2.1 ≤ 8) :
    ModularForm (Γ 109) 32 :=
  (t.2.2.2 : ℂ) • ModularForm.mcast (b := 32) (by omega)
    (((if t.1 then e4Form 109 else e4NForm 109).mul
        ((mfPowN G109MF t.2.1).mul (mfPowN F109MF (8 - t.2.1)))).mul
      (eta109 (9 - t.2.2.1) (by omega)))

noncomputable def e4_109TermPS (t : Bool × ℕ × ℕ × ℤ) : ℤ⟦X⟧ :=
  C t.2.2.2 * (((if t.1 then e4Z else e4NZ 109) * (G109 ^ t.2.1 * F109 ^ (8 - t.2.1))) *
    eta109Z (9 - t.2.2.1))

theorem map_e4_109Term (t : Bool × ℕ × ℕ × ℤ) (ht : t.2.1 ≤ 8 ∧ t.2.2.1 ≤ 8) :
    PowerSeries.map (Int.castRingHom ℂ) (e4_109TermPS t) = qExpansion 1 (e4_109TermMF t ht) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · simp only [e4_109TermPS, e4_109TermMF, Bool.false_eq_true, ↓reduceIte, qExpansion_smulN,
      ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C,
      map_e4NZ, map_G109, map_F109, map_eta109Z (9 - j) (by omega)]
    rfl
  · simp only [e4_109TermPS, e4_109TermMF, ↓reduceIte, qExpansion_smulN,
      ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C,
      map_e4Z 109, map_G109, map_F109, map_eta109Z (9 - j) (by omega)]
    rfl

noncomputable def e4_109SumMF : (l : List (Bool × ℕ × ℕ × ℤ)) →
    (∀ t ∈ l, t.2.1 ≤ 8 ∧ t.2.2.1 ≤ 8) → ModularForm (Γ 109) 32
  | [], _ => 0
  | t :: l, hl =>
    e4_109TermMF t (hl t List.mem_cons_self) +
      e4_109SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))

noncomputable def e4_109SumPS : List (Bool × ℕ × ℕ × ℤ) → ℤ⟦X⟧
  | [] => 0
  | t :: l => e4_109TermPS t + e4_109SumPS l

theorem map_e4_109Sum (l : List (Bool × ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.2.1 ≤ 8 ∧ t.2.2.1 ≤ 8) :
    PowerSeries.map (Int.castRingHom ℂ) (e4_109SumPS l) = qExpansion 1 (e4_109SumMF l hl) := by
  induction l with
  | nil =>
    simp only [e4_109SumPS, e4_109SumMF, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    change PowerSeries.map (Int.castRingHom ℂ) (e4_109TermPS t + e4_109SumPS l) =
      qExpansion 1 ⇑(e4_109TermMF t (hl t List.mem_cons_self) +
        e4_109SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)))
    rw [map_add, qExpansion_addN, map_e4_109Term, ih]

private theorem cert_E4_109_pipeline_gen (B : ℤ) :
    Cert B 293 (e4_109SumPS cE109 - 0) (evalE4_109Pipeline B (B ^ 294)) nuE4_109Pipeline := by
  rw [sub_zero]
  let M : ℤ := B ^ 294
  set eTh : List ℤ := (List.range 9).map fun i ↦ packIP B ((sh109 i).take 294)
  set mTh : List ℤ := (List.range 9).map fun i ↦ packIP 1 ((sh109 i).take 294)
  have hTh : ∀ i < 9, Cert B 293 (thetaZ (lat109 i)) (eTh.getD i 0) (mTh.getD i 0) := by
    intro i hi
    rw [getD_range_map' 9 _ 0 hi, getD_range_map' 9 _ 0 hi]
    exact cert_of_agree_pure B (agreeTo_takeN (agree109_all i hi) (by omega))
      (len_take_of_le (by rw [sh109_len i hi]; omega))
  have hP := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 293) agreeZ_pent348 (by omega))
    (len_take_of_le (by rw [length_pentTab348]; omega))
  have hPN := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 293) agreeZ_pent109_348 (by omega))
    (len_take_of_le (by rw [length_pent109Tab348]; omega))
  have hE4 := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 293) agreeZ_e4_348 (by omega))
    (len_take_of_le (by rw [length_e4Tab348]; omega))
  have hE4N := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 293) agreeZ_e4N109_348 (by omega))
    (len_take_of_le (by rw [length_e4N109Tab348]; omega))
  set eEta := (List.range 10).map
    (evalEta109_K B M (packZP B (pentTab348.take 294)) (packZP B (pent109Tab348.take 294)))
  set mEta := (List.range 10).map
    (nuEta109_K (packZAbsP (pentTab348.take 294)) (packZAbsP (pent109Tab348.take 294)))
  have hEta : ∀ r < 10, Cert B 293 (eta109Z r) (eEta.getD r 0) (mEta.getD r 0) := by
    intro r hr
    rw [getD_range_map' 10 _ 0 hr, getD_range_map' 10 _ 0 hr]
    simpa only [evalEta109_K, nuEta109_K, eta109Z, M] using
      cert_etaTwoZ_pure (N := 109) (24 - 2 * r) (2 * r) (1 + 9 * r) hP hPN
  have hF : Cert B 293 F109 (2 * (eTh.getD 7 0 - eTh.getD 2 0))
      (2 * (mTh.getD 7 0 + mTh.getD 2 0)) := by
    simpa only [F109, lat109, show |(2 : ℤ)| = 2 by decide] using
      ((hTh 7 (by decide)).sub (hTh 2 (by decide))).C_mul 2
  have hG : Cert B 293 G109
      (2 * (((-2) * eTh.getD 0 0 + 2 * eTh.getD 2 0) + 2 * eTh.getD 3 0 +
        (eTh.getD 7 0 - eTh.getD 8 0)))
      (2 * (((2 * mTh.getD 0 0 + 2 * mTh.getD 2 0) + 2 * mTh.getD 3 0) +
        (mTh.getD 7 0 + mTh.getD 8 0))) := by
    simpa only [G109, lat109, show |(2 : ℤ)| = 2 by decide, show |(-2 : ℤ)| = 2 by decide] using
      (((((hTh 0 (by decide)).C_mul (-2)).add ((hTh 2 (by decide)).C_mul 2)).add
        ((hTh 3 (by decide)).C_mul 2)).add ((hTh 7 (by decide)).sub (hTh 8 (by decide)))).C_mul 2
  set eFp := (List.range 9).map (powModP M (2 * (eTh.getD 7 0 - eTh.getD 2 0)))
  set eGp := (List.range 9).map (powModP M (2 * (((-2) * eTh.getD 0 0 + 2 * eTh.getD 2 0) +
    2 * eTh.getD 3 0 + (eTh.getD 7 0 - eTh.getD 8 0))))
  set mFp := (List.range 9).map (fun k ↦ (2 * (mTh.getD 7 0 + mTh.getD 2 0)) ^ k)
  set mGp := (List.range 9).map (fun k ↦ (2 * (((2 * mTh.getD 0 0 + 2 * mTh.getD 2 0) +
    2 * mTh.getD 3 0) + (mTh.getD 7 0 + mTh.getD 8 0))) ^ k)
  have hFp : ∀ k < 9, Cert B 293 (F109 ^ k) (eFp.getD k 0) (mFp.getD k 0) := fun k hk ↦ by
    rw [getD_range_map' 9 _ 0 hk, getD_range_map' 9 _ 0 hk]
    exact cert_pow_modP hF k
  have hGp : ∀ k < 9, Cert B 293 (G109 ^ k) (eGp.getD k 0) (mGp.getD k 0) := fun k hk ↦ by
    rw [getD_range_map' 9 _ 0 hk, getD_range_map' 9 _ 0 hk]
    exact cert_pow_modP hG k
  have hFold : ∀ (l : List (Bool × ℕ × ℕ × ℤ)),
      (∀ t ∈ l, t.2.1 ≤ 8 ∧ t.2.2.1 ≤ 8) →
      ∀ {S0 : ℤ⟦X⟧} {e0 m0 : ℤ}, Cert B 293 S0 e0 m0 →
      Cert B 293 (S0 + e4_109SumPS l)
        (l.foldl (fun acc t ↦
          let eEf := if t.1 then packZP B (e4Tab348.take 294) else packZP B (e4N109Tab348.take 294)
          let term := t.2.2.2 * mulModP M
            (mulModP M eEf (mulModP M (eGp.getD t.2.1 0) (eFp.getD (8 - t.2.1) 0)))
            (eEta.getD (9 - t.2.2.1) 0)
          (acc + term) % M) e0)
        (l.foldl (fun acc t ↦
          let mEf := if t.1 then packZAbsP (e4Tab348.take 294) else packZAbsP (e4N109Tab348.take 294)
          let term := (t.2.2.2.natAbs : ℤ) *
            ((mEf * (mGp.getD t.2.1 0 * mFp.getD (8 - t.2.1) 0)) * mEta.getD (9 - t.2.2.1) 0)
          acc + term) m0) := by
    intro l hl
    induction l with
    | nil => intro S0 e0 m0 h0; simpa [e4_109SumPS] using h0
    | cons t rest ih =>
      intro S0 e0 m0 h0
      have hvt := hl t List.mem_cons_self
      rcases t with ⟨b, i, j, c⟩
      dsimp only at hvt
      cases b
      · have hT := (cert_mul_modP (cert_mul_modP hE4N
            (cert_mul_modP (hGp i (by omega)) (hFp (8 - i) (by omega))))
            (hEta (9 - j) (by omega))).C_mul c
        rw [← Int.natCast_natAbs c] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [e4_109SumPS, e4_109TermPS, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
          add_assoc] using hrec
      · have hT := (cert_mul_modP (cert_mul_modP hE4
            (cert_mul_modP (hGp i (by omega)) (hFp (8 - i) (by omega))))
            (hEta (9 - j) (by omega))).C_mul c
        rw [← Int.natCast_natAbs c] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [e4_109SumPS, e4_109TermPS, ↓reduceIte, List.foldl_cons, add_assoc] using hrec
  simpa only [zero_add, evalE4_109Pipeline, nuE4_109Pipeline] using
    hFold cE109 cE109_bound (Cert.zero B 293)

/-- **Weight-32 Sturm identity** relating `E₄(z)`, `E₄(109 z)`, `x`, and `t₁₀₉` on `Γ₀(109)`. -/
theorem sturm32_E4_109 : e4_109SumMF cE109 cE109_bound = 0 := by
  refine modularForm_eq_of_cert prime_109 (K := 293) (by decide)
    (A := e4_109SumPS cE109) (B := 0) (map_e4_109Sum cE109 cE109_bound) ?_
    (cert_E4_109_pipeline_gen B_E109) eE4_109_raw_mod mE4_109_raw_lt
  rw [map_zero, qExpansion_eq_qExpansionAt, map_zero]

theorem e4_109TermMF_apply (t : Bool × ℕ × ℕ × ℤ) (ht : t.2.1 ≤ 8 ∧ t.2.2.1 ≤ 8) (τ : ℍ) :
    e4_109TermMF t ht τ =
      (t.2.2.2 : ℂ) * (((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 109 • τ)) *
        (G109MF τ ^ t.2.1 * F109MF τ ^ (8 - t.2.1))) *
        eta109 (9 - t.2.2.1) (by omega) τ) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · change (c : ℂ) * (((e4NForm 109 τ) * (mfPowN G109MF i τ * mfPowN F109MF (8 - i) τ)) *
      eta109 (9 - j) (by omega) τ) = _
    simp only [e4NForm_apply, mfPowN_apply, Bool.false_eq_true, ↓reduceIte]
  · change (c : ℂ) * (((e4Form 109 τ) * (mfPowN G109MF i τ * mfPowN F109MF (8 - i) τ)) *
      eta109 (9 - j) (by omega) τ) = _
    simp only [e4Form_apply, mfPowN_apply, ↓reduceIte]

theorem apply_E4_109_sum (l : List (Bool × ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, t.2.1 ≤ 8 ∧ t.2.2.1 ≤ 8) (τ : ℍ) :
    e4_109SumMF l hl τ =
      (l.map fun t ↦
        (t.2.2.2 : ℂ) * (((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 109 • τ)) *
          (G109MF τ ^ t.2.1 * F109MF τ ^ (8 - t.2.1))) *
          (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (9 - t.2.2.1)) *
            ModularForm.eta (109 * (τ : ℂ)) ^ (2 * (9 - t.2.2.1))))).sum := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    change e4_109TermMF t (hl t List.mem_cons_self) τ +
        e4_109SumMF rest (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) τ = _
    rw [e4_109TermMF_apply, eta109_apply, ih, List.map_cons, List.sum_cons]

/-- Pointwise evaluation of `sturm32_E4_109` on `ℍ`. -/
theorem apply_E4_109 (τ : ℍ) :
    (cE109.map fun t ↦
      (t.2.2.2 : ℂ) * (((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 109 • τ)) *
        (G109MF τ ^ t.2.1 * F109MF τ ^ (8 - t.2.1))) *
        (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (9 - t.2.2.1)) *
          ModularForm.eta (109 * (τ : ℂ)) ^ (2 * (9 - t.2.2.1))))).sum = 0 := by
  rw [← apply_E4_109_sum cE109 cE109_bound τ, sturm32_E4_109]
  rfl

end TauTrack.Level109
