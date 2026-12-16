/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level67.Cert67_MA
import TauTrack.Level67.BaseCert67_Raw

/-!
# Certified level-67 CM evaluation identities (both weight 44, Sturm bound 249)

Lifts the zero-import Kronecker certificates in `BaseCert67_Raw` to two weight-44 modular-form
identities on `Γ₀(67)`:

* `sturm44_Y67`: `Y · P₁(x, t) + 4 P₂(x, t) = 0` cleared by `F₆₇⁶ · φ₆₇ · e2_10³`.
* `sturm44_E67`: `Y · P₁e(x, t, E₄/E₄(67·)) + 4 P₂e(x, t, E₄/E₄(67·)) = 0` cleared by
  `E₄(67·) · F₆₇⁵ · φ₆₇ · e2_10³`.

Combined at `τ₁ = (−20 + √−2) / 67`, these algebraically pin `x(τ₁) = −5/2` and
`y(τ₁) = −1/2 + √−2 / 4`.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level67

open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge
open TauTrack.HeegnerDenom.DeltaFormN

private theorem fact_prime_67_bcert : Fact (Nat.Prime 67) := ⟨prime_67⟩
attribute [local instance] fact_prime_67_bcert

private theorem getD_range_map67' {β : Type*} (n : ℕ) (f : ℕ → β) (b0 : β) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k b0 = f k := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

private theorem len_take_of_le67 {α : Type*} {l : List α} {n : ℕ} (h : n ≤ l.length) :
    (l.take n).length = n := by
  simp [h]

private theorem cert_dprod67Mod {B : ℤ} {K : ℕ} {eTh mTh deTh dmTh : List ℤ}
    (hTh : ∀ i < 6, Cert B K (thetaZ (lat67 i)) (eTh.getD i 0) (mTh.getD i 0))
    (hdTh : ∀ i < 6, Cert B K (Szpiro.Cartier.theta (thetaZ (lat67 i))) (deTh.getD i 0) (dmTh.getD i 0))
    {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    Cert B K (Szpiro.Cartier.theta (thetaZ (lat67 i) * thetaZ (lat67 j)))
      (evalDP67 (B ^ (K + 1)) eTh deTh i j) (nuDP67 mTh dmTh i j) := by
  rw [Szpiro.Cartier.theta_mul]
  exact cert_mod_eq ((cert_mul_modP (hdTh i hi) (hTh j hj)).add (cert_mul_modP (hTh i hi) (hdTh j hj)))

private theorem cert_DF67Mod {B : ℤ} {K : ℕ} {eTh mTh deTh dmTh : List ℤ}
    (hTh : ∀ i < 6, Cert B K (thetaZ (lat67 i)) (eTh.getD i 0) (mTh.getD i 0))
    (hdTh : ∀ i < 6, Cert B K (Szpiro.Cartier.theta (thetaZ (lat67 i))) (deTh.getD i 0) (dmTh.getD i 0)) :
    Cert B K (Szpiro.Cartier.theta F67) (evalDF67Mod (B ^ (K + 1)) eTh deTh) (nuDF67Mod mTh dmTh) := by
  have dp {i j : ℕ} (hi : i < 6) (hj : j < 6) := cert_dprod67Mod hTh hdTh hi hj
  have h := cert_mod_eq
    ((((((((dp (i := 0) (j := 0) (by decide) (by decide)).C_mul 6).add
      ((dp (i := 0) (j := 1) (by decide) (by decide)).C_mul (-12))).add
      ((dp (i := 0) (j := 3) (by decide) (by decide)).C_mul (-2))).add
      ((dp (i := 0) (j := 5) (by decide) (by decide)).C_mul (-6))).add
      ((dp (i := 1) (j := 1) (by decide) (by decide)).C_mul 6)).add
      ((dp (i := 1) (j := 3) (by decide) (by decide)).C_mul 2)).add
      ((dp (i := 1) (j := 5) (by decide) (by decide)).C_mul 6))
  simpa only [F67, lat67, evalDF67Mod, nuDF67Mod, Szpiro.Cartier.theta_C_mul,
    Szpiro.Cartier.theta_add, show |(6 : ℤ)| = 6 by decide, show |(-12 : ℤ)| = 12 by decide,
    show |(-2 : ℤ)| = 2 by decide, show |(-6 : ℤ)| = 6 by decide,
    show |(2 : ℤ)| = 2 by decide] using h

private theorem cert_DG67Mod {B : ℤ} {K : ℕ} {eTh mTh deTh dmTh : List ℤ}
    (hTh : ∀ i < 6, Cert B K (thetaZ (lat67 i)) (eTh.getD i 0) (mTh.getD i 0))
    (hdTh : ∀ i < 6, Cert B K (Szpiro.Cartier.theta (thetaZ (lat67 i))) (deTh.getD i 0) (dmTh.getD i 0)) :
    Cert B K (Szpiro.Cartier.theta G67) (evalDG67Mod (B ^ (K + 1)) eTh deTh) (nuDG67Mod mTh dmTh) := by
  have dp {i j : ℕ} (hi : i < 6) (hj : j < 6) := cert_dprod67Mod hTh hdTh hi hj
  have h := cert_mod_eq
    ((((((((((((((dp (i := 0) (j := 0) (by decide) (by decide)).C_mul (-20)).add
      ((dp (i := 0) (j := 1) (by decide) (by decide)).C_mul 27)).add
      ((dp (i := 0) (j := 2) (by decide) (by decide)).C_mul (-4))).add
      ((dp (i := 0) (j := 3) (by decide) (by decide)).C_mul (-2))).add
      ((dp (i := 0) (j := 4) (by decide) (by decide)).C_mul 4)).add
      ((dp (i := 0) (j := 5) (by decide) (by decide)).C_mul 15)).add
      ((dp (i := 1) (j := 1) (by decide) (by decide)).C_mul (-7))).add
      ((dp (i := 1) (j := 3) (by decide) (by decide)).C_mul (-4))).add
      ((dp (i := 1) (j := 5) (by decide) (by decide)).C_mul (-9))).add
      ((dp (i := 2) (j := 2) (by decide) (by decide)).C_mul 4)).add
      ((dp (i := 2) (j := 3) (by decide) (by decide)).C_mul (-2))).add
      ((dp (i := 2) (j := 4) (by decide) (by decide)).C_mul (-4))).add
      ((dp (i := 2) (j := 5) (by decide) (by decide)).C_mul 2))
  simpa only [G67, lat67, evalDG67Mod, nuDG67Mod, Szpiro.Cartier.theta_C_mul,
    Szpiro.Cartier.theta_add, show |(-20 : ℤ)| = 20 by decide, show |(27 : ℤ)| = 27 by decide,
    show |(-4 : ℤ)| = 4 by decide, show |(-2 : ℤ)| = 2 by decide,
    show |(4 : ℤ)| = 4 by decide, show |(15 : ℤ)| = 15 by decide,
    show |(-7 : ℤ)| = 7 by decide, show |(-9 : ℤ)| = 9 by decide,
    show |(2 : ℤ)| = 2 by decide] using h

/-! ## Certificate A: weight-44 `Y`-relation (Sturm bound 249) -/

theorem cY67_bound : ∀ t ∈ cY67, (t.1 = true → t.2.1 ≤ 4) ∧ t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6 := by
  decide

noncomputable def y67TermMF (t : Bool × ℕ × ℕ × ℤ)
    (ht : (t.1 = true → t.2.1 ≤ 4) ∧ t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6) : ModularForm (Γ 67) 44 :=
  match h : t.1 with
  | true =>
    (t.2.2.2 : ℂ) • ModularForm.mcast (b := 44) (by have := ht.1 h; omega)
      ((h67MF.mul ((mfPowN G67MF t.2.1).mul (mfPowN F67MF (4 - t.2.1)))).mul
        (etaT67 t.2.2.1 (by omega)))
  | false =>
    (t.2.2.2 : ℂ) • ModularForm.mcast (b := 44) (by omega)
      ((phi67MF.mul ((mfPowN G67MF t.2.1).mul (mfPowN F67MF (6 - t.2.1)))).mul
        (etaT67 t.2.2.1 (by omega)))

noncomputable def y67TermPS (t : Bool × ℕ × ℕ × ℤ) : ℤ⟦X⟧ :=
  match t.1 with
  | true => C t.2.2.2 * ((h67 * (G67 ^ t.2.1 * F67 ^ (4 - t.2.1))) * etaT67Z t.2.2.1)
  | false => C t.2.2.2 * ((phi67 * (G67 ^ t.2.1 * F67 ^ (6 - t.2.1))) * etaT67Z t.2.2.1)

theorem map_y67Term (t : Bool × ℕ × ℕ × ℤ)
    (ht : (t.1 = true → t.2.1 ≤ 4) ∧ t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6) :
    PowerSeries.map (Int.castRingHom ℂ) (y67TermPS t) = qExpansion 1 (y67TermMF t ht) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · simp only [y67TermPS, y67TermMF, qExpansion_smulN, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C, map_phi67, map_G67, map_F67,
      map_etaT67Z j (by omega)]
    rfl
  · simp only [y67TermPS, y67TermMF, qExpansion_smulN, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C, map_h67, map_G67, map_F67,
      map_etaT67Z j (by omega)]
    rfl

noncomputable def y67SumMF : (l : List (Bool × ℕ × ℕ × ℤ)) →
    (∀ t ∈ l, (t.1 = true → t.2.1 ≤ 4) ∧ t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6) → ModularForm (Γ 67) 44
  | [], _ => 0
  | t :: l, hl =>
    y67TermMF t (hl t List.mem_cons_self) +
      y67SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))

noncomputable def y67SumPS : List (Bool × ℕ × ℕ × ℤ) → ℤ⟦X⟧
  | [] => 0
  | t :: l => y67TermPS t + y67SumPS l

theorem map_y67Sum (l : List (Bool × ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, (t.1 = true → t.2.1 ≤ 4) ∧ t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6) :
    PowerSeries.map (Int.castRingHom ℂ) (y67SumPS l) = qExpansion 1 (y67SumMF l hl) := by
  induction l with
  | nil =>
    simp only [y67SumPS, y67SumMF, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    change PowerSeries.map (Int.castRingHom ℂ) (y67TermPS t + y67SumPS l) =
      qExpansion 1 ⇑(y67TermMF t (hl t List.mem_cons_self) +
        y67SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)))
    rw [map_add, qExpansion_addN, map_y67Term, ih]

private theorem cert_Y67_pipeline_gen (B : ℤ) :
    Cert B 249 (y67SumPS cY67 - 0) (evalY67Pipeline B (B ^ 250)) nuY67Pipeline := by
  rw [sub_zero]
  let M : ℤ := B ^ 250
  set eTh : List ℤ := (List.range 6).map fun i ↦ packIP B ((sh67 i).take 250)
  set mTh : List ℤ := (List.range 6).map fun i ↦ packIP 1 ((sh67 i).take 250)
  set deTh : List ℤ := (List.range 6).map fun i ↦ packDP B 0 ((sh67 i).take 250)
  set dmTh : List ℤ := (List.range 6).map fun i ↦ packDP 1 0 ((sh67 i).take 250)
  have hTh : ∀ i < 6, Cert B 249 (thetaZ (lat67 i)) (eTh.getD i 0) (mTh.getD i 0) := by
    intro i hi
    rw [getD_range_map67' 6 _ 0 hi, getD_range_map67' 6 _ 0 hi]
    exact cert_of_agree_pure B (agreeTo_takeN (agree67_all i hi) (by omega))
      (len_take_of_le67 (by rw [sh67_len i hi]; omega))
  have hdTh : ∀ i < 6, Cert B 249 (Szpiro.Cartier.theta (thetaZ (lat67 i)))
      (deTh.getD i 0) (dmTh.getD i 0) := by
    intro i hi
    rw [getD_range_map67' 6 _ 0 hi, getD_range_map67' 6 _ 0 hi]
    exact cert_theta_of_agree_pure B (agreeTo_takeN (agree67_all i hi) (by omega))
      (len_take_of_le67 (by rw [sh67_len i hi]; omega))
  have hP := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 249) agreeZ_pent328 (by omega))
    (len_take_of_le67 (by rw [length_pentTab328]; omega))
  have hPN := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 249) agreeZ_pent67_328 (by omega))
    (len_take_of_le67 (by rw [length_pent67Tab328]; omega))
  set eEtaT := (List.range 7).map
    (evalEtaT67_K B M (packZP B (pentTab328.take 250)) (packZP B (pent67Tab328.take 250)))
  set mEtaT := (List.range 7).map
    (nuEtaT67_K (packZAbsP (pentTab328.take 250)) (packZAbsP (pent67Tab328.take 250)))
  have hEtaT : ∀ j < 7, Cert B 249 (etaT67Z j) (eEtaT.getD j 0) (mEtaT.getD j 0) := by
    intro j hj
    rw [getD_range_map67' 7 _ 0 hj, getD_range_map67' 7 _ 0 hj]
    simpa only [evalEtaT67_K, nuEtaT67_K, etaT67Z, M] using
      cert_etaTwoZ_pure (N := 67) (6 + 4 * j) (30 - 4 * j) (84 - 11 * j) hP hPN
  have hF := cert_F67Mod hTh
  have hG := cert_G67Mod hTh
  have hdF := cert_DF67Mod hTh hdTh
  have hdG := cert_DG67Mod hTh hdTh
  have hH : Cert B 249 h67
      ((mulModP M (evalF67Mod M eTh) (evalDG67Mod M eTh deTh) -
        mulModP M (evalG67Mod M eTh) (evalDF67Mod M eTh deTh)) % M)
      (nuF67Mod mTh * nuDG67Mod mTh dmTh + nuG67Mod mTh * nuDF67Mod mTh dmTh) :=
    cert_mod_eq ((cert_mul_modP hF hdG).sub (cert_mul_modP hG hdF))
  have hPhi : Cert B 249 phi67
      ((-2) * eTh.getD 1 0 + eTh.getD 3 0 + eTh.getD 5 0)
      (2 * mTh.getD 1 0 + mTh.getD 3 0 + mTh.getD 5 0) := by
    simpa only [phi67, lat67, show |(-2 : ℤ)| = 2 by decide] using
      (((hTh 1 (by decide)).C_mul (-2)).add (hTh 3 (by decide))).add (hTh 5 (by decide))
  set eFp := (List.range 7).map (powModP M (evalF67Mod M eTh))
  set eGp := (List.range 7).map (powModP M (evalG67Mod M eTh))
  set mFp := (List.range 7).map (fun k ↦ nuF67Mod mTh ^ k)
  set mGp := (List.range 7).map (fun k ↦ nuG67Mod mTh ^ k)
  have hFp : ∀ k < 7, Cert B 249 (F67 ^ k) (eFp.getD k 0) (mFp.getD k 0) := fun k hk ↦ by
    rw [getD_range_map67' 7 _ 0 hk, getD_range_map67' 7 _ 0 hk]; exact cert_pow_modP hF k
  have hGp : ∀ k < 7, Cert B 249 (G67 ^ k) (eGp.getD k 0) (mGp.getD k 0) := fun k hk ↦ by
    rw [getD_range_map67' 7 _ 0 hk, getD_range_map67' 7 _ 0 hk]; exact cert_pow_modP hG k
  set eH := (mulModP M (evalF67Mod M eTh) (evalDG67Mod M eTh deTh) -
      mulModP M (evalG67Mod M eTh) (evalDF67Mod M eTh deTh)) % M
  set mH := nuF67Mod mTh * nuDG67Mod mTh dmTh + nuG67Mod mTh * nuDF67Mod mTh dmTh
  set ePhi := (-2) * eTh.getD 1 0 + eTh.getD 3 0 + eTh.getD 5 0
  set mPhi := 2 * mTh.getD 1 0 + mTh.getD 3 0 + mTh.getD 5 0
  have hFold : ∀ (l : List (Bool × ℕ × ℕ × ℤ)),
      (∀ t ∈ l, (t.1 = true → t.2.1 ≤ 4) ∧ t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6) →
      ∀ {S0 : ℤ⟦X⟧} {e0 m0 : ℤ}, Cert B 249 S0 e0 m0 →
      Cert B 249 (S0 + y67SumPS l)
        (l.foldl (fun acc t ↦
          let term := match t.1 with
            | true => t.2.2.2 * mulModP M
                (mulModP M eH (mulModP M (eGp.getD t.2.1 0) (eFp.getD (4 - t.2.1) 0)))
                (eEtaT.getD t.2.2.1 0)
            | false => t.2.2.2 * mulModP M
                (mulModP M ePhi (mulModP M (eGp.getD t.2.1 0) (eFp.getD (6 - t.2.1) 0)))
                (eEtaT.getD t.2.2.1 0)
          (acc + term) % M) e0)
        (l.foldl (fun acc t ↦
          let term := match t.1 with
            | true => (t.2.2.2.natAbs : ℤ) *
                ((mH * (mGp.getD t.2.1 0 * mFp.getD (4 - t.2.1) 0)) * mEtaT.getD t.2.2.1 0)
            | false => (t.2.2.2.natAbs : ℤ) *
                ((mPhi * (mGp.getD t.2.1 0 * mFp.getD (6 - t.2.1) 0)) * mEtaT.getD t.2.2.1 0)
          acc + term) m0) := by
    intro l hl
    induction l with
    | nil => intro S0 e0 m0 h0; simpa [y67SumPS] using h0
    | cons t rest ih =>
      intro S0 e0 m0 h0
      have hvt := hl t List.mem_cons_self
      rcases t with ⟨b, i, j, c⟩
      dsimp only at hvt
      cases b
      · have hT := (cert_mul_modP (cert_mul_modP hPhi
            (cert_mul_modP (hGp i (by omega)) (hFp (6 - i) (by omega))))
            (hEtaT j (by omega))).C_mul c
        rw [← Int.natCast_natAbs c] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [y67SumPS, y67TermPS, List.foldl_cons, add_assoc] using hrec
      · have hT := (cert_mul_modP (cert_mul_modP hH
            (cert_mul_modP (hGp i (by omega)) (hFp (4 - i) (by omega))))
            (hEtaT j (by omega))).C_mul c
        rw [← Int.natCast_natAbs c] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [y67SumPS, y67TermPS, List.foldl_cons, add_assoc] using hrec
  have h := hFold cY67 cY67_bound (Cert.zero B 249)
  rw [zero_add] at h
  exact h

/-- **Weight-44 Sturm identity** for `Y = 2y + 1` on `Γ₀(67)`. -/
theorem sturm44_Y67 : y67SumMF cY67 cY67_bound = 0 := by
  refine modularForm_eq_of_cert prime_67 (K := 249) (by decide)
    (A := y67SumPS cY67) (B := 0) (map_y67Sum cY67 cY67_bound) ?_
    (cert_Y67_pipeline_gen B_Y67) eY67_raw_mod mY67_raw_lt
  rw [map_zero, qExpansion_eq_qExpansionAt, map_zero]

theorem y67TermMF_apply (t : Bool × ℕ × ℕ × ℤ)
    (ht : (t.1 = true → t.2.1 ≤ 4) ∧ t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6) (τ : ℍ) :
    y67TermMF t ht τ =
      if t.1 then
        (t.2.2.2 : ℂ) * ((h67MF τ * (G67MF τ ^ t.2.1 * F67MF τ ^ (4 - t.2.1))) *
          etaT67 t.2.2.1 (by omega) τ)
      else
        (t.2.2.2 : ℂ) * ((phi67MF τ * (G67MF τ ^ t.2.1 * F67MF τ ^ (6 - t.2.1))) *
          etaT67 t.2.2.1 (by omega) τ) := by
  rcases t with ⟨b, i, j, c⟩
  dsimp only at ht
  cases b
  · change (c : ℂ) * ((phi67MF τ * ((mfPowN G67MF i τ) * (mfPowN F67MF (6 - i) τ))) *
      etaT67 j (by omega) τ) = _
    simp [mfPowN_apply]
  · change (c : ℂ) * ((h67MF τ * ((mfPowN G67MF i τ) * (mfPowN F67MF (4 - i) τ))) *
      etaT67 j (by omega) τ) = _
    simp [mfPowN_apply]

theorem y67SumMF_apply (l : List (Bool × ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, (t.1 = true → t.2.1 ≤ 4) ∧ t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6) (τ : ℍ) :
    y67SumMF l hl τ = (l.map fun t ↦
      if t.1 then
        (t.2.2.2 : ℂ) * ((h67MF τ * (G67MF τ ^ t.2.1 * F67MF τ ^ (4 - t.2.1))) *
          (ModularForm.eta (τ : ℂ) ^ (6 + 4 * t.2.2.1) *
            ModularForm.eta (67 * (τ : ℂ)) ^ (30 - 4 * t.2.2.1)))
      else
        (t.2.2.2 : ℂ) * ((phi67MF τ * (G67MF τ ^ t.2.1 * F67MF τ ^ (6 - t.2.1))) *
          (ModularForm.eta (τ : ℂ) ^ (6 + 4 * t.2.2.1) *
            ModularForm.eta (67 * (τ : ℂ)) ^ (30 - 4 * t.2.2.1)))).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change y67TermMF t (hl t List.mem_cons_self) τ +
      y67SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) τ = _
    rw [y67TermMF_apply, ih, List.map_cons, List.sum_cons, etaT67_apply]

/-- Pointwise evaluation of the weight-44 `Y`-relation on `ℍ`. -/
theorem apply_Y67 (τ : ℍ) :
    (cY67.map fun t ↦
      if t.1 then
        (t.2.2.2 : ℂ) * ((h67MF τ * (G67MF τ ^ t.2.1 * F67MF τ ^ (4 - t.2.1))) *
          (ModularForm.eta (τ : ℂ) ^ (6 + 4 * t.2.2.1) *
            ModularForm.eta (67 * (τ : ℂ)) ^ (30 - 4 * t.2.2.1)))
      else
        (t.2.2.2 : ℂ) * ((phi67MF τ * (G67MF τ ^ t.2.1 * F67MF τ ^ (6 - t.2.1))) *
          (ModularForm.eta (τ : ℂ) ^ (6 + 4 * t.2.2.1) *
            ModularForm.eta (67 * (τ : ℂ)) ^ (30 - 4 * t.2.2.1)))).sum = 0 := by
  rw [← y67SumMF_apply cY67 cY67_bound τ, sturm44_Y67]
  rfl

/-! ## Certificate B: weight-44 `(E₄, Y)`-relation (Sturm bound 249) -/

set_option maxRecDepth 20000 in
theorem cE67_bound :
    ∀ t ∈ cE67, (t.2.1 = true → t.2.2.1 ≤ 3) ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2.1 ≤ 6 := by
  decide +kernel

noncomputable def e67TermMF (t : Bool × Bool × ℕ × ℕ × ℤ)
    (ht : (t.2.1 = true → t.2.2.1 ≤ 3) ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2.1 ≤ 6) : ModularForm (Γ 67) 44 :=
  match t.1, h : t.2.1 with
  | true, true =>
    (t.2.2.2.2 : ℂ) • ModularForm.mcast (b := 44) (by have := ht.1 h; omega)
      ((((e4Form 67).mul h67MF).mul ((mfPowN G67MF t.2.2.1).mul (mfPowN F67MF (3 - t.2.2.1)))).mul
        (etaT67 t.2.2.2.1 (by omega)))
  | false, true =>
    (t.2.2.2.2 : ℂ) • ModularForm.mcast (b := 44) (by have := ht.1 h; omega)
      ((((e4NForm 67).mul h67MF).mul ((mfPowN G67MF t.2.2.1).mul (mfPowN F67MF (3 - t.2.2.1)))).mul
        (etaT67 t.2.2.2.1 (by omega)))
  | true, false =>
    (t.2.2.2.2 : ℂ) • ModularForm.mcast (b := 44) (by omega)
      ((((e4Form 67).mul phi67MF).mul ((mfPowN G67MF t.2.2.1).mul (mfPowN F67MF (5 - t.2.2.1)))).mul
        (etaT67 t.2.2.2.1 (by omega)))
  | false, false =>
    (t.2.2.2.2 : ℂ) • ModularForm.mcast (b := 44) (by omega)
      ((((e4NForm 67).mul phi67MF).mul ((mfPowN G67MF t.2.2.1).mul (mfPowN F67MF (5 - t.2.2.1)))).mul
        (etaT67 t.2.2.2.1 (by omega)))

noncomputable def e67TermPS (t : Bool × Bool × ℕ × ℕ × ℤ) : ℤ⟦X⟧ :=
  match t.1, t.2.1 with
  | true, true => C t.2.2.2.2 * (((e4Z * h67) * (G67 ^ t.2.2.1 * F67 ^ (3 - t.2.2.1))) * etaT67Z t.2.2.2.1)
  | false, true => C t.2.2.2.2 * (((e4NZ 67 * h67) * (G67 ^ t.2.2.1 * F67 ^ (3 - t.2.2.1))) * etaT67Z t.2.2.2.1)
  | true, false => C t.2.2.2.2 * (((e4Z * phi67) * (G67 ^ t.2.2.1 * F67 ^ (5 - t.2.2.1))) * etaT67Z t.2.2.2.1)
  | false, false => C t.2.2.2.2 * (((e4NZ 67 * phi67) * (G67 ^ t.2.2.1 * F67 ^ (5 - t.2.2.1))) * etaT67Z t.2.2.2.1)

theorem map_e67Term (t : Bool × Bool × ℕ × ℕ × ℤ)
    (ht : (t.2.1 = true → t.2.2.1 ≤ 3) ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2.1 ≤ 6) :
    PowerSeries.map (Int.castRingHom ℂ) (e67TermPS t) = qExpansion 1 (e67TermMF t ht) := by
  rcases t with ⟨e, y, i, j, c⟩
  dsimp only at ht
  cases e <;> cases y
  · simp only [e67TermPS, e67TermMF, qExpansion_smulN, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C, map_e4NZ 67, map_phi67,
      map_G67, map_F67, map_etaT67Z j (by omega)]
    rfl
  · simp only [e67TermPS, e67TermMF, qExpansion_smulN, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C, map_e4NZ 67, map_h67,
      map_G67, map_F67, map_etaT67Z j (by omega)]
    rfl
  · simp only [e67TermPS, e67TermMF, qExpansion_smulN, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C, map_e4Z 67, map_phi67,
      map_G67, map_F67, map_etaT67Z j (by omega)]
    rfl
  · simp only [e67TermPS, e67TermMF, qExpansion_smulN, ModularForm.qExpansion_mcast,
      qExpansion_mul', qExpansion_mfPowN, map_mul, map_pow, map_C, map_e4Z 67, map_h67,
      map_G67, map_F67, map_etaT67Z j (by omega)]
    rfl

noncomputable def e67SumMF : (l : List (Bool × Bool × ℕ × ℕ × ℤ)) →
    (∀ t ∈ l, (t.2.1 = true → t.2.2.1 ≤ 3) ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2.1 ≤ 6) → ModularForm (Γ 67) 44
  | [], _ => 0
  | t :: l, hl =>
    e67TermMF t (hl t List.mem_cons_self) +
      e67SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))

noncomputable def e67SumPS : List (Bool × Bool × ℕ × ℕ × ℤ) → ℤ⟦X⟧
  | [] => 0
  | t :: l => e67TermPS t + e67SumPS l

theorem map_e67Sum (l : List (Bool × Bool × ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, (t.2.1 = true → t.2.2.1 ≤ 3) ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2.1 ≤ 6) :
    PowerSeries.map (Int.castRingHom ℂ) (e67SumPS l) = qExpansion 1 (e67SumMF l hl) := by
  induction l with
  | nil =>
    simp only [e67SumPS, e67SumMF, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    change PowerSeries.map (Int.castRingHom ℂ) (e67TermPS t + e67SumPS l) =
      qExpansion 1 ⇑(e67TermMF t (hl t List.mem_cons_self) +
        e67SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)))
    rw [map_add, qExpansion_addN, map_e67Term, ih]

private theorem cert_E67_pipeline_gen (B : ℤ) :
    Cert B 249 (e67SumPS cE67 - 0) (evalE67Pipeline B (B ^ 250)) nuE67Pipeline := by
  rw [sub_zero]
  let M : ℤ := B ^ 250
  set eTh : List ℤ := (List.range 6).map fun i ↦ packIP B ((sh67 i).take 250)
  set mTh : List ℤ := (List.range 6).map fun i ↦ packIP 1 ((sh67 i).take 250)
  set deTh : List ℤ := (List.range 6).map fun i ↦ packDP B 0 ((sh67 i).take 250)
  set dmTh : List ℤ := (List.range 6).map fun i ↦ packDP 1 0 ((sh67 i).take 250)
  have hTh : ∀ i < 6, Cert B 249 (thetaZ (lat67 i)) (eTh.getD i 0) (mTh.getD i 0) := by
    intro i hi
    rw [getD_range_map67' 6 _ 0 hi, getD_range_map67' 6 _ 0 hi]
    exact cert_of_agree_pure B (agreeTo_takeN (agree67_all i hi) (by omega))
      (len_take_of_le67 (by rw [sh67_len i hi]; omega))
  have hdTh : ∀ i < 6, Cert B 249 (Szpiro.Cartier.theta (thetaZ (lat67 i)))
      (deTh.getD i 0) (dmTh.getD i 0) := by
    intro i hi
    rw [getD_range_map67' 6 _ 0 hi, getD_range_map67' 6 _ 0 hi]
    exact cert_theta_of_agree_pure B (agreeTo_takeN (agree67_all i hi) (by omega))
      (len_take_of_le67 (by rw [sh67_len i hi]; omega))
  have hP := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 249) agreeZ_pent328 (by omega))
    (len_take_of_le67 (by rw [length_pentTab328]; omega))
  have hPN := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 249) agreeZ_pent67_328 (by omega))
    (len_take_of_le67 (by rw [length_pent67Tab328]; omega))
  have hE4 := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 249) agreeZ_e4_328 (by omega))
    (len_take_of_le67 (by rw [length_e4Tab328]; omega))
  have hE4N := cert_of_agree_zT_pure B (agreeTo_takeZ (M := 249) agreeZ_e4N67_328 (by omega))
    (len_take_of_le67 (by rw [length_e4N67Tab328]; omega))
  set eEtaT := (List.range 7).map
    (evalEtaT67_K B M (packZP B (pentTab328.take 250)) (packZP B (pent67Tab328.take 250)))
  set mEtaT := (List.range 7).map
    (nuEtaT67_K (packZAbsP (pentTab328.take 250)) (packZAbsP (pent67Tab328.take 250)))
  have hEtaT : ∀ j < 7, Cert B 249 (etaT67Z j) (eEtaT.getD j 0) (mEtaT.getD j 0) := by
    intro j hj
    rw [getD_range_map67' 7 _ 0 hj, getD_range_map67' 7 _ 0 hj]
    simpa only [evalEtaT67_K, nuEtaT67_K, etaT67Z, M] using
      cert_etaTwoZ_pure (N := 67) (6 + 4 * j) (30 - 4 * j) (84 - 11 * j) hP hPN
  have hF := cert_F67Mod hTh
  have hG := cert_G67Mod hTh
  have hdF := cert_DF67Mod hTh hdTh
  have hdG := cert_DG67Mod hTh hdTh
  have hH : Cert B 249 h67
      ((mulModP M (evalF67Mod M eTh) (evalDG67Mod M eTh deTh) -
        mulModP M (evalG67Mod M eTh) (evalDF67Mod M eTh deTh)) % M)
      (nuF67Mod mTh * nuDG67Mod mTh dmTh + nuG67Mod mTh * nuDF67Mod mTh dmTh) :=
    cert_mod_eq ((cert_mul_modP hF hdG).sub (cert_mul_modP hG hdF))
  have hPhi : Cert B 249 phi67
      ((-2) * eTh.getD 1 0 + eTh.getD 3 0 + eTh.getD 5 0)
      (2 * mTh.getD 1 0 + mTh.getD 3 0 + mTh.getD 5 0) := by
    simpa only [phi67, lat67, show |(-2 : ℤ)| = 2 by decide] using
      (((hTh 1 (by decide)).C_mul (-2)).add (hTh 3 (by decide))).add (hTh 5 (by decide))
  have hE4H := cert_mul_modP hE4 hH
  have hE4NH := cert_mul_modP hE4N hH
  have hE4Phi := cert_mul_modP hE4 hPhi
  have hE4NPhi := cert_mul_modP hE4N hPhi
  set eFp := (List.range 6).map (powModP M (evalF67Mod M eTh))
  set eGp := (List.range 6).map (powModP M (evalG67Mod M eTh))
  set mFp := (List.range 6).map (fun k ↦ nuF67Mod mTh ^ k)
  set mGp := (List.range 6).map (fun k ↦ nuG67Mod mTh ^ k)
  have hFp : ∀ k < 6, Cert B 249 (F67 ^ k) (eFp.getD k 0) (mFp.getD k 0) := fun k hk ↦ by
    rw [getD_range_map67' 6 _ 0 hk, getD_range_map67' 6 _ 0 hk]; exact cert_pow_modP hF k
  have hGp : ∀ k < 6, Cert B 249 (G67 ^ k) (eGp.getD k 0) (mGp.getD k 0) := fun k hk ↦ by
    rw [getD_range_map67' 6 _ 0 hk, getD_range_map67' 6 _ 0 hk]; exact cert_pow_modP hG k
  set eH := (mulModP M (evalF67Mod M eTh) (evalDG67Mod M eTh deTh) -
      mulModP M (evalG67Mod M eTh) (evalDF67Mod M eTh deTh)) % M
  set mH := nuF67Mod mTh * nuDG67Mod mTh dmTh + nuG67Mod mTh * nuDF67Mod mTh dmTh
  set ePhi := (-2) * eTh.getD 1 0 + eTh.getD 3 0 + eTh.getD 5 0
  set mPhi := 2 * mTh.getD 1 0 + mTh.getD 3 0 + mTh.getD 5 0
  set eE4H := mulModP M (packZP B (e4Tab328.take 250)) eH
  set eE4NH := mulModP M (packZP B (e4N67Tab328.take 250)) eH
  set eE4Phi := mulModP M (packZP B (e4Tab328.take 250)) ePhi
  set eE4NPhi := mulModP M (packZP B (e4N67Tab328.take 250)) ePhi
  set mE4H := packZAbsP (e4Tab328.take 250) * mH
  set mE4NH := packZAbsP (e4N67Tab328.take 250) * mH
  set mE4Phi := packZAbsP (e4Tab328.take 250) * mPhi
  set mE4NPhi := packZAbsP (e4N67Tab328.take 250) * mPhi
  have hFold : ∀ (l : List (Bool × Bool × ℕ × ℕ × ℤ)),
      (∀ t ∈ l, (t.2.1 = true → t.2.2.1 ≤ 3) ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2.1 ≤ 6) →
      ∀ {S0 : ℤ⟦X⟧} {e0 m0 : ℤ}, Cert B 249 S0 e0 m0 →
      Cert B 249 (S0 + e67SumPS l)
        (l.foldl (fun acc t ↦
          let term := match t.1, t.2.1 with
            | true, true => t.2.2.2.2 * mulModP M
                (mulModP M eE4H (mulModP M (eGp.getD t.2.2.1 0) (eFp.getD (3 - t.2.2.1) 0)))
                (eEtaT.getD t.2.2.2.1 0)
            | false, true => t.2.2.2.2 * mulModP M
                (mulModP M eE4NH (mulModP M (eGp.getD t.2.2.1 0) (eFp.getD (3 - t.2.2.1) 0)))
                (eEtaT.getD t.2.2.2.1 0)
            | true, false => t.2.2.2.2 * mulModP M
                (mulModP M eE4Phi (mulModP M (eGp.getD t.2.2.1 0) (eFp.getD (5 - t.2.2.1) 0)))
                (eEtaT.getD t.2.2.2.1 0)
            | false, false => t.2.2.2.2 * mulModP M
                (mulModP M eE4NPhi (mulModP M (eGp.getD t.2.2.1 0) (eFp.getD (5 - t.2.2.1) 0)))
                (eEtaT.getD t.2.2.2.1 0)
          (acc + term) % M) e0)
        (l.foldl (fun acc t ↦
          let term := match t.1, t.2.1 with
            | true, true => (t.2.2.2.2.natAbs : ℤ) *
                ((mE4H * (mGp.getD t.2.2.1 0 * mFp.getD (3 - t.2.2.1) 0)) * mEtaT.getD t.2.2.2.1 0)
            | false, true => (t.2.2.2.2.natAbs : ℤ) *
                ((mE4NH * (mGp.getD t.2.2.1 0 * mFp.getD (3 - t.2.2.1) 0)) * mEtaT.getD t.2.2.2.1 0)
            | true, false => (t.2.2.2.2.natAbs : ℤ) *
                ((mE4Phi * (mGp.getD t.2.2.1 0 * mFp.getD (5 - t.2.2.1) 0)) * mEtaT.getD t.2.2.2.1 0)
            | false, false => (t.2.2.2.2.natAbs : ℤ) *
                ((mE4NPhi * (mGp.getD t.2.2.1 0 * mFp.getD (5 - t.2.2.1) 0)) * mEtaT.getD t.2.2.2.1 0)
          acc + term) m0) := by
    intro l hl
    induction l with
    | nil => intro S0 e0 m0 h0; simpa [e67SumPS] using h0
    | cons t rest ih =>
      intro S0 e0 m0 h0
      have hvt := hl t List.mem_cons_self
      rcases t with ⟨e, y, i, j, c⟩
      dsimp only at hvt
      cases e <;> cases y
      · have hT := (cert_mul_modP (cert_mul_modP hE4NPhi
            (cert_mul_modP (hGp i (by omega)) (hFp (5 - i) (by omega))))
            (hEtaT j (by omega))).C_mul c
        rw [← Int.natCast_natAbs c] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [e67SumPS, e67TermPS, List.foldl_cons, add_assoc] using hrec
      · have hT := (cert_mul_modP (cert_mul_modP hE4NH
            (cert_mul_modP (hGp i (by omega)) (hFp (3 - i) (by omega))))
            (hEtaT j (by omega))).C_mul c
        rw [← Int.natCast_natAbs c] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [e67SumPS, e67TermPS, List.foldl_cons, add_assoc] using hrec
      · have hT := (cert_mul_modP (cert_mul_modP hE4Phi
            (cert_mul_modP (hGp i (by omega)) (hFp (5 - i) (by omega))))
            (hEtaT j (by omega))).C_mul c
        rw [← Int.natCast_natAbs c] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [e67SumPS, e67TermPS, List.foldl_cons, add_assoc] using hrec
      · have hT := (cert_mul_modP (cert_mul_modP hE4H
            (cert_mul_modP (hGp i (by omega)) (hFp (3 - i) (by omega))))
            (hEtaT j (by omega))).C_mul c
        rw [← Int.natCast_natAbs c] at hT
        have hrec := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) (cert_mod_eq (h0.add hT))
        simpa only [e67SumPS, e67TermPS, List.foldl_cons, add_assoc] using hrec
  have h := hFold cE67 cE67_bound (Cert.zero B 249)
  rw [zero_add] at h
  exact h

/-- **Weight-44 Sturm identity** for `(E₄, Y)` on `Γ₀(67)`. -/
theorem sturm44_E67 : e67SumMF cE67 cE67_bound = 0 := by
  refine modularForm_eq_of_cert prime_67 (K := 249) (by decide)
    (A := e67SumPS cE67) (B := 0) (map_e67Sum cE67 cE67_bound) ?_
    (cert_E67_pipeline_gen B_E67) eE67_raw_mod mE67_raw_lt
  rw [map_zero, qExpansion_eq_qExpansionAt, map_zero]

theorem e67TermMF_apply (t : Bool × Bool × ℕ × ℕ × ℤ)
    (ht : (t.2.1 = true → t.2.2.1 ≤ 3) ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2.1 ≤ 6) (τ : ℍ) :
    e67TermMF t ht τ =
      (t.2.2.2.2 : ℂ) *
        (((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 67 • τ)) *
          (if t.2.1 then h67MF τ else phi67MF τ)) *
          (G67MF τ ^ t.2.2.1 * F67MF τ ^ ((if t.2.1 then 3 else 5) - t.2.2.1))) *
        etaT67 t.2.2.2.1 (by omega) τ := by
  rcases t with ⟨e, y, i, j, c⟩
  dsimp only at ht
  cases e <;> cases y
  · change (c : ℂ) * (((e4NForm 67 τ * phi67MF τ) * (mfPowN G67MF i τ * mfPowN F67MF (5 - i) τ)) *
      etaT67 j (by omega) τ) = _
    simp [mfPowN_apply, e4NForm_apply]; ring
  · change (c : ℂ) * (((e4NForm 67 τ * h67MF τ) * (mfPowN G67MF i τ * mfPowN F67MF (3 - i) τ)) *
      etaT67 j (by omega) τ) = _
    simp [mfPowN_apply, e4NForm_apply]; ring
  · change (c : ℂ) * (((e4Form 67 τ * phi67MF τ) * (mfPowN G67MF i τ * mfPowN F67MF (5 - i) τ)) *
      etaT67 j (by omega) τ) = _
    simp [mfPowN_apply, e4Form_apply]; ring
  · change (c : ℂ) * (((e4Form 67 τ * h67MF τ) * (mfPowN G67MF i τ * mfPowN F67MF (3 - i) τ)) *
      etaT67 j (by omega) τ) = _
    simp [mfPowN_apply, e4Form_apply]; ring

theorem e67SumMF_apply (l : List (Bool × Bool × ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, (t.2.1 = true → t.2.2.1 ≤ 3) ∧ t.2.2.1 ≤ 5 ∧ t.2.2.2.1 ≤ 6) (τ : ℍ) :
    e67SumMF l hl τ = (l.map fun t ↦
      (t.2.2.2.2 : ℂ) *
        (((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 67 • τ)) *
          (if t.2.1 then h67MF τ else phi67MF τ)) *
          (G67MF τ ^ t.2.2.1 * F67MF τ ^ ((if t.2.1 then 3 else 5) - t.2.2.1))) *
        (ModularForm.eta (τ : ℂ) ^ (6 + 4 * t.2.2.2.1) *
          ModularForm.eta (67 * (τ : ℂ)) ^ (30 - 4 * t.2.2.2.1))).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change e67TermMF t (hl t List.mem_cons_self) τ +
      e67SumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) τ = _
    rw [e67TermMF_apply, ih, List.map_cons, List.sum_cons, etaT67_apply]

/-- Pointwise evaluation of the weight-44 `(E₄, Y)`-relation on `ℍ`. -/
theorem apply_E67 (τ : ℍ) :
    (cE67.map fun t ↦
      (t.2.2.2.2 : ℂ) *
        (((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 67 • τ)) *
          (if t.2.1 then h67MF τ else phi67MF τ)) *
          (G67MF τ ^ t.2.2.1 * F67MF τ ^ ((if t.2.1 then 3 else 5) - t.2.2.1))) *
        (ModularForm.eta (τ : ℂ) ^ (6 + 4 * t.2.2.2.1) *
          ModularForm.eta (67 * (τ : ℂ)) ^ (30 - 4 * t.2.2.2.1))).sum = 0 := by
  rw [← e67SumMF_apply cE67 cE67_bound τ, sturm44_E67]
  rfl

end TauTrack.Level67
