/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level109.Cert109_Eta
import TauTrack.Level109.Cert109_MA_Raw

/-!
# Certified weight-38 `MA_109` modular-form identity on `Γ₀(109)`

Lifts the zero-import Kronecker certificate `Cert109_MA_Raw` to:
`F₁₀₉ · MA_scaledF109 = denA₁₀₉ · G₁₀₉ · (E₄³ − 287496 Δ)² · η_{22, 2}` in `M₃₈(Γ₀(109))`,
by Sturm's bound `⌊38 · 110 / 12⌋ = 348`, certifying `A₁₀₉ = x · (j − 287496)²` as a holomorphic
`Γ₀(109)`-invariant function on `ℍ`.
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

private theorem fact_prime_109_ma : Fact (Nat.Prime 109) := ⟨prime_109⟩
attribute [local instance] fact_prime_109_ma

/-! ## Modular-form and `q`-expansion interpretation of the basis cascade -/

noncomputable def b4MF : B4Desc109 → ModularForm (Γ 109) 4
  | .e4 => e4Form 109
  | .e4N => e4NForm 109
  | .thMul i j => ModularForm.mcast (by norm_num) ((lat109 i).thetaForm.mul (lat109 j).thetaForm)

noncomputable def b4PS : B4Desc109 → ℤ⟦X⟧
  | .e4 => e4Z
  | .e4N => e4NZ 109
  | .thMul i j => thetaZ (lat109 i) * thetaZ (lat109 j)

theorem map_b4 (d : B4Desc109) :
    PowerSeries.map (Int.castRingHom ℂ) (b4PS d) = qExpansion 1 (b4MF d) := by
  cases d with
  | e4 => exact map_e4Z 109
  | e4N => exact map_e4NZ 109
  | thMul i j =>
    simp only [b4PS, b4MF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]

noncomputable def b4MFAt (k : ℕ) : ModularForm (Γ 109) 4 :=
  (descB4_109.getD k .e4 |> b4MF)

noncomputable def b4PSAt (k : ℕ) : ℤ⟦X⟧ :=
  (descB4_109.getD k .e4 |> b4PS)

theorem map_b4At (k : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (b4PSAt k) = qExpansion 1 (b4MFAt k) :=
  map_b4 _

noncomputable def b6MF : B6Desc109 → ModularForm (Γ 109) 6
  | .e6 => e6Form 109
  | .e6N => e6NForm 109
  | .thMulB4 i k => ModularForm.mcast (by norm_num) ((lat109 i).thetaForm.mul (b4MFAt k))

noncomputable def b6PS : B6Desc109 → ℤ⟦X⟧
  | .e6 => e6Z
  | .e6N => e6NZ 109
  | .thMulB4 i k => thetaZ (lat109 i) * b4PSAt k

theorem map_b6 (d : B6Desc109) :
    PowerSeries.map (Int.castRingHom ℂ) (b6PS d) = qExpansion 1 (b6MF d) := by
  cases d with
  | e6 => exact map_e6Z 109
  | e6N => exact map_e6NZ 109
  | thMulB4 i k =>
    simp only [b6PS, b6MF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ,
      map_b4At]

noncomputable def b6MFAt (k : ℕ) : ModularForm (Γ 109) 6 :=
  (descB6_109.getD k .e6 |> b6MF)

noncomputable def b6PSAt (k : ℕ) : ℤ⟦X⟧ :=
  (descB6_109.getD k .e6 |> b6PS)

theorem map_b6At (k : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (b6PSAt k) = qExpansion 1 (b6MFAt k) :=
  map_b6 _

noncomputable def b12MF : B12Desc109 → ModularForm (Γ 109) 12
  | .wt12Eta r => wt12Eta109MF r
  | .b6Mul i j => ModularForm.mcast (by norm_num) ((b6MFAt i).mul (b6MFAt j))

noncomputable def b12PS : B12Desc109 → ℤ⟦X⟧
  | .wt12Eta r => wt12Eta109PS r
  | .b6Mul i j => b6PSAt i * b6PSAt j

theorem map_b12 (d : B12Desc109) :
    PowerSeries.map (Int.castRingHom ℂ) (b12PS d) = qExpansion 1 (b12MF d) := by
  cases d with
  | wt12Eta r => exact map_wt12Eta109 r
  | b6Mul i j =>
    simp only [b12PS, b12MF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_b6At]

noncomputable def b12MFAt (k : ℕ) : ModularForm (Γ 109) 12 :=
  (descB12_109.getD k (.wt12Eta 0) |> b12MF)

noncomputable def b12PSAt (k : ℕ) : ℤ⟦X⟧ :=
  (descB12_109.getD k (.wt12Eta 0) |> b12PS)

theorem map_b12At (k : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (b12PSAt k) = qExpansion 1 (b12MFAt k) :=
  map_b12 _

noncomputable def b24MF : B24Desc109 → ModularForm (Γ 109) 24
  | .etaMulB12 r k => ModularForm.mcast (by norm_num) ((wt12Eta109MF r).mul (b12MFAt k))
  | .b12Mul i j => ModularForm.mcast (by norm_num) ((b12MFAt i).mul (b12MFAt j))

noncomputable def b24PS : B24Desc109 → ℤ⟦X⟧
  | .etaMulB12 r k => wt12Eta109PS r * b12PSAt k
  | .b12Mul i j => b12PSAt i * b12PSAt j

theorem map_b24 (d : B24Desc109) :
    PowerSeries.map (Int.castRingHom ℂ) (b24PS d) = qExpansion 1 (b24MF d) := by
  cases d with
  | etaMulB12 r k =>
    simp only [b24PS, b24MF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_wt12Eta109,
      map_b12At]
  | b12Mul i j =>
    simp only [b24PS, b24MF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_b12At]

noncomputable def b24MFAt (k : ℕ) : ModularForm (Γ 109) 24 :=
  (descB24_109.getD k (.etaMulB12 0 0) |> b24MF)

noncomputable def b24PSAt (k : ℕ) : ℤ⟦X⟧ :=
  (descB24_109.getD k (.etaMulB12 0 0) |> b24PS)

theorem map_b24At (k : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (b24PSAt k) = qExpansion 1 (b24MFAt k) :=
  map_b24 _

noncomputable def maItemMF : MADesc109 → ModularForm (Γ 109) 36
  | .e1B24 k => ModularForm.mcast (by norm_num) ((wt12Eta109MF 1).mul (b24MFAt k))
  | .dB24 k => ModularForm.mcast (by norm_num) ((wt12Eta109MF 0).mul (b24MFAt k))
  | .e2P7 i j =>
      ModularForm.mcast (by norm_num)
        (((wt12Eta109MF 2).mul (mfPowN phi109MF 7)).mul ((b4MFAt i).mul (b6MFAt j)))
  | .e2P8 i j =>
      ModularForm.mcast (by norm_num)
        (((wt12Eta109MF 2).mul (mfPowN phi109MF 8)).mul ((b4MFAt i).mul (b4MFAt j)))

noncomputable def maItemPS : MADesc109 → ℤ⟦X⟧
  | .e1B24 k => wt12Eta109PS 1 * b24PSAt k
  | .dB24 k => wt12Eta109PS 0 * b24PSAt k
  | .e2P7 i j => (wt12Eta109PS 2 * phi109 ^ 7) * (b4PSAt i * b6PSAt j)
  | .e2P8 i j => (wt12Eta109PS 2 * phi109 ^ 8) * (b4PSAt i * b4PSAt j)

theorem map_maItem (d : MADesc109) :
    PowerSeries.map (Int.castRingHom ℂ) (maItemPS d) = qExpansion 1 (maItemMF d) := by
  cases d with
  | e1B24 k =>
    simp only [maItemPS, maItemMF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
      map_wt12Eta109, map_b24At]
  | dB24 k =>
    simp only [maItemPS, maItemMF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
      map_wt12Eta109, map_b24At]
  | e2P7 i j =>
    simp only [maItemPS, maItemMF, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mfPowN,
      map_mul, map_pow, map_wt12Eta109, map_phi109, map_b4At, map_b6At]
  | e2P8 i j =>
    simp only [maItemPS, maItemMF, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mfPowN,
      map_mul, map_pow, map_wt12Eta109, map_phi109, map_b4At]

/-- Scaled weight-36 numerator `MA_scaledF109 = denA₁₀₉ · x · (E₄³ − 287496 Δ)² · η_{22, 2}`. -/
noncomputable def maSumMF : List (MADesc109 × ℤ) → ModularForm (Γ 109) 36
  | [] => 0
  | (d, c) :: rest => (c : ℂ) • maItemMF d + maSumMF rest

noncomputable def maSumPS : List (MADesc109 × ℤ) → ℤ⟦X⟧
  | [] => 0
  | (d, c) :: rest => C c * maItemPS d + maSumPS rest

theorem map_maSum (l : List (MADesc109 × ℤ)) :
    PowerSeries.map (Int.castRingHom ℂ) (maSumPS l) = qExpansion 1 (maSumMF l) := by
  induction l with
  | nil =>
    simp only [maSumPS, maSumMF, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons tc rest ih =>
    rcases tc with ⟨d, c⟩
    simp only [maSumPS, maSumMF, map_add, map_mul, map_C, qExpansion_addN, qExpansion_smulN,
      map_maItem, ih]
    rfl

noncomputable def MA_scaledF109 : ModularForm (Γ 109) 36 := maSumMF termsMA109
noncomputable def MA_scaledPS109 : ℤ⟦X⟧ := maSumPS termsMA109

theorem map_MA_scaled109 :
    PowerSeries.map (Int.castRingHom ℂ) MA_scaledPS109 = qExpansion 1 MA_scaledF109 :=
  map_maSum termsMA109

/-! ## Weight-38 RHS and certificate lift from `Cert109_MA_Raw` -/

noncomputable def dj109MF : ModularForm (Γ 109) 12 :=
  ModularForm.mcast (by norm_num) (mfPowN (e4Form 109) 3) - (287496 : ℂ) • deltaFormN 109

noncomputable def dj109PS : ℤ⟦X⟧ := e4Z ^ 3 - C 287496 * deltaZ

theorem map_dj109 : PowerSeries.map (Int.castRingHom ℂ) dj109PS = qExpansion 1 dj109MF := by
  rw [dj109PS, dj109MF, map_sub, map_pow, map_mul, map_C, qExpansion_subN,
    ModularForm.qExpansion_mcast, qExpansion_mfPowN, qExpansion_smulN, map_e4Z 109, map_deltaZ 109]
  rfl

noncomputable def maLHS109MF : ModularForm (Γ 109) 38 :=
  ModularForm.mcast (by norm_num) (F109MF.mul MA_scaledF109)

noncomputable def maRHS109MF : ModularForm (Γ 109) 38 :=
  (denA109 : ℂ) • ModularForm.mcast (by norm_num)
    ((G109MF.mul (mfPowN dj109MF 2)).mul (eta109 1 (by decide)))

noncomputable def maLHS109PS : ℤ⟦X⟧ := F109 * MA_scaledPS109
noncomputable def maRHS109PS : ℤ⟦X⟧ := C denA109 * ((G109 * dj109PS ^ 2) * eta109Z 1)

theorem map_maLHS109 : PowerSeries.map (Int.castRingHom ℂ) maLHS109PS = qExpansion 1 maLHS109MF := by
  simp only [maLHS109PS, maLHS109MF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
    map_F109, map_MA_scaled109]

theorem map_maRHS109 : PowerSeries.map (Int.castRingHom ℂ) maRHS109PS = qExpansion 1 maRHS109MF := by
  simp only [maRHS109PS, maRHS109MF, qExpansion_smulN, ModularForm.qExpansion_mcast, qExpansion_mul',
    qExpansion_mfPowN, map_mul, map_pow, map_C, map_G109, map_dj109, map_eta109Z 1 (by decide)]
  rfl

private theorem getD_range_map {β : Type*} (n : ℕ) (f : ℕ → β) (b0 : β) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k b0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private def validB4 : B4Desc109 → Bool
  | .e4 | .e4N => true
  | .thMul i j => decide (i < 9 ∧ j < 9)

private def validB6 : B6Desc109 → Bool
  | .e6 | .e6N => true
  | .thMulB4 i k => decide (i < 9 ∧ k < descB4_109.length)

private def validB12 : B12Desc109 → Bool
  | .wt12Eta r => decide (r < 13)
  | .b6Mul i j => decide (i < descB6_109.length ∧ j < descB6_109.length)

private def validB24 : B24Desc109 → Bool
  | .etaMulB12 r k => decide (r < 13 ∧ k < descB12_109.length)
  | .b12Mul i j => decide (i < descB12_109.length ∧ j < descB12_109.length)

private def validMA : MADesc109 × ℤ → Bool
  | (.e1B24 k, _) | (.dB24 k, _) => decide (k < descB24_109.length)
  | (.e2P7 i j, _) => decide (i < descB4_109.length ∧ j < descB6_109.length)
  | (.e2P8 i j, _) => decide (i < descB4_109.length ∧ j < descB4_109.length)

private theorem descB4_valid : ∀ d ∈ descB4_109, validB4 d = true := by decide
private theorem descB6_valid : ∀ d ∈ descB6_109, validB6 d = true := by decide
private theorem descB12_valid : ∀ d ∈ descB12_109, validB12 d = true := by decide
set_option maxRecDepth 20000 in
private theorem descB24_valid : ∀ d ∈ descB24_109, validB24 d = true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem termsMA_valid : ∀ tc ∈ termsMA109, validMA tc = true := by decide +kernel

private theorem cert_MA109_pipeline_gen (B : ℤ) :
    Cert B 348 (maLHS109PS - maRHS109PS)
      (evalMA109Pipeline B (B ^ 349)) nuMA109Pipeline := by
  let M : ℤ := B ^ 349
  set eTh : List ℤ := (List.range 9).map fun i ↦ packIP B (sh109 i)
  set mTh : List ℤ := (List.range 9).map fun i ↦ packIP 1 (sh109 i)
  have hTh : ∀ i < 9, Cert B 348 (thetaZ (lat109 i)) (eTh.getD i 0) (mTh.getD i 0) := by
    intro i hi
    rw [getD_range_map 9 _ 0 hi, getD_range_map 9 _ 0 hi]
    exact cert_of_agree_pure B (agree109_all i hi) (sh109_len i hi)
  have hP := cert_of_agree_zT_pure B agreeZ_pent348 length_pentTab348
  have hPN := cert_of_agree_zT_pure B agreeZ_pent109_348 length_pent109Tab348
  have hE4 := cert_of_agree_zT_pure B agreeZ_e4_348 length_e4Tab348
  have hE4N := cert_of_agree_zT_pure B agreeZ_e4N109_348 length_e4N109Tab348
  have hE6 := cert_of_agree_zT_pure B agreeZ_e6_348 length_e6Tab348
  have hE6N := cert_of_agree_zT_pure B agreeZ_e6N109_348 length_e6N109Tab348
  set eEta : List ℤ := (List.range 13).map
    (evalWt12Eta B M (packZP B pentTab348) (packZP B pent109Tab348))
  set mEta : List ℤ := (List.range 13).map
    (nuWt12Eta (packZAbsP pentTab348) (packZAbsP pent109Tab348))
  have hEta : ∀ r < 13, Cert B 348 (wt12Eta109PS r) (eEta.getD r 0) (mEta.getD r 0) := by
    intro r hr
    rw [getD_range_map 13 _ 0 hr, getD_range_map 13 _ 0 hr]
    unfold wt12Eta109PS evalWt12Eta nuWt12Eta
    by_cases h0 : r = 0
    · subst h0; simpa [M] using cert_deltaZ_pure hP
    · by_cases h11 : r ≤ 11
      · have h0b : (r == 0) = false := beq_false_of_ne h0
        simpa [h0, h11, h0b, M, eta109Z] using cert_etaTwoZ_pure (N := 109) (24 - 2 * r) (2 * r) (1 + 9 * r) hP hPN
      · have h0b : (r == 0) = false := beq_false_of_ne h0
        simpa [h0, h11, h0b, M] using cert_deltaNZ_pure (N := 109) hPN
  have hPhi : Cert B 348 phi109
      ((eTh.getD 2 0 + eTh.getD 8 0) + 2 * eTh.getD 3 0 - 4 * eTh.getD 5 0)
      (((mTh.getD 2 0 + mTh.getD 8 0) + 2 * mTh.getD 3 0) + 4 * mTh.getD 5 0) := by
    have h := (((hTh 2 (by decide)).add (hTh 8 (by decide))).add ((hTh 3 (by decide)).C_mul 2)).sub
      ((hTh 5 (by decide)).C_mul 4)
    simpa only [phi109, lat109, show |(2 : ℤ)| = 2 by decide, show |(4 : ℤ)| = 4 by decide] using h
  have hPhi7 : Cert B 348 (phi109 ^ 7)
      (powModP M ((eTh.getD 2 0 + eTh.getD 8 0) + 2 * eTh.getD 3 0 - 4 * eTh.getD 5 0) 7)
      ((((mTh.getD 2 0 + mTh.getD 8 0) + 2 * mTh.getD 3 0) + 4 * mTh.getD 5 0) ^ 7) :=
    cert_pow_modP hPhi 7
  have hPhi8 : Cert B 348 (phi109 ^ 8)
      (powModP M ((eTh.getD 2 0 + eTh.getD 8 0) + 2 * eTh.getD 3 0 - 4 * eTh.getD 5 0) 8)
      ((((mTh.getD 2 0 + mTh.getD 8 0) + 2 * mTh.getD 3 0) + 4 * mTh.getD 5 0) ^ 8) :=
    cert_pow_modP hPhi 8
  have hF : Cert B 348 F109 (2 * (eTh.getD 7 0 - eTh.getD 2 0))
      (2 * (mTh.getD 7 0 + mTh.getD 2 0)) := by
    have h := ((hTh 7 (by decide)).sub (hTh 2 (by decide))).C_mul 2
    simpa only [F109, lat109, show |(2 : ℤ)| = 2 by decide] using h
  have hG : Cert B 348 G109
      (2 * (((-2) * eTh.getD 0 0 + 2 * eTh.getD 2 0) + 2 * eTh.getD 3 0 +
        (eTh.getD 7 0 - eTh.getD 8 0)))
      (2 * (((2 * mTh.getD 0 0 + 2 * mTh.getD 2 0) + 2 * mTh.getD 3 0) +
        (mTh.getD 7 0 + mTh.getD 8 0))) := by
    have h := (((((hTh 0 (by decide)).C_mul (-2)).add ((hTh 2 (by decide)).C_mul 2)).add
      ((hTh 3 (by decide)).C_mul 2)).add ((hTh 7 (by decide)).sub (hTh 8 (by decide)))).C_mul 2
    simpa only [G109, lat109, show |(2 : ℤ)| = 2 by decide, show |(-2 : ℤ)| = 2 by decide] using h
  set eB4 : List ℤ := descB4_109.map (evalB4Item M (packZP B e4Tab348) (packZP B e4N109Tab348) eTh)
  set mB4 : List ℤ := descB4_109.map (nuB4Item (packZAbsP e4Tab348) (packZAbsP e4N109Tab348) mTh)
  have hB4 : ∀ k < descB4_109.length, Cert B 348 (b4PSAt k) (eB4.getD k 0) (mB4.getD k 0) := by
    intro k hk
    have hmem : descB4_109.getD k .e4 ∈ descB4_109 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hv := descB4_valid _ hmem
    have he : eB4.getD k 0 = evalB4Item M (packZP B e4Tab348) (packZP B e4N109Tab348) eTh
        (descB4_109.getD k .e4) := by
      simp [eB4, List.getD_eq_getElem?_getD, hk]
    have hm : mB4.getD k 0 = nuB4Item (packZAbsP e4Tab348) (packZAbsP e4N109Tab348) mTh
        (descB4_109.getD k .e4) := by
      simp [mB4, List.getD_eq_getElem?_getD, hk]
    rw [he, hm, b4PSAt]
    cases hd : descB4_109.getD k .e4 with
    | e4 => exact hE4
    | e4N => exact hE4N
    | thMul i j =>
      rw [hd, validB4, decide_eq_true_eq] at hv
      exact cert_mul_modP (hTh i hv.1) (hTh j hv.2)
  set eB6 : List ℤ := descB6_109.map (evalB6Item M (packZP B e6Tab348) (packZP B e6N109Tab348) eTh eB4)
  set mB6 : List ℤ := descB6_109.map (nuB6Item (packZAbsP e6Tab348) (packZAbsP e6N109Tab348) mTh mB4)
  have hB6 : ∀ k < descB6_109.length, Cert B 348 (b6PSAt k) (eB6.getD k 0) (mB6.getD k 0) := by
    intro k hk
    have hmem : descB6_109.getD k .e6 ∈ descB6_109 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hv := descB6_valid _ hmem
    have he : eB6.getD k 0 = evalB6Item M (packZP B e6Tab348) (packZP B e6N109Tab348) eTh eB4
        (descB6_109.getD k .e6) := by
      simp [eB6, List.getD_eq_getElem?_getD, hk]
    have hm : mB6.getD k 0 = nuB6Item (packZAbsP e6Tab348) (packZAbsP e6N109Tab348) mTh mB4
        (descB6_109.getD k .e6) := by
      simp [mB6, List.getD_eq_getElem?_getD, hk]
    rw [he, hm, b6PSAt]
    cases hd : descB6_109.getD k .e6 with
    | e6 => exact hE6
    | e6N => exact hE6N
    | thMulB4 i j =>
      rw [hd, validB6, decide_eq_true_eq] at hv
      exact cert_mul_modP (hTh i hv.1) (hB4 j hv.2)
  set eB12 : List ℤ := descB12_109.map (evalB12Item M eEta eB6)
  set mB12 : List ℤ := descB12_109.map (nuB12Item mEta mB6)
  have hB12 : ∀ k < descB12_109.length, Cert B 348 (b12PSAt k) (eB12.getD k 0) (mB12.getD k 0) := by
    intro k hk
    have hmem : descB12_109.getD k (.wt12Eta 0) ∈ descB12_109 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hv := descB12_valid _ hmem
    have he : eB12.getD k 0 = evalB12Item M eEta eB6 (descB12_109.getD k (.wt12Eta 0)) := by
      simp [eB12, List.getD_eq_getElem?_getD, hk]
    have hm : mB12.getD k 0 = nuB12Item mEta mB6 (descB12_109.getD k (.wt12Eta 0)) := by
      simp [mB12, List.getD_eq_getElem?_getD, hk]
    rw [he, hm, b12PSAt]
    cases hd : descB12_109.getD k (.wt12Eta 0) with
    | wt12Eta r =>
      rw [hd, validB12, decide_eq_true_eq] at hv
      exact hEta r hv
    | b6Mul i j =>
      rw [hd, validB12, decide_eq_true_eq] at hv
      exact cert_mul_modP (hB6 i hv.1) (hB6 j hv.2)
  set eB24 : List ℤ := descB24_109.map (evalB24Item M eEta eB12)
  set mB24 : List ℤ := descB24_109.map (nuB24Item mEta mB12)
  have hB24 : ∀ k < descB24_109.length, Cert B 348 (b24PSAt k) (eB24.getD k 0) (mB24.getD k 0) := by
    intro k hk
    have hmem : descB24_109.getD k (.etaMulB12 0 0) ∈ descB24_109 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hv := descB24_valid _ hmem
    have he : eB24.getD k 0 = evalB24Item M eEta eB12 (descB24_109.getD k (.etaMulB12 0 0)) := by
      simp [eB24, List.getD_eq_getElem?_getD, hk]
    have hm : mB24.getD k 0 = nuB24Item mEta mB12 (descB24_109.getD k (.etaMulB12 0 0)) := by
      simp [mB24, List.getD_eq_getElem?_getD, hk]
    rw [he, hm, b24PSAt]
    cases hd : descB24_109.getD k (.etaMulB12 0 0) with
    | etaMulB12 r j =>
      rw [hd, validB24, decide_eq_true_eq] at hv
      exact cert_mul_modP (hEta r hv.1) (hB12 j hv.2)
    | b12Mul i j =>
      rw [hd, validB24, decide_eq_true_eq] at hv
      exact cert_mul_modP (hB12 i hv.1) (hB12 j hv.2)
  set ePhi7 := powModP M ((eTh.getD 2 0 + eTh.getD 8 0) + 2 * eTh.getD 3 0 - 4 * eTh.getD 5 0) 7
  set ePhi8 := powModP M ((eTh.getD 2 0 + eTh.getD 8 0) + 2 * eTh.getD 3 0 - 4 * eTh.getD 5 0) 8
  set mPhi7 := (((mTh.getD 2 0 + mTh.getD 8 0) + 2 * mTh.getD 3 0) + 4 * mTh.getD 5 0) ^ 7
  set mPhi8 := (((mTh.getD 2 0 + mTh.getD 8 0) + 2 * mTh.getD 3 0) + 4 * mTh.getD 5 0) ^ 8
  have hFold : ∀ (l : List (MADesc109 × ℤ)),
      (∀ tc ∈ l, validMA tc = true) →
      ∀ {S0 : ℤ⟦X⟧} {e0 m0 : ℤ}, Cert B 348 S0 e0 m0 →
      Cert B 348 (S0 + maSumPS l)
        (l.foldl (fun acc tc ↦ (acc + tc.2 * evalMAItem M ePhi7 ePhi8 eEta eB4 eB6 eB24 tc.1) % M) e0)
        (l.foldl (fun acc tc ↦ acc + (tc.2.natAbs : ℤ) * nuMAItem mPhi7 mPhi8 mEta mB4 mB6 mB24 tc.1) m0) := by
    intro l hl
    induction l with
    | nil => intro S0 e0 m0 h0; simpa [maSumPS] using h0
    | cons tc rest ih =>
      intro S0 e0 m0 h0
      rcases tc with ⟨d, c⟩
      have hvd := hl (d, c) List.mem_cons_self
      have hItem : Cert B 348 (maItemPS d)
          (evalMAItem M ePhi7 ePhi8 eEta eB4 eB6 eB24 d)
          (nuMAItem mPhi7 mPhi8 mEta mB4 mB6 mB24 d) := by
        cases d with
        | e1B24 k =>
          rw [validMA, decide_eq_true_eq] at hvd
          exact cert_mul_modP (hEta 1 (by decide)) (hB24 k hvd)
        | dB24 k =>
          rw [validMA, decide_eq_true_eq] at hvd
          exact cert_mul_modP (hEta 0 (by decide)) (hB24 k hvd)
        | e2P7 i j =>
          rw [validMA, decide_eq_true_eq] at hvd
          exact cert_mul_modP (cert_mul_modP (hEta 2 (by decide)) hPhi7)
            (cert_mul_modP (hB4 i hvd.1) (hB6 j hvd.2))
        | e2P8 i j =>
          rw [validMA, decide_eq_true_eq] at hvd
          exact cert_mul_modP (cert_mul_modP (hEta 2 (by decide)) hPhi8)
            (cert_mul_modP (hB4 i hvd.1) (hB4 j hvd.2))
      have hItemC : Cert B 348 (C c * maItemPS d)
          (c * evalMAItem M ePhi7 ePhi8 eEta eB4 eB6 eB24 d)
          ((c.natAbs : ℤ) * nuMAItem mPhi7 mPhi8 mEta mB4 mB6 mB24 d) := by
        simpa only [Int.natCast_natAbs] using hItem.C_mul c
      have hstep : Cert B 348 (S0 + C c * maItemPS d)
          ((e0 + c * evalMAItem M ePhi7 ePhi8 eEta eB4 eB6 eB24 d) % M)
          (m0 + (c.natAbs : ℤ) * nuMAItem mPhi7 mPhi8 mEta mB4 mB6 mB24 d) :=
        cert_mod_eq (h0.add hItemC)
      have hrec := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) hstep
      simpa only [maSumPS, List.foldl_cons, add_assoc] using hrec
  have hMA : Cert B 348 MA_scaledPS109
      (termsMA109.foldl (fun acc tc ↦ (acc + tc.2 * evalMAItem M ePhi7 ePhi8 eEta eB4 eB6 eB24 tc.1) % M) 0)
      (termsMA109.foldl (fun acc tc ↦ acc + (tc.2.natAbs : ℤ) * nuMAItem mPhi7 mPhi8 mEta mB4 mB6 mB24 tc.1) 0) := by
    simpa only [zero_add, MA_scaledPS109] using hFold termsMA109 termsMA_valid (Cert.zero B 348)
  have hD : Cert B 348 dj109PS
      ((powModP M (packZP B e4Tab348) 3 - 287496 * eEta.getD 0 0) % M)
      (packZAbsP e4Tab348 ^ 3 + 287496 * mEta.getD 0 0) := by
    have h0 := hEta 0 (by decide)
    have hd : wt12Eta109PS 0 = deltaZ := rfl
    rw [hd] at h0
    have h := cert_mod_eq ((cert_pow_modP hE4 3).sub (h0.C_mul 287496))
    simpa only [dj109PS, show |(287496 : ℤ)| = 287496 by decide] using h
  have hD2 := cert_pow_modP hD 2
  have hEta1 : Cert B 348 (eta109Z 1) (eEta.getD 1 0) (mEta.getD 1 0) := hEta 1 (by decide)
  have hLHS := cert_mul_modP hF hMA
  have hRHS_raw := (cert_mul_modP (cert_mul_modP hG hD2) hEta1).C_mul denA109
  have hRHS : Cert B 348 maRHS109PS
      (denA109 * mulModP M (mulModP M
        (2 * (((-2) * eTh.getD 0 0 + 2 * eTh.getD 2 0) + 2 * eTh.getD 3 0 +
          (eTh.getD 7 0 - eTh.getD 8 0)))
        (powModP M ((powModP M (packZP B e4Tab348) 3 - 287496 * eEta.getD 0 0) % M) 2))
        (eEta.getD 1 0))
      ((denA109.natAbs : ℤ) * ((2 * (((2 * mTh.getD 0 0 + 2 * mTh.getD 2 0) + 2 * mTh.getD 3 0) +
        (mTh.getD 7 0 + mTh.getD 8 0)) *
        (packZAbsP e4Tab348 ^ 3 + 287496 * mEta.getD 0 0) ^ 2) * mEta.getD 1 0)) := by
    simpa only [maRHS109PS, Int.natCast_natAbs] using hRHS_raw
  exact cert_mod_eq (hLHS.sub hRHS)

/-- **Weight-38 Sturm identity** for `MA_109`: `F₁₀₉ · MA_scaled = denA₁₀₉ · G₁₀₉ · (E₄³ − 287496 Δ)² · η_{22, 2}`. -/
theorem sturm38_MA109 : maLHS109MF = maRHS109MF :=
  modularForm_eq_of_cert prime_109 (K := 348) (by decide)
    map_maLHS109 map_maRHS109 (cert_MA109_pipeline_gen B_MA109) eMA109_raw_mod mMA109_raw_lt

/-- Pointwise evaluation of `sturm38_MA109` on `ℍ`. -/
theorem apply_MA109 (τ : ℍ) :
    F109MF τ * MA_scaledF109 τ =
      (denA109 : ℂ) * G109MF τ * (ModularForm.E₄ τ ^ 3 - 287496 * ModularForm.discriminant τ) ^ 2 *
        eta109 1 (by decide) τ := by
  have h := congrArg (fun M : ModularForm (Γ 109) 38 ↦ M τ) sturm38_MA109
  change F109MF τ * MA_scaledF109 τ =
    (denA109 : ℂ) * ((G109MF τ * (mfPowN dj109MF 2 τ)) * eta109 1 (by decide) τ) at h
  rw [mfPowN_apply] at h
  have hdj : dj109MF τ = ModularForm.E₄ τ ^ 3 - 287496 * ModularForm.discriminant τ := by
    rw [dj109MF, sub_apply, smul_apply, ModularForm.mcast_apply,
      mfPowN_apply, e4Form_apply, deltaFormN_apply, smul_eq_mul]
  rw [hdj] at h
  linear_combination h

end TauTrack.Level109
