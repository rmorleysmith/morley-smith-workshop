/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level67.Cert67_Eta
import TauTrack.Level67.Cert67_MA_Raw

/-!
# Certified weight-58 `MA_67` modular-form identity on `Γ₀(67)`

Lifts the zero-import Kronecker certificate `Cert67_MA_Raw` to:
`F₆₇ · MA_scaledF67 = denA₆₇ · G₆₇ · ((E₄³ + 147197952000 Δ)(E₄³ − 16581375 Δ))² · e10_2`
in `M₅₈(Γ₀(67))`, by Sturm's bound `⌊58 · 68 / 12⌋ = 328`, certifying
`A₆₇ = x · (j + 147197952000)² · (j − 16581375)²` as a holomorphic `Γ₀(67)`-invariant function.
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

private theorem fact_prime_67_ma : Fact (Nat.Prime 67) := ⟨prime_67⟩
attribute [local instance] fact_prime_67_ma

/-! ## Modular-form and `q`-expansion interpretation of the basis cascade -/

noncomputable def b4MF67 : B4Desc67 → ModularForm (Γ 67) 4
  | .e4 => e4Form 67
  | .e4N => e4NForm 67
  | .thMul i j => ModularForm.mcast (by norm_num) ((lat67 i).thetaForm.mul (lat67 j).thetaForm)

noncomputable def b4PS67 : B4Desc67 → ℤ⟦X⟧
  | .e4 => e4Z
  | .e4N => e4NZ 67
  | .thMul i j => thetaZ (lat67 i) * thetaZ (lat67 j)

theorem map_b4_67 (d : B4Desc67) :
    PowerSeries.map (Int.castRingHom ℂ) (b4PS67 d) = qExpansion 1 (b4MF67 d) := by
  cases d with
  | e4 => exact map_e4Z 67
  | e4N => exact map_e4NZ 67
  | thMul i j =>
    simp only [b4PS67, b4MF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ]

noncomputable def b4MF67At (k : ℕ) : ModularForm (Γ 67) 4 := descB4_67.getD k .e4 |> b4MF67
noncomputable def b4PS67At (k : ℕ) : ℤ⟦X⟧ := descB4_67.getD k .e4 |> b4PS67
theorem map_b4_67At (k : ℕ) : PowerSeries.map (Int.castRingHom ℂ) (b4PS67At k) = qExpansion 1 (b4MF67At k) :=
  map_b4_67 _

noncomputable def b6MF67 : B6Desc67 → ModularForm (Γ 67) 6
  | .e6 => e6Form 67
  | .e6N => e6NForm 67
  | .e10_2 => e10_2_67
  | .e6_6 => e6_6_67
  | .e2_10 => e2_10_67
  | .thMulB4 i k => ModularForm.mcast (by norm_num) ((lat67 i).thetaForm.mul (b4MF67At k))

noncomputable def b6PS67 : B6Desc67 → ℤ⟦X⟧
  | .e6 => e6Z
  | .e6N => e6NZ 67
  | .e10_2 => e10_2_67Z
  | .e6_6 => e6_6_67Z
  | .e2_10 => e2_10_67Z
  | .thMulB4 i k => thetaZ (lat67 i) * b4PS67At k

theorem map_b6_67 (d : B6Desc67) :
    PowerSeries.map (Int.castRingHom ℂ) (b6PS67 d) = qExpansion 1 (b6MF67 d) := by
  cases d with
  | e6 => exact map_e6Z 67
  | e6N => exact map_e6NZ 67
  | e10_2 => exact map_e10_2_67Z
  | e6_6 => exact map_e6_6_67Z
  | e2_10 => exact map_e2_10_67Z
  | thMulB4 i k =>
    simp only [b6PS67, b6MF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_thetaZ,
      map_b4_67At]

noncomputable def b6MF67At (k : ℕ) : ModularForm (Γ 67) 6 := descB6_67.getD k .e6 |> b6MF67
noncomputable def b6PS67At (k : ℕ) : ℤ⟦X⟧ := descB6_67.getD k .e6 |> b6PS67
theorem map_b6_67At (k : ℕ) : PowerSeries.map (Int.castRingHom ℂ) (b6PS67At k) = qExpansion 1 (b6MF67At k) :=
  map_b6_67 _

noncomputable def b12MF67 : B12Desc67 → ModularForm (Γ 67) 12
  | .delta => deltaFormN 67
  | .deltaN => deltaNFormN 67
  | .b6Mul i j => ModularForm.mcast (by norm_num) ((b6MF67At i).mul (b6MF67At j))

noncomputable def b12PS67 : B12Desc67 → ℤ⟦X⟧
  | .delta => deltaZ
  | .deltaN => deltaNZ 67
  | .b6Mul i j => b6PS67At i * b6PS67At j

theorem map_b12_67 (d : B12Desc67) :
    PowerSeries.map (Int.castRingHom ℂ) (b12PS67 d) = qExpansion 1 (b12MF67 d) := by
  cases d with
  | delta => exact map_deltaZ 67
  | deltaN => exact map_deltaNZ 67
  | b6Mul i j =>
    simp only [b12PS67, b12MF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_b6_67At]

noncomputable def b12MF67At (k : ℕ) : ModularForm (Γ 67) 12 := descB12_67.getD k .delta |> b12MF67
noncomputable def b12PS67At (k : ℕ) : ℤ⟦X⟧ := descB12_67.getD k .delta |> b12PS67
theorem map_b12_67At (k : ℕ) : PowerSeries.map (Int.castRingHom ℂ) (b12PS67At k) = qExpansion 1 (b12MF67At k) :=
  map_b12_67 _

noncomputable def b24MF67 : B24Desc67 → ModularForm (Γ 67) 24
  | .dB12 k => ModularForm.mcast (by norm_num) ((deltaFormN 67).mul (b12MF67At k))
  | .dNB12 k => ModularForm.mcast (by norm_num) ((deltaNFormN 67).mul (b12MF67At k))
  | .b12Mul i j => ModularForm.mcast (by norm_num) ((b12MF67At i).mul (b12MF67At j))

noncomputable def b24PS67 : B24Desc67 → ℤ⟦X⟧
  | .dB12 k => deltaZ * b12PS67At k
  | .dNB12 k => deltaNZ 67 * b12PS67At k
  | .b12Mul i j => b12PS67At i * b12PS67At j

theorem map_b24_67 (d : B24Desc67) :
    PowerSeries.map (Int.castRingHom ℂ) (b24PS67 d) = qExpansion 1 (b24MF67 d) := by
  cases d with
  | dB12 k =>
    simp only [b24PS67, b24MF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
      map_deltaZ 67, map_b12_67At]
  | dNB12 k =>
    simp only [b24PS67, b24MF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
      map_deltaNZ 67, map_b12_67At]
  | b12Mul i j =>
    simp only [b24PS67, b24MF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_b12_67At]

noncomputable def b24MF67At (k : ℕ) : ModularForm (Γ 67) 24 := descB24_67.getD k (.dB12 0) |> b24MF67
noncomputable def b24PS67At (k : ℕ) : ℤ⟦X⟧ := descB24_67.getD k (.dB12 0) |> b24PS67
theorem map_b24_67At (k : ℕ) : PowerSeries.map (Int.castRingHom ℂ) (b24PS67At k) = qExpansion 1 (b24MF67At k) :=
  map_b24_67 _

noncomputable def b48MF67 : B48Desc67 → ModularForm (Γ 67) 48
  | .d2B24 k => ModularForm.mcast (by norm_num) ((mfPowN (deltaFormN 67) 2).mul (b24MF67At k))
  | .dN2B24 k => ModularForm.mcast (by norm_num) ((mfPowN (deltaNFormN 67) 2).mul (b24MF67At k))
  | .b24Mul i j => ModularForm.mcast (by norm_num) ((b24MF67At i).mul (b24MF67At j))

noncomputable def b48PS67 : B48Desc67 → ℤ⟦X⟧
  | .d2B24 k => deltaZ ^ 2 * b24PS67At k
  | .dN2B24 k => deltaNZ 67 ^ 2 * b24PS67At k
  | .b24Mul i j => b24PS67At i * b24PS67At j

theorem map_b48_67 (d : B48Desc67) :
    PowerSeries.map (Int.castRingHom ℂ) (b48PS67 d) = qExpansion 1 (b48MF67 d) := by
  cases d with
  | d2B24 k =>
    simp only [b48PS67, b48MF67, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mfPowN,
      map_mul, map_pow, map_deltaZ 67, map_b24_67At]
  | dN2B24 k =>
    simp only [b48PS67, b48MF67, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mfPowN,
      map_mul, map_pow, map_deltaNZ 67, map_b24_67At]
  | b24Mul i j =>
    simp only [b48PS67, b48MF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_b24_67At]

noncomputable def b48MF67At (k : ℕ) : ModularForm (Γ 67) 48 := descB48_67.getD k (.d2B24 0) |> b48MF67
noncomputable def b48PS67At (k : ℕ) : ℤ⟦X⟧ := descB48_67.getD k (.d2B24 0) |> b48PS67
theorem map_b48_67At (k : ℕ) : PowerSeries.map (Int.castRingHom ℂ) (b48PS67At k) = qExpansion 1 (b48MF67At k) :=
  map_b48_67 _

noncomputable def maItemMF67 : MADesc67 → ModularForm (Γ 67) 54
  | .e10B48 k => ModularForm.mcast (by norm_num) (e10_2_67.mul (b48MF67At k))
  | .e6B48 k => ModularForm.mcast (by norm_num) (e6_6_67.mul (b48MF67At k))
  | .e2B48 k => ModularForm.mcast (by norm_num) (e2_10_67.mul (b48MF67At k))
  | .b6B48 i k => ModularForm.mcast (by norm_num) ((b6MF67At i).mul (b48MF67At k))

noncomputable def maItemPS67 : MADesc67 → ℤ⟦X⟧
  | .e10B48 k => e10_2_67Z * b48PS67At k
  | .e6B48 k => e6_6_67Z * b48PS67At k
  | .e2B48 k => e2_10_67Z * b48PS67At k
  | .b6B48 i k => b6PS67At i * b48PS67At k

theorem map_maItem67 (d : MADesc67) :
    PowerSeries.map (Int.castRingHom ℂ) (maItemPS67 d) = qExpansion 1 (maItemMF67 d) := by
  cases d with
  | e10B48 k =>
    simp only [maItemPS67, maItemMF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
      map_e10_2_67Z, map_b48_67At]
  | e6B48 k =>
    simp only [maItemPS67, maItemMF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
      map_e6_6_67Z, map_b48_67At]
  | e2B48 k =>
    simp only [maItemPS67, maItemMF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
      map_e2_10_67Z, map_b48_67At]
  | b6B48 i k =>
    simp only [maItemPS67, maItemMF67, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
      map_b6_67At, map_b48_67At]

/-- Scaled weight-54 numerator `MA_scaledF67 = denA₆₇ · x · ((E₄³ + 147197952000 Δ)(E₄³ − 16581375 Δ))² · e10_2`. -/
noncomputable def maSumMF67 : List (MADesc67 × ℤ) → ModularForm (Γ 67) 54
  | [] => 0
  | (d, c) :: rest => (c : ℂ) • maItemMF67 d + maSumMF67 rest

noncomputable def maSumPS67 : List (MADesc67 × ℤ) → ℤ⟦X⟧
  | [] => 0
  | (d, c) :: rest => C c * maItemPS67 d + maSumPS67 rest

theorem map_maSum67 (l : List (MADesc67 × ℤ)) :
    PowerSeries.map (Int.castRingHom ℂ) (maSumPS67 l) = qExpansion 1 (maSumMF67 l) := by
  induction l with
  | nil =>
    simp only [maSumPS67, maSumMF67, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons tc rest ih =>
    rcases tc with ⟨d, c⟩
    simp only [maSumPS67, maSumMF67, map_add, map_mul, map_C, qExpansion_addN, qExpansion_smulN,
      map_maItem67, ih]
    rfl

noncomputable def MA_scaledF67 : ModularForm (Γ 67) 54 := maSumMF67 termsMA67
noncomputable def MA_scaledPS67 : ℤ⟦X⟧ := maSumPS67 termsMA67

theorem map_MA_scaled67 :
    PowerSeries.map (Int.castRingHom ℂ) MA_scaledPS67 = qExpansion 1 MA_scaledF67 :=
  map_maSum67 termsMA67

/-! ## Weight-58 RHS and certificate lift from `Cert67_MA_Raw` -/

noncomputable def dj1_67MF : ModularForm (Γ 67) 12 :=
  ModularForm.mcast (by norm_num) (mfPowN (e4Form 67) 3) + (147197952000 : ℂ) • deltaFormN 67

noncomputable def dj2_67MF : ModularForm (Γ 67) 12 :=
  ModularForm.mcast (by norm_num) (mfPowN (e4Form 67) 3) - (16581375 : ℂ) • deltaFormN 67

noncomputable def dj67MF : ModularForm (Γ 67) 24 :=
  ModularForm.mcast (by norm_num) (dj1_67MF.mul dj2_67MF)

noncomputable def dj1_67PS : ℤ⟦X⟧ := e4Z ^ 3 + C 147197952000 * deltaZ
noncomputable def dj2_67PS : ℤ⟦X⟧ := e4Z ^ 3 - C 16581375 * deltaZ
noncomputable def dj67PS : ℤ⟦X⟧ := dj1_67PS * dj2_67PS

theorem map_dj1_67 : PowerSeries.map (Int.castRingHom ℂ) dj1_67PS = qExpansion 1 dj1_67MF := by
  rw [dj1_67PS, dj1_67MF, map_add, map_pow, map_mul, map_C, qExpansion_addN,
    ModularForm.qExpansion_mcast, qExpansion_mfPowN, qExpansion_smulN, map_e4Z 67, map_deltaZ 67]
  rfl

theorem map_dj2_67 : PowerSeries.map (Int.castRingHom ℂ) dj2_67PS = qExpansion 1 dj2_67MF := by
  rw [dj2_67PS, dj2_67MF, map_sub, map_pow, map_mul, map_C, qExpansion_subN,
    ModularForm.qExpansion_mcast, qExpansion_mfPowN, qExpansion_smulN, map_e4Z 67, map_deltaZ 67]
  rfl

theorem map_dj67 : PowerSeries.map (Int.castRingHom ℂ) dj67PS = qExpansion 1 dj67MF := by
  rw [dj67PS, dj67MF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_dj1_67, map_dj2_67]

noncomputable def maLHS67MF : ModularForm (Γ 67) 58 :=
  ModularForm.mcast (by norm_num) (F67MF.mul MA_scaledF67)

noncomputable def maRHS67MF : ModularForm (Γ 67) 58 :=
  (denA67 : ℂ) • ModularForm.mcast (by norm_num)
    ((G67MF.mul (mfPowN dj67MF 2)).mul e10_2_67)

noncomputable def maLHS67PS : ℤ⟦X⟧ := F67 * MA_scaledPS67
noncomputable def maRHS67PS : ℤ⟦X⟧ := C denA67 * ((G67 * dj67PS ^ 2) * e10_2_67Z)

theorem map_maLHS67 : PowerSeries.map (Int.castRingHom ℂ) maLHS67PS = qExpansion 1 maLHS67MF := by
  simp only [maLHS67PS, maLHS67MF, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul,
    map_F67, map_MA_scaled67]

theorem map_maRHS67 : PowerSeries.map (Int.castRingHom ℂ) maRHS67PS = qExpansion 1 maRHS67MF := by
  simp only [maRHS67PS, maRHS67MF, qExpansion_smulN, ModularForm.qExpansion_mcast, qExpansion_mul',
    qExpansion_mfPowN, map_mul, map_pow, map_C, map_G67, map_dj67, map_e10_2_67Z]
  rfl

private theorem getD_range_map67 {β : Type*} (n : ℕ) (f : ℕ → β) (b0 : β) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k b0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private def validB4_67 : B4Desc67 → Bool
  | .e4 | .e4N => true
  | .thMul i j => decide (i < 6 ∧ j < 6)

private def validB6_67 : B6Desc67 → Bool
  | .e6 | .e6N | .e10_2 | .e6_6 | .e2_10 => true
  | .thMulB4 i k => decide (i < 6 ∧ k < descB4_67.length)

private def validB12_67 : B12Desc67 → Bool
  | .delta | .deltaN => true
  | .b6Mul i j => decide (i < descB6_67.length ∧ j < descB6_67.length)

private def validB24_67 : B24Desc67 → Bool
  | .dB12 k | .dNB12 k => decide (k < descB12_67.length)
  | .b12Mul i j => decide (i < descB12_67.length ∧ j < descB12_67.length)

private def validB48_67 : B48Desc67 → Bool
  | .d2B24 k | .dN2B24 k => decide (k < descB24_67.length)
  | .b24Mul i j => decide (i < descB24_67.length ∧ j < descB24_67.length)

private def validMA_67 : MADesc67 × ℤ → Bool
  | (.e10B48 k, _) | (.e6B48 k, _) | (.e2B48 k, _) => decide (k < descB48_67.length)
  | (.b6B48 i k, _) => decide (i < descB6_67.length ∧ k < descB48_67.length)

private theorem descB4_67_valid : ∀ d ∈ descB4_67, validB4_67 d = true := by decide
private theorem descB6_67_valid : ∀ d ∈ descB6_67, validB6_67 d = true := by decide
private theorem descB12_67_valid : ∀ d ∈ descB12_67, validB12_67 d = true := by decide
set_option maxRecDepth 20000 in
private theorem descB24_67_valid : ∀ d ∈ descB24_67, validB24_67 d = true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem descB48_67_valid : ∀ d ∈ descB48_67, validB48_67 d = true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem termsMA_67_valid : ∀ tc ∈ termsMA67, validMA_67 tc = true := by decide +kernel

theorem cert_F67Mod {B : ℤ} {K : ℕ} {eTh mTh : List ℤ}
    (hTh : ∀ i < 6, Cert B K (thetaZ (lat67 i)) (eTh.getD i 0) (mTh.getD i 0)) :
    Cert B K F67 (evalF67Mod (B ^ (K + 1)) eTh) (nuF67Mod mTh) := by
  have hp {i j : ℕ} (hi : i < 6) (hj : j < 6) :=
    cert_mul_modP (hTh i hi) (hTh j hj)
  have h := cert_mod_eq
    ((((((((hp (i := 0) (j := 0) (by decide) (by decide)).C_mul 6).add
      ((hp (i := 0) (j := 1) (by decide) (by decide)).C_mul (-12))).add
      ((hp (i := 0) (j := 3) (by decide) (by decide)).C_mul (-2))).add
      ((hp (i := 0) (j := 5) (by decide) (by decide)).C_mul (-6))).add
      ((hp (i := 1) (j := 1) (by decide) (by decide)).C_mul 6)).add
      ((hp (i := 1) (j := 3) (by decide) (by decide)).C_mul 2)).add
      ((hp (i := 1) (j := 5) (by decide) (by decide)).C_mul 6))
  simpa only [F67, lat67, evalF67Mod, nuF67Mod,
    show |(6 : ℤ)| = 6 by decide, show |(-12 : ℤ)| = 12 by decide,
    show |(-2 : ℤ)| = 2 by decide, show |(-6 : ℤ)| = 6 by decide,
    show |(2 : ℤ)| = 2 by decide] using h

theorem cert_G67Mod {B : ℤ} {K : ℕ} {eTh mTh : List ℤ}
    (hTh : ∀ i < 6, Cert B K (thetaZ (lat67 i)) (eTh.getD i 0) (mTh.getD i 0)) :
    Cert B K G67 (evalG67Mod (B ^ (K + 1)) eTh) (nuG67Mod mTh) := by
  have hp {i j : ℕ} (hi : i < 6) (hj : j < 6) :=
    cert_mul_modP (hTh i hi) (hTh j hj)
  have h := cert_mod_eq
    ((((((((((((((hp (i := 0) (j := 0) (by decide) (by decide)).C_mul (-20)).add
      ((hp (i := 0) (j := 1) (by decide) (by decide)).C_mul 27)).add
      ((hp (i := 0) (j := 2) (by decide) (by decide)).C_mul (-4))).add
      ((hp (i := 0) (j := 3) (by decide) (by decide)).C_mul (-2))).add
      ((hp (i := 0) (j := 4) (by decide) (by decide)).C_mul 4)).add
      ((hp (i := 0) (j := 5) (by decide) (by decide)).C_mul 15)).add
      ((hp (i := 1) (j := 1) (by decide) (by decide)).C_mul (-7))).add
      ((hp (i := 1) (j := 3) (by decide) (by decide)).C_mul (-4))).add
      ((hp (i := 1) (j := 5) (by decide) (by decide)).C_mul (-9))).add
      ((hp (i := 2) (j := 2) (by decide) (by decide)).C_mul 4)).add
      ((hp (i := 2) (j := 3) (by decide) (by decide)).C_mul (-2))).add
      ((hp (i := 2) (j := 4) (by decide) (by decide)).C_mul (-4))).add
      ((hp (i := 2) (j := 5) (by decide) (by decide)).C_mul 2))
  simpa only [G67, lat67, evalG67Mod, nuG67Mod,
    show |(-20 : ℤ)| = 20 by decide, show |(27 : ℤ)| = 27 by decide,
    show |(-4 : ℤ)| = 4 by decide, show |(-2 : ℤ)| = 2 by decide,
    show |(4 : ℤ)| = 4 by decide, show |(15 : ℤ)| = 15 by decide,
    show |(-7 : ℤ)| = 7 by decide, show |(-9 : ℤ)| = 9 by decide,
    show |(2 : ℤ)| = 2 by decide] using h

private theorem cert_MA67_pipeline_gen (B : ℤ) :
    Cert B 328 (maLHS67PS - maRHS67PS)
      (evalMA67Pipeline B (B ^ 329)) nuMA67Pipeline := by
  let M : ℤ := B ^ 329
  set eTh : List ℤ := (List.range 6).map fun i ↦ packIP B (sh67 i)
  set mTh : List ℤ := (List.range 6).map fun i ↦ packIP 1 (sh67 i)
  have hTh : ∀ i < 6, Cert B 328 (thetaZ (lat67 i)) (eTh.getD i 0) (mTh.getD i 0) := by
    intro i hi
    rw [getD_range_map67 6 _ 0 hi, getD_range_map67 6 _ 0 hi]
    exact cert_of_agree_pure B (agree67_all i hi) (sh67_len i hi)
  have hP := cert_of_agree_zT_pure B agreeZ_pent328 length_pentTab328
  have hPN := cert_of_agree_zT_pure B agreeZ_pent67_328 length_pent67Tab328
  have hE4 := cert_of_agree_zT_pure B agreeZ_e4_328 length_e4Tab328
  have hE4N := cert_of_agree_zT_pure B agreeZ_e4N67_328 length_e4N67Tab328
  have hE6 := cert_of_agree_zT_pure B agreeZ_e6_328 length_e6Tab328
  have hE6N := cert_of_agree_zT_pure B agreeZ_e6N67_328 length_e6N67Tab328
  have hD := cert_deltaZ_pure hP
  have hDN := cert_deltaNZ_pure (N := 67) hPN
  have hD2 := cert_pow_modP hD 2
  have hDN2 := cert_pow_modP hDN 2
  have h10 : Cert B 328 e10_2_67Z
      (mulModP M (powModP M B 6) (mulModP M (powModP M (packZP B pentTab328) 10) (powModP M (packZP B pent67Tab328) 2)))
      (1 * (packZAbsP pentTab328 ^ 10 * packZAbsP pent67Tab328 ^ 2)) :=
    cert_etaTwoZ_pure (N := 67) 10 2 6 hP hPN
  have h6 : Cert B 328 e6_6_67Z
      (mulModP M (powModP M B 17) (mulModP M (powModP M (packZP B pentTab328) 6) (powModP M (packZP B pent67Tab328) 6)))
      (1 * (packZAbsP pentTab328 ^ 6 * packZAbsP pent67Tab328 ^ 6)) :=
    cert_etaTwoZ_pure (N := 67) 6 6 17 hP hPN
  have h2 : Cert B 328 e2_10_67Z
      (mulModP M (powModP M B 28) (mulModP M (powModP M (packZP B pentTab328) 2) (powModP M (packZP B pent67Tab328) 10)))
      (1 * (packZAbsP pentTab328 ^ 2 * packZAbsP pent67Tab328 ^ 10)) :=
    cert_etaTwoZ_pure (N := 67) 2 10 28 hP hPN
  have hF := cert_F67Mod hTh
  have hG := cert_G67Mod hTh
  set eD := mulModP M (powModP M B 1) (powModP M (packZP B pentTab328) 24)
  set eDN := mulModP M (powModP M B 67) (powModP M (packZP B pent67Tab328) 24)
  set eD2 := powModP M eD 2
  set eDN2 := powModP M eDN 2
  set e10 := mulModP M (powModP M B 6) (mulModP M (powModP M (packZP B pentTab328) 10) (powModP M (packZP B pent67Tab328) 2))
  set e6 := mulModP M (powModP M B 17) (mulModP M (powModP M (packZP B pentTab328) 6) (powModP M (packZP B pent67Tab328) 6))
  set e2 := mulModP M (powModP M B 28) (mulModP M (powModP M (packZP B pentTab328) 2) (powModP M (packZP B pent67Tab328) 10))
  set mD := (1 : ℤ) * packZAbsP pentTab328 ^ 24
  set mDN := (1 : ℤ) * packZAbsP pent67Tab328 ^ 24
  set mD2 := mD ^ 2
  set mDN2 := mDN ^ 2
  set m10 := (1 : ℤ) * (packZAbsP pentTab328 ^ 10 * packZAbsP pent67Tab328 ^ 2)
  set m6 := (1 : ℤ) * (packZAbsP pentTab328 ^ 6 * packZAbsP pent67Tab328 ^ 6)
  set m2 := (1 : ℤ) * (packZAbsP pentTab328 ^ 2 * packZAbsP pent67Tab328 ^ 10)
  set eB4 : List ℤ := descB4_67.map (evalB4Item67 M (packZP B e4Tab328) (packZP B e4N67Tab328) eTh)
  set mB4 : List ℤ := descB4_67.map (nuB4Item67 (packZAbsP e4Tab328) (packZAbsP e4N67Tab328) mTh)
  have hB4 : ∀ k < descB4_67.length, Cert B 328 (b4PS67At k) (eB4.getD k 0) (mB4.getD k 0) := by
    intro k hk
    have hmem : descB4_67.getD k .e4 ∈ descB4_67 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hv := descB4_67_valid _ hmem
    have he : eB4.getD k 0 = evalB4Item67 M (packZP B e4Tab328) (packZP B e4N67Tab328) eTh (descB4_67.getD k .e4) := by
      simp [eB4, List.getD_eq_getElem?_getD, hk]
    have hm : mB4.getD k 0 = nuB4Item67 (packZAbsP e4Tab328) (packZAbsP e4N67Tab328) mTh (descB4_67.getD k .e4) := by
      simp [mB4, List.getD_eq_getElem?_getD, hk]
    rw [he, hm, b4PS67At]
    cases hd : descB4_67.getD k .e4 with
    | e4 => exact hE4
    | e4N => exact hE4N
    | thMul i j => rw [hd, validB4_67, decide_eq_true_eq] at hv; exact cert_mul_modP (hTh i hv.1) (hTh j hv.2)
  set eB6 : List ℤ := descB6_67.map (evalB6Item67 M (packZP B e6Tab328) (packZP B e6N67Tab328) e10 e6 e2 eTh eB4)
  set mB6 : List ℤ := descB6_67.map (nuB6Item67 (packZAbsP e6Tab328) (packZAbsP e6N67Tab328) m10 m6 m2 mTh mB4)
  have hB6 : ∀ k < descB6_67.length, Cert B 328 (b6PS67At k) (eB6.getD k 0) (mB6.getD k 0) := by
    intro k hk
    have hmem : descB6_67.getD k .e6 ∈ descB6_67 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hv := descB6_67_valid _ hmem
    have he : eB6.getD k 0 = evalB6Item67 M (packZP B e6Tab328) (packZP B e6N67Tab328) e10 e6 e2 eTh eB4 (descB6_67.getD k .e6) := by
      simp [eB6, List.getD_eq_getElem?_getD, hk]
    have hm : mB6.getD k 0 = nuB6Item67 (packZAbsP e6Tab328) (packZAbsP e6N67Tab328) m10 m6 m2 mTh mB4 (descB6_67.getD k .e6) := by
      simp [mB6, List.getD_eq_getElem?_getD, hk]
    rw [he, hm, b6PS67At]
    cases hd : descB6_67.getD k .e6 with
    | e6 => exact hE6
    | e6N => exact hE6N
    | e10_2 => exact h10
    | e6_6 => exact h6
    | e2_10 => exact h2
    | thMulB4 i j => rw [hd, validB6_67, decide_eq_true_eq] at hv; exact cert_mul_modP (hTh i hv.1) (hB4 j hv.2)
  set eB12 : List ℤ := descB12_67.map (evalB12Item67 M eD eDN eB6)
  set mB12 : List ℤ := descB12_67.map (nuB12Item67 mD mDN mB6)
  have hB12 : ∀ k < descB12_67.length, Cert B 328 (b12PS67At k) (eB12.getD k 0) (mB12.getD k 0) := by
    intro k hk
    have hmem : descB12_67.getD k .delta ∈ descB12_67 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hv := descB12_67_valid _ hmem
    have he : eB12.getD k 0 = evalB12Item67 M eD eDN eB6 (descB12_67.getD k .delta) := by
      simp [eB12, List.getD_eq_getElem?_getD, hk]
    have hm : mB12.getD k 0 = nuB12Item67 mD mDN mB6 (descB12_67.getD k .delta) := by
      simp [mB12, List.getD_eq_getElem?_getD, hk]
    rw [he, hm, b12PS67At]
    cases hd : descB12_67.getD k .delta with
    | delta => exact hD
    | deltaN => exact hDN
    | b6Mul i j => rw [hd, validB12_67, decide_eq_true_eq] at hv; exact cert_mul_modP (hB6 i hv.1) (hB6 j hv.2)
  set eB24 : List ℤ := descB24_67.map (evalB24Item67 M eD eDN eB12)
  set mB24 : List ℤ := descB24_67.map (nuB24Item67 mD mDN mB12)
  have hB24 : ∀ k < descB24_67.length, Cert B 328 (b24PS67At k) (eB24.getD k 0) (mB24.getD k 0) := by
    intro k hk
    have hmem : descB24_67.getD k (.dB12 0) ∈ descB24_67 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hv := descB24_67_valid _ hmem
    have he : eB24.getD k 0 = evalB24Item67 M eD eDN eB12 (descB24_67.getD k (.dB12 0)) := by
      simp [eB24, List.getD_eq_getElem?_getD, hk]
    have hm : mB24.getD k 0 = nuB24Item67 mD mDN mB12 (descB24_67.getD k (.dB12 0)) := by
      simp [mB24, List.getD_eq_getElem?_getD, hk]
    rw [he, hm, b24PS67At]
    cases hd : descB24_67.getD k (.dB12 0) with
    | dB12 j => rw [hd, validB24_67, decide_eq_true_eq] at hv; exact cert_mul_modP hD (hB12 j hv)
    | dNB12 j => rw [hd, validB24_67, decide_eq_true_eq] at hv; exact cert_mul_modP hDN (hB12 j hv)
    | b12Mul i j => rw [hd, validB24_67, decide_eq_true_eq] at hv; exact cert_mul_modP (hB12 i hv.1) (hB12 j hv.2)
  set eB48 : List ℤ := descB48_67.map (evalB48Item67 M eD2 eDN2 eB24)
  set mB48 : List ℤ := descB48_67.map (nuB48Item67 mD2 mDN2 mB24)
  have hB48 : ∀ k < descB48_67.length, Cert B 328 (b48PS67At k) (eB48.getD k 0) (mB48.getD k 0) := by
    intro k hk
    have hmem : descB48_67.getD k (.d2B24 0) ∈ descB48_67 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hv := descB48_67_valid _ hmem
    have he : eB48.getD k 0 = evalB48Item67 M eD2 eDN2 eB24 (descB48_67.getD k (.d2B24 0)) := by
      simp [eB48, List.getD_eq_getElem?_getD, hk]
    have hm : mB48.getD k 0 = nuB48Item67 mD2 mDN2 mB24 (descB48_67.getD k (.d2B24 0)) := by
      simp [mB48, List.getD_eq_getElem?_getD, hk]
    rw [he, hm, b48PS67At]
    cases hd : descB48_67.getD k (.d2B24 0) with
    | d2B24 j => rw [hd, validB48_67, decide_eq_true_eq] at hv; exact cert_mul_modP hD2 (hB24 j hv)
    | dN2B24 j => rw [hd, validB48_67, decide_eq_true_eq] at hv; exact cert_mul_modP hDN2 (hB24 j hv)
    | b24Mul i j => rw [hd, validB48_67, decide_eq_true_eq] at hv; exact cert_mul_modP (hB24 i hv.1) (hB24 j hv.2)
  have hFold : ∀ (l : List (MADesc67 × ℤ)),
      (∀ tc ∈ l, validMA_67 tc = true) →
      ∀ {S0 : ℤ⟦X⟧} {e0 m0 : ℤ}, Cert B 328 S0 e0 m0 →
      Cert B 328 (S0 + maSumPS67 l)
        (l.foldl (fun acc tc ↦ (acc + tc.2 * evalMAItem67 M e10 e6 e2 eB6 eB48 tc.1) % M) e0)
        (l.foldl (fun acc tc ↦ acc + (tc.2.natAbs : ℤ) * nuMAItem67 m10 m6 m2 mB6 mB48 tc.1) m0) := by
    intro l hl
    induction l with
    | nil => intro S0 e0 m0 h0; simpa [maSumPS67] using h0
    | cons tc rest ih =>
      intro S0 e0 m0 h0
      rcases tc with ⟨d, c⟩
      have hvd := hl (d, c) List.mem_cons_self
      have hItem : Cert B 328 (maItemPS67 d)
          (evalMAItem67 M e10 e6 e2 eB6 eB48 d)
          (nuMAItem67 m10 m6 m2 mB6 mB48 d) := by
        cases d with
        | e10B48 k => rw [validMA_67, decide_eq_true_eq] at hvd; exact cert_mul_modP h10 (hB48 k hvd)
        | e6B48 k => rw [validMA_67, decide_eq_true_eq] at hvd; exact cert_mul_modP h6 (hB48 k hvd)
        | e2B48 k => rw [validMA_67, decide_eq_true_eq] at hvd; exact cert_mul_modP h2 (hB48 k hvd)
        | b6B48 i k => rw [validMA_67, decide_eq_true_eq] at hvd; exact cert_mul_modP (hB6 i hvd.1) (hB48 k hvd.2)
      have hItemC : Cert B 328 (C c * maItemPS67 d)
          (c * evalMAItem67 M e10 e6 e2 eB6 eB48 d)
          ((c.natAbs : ℤ) * nuMAItem67 m10 m6 m2 mB6 mB48 d) := by
        simpa only [Int.natCast_natAbs] using hItem.C_mul c
      have hstep := cert_mod_eq (h0.add hItemC)
      have hrec := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) hstep
      simpa only [maSumPS67, List.foldl_cons, add_assoc] using hrec
  have hMA : Cert B 328 MA_scaledPS67
      (termsMA67.foldl (fun acc tc ↦ (acc + tc.2 * evalMAItem67 M e10 e6 e2 eB6 eB48 tc.1) % M) 0)
      (termsMA67.foldl (fun acc tc ↦ acc + (tc.2.natAbs : ℤ) * nuMAItem67 m10 m6 m2 mB6 mB48 tc.1) 0) := by
    simpa only [zero_add, MA_scaledPS67] using hFold termsMA67 termsMA_67_valid (Cert.zero B 328)
  have hE4_3 := cert_pow_modP hE4 3
  have hDj1 : Cert B 328 dj1_67PS ((powModP M (packZP B e4Tab328) 3 + 147197952000 * eD) % M)
      (packZAbsP e4Tab328 ^ 3 + 147197952000 * mD) := by
    have h := cert_mod_eq (hE4_3.add (hD.C_mul 147197952000))
    simpa only [dj1_67PS, show |(147197952000 : ℤ)| = 147197952000 by decide] using h
  have hDj2 : Cert B 328 dj2_67PS ((powModP M (packZP B e4Tab328) 3 - 16581375 * eD) % M)
      (packZAbsP e4Tab328 ^ 3 + 16581375 * mD) := by
    have h := cert_mod_eq (hE4_3.sub (hD.C_mul 16581375))
    simpa only [dj2_67PS, show |(16581375 : ℤ)| = 16581375 by decide] using h
  have hDj := cert_mul_modP hDj1 hDj2
  have hDjSq := cert_pow_modP hDj 2
  have hLHS := cert_mul_modP hF hMA
  have hRHS_raw := (cert_mul_modP (cert_mul_modP hG hDjSq) h10).C_mul denA67
  have hRHS : Cert B 328 maRHS67PS
      (denA67 * mulModP M (mulModP M (evalG67Mod M eTh)
        (powModP M (mulModP M ((powModP M (packZP B e4Tab328) 3 + 147197952000 * eD) % M)
          ((powModP M (packZP B e4Tab328) 3 - 16581375 * eD) % M)) 2)) e10)
      ((denA67.natAbs : ℤ) * ((nuG67Mod mTh *
        ((packZAbsP e4Tab328 ^ 3 + 147197952000 * mD) *
          (packZAbsP e4Tab328 ^ 3 + 16581375 * mD)) ^ 2) * m10)) := by
    simpa only [maRHS67PS, dj67PS, Int.natCast_natAbs] using hRHS_raw
  exact cert_mod_eq (hLHS.sub hRHS)

/-- **Weight-58 Sturm identity** for `MA_67`. -/
theorem sturm58_MA67 : maLHS67MF = maRHS67MF :=
  modularForm_eq_of_cert prime_67 (K := 328) (by decide)
    map_maLHS67 map_maRHS67 (cert_MA67_pipeline_gen B_MA67) eMA67_raw_mod mMA67_raw_lt

/-- Pointwise evaluation of `sturm58_MA67` on `ℍ`. -/
theorem apply_MA67 (τ : ℍ) :
    F67MF τ * MA_scaledF67 τ =
      (denA67 : ℂ) * G67MF τ *
        ((ModularForm.E₄ τ ^ 3 + 147197952000 * ModularForm.discriminant τ) *
          (ModularForm.E₄ τ ^ 3 - 16581375 * ModularForm.discriminant τ)) ^ 2 *
        e10_2_67 τ := by
  have h := congrArg (fun M : ModularForm (Γ 67) 58 ↦ M τ) sturm58_MA67
  change F67MF τ * MA_scaledF67 τ =
    (denA67 : ℂ) * ((G67MF τ * (mfPowN dj67MF 2 τ)) * e10_2_67 τ) at h
  rw [mfPowN_apply] at h
  have hdj1 : dj1_67MF τ = ModularForm.E₄ τ ^ 3 + 147197952000 * ModularForm.discriminant τ := by
    rw [dj1_67MF, add_apply, smul_apply, ModularForm.mcast_apply,
      mfPowN_apply, e4Form_apply, deltaFormN_apply, smul_eq_mul]
  have hdj2 : dj2_67MF τ = ModularForm.E₄ τ ^ 3 - 16581375 * ModularForm.discriminant τ := by
    rw [dj2_67MF, sub_apply, smul_apply, ModularForm.mcast_apply,
      mfPowN_apply, e4Form_apply, deltaFormN_apply, smul_eq_mul]
  have hdj : dj67MF τ = dj1_67MF τ * dj2_67MF τ := rfl
  rw [hdj, hdj1, hdj2] at h
  linear_combination h

end TauTrack.Level67
