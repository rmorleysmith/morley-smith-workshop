/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Lattices233
import TauTrack.HeegnerDenom.BoxSliceBridge
import TauTrack.Level233.Theta233_Facts_Raw

/-!
# Assembled level-233 theta series up to `q^1521` (newform lattices) and `q^390` (all lattices)
-/

namespace TauTrack.Level233

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.HeegnerDenom.BoxSliceBridge

theorem qf_g233_0 (a b c d : ℤ) : qf g233_0.G a b c d = q233_0 a b c d := by
  simp [qf, q233_0, g233_0]

theorem hist233_0_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_0 31 31 7 7 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_0 :=
  hist233_0_of_chol fun a b c d ↦ by
    dsimp only [chol233_0, q233_0]
    ring

/-- **`θ_0` up to `q^1521`.** -/
theorem agree233_0 : AgreeTo 1521 (thetaZ g233_0) (zN sh233_0) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_0 q233_0 qf_g233_0 31 31 7 7 sh233_0
    sh233_0_len sh233_0_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_0_pure

theorem qf_g233_1 (a b c d : ℤ) : qf g233_1.G a b c d = q233_1 a b c d := by
  simp [qf, q233_1, g233_1]

theorem hist233_1_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_1 39 22 8 5 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_1 :=
  hist233_1_of_chol fun a b c d ↦ by
    dsimp only [chol233_1, q233_1]
    ring

/-- **`θ_1` up to `q^1521`.** -/
theorem agree233_1 : AgreeTo 1521 (thetaZ g233_1) (zN sh233_1) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_1 q233_1 qf_g233_1 39 22 8 5 sh233_1
    sh233_1_len sh233_1_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_1_pure

theorem qf_g233_2 (a b c d : ℤ) : qf g233_2.G a b c d = q233_2 a b c d := by
  simp [qf, q233_2, g233_2]

theorem hist233_2_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_2 27 16 12 7 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_2 :=
  hist233_2_of_chol fun a b c d ↦ by
    dsimp only [chol233_2, q233_2]
    ring

/-- **`θ_2` up to `q^1521`.** -/
theorem agree233_2 : AgreeTo 1521 (thetaZ g233_2) (zN sh233_2) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_2 q233_2 qf_g233_2 27 16 12 7 sh233_2
    sh233_2_len sh233_2_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_2_pure

theorem qf_g233_3 (a b c d : ℤ) : qf g233_3.G a b c d = q233_3 a b c d := by
  simp [qf, q233_3, g233_3]

theorem hist233_3_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_3 19 15 13 10 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_3 :=
  hist233_3_of_chol fun a b c d ↦ by
    dsimp only [chol233_3, q233_3]
    ring

/-- **`θ_3` up to `q^1521`.** -/
theorem agree233_3 : AgreeTo 1521 (thetaZ g233_3) (zN sh233_3) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_3 q233_3 qf_g233_3 19 15 13 10 sh233_3
    sh233_3_len sh233_3_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_3_pure

theorem qf_g233_4 (a b c d : ℤ) : qf g233_4.G a b c d = q233_4 a b c d := by
  simp [qf, q233_4, g233_4]

theorem hist233_4_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_4 19 17 11 10 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_4 :=
  hist233_4_of_chol fun a b c d ↦ by
    dsimp only [chol233_4, q233_4]
    ring

/-- **`θ_4` up to `q^1521`.** -/
theorem agree233_4 : AgreeTo 1521 (thetaZ g233_4) (zN sh233_4) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_4 q233_4 qf_g233_4 19 17 11 10 sh233_4
    sh233_4_len sh233_4_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_4_pure

theorem qf_g233_5 (a b c d : ℤ) : qf g233_5.G a b c d = q233_5 a b c d := by
  simp [qf, q233_5, g233_5]

theorem hist233_5_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_5 18 16 12 11 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_5 :=
  hist233_5_of_chol fun a b c d ↦ by
    dsimp only [chol233_5, q233_5]
    ring

/-- **`θ_5` up to `q^1521`.** -/
theorem agree233_5 : AgreeTo 1521 (thetaZ g233_5) (zN sh233_5) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_5 q233_5 qf_g233_5 18 16 12 11 sh233_5
    sh233_5_len sh233_5_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_5_pure

theorem qf_g233_6 (a b c d : ℤ) : qf g233_6.G a b c d = q233_6 a b c d := by
  simp [qf, q233_6, g233_6]

theorem hist233_6_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_6 18 16 13 12 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_6 :=
  hist233_6_of_chol fun a b c d ↦ by
    dsimp only [chol233_6, q233_6]
    ring

/-- **`θ_6` up to `q^1521`.** -/
theorem agree233_6 : AgreeTo 1521 (thetaZ g233_6) (zN sh233_6) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_6 q233_6 qf_g233_6 18 16 13 12 sh233_6
    sh233_6_len sh233_6_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_6_pure

theorem qf_g233_7 (a b c d : ℤ) : qf g233_7.G a b c d = q233_7 a b c d := by
  simp [qf, q233_7, g233_7]

theorem hist233_7_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_7 16 16 15 14 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_7 :=
  hist233_7_of_chol fun a b c d ↦ by
    dsimp only [chol233_7, q233_7]
    ring

/-- **`θ_7` up to `q^1521`.** -/
theorem agree233_7 : AgreeTo 1521 (thetaZ g233_7) (zN sh233_7) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_7 q233_7 qf_g233_7 16 16 15 14 sh233_7
    sh233_7_len sh233_7_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_7_pure

theorem qf_g233_8 (a b c d : ℤ) : qf g233_8.G a b c d = q233_8 a b c d := by
  simp [qf, q233_8, g233_8]

theorem hist233_8_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_8 23 15 15 8 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_8 :=
  hist233_8_of_chol fun a b c d ↦ by
    dsimp only [chol233_8, q233_8]
    ring

/-- **`θ_8` up to `q^1521`.** -/
theorem agree233_8 : AgreeTo 1521 (thetaZ g233_8) (zN sh233_8) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_8 q233_8 qf_g233_8 23 15 15 8 sh233_8
    sh233_8_len sh233_8_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_8_pure

theorem qf_g233_9 (a b c d : ℤ) : qf g233_9.G a b c d = q233_9 a b c d := by
  simp [qf, q233_9, g233_9]

theorem hist233_9_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_9 22 15 13 8 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_9 :=
  hist233_9_of_chol fun a b c d ↦ by
    dsimp only [chol233_9, q233_9]
    ring

/-- **`θ_9` up to `q^1521`.** -/
theorem agree233_9 : AgreeTo 1521 (thetaZ g233_9) (zN sh233_9) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_9 q233_9 qf_g233_9 22 15 13 8 sh233_9
    sh233_9_len sh233_9_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_9_pure

theorem qf_g233_10 (a b c d : ℤ) : qf g233_10.G a b c d = q233_10 a b c d := by
  simp [qf, q233_10, g233_10]

theorem hist233_10_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_10 17 17 11 11 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_10 :=
  hist233_10_of_chol fun a b c d ↦ by
    dsimp only [chol233_10, q233_10]
    ring

/-- **`θ_10` up to `q^1521`.** -/
theorem agree233_10 : AgreeTo 1521 (thetaZ g233_10) (zN sh233_10) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_10 q233_10 qf_g233_10 17 17 11 11 sh233_10
    sh233_10_len sh233_10_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_10_pure

theorem qf_g233_11 (a b c d : ℤ) : qf g233_11.G a b c d = q233_11 a b c d := by
  simp [qf, q233_11, g233_11]

theorem hist233_11_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_11 19 18 12 12 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_11 :=
  hist233_11_of_chol fun a b c d ↦ by
    dsimp only [chol233_11, q233_11]
    ring

/-- **`θ_11` up to `q^1521`.** -/
theorem agree233_11 : AgreeTo 1521 (thetaZ g233_11) (zN sh233_11) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_11 q233_11 qf_g233_11 19 18 12 12 sh233_11
    sh233_11_len sh233_11_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_11_pure

theorem qf_g233_12 (a b c d : ℤ) : qf g233_12.G a b c d = q233_12 a b c d := by
  simp [qf, q233_12, g233_12]

theorem hist233_12_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 21) 1521 q233_12 16 16 12 12 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 21) sh233_12 :=
  hist233_12_of_chol fun a b c d ↦ by
    dsimp only [chol233_12, q233_12]
    ring

/-- **`θ_12` up to `q^1521`.** -/
theorem agree233_12 : AgreeTo 1521 (thetaZ g233_12) (zN sh233_12) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_12 q233_12 qf_g233_12 16 16 12 12 sh233_12
    sh233_12_len sh233_12_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_12_pure

theorem qf_g233_13 (a b c d : ℤ) : qf g233_13.G a b c d = q233_13 a b c d := by
  simp [qf, q233_13, g233_13]

/-- **`θ_13` up to `q^390`.** -/
theorem agree233_13 : AgreeTo 390 (thetaZ g233_13) (zN sh233_13) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_13 q233_13 qf_g233_13 20 5 5 4 sh233_13
    sh233_13_len sh233_13_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_13_pure

theorem qf_g233_14 (a b c d : ℤ) : qf g233_14.G a b c d = q233_14 a b c d := by
  simp [qf, q233_14, g233_14]

/-- **`θ_14` up to `q^390`.** -/
theorem agree233_14 : AgreeTo 390 (thetaZ g233_14) (zN sh233_14) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_14 q233_14 qf_g233_14 14 6 6 5 sh233_14
    sh233_14_len sh233_14_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_14_pure

theorem qf_g233_15 (a b c d : ℤ) : qf g233_15.G a b c d = q233_15 a b c d := by
  simp [qf, q233_15, g233_15]

/-- **`θ_15` up to `q^390`.** -/
theorem agree233_15 : AgreeTo 390 (thetaZ g233_15) (zN sh233_15) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_15 q233_15 qf_g233_15 14 6 5 5 sh233_15
    sh233_15_len sh233_15_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_15_pure

theorem qf_g233_16 (a b c d : ℤ) : qf g233_16.G a b c d = q233_16 a b c d := by
  simp [qf, q233_16, g233_16]

/-- **`θ_16` up to `q^390`.** -/
theorem agree233_16 : AgreeTo 390 (thetaZ g233_16) (zN sh233_16) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_16 q233_16 qf_g233_16 10 8 8 4 sh233_16
    sh233_16_len sh233_16_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_16_pure

theorem qf_g233_17 (a b c d : ℤ) : qf g233_17.G a b c d = q233_17 a b c d := by
  simp [qf, q233_17, g233_17]

/-- **`θ_17` up to `q^390`.** -/
theorem agree233_17 : AgreeTo 390 (thetaZ g233_17) (zN sh233_17) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_17 q233_17 qf_g233_17 10 8 7 4 sh233_17
    sh233_17_len sh233_17_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_17_pure

theorem qf_g233_18 (a b c d : ℤ) : qf g233_18.G a b c d = q233_18 a b c d := by
  simp [qf, q233_18, g233_18]

/-- **`θ_18` up to `q^390`.** -/
theorem agree233_18 : AgreeTo 390 (thetaZ g233_18) (zN sh233_18) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_18 q233_18 qf_g233_18 10 7 6 5 sh233_18
    sh233_18_len sh233_18_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_18_pure

theorem qf_g233_19 (a b c d : ℤ) : qf g233_19.G a b c d = q233_19 a b c d := by
  simp [qf, q233_19, g233_19]

/-- **`θ_19` up to `q^390`.** -/
theorem agree233_19 : AgreeTo 390 (thetaZ g233_19) (zN sh233_19) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_19 q233_19 qf_g233_19 9 8 6 6 sh233_19
    sh233_19_len sh233_19_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_19_pure

theorem qf_g233_20 (a b c d : ℤ) : qf g233_20.G a b c d = q233_20 a b c d := by
  simp [qf, q233_20, g233_20]

/-- **`θ_20` up to `q^390`.** -/
theorem agree233_20 : AgreeTo 390 (thetaZ g233_20) (zN sh233_20) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_20 q233_20 qf_g233_20 11 10 8 2 sh233_20
    sh233_20_len sh233_20_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_20_pure

theorem qf_g233_21 (a b c d : ℤ) : qf g233_21.G a b c d = q233_21 a b c d := by
  simp [qf, q233_21, g233_21]

/-- **`θ_21` up to `q^390`.** -/
theorem agree233_21 : AgreeTo 390 (thetaZ g233_21) (zN sh233_21) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_21 q233_21 qf_g233_21 10 9 8 3 sh233_21
    sh233_21_len sh233_21_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_21_pure

theorem qf_g233_22 (a b c d : ℤ) : qf g233_22.G a b c d = q233_22 a b c d := by
  simp [qf, q233_22, g233_22]

/-- **`θ_22` up to `q^390`.** -/
theorem agree233_22 : AgreeTo 390 (thetaZ g233_22) (zN sh233_22) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_22 q233_22 qf_g233_22 10 8 8 3 sh233_22
    sh233_22_len sh233_22_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_22_pure

theorem qf_g233_23 (a b c d : ℤ) : qf g233_23.G a b c d = q233_23 a b c d := by
  simp [qf, q233_23, g233_23]

/-- **`θ_23` up to `q^390`.** -/
theorem agree233_23 : AgreeTo 390 (thetaZ g233_23) (zN sh233_23) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_23 q233_23 qf_g233_23 12 7 6 5 sh233_23
    sh233_23_len sh233_23_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_23_pure

theorem qf_g233_24 (a b c d : ℤ) : qf g233_24.G a b c d = q233_24 a b c d := by
  simp [qf, q233_24, g233_24]

/-- **`θ_24` up to `q^390`.** -/
theorem agree233_24 : AgreeTo 390 (thetaZ g233_24) (zN sh233_24) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_24 q233_24 qf_g233_24 11 7 6 5 sh233_24
    sh233_24_len sh233_24_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_24_pure

theorem qf_g233_25 (a b c d : ℤ) : qf g233_25.G a b c d = q233_25 a b c d := by
  simp [qf, q233_25, g233_25]

/-- **`θ_25` up to `q^390`.** -/
theorem agree233_25 : AgreeTo 390 (thetaZ g233_25) (zN sh233_25) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_25 q233_25 qf_g233_25 8 8 7 5 sh233_25
    sh233_25_len sh233_25_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_25_pure

theorem qf_g233_26 (a b c d : ℤ) : qf g233_26.G a b c d = q233_26 a b c d := by
  simp [qf, q233_26, g233_26]

/-- **`θ_26` up to `q^390`.** -/
theorem agree233_26 : AgreeTo 390 (thetaZ g233_26) (zN sh233_26) :=
  agree_thetaZ_of_boxPowP (by norm_num) g233_26 q233_26 qf_g233_26 8 8 6 6 sh233_26
    sh233_26_len sh233_26_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist233_26_pure

theorem agree233_sturm : ∀ k < 27, AgreeTo 390 (thetaZ (lat233 k)) (zN (sh233 k)) := by
  intro k hk n hn
  interval_cases k
  · exact agree233_0 n (by omega)
  · exact agree233_1 n (by omega)
  · exact agree233_2 n (by omega)
  · exact agree233_3 n (by omega)
  · exact agree233_4 n (by omega)
  · exact agree233_5 n (by omega)
  · exact agree233_6 n (by omega)
  · exact agree233_7 n (by omega)
  · exact agree233_8 n (by omega)
  · exact agree233_9 n (by omega)
  · exact agree233_10 n (by omega)
  · exact agree233_11 n (by omega)
  · exact agree233_12 n (by omega)
  · exact agree233_13 n hn
  · exact agree233_14 n hn
  · exact agree233_15 n hn
  · exact agree233_16 n hn
  · exact agree233_17 n hn
  · exact agree233_18 n hn
  · exact agree233_19 n hn
  · exact agree233_20 n hn
  · exact agree233_21 n hn
  · exact agree233_22 n hn
  · exact agree233_23 n hn
  · exact agree233_24 n hn
  · exact agree233_25 n hn
  · exact agree233_26 n hn

end TauTrack.Level233
