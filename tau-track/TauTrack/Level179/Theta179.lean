/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Lattices179
import TauTrack.HeegnerDenom.BoxSliceBridge
import TauTrack.Level179.Theta179_Facts_Raw

/-!
# Assembled level-179 theta series up to `q^900` (newform lattices) and `q^361` (all lattices)
-/

namespace TauTrack.Level179

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.HeegnerDenom.BoxSliceBridge

theorem qf_g179_0 (a b c d : ℤ) : qf g179_0.G a b c d = q179_0 a b c d := by
  simp [qf, q179_0, g179_0]

theorem hist179_0_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 20) 900 q179_0 21 21 6 6 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 20) sh179_0 :=
  hist179_0_of_chol fun a b c d ↦ by
    dsimp only [chol179_0, q179_0]
    ring

/-- **`θ_0` up to `q^900`.** -/
theorem agree179_0 : AgreeTo 900 (thetaZ g179_0) (zN sh179_0) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_0 q179_0 qf_g179_0 21 21 6 6 sh179_0
    sh179_0_len sh179_0_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_0_pure

theorem qf_g179_1 (a b c d : ℤ) : qf g179_1.G a b c d = q179_1 a b c d := by
  simp [qf, q179_1, g179_1]

theorem hist179_1_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 20) 900 q179_1 30 15 8 4 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 20) sh179_1 :=
  hist179_1_of_chol fun a b c d ↦ by
    dsimp only [chol179_1, q179_1]
    ring

/-- **`θ_1` up to `q^900`.** -/
theorem agree179_1 : AgreeTo 900 (thetaZ g179_1) (zN sh179_1) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_1 q179_1 qf_g179_1 30 15 8 4 sh179_1
    sh179_1_len sh179_1_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_1_pure

theorem qf_g179_2 (a b c d : ℤ) : qf g179_2.G a b c d = q179_2 a b c d := by
  simp [qf, q179_2, g179_2]

theorem hist179_2_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 20) 900 q179_2 16 13 10 8 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 20) sh179_2 :=
  hist179_2_of_chol fun a b c d ↦ by
    dsimp only [chol179_2, q179_2]
    ring

/-- **`θ_2` up to `q^900`.** -/
theorem agree179_2 : AgreeTo 900 (thetaZ g179_2) (zN sh179_2) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_2 q179_2 qf_g179_2 16 13 10 8 sh179_2
    sh179_2_len sh179_2_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_2_pure

theorem qf_g179_3 (a b c d : ℤ) : qf g179_3.G a b c d = q179_3 a b c d := by
  simp [qf, q179_3, g179_3]

theorem hist179_3_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 20) 900 q179_3 15 13 12 10 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 20) sh179_3 :=
  hist179_3_of_chol fun a b c d ↦ by
    dsimp only [chol179_3, q179_3]
    ring

/-- **`θ_3` up to `q^900`.** -/
theorem agree179_3 : AgreeTo 900 (thetaZ g179_3) (zN sh179_3) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_3 q179_3 qf_g179_3 15 13 12 10 sh179_3
    sh179_3_len sh179_3_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_3_pure

theorem qf_g179_4 (a b c d : ℤ) : qf g179_4.G a b c d = q179_4 a b c d := by
  simp [qf, q179_4, g179_4]

theorem hist179_4_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 20) 900 q179_4 19 12 11 7 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 20) sh179_4 :=
  hist179_4_of_chol fun a b c d ↦ by
    dsimp only [chol179_4, q179_4]
    ring

/-- **`θ_4` up to `q^900`.** -/
theorem agree179_4 : AgreeTo 900 (thetaZ g179_4) (zN sh179_4) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_4 q179_4 qf_g179_4 19 12 11 7 sh179_4
    sh179_4_len sh179_4_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_4_pure

theorem qf_g179_5 (a b c d : ℤ) : qf g179_5.G a b c d = q179_5 a b c d := by
  simp [qf, q179_5, g179_5]

theorem hist179_5_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 20) 900 q179_5 19 15 10 7 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 20) sh179_5 :=
  hist179_5_of_chol fun a b c d ↦ by
    dsimp only [chol179_5, q179_5]
    ring

/-- **`θ_5` up to `q^900`.** -/
theorem agree179_5 : AgreeTo 900 (thetaZ g179_5) (zN sh179_5) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_5 q179_5 qf_g179_5 19 15 10 7 sh179_5
    sh179_5_len sh179_5_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_5_pure

theorem qf_g179_6 (a b c d : ℤ) : qf g179_6.G a b c d = q179_6 a b c d := by
  simp [qf, q179_6, g179_6]

theorem hist179_6_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 20) 900 q179_6 14 14 10 10 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 20) sh179_6 :=
  hist179_6_of_chol fun a b c d ↦ by
    dsimp only [chol179_6, q179_6]
    ring

/-- **`θ_6` up to `q^900`.** -/
theorem agree179_6 : AgreeTo 900 (thetaZ g179_6) (zN sh179_6) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_6 q179_6 qf_g179_6 14 14 10 10 sh179_6
    sh179_6_len sh179_6_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_6_pure

theorem qf_g179_7 (a b c d : ℤ) : qf g179_7.G a b c d = q179_7 a b c d := by
  simp [qf, q179_7, g179_7]

/-- **`θ_7` up to `q^361`.** -/
theorem agree179_7 : AgreeTo 361 (thetaZ g179_7) (zN sh179_7) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_7 q179_7 qf_g179_7 19 19 2 2 sh179_7
    sh179_7_len sh179_7_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_7_pure

theorem qf_g179_8 (a b c d : ℤ) : qf g179_8.G a b c d = q179_8 a b c d := by
  simp [qf, q179_8, g179_8]

/-- **`θ_8` up to `q^361`.** -/
theorem agree179_8 : AgreeTo 361 (thetaZ g179_8) (zN sh179_8) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_8 q179_8 qf_g179_8 8 8 6 6 sh179_8
    sh179_8_len sh179_8_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_8_pure

theorem qf_g179_9 (a b c d : ℤ) : qf g179_9.G a b c d = q179_9 a b c d := by
  simp [qf, q179_9, g179_9]

/-- **`θ_9` up to `q^361`.** -/
theorem agree179_9 : AgreeTo 361 (thetaZ g179_9) (zN sh179_9) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_9 q179_9 qf_g179_9 8 8 7 7 sh179_9
    sh179_9_len sh179_9_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_9_pure

theorem qf_g179_10 (a b c d : ℤ) : qf g179_10.G a b c d = q179_10 a b c d := by
  simp [qf, q179_10, g179_10]

/-- **`θ_10` up to `q^361`.** -/
theorem agree179_10 : AgreeTo 361 (thetaZ g179_10) (zN sh179_10) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_10 q179_10 qf_g179_10 11 11 4 4 sh179_10
    sh179_10_len sh179_10_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_10_pure

theorem qf_g179_11 (a b c d : ℤ) : qf g179_11.G a b c d = q179_11 a b c d := by
  simp [qf, q179_11, g179_11]

/-- **`θ_11` up to `q^361`.** -/
theorem agree179_11 : AgreeTo 361 (thetaZ g179_11) (zN sh179_11) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_11 q179_11 qf_g179_11 7 7 7 7 sh179_11
    sh179_11_len sh179_11_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_11_pure

theorem qf_g179_12 (a b c d : ℤ) : qf g179_12.G a b c d = q179_12 a b c d := by
  simp [qf, q179_12, g179_12]

/-- **`θ_12` up to `q^361`.** -/
theorem agree179_12 : AgreeTo 361 (thetaZ g179_12) (zN sh179_12) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_12 q179_12 qf_g179_12 8 8 8 8 sh179_12
    sh179_12_len sh179_12_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_12_pure

theorem qf_g179_13 (a b c d : ℤ) : qf g179_13.G a b c d = q179_13 a b c d := by
  simp [qf, q179_13, g179_13]

/-- **`θ_13` up to `q^361`.** -/
theorem agree179_13 : AgreeTo 361 (thetaZ g179_13) (zN sh179_13) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_13 q179_13 qf_g179_13 19 6 5 4 sh179_13
    sh179_13_len sh179_13_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_13_pure

theorem qf_g179_14 (a b c d : ℤ) : qf g179_14.G a b c d = q179_14 a b c d := by
  simp [qf, q179_14, g179_14]

/-- **`θ_14` up to `q^361`.** -/
theorem agree179_14 : AgreeTo 361 (thetaZ g179_14) (zN sh179_14) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_14 q179_14 qf_g179_14 13 8 5 4 sh179_14
    sh179_14_len sh179_14_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_14_pure

theorem qf_g179_15 (a b c d : ℤ) : qf g179_15.G a b c d = q179_15 a b c d := by
  simp [qf, q179_15, g179_15]

/-- **`θ_15` up to `q^361`.** -/
theorem agree179_15 : AgreeTo 361 (thetaZ g179_15) (zN sh179_15) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_15 q179_15 qf_g179_15 13 8 6 4 sh179_15
    sh179_15_len sh179_15_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_15_pure

theorem qf_g179_16 (a b c d : ℤ) : qf g179_16.G a b c d = q179_16 a b c d := by
  simp [qf, q179_16, g179_16]

/-- **`θ_16` up to `q^361`.** -/
theorem agree179_16 : AgreeTo 361 (thetaZ g179_16) (zN sh179_16) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_16 q179_16 qf_g179_16 11 10 9 2 sh179_16
    sh179_16_len sh179_16_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_16_pure

theorem qf_g179_17 (a b c d : ℤ) : qf g179_17.G a b c d = q179_17 a b c d := by
  simp [qf, q179_17, g179_17]

/-- **`θ_17` up to `q^361`.** -/
theorem agree179_17 : AgreeTo 361 (thetaZ g179_17) (zN sh179_17) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_17 q179_17 qf_g179_17 11 9 6 4 sh179_17
    sh179_17_len sh179_17_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_17_pure

theorem qf_g179_18 (a b c d : ℤ) : qf g179_18.G a b c d = q179_18 a b c d := by
  simp [qf, q179_18, g179_18]

/-- **`θ_18` up to `q^361`.** -/
theorem agree179_18 : AgreeTo 361 (thetaZ g179_18) (zN sh179_18) :=
  agree_thetaZ_of_boxPowP (by norm_num) g179_18 q179_18 qf_g179_18 11 9 7 4 sh179_18
    sh179_18_len sh179_18_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist179_18_pure

theorem agree179_sturm : ∀ k < 19, AgreeTo 361 (thetaZ (lat179 k)) (zN (sh179 k)) := by
  intro k hk n hn
  interval_cases k
  · exact agree179_0 n (by omega)
  · exact agree179_1 n (by omega)
  · exact agree179_2 n (by omega)
  · exact agree179_3 n (by omega)
  · exact agree179_4 n (by omega)
  · exact agree179_5 n (by omega)
  · exact agree179_6 n (by omega)
  · exact agree179_7 n hn
  · exact agree179_8 n hn
  · exact agree179_9 n hn
  · exact agree179_10 n hn
  · exact agree179_11 n hn
  · exact agree179_12 n hn
  · exact agree179_13 n hn
  · exact agree179_14 n hn
  · exact agree179_15 n hn
  · exact agree179_16 n hn
  · exact agree179_17 n hn
  · exact agree179_18 n hn

end TauTrack.Level179
