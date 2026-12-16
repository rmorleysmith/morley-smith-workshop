/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Lattices353
import TauTrack.HeegnerDenom.BoxSliceBridge
import TauTrack.HeegnerDenom.PolyTruncBridge
import TauTrack.PrimeLevel.PolyTruncExtraBridge
import TauTrack.HeegnerDenom.WeightTwelveChart
import TauTrack.Level353.Theta353_Facts_Raw

namespace TauTrack.Level353

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.HeegnerDenom.BoxSliceBridge TauTrack.HeegnerDenom.PolyTruncPure
  TauTrack.HeegnerDenom.PolyTruncBridge TauTrack.HeegnerDenom.WeightTwelve

theorem qf_g353_0 (a b c d : ℤ) : qf g353_0.G a b c d = q353_0 a b c d := by
  simp [qf, q353_0, g353_0, Gmat353_0]

theorem hist353_0_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_0 28 28 2 2 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_0 :=
  hist353_0_of_chol fun a b c d ↦ by
    dsimp only [chol353_0, q353_0]
    ring

theorem agree353_0 : AgreeTo 591 (thetaZ g353_0) (zN sh353_0) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_0 q353_0 qf_g353_0 28 28 2 2 sh353_0
    sh353_0_len sh353_0_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_0_pure

theorem tcert_th353_0 : TCert 591 (thetaZ g353_0) (ofNatList sh353_0) :=
  TCert.of_agreeTo_zN agree353_0

theorem qf_g353_1 (a b c d : ℤ) : qf g353_1.G a b c d = q353_1 a b c d := by
  simp [qf, q353_1, g353_1, Gmat353_1]

theorem hist353_1_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_1 19 19 3 3 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_1 :=
  hist353_1_of_chol fun a b c d ↦ by
    dsimp only [chol353_1, q353_1]
    ring

theorem agree353_1 : AgreeTo 591 (thetaZ g353_1) (zN sh353_1) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_1 q353_1 qf_g353_1 19 19 3 3 sh353_1
    sh353_1_len sh353_1_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_1_pure

theorem tcert_th353_1 : TCert 591 (thetaZ g353_1) (ofNatList sh353_1) :=
  TCert.of_agreeTo_zN agree353_1

theorem qf_g353_2 (a b c d : ℤ) : qf g353_2.G a b c d = q353_2 a b c d := by
  simp [qf, q353_2, g353_2, Gmat353_2]

theorem hist353_2_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_2 14 14 5 5 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_2 :=
  hist353_2_of_chol fun a b c d ↦ by
    dsimp only [chol353_2, q353_2]
    ring

theorem agree353_2 : AgreeTo 591 (thetaZ g353_2) (zN sh353_2) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_2 q353_2 qf_g353_2 14 14 5 5 sh353_2
    sh353_2_len sh353_2_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_2_pure

theorem tcert_th353_2 : TCert 591 (thetaZ g353_2) (ofNatList sh353_2) :=
  TCert.of_agreeTo_zN agree353_2

theorem qf_g353_3 (a b c d : ℤ) : qf g353_3.G a b c d = q353_3 a b c d := by
  simp [qf, q353_3, g353_3, Gmat353_3]

theorem hist353_3_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_3 10 10 7 7 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_3 :=
  hist353_3_of_chol fun a b c d ↦ by
    dsimp only [chol353_3, q353_3]
    ring

theorem agree353_3 : AgreeTo 591 (thetaZ g353_3) (zN sh353_3) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_3 q353_3 qf_g353_3 10 10 7 7 sh353_3
    sh353_3_len sh353_3_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_3_pure

theorem tcert_th353_3 : TCert 591 (thetaZ g353_3) (ofNatList sh353_3) :=
  TCert.of_agreeTo_zN agree353_3

theorem qf_g353_4 (a b c d : ℤ) : qf g353_4.G a b c d = q353_4 a b c d := by
  simp [qf, q353_4, g353_4, Gmat353_4]

theorem hist353_4_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_4 10 10 7 7 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_4 :=
  hist353_4_of_chol fun a b c d ↦ by
    dsimp only [chol353_4, q353_4]
    ring

theorem agree353_4 : AgreeTo 591 (thetaZ g353_4) (zN sh353_4) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_4 q353_4 qf_g353_4 10 10 7 7 sh353_4
    sh353_4_len sh353_4_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_4_pure

theorem tcert_th353_4 : TCert 591 (thetaZ g353_4) (ofNatList sh353_4) :=
  TCert.of_agreeTo_zN agree353_4

theorem qf_g353_5 (a b c d : ℤ) : qf g353_5.G a b c d = q353_5 a b c d := by
  simp [qf, q353_5, g353_5, Gmat353_5]

theorem hist353_5_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_5 12 10 7 7 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_5 :=
  hist353_5_of_chol fun a b c d ↦ by
    dsimp only [chol353_5, q353_5]
    ring

theorem agree353_5 : AgreeTo 591 (thetaZ g353_5) (zN sh353_5) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_5 q353_5 qf_g353_5 12 10 7 7 sh353_5
    sh353_5_len sh353_5_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_5_pure

theorem tcert_th353_5 : TCert 591 (thetaZ g353_5) (ofNatList sh353_5) :=
  TCert.of_agreeTo_zN agree353_5

theorem qf_g353_6 (a b c d : ℤ) : qf g353_6.G a b c d = q353_6 a b c d := by
  simp [qf, q353_6, g353_6, Gmat353_6]

theorem hist353_6_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_6 9 9 8 8 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_6 :=
  hist353_6_of_chol fun a b c d ↦ by
    dsimp only [chol353_6, q353_6]
    ring

theorem agree353_6 : AgreeTo 591 (thetaZ g353_6) (zN sh353_6) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_6 q353_6 qf_g353_6 9 9 8 8 sh353_6
    sh353_6_len sh353_6_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_6_pure

theorem tcert_th353_6 : TCert 591 (thetaZ g353_6) (ofNatList sh353_6) :=
  TCert.of_agreeTo_zN agree353_6

theorem qf_g353_7 (a b c d : ℤ) : qf g353_7.G a b c d = q353_7 a b c d := by
  simp [qf, q353_7, g353_7, Gmat353_7]

theorem hist353_7_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_7 8 8 8 8 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_7 :=
  hist353_7_of_chol fun a b c d ↦ by
    dsimp only [chol353_7, q353_7]
    ring

theorem agree353_7 : AgreeTo 591 (thetaZ g353_7) (zN sh353_7) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_7 q353_7 qf_g353_7 8 8 8 8 sh353_7
    sh353_7_len sh353_7_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_7_pure

theorem tcert_th353_7 : TCert 591 (thetaZ g353_7) (ofNatList sh353_7) :=
  TCert.of_agreeTo_zN agree353_7

theorem qf_g353_8 (a b c d : ℤ) : qf g353_8.G a b c d = q353_8 a b c d := by
  simp [qf, q353_8, g353_8, Gmat353_8]

theorem hist353_8_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_8 9 9 8 8 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_8 :=
  hist353_8_of_chol fun a b c d ↦ by
    dsimp only [chol353_8, q353_8]
    ring

theorem agree353_8 : AgreeTo 591 (thetaZ g353_8) (zN sh353_8) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_8 q353_8 qf_g353_8 9 9 8 8 sh353_8
    sh353_8_len sh353_8_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_8_pure

theorem tcert_th353_8 : TCert 591 (thetaZ g353_8) (ofNatList sh353_8) :=
  TCert.of_agreeTo_zN agree353_8

theorem qf_g353_9 (a b c d : ℤ) : qf g353_9.G a b c d = q353_9 a b c d := by
  simp [qf, q353_9, g353_9, Gmat353_9]

theorem hist353_9_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_9 12 12 5 5 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_9 :=
  hist353_9_of_chol fun a b c d ↦ by
    dsimp only [chol353_9, q353_9]
    ring

theorem agree353_9 : AgreeTo 591 (thetaZ g353_9) (zN sh353_9) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_9 q353_9 qf_g353_9 12 12 5 5 sh353_9
    sh353_9_len sh353_9_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_9_pure

theorem tcert_th353_9 : TCert 591 (thetaZ g353_9) (ofNatList sh353_9) :=
  TCert.of_agreeTo_zN agree353_9

theorem qf_g353_10 (a b c d : ℤ) : qf g353_10.G a b c d = q353_10 a b c d := by
  simp [qf, q353_10, g353_10, Gmat353_10]

theorem hist353_10_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_10 11 11 6 6 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_10 :=
  hist353_10_of_chol fun a b c d ↦ by
    dsimp only [chol353_10, q353_10]
    ring

theorem agree353_10 : AgreeTo 591 (thetaZ g353_10) (zN sh353_10) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_10 q353_10 qf_g353_10 11 11 6 6 sh353_10
    sh353_10_len sh353_10_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_10_pure

theorem tcert_th353_10 : TCert 591 (thetaZ g353_10) (ofNatList sh353_10) :=
  TCert.of_agreeTo_zN agree353_10

theorem qf_g353_11 (a b c d : ℤ) : qf g353_11.G a b c d = q353_11 a b c d := by
  simp [qf, q353_11, g353_11, Gmat353_11]

theorem hist353_11_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 19) 591 q353_11 12 10 8 8 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 19) sh353_11 :=
  hist353_11_of_chol fun a b c d ↦ by
    dsimp only [chol353_11, q353_11]
    ring

theorem agree353_11 : AgreeTo 591 (thetaZ g353_11) (zN sh353_11) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_11 q353_11 qf_g353_11 12 10 8 8 sh353_11
    sh353_11_len sh353_11_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_11_pure

theorem tcert_th353_11 : TCert 591 (thetaZ g353_11) (ofNatList sh353_11) :=
  TCert.of_agreeTo_zN agree353_11

theorem qf_g353_12 (a b c d : ℤ) : qf g353_12.G a b c d = q353_12 a b c d := by
  simp [qf, q353_12, g353_12, Gmat353_12]

theorem hist353_12_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_12 10 10 6 6 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_12 :=
  hist353_12_of_chol fun a b c d ↦ by
    dsimp only [chol353_12, q353_12]
    ring

theorem agree353_12 : AgreeTo 591 (thetaZ g353_12) (zN sh353_12) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_12 q353_12 qf_g353_12 10 10 6 6 sh353_12
    sh353_12_len sh353_12_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_12_pure

theorem tcert_th353_12 : TCert 591 (thetaZ g353_12) (ofNatList sh353_12) :=
  TCert.of_agreeTo_zN agree353_12

theorem qf_g353_13 (a b c d : ℤ) : qf g353_13.G a b c d = q353_13 a b c d := by
  simp [qf, q353_13, g353_13, Gmat353_13]

theorem hist353_13_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_13 8 8 8 8 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_13 :=
  hist353_13_of_chol fun a b c d ↦ by
    dsimp only [chol353_13, q353_13]
    ring

theorem agree353_13 : AgreeTo 591 (thetaZ g353_13) (zN sh353_13) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_13 q353_13 qf_g353_13 8 8 8 8 sh353_13
    sh353_13_len sh353_13_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_13_pure

theorem tcert_th353_13 : TCert 591 (thetaZ g353_13) (ofNatList sh353_13) :=
  TCert.of_agreeTo_zN agree353_13

theorem qf_g353_14 (a b c d : ℤ) : qf g353_14.G a b c d = q353_14 a b c d := by
  simp [qf, q353_14, g353_14, Gmat353_14]

theorem hist353_14_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_14 16 16 4 4 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_14 :=
  hist353_14_of_chol fun a b c d ↦ by
    dsimp only [chol353_14, q353_14]
    ring

theorem agree353_14 : AgreeTo 591 (thetaZ g353_14) (zN sh353_14) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_14 q353_14 qf_g353_14 16 16 4 4 sh353_14
    sh353_14_len sh353_14_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_14_pure

theorem tcert_th353_14 : TCert 591 (thetaZ g353_14) (ofNatList sh353_14) :=
  TCert.of_agreeTo_zN agree353_14

theorem qf_g353_15 (a b c d : ℤ) : qf g353_15.G a b c d = q353_15 a b c d := by
  simp [qf, q353_15, g353_15, Gmat353_15]

theorem hist353_15_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_15 10 10 6 6 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_15 :=
  hist353_15_of_chol fun a b c d ↦ by
    dsimp only [chol353_15, q353_15]
    ring

theorem agree353_15 : AgreeTo 591 (thetaZ g353_15) (zN sh353_15) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_15 q353_15 qf_g353_15 10 10 6 6 sh353_15
    sh353_15_len sh353_15_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_15_pure

theorem tcert_th353_15 : TCert 591 (thetaZ g353_15) (ofNatList sh353_15) :=
  TCert.of_agreeTo_zN agree353_15

theorem qf_g353_16 (a b c d : ℤ) : qf g353_16.G a b c d = q353_16 a b c d := by
  simp [qf, q353_16, g353_16, Gmat353_16]

theorem hist353_16_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_16 8 8 8 8 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_16 :=
  hist353_16_of_chol fun a b c d ↦ by
    dsimp only [chol353_16, q353_16]
    ring

theorem agree353_16 : AgreeTo 591 (thetaZ g353_16) (zN sh353_16) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_16 q353_16 qf_g353_16 8 8 8 8 sh353_16
    sh353_16_len sh353_16_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_16_pure

theorem tcert_th353_16 : TCert 591 (thetaZ g353_16) (ofNatList sh353_16) :=
  TCert.of_agreeTo_zN agree353_16

theorem qf_g353_17 (a b c d : ℤ) : qf g353_17.G a b c d = q353_17 a b c d := by
  simp [qf, q353_17, g353_17, Gmat353_17]

theorem hist353_17_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_17 11 11 6 6 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_17 :=
  hist353_17_of_chol fun a b c d ↦ by
    dsimp only [chol353_17, q353_17]
    ring

theorem agree353_17 : AgreeTo 591 (thetaZ g353_17) (zN sh353_17) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_17 q353_17 qf_g353_17 11 11 6 6 sh353_17
    sh353_17_len sh353_17_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_17_pure

theorem tcert_th353_17 : TCert 591 (thetaZ g353_17) (ofNatList sh353_17) :=
  TCert.of_agreeTo_zN agree353_17

theorem qf_g353_18 (a b c d : ℤ) : qf g353_18.G a b c d = q353_18 a b c d := by
  simp [qf, q353_18, g353_18, Gmat353_18]

theorem hist353_18_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_18 9 9 7 7 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_18 :=
  hist353_18_of_chol fun a b c d ↦ by
    dsimp only [chol353_18, q353_18]
    ring

theorem agree353_18 : AgreeTo 591 (thetaZ g353_18) (zN sh353_18) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_18 q353_18 qf_g353_18 9 9 7 7 sh353_18
    sh353_18_len sh353_18_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_18_pure

theorem tcert_th353_18 : TCert 591 (thetaZ g353_18) (ofNatList sh353_18) :=
  TCert.of_agreeTo_zN agree353_18

theorem qf_g353_19 (a b c d : ℤ) : qf g353_19.G a b c d = q353_19 a b c d := by
  simp [qf, q353_19, g353_19, Gmat353_19]

theorem hist353_19_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_19 24 7 5 4 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_19 :=
  hist353_19_of_chol fun a b c d ↦ by
    dsimp only [chol353_19, q353_19]
    ring

theorem agree353_19 : AgreeTo 591 (thetaZ g353_19) (zN sh353_19) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_19 q353_19 qf_g353_19 24 7 5 4 sh353_19
    sh353_19_len sh353_19_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_19_pure

theorem tcert_th353_19 : TCert 591 (thetaZ g353_19) (ofNatList sh353_19) :=
  TCert.of_agreeTo_zN agree353_19

theorem qf_g353_20 (a b c d : ℤ) : qf g353_20.G a b c d = q353_20 a b c d := by
  simp [qf, q353_20, g353_20, Gmat353_20]

theorem hist353_20_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_20 17 7 6 5 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_20 :=
  hist353_20_of_chol fun a b c d ↦ by
    dsimp only [chol353_20, q353_20]
    ring

theorem agree353_20 : AgreeTo 591 (thetaZ g353_20) (zN sh353_20) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_20 q353_20 qf_g353_20 17 7 6 5 sh353_20
    sh353_20_len sh353_20_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_20_pure

theorem tcert_th353_20 : TCert 591 (thetaZ g353_20) (ofNatList sh353_20) :=
  TCert.of_agreeTo_zN agree353_20

theorem qf_g353_21 (a b c d : ℤ) : qf g353_21.G a b c d = q353_21 a b c d := by
  simp [qf, q353_21, g353_21, Gmat353_21]

theorem hist353_21_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_21 17 7 6 5 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_21 :=
  hist353_21_of_chol fun a b c d ↦ by
    dsimp only [chol353_21, q353_21]
    ring

theorem agree353_21 : AgreeTo 591 (thetaZ g353_21) (zN sh353_21) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_21 q353_21 qf_g353_21 17 7 6 5 sh353_21
    sh353_21_len sh353_21_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_21_pure

theorem tcert_th353_21 : TCert 591 (thetaZ g353_21) (ofNatList sh353_21) :=
  TCert.of_agreeTo_zN agree353_21

theorem qf_g353_22 (a b c d : ℤ) : qf g353_22.G a b c d = q353_22 a b c d := by
  simp [qf, q353_22, g353_22, Gmat353_22]

theorem hist353_22_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_22 12 7 7 6 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_22 :=
  hist353_22_of_chol fun a b c d ↦ by
    dsimp only [chol353_22, q353_22]
    ring

theorem agree353_22 : AgreeTo 591 (thetaZ g353_22) (zN sh353_22) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_22 q353_22 qf_g353_22 12 7 7 6 sh353_22
    sh353_22_len sh353_22_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_22_pure

theorem tcert_th353_22 : TCert 591 (thetaZ g353_22) (ofNatList sh353_22) :=
  TCert.of_agreeTo_zN agree353_22

theorem qf_g353_23 (a b c d : ℤ) : qf g353_23.G a b c d = q353_23 a b c d := by
  simp [qf, q353_23, g353_23, Gmat353_23]

theorem hist353_23_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_23 13 8 7 5 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_23 :=
  hist353_23_of_chol fun a b c d ↦ by
    dsimp only [chol353_23, q353_23]
    ring

theorem agree353_23 : AgreeTo 591 (thetaZ g353_23) (zN sh353_23) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_23 q353_23 qf_g353_23 13 8 7 5 sh353_23
    sh353_23_len sh353_23_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_23_pure

theorem tcert_th353_23 : TCert 591 (thetaZ g353_23) (ofNatList sh353_23) :=
  TCert.of_agreeTo_zN agree353_23

theorem qf_g353_24 (a b c d : ℤ) : qf g353_24.G a b c d = q353_24 a b c d := by
  simp [qf, q353_24, g353_24, Gmat353_24]

theorem hist353_24_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_24 12 10 7 4 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_24 :=
  hist353_24_of_chol fun a b c d ↦ by
    dsimp only [chol353_24, q353_24]
    ring

theorem agree353_24 : AgreeTo 591 (thetaZ g353_24) (zN sh353_24) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_24 q353_24 qf_g353_24 12 10 7 4 sh353_24
    sh353_24_len sh353_24_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_24_pure

theorem tcert_th353_24 : TCert 591 (thetaZ g353_24) (ofNatList sh353_24) :=
  TCert.of_agreeTo_zN agree353_24

theorem qf_g353_25 (a b c d : ℤ) : qf g353_25.G a b c d = q353_25 a b c d := by
  simp [qf, q353_25, g353_25, Gmat353_25]

theorem hist353_25_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 17) 591 q353_25 9 8 8 5 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 17) sh353_25 :=
  hist353_25_of_chol fun a b c d ↦ by
    dsimp only [chol353_25, q353_25]
    ring

theorem agree353_25 : AgreeTo 591 (thetaZ g353_25) (zN sh353_25) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_25 q353_25 qf_g353_25 9 8 8 5 sh353_25
    sh353_25_len sh353_25_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_25_pure

theorem tcert_th353_25 : TCert 591 (thetaZ g353_25) (ofNatList sh353_25) :=
  TCert.of_agreeTo_zN agree353_25

theorem qf_g353_26 (a b c d : ℤ) : qf g353_26.G a b c d = q353_26 a b c d := by
  simp [qf, q353_26, g353_26, Gmat353_26]

theorem hist353_26_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_26 10 9 8 6 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_26 :=
  hist353_26_of_chol fun a b c d ↦ by
    dsimp only [chol353_26, q353_26]
    ring

theorem agree353_26 : AgreeTo 591 (thetaZ g353_26) (zN sh353_26) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_26 q353_26 qf_g353_26 10 9 8 6 sh353_26
    sh353_26_len sh353_26_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_26_pure

theorem tcert_th353_26 : TCert 591 (thetaZ g353_26) (ofNatList sh353_26) :=
  TCert.of_agreeTo_zN agree353_26

theorem qf_g353_27 (a b c d : ℤ) : qf g353_27.G a b c d = q353_27 a b c d := by
  simp [qf, q353_27, g353_27, Gmat353_27]

theorem hist353_27_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_27 9 7 8 7 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_27 :=
  hist353_27_of_chol fun a b c d ↦ by
    dsimp only [chol353_27, q353_27]
    ring

theorem agree353_27 : AgreeTo 591 (thetaZ g353_27) (zN sh353_27) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_27 q353_27 qf_g353_27 9 7 8 7 sh353_27
    sh353_27_len sh353_27_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_27_pure

theorem tcert_th353_27 : TCert 591 (thetaZ g353_27) (ofNatList sh353_27) :=
  TCert.of_agreeTo_zN agree353_27

theorem qf_g353_28 (a b c d : ℤ) : qf g353_28.G a b c d = q353_28 a b c d := by
  simp [qf, q353_28, g353_28, Gmat353_28]

theorem hist353_28_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_28 10 10 8 4 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_28 :=
  hist353_28_of_chol fun a b c d ↦ by
    dsimp only [chol353_28, q353_28]
    ring

theorem agree353_28 : AgreeTo 591 (thetaZ g353_28) (zN sh353_28) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_28 q353_28 qf_g353_28 10 10 8 4 sh353_28
    sh353_28_len sh353_28_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_28_pure

theorem tcert_th353_28 : TCert 591 (thetaZ g353_28) (ofNatList sh353_28) :=
  TCert.of_agreeTo_zN agree353_28

theorem qf_g353_29 (a b c d : ℤ) : qf g353_29.G a b c d = q353_29 a b c d := by
  simp [qf, q353_29, g353_29, Gmat353_29]

theorem hist353_29_pure :
    TauTrack.HeegnerDenom.BoxSlicePure.boxPowP (2 ^ 18) 591 q353_29 10 10 6 6 =
      TauTrack.HeegnerDenom.BoxSlicePure.packP (2 ^ 18) sh353_29 :=
  hist353_29_of_chol fun a b c d ↦ by
    dsimp only [chol353_29, q353_29]
    ring

theorem agree353_29 : AgreeTo 591 (thetaZ g353_29) (zN sh353_29) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_29 q353_29 qf_g353_29 10 10 6 6 sh353_29
    sh353_29_len sh353_29_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_29_pure

theorem tcert_th353_29 : TCert 591 (thetaZ g353_29) (ofNatList sh353_29) :=
  TCert.of_agreeTo_zN agree353_29

theorem qf_g353_30 (a b c d : ℤ) : qf g353_30.G a b c d = q353_30 a b c d := by
  simp [qf, q353_30, g353_30, Gmat353_30]

theorem agree353_30 : AgreeTo 355 (thetaZ g353_30) (zN sh353_30) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_30 q353_30 qf_g353_30 10 9 6 2 sh353_30
    sh353_30_len sh353_30_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_30_pure

theorem tcert_th353_30 : TCert 355 (thetaZ g353_30) (ofNatList sh353_30) :=
  TCert.of_agreeTo_zN agree353_30

theorem qf_g353_31 (a b c d : ℤ) : qf g353_31.G a b c d = q353_31 a b c d := by
  simp [qf, q353_31, g353_31, Gmat353_31]

theorem agree353_31 : AgreeTo 355 (thetaZ g353_31) (zN sh353_31) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_31 q353_31 qf_g353_31 9 7 6 2 sh353_31
    sh353_31_len sh353_31_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_31_pure

theorem tcert_th353_31 : TCert 355 (thetaZ g353_31) (ofNatList sh353_31) :=
  TCert.of_agreeTo_zN agree353_31

theorem qf_g353_32 (a b c d : ℤ) : qf g353_32.G a b c d = q353_32 a b c d := by
  simp [qf, q353_32, g353_32, Gmat353_32]

theorem agree353_32 : AgreeTo 355 (thetaZ g353_32) (zN sh353_32) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_32 q353_32 qf_g353_32 9 8 6 2 sh353_32
    sh353_32_len sh353_32_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_32_pure

theorem tcert_th353_32 : TCert 355 (thetaZ g353_32) (ofNatList sh353_32) :=
  TCert.of_agreeTo_zN agree353_32

theorem qf_g353_33 (a b c d : ℤ) : qf g353_33.G a b c d = q353_33 a b c d := by
  simp [qf, q353_33, g353_33, Gmat353_33]

theorem agree353_33 : AgreeTo 355 (thetaZ g353_33) (zN sh353_33) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_33 q353_33 qf_g353_33 7 7 7 4 sh353_33
    sh353_33_len sh353_33_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_33_pure

theorem tcert_th353_33 : TCert 355 (thetaZ g353_33) (ofNatList sh353_33) :=
  TCert.of_agreeTo_zN agree353_33

theorem qf_g353_34 (a b c d : ℤ) : qf g353_34.G a b c d = q353_34 a b c d := by
  simp [qf, q353_34, g353_34, Gmat353_34]

theorem agree353_34 : AgreeTo 355 (thetaZ g353_34) (zN sh353_34) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_34 q353_34 qf_g353_34 8 7 6 4 sh353_34
    sh353_34_len sh353_34_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_34_pure

theorem tcert_th353_34 : TCert 355 (thetaZ g353_34) (ofNatList sh353_34) :=
  TCert.of_agreeTo_zN agree353_34

theorem qf_g353_35 (a b c d : ℤ) : qf g353_35.G a b c d = q353_35 a b c d := by
  simp [qf, q353_35, g353_35, Gmat353_35]

theorem agree353_35 : AgreeTo 355 (thetaZ g353_35) (zN sh353_35) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_35 q353_35 qf_g353_35 11 6 4 4 sh353_35
    sh353_35_len sh353_35_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_35_pure

theorem tcert_th353_35 : TCert 355 (thetaZ g353_35) (ofNatList sh353_35) :=
  TCert.of_agreeTo_zN agree353_35

theorem qf_g353_36 (a b c d : ℤ) : qf g353_36.G a b c d = q353_36 a b c d := by
  simp [qf, q353_36, g353_36, Gmat353_36]

theorem agree353_36 : AgreeTo 355 (thetaZ g353_36) (zN sh353_36) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_36 q353_36 qf_g353_36 8 6 5 5 sh353_36
    sh353_36_len sh353_36_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_36_pure

theorem tcert_th353_36 : TCert 355 (thetaZ g353_36) (ofNatList sh353_36) :=
  TCert.of_agreeTo_zN agree353_36

theorem qf_g353_37 (a b c d : ℤ) : qf g353_37.G a b c d = q353_37 a b c d := by
  simp [qf, q353_37, g353_37, Gmat353_37]

theorem agree353_37 : AgreeTo 355 (thetaZ g353_37) (zN sh353_37) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_37 q353_37 qf_g353_37 8 6 5 5 sh353_37
    sh353_37_len sh353_37_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_37_pure

theorem tcert_th353_37 : TCert 355 (thetaZ g353_37) (ofNatList sh353_37) :=
  TCert.of_agreeTo_zN agree353_37

theorem qf_g353_38 (a b c d : ℤ) : qf g353_38.G a b c d = q353_38 a b c d := by
  simp [qf, q353_38, g353_38, Gmat353_38]

theorem agree353_38 : AgreeTo 355 (thetaZ g353_38) (zN sh353_38) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_38 q353_38 qf_g353_38 6 7 6 5 sh353_38
    sh353_38_len sh353_38_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_38_pure

theorem tcert_th353_38 : TCert 355 (thetaZ g353_38) (ofNatList sh353_38) :=
  TCert.of_agreeTo_zN agree353_38

theorem qf_g353_39 (a b c d : ℤ) : qf g353_39.G a b c d = q353_39 a b c d := by
  simp [qf, q353_39, g353_39, Gmat353_39]

theorem agree353_39 : AgreeTo 355 (thetaZ g353_39) (zN sh353_39) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_39 q353_39 qf_g353_39 10 6 4 4 sh353_39
    sh353_39_len sh353_39_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_39_pure

theorem tcert_th353_39 : TCert 355 (thetaZ g353_39) (ofNatList sh353_39) :=
  TCert.of_agreeTo_zN agree353_39

theorem qf_g353_40 (a b c d : ℤ) : qf g353_40.G a b c d = q353_40 a b c d := by
  simp [qf, q353_40, g353_40, Gmat353_40]

theorem agree353_40 : AgreeTo 355 (thetaZ g353_40) (zN sh353_40) :=
  agree_thetaZ_of_boxPowP (by norm_num) g353_40 q353_40 qf_g353_40 8 8 4 4 sh353_40
    sh353_40_len sh353_40_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist353_40_pure

theorem tcert_th353_40 : TCert 355 (thetaZ g353_40) (ofNatList sh353_40) :=
  TCert.of_agreeTo_zN agree353_40

noncomputable section

def thFD_353_0 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_0 g353_0 dualU353_0 dualU353_0_det dualU353_0_isom

def thFD_353_1 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_1 g353_1 dualU353_1 dualU353_1_det dualU353_1_isom

def thFD_353_2 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_2 g353_2 dualU353_2 dualU353_2_det dualU353_2_isom

def thFD_353_3 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_3 g353_3 dualU353_3 dualU353_3_det dualU353_3_isom

def thFD_353_4 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_4 g353_4 dualU353_4 dualU353_4_det dualU353_4_isom

def thFD_353_5 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_5 g353_5 dualU353_5 dualU353_5_det dualU353_5_isom

def thFD_353_6 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_6 g353_6 dualU353_6 dualU353_6_det dualU353_6_isom

def thFD_353_7 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_7 g353_7 dualU353_7 dualU353_7_det dualU353_7_isom

def thFD_353_8 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_8 g353_8 dualU353_8 dualU353_8_det dualU353_8_isom

def thFD_353_9 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_9 g353_9 dualU353_9 dualU353_9_det dualU353_9_isom

def thFD_353_10 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_10 g353_10 dualU353_10 dualU353_10_det dualU353_10_isom

def thFD_353_11 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_11 g353_11 dualU353_11 dualU353_11_det dualU353_11_isom

def thFD_353_12 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_12 g353_12 dualU353_12 dualU353_12_det dualU353_12_isom

def thFD_353_13 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_13 g353_13 dualU353_13 dualU353_13_det dualU353_13_isom

def thFD_353_14 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_14 g353_14 dualU353_14 dualU353_14_det dualU353_14_isom

def thFD_353_15 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_15 g353_15 dualU353_15 dualU353_15_det dualU353_15_isom

def thFD_353_16 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_16 g353_16 dualU353_16 dualU353_16_det dualU353_16_isom

def thFD_353_17 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_17 g353_17 dualU353_17 dualU353_17_det dualU353_17_isom

def thFD_353_18 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_18 g353_18 dualU353_18 dualU353_18_det dualU353_18_isom

def thFD_353_19 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_19 g353_30 dualU353_19 dualU353_19_det dualU353_19_isom

def thFD_353_20 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_20 g353_31 dualU353_20 dualU353_20_det dualU353_20_isom

def thFD_353_21 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_21 g353_32 dualU353_21 dualU353_21_det dualU353_21_isom

def thFD_353_22 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_22 g353_33 dualU353_22 dualU353_22_det dualU353_22_isom

def thFD_353_23 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_23 g353_34 dualU353_23 dualU353_23_det dualU353_23_isom

def thFD_353_24 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_24 g353_35 dualU353_24 dualU353_24_det dualU353_24_isom

def thFD_353_25 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_25 g353_36 dualU353_25 dualU353_25_det dualU353_25_isom

def thFD_353_26 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_26 g353_37 dualU353_26 dualU353_26_det dualU353_26_isom

def thFD_353_27 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_27 g353_38 dualU353_27 dualU353_27_det dualU353_27_isom

def thFD_353_28 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_28 g353_39 dualU353_28 dualU353_28_det dualU353_28_isom

def thFD_353_29 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_29 g353_40 dualU353_29 dualU353_29_det dualU353_29_isom

def thFD_353_30 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_30 g353_19 dualU353_30 dualU353_30_det dualU353_30_isom

def thFD_353_31 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_31 g353_20 dualU353_31 dualU353_31_det dualU353_31_isom

def thFD_353_32 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_32 g353_21 dualU353_32 dualU353_32_det dualU353_32_isom

def thFD_353_33 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_33 g353_22 dualU353_33 dualU353_33_det dualU353_33_isom

def thFD_353_34 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_34 g353_23 dualU353_34 dualU353_34_det dualU353_34_isom

def thFD_353_35 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_35 g353_24 dualU353_35 dualU353_35_det dualU353_35_isom

def thFD_353_36 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_36 g353_25 dualU353_36 dualU353_36_det dualU353_36_isom

def thFD_353_37 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_37 g353_26 dualU353_37 dualU353_37_det dualU353_37_isom

def thFD_353_38 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_38 g353_27 dualU353_38 dualU353_38_det dualU353_38_isom

def thFD_353_39 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_39 g353_28 dualU353_39 dualU353_39_det dualU353_39_isom

def thFD_353_40 : FrickeDualMF 353 2 :=
  FrickeDualMF.ofThetaIsom g353_40 g353_29 dualU353_40 dualU353_40_det dualU353_40_isom

end

end TauTrack.Level353
