/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.Lattices113
public import TauTrack.HeegnerDenom.BoxSliceBridge
public import TauTrack.Level113.Theta113_Facts_Raw

/-!
# Assembled level-113 theta series up to `q^361` (newform lattices) and `q^190` (all lattices)
-/

@[expose] public section

namespace TauTrack.Level113

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.HeegnerDenom.BoxSliceBridge

theorem qf_g113_0 (a b c d : ℤ) : qf g113_0.G a b c d = q113_0 a b c d := by
  simp [qf, q113_0, g113_0]

/-- **`θ_0` up to `q^361`.** -/
theorem agree113_0 : AgreeTo 361 (thetaZ g113_0) (zN sh113_0) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_0 q113_0 qf_g113_0 15 15 5 5 sh113_0
    sh113_0_len sh113_0_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_0_pure

theorem qf_g113_1 (a b c d : ℤ) : qf g113_1.G a b c d = q113_1 a b c d := by
  simp [qf, q113_1, g113_1]

/-- **`θ_1` up to `q^361`.** -/
theorem agree113_1 : AgreeTo 361 (thetaZ g113_1) (zN sh113_1) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_1 q113_1 qf_g113_1 19 11 6 3 sh113_1
    sh113_1_len sh113_1_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_1_pure

theorem qf_g113_2 (a b c d : ℤ) : qf g113_2.G a b c d = q113_2 a b c d := by
  simp [qf, q113_2, g113_2]

/-- **`θ_2` up to `q^361`.** -/
theorem agree113_2 : AgreeTo 361 (thetaZ g113_2) (zN sh113_2) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_2 q113_2 qf_g113_2 13 8 7 5 sh113_2
    sh113_2_len sh113_2_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_2_pure

theorem qf_g113_3 (a b c d : ℤ) : qf g113_3.G a b c d = q113_3 a b c d := by
  simp [qf, q113_3, g113_3]

/-- **`θ_3` up to `q^361`.** -/
theorem agree113_3 : AgreeTo 361 (thetaZ g113_3) (zN sh113_3) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_3 q113_3 qf_g113_3 13 8 7 5 sh113_3
    sh113_3_len sh113_3_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_3_pure

theorem qf_g113_4 (a b c d : ℤ) : qf g113_4.G a b c d = q113_4 a b c d := by
  simp [qf, q113_4, g113_4]

/-- **`θ_4` up to `q^361`.** -/
theorem agree113_4 : AgreeTo 361 (thetaZ g113_4) (zN sh113_4) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_4 q113_4 qf_g113_4 12 10 7 6 sh113_4
    sh113_4_len sh113_4_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_4_pure

theorem qf_g113_5 (a b c d : ℤ) : qf g113_5.G a b c d = q113_5 a b c d := by
  simp [qf, q113_5, g113_5]

/-- **`θ_5` up to `q^361`.** -/
theorem agree113_5 : AgreeTo 361 (thetaZ g113_5) (zN sh113_5) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_5 q113_5 qf_g113_5 10 9 7 7 sh113_5
    sh113_5_len sh113_5_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_5_pure

theorem qf_g113_6 (a b c d : ℤ) : qf g113_6.G a b c d = q113_6 a b c d := by
  simp [qf, q113_6, g113_6]

/-- **`θ_6` up to `q^361`.** -/
theorem agree113_6 : AgreeTo 361 (thetaZ g113_6) (zN sh113_6) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_6 q113_6 qf_g113_6 10 9 7 7 sh113_6
    sh113_6_len sh113_6_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_6_pure

theorem qf_g113_7 (a b c d : ℤ) : qf g113_7.G a b c d = q113_7 a b c d := by
  simp [qf, q113_7, g113_7]

/-- **`θ_7` up to `q^361`.** -/
theorem agree113_7 : AgreeTo 361 (thetaZ g113_7) (zN sh113_7) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_7 q113_7 qf_g113_7 9 9 8 8 sh113_7
    sh113_7_len sh113_7_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_7_pure

theorem qf_g113_8 (a b c d : ℤ) : qf g113_8.G a b c d = q113_8 a b c d := by
  simp [qf, q113_8, g113_8]

/-- **`θ_8` up to `q^361`.** -/
theorem agree113_8 : AgreeTo 361 (thetaZ g113_8) (zN sh113_8) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_8 q113_8 qf_g113_8 11 8 7 6 sh113_8
    sh113_8_len sh113_8_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_8_pure

theorem qf_g113_9 (a b c d : ℤ) : qf g113_9.G a b c d = q113_9 a b c d := by
  simp [qf, q113_9, g113_9]

/-- **`θ_9` up to `q^361`.** -/
theorem agree113_9 : AgreeTo 361 (thetaZ g113_9) (zN sh113_9) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_9 q113_9 qf_g113_9 11 8 7 6 sh113_9
    sh113_9_len sh113_9_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_9_pure

theorem qf_g113_10 (a b c d : ℤ) : qf g113_10.G a b c d = q113_10 a b c d := by
  simp [qf, q113_10, g113_10]

/-- **`θ_10` up to `q^190`.** -/
theorem agree113_10 : AgreeTo 190 (thetaZ g113_10) (zN sh113_10) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_10 q113_10 qf_g113_10 14 5 4 4 sh113_10
    sh113_10_len sh113_10_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_10_pure

theorem qf_g113_11 (a b c d : ℤ) : qf g113_11.G a b c d = q113_11 a b c d := by
  simp [qf, q113_11, g113_11]

/-- **`θ_11` up to `q^190`.** -/
theorem agree113_11 : AgreeTo 190 (thetaZ g113_11) (zN sh113_11) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_11 q113_11 qf_g113_11 10 6 5 4 sh113_11
    sh113_11_len sh113_11_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_11_pure

theorem qf_g113_12 (a b c d : ℤ) : qf g113_12.G a b c d = q113_12 a b c d := by
  simp [qf, q113_12, g113_12]

/-- **`θ_12` up to `q^190`.** -/
theorem agree113_12 : AgreeTo 190 (thetaZ g113_12) (zN sh113_12) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_12 q113_12 qf_g113_12 7 6 6 4 sh113_12
    sh113_12_len sh113_12_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_12_pure

theorem qf_g113_13 (a b c d : ℤ) : qf g113_13.G a b c d = q113_13 a b c d := by
  simp [qf, q113_13, g113_13]

/-- **`θ_13` up to `q^190`.** -/
theorem agree113_13 : AgreeTo 190 (thetaZ g113_13) (zN sh113_13) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_13 q113_13 qf_g113_13 8 8 7 2 sh113_13
    sh113_13_len sh113_13_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_13_pure

theorem qf_g113_14 (a b c d : ℤ) : qf g113_14.G a b c d = q113_14 a b c d := by
  simp [qf, q113_14, g113_14]

/-- **`θ_14` up to `q^190`.** -/
theorem agree113_14 : AgreeTo 190 (thetaZ g113_14) (zN sh113_14) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_14 q113_14 qf_g113_14 8 7 6 3 sh113_14
    sh113_14_len sh113_14_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_14_pure

theorem qf_g113_15 (a b c d : ℤ) : qf g113_15.G a b c d = q113_15 a b c d := by
  simp [qf, q113_15, g113_15]

/-- **`θ_15` up to `q^190`.** -/
theorem agree113_15 : AgreeTo 190 (thetaZ g113_15) (zN sh113_15) :=
  agree_thetaZ_of_boxPowP (by norm_num) g113_15 q113_15 qf_g113_15 8 5 5 5 sh113_15
    sh113_15_len sh113_15_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist113_15_pure

theorem agree113_sturm : ∀ k < 16, AgreeTo 190 (thetaZ (lat113 k)) (zN (sh113 k)) := by
  intro k hk n hn
  interval_cases k
  · exact agree113_0 n (by omega)
  · exact agree113_1 n (by omega)
  · exact agree113_2 n (by omega)
  · exact agree113_3 n (by omega)
  · exact agree113_4 n (by omega)
  · exact agree113_5 n (by omega)
  · exact agree113_6 n (by omega)
  · exact agree113_7 n (by omega)
  · exact agree113_8 n (by omega)
  · exact agree113_9 n (by omega)
  · exact agree113_10 n hn
  · exact agree113_11 n hn
  · exact agree113_12 n hn
  · exact agree113_13 n hn
  · exact agree113_14 n hn
  · exact agree113_15 n hn

end TauTrack.Level113
