/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.Lattices139
import TauTrack.HeegnerDenom.BoxSliceBridge
import TauTrack.Level139.Theta139_Facts_Raw

/-!
# Assembled level-139 theta series up to `q^529` (newform lattices) and `q^281` (all lattices)
-/

namespace TauTrack.Level139

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.HeegnerDenom.BoxSliceBridge

theorem qf_g139_0 (a b c d : ℤ) : qf g139_0.G a b c d = q139_0 a b c d := by
  simp [qf, q139_0, g139_0]

/-- **`θ_0` up to `q^529`.** -/
theorem agree139_0 : AgreeTo 529 (thetaZ g139_0) (zN sh139_0) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_0 q139_0 qf_g139_0 23 9 6 5 sh139_0
    sh139_0_len sh139_0_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_0_pure

theorem qf_g139_1 (a b c d : ℤ) : qf g139_1.G a b c d = q139_1 a b c d := by
  simp [qf, q139_1, g139_1]

/-- **`θ_1` up to `q^529`.** -/
theorem agree139_1 : AgreeTo 529 (thetaZ g139_1) (zN sh139_1) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_1 q139_1 qf_g139_1 12 11 8 7 sh139_1
    sh139_1_len sh139_1_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_1_pure

theorem qf_g139_2 (a b c d : ℤ) : qf g139_2.G a b c d = q139_2 a b c d := by
  simp [qf, q139_2, g139_2]

/-- **`θ_2` up to `q^529`.** -/
theorem agree139_2 : AgreeTo 529 (thetaZ g139_2) (zN sh139_2) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_2 q139_2 qf_g139_2 16 13 9 3 sh139_2
    sh139_2_len sh139_2_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_2_pure

theorem qf_g139_3 (a b c d : ℤ) : qf g139_3.G a b c d = q139_3 a b c d := by
  simp [qf, q139_3, g139_3]

/-- **`θ_3` up to `q^529`.** -/
theorem agree139_3 : AgreeTo 529 (thetaZ g139_3) (zN sh139_3) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_3 q139_3 qf_g139_3 11 10 9 8 sh139_3
    sh139_3_len sh139_3_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_3_pure

theorem qf_g139_4 (a b c d : ℤ) : qf g139_4.G a b c d = q139_4 a b c d := by
  simp [qf, q139_4, g139_4]

/-- **`θ_4` up to `q^529`.** -/
theorem agree139_4 : AgreeTo 529 (thetaZ g139_4) (zN sh139_4) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_4 q139_4 qf_g139_4 11 11 8 7 sh139_4
    sh139_4_len sh139_4_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_4_pure

theorem qf_g139_5 (a b c d : ℤ) : qf g139_5.G a b c d = q139_5 a b c d := by
  simp [qf, q139_5, g139_5]

/-- **`θ_5` up to `q^529`.** -/
theorem agree139_5 : AgreeTo 529 (thetaZ g139_5) (zN sh139_5) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_5 q139_5 qf_g139_5 14 10 9 6 sh139_5
    sh139_5_len sh139_5_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_5_pure

theorem qf_g139_6 (a b c d : ℤ) : qf g139_6.G a b c d = q139_6 a b c d := by
  simp [qf, q139_6, g139_6]

/-- **`θ_6` up to `q^281`.** -/
theorem agree139_6 : AgreeTo 281 (thetaZ g139_6) (zN sh139_6) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_6 q139_6 qf_g139_6 16 16 2 2 sh139_6
    sh139_6_len sh139_6_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_6_pure

theorem qf_g139_7 (a b c d : ℤ) : qf g139_7.G a b c d = q139_7 a b c d := by
  simp [qf, q139_7, g139_7]

/-- **`θ_7` up to `q^281`.** -/
theorem agree139_7 : AgreeTo 281 (thetaZ g139_7) (zN sh139_7) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_7 q139_7 qf_g139_7 12 12 4 4 sh139_7
    sh139_7_len sh139_7_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_7_pure

theorem qf_g139_8 (a b c d : ℤ) : qf g139_8.G a b c d = q139_8 a b c d := by
  simp [qf, q139_8, g139_8]

/-- **`θ_8` up to `q^281`.** -/
theorem agree139_8 : AgreeTo 281 (thetaZ g139_8) (zN sh139_8) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_8 q139_8 qf_g139_8 8 8 5 5 sh139_8
    sh139_8_len sh139_8_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_8_pure

theorem qf_g139_9 (a b c d : ℤ) : qf g139_9.G a b c d = q139_9 a b c d := by
  simp [qf, q139_9, g139_9]

/-- **`θ_9` up to `q^281`.** -/
theorem agree139_9 : AgreeTo 281 (thetaZ g139_9) (zN sh139_9) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_9 q139_9 qf_g139_9 9 9 4 4 sh139_9
    sh139_9_len sh139_9_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_9_pure

theorem qf_g139_10 (a b c d : ℤ) : qf g139_10.G a b c d = q139_10 a b c d := by
  simp [qf, q139_10, g139_10]

/-- **`θ_10` up to `q^281`.** -/
theorem agree139_10 : AgreeTo 281 (thetaZ g139_10) (zN sh139_10) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_10 q139_10 qf_g139_10 17 5 5 4 sh139_10
    sh139_10_len sh139_10_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_10_pure

theorem qf_g139_11 (a b c d : ℤ) : qf g139_11.G a b c d = q139_11 a b c d := by
  simp [qf, q139_11, g139_11]

/-- **`θ_11` up to `q^281`.** -/
theorem agree139_11 : AgreeTo 281 (thetaZ g139_11) (zN sh139_11) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_11 q139_11 qf_g139_11 12 6 5 4 sh139_11
    sh139_11_len sh139_11_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_11_pure

theorem qf_g139_12 (a b c d : ℤ) : qf g139_12.G a b c d = q139_12 a b c d := by
  simp [qf, q139_12, g139_12]

/-- **`θ_12` up to `q^281`.** -/
theorem agree139_12 : AgreeTo 281 (thetaZ g139_12) (zN sh139_12) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_12 q139_12 qf_g139_12 10 9 9 2 sh139_12
    sh139_12_len sh139_12_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_12_pure

theorem qf_g139_13 (a b c d : ℤ) : qf g139_13.G a b c d = q139_13 a b c d := by
  simp [qf, q139_13, g139_13]

/-- **`θ_13` up to `q^281`.** -/
theorem agree139_13 : AgreeTo 281 (thetaZ g139_13) (zN sh139_13) :=
  agree_thetaZ_of_boxPowP (by norm_num) g139_13 q139_13 qf_g139_13 9 8 6 4 sh139_13
    sh139_13_len sh139_13_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist139_13_pure

theorem agree139_sturm : ∀ k < 14, AgreeTo 281 (thetaZ (lat139 k)) (zN (sh139 k)) := by
  intro k hk n hn
  interval_cases k
  · exact agree139_0 n (by omega)
  · exact agree139_1 n (by omega)
  · exact agree139_2 n (by omega)
  · exact agree139_3 n (by omega)
  · exact agree139_4 n (by omega)
  · exact agree139_5 n (by omega)
  · exact agree139_6 n hn
  · exact agree139_7 n hn
  · exact agree139_8 n hn
  · exact agree139_9 n hn
  · exact agree139_10 n hn
  · exact agree139_11 n hn
  · exact agree139_12 n hn
  · exact agree139_13 n hn

end TauTrack.Level139
