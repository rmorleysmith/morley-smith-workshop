/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level109.Lattices109
public import TauTrack.HeegnerDenom.BoxSliceBridge
public import TauTrack.Level109.Theta109_Facts_Raw

/-!
# Assembled level-109 theta series and newform coefficients up to `q^348`
-/

@[expose] public section

namespace TauTrack.Level109

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.HeegnerDenom.BoxSliceBridge

theorem qf_g109_0 (a b c d : ℤ) : qf g109_0.G a b c d = q109_0 a b c d := by
  simp [qf, q109_0, g109_0]

/-- **`θ_0` up to `q^348`.** -/
theorem agree109_0 : AgreeTo 348 (thetaZ g109_0) (zN sh109_0) :=
  agree_thetaZ_of_boxPowP (by norm_num) g109_0 q109_0 qf_g109_0 9 8 7 7 sh109_0
    sh109_0_len sh109_0_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist109_0_pure

theorem qf_g109_1 (a b c d : ℤ) : qf g109_1.G a b c d = q109_1 a b c d := by
  simp [qf, q109_1, g109_1]

/-- **`θ_1` up to `q^348`.** -/
theorem agree109_1 : AgreeTo 348 (thetaZ g109_1) (zN sh109_1) :=
  agree_thetaZ_of_boxPowP (by norm_num) g109_1 q109_1 qf_g109_1 8 9 9 7 sh109_1
    sh109_1_len sh109_1_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist109_1_pure

theorem qf_g109_2 (a b c d : ℤ) : qf g109_2.G a b c d = q109_2 a b c d := by
  simp [qf, q109_2, g109_2]

/-- **`θ_2` up to `q^348`.** -/
theorem agree109_2 : AgreeTo 348 (thetaZ g109_2) (zN sh109_2) :=
  agree_thetaZ_of_boxPowP (by norm_num) g109_2 q109_2 qf_g109_2 10 10 7 7 sh109_2
    sh109_2_len sh109_2_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist109_2_pure

theorem qf_g109_3 (a b c d : ℤ) : qf g109_3.G a b c d = q109_3 a b c d := by
  simp [qf, q109_3, g109_3]

/-- **`θ_3` up to `q^348`.** -/
theorem agree109_3 : AgreeTo 348 (thetaZ g109_3) (zN sh109_3) :=
  agree_thetaZ_of_boxPowP (by norm_num) g109_3 q109_3 qf_g109_3 11 8 7 6 sh109_3
    sh109_3_len sh109_3_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist109_3_pure

theorem qf_g109_4 (a b c d : ℤ) : qf g109_4.G a b c d = q109_4 a b c d := by
  simp [qf, q109_4, g109_4]

/-- **`θ_4` up to `q^348`.** -/
theorem agree109_4 : AgreeTo 348 (thetaZ g109_4) (zN sh109_4) :=
  agree_thetaZ_of_boxPowP (by norm_num) g109_4 q109_4 qf_g109_4 11 9 8 5 sh109_4
    sh109_4_len sh109_4_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist109_4_pure

theorem qf_g109_5 (a b c d : ℤ) : qf g109_5.G a b c d = q109_5 a b c d := by
  simp [qf, q109_5, g109_5]

/-- **`θ_5` up to `q^348`.** -/
theorem agree109_5 : AgreeTo 348 (thetaZ g109_5) (zN sh109_5) :=
  agree_thetaZ_of_boxPowP (by norm_num) g109_5 q109_5 qf_g109_5 11 10 7 6 sh109_5
    sh109_5_len sh109_5_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist109_5_pure

theorem qf_g109_6 (a b c d : ℤ) : qf g109_6.G a b c d = q109_6 a b c d := by
  simp [qf, q109_6, g109_6]

/-- **`θ_6` up to `q^348`.** -/
theorem agree109_6 : AgreeTo 348 (thetaZ g109_6) (zN sh109_6) :=
  agree_thetaZ_of_boxPowP (by norm_num) g109_6 q109_6 qf_g109_6 11 12 10 3 sh109_6
    sh109_6_len sh109_6_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist109_6_pure

theorem qf_g109_7 (a b c d : ℤ) : qf g109_7.G a b c d = q109_7 a b c d := by
  simp [qf, q109_7, g109_7]

/-- **`θ_7` up to `q^348`.** -/
theorem agree109_7 : AgreeTo 348 (thetaZ g109_7) (zN sh109_7) :=
  agree_thetaZ_of_boxPowP (by norm_num) g109_7 q109_7 qf_g109_7 13 9 7 5 sh109_7
    sh109_7_len sh109_7_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist109_7_pure

theorem qf_g109_8 (a b c d : ℤ) : qf g109_8.G a b c d = q109_8 a b c d := by
  simp [qf, q109_8, g109_8]

/-- **`θ_8` up to `q^348`.** -/
theorem agree109_8 : AgreeTo 348 (thetaZ g109_8) (zN sh109_8) :=
  agree_thetaZ_of_boxPowP (by norm_num) g109_8 q109_8 qf_g109_8 18 13 5 3 sh109_8
    sh109_8_len sh109_8_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist109_8_pure

theorem agree109_all : ∀ k < 9, AgreeTo 348 (thetaZ (lat109 k)) (zN (sh109 k)) := by
  intro k hk
  interval_cases k
  · exact agree109_0
  · exact agree109_1
  · exact agree109_2
  · exact agree109_3
  · exact agree109_4
  · exact agree109_5
  · exact agree109_6
  · exact agree109_7
  · exact agree109_8

end TauTrack.Level109
