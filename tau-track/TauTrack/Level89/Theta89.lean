/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.Lattices89
public import TauTrack.HeegnerDenom.BoxSliceBridge
public import TauTrack.Level89.Theta89_Facts_Raw

/-!
# Assembled level-89 theta series up to `q^225` (newform lattices) and `q^150` (all lattices)
-/

@[expose] public section

namespace TauTrack.Level89

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.HeegnerDenom.BoxSliceBridge

theorem qf_g89_0 (a b c d : ℤ) : qf g89_0.G a b c d = q89_0 a b c d := by
  simp [qf, q89_0, g89_0]

/-- **`θ_0` up to `q^225`.** -/
theorem agree89_0 : AgreeTo 225 (thetaZ g89_0) (zN sh89_0) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_0 q89_0 qf_g89_0 12 12 4 4 sh89_0
    sh89_0_len sh89_0_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_0_pure

theorem qf_g89_1 (a b c d : ℤ) : qf g89_1.G a b c d = q89_1 a b c d := by
  simp [qf, q89_1, g89_1]

/-- **`θ_1` up to `q^225`.** -/
theorem agree89_1 : AgreeTo 225 (thetaZ g89_1) (zN sh89_1) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_1 q89_1 qf_g89_1 15 8 5 3 sh89_1
    sh89_1_len sh89_1_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_1_pure

theorem qf_g89_2 (a b c d : ℤ) : qf g89_2.G a b c d = q89_2 a b c d := by
  simp [qf, q89_2, g89_2]

/-- **`θ_2` up to `q^225`.** -/
theorem agree89_2 : AgreeTo 225 (thetaZ g89_2) (zN sh89_2) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_2 q89_2 qf_g89_2 11 7 6 4 sh89_2
    sh89_2_len sh89_2_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_2_pure

theorem qf_g89_3 (a b c d : ℤ) : qf g89_3.G a b c d = q89_3 a b c d := by
  simp [qf, q89_3, g89_3]

/-- **`θ_3` up to `q^225`.** -/
theorem agree89_3 : AgreeTo 225 (thetaZ g89_3) (zN sh89_3) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_3 q89_3 qf_g89_3 11 7 6 4 sh89_3
    sh89_3_len sh89_3_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_3_pure

theorem qf_g89_4 (a b c d : ℤ) : qf g89_4.G a b c d = q89_4 a b c d := by
  simp [qf, q89_4, g89_4]

/-- **`θ_4` up to `q^225`.** -/
theorem agree89_4 : AgreeTo 225 (thetaZ g89_4) (zN sh89_4) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_4 q89_4 qf_g89_4 7 7 6 6 sh89_4
    sh89_4_len sh89_4_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_4_pure

theorem qf_g89_5 (a b c d : ℤ) : qf g89_5.G a b c d = q89_5 a b c d := by
  simp [qf, q89_5, g89_5]

/-- **`θ_5` up to `q^225`.** -/
theorem agree89_5 : AgreeTo 225 (thetaZ g89_5) (zN sh89_5) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_5 q89_5 qf_g89_5 8 8 5 5 sh89_5
    sh89_5_len sh89_5_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_5_pure

theorem qf_g89_6 (a b c d : ℤ) : qf g89_6.G a b c d = q89_6 a b c d := by
  simp [qf, q89_6, g89_6]

/-- **`θ_6` up to `q^225`.** -/
theorem agree89_6 : AgreeTo 225 (thetaZ g89_6) (zN sh89_6) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_6 q89_6 qf_g89_6 7 7 7 7 sh89_6
    sh89_6_len sh89_6_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_6_pure

theorem qf_g89_7 (a b c d : ℤ) : qf g89_7.G a b c d = q89_7 a b c d := by
  simp [qf, q89_7, g89_7]

/-- **`θ_7` up to `q^225`.** -/
theorem agree89_7 : AgreeTo 225 (thetaZ g89_7) (zN sh89_7) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_7 q89_7 qf_g89_7 10 7 7 5 sh89_7
    sh89_7_len sh89_7_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_7_pure

theorem qf_g89_8 (a b c d : ℤ) : qf g89_8.G a b c d = q89_8 a b c d := by
  simp [qf, q89_8, g89_8]

/-- **`θ_8` up to `q^150`.** -/
theorem agree89_8 : AgreeTo 150 (thetaZ g89_8) (zN sh89_8) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_8 q89_8 qf_g89_8 12 5 4 3 sh89_8
    sh89_8_len sh89_8_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_8_pure

theorem qf_g89_9 (a b c d : ℤ) : qf g89_9.G a b c d = q89_9 a b c d := by
  simp [qf, q89_9, g89_9]

/-- **`θ_9` up to `q^150`.** -/
theorem agree89_9 : AgreeTo 150 (thetaZ g89_9) (zN sh89_9) :=
  agree_thetaZ_of_boxPowP (by norm_num) g89_9 q89_9 qf_g89_9 8 7 6 2 sh89_9
    sh89_9_len sh89_9_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist89_9_pure

theorem agree89_sturm : ∀ k < 10, AgreeTo 150 (thetaZ (lat89 k)) (zN (sh89 k)) := by
  intro k hk n hn
  interval_cases k
  · exact agree89_0 n (by omega)
  · exact agree89_1 n (by omega)
  · exact agree89_2 n (by omega)
  · exact agree89_3 n (by omega)
  · exact agree89_4 n (by omega)
  · exact agree89_5 n (by omega)
  · exact agree89_6 n (by omega)
  · exact agree89_7 n (by omega)
  · exact agree89_8 n hn
  · exact agree89_9 n hn

end TauTrack.Level89
