/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level67.Lattices67
public import TauTrack.HeegnerDenom.BoxSliceBridge
public import TauTrack.Level67.Theta67_Facts_Raw

/-!
# Assembled level-67 theta series and newform coefficients up to `q^328`
-/

@[expose] public section

namespace TauTrack.Level67

open TauTrack.Siegel.LatticeCholesky TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.HeegnerDenom.BoxSliceBridge

theorem qf_g67_0 (a b c d : ℤ) : qf g67_0.G a b c d = q67_0 a b c d := by
  simp [qf, q67_0, g67_0]

/-- **`θ_0` up to `q^328`.** -/
theorem agree67_0 : AgreeTo 328 (thetaZ g67_0) (zN sh67_0) :=
  agree_thetaZ_of_boxPowP (by norm_num) g67_0 q67_0 qf_g67_0 9 9 8 8 sh67_0
    sh67_0_len sh67_0_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist67_0_pure

theorem qf_g67_1 (a b c d : ℤ) : qf g67_1.G a b c d = q67_1 a b c d := by
  simp [qf, q67_1, g67_1]

/-- **`θ_1` up to `q^328`.** -/
theorem agree67_1 : AgreeTo 328 (thetaZ g67_1) (zN sh67_1) :=
  agree_thetaZ_of_boxPowP (by norm_num) g67_1 q67_1 qf_g67_1 10 10 7 7 sh67_1
    sh67_1_len sh67_1_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist67_1_pure

theorem qf_g67_2 (a b c d : ℤ) : qf g67_2.G a b c d = q67_2 a b c d := by
  simp [qf, q67_2, g67_2]

/-- **`θ_2` up to `q^328`.** -/
theorem agree67_2 : AgreeTo 328 (thetaZ g67_2) (zN sh67_2) :=
  agree_thetaZ_of_boxPowP (by norm_num) g67_2 q67_2 qf_g67_2 11 10 9 6 sh67_2
    sh67_2_len sh67_2_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist67_2_pure

theorem qf_g67_3 (a b c d : ℤ) : qf g67_3.G a b c d = q67_3 a b c d := by
  simp [qf, q67_3, g67_3]

/-- **`θ_3` up to `q^328`.** -/
theorem agree67_3 : AgreeTo 328 (thetaZ g67_3) (zN sh67_3) :=
  agree_thetaZ_of_boxPowP (by norm_num) g67_3 q67_3 qf_g67_3 13 13 6 6 sh67_3
    sh67_3_len sh67_3_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist67_3_pure

theorem qf_g67_4 (a b c d : ℤ) : qf g67_4.G a b c d = q67_4 a b c d := by
  simp [qf, q67_4, g67_4]

/-- **`θ_4` up to `q^328`.** -/
theorem agree67_4 : AgreeTo 328 (thetaZ g67_4) (zN sh67_4) :=
  agree_thetaZ_of_boxPowP (by norm_num) g67_4 q67_4 qf_g67_4 13 10 10 4 sh67_4
    sh67_4_len sh67_4_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist67_4_pure

theorem qf_g67_5 (a b c d : ℤ) : qf g67_5.G a b c d = q67_5 a b c d := by
  simp [qf, q67_5, g67_5]

/-- **`θ_5` up to `q^328`.** -/
theorem agree67_5 : AgreeTo 328 (thetaZ g67_5) (zN sh67_5) :=
  agree_thetaZ_of_boxPowP (by norm_num) g67_5 q67_5 qf_g67_5 18 18 4 4 sh67_5
    sh67_5_len sh67_5_lt (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist67_5_pure

theorem agree67_all : ∀ k < 6, AgreeTo 328 (thetaZ (lat67 k)) (zN (sh67 k)) := by
  intro k hk
  interval_cases k
  · exact agree67_0
  · exact agree67_1
  · exact agree67_2
  · exact agree67_3
  · exact agree67_4
  · exact agree67_5

end TauTrack.Level67
