/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233_8_Def_Raw
import TauTrack.Level233.Theta233_8_Part0_Raw
import TauTrack.Level233.Theta233_8_Part1_Raw
import TauTrack.Level233.Theta233_8_Part2_Raw
import TauTrack.Level233.Theta233_8_Part3_Raw
import TauTrack.Level233.Theta233_8_Part4_Raw
import TauTrack.Level233.Theta233_8_Part5_Raw
import TauTrack.Level233.Theta233_8_Part6_Raw
import TauTrack.Level233.Theta233_8_Part7_Raw
import TauTrack.Level233.Theta233_8_Part8_Raw
import TauTrack.Level233.Theta233_8_Part9_Raw
import TauTrack.Level233.Theta233_8_Part10_Raw
import TauTrack.Level233.Theta233_8_Part11_Raw

/-!
# Assembled zero-import histogram `hist233_8_of_chol` for level-233 lattice `g233_8` up to `q^1521`
-/

namespace TauTrack.Level233

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist233_8_of_chol
    (hchol : ∀ a b c d : Int,
      chol233_8.D * q233_8 a b c d =
        chol233_8.w0 * (a * a) +
        chol233_8.w1 * ((chol233_8.v10 * a + chol233_8.v11 * b) * (chol233_8.v10 * a + chol233_8.v11 * b)) +
        chol233_8.w2 * ((chol233_8.v20 * a + chol233_8.v21 * b + chol233_8.v22 * c) * (chol233_8.v20 * a + chol233_8.v21 * b + chol233_8.v22 * c)) +
        chol233_8.w3 * ((chol233_8.v30 * a + chol233_8.v31 * b + chol233_8.v32 * c + chol233_8.v33 * d) *
                 (chol233_8.v30 * a + chol233_8.v31 * b + chol233_8.v32 * c + chol233_8.v33 * d))) :
    boxPowP (2 ^ 21) 1521 q233_8 23 15 15 8 = packP (2 ^ 21) sh233_8 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 23 1 sl233_8_0 (by decide +kernel) fastHist233_8_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 24 1 sl233_8_1 (by decide +kernel) fastHist233_8_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 25 1 sl233_8_2 (by decide +kernel) fastHist233_8_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 26 1 sl233_8_3 (by decide +kernel) fastHist233_8_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 27 1 sl233_8_4 (by decide +kernel) fastHist233_8_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 28 1 sl233_8_5 (by decide +kernel) fastHist233_8_5
  have h6 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 29 1 sl233_8_6 (by decide +kernel) fastHist233_8_6
  have h7 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 30 2 sl233_8_7 (by decide +kernel) fastHist233_8_7
  have h8 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 32 2 sl233_8_8 (by decide +kernel) fastHist233_8_8
  have h9 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 34 2 sl233_8_9 (by decide +kernel) fastHist233_8_9
  have h10 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 36 3 sl233_8_10 (by decide +kernel) fastHist233_8_10
  have h11 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_8 chol233_8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 23 15 15 8 39 8 sl233_8_11 (by decide +kernel) fastHist233_8_11
  have s11 := boxPowSlicesP_singleton_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (36 + 3) 39 8 sl233_8_11 rfl h11
  have s10 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (34 + 2) 36 3 [8] sl233_8_10 _ rfl h10 s11 (by decide +kernel)
  have s9 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (32 + 2) 34 2 [3, 8] sl233_8_9 _ rfl h9 s10 (by decide +kernel)
  have s8 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (30 + 2) 32 2 [2, 3, 8] sl233_8_8 _ rfl h8 s9 (by decide +kernel)
  have s7 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (29 + 1) 30 2 [2, 2, 3, 8] sl233_8_7 _ rfl h7 s8 (by decide +kernel)
  have s6 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (28 + 1) 29 1 [2, 2, 2, 3, 8] sl233_8_6 _ rfl h6 s7 (by decide +kernel)
  have s5 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (27 + 1) 28 1 [1, 2, 2, 2, 3, 8] sl233_8_5 _ rfl h5 s6 (by decide +kernel)
  have s4 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (26 + 1) 27 1 [1, 1, 2, 2, 2, 3, 8] sl233_8_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (25 + 1) 26 1 [1, 1, 1, 2, 2, 2, 3, 8] sl233_8_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (24 + 1) 25 1 [1, 1, 1, 1, 2, 2, 2, 3, 8] sl233_8_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_8 23 15 15 8 (23 + 1) 24 1 [1, 1, 1, 1, 1, 2, 2, 2, 3, 8] sl233_8_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 21) 1521 q233_8 q233_8_even 23 15 15 8 [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 8] (by decide) sl233_8_0 _ sh233_8 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level233
