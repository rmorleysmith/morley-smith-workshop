/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233_1_Def_Raw
import TauTrack.Level233.Theta233_1_Part0_Raw
import TauTrack.Level233.Theta233_1_Part1_Raw
import TauTrack.Level233.Theta233_1_Part2_Raw
import TauTrack.Level233.Theta233_1_Part3_Raw
import TauTrack.Level233.Theta233_1_Part4_Raw
import TauTrack.Level233.Theta233_1_Part5_Raw
import TauTrack.Level233.Theta233_1_Part6_Raw
import TauTrack.Level233.Theta233_1_Part7_Raw
import TauTrack.Level233.Theta233_1_Part8_Raw
import TauTrack.Level233.Theta233_1_Part9_Raw
import TauTrack.Level233.Theta233_1_Part10_Raw

/-!
# Assembled zero-import histogram `hist233_1_of_chol` for level-233 lattice `g233_1` up to `q^1521`
-/

namespace TauTrack.Level233

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist233_1_of_chol
    (hchol : ∀ a b c d : Int,
      chol233_1.D * q233_1 a b c d =
        chol233_1.w0 * (a * a) +
        chol233_1.w1 * ((chol233_1.v10 * a + chol233_1.v11 * b) * (chol233_1.v10 * a + chol233_1.v11 * b)) +
        chol233_1.w2 * ((chol233_1.v20 * a + chol233_1.v21 * b + chol233_1.v22 * c) * (chol233_1.v20 * a + chol233_1.v21 * b + chol233_1.v22 * c)) +
        chol233_1.w3 * ((chol233_1.v30 * a + chol233_1.v31 * b + chol233_1.v32 * c + chol233_1.v33 * d) *
                 (chol233_1.v30 * a + chol233_1.v31 * b + chol233_1.v32 * c + chol233_1.v33 * d))) :
    boxPowP (2 ^ 21) 1521 q233_1 39 22 8 5 = packP (2 ^ 21) sh233_1 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 39 1 sl233_1_0 (by decide +kernel) fastHist233_1_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 40 2 sl233_1_1 (by decide +kernel) fastHist233_1_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 42 2 sl233_1_2 (by decide +kernel) fastHist233_1_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 44 2 sl233_1_3 (by decide +kernel) fastHist233_1_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 46 3 sl233_1_4 (by decide +kernel) fastHist233_1_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 49 3 sl233_1_5 (by decide +kernel) fastHist233_1_5
  have h6 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 52 3 sl233_1_6 (by decide +kernel) fastHist233_1_6
  have h7 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 55 3 sl233_1_7 (by decide +kernel) fastHist233_1_7
  have h8 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 58 4 sl233_1_8 (by decide +kernel) fastHist233_1_8
  have h9 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 62 6 sl233_1_9 (by decide +kernel) fastHist233_1_9
  have h10 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_1 chol233_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 39 22 8 5 68 11 sl233_1_10 (by decide +kernel) fastHist233_1_10
  have s10 := boxPowSlicesP_singleton_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (62 + 6) 68 11 sl233_1_10 rfl h10
  have s9 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (58 + 4) 62 6 [11] sl233_1_9 _ rfl h9 s10 (by decide +kernel)
  have s8 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (55 + 3) 58 4 [6, 11] sl233_1_8 _ rfl h8 s9 (by decide +kernel)
  have s7 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (52 + 3) 55 3 [4, 6, 11] sl233_1_7 _ rfl h7 s8 (by decide +kernel)
  have s6 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (49 + 3) 52 3 [3, 4, 6, 11] sl233_1_6 _ rfl h6 s7 (by decide +kernel)
  have s5 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (46 + 3) 49 3 [3, 3, 4, 6, 11] sl233_1_5 _ rfl h5 s6 (by decide +kernel)
  have s4 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (44 + 2) 46 3 [3, 3, 3, 4, 6, 11] sl233_1_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (42 + 2) 44 2 [3, 3, 3, 3, 4, 6, 11] sl233_1_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (40 + 2) 42 2 [2, 3, 3, 3, 3, 4, 6, 11] sl233_1_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_1 39 22 8 5 (39 + 1) 40 2 [2, 2, 3, 3, 3, 3, 4, 6, 11] sl233_1_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 21) 1521 q233_1 q233_1_even 39 22 8 5 [2, 2, 2, 3, 3, 3, 3, 4, 6, 11] (by decide) sl233_1_0 _ sh233_1 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level233
