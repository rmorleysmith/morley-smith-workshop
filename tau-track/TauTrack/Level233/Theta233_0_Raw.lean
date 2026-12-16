/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233_0_Def_Raw
import TauTrack.Level233.Theta233_0_Part0_Raw
import TauTrack.Level233.Theta233_0_Part1_Raw
import TauTrack.Level233.Theta233_0_Part2_Raw
import TauTrack.Level233.Theta233_0_Part3_Raw
import TauTrack.Level233.Theta233_0_Part4_Raw
import TauTrack.Level233.Theta233_0_Part5_Raw
import TauTrack.Level233.Theta233_0_Part6_Raw
import TauTrack.Level233.Theta233_0_Part7_Raw
import TauTrack.Level233.Theta233_0_Part8_Raw
import TauTrack.Level233.Theta233_0_Part9_Raw
import TauTrack.Level233.Theta233_0_Part10_Raw

/-!
# Assembled zero-import histogram `hist233_0_of_chol` for level-233 lattice `g233_0` up to `q^1521`
-/

namespace TauTrack.Level233

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist233_0_of_chol
    (hchol : ∀ a b c d : Int,
      chol233_0.D * q233_0 a b c d =
        chol233_0.w0 * (a * a) +
        chol233_0.w1 * ((chol233_0.v10 * a + chol233_0.v11 * b) * (chol233_0.v10 * a + chol233_0.v11 * b)) +
        chol233_0.w2 * ((chol233_0.v20 * a + chol233_0.v21 * b + chol233_0.v22 * c) * (chol233_0.v20 * a + chol233_0.v21 * b + chol233_0.v22 * c)) +
        chol233_0.w3 * ((chol233_0.v30 * a + chol233_0.v31 * b + chol233_0.v32 * c + chol233_0.v33 * d) *
                 (chol233_0.v30 * a + chol233_0.v31 * b + chol233_0.v32 * c + chol233_0.v33 * d))) :
    boxPowP (2 ^ 21) 1521 q233_0 31 31 7 7 = packP (2 ^ 21) sh233_0 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 31 1 sl233_0_0 (by decide +kernel) fastHist233_0_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 32 2 sl233_0_1 (by decide +kernel) fastHist233_0_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 34 2 sl233_0_2 (by decide +kernel) fastHist233_0_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 36 2 sl233_0_3 (by decide +kernel) fastHist233_0_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 38 2 sl233_0_4 (by decide +kernel) fastHist233_0_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 40 2 sl233_0_5 (by decide +kernel) fastHist233_0_5
  have h6 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 42 2 sl233_0_6 (by decide +kernel) fastHist233_0_6
  have h7 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 44 3 sl233_0_7 (by decide +kernel) fastHist233_0_7
  have h8 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 47 3 sl233_0_8 (by decide +kernel) fastHist233_0_8
  have h9 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 50 5 sl233_0_9 (by decide +kernel) fastHist233_0_9
  have h10 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_0 chol233_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 31 31 7 7 55 8 sl233_0_10 (by decide +kernel) fastHist233_0_10
  have s10 := boxPowSlicesP_singleton_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (50 + 5) 55 8 sl233_0_10 rfl h10
  have s9 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (47 + 3) 50 5 [8] sl233_0_9 _ rfl h9 s10 (by decide +kernel)
  have s8 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (44 + 3) 47 3 [5, 8] sl233_0_8 _ rfl h8 s9 (by decide +kernel)
  have s7 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (42 + 2) 44 3 [3, 5, 8] sl233_0_7 _ rfl h7 s8 (by decide +kernel)
  have s6 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (40 + 2) 42 2 [3, 3, 5, 8] sl233_0_6 _ rfl h6 s7 (by decide +kernel)
  have s5 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (38 + 2) 40 2 [2, 3, 3, 5, 8] sl233_0_5 _ rfl h5 s6 (by decide +kernel)
  have s4 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (36 + 2) 38 2 [2, 2, 3, 3, 5, 8] sl233_0_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (34 + 2) 36 2 [2, 2, 2, 3, 3, 5, 8] sl233_0_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (32 + 2) 34 2 [2, 2, 2, 2, 3, 3, 5, 8] sl233_0_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_0 31 31 7 7 (31 + 1) 32 2 [2, 2, 2, 2, 2, 3, 3, 5, 8] sl233_0_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 21) 1521 q233_0 q233_0_even 31 31 7 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 8] (by decide) sl233_0_0 _ sh233_0 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level233
