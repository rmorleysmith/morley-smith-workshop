/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233_2_Def_Raw
import TauTrack.Level233.Theta233_2_Part0_Raw
import TauTrack.Level233.Theta233_2_Part1_Raw
import TauTrack.Level233.Theta233_2_Part2_Raw
import TauTrack.Level233.Theta233_2_Part3_Raw
import TauTrack.Level233.Theta233_2_Part4_Raw
import TauTrack.Level233.Theta233_2_Part5_Raw
import TauTrack.Level233.Theta233_2_Part6_Raw
import TauTrack.Level233.Theta233_2_Part7_Raw
import TauTrack.Level233.Theta233_2_Part8_Raw
import TauTrack.Level233.Theta233_2_Part9_Raw

/-!
# Assembled zero-import histogram `hist233_2_of_chol` for level-233 lattice `g233_2` up to `q^1521`
-/

namespace TauTrack.Level233

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist233_2_of_chol
    (hchol : ∀ a b c d : Int,
      chol233_2.D * q233_2 a b c d =
        chol233_2.w0 * (a * a) +
        chol233_2.w1 * ((chol233_2.v10 * a + chol233_2.v11 * b) * (chol233_2.v10 * a + chol233_2.v11 * b)) +
        chol233_2.w2 * ((chol233_2.v20 * a + chol233_2.v21 * b + chol233_2.v22 * c) * (chol233_2.v20 * a + chol233_2.v21 * b + chol233_2.v22 * c)) +
        chol233_2.w3 * ((chol233_2.v30 * a + chol233_2.v31 * b + chol233_2.v32 * c + chol233_2.v33 * d) *
                 (chol233_2.v30 * a + chol233_2.v31 * b + chol233_2.v32 * c + chol233_2.v33 * d))) :
    boxPowP (2 ^ 21) 1521 q233_2 27 16 12 7 = packP (2 ^ 21) sh233_2 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 27 1 sl233_2_0 (by decide +kernel) fastHist233_2_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 28 2 sl233_2_1 (by decide +kernel) fastHist233_2_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 30 2 sl233_2_2 (by decide +kernel) fastHist233_2_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 32 2 sl233_2_3 (by decide +kernel) fastHist233_2_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 34 2 sl233_2_4 (by decide +kernel) fastHist233_2_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 36 2 sl233_2_5 (by decide +kernel) fastHist233_2_5
  have h6 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 38 2 sl233_2_6 (by decide +kernel) fastHist233_2_6
  have h7 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 40 3 sl233_2_7 (by decide +kernel) fastHist233_2_7
  have h8 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 43 4 sl233_2_8 (by decide +kernel) fastHist233_2_8
  have h9 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_2 chol233_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 27 16 12 7 47 8 sl233_2_9 (by decide +kernel) fastHist233_2_9
  have s9 := boxPowSlicesP_singleton_packP (2 ^ 21) 1521 q233_2 27 16 12 7 (43 + 4) 47 8 sl233_2_9 rfl h9
  have s8 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_2 27 16 12 7 (40 + 3) 43 4 [8] sl233_2_8 _ rfl h8 s9 (by decide +kernel)
  have s7 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_2 27 16 12 7 (38 + 2) 40 3 [4, 8] sl233_2_7 _ rfl h7 s8 (by decide +kernel)
  have s6 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_2 27 16 12 7 (36 + 2) 38 2 [3, 4, 8] sl233_2_6 _ rfl h6 s7 (by decide +kernel)
  have s5 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_2 27 16 12 7 (34 + 2) 36 2 [2, 3, 4, 8] sl233_2_5 _ rfl h5 s6 (by decide +kernel)
  have s4 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_2 27 16 12 7 (32 + 2) 34 2 [2, 2, 3, 4, 8] sl233_2_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_2 27 16 12 7 (30 + 2) 32 2 [2, 2, 2, 3, 4, 8] sl233_2_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_2 27 16 12 7 (28 + 2) 30 2 [2, 2, 2, 2, 3, 4, 8] sl233_2_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_2 27 16 12 7 (27 + 1) 28 2 [2, 2, 2, 2, 2, 3, 4, 8] sl233_2_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 21) 1521 q233_2 q233_2_even 27 16 12 7 [2, 2, 2, 2, 2, 2, 3, 4, 8] (by decide) sl233_2_0 _ sh233_2 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level233
