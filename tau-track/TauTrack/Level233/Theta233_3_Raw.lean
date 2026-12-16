/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233_3_Def_Raw
import TauTrack.Level233.Theta233_3_Part0_Raw
import TauTrack.Level233.Theta233_3_Part1_Raw
import TauTrack.Level233.Theta233_3_Part2_Raw
import TauTrack.Level233.Theta233_3_Part3_Raw
import TauTrack.Level233.Theta233_3_Part4_Raw
import TauTrack.Level233.Theta233_3_Part5_Raw
import TauTrack.Level233.Theta233_3_Part6_Raw
import TauTrack.Level233.Theta233_3_Part7_Raw
import TauTrack.Level233.Theta233_3_Part8_Raw
import TauTrack.Level233.Theta233_3_Part9_Raw
import TauTrack.Level233.Theta233_3_Part10_Raw
import TauTrack.Level233.Theta233_3_Part11_Raw
import TauTrack.Level233.Theta233_3_Part12_Raw

/-!
# Assembled zero-import histogram `hist233_3_of_chol` for level-233 lattice `g233_3` up to `q^1521`
-/

namespace TauTrack.Level233

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist233_3_of_chol
    (hchol : ∀ a b c d : Int,
      chol233_3.D * q233_3 a b c d =
        chol233_3.w0 * (a * a) +
        chol233_3.w1 * ((chol233_3.v10 * a + chol233_3.v11 * b) * (chol233_3.v10 * a + chol233_3.v11 * b)) +
        chol233_3.w2 * ((chol233_3.v20 * a + chol233_3.v21 * b + chol233_3.v22 * c) * (chol233_3.v20 * a + chol233_3.v21 * b + chol233_3.v22 * c)) +
        chol233_3.w3 * ((chol233_3.v30 * a + chol233_3.v31 * b + chol233_3.v32 * c + chol233_3.v33 * d) *
                 (chol233_3.v30 * a + chol233_3.v31 * b + chol233_3.v32 * c + chol233_3.v33 * d))) :
    boxPowP (2 ^ 21) 1521 q233_3 19 15 13 10 = packP (2 ^ 21) sh233_3 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 19 1 sl233_3_0 (by decide +kernel) fastHist233_3_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 20 1 sl233_3_1 (by decide +kernel) fastHist233_3_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 21 1 sl233_3_2 (by decide +kernel) fastHist233_3_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 22 1 sl233_3_3 (by decide +kernel) fastHist233_3_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 23 1 sl233_3_4 (by decide +kernel) fastHist233_3_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 24 1 sl233_3_5 (by decide +kernel) fastHist233_3_5
  have h6 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 25 1 sl233_3_6 (by decide +kernel) fastHist233_3_6
  have h7 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 26 1 sl233_3_7 (by decide +kernel) fastHist233_3_7
  have h8 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 27 1 sl233_3_8 (by decide +kernel) fastHist233_3_8
  have h9 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 28 2 sl233_3_9 (by decide +kernel) fastHist233_3_9
  have h10 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 30 2 sl233_3_10 (by decide +kernel) fastHist233_3_10
  have h11 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 32 5 sl233_3_11 (by decide +kernel) fastHist233_3_11
  have h12 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_3 chol233_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 15 13 10 37 2 sl233_3_12 (by decide +kernel) fastHist233_3_12
  have s12 := boxPowSlicesP_singleton_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (32 + 5) 37 2 sl233_3_12 rfl h12
  have s11 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (30 + 2) 32 5 [2] sl233_3_11 _ rfl h11 s12 (by decide +kernel)
  have s10 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (28 + 2) 30 2 [5, 2] sl233_3_10 _ rfl h10 s11 (by decide +kernel)
  have s9 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (27 + 1) 28 2 [2, 5, 2] sl233_3_9 _ rfl h9 s10 (by decide +kernel)
  have s8 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (26 + 1) 27 1 [2, 2, 5, 2] sl233_3_8 _ rfl h8 s9 (by decide +kernel)
  have s7 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (25 + 1) 26 1 [1, 2, 2, 5, 2] sl233_3_7 _ rfl h7 s8 (by decide +kernel)
  have s6 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (24 + 1) 25 1 [1, 1, 2, 2, 5, 2] sl233_3_6 _ rfl h6 s7 (by decide +kernel)
  have s5 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (23 + 1) 24 1 [1, 1, 1, 2, 2, 5, 2] sl233_3_5 _ rfl h5 s6 (by decide +kernel)
  have s4 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (22 + 1) 23 1 [1, 1, 1, 1, 2, 2, 5, 2] sl233_3_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (21 + 1) 22 1 [1, 1, 1, 1, 1, 2, 2, 5, 2] sl233_3_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (20 + 1) 21 1 [1, 1, 1, 1, 1, 1, 2, 2, 5, 2] sl233_3_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_3 19 15 13 10 (19 + 1) 20 1 [1, 1, 1, 1, 1, 1, 1, 2, 2, 5, 2] sl233_3_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 21) 1521 q233_3 q233_3_even 19 15 13 10 [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 5, 2] (by decide) sl233_3_0 _ sh233_3 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level233
