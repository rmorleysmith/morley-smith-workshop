/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233_9_Def_Raw
import TauTrack.Level233.Theta233_9_Part0_Raw
import TauTrack.Level233.Theta233_9_Part1_Raw
import TauTrack.Level233.Theta233_9_Part2_Raw
import TauTrack.Level233.Theta233_9_Part3_Raw
import TauTrack.Level233.Theta233_9_Part4_Raw
import TauTrack.Level233.Theta233_9_Part5_Raw
import TauTrack.Level233.Theta233_9_Part6_Raw
import TauTrack.Level233.Theta233_9_Part7_Raw
import TauTrack.Level233.Theta233_9_Part8_Raw
import TauTrack.Level233.Theta233_9_Part9_Raw
import TauTrack.Level233.Theta233_9_Part10_Raw
import TauTrack.Level233.Theta233_9_Part11_Raw
import TauTrack.Level233.Theta233_9_Part12_Raw

/-!
# Assembled zero-import histogram `hist233_9_of_chol` for level-233 lattice `g233_9` up to `q^1521`
-/

namespace TauTrack.Level233

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist233_9_of_chol
    (hchol : ∀ a b c d : Int,
      chol233_9.D * q233_9 a b c d =
        chol233_9.w0 * (a * a) +
        chol233_9.w1 * ((chol233_9.v10 * a + chol233_9.v11 * b) * (chol233_9.v10 * a + chol233_9.v11 * b)) +
        chol233_9.w2 * ((chol233_9.v20 * a + chol233_9.v21 * b + chol233_9.v22 * c) * (chol233_9.v20 * a + chol233_9.v21 * b + chol233_9.v22 * c)) +
        chol233_9.w3 * ((chol233_9.v30 * a + chol233_9.v31 * b + chol233_9.v32 * c + chol233_9.v33 * d) *
                 (chol233_9.v30 * a + chol233_9.v31 * b + chol233_9.v32 * c + chol233_9.v33 * d))) :
    boxPowP (2 ^ 21) 1521 q233_9 22 15 13 8 = packP (2 ^ 21) sh233_9 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 22 1 sl233_9_0 (by decide +kernel) fastHist233_9_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 23 1 sl233_9_1 (by decide +kernel) fastHist233_9_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 24 1 sl233_9_2 (by decide +kernel) fastHist233_9_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 25 1 sl233_9_3 (by decide +kernel) fastHist233_9_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 26 1 sl233_9_4 (by decide +kernel) fastHist233_9_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 27 1 sl233_9_5 (by decide +kernel) fastHist233_9_5
  have h6 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 28 1 sl233_9_6 (by decide +kernel) fastHist233_9_6
  have h7 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 29 1 sl233_9_7 (by decide +kernel) fastHist233_9_7
  have h8 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 30 2 sl233_9_8 (by decide +kernel) fastHist233_9_8
  have h9 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 32 2 sl233_9_9 (by decide +kernel) fastHist233_9_9
  have h10 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 34 2 sl233_9_10 (by decide +kernel) fastHist233_9_10
  have h11 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 36 4 sl233_9_11 (by decide +kernel) fastHist233_9_11
  have h12 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_9 chol233_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 22 15 13 8 40 5 sl233_9_12 (by decide +kernel) fastHist233_9_12
  have s12 := boxPowSlicesP_singleton_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (36 + 4) 40 5 sl233_9_12 rfl h12
  have s11 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (34 + 2) 36 4 [5] sl233_9_11 _ rfl h11 s12 (by decide +kernel)
  have s10 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (32 + 2) 34 2 [4, 5] sl233_9_10 _ rfl h10 s11 (by decide +kernel)
  have s9 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (30 + 2) 32 2 [2, 4, 5] sl233_9_9 _ rfl h9 s10 (by decide +kernel)
  have s8 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (29 + 1) 30 2 [2, 2, 4, 5] sl233_9_8 _ rfl h8 s9 (by decide +kernel)
  have s7 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (28 + 1) 29 1 [2, 2, 2, 4, 5] sl233_9_7 _ rfl h7 s8 (by decide +kernel)
  have s6 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (27 + 1) 28 1 [1, 2, 2, 2, 4, 5] sl233_9_6 _ rfl h6 s7 (by decide +kernel)
  have s5 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (26 + 1) 27 1 [1, 1, 2, 2, 2, 4, 5] sl233_9_5 _ rfl h5 s6 (by decide +kernel)
  have s4 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (25 + 1) 26 1 [1, 1, 1, 2, 2, 2, 4, 5] sl233_9_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (24 + 1) 25 1 [1, 1, 1, 1, 2, 2, 2, 4, 5] sl233_9_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (23 + 1) 24 1 [1, 1, 1, 1, 1, 2, 2, 2, 4, 5] sl233_9_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_9 22 15 13 8 (22 + 1) 23 1 [1, 1, 1, 1, 1, 1, 2, 2, 2, 4, 5] sl233_9_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 21) 1521 q233_9 q233_9_even 22 15 13 8 [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 4, 5] (by decide) sl233_9_0 _ sh233_9 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level233
