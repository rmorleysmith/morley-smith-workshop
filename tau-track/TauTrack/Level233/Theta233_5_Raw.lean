/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233_5_Def_Raw
import TauTrack.Level233.Theta233_5_Part0_Raw
import TauTrack.Level233.Theta233_5_Part1_Raw
import TauTrack.Level233.Theta233_5_Part2_Raw
import TauTrack.Level233.Theta233_5_Part3_Raw
import TauTrack.Level233.Theta233_5_Part4_Raw
import TauTrack.Level233.Theta233_5_Part5_Raw
import TauTrack.Level233.Theta233_5_Part6_Raw
import TauTrack.Level233.Theta233_5_Part7_Raw
import TauTrack.Level233.Theta233_5_Part8_Raw
import TauTrack.Level233.Theta233_5_Part9_Raw
import TauTrack.Level233.Theta233_5_Part10_Raw
import TauTrack.Level233.Theta233_5_Part11_Raw

/-!
# Assembled zero-import histogram `hist233_5_of_chol` for level-233 lattice `g233_5` up to `q^1521`
-/

namespace TauTrack.Level233

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist233_5_of_chol
    (hchol : ∀ a b c d : Int,
      chol233_5.D * q233_5 a b c d =
        chol233_5.w0 * (a * a) +
        chol233_5.w1 * ((chol233_5.v10 * a + chol233_5.v11 * b) * (chol233_5.v10 * a + chol233_5.v11 * b)) +
        chol233_5.w2 * ((chol233_5.v20 * a + chol233_5.v21 * b + chol233_5.v22 * c) * (chol233_5.v20 * a + chol233_5.v21 * b + chol233_5.v22 * c)) +
        chol233_5.w3 * ((chol233_5.v30 * a + chol233_5.v31 * b + chol233_5.v32 * c + chol233_5.v33 * d) *
                 (chol233_5.v30 * a + chol233_5.v31 * b + chol233_5.v32 * c + chol233_5.v33 * d))) :
    boxPowP (2 ^ 21) 1521 q233_5 18 16 12 11 = packP (2 ^ 21) sh233_5 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 18 1 sl233_5_0 (by decide +kernel) fastHist233_5_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 19 1 sl233_5_1 (by decide +kernel) fastHist233_5_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 20 1 sl233_5_2 (by decide +kernel) fastHist233_5_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 21 1 sl233_5_3 (by decide +kernel) fastHist233_5_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 22 1 sl233_5_4 (by decide +kernel) fastHist233_5_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 23 1 sl233_5_5 (by decide +kernel) fastHist233_5_5
  have h6 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 24 1 sl233_5_6 (by decide +kernel) fastHist233_5_6
  have h7 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 25 1 sl233_5_7 (by decide +kernel) fastHist233_5_7
  have h8 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 26 1 sl233_5_8 (by decide +kernel) fastHist233_5_8
  have h9 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 27 2 sl233_5_9 (by decide +kernel) fastHist233_5_9
  have h10 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 29 3 sl233_5_10 (by decide +kernel) fastHist233_5_10
  have h11 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_5 chol233_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 18 16 12 11 32 5 sl233_5_11 (by decide +kernel) fastHist233_5_11
  have s11 := boxPowSlicesP_singleton_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (29 + 3) 32 5 sl233_5_11 rfl h11
  have s10 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (27 + 2) 29 3 [5] sl233_5_10 _ rfl h10 s11 (by decide +kernel)
  have s9 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (26 + 1) 27 2 [3, 5] sl233_5_9 _ rfl h9 s10 (by decide +kernel)
  have s8 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (25 + 1) 26 1 [2, 3, 5] sl233_5_8 _ rfl h8 s9 (by decide +kernel)
  have s7 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (24 + 1) 25 1 [1, 2, 3, 5] sl233_5_7 _ rfl h7 s8 (by decide +kernel)
  have s6 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (23 + 1) 24 1 [1, 1, 2, 3, 5] sl233_5_6 _ rfl h6 s7 (by decide +kernel)
  have s5 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (22 + 1) 23 1 [1, 1, 1, 2, 3, 5] sl233_5_5 _ rfl h5 s6 (by decide +kernel)
  have s4 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (21 + 1) 22 1 [1, 1, 1, 1, 2, 3, 5] sl233_5_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (20 + 1) 21 1 [1, 1, 1, 1, 1, 2, 3, 5] sl233_5_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (19 + 1) 20 1 [1, 1, 1, 1, 1, 1, 2, 3, 5] sl233_5_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_5 18 16 12 11 (18 + 1) 19 1 [1, 1, 1, 1, 1, 1, 1, 2, 3, 5] sl233_5_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 21) 1521 q233_5 q233_5_even 18 16 12 11 [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 5] (by decide) sl233_5_0 _ sh233_5 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level233
