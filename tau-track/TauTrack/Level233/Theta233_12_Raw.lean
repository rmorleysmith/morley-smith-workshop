/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233_12_Def_Raw
import TauTrack.Level233.Theta233_12_Part0_Raw
import TauTrack.Level233.Theta233_12_Part1_Raw
import TauTrack.Level233.Theta233_12_Part2_Raw
import TauTrack.Level233.Theta233_12_Part3_Raw
import TauTrack.Level233.Theta233_12_Part4_Raw
import TauTrack.Level233.Theta233_12_Part5_Raw
import TauTrack.Level233.Theta233_12_Part6_Raw
import TauTrack.Level233.Theta233_12_Part7_Raw
import TauTrack.Level233.Theta233_12_Part8_Raw
import TauTrack.Level233.Theta233_12_Part9_Raw
import TauTrack.Level233.Theta233_12_Part10_Raw

/-!
# Assembled zero-import histogram `hist233_12_of_chol` for level-233 lattice `g233_12` up to `q^1521`
-/

namespace TauTrack.Level233

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist233_12_of_chol
    (hchol : ∀ a b c d : Int,
      chol233_12.D * q233_12 a b c d =
        chol233_12.w0 * (a * a) +
        chol233_12.w1 * ((chol233_12.v10 * a + chol233_12.v11 * b) * (chol233_12.v10 * a + chol233_12.v11 * b)) +
        chol233_12.w2 * ((chol233_12.v20 * a + chol233_12.v21 * b + chol233_12.v22 * c) * (chol233_12.v20 * a + chol233_12.v21 * b + chol233_12.v22 * c)) +
        chol233_12.w3 * ((chol233_12.v30 * a + chol233_12.v31 * b + chol233_12.v32 * c + chol233_12.v33 * d) *
                 (chol233_12.v30 * a + chol233_12.v31 * b + chol233_12.v32 * c + chol233_12.v33 * d))) :
    boxPowP (2 ^ 21) 1521 q233_12 16 16 12 12 = packP (2 ^ 21) sh233_12 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 16 1 sl233_12_0 (by decide +kernel) fastHist233_12_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 17 1 sl233_12_1 (by decide +kernel) fastHist233_12_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 18 1 sl233_12_2 (by decide +kernel) fastHist233_12_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 19 1 sl233_12_3 (by decide +kernel) fastHist233_12_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 20 1 sl233_12_4 (by decide +kernel) fastHist233_12_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 21 1 sl233_12_5 (by decide +kernel) fastHist233_12_5
  have h6 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 22 1 sl233_12_6 (by decide +kernel) fastHist233_12_6
  have h7 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 23 1 sl233_12_7 (by decide +kernel) fastHist233_12_7
  have h8 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 24 1 sl233_12_8 (by decide +kernel) fastHist233_12_8
  have h9 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 25 2 sl233_12_9 (by decide +kernel) fastHist233_12_9
  have h10 := boxPowSliceP_eq_packP_of_boxB64SliceP 21 24 1521 (by decide) (by decide) q233_12 chol233_12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 12 12 27 6 sl233_12_10 (by decide +kernel) fastHist233_12_10
  have s10 := boxPowSlicesP_singleton_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (25 + 2) 27 6 sl233_12_10 rfl h10
  have s9 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (24 + 1) 25 2 [6] sl233_12_9 _ rfl h9 s10 (by decide +kernel)
  have s8 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (23 + 1) 24 1 [2, 6] sl233_12_8 _ rfl h8 s9 (by decide +kernel)
  have s7 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (22 + 1) 23 1 [1, 2, 6] sl233_12_7 _ rfl h7 s8 (by decide +kernel)
  have s6 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (21 + 1) 22 1 [1, 1, 2, 6] sl233_12_6 _ rfl h6 s7 (by decide +kernel)
  have s5 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (20 + 1) 21 1 [1, 1, 1, 2, 6] sl233_12_5 _ rfl h5 s6 (by decide +kernel)
  have s4 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (19 + 1) 20 1 [1, 1, 1, 1, 2, 6] sl233_12_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (18 + 1) 19 1 [1, 1, 1, 1, 1, 2, 6] sl233_12_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (17 + 1) 18 1 [1, 1, 1, 1, 1, 1, 2, 6] sl233_12_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 21) 1521 q233_12 16 16 12 12 (16 + 1) 17 1 [1, 1, 1, 1, 1, 1, 1, 2, 6] sl233_12_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 21) 1521 q233_12 q233_12_even 16 16 12 12 [1, 1, 1, 1, 1, 1, 1, 1, 2, 6] (by decide) sl233_12_0 _ sh233_12 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level233
