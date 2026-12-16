/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Theta179_4_Def_Raw
import TauTrack.Level179.Theta179_4_Part0_Raw
import TauTrack.Level179.Theta179_4_Part1_Raw
import TauTrack.Level179.Theta179_4_Part2_Raw
import TauTrack.Level179.Theta179_4_Part3_Raw
import TauTrack.Level179.Theta179_4_Part4_Raw

/-!
# Assembled zero-import histogram `hist179_4_of_chol` for level-179 lattice `g179_4` up to `q^900`
-/

namespace TauTrack.Level179

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist179_4_of_chol
    (hchol : ∀ a b c d : Int,
      chol179_4.D * q179_4 a b c d =
        chol179_4.w0 * (a * a) +
        chol179_4.w1 * ((chol179_4.v10 * a + chol179_4.v11 * b) * (chol179_4.v10 * a + chol179_4.v11 * b)) +
        chol179_4.w2 * ((chol179_4.v20 * a + chol179_4.v21 * b + chol179_4.v22 * c) * (chol179_4.v20 * a + chol179_4.v21 * b + chol179_4.v22 * c)) +
        chol179_4.w3 * ((chol179_4.v30 * a + chol179_4.v31 * b + chol179_4.v32 * c + chol179_4.v33 * d) *
                 (chol179_4.v30 * a + chol179_4.v31 * b + chol179_4.v32 * c + chol179_4.v33 * d))) :
    boxPowP (2 ^ 20) 900 q179_4 19 12 11 7 = packP (2 ^ 20) sh179_4 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_4 chol179_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 12 11 7 19 1 sl179_4_0 (by decide +kernel) fastHist179_4_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_4 chol179_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 12 11 7 20 3 sl179_4_1 (by decide +kernel) fastHist179_4_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_4 chol179_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 12 11 7 23 3 sl179_4_2 (by decide +kernel) fastHist179_4_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_4 chol179_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 12 11 7 26 4 sl179_4_3 (by decide +kernel) fastHist179_4_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_4 chol179_4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 19 12 11 7 30 9 sl179_4_4 (by decide +kernel) fastHist179_4_4
  have s4 := boxPowSlicesP_singleton_packP (2 ^ 20) 900 q179_4 19 12 11 7 (26 + 4) 30 9 sl179_4_4 rfl h4
  have s3 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_4 19 12 11 7 (23 + 3) 26 4 [9] sl179_4_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_4 19 12 11 7 (20 + 3) 23 3 [4, 9] sl179_4_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_4 19 12 11 7 (19 + 1) 20 3 [3, 4, 9] sl179_4_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 20) 900 q179_4 q179_4_even 19 12 11 7 [3, 3, 4, 9] (by decide) sl179_4_0 _ sh179_4 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level179
