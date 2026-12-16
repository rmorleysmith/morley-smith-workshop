/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Theta179_2_Def_Raw
import TauTrack.Level179.Theta179_2_Part0_Raw
import TauTrack.Level179.Theta179_2_Part1_Raw
import TauTrack.Level179.Theta179_2_Part2_Raw
import TauTrack.Level179.Theta179_2_Part3_Raw
import TauTrack.Level179.Theta179_2_Part4_Raw
import TauTrack.Level179.Theta179_2_Part5_Raw

/-!
# Assembled zero-import histogram `hist179_2_of_chol` for level-179 lattice `g179_2` up to `q^900`
-/

namespace TauTrack.Level179

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist179_2_of_chol
    (hchol : ∀ a b c d : Int,
      chol179_2.D * q179_2 a b c d =
        chol179_2.w0 * (a * a) +
        chol179_2.w1 * ((chol179_2.v10 * a + chol179_2.v11 * b) * (chol179_2.v10 * a + chol179_2.v11 * b)) +
        chol179_2.w2 * ((chol179_2.v20 * a + chol179_2.v21 * b + chol179_2.v22 * c) * (chol179_2.v20 * a + chol179_2.v21 * b + chol179_2.v22 * c)) +
        chol179_2.w3 * ((chol179_2.v30 * a + chol179_2.v31 * b + chol179_2.v32 * c + chol179_2.v33 * d) *
                 (chol179_2.v30 * a + chol179_2.v31 * b + chol179_2.v32 * c + chol179_2.v33 * d))) :
    boxPowP (2 ^ 20) 900 q179_2 16 13 10 8 = packP (2 ^ 20) sh179_2 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_2 chol179_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 13 10 8 16 1 sl179_2_0 (by decide +kernel) fastHist179_2_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_2 chol179_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 13 10 8 17 2 sl179_2_1 (by decide +kernel) fastHist179_2_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_2 chol179_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 13 10 8 19 2 sl179_2_2 (by decide +kernel) fastHist179_2_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_2 chol179_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 13 10 8 21 3 sl179_2_3 (by decide +kernel) fastHist179_2_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_2 chol179_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 13 10 8 24 5 sl179_2_4 (by decide +kernel) fastHist179_2_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_2 chol179_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 13 10 8 29 4 sl179_2_5 (by decide +kernel) fastHist179_2_5
  have s5 := boxPowSlicesP_singleton_packP (2 ^ 20) 900 q179_2 16 13 10 8 (24 + 5) 29 4 sl179_2_5 rfl h5
  have s4 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_2 16 13 10 8 (21 + 3) 24 5 [4] sl179_2_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_2 16 13 10 8 (19 + 2) 21 3 [5, 4] sl179_2_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_2 16 13 10 8 (17 + 2) 19 2 [3, 5, 4] sl179_2_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_2 16 13 10 8 (16 + 1) 17 2 [2, 3, 5, 4] sl179_2_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 20) 900 q179_2 q179_2_even 16 13 10 8 [2, 2, 3, 5, 4] (by decide) sl179_2_0 _ sh179_2 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level179
