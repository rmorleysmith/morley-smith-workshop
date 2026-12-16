/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Theta179_6_Def_Raw
import TauTrack.Level179.Theta179_6_Part0_Raw
import TauTrack.Level179.Theta179_6_Part1_Raw
import TauTrack.Level179.Theta179_6_Part2_Raw
import TauTrack.Level179.Theta179_6_Part3_Raw
import TauTrack.Level179.Theta179_6_Part4_Raw

/-!
# Assembled zero-import histogram `hist179_6_of_chol` for level-179 lattice `g179_6` up to `q^900`
-/

namespace TauTrack.Level179

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist179_6_of_chol
    (hchol : ∀ a b c d : Int,
      chol179_6.D * q179_6 a b c d =
        chol179_6.w0 * (a * a) +
        chol179_6.w1 * ((chol179_6.v10 * a + chol179_6.v11 * b) * (chol179_6.v10 * a + chol179_6.v11 * b)) +
        chol179_6.w2 * ((chol179_6.v20 * a + chol179_6.v21 * b + chol179_6.v22 * c) * (chol179_6.v20 * a + chol179_6.v21 * b + chol179_6.v22 * c)) +
        chol179_6.w3 * ((chol179_6.v30 * a + chol179_6.v31 * b + chol179_6.v32 * c + chol179_6.v33 * d) *
                 (chol179_6.v30 * a + chol179_6.v31 * b + chol179_6.v32 * c + chol179_6.v33 * d))) :
    boxPowP (2 ^ 20) 900 q179_6 14 14 10 10 = packP (2 ^ 20) sh179_6 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_6 chol179_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 14 14 10 10 14 1 sl179_6_0 (by decide +kernel) fastHist179_6_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_6 chol179_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 14 14 10 10 15 2 sl179_6_1 (by decide +kernel) fastHist179_6_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_6 chol179_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 14 14 10 10 17 2 sl179_6_2 (by decide +kernel) fastHist179_6_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_6 chol179_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 14 14 10 10 19 3 sl179_6_3 (by decide +kernel) fastHist179_6_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_6 chol179_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 14 14 10 10 22 7 sl179_6_4 (by decide +kernel) fastHist179_6_4
  have s4 := boxPowSlicesP_singleton_packP (2 ^ 20) 900 q179_6 14 14 10 10 (19 + 3) 22 7 sl179_6_4 rfl h4
  have s3 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_6 14 14 10 10 (17 + 2) 19 3 [7] sl179_6_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_6 14 14 10 10 (15 + 2) 17 2 [3, 7] sl179_6_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_6 14 14 10 10 (14 + 1) 15 2 [2, 3, 7] sl179_6_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 20) 900 q179_6 q179_6_even 14 14 10 10 [2, 2, 3, 7] (by decide) sl179_6_0 _ sh179_6 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level179
