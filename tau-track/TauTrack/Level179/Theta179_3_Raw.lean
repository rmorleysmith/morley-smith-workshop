/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Theta179_3_Def_Raw
import TauTrack.Level179.Theta179_3_Part0_Raw
import TauTrack.Level179.Theta179_3_Part1_Raw
import TauTrack.Level179.Theta179_3_Part2_Raw
import TauTrack.Level179.Theta179_3_Part3_Raw
import TauTrack.Level179.Theta179_3_Part4_Raw
import TauTrack.Level179.Theta179_3_Part5_Raw

/-!
# Assembled zero-import histogram `hist179_3_of_chol` for level-179 lattice `g179_3` up to `q^900`
-/

namespace TauTrack.Level179

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist179_3_of_chol
    (hchol : ∀ a b c d : Int,
      chol179_3.D * q179_3 a b c d =
        chol179_3.w0 * (a * a) +
        chol179_3.w1 * ((chol179_3.v10 * a + chol179_3.v11 * b) * (chol179_3.v10 * a + chol179_3.v11 * b)) +
        chol179_3.w2 * ((chol179_3.v20 * a + chol179_3.v21 * b + chol179_3.v22 * c) * (chol179_3.v20 * a + chol179_3.v21 * b + chol179_3.v22 * c)) +
        chol179_3.w3 * ((chol179_3.v30 * a + chol179_3.v31 * b + chol179_3.v32 * c + chol179_3.v33 * d) *
                 (chol179_3.v30 * a + chol179_3.v31 * b + chol179_3.v32 * c + chol179_3.v33 * d))) :
    boxPowP (2 ^ 20) 900 q179_3 15 13 12 10 = packP (2 ^ 20) sh179_3 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_3 chol179_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 15 13 12 10 15 1 sl179_3_0 (by decide +kernel) fastHist179_3_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_3 chol179_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 15 13 12 10 16 2 sl179_3_1 (by decide +kernel) fastHist179_3_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_3 chol179_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 15 13 12 10 18 2 sl179_3_2 (by decide +kernel) fastHist179_3_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_3 chol179_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 15 13 12 10 20 3 sl179_3_3 (by decide +kernel) fastHist179_3_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_3 chol179_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 15 13 12 10 23 6 sl179_3_4 (by decide +kernel) fastHist179_3_4
  have h5 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_3 chol179_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 15 13 12 10 29 2 sl179_3_5 (by decide +kernel) fastHist179_3_5
  have s5 := boxPowSlicesP_singleton_packP (2 ^ 20) 900 q179_3 15 13 12 10 (23 + 6) 29 2 sl179_3_5 rfl h5
  have s4 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_3 15 13 12 10 (20 + 3) 23 6 [2] sl179_3_4 _ rfl h4 s5 (by decide +kernel)
  have s3 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_3 15 13 12 10 (18 + 2) 20 3 [6, 2] sl179_3_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_3 15 13 12 10 (16 + 2) 18 2 [3, 6, 2] sl179_3_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_3 15 13 12 10 (15 + 1) 16 2 [2, 3, 6, 2] sl179_3_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 20) 900 q179_3 q179_3_even 15 13 12 10 [2, 2, 3, 6, 2] (by decide) sl179_3_0 _ sh179_3 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level179
