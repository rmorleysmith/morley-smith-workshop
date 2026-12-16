/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Theta179_0_Def_Raw
import TauTrack.Level179.Theta179_0_Part0_Raw
import TauTrack.Level179.Theta179_0_Part1_Raw
import TauTrack.Level179.Theta179_0_Part2_Raw
import TauTrack.Level179.Theta179_0_Part3_Raw
import TauTrack.Level179.Theta179_0_Part4_Raw

/-!
# Assembled zero-import histogram `hist179_0_of_chol` for level-179 lattice `g179_0` up to `q^900`
-/

namespace TauTrack.Level179

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist179_0_of_chol
    (hchol : ∀ a b c d : Int,
      chol179_0.D * q179_0 a b c d =
        chol179_0.w0 * (a * a) +
        chol179_0.w1 * ((chol179_0.v10 * a + chol179_0.v11 * b) * (chol179_0.v10 * a + chol179_0.v11 * b)) +
        chol179_0.w2 * ((chol179_0.v20 * a + chol179_0.v21 * b + chol179_0.v22 * c) * (chol179_0.v20 * a + chol179_0.v21 * b + chol179_0.v22 * c)) +
        chol179_0.w3 * ((chol179_0.v30 * a + chol179_0.v31 * b + chol179_0.v32 * c + chol179_0.v33 * d) *
                 (chol179_0.v30 * a + chol179_0.v31 * b + chol179_0.v32 * c + chol179_0.v33 * d))) :
    boxPowP (2 ^ 20) 900 q179_0 21 21 6 6 = packP (2 ^ 20) sh179_0 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_0 chol179_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 21 21 6 6 21 1 sl179_0_0 (by decide +kernel) fastHist179_0_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_0 chol179_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 21 21 6 6 22 3 sl179_0_1 (by decide +kernel) fastHist179_0_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_0 chol179_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 21 21 6 6 25 3 sl179_0_2 (by decide +kernel) fastHist179_0_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_0 chol179_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 21 21 6 6 28 4 sl179_0_3 (by decide +kernel) fastHist179_0_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_0 chol179_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 21 21 6 6 32 11 sl179_0_4 (by decide +kernel) fastHist179_0_4
  have s4 := boxPowSlicesP_singleton_packP (2 ^ 20) 900 q179_0 21 21 6 6 (28 + 4) 32 11 sl179_0_4 rfl h4
  have s3 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_0 21 21 6 6 (25 + 3) 28 4 [11] sl179_0_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_0 21 21 6 6 (22 + 3) 25 3 [4, 11] sl179_0_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_0 21 21 6 6 (21 + 1) 22 3 [3, 4, 11] sl179_0_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 20) 900 q179_0 q179_0_even 21 21 6 6 [3, 3, 4, 11] (by decide) sl179_0_0 _ sh179_0 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level179
