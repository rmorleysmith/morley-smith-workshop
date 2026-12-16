/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Theta179_1_Def_Raw
import TauTrack.Level179.Theta179_1_Part0_Raw
import TauTrack.Level179.Theta179_1_Part1_Raw
import TauTrack.Level179.Theta179_1_Part2_Raw
import TauTrack.Level179.Theta179_1_Part3_Raw
import TauTrack.Level179.Theta179_1_Part4_Raw

/-!
# Assembled zero-import histogram `hist179_1_of_chol` for level-179 lattice `g179_1` up to `q^900`
-/

namespace TauTrack.Level179

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist179_1_of_chol
    (hchol : ∀ a b c d : Int,
      chol179_1.D * q179_1 a b c d =
        chol179_1.w0 * (a * a) +
        chol179_1.w1 * ((chol179_1.v10 * a + chol179_1.v11 * b) * (chol179_1.v10 * a + chol179_1.v11 * b)) +
        chol179_1.w2 * ((chol179_1.v20 * a + chol179_1.v21 * b + chol179_1.v22 * c) * (chol179_1.v20 * a + chol179_1.v21 * b + chol179_1.v22 * c)) +
        chol179_1.w3 * ((chol179_1.v30 * a + chol179_1.v31 * b + chol179_1.v32 * c + chol179_1.v33 * d) *
                 (chol179_1.v30 * a + chol179_1.v31 * b + chol179_1.v32 * c + chol179_1.v33 * d))) :
    boxPowP (2 ^ 20) 900 q179_1 30 15 8 4 = packP (2 ^ 20) sh179_1 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_1 chol179_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 30 15 8 4 30 1 sl179_1_0 (by decide +kernel) fastHist179_1_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_1 chol179_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 30 15 8 4 31 4 sl179_1_1 (by decide +kernel) fastHist179_1_1
  have h2 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_1 chol179_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 30 15 8 4 35 5 sl179_1_2 (by decide +kernel) fastHist179_1_2
  have h3 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_1 chol179_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 30 15 8 4 40 6 sl179_1_3 (by decide +kernel) fastHist179_1_3
  have h4 := boxPowSliceP_eq_packP_of_boxB64SliceP 20 15 900 (by decide) (by decide) q179_1 chol179_1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 30 15 8 4 46 15 sl179_1_4 (by decide +kernel) fastHist179_1_4
  have s4 := boxPowSlicesP_singleton_packP (2 ^ 20) 900 q179_1 30 15 8 4 (40 + 6) 46 15 sl179_1_4 rfl h4
  have s3 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_1 30 15 8 4 (35 + 5) 40 6 [15] sl179_1_3 _ rfl h3 s4 (by decide +kernel)
  have s2 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_1 30 15 8 4 (31 + 4) 35 5 [6, 15] sl179_1_2 _ rfl h2 s3 (by decide +kernel)
  have s1 := boxPowSlicesP_cons_packP (2 ^ 20) 900 q179_1 30 15 8 4 (30 + 1) 31 4 [5, 6, 15] sl179_1_1 _ rfl h1 s2 (by decide +kernel)
  exact boxPowP_eq_packP_of_even_parts (2 ^ 20) 900 q179_1 q179_1_even 30 15 8 4 [4, 5, 6, 15] (by decide) sl179_1_0 _ sh179_1 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level179
