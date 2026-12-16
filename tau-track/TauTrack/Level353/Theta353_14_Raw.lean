/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_14_Def_Raw
import TauTrack.Level353.Theta353_14_Part0_Raw
import TauTrack.Level353.Theta353_14_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_14_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_14.D * q353_14 a b c d =
        chol353_14.w0 * (a * a) +
        chol353_14.w1 * ((chol353_14.v10 * a + chol353_14.v11 * b) * (chol353_14.v10 * a + chol353_14.v11 * b)) +
        chol353_14.w2 * ((chol353_14.v20 * a + chol353_14.v21 * b + chol353_14.v22 * c) * (chol353_14.v20 * a + chol353_14.v21 * b + chol353_14.v22 * c)) +
        chol353_14.w3 * ((chol353_14.v30 * a + chol353_14.v31 * b + chol353_14.v32 * c + chol353_14.v33 * d) *
                 (chol353_14.v30 * a + chol353_14.v31 * b + chol353_14.v32 * c + chol353_14.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_14 16 16 4 4 = packP (2 ^ 18) sh353_14 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_14 chol353_14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 4 4 16 1 sl353_14_0 (by decide +kernel) fastHist353_14_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_14 chol353_14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 16 16 4 4 17 16 sl353_14_1 (by decide +kernel) fastHist353_14_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_14 16 16 4 4 (16 + 1) 17 16 sl353_14_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_14 q353_14_even 16 16 4 4 [16] (by decide) sl353_14_0 _ sh353_14 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
