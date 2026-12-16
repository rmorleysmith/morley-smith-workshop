/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_22_Def_Raw
import TauTrack.Level353.Theta353_22_Part0_Raw
import TauTrack.Level353.Theta353_22_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_22_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_22.D * q353_22 a b c d =
        chol353_22.w0 * (a * a) +
        chol353_22.w1 * ((chol353_22.v10 * a + chol353_22.v11 * b) * (chol353_22.v10 * a + chol353_22.v11 * b)) +
        chol353_22.w2 * ((chol353_22.v20 * a + chol353_22.v21 * b + chol353_22.v22 * c) * (chol353_22.v20 * a + chol353_22.v21 * b + chol353_22.v22 * c)) +
        chol353_22.w3 * ((chol353_22.v30 * a + chol353_22.v31 * b + chol353_22.v32 * c + chol353_22.v33 * d) *
                 (chol353_22.v30 * a + chol353_22.v31 * b + chol353_22.v32 * c + chol353_22.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_22 12 7 7 6 = packP (2 ^ 18) sh353_22 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_22 chol353_22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 12 7 7 6 12 1 sl353_22_0 (by decide +kernel) fastHist353_22_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_22 chol353_22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 12 7 7 6 13 12 sl353_22_1 (by decide +kernel) fastHist353_22_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_22 12 7 7 6 (12 + 1) 13 12 sl353_22_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_22 q353_22_even 12 7 7 6 [12] (by decide) sl353_22_0 _ sh353_22 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
