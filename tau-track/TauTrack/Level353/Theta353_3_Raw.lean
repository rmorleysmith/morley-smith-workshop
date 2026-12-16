/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_3_Def_Raw
import TauTrack.Level353.Theta353_3_Part0_Raw
import TauTrack.Level353.Theta353_3_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_3_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_3.D * q353_3 a b c d =
        chol353_3.w0 * (a * a) +
        chol353_3.w1 * ((chol353_3.v10 * a + chol353_3.v11 * b) * (chol353_3.v10 * a + chol353_3.v11 * b)) +
        chol353_3.w2 * ((chol353_3.v20 * a + chol353_3.v21 * b + chol353_3.v22 * c) * (chol353_3.v20 * a + chol353_3.v21 * b + chol353_3.v22 * c)) +
        chol353_3.w3 * ((chol353_3.v30 * a + chol353_3.v31 * b + chol353_3.v32 * c + chol353_3.v33 * d) *
                 (chol353_3.v30 * a + chol353_3.v31 * b + chol353_3.v32 * c + chol353_3.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_3 10 10 7 7 = packP (2 ^ 18) sh353_3 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_3 chol353_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 10 10 7 7 10 1 sl353_3_0 (by decide +kernel) fastHist353_3_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_3 chol353_3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 10 10 7 7 11 10 sl353_3_1 (by decide +kernel) fastHist353_3_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_3 10 10 7 7 (10 + 1) 11 10 sl353_3_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_3 q353_3_even 10 10 7 7 [10] (by decide) sl353_3_0 _ sh353_3 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
