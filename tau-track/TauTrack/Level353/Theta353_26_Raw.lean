/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_26_Def_Raw
import TauTrack.Level353.Theta353_26_Part0_Raw
import TauTrack.Level353.Theta353_26_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_26_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_26.D * q353_26 a b c d =
        chol353_26.w0 * (a * a) +
        chol353_26.w1 * ((chol353_26.v10 * a + chol353_26.v11 * b) * (chol353_26.v10 * a + chol353_26.v11 * b)) +
        chol353_26.w2 * ((chol353_26.v20 * a + chol353_26.v21 * b + chol353_26.v22 * c) * (chol353_26.v20 * a + chol353_26.v21 * b + chol353_26.v22 * c)) +
        chol353_26.w3 * ((chol353_26.v30 * a + chol353_26.v31 * b + chol353_26.v32 * c + chol353_26.v33 * d) *
                 (chol353_26.v30 * a + chol353_26.v31 * b + chol353_26.v32 * c + chol353_26.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_26 10 9 8 6 = packP (2 ^ 18) sh353_26 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_26 chol353_26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 10 9 8 6 10 1 sl353_26_0 (by decide +kernel) fastHist353_26_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_26 chol353_26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 10 9 8 6 11 10 sl353_26_1 (by decide +kernel) fastHist353_26_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_26 10 9 8 6 (10 + 1) 11 10 sl353_26_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_26 q353_26_even 10 9 8 6 [10] (by decide) sl353_26_0 _ sh353_26 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
