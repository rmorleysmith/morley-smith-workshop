/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_29_Def_Raw
import TauTrack.Level353.Theta353_29_Part0_Raw
import TauTrack.Level353.Theta353_29_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_29_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_29.D * q353_29 a b c d =
        chol353_29.w0 * (a * a) +
        chol353_29.w1 * ((chol353_29.v10 * a + chol353_29.v11 * b) * (chol353_29.v10 * a + chol353_29.v11 * b)) +
        chol353_29.w2 * ((chol353_29.v20 * a + chol353_29.v21 * b + chol353_29.v22 * c) * (chol353_29.v20 * a + chol353_29.v21 * b + chol353_29.v22 * c)) +
        chol353_29.w3 * ((chol353_29.v30 * a + chol353_29.v31 * b + chol353_29.v32 * c + chol353_29.v33 * d) *
                 (chol353_29.v30 * a + chol353_29.v31 * b + chol353_29.v32 * c + chol353_29.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_29 10 10 6 6 = packP (2 ^ 18) sh353_29 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_29 chol353_29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 10 10 6 6 10 1 sl353_29_0 (by decide +kernel) fastHist353_29_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_29 chol353_29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 10 10 6 6 11 10 sl353_29_1 (by decide +kernel) fastHist353_29_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_29 10 10 6 6 (10 + 1) 11 10 sl353_29_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_29 q353_29_even 10 10 6 6 [10] (by decide) sl353_29_0 _ sh353_29 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
