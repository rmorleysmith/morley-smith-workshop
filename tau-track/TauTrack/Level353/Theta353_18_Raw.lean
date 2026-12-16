/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_18_Def_Raw
import TauTrack.Level353.Theta353_18_Part0_Raw
import TauTrack.Level353.Theta353_18_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_18_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_18.D * q353_18 a b c d =
        chol353_18.w0 * (a * a) +
        chol353_18.w1 * ((chol353_18.v10 * a + chol353_18.v11 * b) * (chol353_18.v10 * a + chol353_18.v11 * b)) +
        chol353_18.w2 * ((chol353_18.v20 * a + chol353_18.v21 * b + chol353_18.v22 * c) * (chol353_18.v20 * a + chol353_18.v21 * b + chol353_18.v22 * c)) +
        chol353_18.w3 * ((chol353_18.v30 * a + chol353_18.v31 * b + chol353_18.v32 * c + chol353_18.v33 * d) *
                 (chol353_18.v30 * a + chol353_18.v31 * b + chol353_18.v32 * c + chol353_18.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_18 9 9 7 7 = packP (2 ^ 18) sh353_18 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_18 chol353_18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 9 9 7 7 9 1 sl353_18_0 (by decide +kernel) fastHist353_18_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_18 chol353_18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 9 9 7 7 10 9 sl353_18_1 (by decide +kernel) fastHist353_18_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_18 9 9 7 7 (9 + 1) 10 9 sl353_18_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_18 q353_18_even 9 9 7 7 [9] (by decide) sl353_18_0 _ sh353_18 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
