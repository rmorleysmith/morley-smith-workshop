/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_10_Def_Raw
import TauTrack.Level353.Theta353_10_Part0_Raw
import TauTrack.Level353.Theta353_10_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_10_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_10.D * q353_10 a b c d =
        chol353_10.w0 * (a * a) +
        chol353_10.w1 * ((chol353_10.v10 * a + chol353_10.v11 * b) * (chol353_10.v10 * a + chol353_10.v11 * b)) +
        chol353_10.w2 * ((chol353_10.v20 * a + chol353_10.v21 * b + chol353_10.v22 * c) * (chol353_10.v20 * a + chol353_10.v21 * b + chol353_10.v22 * c)) +
        chol353_10.w3 * ((chol353_10.v30 * a + chol353_10.v31 * b + chol353_10.v32 * c + chol353_10.v33 * d) *
                 (chol353_10.v30 * a + chol353_10.v31 * b + chol353_10.v32 * c + chol353_10.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_10 11 11 6 6 = packP (2 ^ 18) sh353_10 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_10 chol353_10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 11 11 6 6 11 1 sl353_10_0 (by decide +kernel) fastHist353_10_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_10 chol353_10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 11 11 6 6 12 11 sl353_10_1 (by decide +kernel) fastHist353_10_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_10 11 11 6 6 (11 + 1) 12 11 sl353_10_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_10 q353_10_even 11 11 6 6 [11] (by decide) sl353_10_0 _ sh353_10 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
