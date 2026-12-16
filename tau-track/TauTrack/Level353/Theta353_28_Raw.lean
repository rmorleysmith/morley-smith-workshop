/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_28_Def_Raw
import TauTrack.Level353.Theta353_28_Part0_Raw
import TauTrack.Level353.Theta353_28_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_28_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_28.D * q353_28 a b c d =
        chol353_28.w0 * (a * a) +
        chol353_28.w1 * ((chol353_28.v10 * a + chol353_28.v11 * b) * (chol353_28.v10 * a + chol353_28.v11 * b)) +
        chol353_28.w2 * ((chol353_28.v20 * a + chol353_28.v21 * b + chol353_28.v22 * c) * (chol353_28.v20 * a + chol353_28.v21 * b + chol353_28.v22 * c)) +
        chol353_28.w3 * ((chol353_28.v30 * a + chol353_28.v31 * b + chol353_28.v32 * c + chol353_28.v33 * d) *
                 (chol353_28.v30 * a + chol353_28.v31 * b + chol353_28.v32 * c + chol353_28.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_28 10 10 8 4 = packP (2 ^ 18) sh353_28 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_28 chol353_28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 10 10 8 4 10 1 sl353_28_0 (by decide +kernel) fastHist353_28_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_28 chol353_28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 10 10 8 4 11 10 sl353_28_1 (by decide +kernel) fastHist353_28_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_28 10 10 8 4 (10 + 1) 11 10 sl353_28_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_28 q353_28_even 10 10 8 4 [10] (by decide) sl353_28_0 _ sh353_28 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
