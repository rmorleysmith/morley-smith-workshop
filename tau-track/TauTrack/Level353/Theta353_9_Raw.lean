/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_9_Def_Raw
import TauTrack.Level353.Theta353_9_Part0_Raw
import TauTrack.Level353.Theta353_9_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_9_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_9.D * q353_9 a b c d =
        chol353_9.w0 * (a * a) +
        chol353_9.w1 * ((chol353_9.v10 * a + chol353_9.v11 * b) * (chol353_9.v10 * a + chol353_9.v11 * b)) +
        chol353_9.w2 * ((chol353_9.v20 * a + chol353_9.v21 * b + chol353_9.v22 * c) * (chol353_9.v20 * a + chol353_9.v21 * b + chol353_9.v22 * c)) +
        chol353_9.w3 * ((chol353_9.v30 * a + chol353_9.v31 * b + chol353_9.v32 * c + chol353_9.v33 * d) *
                 (chol353_9.v30 * a + chol353_9.v31 * b + chol353_9.v32 * c + chol353_9.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_9 12 12 5 5 = packP (2 ^ 18) sh353_9 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_9 chol353_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 12 12 5 5 12 1 sl353_9_0 (by decide +kernel) fastHist353_9_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_9 chol353_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 12 12 5 5 13 12 sl353_9_1 (by decide +kernel) fastHist353_9_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_9 12 12 5 5 (12 + 1) 13 12 sl353_9_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_9 q353_9_even 12 12 5 5 [12] (by decide) sl353_9_0 _ sh353_9 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
