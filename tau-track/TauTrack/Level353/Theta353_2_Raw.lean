/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_2_Def_Raw
import TauTrack.Level353.Theta353_2_Part0_Raw
import TauTrack.Level353.Theta353_2_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_2_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_2.D * q353_2 a b c d =
        chol353_2.w0 * (a * a) +
        chol353_2.w1 * ((chol353_2.v10 * a + chol353_2.v11 * b) * (chol353_2.v10 * a + chol353_2.v11 * b)) +
        chol353_2.w2 * ((chol353_2.v20 * a + chol353_2.v21 * b + chol353_2.v22 * c) * (chol353_2.v20 * a + chol353_2.v21 * b + chol353_2.v22 * c)) +
        chol353_2.w3 * ((chol353_2.v30 * a + chol353_2.v31 * b + chol353_2.v32 * c + chol353_2.v33 * d) *
                 (chol353_2.v30 * a + chol353_2.v31 * b + chol353_2.v32 * c + chol353_2.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_2 14 14 5 5 = packP (2 ^ 18) sh353_2 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_2 chol353_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 14 14 5 5 14 1 sl353_2_0 (by decide +kernel) fastHist353_2_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_2 chol353_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 14 14 5 5 15 14 sl353_2_1 (by decide +kernel) fastHist353_2_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_2 14 14 5 5 (14 + 1) 15 14 sl353_2_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_2 q353_2_even 14 14 5 5 [14] (by decide) sl353_2_0 _ sh353_2 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
