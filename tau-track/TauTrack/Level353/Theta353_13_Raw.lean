/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_13_Def_Raw
import TauTrack.Level353.Theta353_13_Part0_Raw
import TauTrack.Level353.Theta353_13_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_13_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_13.D * q353_13 a b c d =
        chol353_13.w0 * (a * a) +
        chol353_13.w1 * ((chol353_13.v10 * a + chol353_13.v11 * b) * (chol353_13.v10 * a + chol353_13.v11 * b)) +
        chol353_13.w2 * ((chol353_13.v20 * a + chol353_13.v21 * b + chol353_13.v22 * c) * (chol353_13.v20 * a + chol353_13.v21 * b + chol353_13.v22 * c)) +
        chol353_13.w3 * ((chol353_13.v30 * a + chol353_13.v31 * b + chol353_13.v32 * c + chol353_13.v33 * d) *
                 (chol353_13.v30 * a + chol353_13.v31 * b + chol353_13.v32 * c + chol353_13.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_13 8 8 8 8 = packP (2 ^ 18) sh353_13 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_13 chol353_13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 8 8 8 8 8 1 sl353_13_0 (by decide +kernel) fastHist353_13_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_13 chol353_13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 8 8 8 8 9 8 sl353_13_1 (by decide +kernel) fastHist353_13_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_13 8 8 8 8 (8 + 1) 9 8 sl353_13_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_13 q353_13_even 8 8 8 8 [8] (by decide) sl353_13_0 _ sh353_13 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
