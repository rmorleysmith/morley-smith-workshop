/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_25_Def_Raw
import TauTrack.Level353.Theta353_25_Part0_Raw
import TauTrack.Level353.Theta353_25_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_25_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_25.D * q353_25 a b c d =
        chol353_25.w0 * (a * a) +
        chol353_25.w1 * ((chol353_25.v10 * a + chol353_25.v11 * b) * (chol353_25.v10 * a + chol353_25.v11 * b)) +
        chol353_25.w2 * ((chol353_25.v20 * a + chol353_25.v21 * b + chol353_25.v22 * c) * (chol353_25.v20 * a + chol353_25.v21 * b + chol353_25.v22 * c)) +
        chol353_25.w3 * ((chol353_25.v30 * a + chol353_25.v31 * b + chol353_25.v32 * c + chol353_25.v33 * d) *
                 (chol353_25.v30 * a + chol353_25.v31 * b + chol353_25.v32 * c + chol353_25.v33 * d))) :
    boxPowP (2 ^ 17) 591 q353_25 9 8 8 5 = packP (2 ^ 17) sh353_25 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 17 10 591 (by decide) (by decide) q353_25 chol353_25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 9 8 8 5 9 1 sl353_25_0 (by decide +kernel) fastHist353_25_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 17 10 591 (by decide) (by decide) q353_25 chol353_25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 9 8 8 5 10 9 sl353_25_1 (by decide +kernel) fastHist353_25_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 17) 591 q353_25 9 8 8 5 (9 + 1) 10 9 sl353_25_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 17) 591 q353_25 q353_25_even 9 8 8 5 [9] (by decide) sl353_25_0 _ sh353_25 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
