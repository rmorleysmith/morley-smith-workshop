/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_11_Def_Raw
import TauTrack.Level353.Theta353_11_Part0_Raw
import TauTrack.Level353.Theta353_11_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_11_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_11.D * q353_11 a b c d =
        chol353_11.w0 * (a * a) +
        chol353_11.w1 * ((chol353_11.v10 * a + chol353_11.v11 * b) * (chol353_11.v10 * a + chol353_11.v11 * b)) +
        chol353_11.w2 * ((chol353_11.v20 * a + chol353_11.v21 * b + chol353_11.v22 * c) * (chol353_11.v20 * a + chol353_11.v21 * b + chol353_11.v22 * c)) +
        chol353_11.w3 * ((chol353_11.v30 * a + chol353_11.v31 * b + chol353_11.v32 * c + chol353_11.v33 * d) *
                 (chol353_11.v30 * a + chol353_11.v31 * b + chol353_11.v32 * c + chol353_11.v33 * d))) :
    boxPowP (2 ^ 19) 591 q353_11 12 10 8 8 = packP (2 ^ 19) sh353_11 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 19 10 591 (by decide) (by decide) q353_11 chol353_11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 12 10 8 8 12 1 sl353_11_0 (by decide +kernel) fastHist353_11_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 19 10 591 (by decide) (by decide) q353_11 chol353_11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 12 10 8 8 13 12 sl353_11_1 (by decide +kernel) fastHist353_11_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 19) 591 q353_11 12 10 8 8 (12 + 1) 13 12 sl353_11_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 19) 591 q353_11 q353_11_even 12 10 8 8 [12] (by decide) sl353_11_0 _ sh353_11 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
