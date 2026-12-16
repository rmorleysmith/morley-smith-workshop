/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_6_Def_Raw
import TauTrack.Level353.Theta353_6_Part0_Raw
import TauTrack.Level353.Theta353_6_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_6_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_6.D * q353_6 a b c d =
        chol353_6.w0 * (a * a) +
        chol353_6.w1 * ((chol353_6.v10 * a + chol353_6.v11 * b) * (chol353_6.v10 * a + chol353_6.v11 * b)) +
        chol353_6.w2 * ((chol353_6.v20 * a + chol353_6.v21 * b + chol353_6.v22 * c) * (chol353_6.v20 * a + chol353_6.v21 * b + chol353_6.v22 * c)) +
        chol353_6.w3 * ((chol353_6.v30 * a + chol353_6.v31 * b + chol353_6.v32 * c + chol353_6.v33 * d) *
                 (chol353_6.v30 * a + chol353_6.v31 * b + chol353_6.v32 * c + chol353_6.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_6 9 9 8 8 = packP (2 ^ 18) sh353_6 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_6 chol353_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 9 9 8 8 9 1 sl353_6_0 (by decide +kernel) fastHist353_6_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_6 chol353_6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 9 9 8 8 10 9 sl353_6_1 (by decide +kernel) fastHist353_6_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_6 9 9 8 8 (9 + 1) 10 9 sl353_6_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_6 q353_6_even 9 9 8 8 [9] (by decide) sl353_6_0 _ sh353_6 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
