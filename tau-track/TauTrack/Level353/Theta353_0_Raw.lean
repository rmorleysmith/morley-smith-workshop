/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_0_Def_Raw
import TauTrack.Level353.Theta353_0_Part0_Raw
import TauTrack.Level353.Theta353_0_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_0_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_0.D * q353_0 a b c d =
        chol353_0.w0 * (a * a) +
        chol353_0.w1 * ((chol353_0.v10 * a + chol353_0.v11 * b) * (chol353_0.v10 * a + chol353_0.v11 * b)) +
        chol353_0.w2 * ((chol353_0.v20 * a + chol353_0.v21 * b + chol353_0.v22 * c) * (chol353_0.v20 * a + chol353_0.v21 * b + chol353_0.v22 * c)) +
        chol353_0.w3 * ((chol353_0.v30 * a + chol353_0.v31 * b + chol353_0.v32 * c + chol353_0.v33 * d) *
                 (chol353_0.v30 * a + chol353_0.v31 * b + chol353_0.v32 * c + chol353_0.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_0 28 28 2 2 = packP (2 ^ 18) sh353_0 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_0 chol353_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 28 28 2 2 28 1 sl353_0_0 (by decide +kernel) fastHist353_0_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_0 chol353_0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 28 28 2 2 29 28 sl353_0_1 (by decide +kernel) fastHist353_0_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_0 28 28 2 2 (28 + 1) 29 28 sl353_0_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_0 q353_0_even 28 28 2 2 [28] (by decide) sl353_0_0 _ sh353_0 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
