/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_17_Def_Raw
import TauTrack.Level353.Theta353_17_Part0_Raw
import TauTrack.Level353.Theta353_17_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_17_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_17.D * q353_17 a b c d =
        chol353_17.w0 * (a * a) +
        chol353_17.w1 * ((chol353_17.v10 * a + chol353_17.v11 * b) * (chol353_17.v10 * a + chol353_17.v11 * b)) +
        chol353_17.w2 * ((chol353_17.v20 * a + chol353_17.v21 * b + chol353_17.v22 * c) * (chol353_17.v20 * a + chol353_17.v21 * b + chol353_17.v22 * c)) +
        chol353_17.w3 * ((chol353_17.v30 * a + chol353_17.v31 * b + chol353_17.v32 * c + chol353_17.v33 * d) *
                 (chol353_17.v30 * a + chol353_17.v31 * b + chol353_17.v32 * c + chol353_17.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_17 11 11 6 6 = packP (2 ^ 18) sh353_17 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_17 chol353_17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 11 11 6 6 11 1 sl353_17_0 (by decide +kernel) fastHist353_17_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_17 chol353_17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 11 11 6 6 12 11 sl353_17_1 (by decide +kernel) fastHist353_17_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_17 11 11 6 6 (11 + 1) 12 11 sl353_17_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_17 q353_17_even 11 11 6 6 [11] (by decide) sl353_17_0 _ sh353_17 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
