/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.Theta353_19_Def_Raw
import TauTrack.Level353.Theta353_19_Part0_Raw
import TauTrack.Level353.Theta353_19_Part1_Raw

namespace TauTrack.Level353

open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.FastThetaPure

set_option maxRecDepth 200000 in
theorem hist353_19_of_chol
    (hchol : ∀ a b c d : Int,
      chol353_19.D * q353_19 a b c d =
        chol353_19.w0 * (a * a) +
        chol353_19.w1 * ((chol353_19.v10 * a + chol353_19.v11 * b) * (chol353_19.v10 * a + chol353_19.v11 * b)) +
        chol353_19.w2 * ((chol353_19.v20 * a + chol353_19.v21 * b + chol353_19.v22 * c) * (chol353_19.v20 * a + chol353_19.v21 * b + chol353_19.v22 * c)) +
        chol353_19.w3 * ((chol353_19.v30 * a + chol353_19.v31 * b + chol353_19.v32 * c + chol353_19.v33 * d) *
                 (chol353_19.v30 * a + chol353_19.v31 * b + chol353_19.v32 * c + chol353_19.v33 * d))) :
    boxPowP (2 ^ 18) 591 q353_19 24 7 5 4 = packP (2 ^ 18) sh353_19 := by
  have h0 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_19 chol353_19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 24 7 5 4 24 1 sl353_19_0 (by decide +kernel) fastHist353_19_0
  have h1 := boxPowSliceP_eq_packP_of_boxB64SliceP 18 10 591 (by decide) (by decide) q353_19 chol353_19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hchol 24 7 5 4 25 24 sl353_19_1 (by decide +kernel) fastHist353_19_1
  have s1 := boxPowSlicesP_singleton_packP (2 ^ 18) 591 q353_19 24 7 5 4 (24 + 1) 25 24 sl353_19_1 rfl h1
  exact boxPowP_eq_packP_of_even_parts (2 ^ 18) 591 q353_19 q353_19_even 24 7 5 4 [24] (by decide) sl353_19_0 _ sh353_19 h0 s1 (by decide +kernel) (by decide +kernel)

end TauTrack.Level353
