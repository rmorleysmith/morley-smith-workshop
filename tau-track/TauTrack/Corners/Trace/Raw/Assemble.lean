/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.BoxSlicePure

/-!
# Assembling a packed histogram from its slices, without re-evaluation

`BoxSlicePure.boxPowP_eq_even_slicesP` splits the packed histogram `boxPowP` of an even form into the
`a = 0` slice and twice the slices `a ∈ [1, b0]`; each slice is one `decide +kernel`. This file joins
the slice certificates through lemmas proved once with variables, so that the kernel, when it checks
an instance with numerals, compares only syntactically equal terms or numerals and never evaluates a
slice a second time (a `simp`-based assembly can lead the kernel to unfold `Nat.add` of two slices,
which re-evaluates them).

* `slicesP_one`, `slicesP_cons`: the slices `lo, lo + len, …` with known histograms `l₁, l₂, …` sum
  to `packP B (l₁ + l₂ + …)` (pointwise sums of the lists).
* `boxPowP_eq_of_even_cert`: **the full histogram** from the `a = 0` slice and the positive slices.
-/

namespace TauTrack.Corners.Trace.Raw

open TauTrack.HeegnerDenom.BoxSlicePure

theorem slicesP_one {B N : Nat} {f : Int → Int → Int → Int → Int} {b0 b1 b2 b3 lo len : Nat}
    {l : List Nat} (h : boxPowSliceP B N f b0 b1 b2 b3 lo len = packP B l) :
    boxPowSlicesP B N f b0 b1 b2 b3 lo [len] = packP B l := by
  show boxPowSliceP B N f b0 b1 b2 b3 lo len + 0 = packP B l
  rw [Nat.add_zero, h]

theorem slicesP_cons {B N : Nat} {f : Int → Int → Int → Int → Int} {b0 b1 b2 b3 lo len : Nat}
    {rest : List Nat} {l₁ l₂ : List Nat} (h₁ : boxPowSliceP B N f b0 b1 b2 b3 lo len = packP B l₁)
    (h₂ : boxPowSlicesP B N f b0 b1 b2 b3 (lo + len) rest = packP B l₂)
    (hlen : l₁.length = l₂.length) :
    boxPowSlicesP B N f b0 b1 b2 b3 lo (len :: rest) = packP B (List.zipWith (· + ·) l₁ l₂) := by
  show boxPowSliceP B N f b0 b1 b2 b3 lo len + boxPowSlicesP B N f b0 b1 b2 b3 (lo + len) rest = _
  rw [h₁, h₂, packP_add B l₁ l₂ hlen]

/-- **The packed histogram of an even form from its slices.** -/
theorem boxPowP_eq_of_even_cert {B N : Nat} {f : Int → Int → Int → Int → Int}
    (heven : ∀ a b c d, f (-a) (-b) (-c) (-d) = f a b c d) {b0 b1 b2 b3 : Nat} {ls : List Nat}
    (hls : ls.sum = b0) {l₀ lr sh : List Nat}
    (h₀ : boxPowSliceP B N f b0 b1 b2 b3 b0 1 = packP B l₀)
    (hr : boxPowSlicesP B N f b0 b1 b2 b3 (b0 + 1) ls = packP B lr)
    (hlen : l₀.length = lr.length)
    (hsh : List.zipWith (· + ·) l₀ (lr.map (2 * ·)) = sh) :
    boxPowP B N f b0 b1 b2 b3 = packP B sh := by
  rw [boxPowP_eq_even_slicesP B N f heven b0 b1 b2 b3 ls hls, h₀, hr, mul_packP,
    packP_add B l₀ _ (by rw [List.length_map]; exact hlen), hsh]

end TauTrack.Corners.Trace.Raw
