/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.HeegnerDenom.PolyTruncPure
import TauTrack.BSDLadder.KroneckerTheta

/-!
# Power-series bridge for `PolyTruncPure` (`TCert`)

Connects `PolyTruncPure`'s zero-import `List Int` truncated arithmetic directly to
`PowerSeries ℤ` (`TCert M f l := ∀ n ≤ M, PowerSeries.coeff n f = getZ l n`).
-/

open PowerSeries

namespace TauTrack.HeegnerDenom.PolyTruncBridge

open TauTrack.HeegnerDenom.PolyTruncPure
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)

/-- `TCert M f l` asserts that the first `M + 1` coefficients of `f ∈ ℤ⟦X⟧` equal `l`. -/
def TCert (M : ℕ) (f : ℤ⟦X⟧) (l : List ℤ) : Prop :=
  ∀ n ≤ M, PowerSeries.coeff n f = getZ l n

theorem TCert.of_agreeTo_zT {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ} (h : AgreeTo M f (zT l)) :
    TCert M f l :=
  fun n hn ↦ h n hn

theorem TCert.of_agreeTo_zN {M : ℕ} {f : ℤ⟦X⟧} {l : List ℕ} (h : AgreeTo M f (zN l)) :
    TCert M f (ofNatList l) := fun n hn ↦ by
  rw [h n hn, getZ_ofNatList]; rfl

theorem TCert.zero (M : ℕ) : TCert M 0 [] := fun n _ ↦ by
  simp [getZ]

theorem TCert.one (M : ℕ) : TCert M 1 [1] := fun n _ ↦ by
  cases n with
  | zero => simp [getZ]
  | succ m => simp [getZ]

theorem TCert.congr {M : ℕ} {f : ℤ⟦X⟧} {l1 l2 : List ℤ}
    (h : TCert M f l1) (heq : eqTruncT (M + 1) l1 l2 = true) :
    TCert M f l2 := fun n hn ↦ by
  rw [h n hn]
  exact eqTruncT_sound (M + 1) l1 l2 heq n (Nat.lt_succ_of_le hn)

theorem TCert.add {M : ℕ} {f g : ℤ⟦X⟧} {l1 l2 : List ℤ}
    (hf : TCert M f l1) (hg : TCert M g l2) :
    TCert M (f + g) (addT (M + 1) l1 l2) := fun n hn ↦ by
  rw [map_add, hf n hn, hg n hn, getZ_addT (M + 1) l1 l2 n (Nat.lt_succ_of_le hn)]

theorem TCert.sub {M : ℕ} {f g : ℤ⟦X⟧} {l1 l2 : List ℤ}
    (hf : TCert M f l1) (hg : TCert M g l2) :
    TCert M (f - g) (subT (M + 1) l1 l2) := fun n hn ↦ by
  rw [map_sub, hf n hn, hg n hn, getZ_subT (M + 1) l1 l2 n (Nat.lt_succ_of_le hn)]

theorem TCert.C_mul {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ} (c : ℤ) (hf : TCert M f l) :
    TCert M (C c * f) (scaleT c (M + 1) l) := fun n hn ↦ by
  rw [coeff_C_mul, hf n hn, getZ_scaleT c (M + 1) l n (Nat.lt_succ_of_le hn)]

theorem TCert.addScale {M : ℕ} {f g : ℤ⟦X⟧} {l1 l2 : List ℤ}
    (c : ℤ) (hf : TCert M f l1) (hg : TCert M g l2) :
    TCert M (C c * f + g) (addScaleT c (M + 1) l1 l2) := fun n hn ↦ by
  rw [map_add, coeff_C_mul, hf n hn, hg n hn,
    getZ_addScaleT c (M + 1) l1 l2 n (Nat.lt_succ_of_le hn)]

private theorem sumRangeInt_eq_finset_sum (f : ℕ → ℤ) :
    ∀ n : ℕ, sumRangeInt f n = ∑ i ∈ Finset.range n, f i
  | 0 => by simp [sumRangeInt]
  | n + 1 => by rw [sumRangeInt, Finset.sum_range_succ, sumRangeInt_eq_finset_sum f n]

theorem TCert.mul {M : ℕ} {f g : ℤ⟦X⟧} {l1 l2 : List ℤ}
    (hf : TCert M f l1) (hg : TCert M g l2) :
    TCert M (f * g) (mulT (M + 1) l1 l2) := fun n hn ↦ by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g),
    getZ_mulT (M + 1) l1 l2 n (Nat.lt_succ_of_le hn), sumRangeInt_eq_finset_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (le_trans hi' hn), hg (n - i) (le_trans (Nat.sub_le n i) hn)]

theorem TCert.pow {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ} (hf : TCert M f l) :
    ∀ e : ℕ, TCert M (f ^ e) (powT (M + 1) l e)
  | 0 => by simpa [powT] using TCert.one M
  | e + 1 => by
    rw [pow_succ, powT]
    exact (TCert.pow hf e).mul hf

theorem TCert.theta {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ} (hf : TCert M f l) :
    TCert M (Szpiro.Cartier.theta f) (thetaT (M + 1) l) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, hf n hn, getZ_thetaT (M + 1) l n (Nat.lt_succ_of_le hn)]

theorem TCert.X_pow_mul {M d : ℕ} {f : ℤ⟦X⟧} {l : List ℤ} (hf : TCert M f l) :
    TCert M (X ^ d * f) (shiftT (M + 1) d l) := fun n hn ↦ by
  rw [getZ_shiftT (M + 1) d l n (Nat.lt_succ_of_le hn)]
  split
  · rename_i hnd
    rw [coeff_X_pow_mul']
    simp [hnd]
  · rename_i hnd
    have hge : d ≤ n := Nat.le_of_not_lt hnd
    rw [coeff_X_pow_mul']
    simp only [hge, ↓reduceIte, hf (n - d) (le_trans (Nat.sub_le n d) hn)]

theorem TCert.coeff_eq_zero {M : ℕ} {f : ℤ⟦X⟧} {l : List ℤ}
    (hf : TCert M f l) (hz : allZeroT (M + 1) l = true) :
    ∀ n ≤ M, PowerSeries.coeff n f = 0 := fun n hn ↦ by
  rw [hf n hn]
  exact allZeroT_sound (M + 1) l hz n (Nat.lt_succ_of_le hn)

end TauTrack.HeegnerDenom.PolyTruncBridge
