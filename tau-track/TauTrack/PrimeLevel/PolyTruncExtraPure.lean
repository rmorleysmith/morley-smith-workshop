/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.HeegnerDenom.PolyTruncPure

/-!
# Zero-import extensions of `PolyTruncPure`: `negT`, `expandT`, `slicePartT`, `heckeProd{2,3,5}T`

Pure `Init` linear-time truncated `ℤ⟦X⟧ / (X^k)` operations for `PowerSeries.expand ℓ`,
mod-`ℓ` residue slices, and the `T_2`, `T_3`, `T_5` Hecke-product polynomials, enabling
zero-import `_Raw.lean` certificates for all 4 T018 chart types (`wt4_fricke`, `wt2_hecke2`,
`wt2_hecke3`, `wt2_hecke5`) with no Mathlib/TauCeti overhead.
-/

namespace TauTrack.PrimeLevel.PolyTruncExtraPure

open TauTrack.HeegnerDenom.PolyTruncPure

/-- Truncated negation `-a` up to length `k`. -/
def negT : Nat → List Int → List Int
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => (-x) :: negT k xs

theorem getZ_negT : ∀ (k : Nat) (a : List Int) (n : Nat), n < k →
    getZ (negT k a) n = -getZ a n := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro a n hn
    cases a with
    | nil => simp [negT]
    | cons x xs =>
      cases n with
      | zero => rfl
      | succ m => exact ih xs m (by omega)

/-- Helper: `getZ (l.drop r) n = getZ l (r + n)`. -/
theorem getZ_drop : ∀ (r : Nat) (l : List Int) (n : Nat),
    getZ (l.drop r) n = getZ l (r + n) := by
  intro r
  induction r with
  | zero => intro l n; simp
  | succ r ih =>
    intro l n
    cases l with
    | nil => simp [getZ]
    | cons x xs =>
      rw [List.drop_succ_cons, ih xs n]
      have h1 : r + 1 + n = (r + n) + 1 := by omega
      rw [h1, getZ_cons_succ]

/-- Extract every `ℓ`-th element `[a[0], a[ℓ], a[2ℓ], …]` up to length `k` (`ℓ ≥ 1`). -/
def strideT (ℓ : Nat) : Nat → List Int → List Int
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => x :: strideT ℓ k (xs.drop (ℓ - 1))

theorem getZ_strideT (ℓ : Nat) (hℓ : 0 < ℓ) : ∀ (k : Nat) (a : List Int) (n : Nat), n < k →
    getZ (strideT ℓ k a) n = getZ a (ℓ * n) := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro a n hn
    cases a with
    | nil => simp [strideT]
    | cons x xs =>
      cases n with
      | zero => simp [strideT]
      | succ m =>
        rw [strideT, getZ_cons_succ, ih (xs.drop (ℓ - 1)) m (by omega), getZ_drop]
        have h1 : ℓ * (m + 1) = (ℓ - 1 + ℓ * m) + 1 := by rw [Nat.mul_succ]; omega
        rw [h1, getZ_cons_succ]

/-- Residue slice `[a[r], a[ℓ + r], a[2ℓ + r], …]` up to length `k` (`ℓ ≥ 1`). -/
def slicePartT (ℓ r k : Nat) (a : List Int) : List Int :=
  strideT ℓ k (a.drop r)

theorem getZ_slicePartT (ℓ r k : Nat) (hℓ : 0 < ℓ) (a : List Int) (n : Nat) (hn : n < k) :
    getZ (slicePartT ℓ r k a) n = getZ a (ℓ * n + r) := by
  rw [slicePartT, getZ_strideT ℓ hℓ k (a.drop r) n hn, getZ_drop, Nat.add_comm]

/-- Helper for `expandT`: inserts `ℓm1` zeros between successive elements of `a`, truncated to `k`. -/
def expandTGo (ℓm1 : Nat) : Nat → List Int → List Int
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs =>
      if k ≤ ℓm1 then
        x :: List.replicate k 0
      else
        x :: (List.replicate ℓm1 0 ++ expandTGo ℓm1 (k - ℓm1) xs)

theorem getZ_append (l₁ l₂ : List Int) (n : Nat) :
    getZ (l₁ ++ l₂) n = if n < l₁.length then getZ l₁ n else getZ l₂ (n - l₁.length) := by
  simp only [getZ, List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem getZ_replicate_zero (m n : Nat) : getZ (List.replicate m (0 : Int)) n = 0 := by
  simp only [getZ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem getZ_expandTGo (ℓm1 : Nat) : ∀ (k : Nat) (a : List Int) (n : Nat), n < k →
    getZ (expandTGo ℓm1 k a) n =
      if (ℓm1 + 1) ∣ n then getZ a (n / (ℓm1 + 1)) else 0 :=
  fun k ↦ Nat.strongRecOn k fun k ih a n hn ↦ by
    cases k with
    | zero => omega
    | succ k' =>
      cases a with
      | nil =>
        simp only [expandTGo, getZ_nil]
        split <;> rfl
      | cons x xs =>
        unfold expandTGo
        split
        · rename_i hkle
          cases n with
          | zero => simp
          | succ m =>
            rw [getZ_cons_succ, getZ_replicate_zero]
            have hndvd : ¬ (ℓm1 + 1) ∣ (m + 1) := by
              intro hdvd
              have hle := Nat.le_of_dvd (Nat.succ_pos m) hdvd
              omega
            simp [hndvd]
        · rename_i hkgt
          cases n with
          | zero => simp
          | succ m =>
            rw [getZ_cons_succ, getZ_append, List.length_replicate]
            split
            · rename_i hmlt
              rw [getZ_replicate_zero]
              have hndvd : ¬ (ℓm1 + 1) ∣ (m + 1) := by
                intro hdvd
                have hle := Nat.le_of_dvd (Nat.succ_pos m) hdvd
                omega
              simp [hndvd]
            · rename_i hmge
              have hlt_k : k' - ℓm1 < k' + 1 := by omega
              have hlt_m : m - ℓm1 < k' - ℓm1 := by omega
              rw [ih (k' - ℓm1) hlt_k xs (m - ℓm1) hlt_m]
              have hdvd_iff : (ℓm1 + 1) ∣ (m - ℓm1) ↔ (ℓm1 + 1) ∣ (m + 1) := by
                have hsub : m + 1 = (m - ℓm1) + (ℓm1 + 1) := by omega
                rw [hsub]
                exact (Nat.dvd_add_left (Nat.dvd_refl (ℓm1 + 1))).symm
              by_cases hd : (ℓm1 + 1) ∣ (m + 1)
              · have hd' : (ℓm1 + 1) ∣ (m - ℓm1) := hdvd_iff.mpr hd
                simp only [hd, hd', ↓reduceIte]
                have hdiv : (m + 1) / (ℓm1 + 1) = (m - ℓm1) / (ℓm1 + 1) + 1 := by
                  have hsub : m + 1 = (m - ℓm1) + (ℓm1 + 1) := by omega
                  rw [hsub, Nat.add_div_right _ (Nat.succ_pos ℓm1)]
                rw [hdiv, getZ_cons_succ]
              · have hd' : ¬ (ℓm1 + 1) ∣ (m - ℓm1) := fun h ↦ hd (hdvd_iff.mp h)
                simp [hd, hd']

/-- Truncated expansion `f(X^ℓ) mod X^k` (`ℓ ≥ 1`). -/
def expandT (ℓ k : Nat) (a : List Int) : List Int :=
  expandTGo (ℓ - 1) k a

theorem getZ_expandT (ℓ k : Nat) (hℓ : 0 < ℓ) (a : List Int) (n : Nat) (hn : n < k) :
    getZ (expandT ℓ k a) n = if ℓ ∣ n then getZ a (n / ℓ) else 0 := by
  have h1 : ℓ - 1 + 1 = ℓ := by omega
  simpa [expandT, h1] using getZ_expandTGo (ℓ - 1) k a n hn

/-- Truncated `T_2`-product `expand 2 A * (A₀² - X A₁²) mod X^k`. -/
def heckeProd2T (k : Nat) (a : List Int) : List Int :=
  let a0 := slicePartT 2 0 k a
  let a1 := slicePartT 2 1 k a
  mulT k (expandT 2 k a) (subT k (mulT k a0 a0) (shiftT k 1 (mulT k a1 a1)))

/-- Truncated `T_3`-product matching `PrimeLevel.heckeProd3Z` mod `X^k`. -/
def heckeProd3T (k : Nat) (a : List Int) : List Int :=
  let a0 := slicePartT 3 0 k a
  let a1 := slicePartT 3 1 k a
  let a2 := slicePartT 3 2 k a
  let p0 := powT k a0 3
  let p1 := powT k a1 3
  let p2 := powT k a2 3
  let abc := mulT k (mulT k a0 a1) a2
  mulT k (expandT 3 k a)
    (addT k p0 (shiftT k 1 (addT k (subT k p1 (scaleT 3 k abc)) (shiftT k 1 p2))))

/-- Truncated `T_5`-product matching `PrimeLevel.heckeProd5Z` mod `X^k`. -/
def heckeProd5T (k : Nat) (A : List Int) : List Int :=
  let a := slicePartT 5 0 k A
  let b := slicePartT 5 1 k A
  let c := slicePartT 5 2 k A
  let d := slicePartT 5 3 k A
  let e := slicePartT 5 4 k A
  let a2 := powT k a 2
  let b2 := powT k b 2
  let c2 := powT k c 2
  let d2 := powT k d 2
  let e2 := powT k e 2
  let b3 := powT k b 3
  let c3 := powT k c 3
  let d3 := powT k d 3
  let d0 := powT k a 5
  let t1a := negT k (mulT k a2 (addT k (mulT k b e) (mulT k c d)))
  let t1b := mulT k (mulT k a b) (addT k (mulT k b d) c2)
  let t1c := mulT k b3 c
  let d1 := addT k (powT k b 5) (mulT k (scaleT 5 k a) (subT k (addT k t1a t1b) t1c))
  let t2a := mulT k (mulT k a2 e) (addT k (mulT k c e) d2)
  let t2b := mulT k a
    (addT k (subT k (subT k (subT k (mulT k b2 e2) (mulT k (mulT k (mulT k b c) d) e))
      (mulT k b d3)) (mulT k c3 e)) (mulT k c2 d2))
  let t2c := mulT k b
    (subT k (addT k (addT k (negT k (mulT k (mulT k b2 d) e)) (mulT k (mulT k b c2) e))
      (mulT k (mulT k b c) d2)) (mulT k c3 d))
  let d2' := addT k (powT k c 5) (scaleT 5 k (addT k (addT k t2a t2b) t2c))
  let t3a := negT k (mulT k e2 (addT k (mulT k a d) (mulT k b c)))
  let t3b := mulT k (mulT k d e) (addT k (mulT k b d) c2)
  let t3c := mulT k c d3
  let d3' := addT k (powT k d 5) (mulT k (scaleT 5 k e) (subT k (addT k t3a t3b) t3c))
  let d4 := powT k e 5
  mulT k (expandT 5 k A)
    (addT k d0 (shiftT k 1 (addT k d1 (shiftT k 1 (addT k d2' (shiftT k 1 (addT k d3' (shiftT k 1 d4))))))))

end TauTrack.PrimeLevel.PolyTruncExtraPure
