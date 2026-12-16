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

/-! ## Linear-time integer combinations of `List Nat` theta tables -/

/-- Truncated fused multiply-add `c * a + b` for `a : List Nat` and `b : List Int`, up to length `k`. -/
def addScaleNatT (c : Int) : Nat → List Nat → List Int → List Int
  | 0, _, _ => []
  | k + 1, [], ys => ys.take (k + 1)
  | k + 1, x :: xs, [] => (c * (x : Int)) :: addScaleNatT c k xs []
  | k + 1, x :: xs, y :: ys => (c * (x : Int) + y) :: addScaleNatT c k xs ys

theorem getZ_addScaleNatT (c : Int) : ∀ (k : Nat) (a : List Nat) (b : List Int) (n : Nat), n < k →
    getZ (addScaleNatT c k a b) n = c * (a.getD n 0 : Int) + getZ b n := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro a b n hn
    cases a with
    | nil =>
      rw [addScaleNatT, getZ_take (k + 1) b n hn]
      simp
    | cons x xs =>
      cases b with
      | nil =>
        cases n with
        | zero => simp [addScaleNatT]
        | succ m => simpa [addScaleNatT] using ih xs [] m (by omega)
      | cons y ys =>
        cases n with
        | zero => rfl
        | succ m => exact ih xs ys m (by omega)

/-- Linear-time `ℤ`-linear combination of `List Nat` tables truncated to length `k`. -/
def linCombNatT (k : Nat) : List (Int × List Nat) → List Int
  | [] => []
  | (c, l) :: rest => addScaleNatT c k l (linCombNatT k rest)

@[simp] theorem getZ_linCombNatT_nil (k n : Nat) : getZ (linCombNatT k []) n = 0 := rfl

theorem getZ_linCombNatT_cons (k : Nat) (c : Int) (l : List Nat) (rest : List (Int × List Nat))
    (n : Nat) (hn : n < k) :
    getZ (linCombNatT k ((c, l) :: rest)) n = c * (l.getD n 0 : Int) + getZ (linCombNatT k rest) n :=
  getZ_addScaleNatT c k l (linCombNatT k rest) n hn

/-! ## Zero-import `O(√n)` Eisenstein & Pentagonal table checkers -/

/-- `O(√n)` divisor-power sum over pairs `(d, n / d)` for `1 ≤ d ≤ m`. -/
def sigmaSqrtGoP (k n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 =>
      let d1 := d + 1
      sigmaSqrtGoP k n d +
        if n % d1 == 0 then
          if d1 * d1 == n then d1 ^ k else d1 ^ k + (n / d1) ^ k
        else 0

/-- `O(√n)` computable `σ_k(n)` in pure `Init`. -/
def sigmaSqrtP (k n : Nat) : Nat := sigmaSqrtGoP k n (Nat.sqrt n)

/-- Linear-time pure checker that `l` matches `if i = 0 then 1 else c * σ_k(i)` on `i .. i + rem - 1`. -/
def checkEisGoP (c : Int) (k : Nat) : Nat → Nat → List Int → Bool
  | _, 0, _ => true
  | _, _ + 1, [] => false
  | i, rem + 1, x :: xs =>
      let expected : Int := if i == 0 then 1 else c * (sigmaSqrtP k i : Int)
      (x == expected) && checkEisGoP c k (i + 1) rem xs

/-- Pure checker that `l` matches `1 + c * ∑_{n=1}^M σ_k(n) q^n` up to `q^M`. -/
def checkEisP (c : Int) (k M : Nat) (l : List Int) : Bool :=
  checkEisGoP c k 0 (M + 1) l

theorem checkEisGoP_sound (c : Int) (k : Nat) :
    ∀ (rem i : Nat) (l : List Int),
      checkEisGoP c k i rem l = true →
      ∀ j < rem, getZ l j = if i + j == 0 then 1 else c * (sigmaSqrtP k (i + j) : Int) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h; omega
  | succ rem ih =>
    intro i l h j hj
    cases l with
    | nil => simp [checkEisGoP] at h
    | cons x xs =>
      simp only [checkEisGoP, Bool.and_eq_true, beq_iff_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ m =>
        have hm := ih (i + 1) xs h.2 m (by omega)
        have hadd : i + 1 + m = i + (m + 1) := by omega
        rw [hadd] at hm
        exact hm

theorem checkEisP_sound (c : Int) (k M : Nat) (l : List Int)
    (h : checkEisP c k M l = true) (n : Nat) (hn : n ≤ M) :
    getZ l n = if n == 0 then 1 else c * (sigmaSqrtP k n : Int) := by
  simpa [Nat.zero_add] using checkEisGoP_sound c k (M + 1) 0 l h n (by omega)

/-- Pure `Init` lookup for the `n`-th coefficient of Euler's pentagonal series (`|k| ≤ kMax`). -/
def pentCoeffGoP (n : Nat) : Nat → Int
  | 0 => if n == 0 then 1 else 0
  | k + 1 =>
      let k1 := k + 1
      let p1 := k1 * (3 * k1 - 1) / 2
      let p2 := k1 * (3 * k1 + 1) / 2
      if n == p1 || n == p2 then (if k1 % 2 == 0 then 1 else -1)
      else pentCoeffGoP n k

/-- Linear-time pure checker that `l` matches `pentCoeffGoP i kMax` on `i .. i + rem - 1`. -/
def checkPentGoP (kMax : Nat) : Nat → Nat → List Int → Bool
  | _, 0, _ => true
  | _, _ + 1, [] => false
  | i, rem + 1, x :: xs =>
      (x == pentCoeffGoP i kMax) && checkPentGoP kMax (i + 1) rem xs

/-- Pure checker that `l` matches Euler's pentagonal series up to `q^M`. -/
def checkPentP (kMax M : Nat) (l : List Int) : Bool :=
  checkPentGoP kMax 0 (M + 1) l

theorem checkPentGoP_sound (kMax : Nat) :
    ∀ (rem i : Nat) (l : List Int),
      checkPentGoP kMax i rem l = true →
      ∀ j < rem, getZ l j = pentCoeffGoP (i + j) kMax := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h; omega
  | succ rem ih =>
    intro i l h j hj
    cases l with
    | nil => simp [checkPentGoP] at h
    | cons x xs =>
      simp only [checkPentGoP, Bool.and_eq_true, beq_iff_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ m =>
        have hm := ih (i + 1) xs h.2 m (by omega)
        have hadd : i + 1 + m = i + (m + 1) := by omega
        rw [hadd] at hm
        exact hm

theorem checkPentP_sound (kMax M : Nat) (l : List Int)
    (h : checkPentP kMax M l = true) (n : Nat) (hn : n ≤ M) :
    getZ l n = pentCoeffGoP n kMax := by
  simpa [Nat.zero_add] using checkPentGoP_sound kMax (M + 1) 0 l h n (by omega)

/-! ## Pure linear-time Brandt eigenvector check (`checkCombFastP`) -/

/-- Add `c` to entry `idx` of `acc`, preserving length. -/
def addAtP (c : Int) : Nat → List Int → List Int
  | _, [] => []
  | 0, x :: xs => (x + c) :: xs
  | idx + 1, x :: xs => x :: addAtP c idx xs

theorem length_addAtP (c : Int) : ∀ (idx : Nat) (acc : List Int),
    (addAtP c idx acc).length = acc.length := by
  intro idx
  induction idx with
  | zero => intro acc; cases acc <;> rfl
  | succ idx ih =>
    intro acc
    cases acc with
    | nil => rfl
    | cons x xs => simp [addAtP, ih xs]

theorem getZ_addAtP (c : Int) : ∀ (idx : Nat) (acc : List Int) (k : Nat), k < acc.length →
    getZ (addAtP c idx acc) k = getZ acc k + if idx == k then c else 0 := by
  intro idx
  induction idx with
  | zero =>
    intro acc k hk
    cases acc with
    | nil => simp at hk
    | cons x xs =>
      cases k with
      | zero => simp [addAtP]
      | succ m => simp [addAtP]
  | succ idx ih =>
    intro acc k hk
    cases acc with
    | nil => simp at hk
    | cons x xs =>
      cases k with
      | zero => simp [addAtP]
      | succ m =>
        simp only [List.length_cons] at hk
        rw [addAtP, getZ_cons_succ, getZ_cons_succ, ih xs m (by omega)]
        have hbeq : ((idx + 1) == (m + 1)) = (idx == m) := by
          cases h : (idx == m) <;> simp_all [beq_iff_eq]
        rw [hbeq]

/-- Count entries `x ∈ pl` with `x % 256 == k`. -/
def countMod256P (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x % 256 == k then 1 else 0) + countMod256P k xs

/-- Accumulate `c` at index `x % 256` for each `x ∈ pl`. -/
def addRowP (c : Int) : List Nat → List Int → List Int
  | [], acc => acc
  | x :: xs, acc => addRowP c xs (addAtP c (x % 256) acc)

theorem length_addRowP (c : Int) : ∀ (pl : List Nat) (acc : List Int),
    (addRowP c pl acc).length = acc.length := by
  intro pl
  induction pl with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    rw [addRowP, ih, length_addAtP]

theorem getZ_addRowP (c : Int) : ∀ (pl : List Nat) (acc : List Int) (k : Nat), k < acc.length →
    getZ (addRowP c pl acc) k = getZ acc k + c * (countMod256P k pl : Int) := by
  intro pl
  induction pl with
  | nil => intro acc k _; simp [addRowP, countMod256P]
  | cons x xs ih =>
    intro acc k hk
    have hk' : k < (addAtP c (x % 256) acc).length := by rw [length_addAtP]; exact hk
    rw [addRowP, ih _ k hk', getZ_addAtP c (x % 256) acc k hk, countMod256P]
    split
    · rw [Int.natCast_add, Int.mul_add]; simp [Int.add_assoc]
    · rw [Nat.zero_add]; omega

/-- Sum `c * countMod256P k pl` over a list of `(c, pl)` rows. -/
def sumRowsMod256P (k : Nat) : List (Int × List Nat) → Int
  | [] => 0
  | (c, pl) :: rest => c * (countMod256P k pl : Int) + sumRowsMod256P k rest

/-- Accumulate all `(c, pl)` rows into `acc`. -/
def histCombGoP : List (Int × List Nat) → List Int → List Int
  | [], acc => acc
  | (c, pl) :: rest, acc => histCombGoP rest (addRowP c pl acc)

theorem getZ_histCombGoP : ∀ (rows : List (Int × List Nat)) (acc : List Int) (k : Nat),
    k < acc.length → getZ (histCombGoP rows acc) k = getZ acc k + sumRowsMod256P k rows := by
  intro rows
  induction rows with
  | nil => intro acc k _; simp [histCombGoP, sumRowsMod256P]
  | cons hd tl ih =>
    rcases hd with ⟨c, pl⟩
    intro acc k hk
    have hk' : k < (addRowP c pl acc).length := by rw [length_addRowP]; exact hk
    rw [histCombGoP, ih _ k hk', getZ_addRowP c pl acc k hk, sumRowsMod256P]
    omega

/-- Histogram of `∑_{(c, pl) ∈ rows} c · count_k(pl)` for `k = 0 .. r - 1`. -/
def histCombP (r : Nat) (rows : List (Int × List Nat)) : List Int :=
  histCombGoP rows (List.replicate r 0)

theorem getZ_histCombP (r : Nat) (rows : List (Int × List Nat)) (k : Nat) (hk : k < r) :
    getZ (histCombP r rows) k = sumRowsMod256P k rows := by
  have hlen : k < (List.replicate r (0 : Int)).length := by simp [hk]
  rw [histCombP, getZ_histCombGoP rows _ k hlen, getZ_replicate_zero, Int.zero_add]

/-- Collect nonzero `(v[i], P i)` pairs for `i ∈ [start, start + rem)`. -/
def mkCombRowsGoP (v : List Int) (P : Nat → List Nat) : Nat → Nat → List (Int × List Nat)
  | _, 0 => []
  | i, rem + 1 =>
      let c := v.getD i 0
      let rest := mkCombRowsGoP v P (i + 1) rem
      if c == 0 then rest else (c, P i) :: rest

theorem sumRowsMod256P_mkCombRowsGoP (v : List Int) (P : Nat → List Nat) (k : Nat) :
    ∀ (rem i : Nat),
      sumRowsMod256P k (mkCombRowsGoP v P i rem) =
        sumRangeInt (fun j ↦ v.getD (i + j) 0 * (countMod256P k (P (i + j)) : Int)) rem := by
  intro rem
  induction rem with
  | zero => intro i; rfl
  | succ rem ih =>
    intro i
    rw [mkCombRowsGoP, sumRangeInt_succ_left]
    have hshift : (fun j ↦ v.getD (i + (j + 1)) 0 * (countMod256P k (P (i + (j + 1))) : Int)) =
        (fun j ↦ v.getD (i + 1 + j) 0 * (countMod256P k (P (i + 1 + j)) : Int)) := by
      funext j; simp only [Nat.add_assoc, Nat.add_comm 1 j]
    rw [hshift, ← ih (i + 1)]
    dsimp only
    simp only [Nat.add_zero]
    split
    · rename_i hc0
      have hc : v.getD i 0 = 0 := beq_iff_eq.mp hc0
      rw [hc, Int.zero_mul, Int.zero_add]
    · rfl

theorem countMod256P_eq_zero_of_all_lt (r k : Nat) (hge : r ≤ k) :
    ∀ (pl : List Nat), pl.all (fun x ↦ x % 256 < r) = true → countMod256P k pl = 0 := by
  intro pl
  induction pl with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    rw [countMod256P, ih hall.2]
    have hne : (x % 256 == k) = false := beq_false_of_ne (by omega)
    simp [hne]

theorem sumRowsMod256P_eq_zero_of_all_lt (r k : Nat) (hge : r ≤ k) :
    ∀ (rows : List (Int × List Nat)),
      rows.all (fun (_, pl) ↦ pl.all (fun x ↦ x % 256 < r)) = true →
      sumRowsMod256P k rows = 0 := by
  intro rows
  induction rows with
  | nil => intro _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, pl⟩
    intro hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rw [sumRowsMod256P, countMod256P_eq_zero_of_all_lt r k hge pl hall.1, ih hall.2]
    omega

/-- Pure `Init` fast Brandt eigenvector check: single-pass `histCombP` over nonzero rows. -/
def checkCombFastP (r : Nat) (v : List Int) (lam : Int) (P : Nat → List Nat) : Bool :=
  let rows := mkCombRowsGoP v P 0 r
  rows.all (fun (_, pl) ↦ pl.all (fun x ↦ x % 256 < r)) &&
  eqTruncT r (histCombP r rows) (scaleT lam r v)

theorem checkCombFastP_sound (r : Nat) (v : List Int) (lam : Int) (P : Nat → List Nat)
    (h : checkCombFastP r v lam P = true) (k : Nat) :
    sumRangeInt (fun j ↦ v.getD j 0 * (countMod256P k (P j) : Int)) r =
      lam * (if k < r then v.getD k 0 else 0) := by
  simp only [checkCombFastP, Bool.and_eq_true] at h
  have hsum := sumRowsMod256P_mkCombRowsGoP v P k r 0
  simp only [Nat.zero_add] at hsum
  rw [← hsum]
  by_cases hk : k < r
  · simp only [hk, ↓reduceIte]
    have heq := eqTruncT_sound r _ _ h.2 k hk
    rw [getZ_histCombP r _ k hk, getZ_scaleT lam r v k hk] at heq
    exact heq
  · simp only [hk, ↓reduceIte, Int.mul_zero]
    exact sumRowsMod256P_eq_zero_of_all_lt r k (Nat.le_of_not_lt hk) _ h.1

/-! ## Pure `Init` Kronecker-substitution multiplication checker (`checkMulKron`)

Replaces `O(k²)` kernel list reduction of `mulT k a b` with a single GMP integer
multiplication `packInt base k a * packInt base k b ≡ packInt base k c (mod base^k)`,
while proving the exact same `eqTruncT k (mulT k a b) c = true` statement. -/

/-- Check that `|x| ≤ B` for the first `k` entries of `l`. -/
def allAbsLe : Nat → Int → List Int → Bool
  | 0, _, _ => true
  | _, _, [] => true
  | k + 1, B, x :: xs => decide (-B ≤ x) && decide (x ≤ B) && allAbsLe k B xs

theorem allAbsLe_sound : ∀ (k : Nat) (B : Int) (l : List Int),
    0 ≤ B → allAbsLe k B l = true → ∀ n < k, -B ≤ getZ l n ∧ getZ l n ≤ B := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hn; omega
  | succ k ih =>
    intro B l hB h n hn
    cases l with
    | nil => simp only [getZ_nil]; omega
    | cons x xs =>
      simp only [allAbsLe, Bool.and_eq_true, decide_eq_true_eq] at h
      cases n with
      | zero => exact h.1
      | succ m => exact ih B xs hB h.2 m (by omega)

/-- Check that `|x| < B` for the first `k` entries of `l`. -/
def allAbsLt : Nat → Int → List Int → Bool
  | 0, _, _ => true
  | _, _, [] => true
  | k + 1, B, x :: xs => decide (-B < x) && decide (x < B) && allAbsLt k B xs

theorem allAbsLt_sound : ∀ (k : Nat) (B : Int) (l : List Int),
    0 < B → allAbsLt k B l = true → ∀ n < k, -B < getZ l n ∧ getZ l n < B := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hn; omega
  | succ k ih =>
    intro B l hB h n hn
    cases l with
    | nil => simp only [getZ_nil]; omega
    | cons x xs =>
      simp only [allAbsLt, Bool.and_eq_true, decide_eq_true_eq] at h
      cases n with
      | zero => exact h.1
      | succ m => exact ih B xs hB h.2 m (by omega)

/-- Evaluate `∑_{i=0}^{k-1} a[i] · base^i` in `Int` using Horner's rule. -/
def packInt (base : Int) : Nat → List Int → Int
  | 0, _ => 0
  | _, [] => 0
  | k + 1, x :: xs => x + base * packInt base k xs

@[simp] theorem packInt_nil (base : Int) (k : Nat) : packInt base k [] = 0 := by
  cases k <;> rfl

theorem packInt_take (base : Int) : ∀ (k : Nat) (l : List Int),
    packInt base k (l.take k) = packInt base k l := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro l
    cases l with
    | nil => rfl
    | cons x xs => simp only [List.take_succ_cons, packInt, ih xs]

theorem packInt_succ_eq (base : Int) : ∀ (k : Nat) (l : List Int),
    packInt base (k + 1) l = getZ l 0 + base * packInt base k l.tail := by
  intro k l
  cases l with
  | nil => simp [packInt]
  | cons x xs => rfl

theorem packInt_addScaleT (base c : Int) : ∀ (k : Nat) (a b : List Int),
    packInt base k (addScaleT c k a b) = c * packInt base k a + packInt base k b := by
  intro k
  induction k with
  | zero => intro _ _; simp [packInt]
  | succ k ih =>
    intro a b
    cases a with
    | nil =>
      simp only [addScaleT, packInt, Int.mul_zero, Int.zero_add]
      exact packInt_take base (k + 1) b
    | cons x xs =>
      cases b with
      | nil =>
        simp only [addScaleT, packInt, packInt_nil, ih xs [], Int.add_zero, Int.mul_add]
        rw [← Int.mul_assoc, Int.mul_comm base c, Int.mul_assoc]
      | cons y ys =>
        simp only [addScaleT, packInt, ih xs ys, Int.mul_add]
        have hcomm : base * (c * packInt base k xs) = c * (base * packInt base k xs) := by
          rw [← Int.mul_assoc, Int.mul_comm base c, Int.mul_assoc]
        rw [hcomm]
        omega

theorem packInt_succ_last (b : Nat) : ∀ (k : Nat) (l : List Int),
    packInt (b : Int) (k + 1) l = packInt (b : Int) k l + getZ l k * ((b ^ k : Nat) : Int) := by
  intro k
  induction k with
  | zero =>
    intro l
    cases l with
    | nil => simp [packInt]
    | cons x xs => simp [packInt]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [packInt]
    | cons x xs =>
      simp only [packInt, ih xs, getZ_cons_succ, Nat.pow_succ, Int.natCast_mul, Int.mul_add]
      have hcomm : (b : Int) * (getZ xs k * ((b ^ k : Nat) : Int)) =
          getZ xs k * (((b ^ k : Nat) : Int) * (b : Int)) := by
        rw [Int.mul_comm (b : Int), Int.mul_assoc]
      rw [hcomm, Int.add_assoc]

theorem dvd_packInt_mul_sub_mulT (b : Nat) : ∀ (k : Nat) (a b' : List Int),
    ((b ^ k : Nat) : Int) ∣
      (packInt (b : Int) k a * packInt (b : Int) k b' - packInt (b : Int) k (mulT k a b')) := by
  intro k
  induction k with
  | zero =>
    intro a b'
    simp only [Nat.pow_zero, Int.natCast_one, Int.one_dvd]
  | succ k ih =>
    intro a b'
    cases a with
    | nil =>
      simp only [packInt, mulT, Int.zero_mul, Int.sub_self, Int.dvd_zero]
    | cons x xs =>
      have hmulT : packInt (b : Int) (k + 1) (mulT (k + 1) (x :: xs) b') =
          x * packInt (b : Int) (k + 1) b' + (b : Int) * packInt (b : Int) k (mulT k xs b') := by
        rw [mulT]
        dsimp only
        split
        · rename_i hx0
          have hx : x = 0 := beq_iff_eq.mp hx0
          subst hx
          simp only [Int.zero_mul, Int.zero_add]
          cases htail : mulT k xs b' with
          | nil => simp [packInt]
          | cons t ts => simp [packInt]
        · rw [packInt_addScaleT]
          simp [packInt]
      rw [hmulT, packInt, Int.add_mul]
      have hdiff :
          x * packInt (b : Int) (k + 1) b' + (b : Int) * packInt (b : Int) k xs * packInt (b : Int) (k + 1) b' -
            (x * packInt (b : Int) (k + 1) b' + (b : Int) * packInt (b : Int) k (mulT k xs b')) =
          (b : Int) * (packInt (b : Int) k xs * packInt (b : Int) (k + 1) b' -
            packInt (b : Int) k (mulT k xs b')) := by
        rw [Int.mul_sub, ← Int.mul_assoc]
        omega
      rw [hdiff, packInt_succ_last b k b', Int.mul_add]
      obtain ⟨q, hq⟩ := ih xs b'
      refine ⟨q + packInt (b : Int) k xs * getZ b' k, ?_⟩
      rw [Nat.pow_succ, Int.natCast_mul, Int.mul_add]
      have h1 :
          packInt (b : Int) k xs * packInt (b : Int) k b' +
              packInt (b : Int) k xs * (getZ b' k * ((b ^ k : Nat) : Int)) -
            packInt (b : Int) k (mulT k xs b') =
          ((b ^ k : Nat) : Int) * q +
            packInt (b : Int) k xs * getZ b' k * ((b ^ k : Nat) : Int) := by
        rw [← hq, Int.mul_assoc]
        omega
      rw [h1, Int.mul_add]
      have ha : (b : Int) * (((b ^ k : Nat) : Int) * q) =
          ((b ^ k : Nat) : Int) * (b : Int) * q := by
        rw [← Int.mul_assoc, Int.mul_comm (b : Int)]
      have hb : (b : Int) * (packInt (b : Int) k xs * getZ b' k * ((b ^ k : Nat) : Int)) =
          ((b ^ k : Nat) : Int) * (b : Int) * (packInt (b : Int) k xs * getZ b' k) := by
        rw [Int.mul_comm (packInt (b : Int) k xs * getZ b' k), ← Int.mul_assoc, Int.mul_comm (b : Int)]
      rw [ha, hb]

theorem eq_zero_of_dvd_of_lt {base d : Int} (hb : 0 < base) (hdvd : base ∣ d)
    (hlo : -base < d) (hhi : d < base) : d = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  by_cases hq0 : q = 0
  · rw [hq, hq0, Int.mul_zero]
  · by_cases hqp : 0 < q
    · have h1 : base * 1 ≤ base * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have h1 : base * q ≤ base * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hneg : base * (-1) = -base := by omega
      omega

theorem forall_getZ_of_dvd_packInt_sub {half : Nat} (hhalf : 0 < half) :
    ∀ (k : Nat) (a b : List Int),
      (∀ n < k, -(half : Int) < getZ a n ∧ getZ a n < (half : Int)) →
      (∀ n < k, -(half : Int) < getZ b n ∧ getZ b n < (half : Int)) →
      (((2 * half) ^ k : Nat) : Int) ∣
        (packInt ((2 * half : Nat) : Int) k a - packInt ((2 * half : Nat) : Int) k b) →
      ∀ n < k, getZ a n = getZ b n := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ hn; omega
  | succ k ih =>
    intro a b ha hb hdvd n hn
    let base : Nat := 2 * half
    have hbaseZ : (base : Int) = 2 * (half : Int) := by omega
    have hbasePos : (0 : Int) < (base : Int) := by omega
    change (((base ^ (k + 1) : Nat) : Int)) ∣
      (packInt (base : Int) (k + 1) a - packInt (base : Int) (k + 1) b) at hdvd
    rw [packInt_succ_eq, packInt_succ_eq] at hdvd
    have hrearr :
        (getZ a 0 + (base : Int) * packInt (base : Int) k a.tail) -
          (getZ b 0 + (base : Int) * packInt (base : Int) k b.tail) =
        (getZ a 0 - getZ b 0) +
          (base : Int) * (packInt (base : Int) k a.tail - packInt (base : Int) k b.tail) := by
      rw [Int.mul_sub]; omega
    rw [hrearr] at hdvd
    have hpow : ((base ^ (k + 1) : Nat) : Int) =
        (base : Int) * ((base ^ k : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm]
    have hdvd_base : (base : Int) ∣ (getZ a 0 - getZ b 0) := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hpow] at hq
      refine ⟨((base ^ k : Nat) : Int) * q -
          (packInt (base : Int) k a.tail - packInt (base : Int) k b.tail), ?_⟩
      rw [Int.mul_sub, ← Int.mul_assoc]
      omega
    have ha0 := ha 0 (Nat.succ_pos k)
    have hb0 := hb 0 (Nat.succ_pos k)
    have h0 : getZ a 0 = getZ b 0 := by
      have hdiff0 := eq_zero_of_dvd_of_lt hbasePos hdvd_base (by omega) (by omega)
      omega
    have hdvd_tail : ((base ^ k : Nat) : Int) ∣
        (packInt (base : Int) k a.tail - packInt (base : Int) k b.tail) := by
      obtain ⟨q, hq⟩ := hdvd
      rw [h0, Int.sub_self, Int.zero_add, hpow, Int.mul_assoc] at hq
      exact ⟨q, Int.eq_of_mul_eq_mul_left (by omega : (base : Int) ≠ 0) hq⟩
    have hget_tail : ∀ (l : List Int) (m : Nat), getZ l.tail m = getZ l (m + 1) := by
      intro l m; cases l <;> rfl
    have htail := ih a.tail b.tail
      (fun m hm ↦ by rw [hget_tail]; exact ha (m + 1) (by omega))
      (fun m hm ↦ by rw [hget_tail]; exact hb (m + 1) (by omega))
      hdvd_tail
    cases n with
    | zero => exact h0
    | succ m => rw [← hget_tail a m, ← hget_tail b m]; exact htail m (by omega)

theorem allZeroT_of_forall_getZ : ∀ (k : Nat) (l : List Int),
    (∀ n < k, getZ l n = 0) → allZeroT k l = true := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro l h
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [allZeroT, Bool.and_eq_true, beq_iff_eq]
      exact ⟨h 0 (Nat.succ_pos k), ih xs (fun m hm ↦ h (m + 1) (by omega))⟩

theorem eqTruncT_of_forall_getZ : ∀ (k : Nat) (a b : List Int),
    (∀ n < k, getZ a n = getZ b n) → eqTruncT k a b = true := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro a b h
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons y ys =>
        simp only [eqTruncT, Bool.and_eq_true, beq_iff_eq]
        exact ⟨(h 0 (Nat.succ_pos k)).symm,
          allZeroT_of_forall_getZ k ys (fun m hm ↦ (h (m + 1) (by omega)).symm)⟩
    | cons x xs =>
      cases b with
      | nil =>
        simp only [eqTruncT, Bool.and_eq_true, beq_iff_eq]
        exact ⟨h 0 (Nat.succ_pos k),
          allZeroT_of_forall_getZ k xs (fun m hm ↦ h (m + 1) (by omega))⟩
      | cons y ys =>
        simp only [eqTruncT, Bool.and_eq_true, beq_iff_eq]
        exact ⟨h 0 (Nat.succ_pos k), ih xs ys (fun m hm ↦ h (m + 1) (by omega))⟩

theorem mul_bounds_of_abs_le {x y bx by' : Int}
    (hx1 : -bx ≤ x) (hx2 : x ≤ bx) (hy1 : -by' ≤ y) (hy2 : y ≤ by') :
    -(bx * by') ≤ x * y ∧ x * y ≤ bx * by' := by
  by_cases hx0 : 0 ≤ x
  · have hlo : x * (-by') ≤ x * y := Int.mul_le_mul_of_nonneg_left hy1 hx0
    have hhi : x * y ≤ x * by' := Int.mul_le_mul_of_nonneg_left hy2 hx0
    have hby0 : 0 ≤ by' := by omega
    have hbx : x * by' ≤ bx * by' := Int.mul_le_mul_of_nonneg_right hx2 hby0
    have hneg : x * (-by') = -(x * by') := Int.mul_neg x by'
    omega
  · have hxneg : 0 ≤ -x := by omega
    have hlo : (-x) * (-by') ≤ (-x) * y := Int.mul_le_mul_of_nonneg_left hy1 hxneg
    have hhi : (-x) * y ≤ (-x) * by' := Int.mul_le_mul_of_nonneg_left hy2 hxneg
    have hby0 : 0 ≤ by' := by omega
    have hbx : (-x) * by' ≤ bx * by' := Int.mul_le_mul_of_nonneg_right (by omega) hby0
    have h1 : (-x) * y = -(x * y) := Int.neg_mul x y
    have h2 : (-x) * (-by') = -((-x) * by') := Int.mul_neg (-x) by'
    omega

theorem sumRangeInt_bounds (f : Nat → Int) (M : Int) :
    ∀ m : Nat, (∀ i < m, -M ≤ f i ∧ f i ≤ M) →
      -((m : Int) * M) ≤ sumRangeInt f m ∧ sumRangeInt f m ≤ (m : Int) * M := by
  intro m
  induction m with
  | zero => intro _; simp [sumRangeInt]
  | succ m ih =>
    intro hf
    have h1 := ih (fun i hi ↦ hf i (by omega))
    have h2 := hf m (by omega)
    rw [sumRangeInt]
    have hmul : ((m + 1 : Nat) : Int) * M = (m : Int) * M + M := by
      rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    omega

/-- Pure `Init` Kronecker-substitution checker for `eqTruncT k (mulT k a b) c = true`. -/
def checkMulKron (k halfNat : Nat) (ba bb : Int) (a b c : List Int) : Bool :=
  let half : Int := (halfNat : Int)
  let base : Nat := 2 * halfNat
  decide (0 < halfNat) && decide (0 ≤ ba) && decide (0 ≤ bb) &&
  decide ((k : Int) * (ba * bb) < half) &&
  allAbsLe k ba a && allAbsLe k bb b && allAbsLt k half c &&
  let baseZ : Int := (base : Int)
  let modulus : Int := ((base ^ k : Nat) : Int)
  ((packInt baseZ k a * packInt baseZ k b - packInt baseZ k c) % modulus == 0)

theorem checkMulKron_sound {k halfNat : Nat} {ba bb : Int} {a b c : List Int}
    (h : checkMulKron k halfNat ba bb a b c = true) :
    eqTruncT k (mulT k a b) c = true := by
  simp only [checkMulKron, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hhalf, hba⟩, hbb⟩, hprod⟩, ha⟩, hb⟩, hc⟩, hmod⟩
  have hhalfZ : (0 : Int) < (halfNat : Int) := by omega
  have haB := allAbsLe_sound k ba a hba ha
  have hbB := allAbsLe_sound k bb b hbb hb
  have hcB := allAbsLt_sound k (halfNat : Int) c hhalfZ hc
  have hmulB : ∀ n < k, -(halfNat : Int) < getZ (mulT k a b) n ∧
      getZ (mulT k a b) n < (halfNat : Int) := by
    intro n hn
    rw [getZ_mulT k a b n hn]
    have hsum := sumRangeInt_bounds (fun i ↦ getZ a i * getZ b (n - i)) (ba * bb) (n + 1)
      (fun i hi ↦ by
        have hai := haB i (by omega)
        have hbi := hbB (n - i) (by omega)
        exact mul_bounds_of_abs_le hai.1 hai.2 hbi.1 hbi.2)
    have hbab : 0 ≤ ba * bb := Int.mul_nonneg hba hbb
    have hnk : ((n + 1 : Nat) : Int) * (ba * bb) ≤ (k : Int) * (ba * bb) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hbab
    omega
  have hdvd_abc : (((2 * halfNat) ^ k : Nat) : Int) ∣
      (packInt ((2 * halfNat : Nat) : Int) k a * packInt ((2 * halfNat : Nat) : Int) k b -
        packInt ((2 * halfNat : Nat) : Int) k c) :=
    Int.dvd_iff_emod_eq_zero.mpr hmod
  have hdvd_abm := dvd_packInt_mul_sub_mulT (2 * halfNat) k a b
  have hdvd_mc : (((2 * halfNat) ^ k : Nat) : Int) ∣
      (packInt ((2 * halfNat : Nat) : Int) k (mulT k a b) -
        packInt ((2 * halfNat : Nat) : Int) k c) := by
    obtain ⟨q1, hq1⟩ := hdvd_abc
    obtain ⟨q2, hq2⟩ := hdvd_abm
    refine ⟨q1 - q2, ?_⟩
    rw [Int.mul_sub]
    omega
  exact eqTruncT_of_forall_getZ k (mulT k a b) c
    (forall_getZ_of_dvd_packInt_sub hhalf k (mulT k a b) c hmulB hcB hdvd_mc)

theorem sumRangeInt_congr {f g : Nat → Int} {m : Nat} (h : ∀ i < m, f i = g i) :
    sumRangeInt f m = sumRangeInt g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumRangeInt, sumRangeInt, ih (fun i hi ↦ h i (by omega)), h m (by omega)]

theorem eqTruncT_mulT_congr {k : Nat} {a a' b b' c : List Int}
    (ha : eqTruncT k a a' = true) (hb : eqTruncT k b b' = true)
    (h : eqTruncT k (mulT k a' b') c = true) :
    eqTruncT k (mulT k a b) c = true := by
  have ha' := eqTruncT_sound k a a' ha
  have hb' := eqTruncT_sound k b b' hb
  have hc' := eqTruncT_sound k (mulT k a' b') c h
  refine eqTruncT_of_forall_getZ k (mulT k a b) c fun n hn ↦ ?_
  rw [← hc' n hn, getZ_mulT k a b n hn, getZ_mulT k a' b' n hn]
  exact sumRangeInt_congr fun i hi ↦ by rw [ha' i (by omega), hb' (n - i) (by omega)]

theorem eqTruncT_refl (k : Nat) (a : List Int) : eqTruncT k a a = true :=
  eqTruncT_of_forall_getZ k a a fun _ _ ↦ rfl

theorem eqTruncT_mulT_left {k : Nat} {a a' b c : List Int}
    (ha : eqTruncT k a a' = true) (h : eqTruncT k (mulT k a' b) c = true) :
    eqTruncT k (mulT k a b) c = true :=
  eqTruncT_mulT_congr ha (eqTruncT_refl k b) h

theorem eqTruncT_mulT_right {k : Nat} {a b b' c : List Int}
    (hb : eqTruncT k b b' = true) (h : eqTruncT k (mulT k a b') c = true) :
    eqTruncT k (mulT k a b) c = true :=
  eqTruncT_mulT_congr (eqTruncT_refl k a) hb h

theorem eqTruncT_addT_congr {k : Nat} {a a' b b' c : List Int}
    (ha : eqTruncT k a a' = true) (hb : eqTruncT k b b' = true)
    (h : eqTruncT k (addT k a' b') c = true) :
    eqTruncT k (addT k a b) c = true := by
  have ha' := eqTruncT_sound k a a' ha
  have hb' := eqTruncT_sound k b b' hb
  have hc' := eqTruncT_sound k (addT k a' b') c h
  refine eqTruncT_of_forall_getZ k (addT k a b) c fun n hn ↦ ?_
  rw [← hc' n hn, getZ_addT k a b n hn, getZ_addT k a' b' n hn, ha' n hn, hb' n hn]

theorem eqTruncT_subT_congr {k : Nat} {a a' b b' c : List Int}
    (ha : eqTruncT k a a' = true) (hb : eqTruncT k b b' = true)
    (h : eqTruncT k (subT k a' b') c = true) :
    eqTruncT k (subT k a b) c = true := by
  have ha' := eqTruncT_sound k a a' ha
  have hb' := eqTruncT_sound k b b' hb
  have hc' := eqTruncT_sound k (subT k a' b') c h
  refine eqTruncT_of_forall_getZ k (subT k a b) c fun n hn ↦ ?_
  rw [← hc' n hn, getZ_subT k a b n hn, getZ_subT k a' b' n hn, ha' n hn, hb' n hn]

theorem eqTruncT_scaleT_congr {k : Nat} {s : Int} {a a' c : List Int}
    (ha : eqTruncT k a a' = true) (h : eqTruncT k (scaleT s k a') c = true) :
    eqTruncT k (scaleT s k a) c = true := by
  have ha' := eqTruncT_sound k a a' ha
  have hc' := eqTruncT_sound k (scaleT s k a') c h
  refine eqTruncT_of_forall_getZ k (scaleT s k a) c fun n hn ↦ ?_
  rw [← hc' n hn, getZ_scaleT s k a n hn, getZ_scaleT s k a' n hn, ha' n hn]

theorem allZeroT_of_eqTruncT_congr {k : Nat} {a a' : List Int}
    (ha : eqTruncT k a a' = true) (h : allZeroT k a' = true) :
    allZeroT k a = true := by
  have ha' := eqTruncT_sound k a a' ha
  have hz := allZeroT_sound k a' h
  exact allZeroT_of_forall_getZ k a fun n hn ↦ by rw [ha' n hn, hz n hn]

theorem eqTruncT_shiftT_congr {k d : Nat} {a a' c : List Int}
    (ha : eqTruncT k a a' = true) (h : eqTruncT k (shiftT k d a') c = true) :
    eqTruncT k (shiftT k d a) c = true := by
  have ha' := eqTruncT_sound k a a' ha
  have hc' := eqTruncT_sound k (shiftT k d a') c h
  refine eqTruncT_of_forall_getZ k (shiftT k d a) c fun n hn ↦ ?_
  rw [← hc' n hn, getZ_shiftT k d a n hn, getZ_shiftT k d a' n hn]
  split
  · rfl
  · exact ha' (n - d) (by omega)

theorem eqTruncT_trans {k : Nat} {a b c : List Int}
    (hab : eqTruncT k a b = true) (hbc : eqTruncT k b c = true) :
    eqTruncT k a c = true :=
  eqTruncT_of_forall_getZ k a c fun n hn ↦
    (eqTruncT_sound k a b hab n hn).trans (eqTruncT_sound k b c hbc n hn)

/-! ## Binary-splitting Kronecker packing and `PolyExpr` zero/equality checker -/

theorem packInt_add_split (b : Nat) : ∀ (m n : Nat) (l : List Int),
    packInt (b : Int) (m + n) l =
      packInt (b : Int) m l + ((b ^ m : Nat) : Int) * packInt (b : Int) n (l.drop m) := by
  intro m
  induction m with
  | zero =>
    intro n l
    simp [packInt]
  | succ m ih =>
    intro n l
    cases l with
    | nil => simp [packInt]
    | cons x xs =>
      have hmn : m + 1 + n = (m + n) + 1 := by omega
      rw [hmn, packInt, packInt, List.drop_succ_cons, ih n xs, Int.mul_add, Nat.pow_succ, Int.natCast_mul]
      have hcomm : (b : Int) * (((b ^ m : Nat) : Int) * packInt (b : Int) n (xs.drop m)) =
          ((b ^ m : Nat) : Int) * (b : Int) * packInt (b : Int) n (xs.drop m) := by
        rw [← Int.mul_assoc, Int.mul_comm (b : Int)]
      rw [hcomm, Int.add_assoc]

/-- Binary-splitting evaluation of `∑_{i=0}^{k-1} getZ l i · b^i` (`O(k log k)` in GMP). -/
def packIntSplit (b : Nat) : Nat → List Int → Int
  | 0, _ => 0
  | 1, [] => 0
  | 1, x :: _ => x
  | k + 2, l =>
    let mid := (k + 2) / 2
    packIntSplit b mid l + ((b ^ mid : Nat) : Int) * packIntSplit b (k + 2 - mid) (l.drop mid)
termination_by k _ => k

theorem packIntSplit_eq_packInt (b : Nat) : ∀ (k : Nat) (l : List Int),
    packIntSplit b k l = packInt (b : Int) k l :=
  fun k ↦ Nat.strongRecOn k fun k ih l ↦ by
    match k with
    | 0 => simp [packIntSplit, packInt]
    | 1 => cases l <;> simp [packIntSplit, packInt]
    | k + 2 =>
      rw [packIntSplit]
      dsimp only
      have h1 : (k + 2) / 2 < k + 2 := by omega
      have h2 : k + 2 - (k + 2) / 2 < k + 2 := by omega
      rw [ih _ h1 l, ih _ h2 (l.drop ((k + 2) / 2))]
      have hsum : (k + 2) / 2 + (k + 2 - (k + 2) / 2) = k + 2 := by omega
      rw [← packInt_add_split b ((k + 2) / 2) (k + 2 - (k + 2) / 2) l, hsum]

theorem packInt_addT (base : Int) : ∀ (k : Nat) (a b : List Int),
    packInt base k (addT k a b) = packInt base k a + packInt base k b := by
  intro k
  induction k with
  | zero => intro _ _; simp [packInt]
  | succ k ih =>
    intro a b
    cases a with
    | nil =>
      cases b with
      | nil => simp [addT, packInt]
      | cons y ys => simp [addT, packInt, ih [] ys]
    | cons x xs =>
      cases b with
      | nil => simp [addT, packInt, ih xs []]
      | cons y ys =>
        simp only [addT, packInt, ih xs ys, Int.mul_add]
        omega

theorem packInt_subT (base : Int) : ∀ (k : Nat) (a b : List Int),
    packInt base k (subT k a b) = packInt base k a - packInt base k b := by
  intro k
  induction k with
  | zero => intro _ _; simp [packInt]
  | succ k ih =>
    intro a b
    cases a with
    | nil =>
      cases b with
      | nil => simp [subT, packInt]
      | cons y ys =>
        simp only [subT, packInt, ih [] ys, packInt_nil, Int.zero_sub, Int.mul_neg]
        omega
    | cons x xs =>
      cases b with
      | nil => simp [subT, packInt, ih xs []]
      | cons y ys =>
        simp only [subT, packInt, ih xs ys, Int.mul_sub]
        omega

theorem packInt_scaleT (base s : Int) : ∀ (k : Nat) (a : List Int),
    packInt base k (scaleT s k a) = s * packInt base k a := by
  intro k
  induction k with
  | zero => intro _; simp [packInt]
  | succ k ih =>
    intro a
    cases a with
    | nil => simp [scaleT, packInt]
    | cons x xs =>
      simp only [scaleT, packInt, ih xs, Int.mul_add]
      have hcomm : base * (s * packInt base k xs) = s * (base * packInt base k xs) := by
        rw [← Int.mul_assoc, Int.mul_comm base s, Int.mul_assoc]
      rw [hcomm]

theorem packInt_negT (base : Int) : ∀ (k : Nat) (a : List Int),
    packInt base k (negT k a) = -packInt base k a := by
  intro k
  induction k with
  | zero => intro _; simp [packInt]
  | succ k ih =>
    intro a
    cases a with
    | nil => simp [negT, packInt]
    | cons x xs =>
      simp only [negT, packInt, ih xs, Int.mul_neg]
      omega

theorem packInt_replicate_zero_append (b : Nat) : ∀ (d k : Nat) (l : List Int),
    d ≤ k → packInt (b : Int) k (List.replicate d 0 ++ l) =
      ((b ^ d : Nat) : Int) * packInt (b : Int) (k - d) l := by
  intro d
  induction d with
  | zero => intro k l _; simp
  | succ d ih =>
    intro k l hdk
    cases k with
    | zero => omega
    | succ k' =>
      simp only [List.replicate_succ, List.cons_append, packInt, Int.zero_add]
      rw [ih k' l (by omega), Nat.pow_succ, Int.natCast_mul]
      have hsub : k' + 1 - (d + 1) = k' - d := by omega
      rw [hsub, ← Int.mul_assoc, Int.mul_comm (b : Int)]

theorem dvd_packInt_shiftT (b d k : Nat) (a : List Int) :
    ((b ^ k : Nat) : Int) ∣
      ((if k ≤ d then 0 else ((b ^ d : Nat) : Int) * packInt (b : Int) k a) -
        packInt (b : Int) k (shiftT k d a)) := by
  unfold shiftT
  split
  · simp
  · rename_i hlt
    have hdk : d ≤ k := by omega
    rw [packInt_replicate_zero_append b d k (a.take (k - d)) hdk, packInt_take]
    have hsplit := packInt_add_split b (k - d) d a
    have hsum : k - d + d = k := by omega
    rw [hsum] at hsplit
    rw [hsplit, Int.mul_add]
    refine ⟨packInt (b : Int) d (a.drop (k - d)), ?_⟩
    have hpow : ((b ^ d : Nat) : Int) * (((b ^ (k - d) : Nat) : Int) * packInt (b : Int) d (a.drop (k - d))) =
        ((b ^ k : Nat) : Int) * packInt (b : Int) d (a.drop (k - d)) := by
      rw [← Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add]
      have hadd : d + (k - d) = k := by omega
      rw [hadd]
    omega

/-- Maximum absolute value of the first `k` entries of `l`. -/
def maxAbsT : Nat → List Int → Nat
  | 0, _ => 0
  | _, [] => 0
  | k + 1, x :: xs => max x.natAbs (maxAbsT k xs)

theorem maxAbsT_sound : ∀ (k : Nat) (l : List Int) (n : Nat), n < k →
    -((maxAbsT k l : Nat) : Int) ≤ getZ l n ∧ getZ l n ≤ ((maxAbsT k l : Nat) : Int) := by
  intro k
  induction k with
  | zero => intro _ _ hn; omega
  | succ k ih =>
    intro l n hn
    cases l with
    | nil => simp [maxAbsT]
    | cons x xs =>
      simp only [maxAbsT]
      cases n with
      | zero =>
        simp only [getZ_cons_zero]
        have hle : x.natAbs ≤ max x.natAbs (maxAbsT k xs) := Nat.le_max_left _ _
        omega
      | succ m =>
        simp only [getZ_cons_succ]
        have hm := ih xs m (by omega)
        have hle : maxAbsT k xs ≤ max x.natAbs (maxAbsT k xs) := Nat.le_max_right _ _
        omega

/-- Pure `Init` polynomial expression tree over `ℤ⟦X⟧ / (X^k)`. -/
inductive PolyExpr where
  | leaf (l : List Int)
  | add (e1 e2 : PolyExpr)
  | sub (e1 e2 : PolyExpr)
  | neg (e : PolyExpr)
  | scale (s : Int) (e : PolyExpr)
  | addScale (s : Int) (e1 e2 : PolyExpr)
  | mul (e1 e2 : PolyExpr)
  | shift (d : Nat) (e : PolyExpr)

/-- Evaluate a `PolyExpr` to a truncated `List Int` (spec semantics). -/
def evalPolyT (k : Nat) : PolyExpr → List Int
  | .leaf l => l
  | .add e1 e2 => addT k (evalPolyT k e1) (evalPolyT k e2)
  | .sub e1 e2 => subT k (evalPolyT k e1) (evalPolyT k e2)
  | .neg e => negT k (evalPolyT k e)
  | .scale s e => scaleT s k (evalPolyT k e)
  | .addScale s e1 e2 => addScaleT s k (evalPolyT k e1) (evalPolyT k e2)
  | .mul e1 e2 => mulT k (evalPolyT k e1) (evalPolyT k e2)
  | .shift d e => shiftT k d (evalPolyT k e)

/-- Exact coefficient magnitude upper bound for `evalPolyT k e` on `0 .. k - 1`. -/
def boundPoly (k : Nat) : PolyExpr → Nat
  | .leaf l => maxAbsT k l
  | .add e1 e2 => boundPoly k e1 + boundPoly k e2
  | .sub e1 e2 => boundPoly k e1 + boundPoly k e2
  | .neg e => boundPoly k e
  | .scale s e => s.natAbs * boundPoly k e
  | .addScale s e1 e2 => s.natAbs * boundPoly k e1 + boundPoly k e2
  | .mul e1 e2 => k * (boundPoly k e1 * boundPoly k e2)
  | .shift _ e => boundPoly k e

theorem boundPoly_sound (k : Nat) : ∀ (e : PolyExpr) (n : Nat), n < k →
    -((boundPoly k e : Nat) : Int) ≤ getZ (evalPolyT k e) n ∧
      getZ (evalPolyT k e) n ≤ ((boundPoly k e : Nat) : Int) := by
  intro e
  induction e with
  | leaf l => exact maxAbsT_sound k l
  | add e1 e2 ih1 ih2 =>
    intro n hn
    rw [evalPolyT, getZ_addT k _ _ n hn, boundPoly, Int.natCast_add]
    have h1 := ih1 n hn
    have h2 := ih2 n hn
    omega
  | sub e1 e2 ih1 ih2 =>
    intro n hn
    rw [evalPolyT, getZ_subT k _ _ n hn, boundPoly, Int.natCast_add]
    have h1 := ih1 n hn
    have h2 := ih2 n hn
    omega
  | neg e ih =>
    intro n hn
    rw [evalPolyT, getZ_negT k _ n hn, boundPoly]
    have h1 := ih n hn
    omega
  | scale s e ih =>
    intro n hn
    rw [evalPolyT, getZ_scaleT s k _ n hn, boundPoly, Int.natCast_mul]
    have h1 := ih n hn
    exact mul_bounds_of_abs_le (by omega) (by omega) h1.1 h1.2
  | addScale s e1 e2 ih1 ih2 =>
    intro n hn
    rw [evalPolyT, getZ_addScaleT s k _ _ n hn, boundPoly, Int.natCast_add, Int.natCast_mul]
    have h1 := ih1 n hn
    have h2 := ih2 n hn
    have hm := mul_bounds_of_abs_le (by omega : -(s.natAbs : Int) ≤ s) (by omega : s ≤ (s.natAbs : Int)) h1.1 h1.2
    omega
  | mul e1 e2 ih1 ih2 =>
    intro n hn
    rw [evalPolyT, getZ_mulT k _ _ n hn, boundPoly, Int.natCast_mul, Int.natCast_mul]
    have hsum := sumRangeInt_bounds
      (fun i ↦ getZ (evalPolyT k e1) i * getZ (evalPolyT k e2) (n - i))
      ((boundPoly k e1 : Int) * (boundPoly k e2 : Int)) (n + 1)
      (fun i hi ↦ by
        have h1 := ih1 i (by omega)
        have h2 := ih2 (n - i) (by omega)
        exact mul_bounds_of_abs_le h1.1 h1.2 h2.1 h2.2)
    have hnn : (0 : Int) ≤ (boundPoly k e1 : Int) * (boundPoly k e2 : Int) :=
      Int.mul_nonneg (by omega) (by omega)
    have hnk : ((n + 1 : Nat) : Int) * ((boundPoly k e1 : Int) * (boundPoly k e2 : Int)) ≤
        (k : Int) * ((boundPoly k e1 : Int) * (boundPoly k e2 : Int)) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hnn
    omega
  | shift d e ih =>
    intro n hn
    rw [evalPolyT, getZ_shiftT k d _ n hn, boundPoly]
    split
    · omega
    · exact ih (n - d) (by omega)

/-- Evaluate a `PolyExpr` in `ℤ / mℤ` via binary-splitting Kronecker packing. -/
def evalPolyPackMod (b : Nat) (m : Int) (k : Nat) : PolyExpr → Int
  | .leaf l => packIntSplit b k l % m
  | .add e1 e2 => (evalPolyPackMod b m k e1 + evalPolyPackMod b m k e2) % m
  | .sub e1 e2 => (evalPolyPackMod b m k e1 - evalPolyPackMod b m k e2) % m
  | .neg e => (-evalPolyPackMod b m k e) % m
  | .scale s e => (s * evalPolyPackMod b m k e) % m
  | .addScale s e1 e2 => (s * evalPolyPackMod b m k e1 + evalPolyPackMod b m k e2) % m
  | .mul e1 e2 => (evalPolyPackMod b m k e1 * evalPolyPackMod b m k e2) % m
  | .shift d e => if k ≤ d then 0 else (((b ^ d : Nat) : Int) * evalPolyPackMod b m k e) % m

private theorem dvd_sub_of_emod (m x : Int) : m ∣ (x % m - x) := by
  refine ⟨-(x / m), ?_⟩
  rw [Int.emod_def, Int.mul_neg]
  omega

theorem dvd_evalPolyPackMod_sub_packInt (b k : Nat) : ∀ (e : PolyExpr),
    ((b ^ k : Nat) : Int) ∣
      (evalPolyPackMod b ((b ^ k : Nat) : Int) k e - packInt (b : Int) k (evalPolyT k e)) := by
  intro e
  induction e with
  | leaf l =>
    rw [evalPolyPackMod, evalPolyT, packIntSplit_eq_packInt]
    exact dvd_sub_of_emod ((b ^ k : Nat) : Int) _
  | add e1 e2 ih1 ih2 =>
    rw [evalPolyPackMod, evalPolyT, packInt_addT]
    obtain ⟨q0, hq0⟩ := dvd_sub_of_emod ((b ^ k : Nat) : Int)
      (evalPolyPackMod b ((b ^ k : Nat) : Int) k e1 + evalPolyPackMod b ((b ^ k : Nat) : Int) k e2)
    obtain ⟨q1, hq1⟩ := ih1
    obtain ⟨q2, hq2⟩ := ih2
    refine ⟨q0 + q1 + q2, ?_⟩
    rw [Int.mul_add, Int.mul_add]
    omega
  | sub e1 e2 ih1 ih2 =>
    rw [evalPolyPackMod, evalPolyT, packInt_subT]
    obtain ⟨q0, hq0⟩ := dvd_sub_of_emod ((b ^ k : Nat) : Int)
      (evalPolyPackMod b ((b ^ k : Nat) : Int) k e1 - evalPolyPackMod b ((b ^ k : Nat) : Int) k e2)
    obtain ⟨q1, hq1⟩ := ih1
    obtain ⟨q2, hq2⟩ := ih2
    refine ⟨q0 + q1 - q2, ?_⟩
    rw [Int.mul_sub, Int.mul_add]
    omega
  | neg e ih =>
    rw [evalPolyPackMod, evalPolyT, packInt_negT]
    obtain ⟨q0, hq0⟩ := dvd_sub_of_emod ((b ^ k : Nat) : Int)
      (-evalPolyPackMod b ((b ^ k : Nat) : Int) k e)
    obtain ⟨q1, hq1⟩ := ih
    refine ⟨q0 - q1, ?_⟩
    rw [Int.mul_sub]
    omega
  | scale s e ih =>
    rw [evalPolyPackMod, evalPolyT, packInt_scaleT]
    obtain ⟨q0, hq0⟩ := dvd_sub_of_emod ((b ^ k : Nat) : Int)
      (s * evalPolyPackMod b ((b ^ k : Nat) : Int) k e)
    obtain ⟨q1, hq1⟩ := ih
    refine ⟨q0 + s * q1, ?_⟩
    have h1 : s * evalPolyPackMod b ((b ^ k : Nat) : Int) k e -
        s * packInt (b : Int) k (evalPolyT k e) = ((b ^ k : Nat) : Int) * (s * q1) := by
      rw [← Int.mul_sub, hq1, ← Int.mul_assoc, Int.mul_comm s, Int.mul_assoc]
    rw [Int.mul_add]
    omega
  | addScale s e1 e2 ih1 ih2 =>
    rw [evalPolyPackMod, evalPolyT, packInt_addScaleT]
    obtain ⟨q0, hq0⟩ := dvd_sub_of_emod ((b ^ k : Nat) : Int)
      (s * evalPolyPackMod b ((b ^ k : Nat) : Int) k e1 + evalPolyPackMod b ((b ^ k : Nat) : Int) k e2)
    obtain ⟨q1, hq1⟩ := ih1
    obtain ⟨q2, hq2⟩ := ih2
    refine ⟨q0 + s * q1 + q2, ?_⟩
    have h1 : s * evalPolyPackMod b ((b ^ k : Nat) : Int) k e1 -
        s * packInt (b : Int) k (evalPolyT k e1) = ((b ^ k : Nat) : Int) * (s * q1) := by
      rw [← Int.mul_sub, hq1, ← Int.mul_assoc, Int.mul_comm s, Int.mul_assoc]
    rw [Int.mul_add, Int.mul_add]
    omega
  | mul e1 e2 ih1 ih2 =>
    rw [evalPolyPackMod, evalPolyT]
    obtain ⟨q0, hq0⟩ := dvd_sub_of_emod ((b ^ k : Nat) : Int)
      (evalPolyPackMod b ((b ^ k : Nat) : Int) k e1 * evalPolyPackMod b ((b ^ k : Nat) : Int) k e2)
    obtain ⟨q1, hq1⟩ := ih1
    obtain ⟨q2, hq2⟩ := ih2
    obtain ⟨qm, hqm⟩ := dvd_packInt_mul_sub_mulT b k (evalPolyT k e1) (evalPolyT k e2)
    refine ⟨q0 + q1 * evalPolyPackMod b ((b ^ k : Nat) : Int) k e2 +
        packInt (b : Int) k (evalPolyT k e1) * q2 + qm, ?_⟩
    have hprod :
        evalPolyPackMod b ((b ^ k : Nat) : Int) k e1 * evalPolyPackMod b ((b ^ k : Nat) : Int) k e2 -
          packInt (b : Int) k (evalPolyT k e1) * packInt (b : Int) k (evalPolyT k e2) =
        ((b ^ k : Nat) : Int) * (q1 * evalPolyPackMod b ((b ^ k : Nat) : Int) k e2) +
          ((b ^ k : Nat) : Int) * (packInt (b : Int) k (evalPolyT k e1) * q2) := by
      have ha : (evalPolyPackMod b ((b ^ k : Nat) : Int) k e1 - packInt (b : Int) k (evalPolyT k e1)) *
          evalPolyPackMod b ((b ^ k : Nat) : Int) k e2 =
          ((b ^ k : Nat) : Int) * (q1 * evalPolyPackMod b ((b ^ k : Nat) : Int) k e2) := by
        rw [hq1, Int.mul_assoc]
      have hb : packInt (b : Int) k (evalPolyT k e1) *
          (evalPolyPackMod b ((b ^ k : Nat) : Int) k e2 - packInt (b : Int) k (evalPolyT k e2)) =
          ((b ^ k : Nat) : Int) * (packInt (b : Int) k (evalPolyT k e1) * q2) := by
        rw [hq2, ← Int.mul_assoc, Int.mul_comm _ ((b ^ k : Nat) : Int), Int.mul_assoc]
      rw [Int.sub_mul] at ha
      rw [Int.mul_sub] at hb
      omega
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  | shift d e ih =>
    rw [evalPolyPackMod, evalPolyT]
    have hsh := dvd_packInt_shiftT b d k (evalPolyT k e)
    split
    · rename_i hle
      simp only [hle, ↓reduceIte] at hsh
      exact hsh
    · rename_i hlt
      simp only [hlt, ↓reduceIte] at hsh
      obtain ⟨q0, hq0⟩ := dvd_sub_of_emod ((b ^ k : Nat) : Int)
        (((b ^ d : Nat) : Int) * evalPolyPackMod b ((b ^ k : Nat) : Int) k e)
      obtain ⟨q1, hq1⟩ := ih
      obtain ⟨qs, hqs⟩ := hsh
      refine ⟨q0 + ((b ^ d : Nat) : Int) * q1 + qs, ?_⟩
      have h1 : ((b ^ d : Nat) : Int) * evalPolyPackMod b ((b ^ k : Nat) : Int) k e -
          ((b ^ d : Nat) : Int) * packInt (b : Int) k (evalPolyT k e) =
          ((b ^ k : Nat) : Int) * (((b ^ d : Nat) : Int) * q1) := by
        rw [← Int.mul_sub, hq1, ← Int.mul_assoc, Int.mul_comm _ ((b ^ k : Nat) : Int), Int.mul_assoc]
      rw [Int.mul_add, Int.mul_add]
      omega

/-- Automatic-bound Kronecker checker for `allZeroT k (evalPolyT k e) = true`. -/
def checkPolyZeroKron (k : Nat) (e : PolyExpr) : Bool :=
  let halfNat : Nat := boundPoly k e + 1
  let base : Nat := 2 * halfNat
  let modulus : Int := ((base ^ k : Nat) : Int)
  (evalPolyPackMod base modulus k e % modulus == 0)

theorem checkPolyZeroKron_sound {k : Nat} (e : PolyExpr)
    (h : checkPolyZeroKron k e = true) :
    allZeroT k (evalPolyT k e) = true := by
  simp only [checkPolyZeroKron, beq_iff_eq] at h
  let halfNat : Nat := boundPoly k e + 1
  have hhalf : 0 < halfNat := Nat.succ_pos _
  have hdvd_mod : (((2 * halfNat) ^ k : Nat) : Int) ∣
      evalPolyPackMod (2 * halfNat) (((2 * halfNat) ^ k : Nat) : Int) k e :=
    Int.dvd_iff_emod_eq_zero.mpr h
  have hdvd_sub := dvd_evalPolyPackMod_sub_packInt (2 * halfNat) k e
  have hdvd_pack : (((2 * halfNat) ^ k : Nat) : Int) ∣
      (packInt ((2 * halfNat : Nat) : Int) k (evalPolyT k e) -
        packInt ((2 * halfNat : Nat) : Int) k []) := by
    obtain ⟨q1, hq1⟩ := hdvd_mod
    obtain ⟨q2, hq2⟩ := hdvd_sub
    refine ⟨q1 - q2, ?_⟩
    rw [packInt_nil, Int.sub_zero, Int.mul_sub]
    omega
  have hB : ∀ n < k, -(halfNat : Int) < getZ (evalPolyT k e) n ∧
      getZ (evalPolyT k e) n < (halfNat : Int) := fun n hn ↦ by
    have hb := boundPoly_sound k e n hn
    change -((boundPoly k e + 1 : Nat) : Int) < _ ∧ _ < ((boundPoly k e + 1 : Nat) : Int)
    omega
  have h0 : ∀ n < k, -(halfNat : Int) < getZ [] n ∧ getZ [] n < (halfNat : Int) := fun _ _ ↦ by
    simp only [getZ_nil]; omega
  exact allZeroT_of_forall_getZ k (evalPolyT k e)
    (forall_getZ_of_dvd_packInt_sub hhalf k (evalPolyT k e) [] hB h0 hdvd_pack)

/-- Automatic-bound Kronecker checker for `eqTruncT k (evalPolyT k e) c = true`. -/
def checkPolyEqKron (k : Nat) (e : PolyExpr) (c : List Int) : Bool :=
  let halfNat : Nat := max (boundPoly k e) (maxAbsT k c) + 1
  let base : Nat := 2 * halfNat
  let modulus : Int := ((base ^ k : Nat) : Int)
  ((evalPolyPackMod base modulus k e - packIntSplit base k c) % modulus == 0)

theorem checkPolyEqKron_sound {k : Nat} (e : PolyExpr) (c : List Int)
    (h : checkPolyEqKron k e c = true) :
    eqTruncT k (evalPolyT k e) c = true := by
  simp only [checkPolyEqKron, beq_iff_eq] at h
  let halfNat : Nat := max (boundPoly k e) (maxAbsT k c) + 1
  have hhalf : 0 < halfNat := Nat.succ_pos _
  have hdvd_mod : (((2 * halfNat) ^ k : Nat) : Int) ∣
      (evalPolyPackMod (2 * halfNat) (((2 * halfNat) ^ k : Nat) : Int) k e -
        packIntSplit (2 * halfNat) k c) :=
    Int.dvd_iff_emod_eq_zero.mpr h
  rw [packIntSplit_eq_packInt] at hdvd_mod
  have hdvd_sub := dvd_evalPolyPackMod_sub_packInt (2 * halfNat) k e
  have hdvd_ec : (((2 * halfNat) ^ k : Nat) : Int) ∣
      (packInt ((2 * halfNat : Nat) : Int) k (evalPolyT k e) -
        packInt ((2 * halfNat : Nat) : Int) k c) := by
    obtain ⟨q1, hq1⟩ := hdvd_mod
    obtain ⟨q2, hq2⟩ := hdvd_sub
    refine ⟨q1 - q2, ?_⟩
    rw [Int.mul_sub]
    omega
  have hB1 : ∀ n < k, -(halfNat : Int) < getZ (evalPolyT k e) n ∧
      getZ (evalPolyT k e) n < (halfNat : Int) := fun n hn ↦ by
    have hb := boundPoly_sound k e n hn
    have hm : boundPoly k e ≤ max (boundPoly k e) (maxAbsT k c) := Nat.le_max_left _ _
    change -((max (boundPoly k e) (maxAbsT k c) + 1 : Nat) : Int) < _ ∧
      _ < ((max (boundPoly k e) (maxAbsT k c) + 1 : Nat) : Int)
    omega
  have hB2 : ∀ n < k, -(halfNat : Int) < getZ c n ∧
      getZ c n < (halfNat : Int) := fun n hn ↦ by
    have hb := maxAbsT_sound k c n hn
    have hm : maxAbsT k c ≤ max (boundPoly k e) (maxAbsT k c) := Nat.le_max_right _ _
    change -((max (boundPoly k e) (maxAbsT k c) + 1 : Nat) : Int) < _ ∧
      _ < ((max (boundPoly k e) (maxAbsT k c) + 1 : Nat) : Int)
    omega
  exact eqTruncT_of_forall_getZ k (evalPolyT k e) c
    (forall_getZ_of_dvd_packInt_sub hhalf k (evalPolyT k e) c hB1 hB2 hdvd_ec)

end TauTrack.PrimeLevel.PolyTruncExtraPure
