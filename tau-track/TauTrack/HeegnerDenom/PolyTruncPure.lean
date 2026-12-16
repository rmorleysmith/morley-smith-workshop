/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Zero-import truncated integer power-series arithmetic (`PolyTruncPure`)

Pure `Init` exact truncated `ℤ⟦X⟧ / (X^k)` arithmetic over `List Int`:
`addT`, `subT`, `scaleT`, `addScaleT`, `mulT`, `powT`, `shiftT`, `allZeroT`, `eqTruncT`.

Unlike Kronecker substitution (which packs all `k` coefficients into a single
`k * bits`-bit integer), `PolyTruncPure` keeps each coefficient as its own `Int`
(linear-time cons/tail traversals, zero `List.getD` indexing during evaluation).
Even for 7,500+ bit Bézout or weight-14 CM certificates at level `N = 233`,
`decide +kernel` completes in ~1–3 seconds at < 1 GB RSS.
-/

namespace TauTrack.HeegnerDenom.PolyTruncPure

/-- Safe `Int` list lookup defaulting to `0`. -/
def getZ (l : List Int) (n : Nat) : Int := l.getD n 0

@[simp] theorem getZ_nil (n : Nat) : getZ [] n = 0 := rfl
@[simp] theorem getZ_cons_zero (x : Int) (xs : List Int) : getZ (x :: xs) 0 = x := rfl
@[simp] theorem getZ_cons_succ (x : Int) (xs : List Int) (n : Nat) :
    getZ (x :: xs) (n + 1) = getZ xs n := rfl

theorem getZ_take (k : Nat) : ∀ (l : List Int) (n : Nat), n < k → getZ (l.take k) n = getZ l n := by
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro l n hn
    cases l with
    | nil => rfl
    | cons x xs =>
      cases n with
      | zero => rfl
      | succ m => exact ih xs m (by omega)

/-- Truncated sum `a + b` up to length `k` (indices `0 .. k - 1`). -/
def addT : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | _ + 1, [], [] => []
  | k + 1, x :: xs, [] => x :: addT k xs []
  | k + 1, [], y :: ys => y :: addT k [] ys
  | k + 1, x :: xs, y :: ys => (x + y) :: addT k xs ys

theorem getZ_addT : ∀ (k : Nat) (a b : List Int) (n : Nat), n < k →
    getZ (addT k a b) n = getZ a n + getZ b n := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro a b n hn
    cases a with
    | nil =>
      cases b with
      | nil => simp [addT]
      | cons y ys =>
        cases n with
        | zero => simp [addT]
        | succ m => simpa [addT] using ih [] ys m (by omega)
    | cons x xs =>
      cases b with
      | nil =>
        cases n with
        | zero => simp [addT]
        | succ m => simpa [addT] using ih xs [] m (by omega)
      | cons y ys =>
        cases n with
        | zero => rfl
        | succ m => exact ih xs ys m (by omega)

/-- Truncated difference `a - b` up to length `k`. -/
def subT : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | _ + 1, [], [] => []
  | k + 1, x :: xs, [] => x :: subT k xs []
  | k + 1, [], y :: ys => (-y) :: subT k [] ys
  | k + 1, x :: xs, y :: ys => (x - y) :: subT k xs ys

theorem getZ_subT : ∀ (k : Nat) (a b : List Int) (n : Nat), n < k →
    getZ (subT k a b) n = getZ a n - getZ b n := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro a b n hn
    cases a with
    | nil =>
      cases b with
      | nil => simp [subT]
      | cons y ys =>
        cases n with
        | zero => simp [subT]
        | succ m => simpa [subT] using ih [] ys m (by omega)
    | cons x xs =>
      cases b with
      | nil =>
        cases n with
        | zero => simp [subT]
        | succ m => simpa [subT] using ih xs [] m (by omega)
      | cons y ys =>
        cases n with
        | zero => rfl
        | succ m => exact ih xs ys m (by omega)

/-- Truncated scalar multiple `c * a` up to length `k`. -/
def scaleT (c : Int) : Nat → List Int → List Int
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => (c * x) :: scaleT c k xs

theorem getZ_scaleT (c : Int) : ∀ (k : Nat) (a : List Int) (n : Nat), n < k →
    getZ (scaleT c k a) n = c * getZ a n := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro a n hn
    cases a with
    | nil => simp [scaleT]
    | cons x xs =>
      cases n with
      | zero => rfl
      | succ m => exact ih xs m (by omega)

/-- Truncated fused multiply-add `c * a + b` up to length `k`. -/
def addScaleT (c : Int) : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | k + 1, [], ys => ys.take (k + 1)
  | k + 1, x :: xs, [] => (c * x) :: addScaleT c k xs []
  | k + 1, x :: xs, y :: ys => (c * x + y) :: addScaleT c k xs ys

theorem getZ_addScaleT (c : Int) : ∀ (k : Nat) (a b : List Int) (n : Nat), n < k →
    getZ (addScaleT c k a b) n = c * getZ a n + getZ b n := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro a b n hn
    cases a with
    | nil =>
      rw [addScaleT, getZ_take (k + 1) b n hn]
      simp
    | cons x xs =>
      cases b with
      | nil =>
        cases n with
        | zero => simp [addScaleT]
        | succ m => simpa [addScaleT] using ih xs [] m (by omega)
      | cons y ys =>
        cases n with
        | zero => rfl
        | succ m => exact ih xs ys m (by omega)

/-- Sum `f 0 + f 1 + … + f (n − 1)` in pure `Init`. -/
def sumRangeInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRangeInt f n + f n

theorem sumRangeInt_zero (f : Nat → Int) :
    ∀ n : Nat, (∀ i, i < n → f i = 0) → sumRangeInt f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumRangeInt, sumRangeInt_zero f n (fun i hi ↦ h i (by omega)), h n (by omega)]
    rfl

theorem sumRangeInt_succ_left (f : Nat → Int) :
    ∀ n : Nat, sumRangeInt f (n + 1) = f 0 + sumRangeInt (fun i ↦ f (i + 1)) n
  | 0 => by simp [sumRangeInt]
  | n + 1 => by
    rw [sumRangeInt, sumRangeInt_succ_left f n, sumRangeInt, Int.add_assoc]

/-- Truncated Cauchy product `a * b mod X^k` (pure linear cons/tail traversal, skips zero terms). -/
def mulT : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | _, [], _ => []
  | k + 1, a :: as, b =>
      let tail := mulT k as b
      if a == 0 then
        match tail with
        | [] => []
        | t :: ts => 0 :: t :: ts
      else
        addScaleT a (k + 1) b (0 :: tail)

theorem getZ_mulT : ∀ (k : Nat) (a b : List Int) (n : Nat), n < k →
    getZ (mulT k a b) n = sumRangeInt (fun i ↦ getZ a i * getZ b (n - i)) (n + 1) := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro a b n hn
    cases a with
    | nil =>
      simp only [mulT, getZ_nil]
      symm
      exact sumRangeInt_zero _ _ (fun _ _ ↦ by simp)
    | cons x xs =>
      rw [sumRangeInt_succ_left]
      simp only [getZ_cons_zero, Nat.sub_zero, getZ_cons_succ]
      unfold mulT
      dsimp only
      split
      · rename_i hx0
        have hx : x = 0 := beq_iff_eq.mp hx0
        subst hx
        simp only [Int.zero_mul, Int.zero_add]
        cases n with
        | zero =>
          cases htail : mulT k xs b <;> rfl
        | succ m =>
          have hsub : (fun i ↦ getZ xs i * getZ b (m + 1 - (i + 1))) =
              (fun i ↦ getZ xs i * getZ b (m - i)) := by
            funext i; congr 2; omega
          rw [hsub, ← ih xs b m (by omega)]
          cases htail : mulT k xs b with
          | nil => rfl
          | cons _ _ => rfl
      · rw [getZ_addScaleT x (k + 1) b (0 :: mulT k xs b) n hn]
        cases n with
        | zero => simp [sumRangeInt]
        | succ m =>
          have hsub : (fun i ↦ getZ xs i * getZ b (m + 1 - (i + 1))) =
              (fun i ↦ getZ xs i * getZ b (m - i)) := by
            funext i; congr 2; omega
          rw [getZ_cons_succ, hsub, ih xs b m (by omega)]

/-- Truncated integer power `a ^ e mod X^k` (puts recursive call on the left and literal `a` on the right so `powT` is O(e·k²) with zero re-reduction). -/
def powT (k : Nat) (a : List Int) : Nat → List Int
  | 0 => if k == 0 then [] else [1]
  | e + 1 => mulT k (powT k a e) a

/-- Helper for Cartier derivative `θ(∑ a_n X^n) = ∑ n·a_n X^n`. -/
def thetaTGo : Nat → Nat → List Int → List Int
  | _, 0, _ => []
  | _, _, [] => []
  | i, k + 1, x :: xs => ((i : Int) * x) :: thetaTGo (i + 1) k xs

theorem getZ_thetaTGo : ∀ (k i : Nat) (a : List Int) (n : Nat), n < k →
    getZ (thetaTGo i k a) n = ((i + n : Nat) : Int) * getZ a n := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro i a n hn
    cases a with
    | nil => simp [thetaTGo]
    | cons x xs =>
      cases n with
      | zero => simp [thetaTGo]
      | succ m =>
        rw [thetaTGo, getZ_cons_succ, ih (i + 1) xs m (by omega), getZ_cons_succ]
        have : i + 1 + m = i + (m + 1) := by omega
        rw [this]

/-- Truncated Cartier derivative `θ a mod X^k`. -/
def thetaT (k : Nat) (a : List Int) : List Int := thetaTGo 0 k a

theorem getZ_thetaT (k : Nat) (a : List Int) (n : Nat) (hn : n < k) :
    getZ (thetaT k a) n = (n : Int) * getZ a n := by
  simpa [thetaT] using getZ_thetaTGo k 0 a n hn

/-- Multiply by `X^d` truncated to length `k`. -/
def shiftT (k d : Nat) (a : List Int) : List Int :=
  if k ≤ d then [] else List.replicate d 0 ++ a.take (k - d)

theorem getZ_shiftT (k d : Nat) (a : List Int) (n : Nat) (hn : n < k) :
    getZ (shiftT k d a) n = if n < d then 0 else getZ a (n - d) := by
  unfold shiftT
  split
  · rename_i hkd
    have hnd : n < d := by omega
    simp [hnd]
  · rename_i hlt
    simp only [getZ, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate]
    split
    · rename_i hnd
      rw [List.getElem?_replicate]
      simp [hnd]
    · rename_i hnd
      have hsub : n - d < k - d := by omega
      have htake := getZ_take (k - d) a (n - d) hsub
      simpa only [getZ, List.getD_eq_getElem?_getD] using htake

/-- Check that the first `k` entries of `l` (defaulting to `0`) are all `0`. -/
def allZeroT : Nat → List Int → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, x :: xs => (x == 0) && allZeroT k xs

theorem allZeroT_sound : ∀ (k : Nat) (l : List Int),
    allZeroT k l = true → ∀ n < k, getZ l n = 0 := by
  intro k
  induction k with
  | zero => intro _ _ _ hn; omega
  | succ k ih =>
    intro l h n hn
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [allZeroT, Bool.and_eq_true, beq_iff_eq] at h
      cases n with
      | zero => exact h.1
      | succ m => exact ih xs h.2 m (by omega)

/-- Check that two lists agree on indices `0 .. k - 1` (defaulting to `0`). -/
def eqTruncT : Nat → List Int → List Int → Bool
  | 0, _, _ => true
  | _ + 1, [], [] => true
  | k + 1, x :: xs, [] => (x == 0) && allZeroT k xs
  | k + 1, [], y :: ys => (y == 0) && allZeroT k ys
  | k + 1, x :: xs, y :: ys => (x == y) && eqTruncT k xs ys

theorem eqTruncT_sound : ∀ (k : Nat) (a b : List Int),
    eqTruncT k a b = true → ∀ n < k, getZ a n = getZ b n := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hn; omega
  | succ k ih =>
    intro a b h n hn
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons y ys =>
        simp only [eqTruncT, Bool.and_eq_true, beq_iff_eq] at h
        cases n with
        | zero => exact h.1.symm
        | succ m => exact (allZeroT_sound k ys h.2 m (by omega)).symm
    | cons x xs =>
      cases b with
      | nil =>
        simp only [eqTruncT, Bool.and_eq_true, beq_iff_eq] at h
        cases n with
        | zero => exact h.1
        | succ m => exact allZeroT_sound k xs h.2 m (by omega)
      | cons y ys =>
        simp only [eqTruncT, Bool.and_eq_true, beq_iff_eq] at h
        cases n with
        | zero => exact h.1
        | succ m => exact ih xs ys h.2 m (by omega)

/-- Convert a `List Nat` to a `List Int`. -/
def ofNatList : List Nat → List Int
  | [] => []
  | x :: xs => (x : Int) :: ofNatList xs

theorem getZ_ofNatList : ∀ (l : List Nat) (n : Nat),
    getZ (ofNatList l) n = (l.getD n 0 : Int)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => getZ_ofNatList xs n

end TauTrack.HeegnerDenom.PolyTruncPure
