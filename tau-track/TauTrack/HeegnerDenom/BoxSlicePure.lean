/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-!
# Zero-import kernel arithmetic for packed theta histograms and Kronecker certificates

This module deliberately has **no imports** beyond Lean's `Init`, so downstream raw certificate
modules (`*_Raw.lean`) evaluate heavy `decide +kernel` checks with a ~40 MB baseline footprint
instead of loading Mathlib and TauCeti (~5 GB baseline).

`TauTrack.HeegnerDenom.BoxSliceBridge` proves exact definitional/propositional equalities between
these definitions and `TauTrack.BSDLadder.Kronecker.{sumZK, gpow, boxPow, pack, packI, packD}`.
-/

@[expose] public section

namespace TauTrack.HeegnerDenom.BoxSlicePure

/-- Structural-recursion sum of `p` over `−b, …, b` (pure `Init` mirror of `Kronecker.sumZK`). -/
def sumZKP (b : Nat) (p : Int → Nat) : Nat := go (2 * b + 1) where
  /-- Partial sum over `0, …, n − 1`. -/
  go : Nat → Nat
  | 0 => 0
  | k + 1 => go k + p ((k : Int) - b)

/-- Pure `Init` mirror of `Kronecker.gpow`. -/
def gpowP (B N : Nat) (q : Int) : Nat :=
  if 0 ≤ q ∧ q % 2 = 0 ∧ q ≤ 2 * (N : Int) then B ^ (q.toNat / 2) else 0

/-- Pure `Init` mirror of `Kronecker.boxPow`. -/
def boxPowP (B N : Nat) (f : Int → Int → Int → Int → Int) (b0 b1 b2 b3 : Nat) : Nat :=
  sumZKP b0 fun a ↦ sumZKP b1 fun b ↦ sumZKP b2 fun c ↦ sumZKP b3 fun d ↦ gpowP B N (f a b c d)

/-- Partial sum of `sumZKP.go` over `k ∈ [lo, lo + len)`. -/
def sumZKSliceP (b : Nat) (p : Int → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumZKSliceP b p lo n + p (((lo + n : Nat) : Int) - b)

theorem sumZKP_go_add (b : Nat) (p : Int → Nat) (lo len : Nat) :
    sumZKP.go b p (lo + len) = sumZKP.go b p lo + sumZKSliceP b p lo len := by
  induction len with
  | zero => simp [sumZKSliceP]
  | succ n ih => rw [← Nat.add_assoc, sumZKP.go, sumZKSliceP, ih, Nat.add_assoc]

/-- Slice of the outer `a`-loop of `boxPowP B N f b0 b1 b2 b3`. -/
def boxPowSliceP (B N : Nat) (f : Int → Int → Int → Int → Int) (b0 b1 b2 b3 lo len : Nat) : Nat :=
  sumZKSliceP b0 (fun a ↦ sumZKP b1 fun b ↦ sumZKP b2 fun c ↦ sumZKP b3 fun d ↦
    gpowP B N (f a b c d)) lo len

private def sumZKSlicesP (b : Nat) (p : Int → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | lo, len :: rest => sumZKSliceP b p lo len + sumZKSlicesP b p (lo + len) rest

private theorem sumZKP_go_slices (b : Nat) (p : Int → Nat) (lo : Nat) (ls : List Nat) :
    sumZKP.go b p (lo + ls.sum) = sumZKP.go b p lo + sumZKSlicesP b p lo ls := by
  induction ls generalizing lo with
  | nil => simp [sumZKSlicesP]
  | cons len rest ih =>
    simp only [List.sum_cons, sumZKSlicesP, ← Nat.add_assoc]
    rw [ih (lo + len), sumZKP_go_add, Nat.add_assoc]

/-- Sum of `boxPowSliceP` over consecutive slice lengths. -/
def boxPowSlicesP (B N : Nat) (f : Int → Int → Int → Int → Int) (b0 b1 b2 b3 : Nat) :
    Nat → List Nat → Nat
  | _, [] => 0
  | lo, len :: rest => boxPowSliceP B N f b0 b1 b2 b3 lo len +
      boxPowSlicesP B N f b0 b1 b2 b3 (lo + len) rest

theorem boxPowP_eq_slicesP (B N : Nat) (f : Int → Int → Int → Int → Int) (b0 b1 b2 b3 : Nat)
    (ls : List Nat) (h : ls.sum = 2 * b0 + 1) :
    boxPowP B N f b0 b1 b2 b3 = boxPowSlicesP B N f b0 b1 b2 b3 0 ls := by
  have h1 : boxPowP B N f b0 b1 b2 b3 = sumZKP.go b0
      (fun a ↦ sumZKP b1 fun b ↦ sumZKP b2 fun c ↦ sumZKP b3 fun d ↦ gpowP B N (f a b c d))
      (0 + ls.sum) := by
    rw [Nat.zero_add, h]; rfl
  rw [h1, sumZKP_go_slices]
  have h0 : sumZKP.go b0
      (fun a ↦ sumZKP b1 fun b ↦ sumZKP b2 fun c ↦ sumZKP b3 fun d ↦ gpowP B N (f a b c d)) 0 =
      0 := rfl
  rw [h0, Nat.zero_add]
  clear h h1 h0
  suffices ∀ lo, sumZKSlicesP b0
      (fun a ↦ sumZKP b1 fun b ↦ sumZKP b2 fun c ↦ sumZKP b3 fun d ↦ gpowP B N (f a b c d)) lo ls =
      boxPowSlicesP B N f b0 b1 b2 b3 lo ls from this 0
  induction ls with
  | nil => intro _; rfl
  | cons len rest ih =>
    intro lo
    simp only [sumZKSlicesP, boxPowSlicesP, boxPowSliceP, ih]

/-! ### Even-symmetry halving (`f(−a, −b, −c, −d) = f(a, b, c, d)`) -/

theorem sumZKSliceP_add (b : Nat) (p : Int → Nat) (lo n m : Nat) :
    sumZKSliceP b p lo (n + m) = sumZKSliceP b p lo n + sumZKSliceP b p (lo + n) m := by
  induction m with
  | zero => simp [sumZKSliceP]
  | succ m ih =>
    rw [← Nat.add_assoc, sumZKSliceP, sumZKSliceP, ih, Nat.add_assoc, Nat.add_assoc]

theorem sumZKSliceP_rev (b : Nat) (p : Int → Nat) (lo n : Nat) (h : lo + n ≤ 2 * b + 1) :
    sumZKSliceP b (fun x ↦ p (-x)) lo n = sumZKSliceP b p (2 * b + 1 - (lo + n)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : lo + n ≤ 2 * b := by omega
    have h2 : 2 * b + 1 - (lo + (n + 1)) + 1 = 2 * b + 1 - (lo + n) := by omega
    have h3 : (((2 * b + 1 - (lo + (n + 1)) : Nat) : Int) - (b : Int)) =
        -(((lo + n : Nat) : Int) - (b : Int)) := by omega
    rw [sumZKSliceP, ih (by omega)]
    have hrhs : sumZKSliceP b p (2 * b + 1 - (lo + (n + 1))) (n + 1) =
        sumZKSliceP b p (2 * b + 1 - (lo + (n + 1))) 1 +
          sumZKSliceP b p (2 * b + 1 - (lo + n)) n := by
      have := sumZKSliceP_add b p (2 * b + 1 - (lo + (n + 1))) 1 n
      rw [show 1 + n = n + 1 by omega, h2] at this
      exact this
    rw [hrhs, Nat.add_comm]
    congr 1
    simp only [sumZKSliceP, Nat.zero_add, Nat.add_zero, h3]

theorem sumZKP_neg (b : Nat) (p : Int → Nat) :
    sumZKP b (fun x ↦ p (-x)) = sumZKP b p := by
  have h1 : ∀ f : Int → Nat, sumZKP b f = sumZKSliceP b f 0 (2 * b + 1) := fun f ↦ by
    have := sumZKP_go_add b f 0 (2 * b + 1)
    rw [Nat.zero_add] at this
    change sumZKP.go b f (2 * b + 1) = sumZKSliceP b f 0 (2 * b + 1)
    rw [this]; exact Nat.zero_add _
  rw [h1, h1]
  have hr := sumZKSliceP_rev b p 0 (2 * b + 1) (by omega)
  simp only [Nat.zero_add, Nat.sub_self] at hr
  exact hr

theorem sumZKSliceP_eq_slicesP (b : Nat) (p : Int → Nat) (lo : Nat) (ls : List Nat) :
    sumZKSliceP b p lo ls.sum = sumZKSlicesP b p lo ls := by
  induction ls generalizing lo with
  | nil => rfl
  | cons len rest ih =>
    simp only [List.sum_cons, sumZKSlicesP]
    rw [sumZKSliceP_add, ih]

theorem boxPowSliceP_eq_slicesP (B N : Nat) (f : Int → Int → Int → Int → Int)
    (b0 b1 b2 b3 lo : Nat) (ls : List Nat) :
    boxPowSliceP B N f b0 b1 b2 b3 lo ls.sum = boxPowSlicesP B N f b0 b1 b2 b3 lo ls := by
  unfold boxPowSliceP
  rw [sumZKSliceP_eq_slicesP]
  induction ls generalizing lo with
  | nil => rfl
  | cons len rest ih =>
    simp only [sumZKSlicesP, boxPowSlicesP, boxPowSliceP, ih]

/-- For an even quaternary form `f(−a, −b, −c, −d) = f(a, b, c, d)`, `boxPowP` equals the
`a = 0` slice plus twice the `a ∈ [1, b0]` slices (cutting kernel work in half). -/
theorem boxPowP_eq_even_slicesP (B N : Nat) (f : Int → Int → Int → Int → Int)
    (heven : ∀ a b c d, f (-a) (-b) (-c) (-d) = f a b c d)
    (b0 b1 b2 b3 : Nat) (ls : List Nat) (h : ls.sum = b0) :
    boxPowP B N f b0 b1 b2 b3 =
      boxPowSliceP B N f b0 b1 b2 b3 b0 1 + 2 * boxPowSlicesP B N f b0 b1 b2 b3 (b0 + 1) ls := by
  let inner : Int → Nat := fun a ↦
    sumZKP b1 fun b ↦ sumZKP b2 fun c ↦ sumZKP b3 fun d ↦ gpowP B N (f a b c d)
  have hinner : ∀ a, inner (-a) = inner a := fun a ↦ by
    dsimp only [inner]
    rw [← sumZKP_neg b1]
    congr 1; funext b
    rw [← sumZKP_neg b2]
    congr 1; funext c
    rw [← sumZKP_neg b3]
    congr 1; funext d
    rw [heven]
  have hfull : boxPowP B N f b0 b1 b2 b3 = sumZKSliceP b0 inner 0 (2 * b0 + 1) := by
    have := sumZKP_go_add b0 inner 0 (2 * b0 + 1)
    rw [Nat.zero_add] at this
    change sumZKP.go b0 inner (2 * b0 + 1) = _
    rw [this]; exact Nat.zero_add _
  rw [hfull, show 2 * b0 + 1 = b0 + 1 + b0 by omega,
    sumZKSliceP_add, sumZKSliceP_add]
  simp only [Nat.zero_add]
  have hneg : sumZKSliceP b0 inner 0 b0 = sumZKSliceP b0 inner (b0 + 1) b0 := by
    have hr := sumZKSliceP_rev b0 inner 0 b0 (by omega)
    simp only [hinner, Nat.zero_add, show 2 * b0 + 1 - b0 = b0 + 1 by omega] at hr
    exact hr
  rw [hneg]
  have h0 : sumZKSliceP b0 inner b0 1 = boxPowSliceP B N f b0 b1 b2 b3 b0 1 := rfl
  have hpos : sumZKSliceP b0 inner (b0 + 1) b0 = boxPowSlicesP B N f b0 b1 b2 b3 (b0 + 1) ls := by
    calc sumZKSliceP b0 inner (b0 + 1) b0
        = boxPowSliceP B N f b0 b1 b2 b3 (b0 + 1) ls.sum := by rw [h]; rfl
      _ = boxPowSlicesP B N f b0 b1 b2 b3 (b0 + 1) ls :=
            boxPowSliceP_eq_slicesP B N f b0 b1 b2 b3 (b0 + 1) ls
  rw [h0, hpos]
  omega

/-- Pure `Init` mirror of `Kronecker.pack`. -/
def packP (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * packP B xs

theorem packP_add (B : Nat) (l1 l2 : List Nat) (h : l1.length = l2.length) :
    packP B l1 + packP B l2 = packP B (List.zipWith (· + ·) l1 l2) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    cases l2 with
    | nil => cases h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [packP, List.zipWith_cons_cons, ← ih ys h, Nat.mul_add]
      omega

theorem mul_packP (B c : Nat) (l : List Nat) :
    c * packP B l = packP B (l.map (c * ·)) := by
  induction l with
  | nil => simp [packP]
  | cons x xs ih =>
    simp only [packP, List.map_cons, Nat.mul_add, ← ih]
    rw [← Nat.mul_assoc, Nat.mul_comm c B, Nat.mul_assoc]

/-- Pure `Init` mirror of `Kronecker.packI`. -/
def packIP (B : Int) : List Nat → Int
  | [] => 0
  | x :: xs => (x : Int) + B * packIP B xs

/-- Pure `Init` mirror of `Kronecker.packD`. -/
def packDP (B : Int) : Nat → List Nat → Int
  | _, [] => 0
  | i, x :: xs => (i : Int) * (x : Int) + B * packDP B (i + 1) xs

/-- Horner evaluation over `Int` for a signed integer coefficient list. -/
def packZP (B : Int) : List Int → Int
  | [] => 0
  | x :: xs => x + B * packZP B xs

/-- `ℓ¹` norm of a signed integer coefficient list. -/
def packZAbsP : List Int → Int
  | [] => 0
  | x :: xs => (x.natAbs : Int) + packZAbsP xs

/-- Product modulo `M`. -/
def mulModP (M : Int) (a b : Int) : Int := (a * b) % M

/-- Power modulo `M` by recursion on the exponent. -/
def powModP (M : Int) (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => (powModP M a n * a) % M

end TauTrack.HeegnerDenom.BoxSlicePure
