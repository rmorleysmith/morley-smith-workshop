/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.HeegnerDenom.BoxSlicePure

/-!
# Fast zero-import Cholesky-pruned 64-bucket packed theta histogram kernel

Evaluates `boxPowSliceP (2 ^ bits) M q b0 b1 b2 b3 lo len` without ever building
full `bits * (M + 1)`-bit integers or calling `Nat.pow`:

1. **64-leaf bucket tree (`B64`)**: splits `[0, 64 * W)` into 64 leaves of width `W`
   (each leaf is only `bits * W` bits, e.g. ~528 bits instead of 33,000 bits), updating
   the target leaf via `1 <<< (bits * (m % W))` in O(1) depth.
2. **Exact integer Cholesky/Schur ellipsoid pruning (`quadRange`)**: given an exact
   lower-triangular integer Cholesky decomposition
   `D * q(a, b, c, d) = w0*a² + w1*(v10*a + v11*b)² + w2*(v20*a + v21*b + v22*c)² + w3*(v30*a + v31*b + v32*c + v33*d)²`,
   each nested loop (`b`, `c`, `d`) restricts directly to the exact `Nat.sqrt`-bounded
   ellipsoid interval `[lo', hi'] ⊆ [-b_i, b_i]`, skipping all exterior points in O(1).

Zero imports beyond `BoxSlicePure` (pure `Init`), so raw certificate modules stay at
~40 MB baseline and prove `boxPowP (2 ^ bits) M q b0 b1 b2 b3 = packP (2 ^ bits) sh`
by bridging straight into `BoxSliceBridge.agree_thetaZ_of_boxPowP`.
-/

namespace TauTrack.HeegnerDenom.FastThetaPure

open TauTrack.HeegnerDenom.BoxSlicePure

/-! ### 3-level 64-bucket packed accumulator (`B4 → B16 → B64`) -/

structure B4 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  deriving DecidableEq

def B4.zero : B4 := ⟨0, 0, 0, 0⟩

def B4.addVal (t : B4) (i v : Nat) : B4 :=
  match i with
  | 0 => ⟨t.a0 + v, t.a1, t.a2, t.a3⟩
  | 1 => ⟨t.a0, t.a1 + v, t.a2, t.a3⟩
  | 2 => ⟨t.a0, t.a1, t.a2 + v, t.a3⟩
  | _ => ⟨t.a0, t.a1, t.a2, t.a3 + v⟩

def B4.eval (S : Nat) (t : B4) : Nat :=
  t.a0 + S * (t.a1 + S * (t.a2 + S * t.a3))

theorem B4.eval_zero (S : Nat) : B4.zero.eval S = 0 := by
  simp [B4.zero, B4.eval]

theorem B4.eval_addVal (S : Nat) (t : B4) (i v : Nat) (hi : i < 4) :
    (t.addVal i v).eval S = t.eval S + v * S ^ i := by
  match i with
  | 0 => simp [B4.addVal, B4.eval, Nat.add_assoc, Nat.add_comm]
  | 1 =>
    simp only [B4.addVal, B4.eval, Nat.pow_one, Nat.mul_add]
    rw [Nat.mul_comm S v]
    omega
  | 2 =>
    simp only [B4.addVal, B4.eval, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    have h1 : S * (S * v) = v * (S * S) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (S * S) v]
    omega
  | 3 =>
    simp only [B4.addVal, B4.eval, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    have h1 : S * (S * (S * v)) = v * (S * S * S) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (S * S * S) v]
    omega
  | _ + 4 => omega

structure B16 where
  b0 : B4
  b1 : B4
  b2 : B4
  b3 : B4
  deriving DecidableEq

def B16.zero : B16 := ⟨B4.zero, B4.zero, B4.zero, B4.zero⟩

def B16.addVal (t : B16) (i v : Nat) : B16 :=
  let r := i % 4
  match i / 4 with
  | 0 => ⟨t.b0.addVal r v, t.b1, t.b2, t.b3⟩
  | 1 => ⟨t.b0, t.b1.addVal r v, t.b2, t.b3⟩
  | 2 => ⟨t.b0, t.b1, t.b2.addVal r v, t.b3⟩
  | _ => ⟨t.b0, t.b1, t.b2, t.b3.addVal r v⟩

def B16.eval (S : Nat) (t : B16) : Nat :=
  let S4 := S ^ 4
  t.b0.eval S + S4 * (t.b1.eval S + S4 * (t.b2.eval S + S4 * t.b3.eval S))

theorem B16.eval_zero (S : Nat) : B16.zero.eval S = 0 := by
  simp [B16.zero, B16.eval, B4.eval_zero]

theorem B16.eval_addVal (S : Nat) (t : B16) (i v : Nat) (hi : i < 16) :
    (t.addVal i v).eval S = t.eval S + v * S ^ i := by
  have hr : i % 4 < 4 := Nat.mod_lt i (by omega)
  have hq : i / 4 < 4 := by omega
  have hdiv : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
  have hsplit : S ^ i = S ^ (i % 4) * (S ^ 4) ^ (i / 4) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm, hdiv]
  rw [hsplit, ← Nat.mul_assoc]
  unfold B16.addVal B16.eval
  dsimp only
  generalize S ^ 4 = K at hsplit ⊢
  generalize hq_eq : i / 4 = q at hq ⊢
  match q with
  | 0 =>
    simp only [Nat.pow_zero, Nat.mul_one, B4.eval_addVal S _ _ _ hr]
    omega
  | 1 =>
    simp only [Nat.pow_one, B4.eval_addVal S _ _ _ hr, Nat.mul_add]
    have h1 : K * (v * S ^ (i % 4)) = v * S ^ (i % 4) * K := Nat.mul_comm _ _
    omega
  | 2 =>
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, B4.eval_addVal S _ _ _ hr, Nat.mul_add]
    have h1 : K * (K * (v * S ^ (i % 4))) = v * S ^ (i % 4) * (K * K) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (K * K)]
    omega
  | 3 =>
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, B4.eval_addVal S _ _ _ hr, Nat.mul_add]
    have h1 : K * (K * (K * (v * S ^ (i % 4)))) =
        v * S ^ (i % 4) * (K * K * K) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (K * K * K)]
    omega
  | _ + 4 => omega

structure B64 where
  c0 : B16
  c1 : B16
  c2 : B16
  c3 : B16
  deriving DecidableEq

def B64.zero : B64 := ⟨B16.zero, B16.zero, B16.zero, B16.zero⟩

def B64.addVal (t : B64) (i v : Nat) : B64 :=
  let r := i % 16
  match i / 16 with
  | 0 => ⟨t.c0.addVal r v, t.c1, t.c2, t.c3⟩
  | 1 => ⟨t.c0, t.c1.addVal r v, t.c2, t.c3⟩
  | 2 => ⟨t.c0, t.c1, t.c2.addVal r v, t.c3⟩
  | _ => ⟨t.c0, t.c1, t.c2, t.c3.addVal r v⟩

def B64.eval (S : Nat) (t : B64) : Nat :=
  let S16 := S ^ 16
  t.c0.eval S + S16 * (t.c1.eval S + S16 * (t.c2.eval S + S16 * t.c3.eval S))

theorem B64.eval_zero (S : Nat) : B64.zero.eval S = 0 := by
  simp [B64.zero, B64.eval, B16.eval_zero]

theorem B64.eval_addVal (S : Nat) (t : B64) (i v : Nat) (hi : i < 64) :
    (t.addVal i v).eval S = t.eval S + v * S ^ i := by
  have hr : i % 16 < 16 := Nat.mod_lt i (by omega)
  have hq : i / 16 < 4 := by omega
  have hdiv : 16 * (i / 16) + i % 16 = i := Nat.div_add_mod i 16
  have hsplit : S ^ i = S ^ (i % 16) * (S ^ 16) ^ (i / 16) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm, hdiv]
  rw [hsplit, ← Nat.mul_assoc]
  unfold B64.addVal B64.eval
  dsimp only
  generalize S ^ 16 = K at hsplit ⊢
  generalize hq_eq : i / 16 = q at hq ⊢
  match q with
  | 0 =>
    simp only [Nat.pow_zero, Nat.mul_one, B16.eval_addVal S _ _ _ hr]
    omega
  | 1 =>
    simp only [Nat.pow_one, B16.eval_addVal S _ _ _ hr, Nat.mul_add]
    have h1 : K * (v * S ^ (i % 16)) = v * S ^ (i % 16) * K := Nat.mul_comm _ _
    omega
  | 2 =>
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, B16.eval_addVal S _ _ _ hr, Nat.mul_add]
    have h1 : K * (K * (v * S ^ (i % 16))) = v * S ^ (i % 16) * (K * K) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (K * K)]
    omega
  | 3 =>
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, B16.eval_addVal S _ _ _ hr, Nat.mul_add]
    have h1 : K * (K * (K * (v * S ^ (i % 16)))) =
        v * S ^ (i % 16) * (K * K * K) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (K * K * K)]
    omega
  | _ + 4 => omega

/-- Add `c * (2 ^ bits) ^ m` into the appropriate `B64` bucket using a small shift. -/
def B64.addScaled (bits W : Nat) (t : B64) (m c : Nat) : B64 :=
  t.addVal (m / W) (c <<< (bits * (m % W)))

theorem B64.eval_addScaled (bits W : Nat) (_hW : 0 < W) (t : B64) (m c : Nat) (hm : m < 64 * W) :
    (t.addScaled bits W m c).eval (2 ^ (bits * W)) = t.eval (2 ^ (bits * W)) + c * (2 ^ bits) ^ m := by
  have hq : m / W < 64 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
  unfold B64.addScaled
  rw [B64.eval_addVal _ _ _ _ hq, Nat.shiftLeft_eq, Nat.mul_assoc]
  congr 2
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_assoc bits W (m / W), ← Nat.mul_add]
  congr 1
  congr 1
  have hdm : W * (m / W) + m % W = m := Nat.div_add_mod m W
  omega

/-- Pack a `List Nat` into `B64` buckets (linear time, small integer shifts). -/
def B64.packListGo (bits W : Nat) : Nat → B64 → List Nat → B64
  | _, acc, [] => acc
  | m, acc, x :: xs => B64.packListGo bits W (m + 1) (acc.addScaled bits W m x) xs

def B64.packList (bits W : Nat) (l : List Nat) : B64 :=
  B64.packListGo bits W 0 B64.zero l

theorem B64.eval_packListGo (bits W : Nat) (hW : 0 < W) :
    ∀ (l : List Nat) (m : Nat) (acc : B64), m + l.length ≤ 64 * W →
      (B64.packListGo bits W m acc l).eval (2 ^ (bits * W)) =
        acc.eval (2 ^ (bits * W)) + (2 ^ bits) ^ m * packP (2 ^ bits) l
  | [], m, acc, _ => by simp [B64.packListGo, packP]
  | x :: xs, m, acc, hlen => by
    simp only [List.length_cons] at hlen
    have hm : m < 64 * W := by omega
    have hrest : (m + 1) + xs.length ≤ 64 * W := by omega
    simp only [B64.packListGo, packP]
    rw [B64.eval_packListGo bits W hW xs (m + 1) _ hrest,
      B64.eval_addScaled bits W hW acc m x hm, Nat.mul_add]
    have h1 : (2 ^ bits) ^ m * x = x * (2 ^ bits) ^ m := Nat.mul_comm _ _
    have h2 : (2 ^ bits) ^ (m + 1) * packP (2 ^ bits) xs =
        (2 ^ bits) ^ m * (2 ^ bits * packP (2 ^ bits) xs) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    omega

theorem B64.eval_packList (bits W : Nat) (hW : 0 < W) (l : List Nat) (hl : l.length ≤ 64 * W) :
    (B64.packList bits W l).eval (2 ^ (bits * W)) = packP (2 ^ bits) l := by
  unfold B64.packList
  rw [B64.eval_packListGo bits W hW l 0 B64.zero (by omega), B64.eval_zero, Nat.pow_zero,
    Nat.zero_add, Nat.one_mul]

/-! ### Point accumulator and range folding -/

/-- Add one lattice point `(a, b, c, d)` with norm `q` into `B64`. -/
def addPointB64 (bits W M : Nat) (q : Int) (acc : B64) : B64 :=
  if 0 ≤ q ∧ q % 2 = 0 ∧ q ≤ 2 * (M : Int) then
    acc.addScaled bits W (q.toNat / 2) 1
  else acc

theorem eval_addPointB64 (bits W M : Nat) (hW : 0 < W) (hM : M < 64 * W) (q : Int) (acc : B64) :
    (addPointB64 bits W M q acc).eval (2 ^ (bits * W)) =
      acc.eval (2 ^ (bits * W)) + gpowP (2 ^ bits) M q := by
  unfold addPointB64 gpowP
  split
  · rename_i h
    have hm : q.toNat / 2 < 64 * W := by omega
    rw [B64.eval_addScaled bits W hW acc (q.toNat / 2) 1 hm, Nat.one_mul]
  · simp

/-- Sum of `g` over `lo, lo + 1, …, lo + len − 1`. -/
def sumRange (lo : Int) (g : Int → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange lo g n + g (lo + (n : Int))

theorem sumRange_add (lo : Int) (g : Int → Nat) (n m : Nat) :
    sumRange lo g (n + m) = sumRange lo g n + sumRange (lo + (n : Int)) g m := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [← Nat.add_assoc, sumRange, sumRange, ih, Nat.add_assoc]
    have hidx : lo + ((n + m : Nat) : Int) = lo + (n : Int) + (m : Int) := by omega
    rw [hidx]

theorem sumRange_eq_zero (lo : Int) (g : Int → Nat) :
    ∀ n : Nat, (∀ k : Nat, k < n → g (lo + (k : Int)) = 0) → sumRange lo g n = 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumRange, sumRange_eq_zero lo g n (fun k hk ↦ h k (by omega)), h n (by omega)]

theorem sumZKSliceP_eq_sumRange (b : Nat) (g : Int → Nat) (lo len : Nat) :
    sumZKSliceP b g lo len = sumRange ((lo : Int) - (b : Int)) g len := by
  induction len with
  | zero => rfl
  | succ n ih =>
    rw [sumZKSliceP, sumRange, ih]
    congr 2
    omega

theorem sumZKP_eq_sumRange (b : Nat) (g : Int → Nat) :
    sumZKP b g = sumRange (-(b : Int)) g (2 * b + 1) := by
  have h1 : sumZKP b g = sumZKSliceP b g 0 (2 * b + 1) := by
    have := sumZKP_go_add b g 0 (2 * b + 1)
    rw [Nat.zero_add] at this
    change sumZKP.go b g (2 * b + 1) = _
    rw [this]; exact Nat.zero_add _
  rw [h1, sumZKSliceP_eq_sumRange]
  have h0 : ((0 : Nat) : Int) - (b : Int) = -(b : Int) := by omega
  rw [h0]

/-- Tail-recursive `B64` accumulator over `lo, …, lo + len − 1`. -/
def foldRange (lo : Int) (step : Int → B64 → B64) : Nat → B64 → B64
  | 0, acc => acc
  | n + 1, acc => foldRange lo step n (step (lo + (n : Int)) acc)

theorem eval_foldRange (S : Nat) (lo : Int) (step : Int → B64 → B64) (g : Int → Nat)
    (hstep : ∀ x acc, (step x acc).eval S = acc.eval S + g x) :
    ∀ (n : Nat) (acc : B64), (foldRange lo step n acc).eval S = acc.eval S + sumRange lo g n
  | 0, acc => by simp [foldRange, sumRange]
  | n + 1, acc => by
    rw [foldRange, eval_foldRange S lo step g hstep n, hstep, sumRange]
    omega

/-- Clipped `B64` accumulator over `[max (−b) rLo, min b rHi]`. -/
def foldClipped (b : Nat) (rLo rHi : Int) (step : Int → B64 → B64) (acc : B64) : B64 :=
  let lo' := max (-(b : Int)) rLo
  let hi' := min (b : Int) rHi
  if hi' < lo' then acc
  else foldRange lo' step ((hi' - lo').toNat + 1) acc

theorem eval_foldClipped (S : Nat) (b : Nat) (rLo rHi : Int)
    (step : Int → B64 → B64) (g : Int → Nat)
    (hstep : ∀ x acc, (step x acc).eval S = acc.eval S + g x)
    (hout : ∀ x : Int, (x < rLo ∨ rHi < x) → g x = 0)
    (acc : B64) :
    (foldClipped b rLo rHi step acc).eval S = acc.eval S + sumZKP b g := by
  rw [sumZKP_eq_sumRange]
  unfold foldClipped
  dsimp only
  split
  · rename_i hlt
    have hzero : sumRange (-(b : Int)) g (2 * b + 1) = 0 := by
      apply sumRange_eq_zero
      intro k hk
      apply hout
      omega
    rw [hzero, Nat.add_zero]
  · rename_i hge
    rw [eval_foldRange S _ step g hstep]
    congr 1
    let lo' : Int := max (-(b : Int)) rLo
    let hi' : Int := min (b : Int) rHi
    let n1 : Nat := (lo' - (-(b : Int))).toNat
    let n2 : Nat := (hi' - lo').toNat + 1
    let n3 : Nat := ((b : Int) - hi').toNat
    have hsum_len : 2 * b + 1 = n1 + (n2 + n3) := by omega
    have hsplit : sumRange (-(b : Int)) g (2 * b + 1) =
        sumRange (-(b : Int)) g n1 +
          (sumRange (-(b : Int) + (n1 : Int)) g n2 +
           sumRange (-(b : Int) + (n1 : Int) + (n2 : Int)) g n3) := by
      rw [hsum_len, sumRange_add, sumRange_add]
    rw [hsplit]
    have h1 : sumRange (-(b : Int)) g n1 = 0 := by
      apply sumRange_eq_zero
      intro k hk
      apply hout
      omega
    have hlo : (-(b : Int)) + (n1 : Int) = lo' := by omega
    have h3 : sumRange ((-(b : Int)) + (n1 : Int) + (n2 : Int)) g n3 = 0 := by
      apply sumRange_eq_zero
      intro k hk
      apply hout
      omega
    rw [h1, h3, hlo, Nat.zero_add, Nat.add_zero]
    rfl

/-! ### Exact `Nat.sqrt` quadratic interval bound (`quadRange`) -/

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

/-- Interval `[lo, hi]` containing all `x : Int` with `w * (L + v * x)² ≤ rem` (for `w, v > 0`). -/
def quadRange (rem w v L : Int) : Int × Int :=
  if rem < 0 then (1, 0)
  else
    let r : Int := (Nat.sqrt (rem.toNat / w.toNat) : Int)
    ((-r - L) / v, (r - L) / v + 1)

theorem lt_of_not_mem_quadRange {rem w v L x : Int} (hw : 0 < w) (hv : 0 < v)
    (hx : x < (quadRange rem w v L).1 ∨ (quadRange rem w v L).2 < x) :
    rem < w * ((L + v * x) * (L + v * x)) := by
  unfold quadRange at hx
  split at hx
  · rename_i hneg
    have hsq : 0 ≤ (L + v * x) * (L + v * x) := int_mul_self_nonneg (L + v * x)
    have hmul : 0 ≤ w * ((L + v * x) * (L + v * x)) := Int.mul_nonneg (by omega) hsq
    omega
  · rename_i hnn
    dsimp only at hx
    let s : Nat := Nat.sqrt (rem.toNat / w.toNat)
    change x < (-(s : Int) - L) / v ∨ ((s : Int) - L) / v + 1 < x at hx
    have hsqrt : rem.toNat / w.toNat < (s + 1) * (s + 1) := by
      have := Nat.lt_succ_sqrt (rem.toNat / w.toNat)
      omega
    have habs : s + 1 ≤ (L + v * x).natAbs := by
      rcases hx with hlo | hhi
      · have h1 : v * (x + 1) ≤ v * ((-(s : Int) - L) / v) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h2 : v * ((-(s : Int) - L) / v) ≤ -(s : Int) - L := by
          have := Int.mul_ediv_add_emod (-(s : Int) - L) v
          have := Int.emod_nonneg (-(s : Int) - L) (by omega : v ≠ 0)
          omega
        have h3 : L + v * x ≤ -((s : Int) + 1) := by
          have : v * (x + 1) = v * x + v := by rw [Int.mul_add, Int.mul_one]
          omega
        omega
      · have h1 : ((s : Int) - L) / v + 1 ≤ x := by omega
        have h2 : v * (((s : Int) - L) / v + 1) ≤ v * x :=
          Int.mul_le_mul_of_nonneg_left h1 (by omega)
        have h3 : (s : Int) - L < v * (((s : Int) - L) / v + 1) := by
          have hdm := Int.mul_ediv_add_emod ((s : Int) - L) v
          have hlt := Int.emod_lt_of_pos ((s : Int) - L) hv
          have : v * (((s : Int) - L) / v + 1) = v * (((s : Int) - L) / v) + v := by
            rw [Int.mul_add, Int.mul_one]
          omega
        omega
    have hsq_nat : (s + 1) * (s + 1) ≤ (L + v * x).natAbs * (L + v * x).natAbs :=
      Nat.mul_le_mul habs habs
    have hgt_div : rem.toNat / w.toNat < (L + v * x).natAbs * (L + v * x).natAbs :=
      Nat.lt_of_lt_of_le hsqrt hsq_nat
    have hgt_rem : rem.toNat < w.toNat * ((L + v * x).natAbs * (L + v * x).natAbs) := by
      have hdm := Nat.div_add_mod rem.toNat w.toNat
      have hmod := Nat.mod_lt rem.toNat (by omega : 0 < w.toNat)
      have hle : w.toNat * (rem.toNat / w.toNat + 1) ≤
          w.toNat * ((L + v * x).natAbs * (L + v * x).natAbs) :=
        Nat.mul_le_mul_left w.toNat hgt_div
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    have hcast : (((L + v * x).natAbs * (L + v * x).natAbs : Nat) : Int) =
        ((L + v * x) * (L + v * x) : Int) := by
      rw [Int.natCast_mul, Int.natAbs_mul_self']
    have hgt_int : (rem.toNat : Int) < (w.toNat : Int) * ((L + v * x) * (L + v * x)) := by
      have := Int.ofNat_lt.mpr hgt_rem
      rw [Int.natCast_mul, hcast] at this
      exact this
    have hw_eq : (w.toNat : Int) = w := by omega
    have hrem_eq : (rem.toNat : Int) = rem := by omega
    rw [hw_eq, hrem_eq] at hgt_int
    exact hgt_int

/-! ### Exact 4D lower-triangular Cholesky descriptor and `boxB64SliceP` -/

/-- Exact integer lower-triangular Cholesky parameters for a quaternary form `q(a,b,c,d)`:
`D * q(a,b,c,d) = w0*a² + w1*(v10*a + v11*b)² + w2*(v20*a + v21*b + v22*c)² + w3*(v30*a + v31*b + v32*c + v33*d)²`. -/
structure Chol4 where
  D : Int
  w0 : Int
  w1 : Int
  w2 : Int
  w3 : Int
  v10 : Int
  v11 : Int
  v20 : Int
  v21 : Int
  v22 : Int
  v30 : Int
  v31 : Int
  v32 : Int
  v33 : Int

/-- Cholesky-pruned 64-bucket slice evaluator over `a ∈ [lo − b0, lo − b0 + len)`. -/
def boxB64SliceP (bits W M : Nat) (q : Int → Int → Int → Int → Int) (ch : Chol4)
    (b0 b1 b2 b3 lo len : Nat) (acc : B64) : B64 :=
  let bound : Int := 2 * (M : Int) * ch.D
  foldRange ((lo : Int) - (b0 : Int)) (fun a accA ↦
    let rem0 := bound - ch.w0 * (a * a)
    let rb := quadRange rem0 ch.w1 ch.v11 (ch.v10 * a)
    foldClipped b1 rb.1 rb.2 (fun b accB ↦
      let u1 := ch.v10 * a + ch.v11 * b
      let rem1 := rem0 - ch.w1 * (u1 * u1)
      let rc := quadRange rem1 ch.w2 ch.v22 (ch.v20 * a + ch.v21 * b)
      foldClipped b2 rc.1 rc.2 (fun c accC ↦
        let u2 := ch.v20 * a + ch.v21 * b + ch.v22 * c
        let rem2 := rem1 - ch.w2 * (u2 * u2)
        let rd := quadRange rem2 ch.w3 ch.v33 (ch.v30 * a + ch.v31 * b + ch.v32 * c)
        foldClipped b3 rd.1 rd.2 (fun d accD ↦
          addPointB64 bits W M (q a b c d) accD) accC) accB) accA) len acc

private theorem gpowP_eq_zero_of_gt (B M : Nat) {q : Int} (hq : 2 * (M : Int) < q) :
    gpowP B M q = 0 := by
  unfold gpowP
  split
  · rename_i h; omega
  · rfl

/-- **Main soundness theorem**: `eval (boxB64SliceP … B64.zero) = boxPowSliceP …`. -/
theorem eval_boxB64SliceP (bits W M : Nat) (hW : 0 < W) (hM : M < 64 * W)
    (q : Int → Int → Int → Int → Int) (ch : Chol4)
    (hD : 0 < ch.D) (hw1 : 0 < ch.w1) (hw2 : 0 < ch.w2) (hw3 : 0 < ch.w3)
    (hv11 : 0 < ch.v11) (hv22 : 0 < ch.v22) (hv33 : 0 < ch.v33)
    (hchol : ∀ a b c d : Int,
      ch.D * q a b c d =
        ch.w0 * (a * a) +
        ch.w1 * ((ch.v10 * a + ch.v11 * b) * (ch.v10 * a + ch.v11 * b)) +
        ch.w2 * ((ch.v20 * a + ch.v21 * b + ch.v22 * c) * (ch.v20 * a + ch.v21 * b + ch.v22 * c)) +
        ch.w3 * ((ch.v30 * a + ch.v31 * b + ch.v32 * c + ch.v33 * d) *
                 (ch.v30 * a + ch.v31 * b + ch.v32 * c + ch.v33 * d)))
    (b0 b1 b2 b3 lo len : Nat) :
    (boxB64SliceP bits W M q ch b0 b1 b2 b3 lo len B64.zero).eval (2 ^ (bits * W)) =
      boxPowSliceP (2 ^ bits) M q b0 b1 b2 b3 lo len := by
  have hgt_of_sum : ∀ {a b c d : Int}, 2 * (M : Int) * ch.D < ch.D * q a b c d →
      gpowP (2 ^ bits) M (q a b c d) = 0 := fun {a b c d} h ↦ by
    apply gpowP_eq_zero_of_gt
    if hlt : 2 * (M : Int) < q a b c d then exact hlt
    else
      have hmul : ch.D * q a b c d ≤ ch.D * (2 * (M : Int)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hcomm : ch.D * (2 * (M : Int)) = 2 * (M : Int) * ch.D := Int.mul_comm _ _
      omega
  unfold boxB64SliceP boxPowSliceP
  rw [sumZKSliceP_eq_sumRange]
  rw [eval_foldRange _ _ _ (fun a ↦ sumZKP b1 fun b ↦ sumZKP b2 fun c ↦ sumZKP b3 fun d ↦
      gpowP (2 ^ bits) M (q a b c d))]
  · rw [B64.eval_zero, Nat.zero_add]
  · intro a accA
    apply eval_foldClipped _ b1 _ _ _ (fun b ↦ sumZKP b2 fun c ↦ sumZKP b3 fun d ↦
        gpowP (2 ^ bits) M (q a b c d))
    · intro b accB
      apply eval_foldClipped _ b2 _ _ _ (fun c ↦ sumZKP b3 fun d ↦
          gpowP (2 ^ bits) M (q a b c d))
      · intro c accC
        apply eval_foldClipped _ b3 _ _ _ (fun d ↦ gpowP (2 ^ bits) M (q a b c d))
        · intro d accD
          exact eval_addPointB64 bits W M hW hM (q a b c d) accD
        · intro d hd
          have hlt := lt_of_not_mem_quadRange hw3 hv33 hd
          apply hgt_of_sum
          have hc := hchol a b c d
          omega
      · intro c hc
        have hlt := lt_of_not_mem_quadRange hw2 hv22 hc
        rw [sumZKP_eq_sumRange]
        apply sumRange_eq_zero
        intro kd _
        apply hgt_of_sum
        have hc' := hchol a b c (-(b3 : Int) + (kd : Int))
        have h3nn : 0 ≤ ch.w3 * ((ch.v30 * a + ch.v31 * b + ch.v32 * c +
            ch.v33 * (-(b3 : Int) + (kd : Int))) * (ch.v30 * a + ch.v31 * b + ch.v32 * c +
            ch.v33 * (-(b3 : Int) + (kd : Int)))) :=
          Int.mul_nonneg (by omega) (int_mul_self_nonneg _)
        omega
    · intro b hb
      have hlt := lt_of_not_mem_quadRange hw1 hv11 hb
      rw [sumZKP_eq_sumRange]
      apply sumRange_eq_zero
      intro kc _
      rw [sumZKP_eq_sumRange]
      apply sumRange_eq_zero
      intro kd _
      apply hgt_of_sum
      have hc' := hchol a b (-(b2 : Int) + (kc : Int)) (-(b3 : Int) + (kd : Int))
      have h2nn : 0 ≤ ch.w2 * ((ch.v20 * a + ch.v21 * b + ch.v22 * (-(b2 : Int) + (kc : Int))) *
          (ch.v20 * a + ch.v21 * b + ch.v22 * (-(b2 : Int) + (kc : Int)))) :=
        Int.mul_nonneg (by omega) (int_mul_self_nonneg _)
      have h3nn : 0 ≤ ch.w3 * ((ch.v30 * a + ch.v31 * b + ch.v32 * (-(b2 : Int) + (kc : Int)) +
          ch.v33 * (-(b3 : Int) + (kd : Int))) * (ch.v30 * a + ch.v31 * b +
          ch.v32 * (-(b2 : Int) + (kc : Int)) + ch.v33 * (-(b3 : Int) + (kd : Int)))) :=
        Int.mul_nonneg (by omega) (int_mul_self_nonneg _)
      omega

/-- One-step corollary: a pure `B64` slice equality `boxB64SliceP … = B64.packList …` yields
the `BoxSlicePure.boxPowSliceP … = packP …` identity directly! -/
theorem boxPowSliceP_eq_packP_of_boxB64SliceP (bits W M : Nat) (hW : 0 < W) (hM : M < 64 * W)
    (q : Int → Int → Int → Int → Int) (ch : Chol4)
    (hD : 0 < ch.D) (hw1 : 0 < ch.w1) (hw2 : 0 < ch.w2) (hw3 : 0 < ch.w3)
    (hv11 : 0 < ch.v11) (hv22 : 0 < ch.v22) (hv33 : 0 < ch.v33)
    (hchol : ∀ a b c d : Int,
      ch.D * q a b c d =
        ch.w0 * (a * a) +
        ch.w1 * ((ch.v10 * a + ch.v11 * b) * (ch.v10 * a + ch.v11 * b)) +
        ch.w2 * ((ch.v20 * a + ch.v21 * b + ch.v22 * c) * (ch.v20 * a + ch.v21 * b + ch.v22 * c)) +
        ch.w3 * ((ch.v30 * a + ch.v31 * b + ch.v32 * c + ch.v33 * d) *
                 (ch.v30 * a + ch.v31 * b + ch.v32 * c + ch.v33 * d)))
    (b0 b1 b2 b3 lo len : Nat) (sl : List Nat) (hsl_len : sl.length ≤ 64 * W)
    (hslice : boxB64SliceP bits W M q ch b0 b1 b2 b3 lo len B64.zero = B64.packList bits W sl) :
    boxPowSliceP (2 ^ bits) M q b0 b1 b2 b3 lo len = packP (2 ^ bits) sl := by
  rw [← eval_boxB64SliceP bits W M hW hM q ch hD hw1 hw2 hw3 hv11 hv22 hv33 hchol,
    hslice, B64.eval_packList bits W hW sl hsl_len]

/-- Base case for chaining `boxPowSlicesP` without letting `isDefEq` unfold `boxPowSliceP`. -/
theorem boxPowSlicesP_singleton_packP (B N : Nat) (f : Int → Int → Int → Int → Int)
    (b0 b1 b2 b3 lo lo' len : Nat) (sl : List Nat)
    (hlo : lo = lo')
    (hhead : boxPowSliceP B N f b0 b1 b2 b3 lo' len = packP B sl) :
    boxPowSlicesP B N f b0 b1 b2 b3 lo [len] = packP B sl := by
  subst hlo
  rw [boxPowSlicesP, boxPowSlicesP, hhead, Nat.add_zero]

/-- Inductive step for chaining `boxPowSlicesP` into `packP` with zero WHNF unfolding. -/
theorem boxPowSlicesP_cons_packP (B N : Nat) (f : Int → Int → Int → Int → Int)
    (b0 b1 b2 b3 lo lo' len : Nat) (rest : List Nat) (sl1 sl2 : List Nat)
    (hlo : lo = lo')
    (hhead : boxPowSliceP B N f b0 b1 b2 b3 lo' len = packP B sl1)
    (htail : boxPowSlicesP B N f b0 b1 b2 b3 (lo' + len) rest = packP B sl2)
    (hlen : sl1.length = sl2.length) :
    boxPowSlicesP B N f b0 b1 b2 b3 lo (len :: rest) = packP B (List.zipWith (· + ·) sl1 sl2) := by
  subst hlo
  rw [boxPowSlicesP, hhead, htail, packP_add B sl1 sl2 hlen]

/-- Combine `a = 0` and positive `a`-slices into `boxPowP B N f b0 b1 b2 b3 = packP B sh`
in pure term mode (never invoking `isDefEq` on `boxPowSliceP` or `packP`). -/
theorem boxPowP_eq_packP_of_even_parts (B N : Nat) (f : Int → Int → Int → Int → Int)
    (heven : ∀ a b c d, f (-a) (-b) (-c) (-d) = f a b c d)
    (b0 b1 b2 b3 : Nat) (ls : List Nat) (hls : ls.sum = b0)
    (sl0 slPos sh : List Nat)
    (h0 : boxPowSliceP B N f b0 b1 b2 b3 b0 1 = packP B sl0)
    (hpos : boxPowSlicesP B N f b0 b1 b2 b3 (b0 + 1) ls = packP B slPos)
    (hlen : sl0.length = (slPos.map (2 * ·)).length)
    (hcomb : List.zipWith (· + ·) sl0 (slPos.map (2 * ·)) = sh) :
    boxPowP B N f b0 b1 b2 b3 = packP B sh := by
  rw [boxPowP_eq_even_slicesP B N f heven b0 b1 b2 b3 ls hls, h0, hpos, mul_packP,
    packP_add B sl0 _ hlen, hcomb]

end TauTrack.HeegnerDenom.FastThetaPure
