/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Trace.HurwitzTable
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Evaluating the two sides of Eichler's trace formula

The shape side `shapeSide p m` (`Shapes.lean`) is a sum over the traces `s` with `s² < 4m` of
shape counts `H_p(4m − s²)`, built from class numbers and Jacobi symbols. This file turns it into
an integer that the kernel can compute, and does the same for the diagonal side
`Σ_i r_ii(2m)/(2 w_i)`.

* `traceSet_eq_map`: the traces `s` with `s² < 4m` are `k − r`, `0 ≤ k ≤ 2r`, `r = ⌊√(4m − 1)⌋`.
* `shapeCount_eq_shapeCount6`: **for a prime `p ≥ 5` and `1 ≤ N ≤ 480`, `6 H_p(N)` is the integer
  `shapeCount6 p N`**: `(1 − (−N'/p))·6H(N')`, with `N' = N/p²` if `p² ∣ N` and `N' = N` otherwise,
  Euler's criterion for the symbol and the table `hTab6` for `6 H`.
* `shapeSide_eq_shapeSide12`: **`12·shapeSide p m = shapeSide12 p m`** for `1 ≤ m ≤ 120`.
* `sum_div_eq_trace12`: `Σ_i x_i/(2 w_i) = (Σ_i (6/w_i) x_i)/12` when every `w_i` divides `6`.
* `shapeSide_eq_hurwitz`: **when no `4m − s²` is divisible by `p²`, the shape side is
  `(p − 1)/12·[m = □] + ½ Σ_s (1 − (−(4m − s²)/p))·H(4m − s²)`** with TauCeti's Hurwitz class
  number.
-/

open Finset

namespace TauTrack.Corners.Trace

open TauCeti

/-! ## The traces as a range -/

/-- `k ↦ k − r`. -/
def traceEmb (r : ℕ) : ℕ ↪ ℤ := ⟨fun k ↦ (k : ℤ) - r, fun a b h ↦ by simpa using h⟩

@[simp] theorem traceEmb_apply (r k : ℕ) : traceEmb r k = (k : ℤ) - r := rfl

theorem traceSet_eq_map {m : ℕ} (hm : 0 < m) :
    traceSet m = (range (2 * (4 * m - 1).sqrt + 1)).map (traceEmb (4 * m - 1).sqrt) := by
  ext s
  rw [mem_traceSet, Finset.mem_map]
  simp only [Finset.mem_range, traceEmb_apply]
  have key : s ^ 2 < 4 * m ↔ s.natAbs ≤ (4 * m - 1).sqrt := by
    have h1 : s ^ 2 = ((s.natAbs * s.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.natAbs_mul_self', sq]
    rw [h1, Nat.le_sqrt]
    generalize s.natAbs * s.natAbs = X
    omega
  rw [key]
  constructor
  · intro h
    exact ⟨(s + (4 * m - 1).sqrt).toNat, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    omega

theorem sum_range_eq_list_sum (n : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

theorem list_sum_map_div (l : List ℕ) (g : ℕ → ℤ) (c : ℚ) :
    (l.map fun k ↦ (g k : ℚ) / c).sum = ((l.map g).sum : ℚ) / c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

/-! ## The shape count as an integer -/

/-- `6 H_p(N)`, computably: `(1 − (−N'/p))·6H(N')` with `N' = N/p²` when `p² ∣ N`, else `N' = N`;
the symbol by Euler's criterion, `6H` from the table. Valid for `1 ≤ N ≤ 480` and `p ≥ 5`
(`shapeCount_eq_shapeCount6`). -/
def shapeCount6 (p N : ℕ) : ℤ :=
  if N % p ^ 2 = 0 then (1 - eulerSym (-((N / p ^ 2 : ℕ) : ℤ)) p) * hTab6.getD (N / p ^ 2) 0
  else (1 - eulerSym (-(N : ℤ)) p) * hTab6.getD N 0

theorem five_le_pow_four {p : ℕ} (hp5 : 5 ≤ p) : 480 < p ^ 2 * p ^ 2 := by
  have : 25 ≤ p ^ 2 := by nlinarith
  nlinarith

/-- **`6 H_p(N) = shapeCount6 p N`** for a prime `p ≥ 5` and `1 ≤ N ≤ 480`. -/
theorem shapeCount_eq_shapeCount6 {p N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hN : 0 < N)
    (hN480 : N ≤ 480) : shapeCount p N = (shapeCount6 p N : ℚ) / 6 := by
  have hp2 : p ≠ 2 := by omega
  have hpp : 0 < p ^ 2 := by positivity
  unfold shapeCount6
  split_ifs with h
  · have hdvd : p ^ 2 ∣ N := Nat.dvd_of_mod_eq_zero h
    have hN' : 0 < N / p ^ 2 := Nat.div_pos (Nat.le_of_dvd hN hdvd) hpp
    have hnd : ¬ p ^ 2 ∣ N / p ^ 2 := by
      intro h'
      have h4 : p ^ 2 * p ^ 2 ∣ N := by
        rw [← Nat.mul_div_cancel' hdvd]
        exact Nat.mul_dvd_mul_left _ h'
      have := Nat.le_of_dvd hN h4
      have := five_le_pow_four hp5
      omega
    rw [shapeCount_eq_of_dvd hp hN.ne' hdvd, shapeCount_eq_of_not_dvd hp hN'.ne' hnd,
      hurwitzClassNumber_eq_hTab6 hN' ((Nat.div_le_self _ _).trans hN480),
      jacobiSym_eq_eulerSym hp hp2]
    push_cast
    ring
  · have hnd : ¬ p ^ 2 ∣ N := fun h' ↦ h (Nat.mod_eq_zero_of_dvd h')
    rw [shapeCount_eq_of_not_dvd hp hN.ne' hnd, hurwitzClassNumber_eq_hTab6 hN hN480,
      jacobiSym_eq_eulerSym hp hp2]
    push_cast
    ring

/-! ## The shape side as an integer -/

/-- `12·shapeSide p m`, computably: `(p − 1)·[m = □] + Σ_{k ≤ 2r} shapeCount6 p (4m − (k − r)²)`,
`r = ⌊√(4m − 1)⌋`. -/
def shapeSide12 (p m : ℕ) : ℤ :=
  (if m.sqrt * m.sqrt = m then (p : ℤ) - 1 else 0) +
    ((List.range (2 * (4 * m - 1).sqrt + 1)).map fun k : ℕ ↦
      shapeCount6 p ((4 * m : ℤ) - ((k : ℤ) - (4 * m - 1).sqrt) ^ 2).toNat).sum

theorem isSquare_iff_sqrt {m : ℕ} : IsSquare m ↔ m.sqrt * m.sqrt = m := by
  rw [← Nat.exists_mul_self]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

/-- **The shape side as an integer**: `shapeSide p m = shapeSide12 p m / 12` for a prime `p ≥ 5`
and `1 ≤ m ≤ 120`. -/
theorem shapeSide_eq_shapeSide12 {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m)
    (hM : m ≤ 120) : shapeSide p m = (shapeSide12 p m : ℚ) / 12 := by
  rw [shapeSide, traceSet_eq_map hm, Finset.sum_map, sum_range_eq_list_sum, shapeSide12]
  set r := (4 * m - 1).sqrt with hr
  have hterm : ∀ k ∈ List.range (2 * r + 1),
      shapeCount p ((4 * m : ℤ) - (traceEmb r k) ^ 2).toNat =
        (shapeCount6 p ((4 * m : ℤ) - ((k : ℤ) - r) ^ 2).toNat : ℚ) / 6 := by
    intro k hk
    have hmem : traceEmb r k ∈ traceSet m := by
      rw [traceSet_eq_map hm, Finset.mem_map]
      exact ⟨k, Finset.mem_range.mpr (List.mem_range.mp hk), rfl⟩
    rw [mem_traceSet] at hmem
    rw [traceEmb_apply] at hmem ⊢
    apply shapeCount_eq_shapeCount6 hp hp5
    · generalize ((k : ℤ) - r) ^ 2 = X at hmem ⊢
      omega
    · have : 0 ≤ ((k : ℤ) - r) ^ 2 := sq_nonneg _
      generalize ((k : ℤ) - r) ^ 2 = X at hmem this ⊢
      omega
  rw [List.map_congr_left hterm, list_sum_map_div]
  by_cases hs : IsSquare m
  · rw [ite_eq_left hs, ite_eq_left (isSquare_iff_sqrt.mp hs)]
    push_cast
    ring
  · rw [ite_eq_right hs, ite_eq_right (fun h ↦ hs (isSquare_iff_sqrt.mpr h))]
    push_cast
    ring

/-- **The shape side with TauCeti's Hurwitz class number**: if no `4m − s²` (`s² < 4m`) is
divisible by `p²`, then `shapeSide p m = (p − 1)/12·[m = □] + ½ Σ_s (1 − (−(4m − s²)/p))·H(4m − s²)`.
This holds for every `m < p²/4`. -/
theorem shapeSide_eq_hurwitz {p m : ℕ} (hp : p.Prime)
    (h : ∀ s ∈ traceSet m, ¬ p ^ 2 ∣ ((4 * m : ℤ) - s ^ 2).toNat) :
    shapeSide p m =
      (if IsSquare m then ((p : ℚ) - 1) / 12 else 0) + 1 / 2 * ∑ s ∈ traceSet m,
        (1 - jacobiSym (-((((4 * m : ℤ) - s ^ 2).toNat : ℕ) : ℤ)) p) *
          hurwitzClassNumber ((4 * m : ℤ) - s ^ 2).toNat := by
  rw [shapeSide]
  congr 2
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hN : ((4 * m : ℤ) - s ^ 2).toNat ≠ 0 := by
    have := mem_traceSet.mp hs
    omega
  exact shapeCount_eq_of_not_dvd hp hN (h s hs)

/-- For `4m < p²`, no `4m − s²` is divisible by `p²`. -/
theorem not_sq_dvd_of_lt {p m : ℕ} (hmp : 4 * m < p ^ 2) :
    ∀ s ∈ traceSet m, ¬ p ^ 2 ∣ ((4 * m : ℤ) - s ^ 2).toNat := by
  intro s hs hd
  have h1 := mem_traceSet.mp hs
  have h0 : 0 < ((4 * m : ℤ) - s ^ 2).toNat := by omega
  have := Nat.le_of_dvd h0 hd
  have : 0 ≤ s ^ 2 := sq_nonneg s
  omega

/-! ## The diagonal side as an integer -/

/-- `12 Σ_i x_i/(2 w_i)` for weights dividing `6`: `Σ_i (6/w_i)·x_i`. -/
def trace12 {h : ℕ} (w : Fin h → ℕ) (sh : Fin h → List ℕ) (m : ℕ) : ℤ :=
  ((List.finRange h).map fun i ↦ ((6 / w i * (sh i).getD m 0 : ℕ) : ℤ)).sum

theorem sum_div_eq_trace12 {h : ℕ} (w : Fin h → ℕ) (sh : Fin h → List ℕ) (hw : ∀ i, w i ∣ 6)
    (m : ℕ) : ∑ i, ((sh i).getD m 0 : ℚ) / (2 * w i) = (trace12 w sh m : ℚ) / 12 := by
  rw [trace12, ← Fin.sum_univ_def, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw0 : (w i : ℚ) ≠ 0 := by
    have : w i ≠ 0 := fun h0 ↦ by
      have h6 := hw i
      rw [h0, zero_dvd_iff] at h6
      exact absurd h6 (by norm_num)
    exact_mod_cast this
  rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_div (hw i) hw0]
  field_simp
  ring

end TauTrack.Corners.Trace
