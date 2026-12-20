/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankLadder.Geometric.Ternary

/-!
# Ternary counts by lines: the first coordinate by the quadratic formula

For a positive definite ternary form `Q(a, b, c) = yᵀ S y` and `n > 0`, the count
`#{y : Q(y) = n}` over a box `|a| ≤ b₀, |b| ≤ b₁, |c| ≤ b₂` (`GrossZagier.ternCount`) costs
`(2b₀ + 1)(2b₁ + 1)(2b₂ + 1)` evaluations. On each line `(·, b, c)`, `Q = n` is a quadratic
equation `A a² + B a + C = 0` (`A = S₀₀`), and

  `4A (Q(a, b, c) − n) = (2A a + B)² − Δ`, `Δ = B² − 4AC` (`four_mul_tf_sub`),

so a solution has `|2A a + B| = √Δ`: there are at most two, `a = (±r − B)/2A` with `r = ⌊√Δ⌋`.
`sliceCount` counts them, with `r` from Newton's iteration and the check `r² ≤ Δ < (r + 1)²`
(falling back to the line's box count when the check fails). The count over the box is then
`(2b₁ + 1)(2b₂ + 1)` evaluations of `sliceCount`:

* `sliceCount_eq`: **the count on one line**, when every solution on it lies in `|a| ≤ b₀`.
* `ternCount_eq_ternCountSlices`: **the box count, line by line**.
* `ncard_ternSet_eq_of_sliceCheck`: **`#{y : yᵀ S y = n}` as a count over lines**, after the
  box check of `Geometric.boxCheck`.
-/

@[expose] public section

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier

namespace TauTrack.RankLadder.Rung4.Slices

/-- Newton's iteration for `⌊√n⌋`, with fuel. -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | k + 1, n, g => if (g + n / g) / 2 < g then isqrtAux k n ((g + n / g) / 2) else g

/-- A candidate for `⌊√n⌋`, from `2^(⌊log₂ n⌋/2 + 1) ≥ √n`; `sliceCount` checks it. -/
def isqrt (n : ℕ) : ℕ := if n ≤ 1 then n else isqrtAux 64 n (2 ^ (Nat.log2 n / 2 + 1))

section Line

variable (S : Matrix (Fin 3) (Fin 3) ℤ) (n b c : ℤ)

/-- The coefficient of `a` in `Q(a, b, c)`. -/
def lin : ℤ := (S 0 1 + S 1 0) * b + (S 0 2 + S 2 0) * c

/-- The constant term of `Q(a, b, c) − n`. -/
def cst : ℤ := S 1 1 * b * b + S 2 2 * c * c + (S 1 2 + S 2 1) * b * c - n

/-- The discriminant `B² − 4AC` of `Q(·, b, c) = n`. -/
def disc : ℤ := lin S b c * lin S b c - 4 * S 0 0 * cst S n b c

/-- **Completing the square**: `4A (Q(a, b, c) − n) = (2A a + B)² − Δ`. -/
theorem four_mul_tf_sub (a : ℤ) :
    4 * S 0 0 * (tf S a b c - n) = (2 * S 0 0 * a + lin S b c) ^ 2 - disc S n b c := by
  simp only [LatticeCholesky.tf, lin, cst, disc]
  ring

/-- The number of `a` with `Q(a, b, c) = n`, by the quadratic formula. -/
def sliceCount (b0 : ℕ) : ℕ :=
  if disc S n b c < 0 then 0
  else if (isqrt (disc S n b c).toNat : ℤ) * (isqrt (disc S n b c).toNat : ℤ) ≤ disc S n b c ∧
      disc S n b c < ((isqrt (disc S n b c).toNat : ℤ) + 1) * ((isqrt (disc S n b c).toNat : ℤ) + 1)
    then
      (if tf S (((isqrt (disc S n b c).toNat : ℤ) - lin S b c) / (2 * S 0 0)) b c = n then 1
        else 0) +
      (if (-(isqrt (disc S n b c).toNat : ℤ) - lin S b c) / (2 * S 0 0) ≠
          ((isqrt (disc S n b c).toNat : ℤ) - lin S b c) / (2 * S 0 0) ∧
          tf S ((-(isqrt (disc S n b c).toNat : ℤ) - lin S b c) / (2 * S 0 0)) b c = n then 1
        else 0)
    else sumZ b0 fun a ↦ if tf S a b c = n then 1 else 0

/-- A solution on the line is one of the two roots `(±r − B)/2A`, `r = ⌊√Δ⌋`. -/
theorem eq_or_eq_of_tf_eq (hA : 0 < S 0 0) {r : ℤ} (hr0 : 0 ≤ r)
    (hr : r * r ≤ disc S n b c ∧ disc S n b c < (r + 1) * (r + 1)) {a : ℤ}
    (ha : tf S a b c = n) :
    a = (r - lin S b c) / (2 * S 0 0) ∨ a = (-r - lin S b c) / (2 * S 0 0) := by
  have hsq : (2 * S 0 0 * a + lin S b c) ^ 2 = disc S n b c := by
    have h := four_mul_tf_sub S n b c a
    rw [ha, sub_self, mul_zero] at h
    linarith
  set x := 2 * S 0 0 * a + lin S b c with hx
  have hs0 : 0 ≤ |x| := abs_nonneg x
  have hs : |x| * |x| = disc S n b c := by rw [← sq, sq_abs, hsq]
  have h1 : r ≤ |x| := (mul_self_le_mul_self_iff hr0 hs0).2 (hs ▸ hr.1)
  have h2 : |x| < r + 1 := (mul_self_lt_mul_self_iff hs0 (by linarith)).2 (hs ▸ hr.2)
  have hxr : |x| = r := by omega
  have hA2 : (2 * S 0 0) ≠ 0 := by positivity
  rcases (abs_eq hr0).1 hxr with h | h
  · left
    rw [show r - lin S b c = 2 * S 0 0 * a by rw [← h, hx]; ring, Int.mul_ediv_cancel_left _ hA2]
  · right
    rw [show -r - lin S b c = 2 * S 0 0 * a by rw [← neg_eq_iff_eq_neg.2 h, hx]; ring,
      Int.mul_ediv_cancel_left _ hA2]

/-- **The count on one line**, when every solution on it lies in `|a| ≤ b₀`. -/
theorem sliceCount_eq (hA : 0 < S 0 0) (b0 : ℕ)
    (hbox : ∀ a, tf S a b c = n → -(b0 : ℤ) ≤ a ∧ a ≤ b0) :
    sliceCount S n b c b0 = sumZ b0 fun a ↦ if tf S a b c = n then 1 else 0 := by
  classical
  by_cases hneg : disc S n b c < 0
  · -- no solution when `Δ < 0`
    simp only [sliceCount, hneg, ↓reduceIte]
    rw [sumZ_eq]
    refine (Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.2 fun ha ↦ ?_).symm
    have h := four_mul_tf_sub S n b c a
    rw [ha, sub_self, mul_zero] at h
    nlinarith [sq_nonneg (2 * S 0 0 * a + lin S b c)]
  by_cases hr : (isqrt (disc S n b c).toNat : ℤ) * (isqrt (disc S n b c).toNat : ℤ) ≤
      disc S n b c ∧ disc S n b c <
        ((isqrt (disc S n b c).toNat : ℤ) + 1) * ((isqrt (disc S n b c).toNat : ℤ) + 1)
  swap
  · simp only [sliceCount, hneg, hr, ↓reduceIte]
  simp only [sliceCount, hneg, hr, and_self, ↓reduceIte]
  set r : ℤ := (isqrt (disc S n b c).toNat : ℤ) with hrdef
  have hr0 : 0 ≤ r := Int.natCast_nonneg _
  set a1 := (r - lin S b c) / (2 * S 0 0)
  set a2 := (-r - lin S b c) / (2 * S 0 0)
  rw [sumZ_eq, ← Finset.card_filter]
  have hF : (Finset.Icc (-(b0 : ℤ)) b0).filter (fun a ↦ tf S a b c = n) =
      ({a1, a2} : Finset ℤ).filter (fun a ↦ tf S a b c = n) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, ha⟩
      exact ⟨eq_or_eq_of_tf_eq S n b c hA hr0 hr ha, ha⟩
    · rintro ⟨-, ha⟩
      exact ⟨hbox a ha, ha⟩
  rw [hF, Finset.card_filter]
  by_cases h12 : a2 = a1
  · rw [h12, Finset.insert_eq_of_mem (Finset.mem_singleton_self a1), Finset.sum_singleton]
    simp
  · rw [Finset.sum_pair (Ne.symm h12)]
    simp only [ne_eq, h12, not_false_eq_true, true_and]

end Line

/-- The box count of `GrossZagier.ternCount`, line by line. -/
def ternCountSlices (S : Matrix (Fin 3) (Fin 3) ℤ) (b0 b1 b2 : ℕ) (n : ℤ) : ℕ :=
  sumZ b1 fun b ↦ sumZ b2 fun c ↦ sliceCount S n b c b0

/-- The lines `b = k − b₁` with `lo ≤ k < hi`: a chunk of `ternCountSlices`, so that a large
count is several kernel checks. -/
def ternCountChunk (S : Matrix (Fin 3) (Fin 3) ℤ) (b0 b1 b2 : ℕ) (n : ℤ) (lo hi : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico lo hi, sumZ b2 fun c ↦ sliceCount S n ((k : ℤ) - b1) c b0

/-- **`ternCountSlices` in four chunks.** -/
theorem ternCountSlices_eq_chunks (S : Matrix (Fin 3) (Fin 3) ℤ) (n : ℤ) (b0 b1 b2 : ℕ)
    {c1 c2 c3 : ℕ} (h1 : c1 ≤ c2) (h2 : c2 ≤ c3) (h3 : c3 ≤ 2 * b1 + 1) :
    ternCountSlices S b0 b1 b2 n =
      ternCountChunk S b0 b1 b2 n 0 c1 + ternCountChunk S b0 b1 b2 n c1 c2 +
        ternCountChunk S b0 b1 b2 n c2 c3 + ternCountChunk S b0 b1 b2 n c3 (2 * b1 + 1) := by
  rw [ternCountSlices, sumZ, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le c1) (h1.trans (h2.trans h3)),
    ← Finset.sum_Ico_consecutive _ h1 (h2.trans h3), ← Finset.sum_Ico_consecutive _ h2 h3]
  simp only [ternCountChunk, add_assoc]

/-- **The box count, line by line.** -/
theorem ternCount_eq_ternCountSlices (S : Matrix (Fin 3) (Fin 3) ℤ) (n : ℤ) (b0 b1 b2 : ℕ)
    (hA : 0 < S 0 0) (hbox : ∀ a b c, tf S a b c = n → -(b0 : ℤ) ≤ a ∧ a ≤ b0) :
    ternCount S b0 b1 b2 n = ternCountSlices S b0 b1 b2 n := by
  rw [ternCount, ternCountSlices]
  simp only [sumZ_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sliceCount_eq S n b c hA b0 (fun a ha ↦ hbox a b c ha), sumZ_eq]

/-- **`#{y : yᵀ S y = n}` as a count over lines**, after the box check. -/
theorem ncard_ternSet_eq_of_sliceCheck {S : Matrix (Fin 3) (Fin 3) ℤ} {n : ℤ} (b0 b1 b2 : ℕ)
    (h : Geometric.boxCheck S n b0 b1 b2 = true) (hA : 0 < S 0 0) :
    (ternSet S n).ncard = ternCountSlices S b0 b1 b2 n := by
  simp only [Geometric.boxCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h10, h20⟩, h21⟩, h11⟩, h22⟩, hA0⟩, hA1⟩, hA2⟩, hdet⟩, hb0⟩, hb1⟩, hb2⟩ := h
  have hbox := TauTrack.GrossPrime.tf_box S n b0 b1 b2 ⟨h10, h20, h21⟩ h11 h22 ⟨hA0, hA1, hA2⟩ hdet
    ⟨hb0, hb1, hb2⟩
  rw [ncard_ternSet_eq S n b0 b1 b2 hbox,
    ternCount_eq_ternCountSlices S n b0 b1 b2 hA fun a b c ha ↦ (hbox a b c ha).1]

end TauTrack.RankLadder.Rung4.Slices
