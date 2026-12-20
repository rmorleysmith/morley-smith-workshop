/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.KGrid

/-!
# Fixed-point enclosures of the power series `H_s(z) = Σ_{m ≤ M} wₘ m⁻ˢ zᵐ`

The certificate of `GridCert.lean` needs `H_s(z)` (`KGrid.lean`) at `z = e^{−x gᵢ}` for about a
hundred grid points and `M` up to two thousand. In exact rational arithmetic the powers `zᵐ` would
have tens of thousands of digits, so the computation is done in fixed point: a natural number `a`
stands for `a / 2^P` (`val`), products are rounded down (`mulDn`) or up (`mulUp`), and every
rounding is in the safe direction.

* `val_powDn_le`, `le_val_powUp`: **powers by repeated squaring**, `zᵉ` from below and above.
* `val_hornerDn_le`, `le_val_hornerUp`: **Horner's scheme** for `Σ_{i<k} wₘ₊ᵢ (m+i)⁻ˢ z^{i+1}`
  from below and above, the weights being the positive or the negative parts of the integers of a
  list.
* `H_le_add_geom`: `H_s` is the first `k` terms plus at most `A z^{k+1}/(1 − z)` when the weights
  are at most `A`.
-/

@[expose] public section

open Real Finset

namespace TauTrack.RankTwoTwist.Grid

/-! ### Fixed point -/

/-- The value `a / 2^P` of the fixed-point number `a`. -/
noncomputable def val (P a : ℕ) : ℝ := (a : ℝ) / 2 ^ P

/-- The product rounded down. -/
def mulDn (P a b : ℕ) : ℕ := a * b / 2 ^ P

/-- The product rounded up. -/
def mulUp (P a b : ℕ) : ℕ := a * b / 2 ^ P + 1

theorem val_nonneg (P a : ℕ) : 0 ≤ val P a := by
  unfold val
  positivity

theorem val_add (P a b : ℕ) : val P (a + b) = val P a + val P b := by
  unfold val
  push_cast
  ring

theorem val_le_val {P a b : ℕ} (h : a ≤ b) : val P a ≤ val P b := by
  unfold val
  gcongr

theorem val_mulDn_le (P a b : ℕ) : val P (mulDn P a b) ≤ val P a * val P b := by
  unfold val mulDn
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  calc ((a * b / 2 ^ P : ℕ) : ℝ) / 2 ^ P ≤ ((a * b : ℕ) : ℝ) / ((2 ^ P : ℕ) : ℝ) / 2 ^ P :=
        div_le_div_of_nonneg_right Nat.cast_div_le hP.le
    _ = (a : ℝ) / 2 ^ P * ((b : ℝ) / 2 ^ P) := by
        push_cast
        field_simp

theorem le_val_mulUp (P a b : ℕ) : val P a * val P b ≤ val P (mulUp P a b) := by
  unfold val mulUp
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have h := Nat.lt_div_mul_add (a := a * b) (pow_pos two_pos P)
  have h' : ((a * b : ℕ) : ℝ) < ((a * b / 2 ^ P : ℕ) : ℝ) * 2 ^ P + 2 ^ P := by
    exact_mod_cast h
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hP]
  push_cast at h' ⊢
  nlinarith

/-! ### Powers -/

/-- `zᵉ` from below, by repeated squaring (`f` is fuel). -/
def powDn (P z : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, e =>
    if e = 0 then 2 ^ P else
      if e % 2 = 1 then mulDn P (mulDn P (powDn P z f (e / 2)) (powDn P z f (e / 2))) z
      else mulDn P (powDn P z f (e / 2)) (powDn P z f (e / 2))

/-- `zᵉ` from above, by repeated squaring (`f` is fuel). -/
def powUp (P z : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2 ^ P
  | f + 1, e =>
    if e = 0 then 2 ^ P else
      if e % 2 = 1 then mulUp P (mulUp P (powUp P z f (e / 2)) (powUp P z f (e / 2))) z
      else mulUp P (powUp P z f (e / 2)) (powUp P z f (e / 2))

theorem val_two_pow (P : ℕ) : val P (2 ^ P) = 1 := by
  unfold val
  push_cast
  exact div_self (by positivity)

theorem val_powDn_le (P z : ℕ) : ∀ f e, val P (powDn P z f e) ≤ val P z ^ e := by
  intro f
  induction f with
  | zero => intro e; simp only [powDn, val, Nat.cast_zero, zero_div]; positivity
  | succ f ih =>
    intro e
    have hz := val_nonneg P z
    have hsq : val P (mulDn P (powDn P z f (e / 2)) (powDn P z f (e / 2))) ≤ val P z ^ (2 * (e / 2)) :=
      (val_mulDn_le _ _ _).trans (by
        rw [pow_mul', sq]
        exact mul_le_mul (ih _) (ih _) (val_nonneg _ _) (pow_nonneg hz _))
    simp only [powDn]
    split_ifs with h0 h1
    · rw [h0, pow_zero, val_two_pow]
    · refine (val_mulDn_le _ _ _).trans ?_
      calc _ ≤ val P z ^ (2 * (e / 2)) * val P z := mul_le_mul_of_nonneg_right hsq hz
        _ = val P z ^ e := by rw [← pow_succ]; congr 1; omega
    · exact hsq.trans_eq (by congr 1; omega)

theorem le_val_powUp (P z : ℕ) (hz1 : val P z ≤ 1) :
    ∀ f e, val P z ^ e ≤ val P (powUp P z f e) := by
  have hz := val_nonneg P z
  intro f
  induction f with
  | zero => intro e; simp only [powUp, val_two_pow]; exact pow_le_one₀ hz hz1
  | succ f ih =>
    intro e
    have hsq : val P z ^ (2 * (e / 2)) ≤
        val P (mulUp P (powUp P z f (e / 2)) (powUp P z f (e / 2))) :=
      le_trans (by
        rw [pow_mul', sq]
        exact mul_le_mul (ih _) (ih _) (pow_nonneg hz _) (val_nonneg _ _)) (le_val_mulUp _ _ _)
    simp only [powUp]
    split_ifs with h0 h1
    · rw [h0, pow_zero, val_two_pow]
    · refine le_trans ?_ (le_val_mulUp _ _ _)
      calc val P z ^ e = val P z ^ (2 * (e / 2)) * val P z := by
            rw [← pow_succ]; congr 1; omega
        _ ≤ _ := mul_le_mul_of_nonneg_right hsq hz
    · exact le_trans (le_of_eq (by congr 1; omega)) hsq

/-! ### Horner's scheme -/

/-- The positive (`true`) or negative (`false`) part of an integer. -/
def part : Bool → ℤ → ℕ
  | true, v => v.toNat
  | false, v => (-v).toNat

/-- The positive (`true`) or negative (`false`) part of a real number. -/
noncomputable def rpart : Bool → ℝ → ℝ
  | true, r => max r 0
  | false, r => max (-r) 0

theorem rpart_nonneg (b : Bool) (r : ℝ) : 0 ≤ rpart b r := by
  cases b <;> exact le_max_right _ _

theorem rpart_le_abs (b : Bool) (r : ℝ) : rpart b r ≤ |r| := by
  cases b
  · exact max_le (neg_le_abs r) (abs_nonneg r)
  · exact max_le (le_abs_self r) (abs_nonneg r)

theorem cast_part (b : Bool) (v : ℤ) : ((part b v : ℕ) : ℝ) = rpart b (v : ℝ) := by
  have h (w : ℤ) : ((w.toNat : ℕ) : ℝ) = max (w : ℝ) 0 := by
    rw [show ((w.toNat : ℕ) : ℝ) = ((w.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_eq_max]
    push_cast
    rfl
  cases b
  · simp only [part, rpart, h]
    push_cast
    rfl
  · simp only [part, rpart, h]

/-- The weight `part(v) / mˢ` in fixed point, rounded down. -/
def coefDn (P s : ℕ) (b : Bool) (v : ℤ) (m : ℕ) : ℕ := part b v * 2 ^ P / m ^ s

/-- The weight `part(v) / mˢ` in fixed point, rounded up. -/
def coefUp (P s : ℕ) (b : Bool) (v : ℤ) (m : ℕ) : ℕ :=
  if part b v = 0 then 0 else part b v * 2 ^ P / m ^ s + 1

theorem val_coefDn_le (P s : ℕ) (b : Bool) (v : ℤ) (m : ℕ) :
    val P (coefDn P s b v m) ≤ rpart b v / (m : ℝ) ^ s := by
  unfold val coefDn
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  rw [div_le_iff₀ hP]
  refine Nat.cast_div_le.trans_eq ?_
  rw [← cast_part]
  push_cast
  ring

theorem le_val_coefUp (P s : ℕ) (b : Bool) (v : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    rpart b v / (m : ℝ) ^ s ≤ val P (coefUp P s b v m) := by
  unfold val coefUp
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hms : (0 : ℝ) < (m : ℝ) ^ s := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  rw [← cast_part]
  split_ifs with h0
  · rw [h0]
    simp
  · have h := Nat.lt_div_mul_add (a := part b v * 2 ^ P) (pow_pos (by omega : 0 < m) s)
    have h' : ((part b v * 2 ^ P : ℕ) : ℝ) <
        ((part b v * 2 ^ P / m ^ s : ℕ) : ℝ) * (m : ℝ) ^ s + (m : ℝ) ^ s := by
      exact_mod_cast h
    rw [div_le_div_iff₀ hms hP]
    push_cast at h' ⊢
    nlinarith

/-- `Σ_{i<k} part(vᵢ) (m+i)⁻ˢ z^{i+1}` in Horner's form, rounded down. -/
def hornerDn (P s : ℕ) (b : Bool) (z : ℕ) : List ℤ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _ :: _, _, 0 => 0
  | v :: vs, m, k + 1 => mulDn P z (coefDn P s b v m + hornerDn P s b z vs (m + 1) k)

/-- `Σ_{i<k} part(vᵢ) (m+i)⁻ˢ z^{i+1}` in Horner's form, rounded up. -/
def hornerUp (P s : ℕ) (b : Bool) (z : ℕ) : List ℤ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _ :: _, _, 0 => 0
  | v :: vs, m, k + 1 => mulUp P z (coefUp P s b v m + hornerUp P s b z vs (m + 1) k)

theorem sum_range_succ_shift (f : ℕ → ℝ) (z : ℝ) (m k : ℕ) :
    ∑ i ∈ range (k + 1), f (m + i) * z ^ (i + 1) =
      z * (f m + ∑ i ∈ range k, f (m + 1 + i) * z ^ (i + 1)) := by
  rw [sum_range_succ', mul_add, mul_sum, add_comm]
  congr 1
  · simp [pow_one, mul_comm]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [show m + (i + 1) = m + 1 + i by ring, pow_succ]
    ring

/-- **Horner's scheme from below.** -/
theorem val_hornerDn_le (P s : ℕ) (b : Bool) {zl : ℕ} {z : ℝ} (hz : val P zl ≤ z) (c : ℕ → ℝ) :
    ∀ (vs : List ℤ) (m k : ℕ), k ≤ vs.length →
      (∀ i < k, ((vs.getD i 0 : ℤ) : ℝ) = c (m + i)) →
      val P (hornerDn P s b zl vs m k) ≤
        ∑ i ∈ range k, rpart b (c (m + i)) / ((m + i : ℕ) : ℝ) ^ s * z ^ (i + 1) := by
  have hz0 : 0 ≤ z := (val_nonneg P zl).trans hz
  intro vs
  induction vs with
  | nil =>
    intro m k hk _
    obtain rfl : k = 0 := by simpa using hk
    simp [hornerDn, val]
  | cons v vs ih =>
    intro m k hk hc
    cases k with
    | zero => simp [hornerDn, val]
    | succ k =>
      have hv : (v : ℝ) = c m := by simpa using hc 0 (by omega)
      have hih := ih (m + 1) k (by simpa using hk) fun i hi ↦ by
        have := hc (i + 1) (by omega)
        simpa [show m + (i + 1) = m + 1 + i by ring] using this
      rw [hornerDn, sum_range_succ_shift (fun j ↦ rpart b (c j) / ((j : ℕ) : ℝ) ^ s) z m k]
      refine (val_mulDn_le _ _ _).trans ?_
      rw [val_add]
      refine mul_le_mul hz (add_le_add ?_ ?_) (add_nonneg (val_nonneg _ _) (val_nonneg _ _)) hz0
      · rw [← hv]
        exact val_coefDn_le P s b v m
      · refine hih.trans_eq (sum_congr rfl fun i _ ↦ ?_)
        rfl

/-- **Horner's scheme from above.** -/
theorem le_val_hornerUp (P s : ℕ) (b : Bool) {zh : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ val P zh)
    (c : ℕ → ℝ) :
    ∀ (vs : List ℤ) (m k : ℕ), 1 ≤ m → k ≤ vs.length →
      (∀ i < k, ((vs.getD i 0 : ℤ) : ℝ) = c (m + i)) →
      ∑ i ∈ range k, rpart b (c (m + i)) / ((m + i : ℕ) : ℝ) ^ s * z ^ (i + 1) ≤
        val P (hornerUp P s b zh vs m k) := by
  intro vs
  induction vs with
  | nil =>
    intro m k _ hk _
    obtain rfl : k = 0 := by simpa using hk
    simp [hornerUp, val]
  | cons v vs ih =>
    intro m k hm hk hc
    cases k with
    | zero => simp [hornerUp, val]
    | succ k =>
      have hv : (v : ℝ) = c m := by simpa using hc 0 (by omega)
      have hih := ih (m + 1) k (by omega) (by simpa using hk) fun i hi ↦ by
        have := hc (i + 1) (by omega)
        simpa [show m + (i + 1) = m + 1 + i by ring] using this
      rw [hornerUp, sum_range_succ_shift (fun j ↦ rpart b (c j) / ((j : ℕ) : ℝ) ^ s) z m k]
      refine le_trans ?_ (le_val_mulUp _ _ _)
      rw [val_add]
      have hA : 0 ≤ rpart b (c m) / ((m : ℕ) : ℝ) ^ s := by
        have := rpart_nonneg b (c m)
        positivity
      have hB : 0 ≤ ∑ i ∈ range k, rpart b (c (m + 1 + i)) / ((m + 1 + i : ℕ) : ℝ) ^ s *
          z ^ (i + 1) := sum_nonneg fun i _ ↦ by
        have := rpart_nonneg b (c (m + 1 + i))
        positivity
      refine mul_le_mul hz (add_le_add ?_ ?_) (add_nonneg hA hB) (val_nonneg _ _)
      · rw [← hv]
        exact le_val_coefUp P s b v hm
      · exact hih

/-! ### The truncated series -/

/-- The first `k` terms of `H_s` in the form of Horner's scheme. -/
theorem sum_Icc_eq_sum_range (f : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    ∑ m ∈ Icc 1 k, f m * z ^ m = ∑ i ∈ range k, f (1 + i) * z ^ (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  refine sum_congr (by simp) fun i _ ↦ ?_
  rw [add_comm 1 i]

/-- **The tail of `H_s` is geometric**: for weights `0 ≤ fₘ ≤ A` and `0 ≤ z < 1`,
`Σ_{m ≤ M} fₘ zᵐ ≤ Σ_{m ≤ k} fₘ zᵐ + A z^{k+1}/(1 − z)`. -/
theorem sum_Icc_le_add_geom (f : ℕ → ℝ) {z A : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) {k M : ℕ}
    (hA : 0 ≤ A) (hkM : k ≤ M) (hf : ∀ m ∈ Icc 1 M, 0 ≤ f m ∧ f m ≤ A) :
    ∑ m ∈ Icc 1 M, f m * z ^ m ≤ ∑ m ∈ Icc 1 k, f m * z ^ m + A * (z ^ (k + 1) / (1 - z)) := by
  have hsplit : ∑ m ∈ Icc 1 M, f m * z ^ m =
      ∑ m ∈ Icc 1 k, f m * z ^ m + ∑ m ∈ Ico (k + 1) (M + 1), f m * z ^ m := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      sum_Ico_consecutive _ (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ M + 1)]
  rw [hsplit]
  refine add_le_add le_rfl ?_
  calc ∑ m ∈ Ico (k + 1) (M + 1), f m * z ^ m ≤ ∑ m ∈ Ico (k + 1) (M + 1), A * z ^ m :=
        sum_le_sum fun m hm ↦ by
          have hm' : m ∈ Icc 1 M := by
            simp only [mem_Ico] at hm
            simp only [mem_Icc]
            omega
          exact mul_le_mul_of_nonneg_right (hf m hm').2 (pow_nonneg hz0 _)
    _ = A * ∑ m ∈ Ico (k + 1) (M + 1), z ^ m := by rw [mul_sum]
    _ ≤ A * (z ^ (k + 1) / (1 - z)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hz0 hz1) hA

end TauTrack.RankTwoTwist.Grid
