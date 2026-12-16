/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting `x² + k y² + c z² = n` by signs, and `p = x² + 2y²`, `p = x² + 4y²`

* `ncard_ternary_eq`: if every solution of `x² + k y² + c z² = n` has `x, y ≠ 0`, the number of
  solutions is `4 r₀ + 8 r₁`, where `r₀` counts the solutions of `x² + k y² = n` with `x, y > 0` and
  `r₁` the solutions of the ternary equation with `x, y, z > 0` (sign changes act freely).
* `exists_sq_add_two_sq`: a prime `p` with `-2` a square modulo `p` is `a² + 2b²` (Thue's lemma by
  the pigeonhole principle, recalled).
* `exists_sq_add_four_sq`: an odd prime `p ≡ 1 (mod 4)` is `a² + 4b²` (Fermat, `Nat.Prime.sq_add_sq`).
* `eq_of_sq_add_mul_sq`: for `k ≥ 2` a prime has at most one representation `a² + k b²` with
  `a, b > 0` (Euler's identity `(ac + kbd)² + k(ad - bc)² = (a² + kb²)(c² + kd²)`, recalled).
* `ncard_sq_add_mul_sq_eq_one`: hence exactly one, for `k = 2, 4` under the conditions above.
-/

namespace TauTrack.CongruentDescent

/-! ### Signs -/

/-- `±1` from a Boolean. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

theorem sgn_mul_abs (x : ℤ) : sgn (decide (x < 0)) * |x| = x := by
  by_cases h : x < 0
  · simp [sgn, h, abs_of_neg h]
  · simp [sgn, h, abs_of_nonneg (not_lt.mp h)]

theorem decide_sgn_mul_lt (b : Bool) {a : ℤ} (ha : 0 < a) : decide (sgn b * a < 0) = b := by
  cases b <;> simp [sgn, ha.le, ha]

theorem abs_sgn_mul (b : Bool) {a : ℤ} (ha : 0 < a) : |sgn b * a| = a := by
  cases b <;> simp [sgn, abs_of_pos ha]

/-- **Sign normalisation in two variables.** -/
def signEquiv₂ (F : ℤ → ℤ → Prop) (hF : ∀ x y, F (x ^ 2) (y ^ 2) → x ≠ 0 ∧ y ≠ 0) :
    {w : ℤ × ℤ // F (w.1 ^ 2) (w.2 ^ 2)} ≃
      (Bool × Bool) × {w : ℤ × ℤ // 0 < w.1 ∧ 0 < w.2 ∧ F (w.1 ^ 2) (w.2 ^ 2)} where
  toFun w := ((decide (w.1.1 < 0), decide (w.1.2 < 0)),
    ⟨(|w.1.1|, |w.1.2|), abs_pos.mpr (hF _ _ w.2).1, abs_pos.mpr (hF _ _ w.2).2,
      by simpa only [sq_abs] using w.2⟩)
  invFun u := ⟨(sgn u.1.1 * u.2.1.1, sgn u.1.2 * u.2.1.2),
    by simpa only [mul_pow, sgn_sq, one_mul] using u.2.2.2.2⟩
  left_inv w := by
    obtain ⟨⟨x, y⟩, h⟩ := w
    simp only [sgn_mul_abs]
  right_inv u := by
    obtain ⟨⟨b₁, b₂⟩, ⟨⟨a₁, a₂⟩, h₁, h₂, h⟩⟩ := u
    simp only [decide_sgn_mul_lt _ h₁, decide_sgn_mul_lt _ h₂, abs_sgn_mul _ h₁, abs_sgn_mul _ h₂]

/-- **Sign normalisation in three variables.** -/
def signEquiv₃ (F : ℤ → ℤ → ℤ → Prop)
    (hF : ∀ x y z, F (x ^ 2) (y ^ 2) (z ^ 2) → x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0) :
    {v : ℤ × ℤ × ℤ // F (v.1 ^ 2) (v.2.1 ^ 2) (v.2.2 ^ 2)} ≃
      (Bool × Bool × Bool) ×
        {v : ℤ × ℤ × ℤ // 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ F (v.1 ^ 2) (v.2.1 ^ 2) (v.2.2 ^ 2)} where
  toFun v := ((decide (v.1.1 < 0), decide (v.1.2.1 < 0), decide (v.1.2.2 < 0)),
    ⟨(|v.1.1|, |v.1.2.1|, |v.1.2.2|), abs_pos.mpr (hF _ _ _ v.2).1,
      abs_pos.mpr (hF _ _ _ v.2).2.1, abs_pos.mpr (hF _ _ _ v.2).2.2,
      by simpa only [sq_abs] using v.2⟩)
  invFun u := ⟨(sgn u.1.1 * u.2.1.1, sgn u.1.2.1 * u.2.1.2.1, sgn u.1.2.2 * u.2.1.2.2),
    by simpa only [mul_pow, sgn_sq, one_mul] using u.2.2.2.2.2⟩
  left_inv v := by
    obtain ⟨⟨x, y, z⟩, h⟩ := v
    simp only [sgn_mul_abs]
  right_inv u := by
    obtain ⟨⟨b₁, b₂, b₃⟩, ⟨⟨a₁, a₂, a₃⟩, h₁, h₂, h₃, h⟩⟩ := u
    simp only [decide_sgn_mul_lt _ h₁, decide_sgn_mul_lt _ h₂, decide_sgn_mul_lt _ h₃,
      abs_sgn_mul _ h₁, abs_sgn_mul _ h₂, abs_sgn_mul _ h₃]

theorem natCard_signs₂ (F : ℤ → ℤ → Prop) (hF : ∀ x y, F (x ^ 2) (y ^ 2) → x ≠ 0 ∧ y ≠ 0) :
    Nat.card {w : ℤ × ℤ // F (w.1 ^ 2) (w.2 ^ 2)} =
      4 * Nat.card {w : ℤ × ℤ // 0 < w.1 ∧ 0 < w.2 ∧ F (w.1 ^ 2) (w.2 ^ 2)} := by
  rw [Nat.card_congr (signEquiv₂ F hF), Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

theorem natCard_signs₃ (F : ℤ → ℤ → ℤ → Prop)
    (hF : ∀ x y z, F (x ^ 2) (y ^ 2) (z ^ 2) → x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0) :
    Nat.card {v : ℤ × ℤ × ℤ // F (v.1 ^ 2) (v.2.1 ^ 2) (v.2.2 ^ 2)} =
      8 * Nat.card
        {v : ℤ × ℤ × ℤ // 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ F (v.1 ^ 2) (v.2.1 ^ 2) (v.2.2 ^ 2)} := by
  rw [Nat.card_congr (signEquiv₃ F hF), Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

/-! ### The ternary count -/

theorem le_sq_int (x : ℤ) : x ≤ x ^ 2 := by
  rcases le_or_gt x 0 with h | h <;> nlinarith

/-- The solutions of `x² + k y² + c z² = n` form a finite set. -/
theorem finite_ternary {k c n : ℤ} (hk : 0 < k) (hc : 0 < c) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}.Finite := by
  refine ((Set.finite_Icc (-n) n).prod ((Set.finite_Icc (-n) n).prod
    (Set.finite_Icc (-n) n))).subset ?_
  rintro ⟨x, y, z⟩ h
  simp only [Set.mem_ofPred_eq] at h
  have hy := le_sq_int y; have hy' := le_sq_int (-y)
  have hz := le_sq_int z; have hz' := le_sq_int (-z)
  have hx := le_sq_int x; have hx' := le_sq_int (-x)
  have h1 : y ^ 2 ≤ k * y ^ 2 := le_mul_of_one_le_left (sq_nonneg y) hk
  have h2 : z ^ 2 ≤ c * z ^ 2 := le_mul_of_one_le_left (sq_nonneg z) hc
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

theorem finsum_mem_one_int {α : Type*} {s : Set α} (hs : s.Finite) :
    ∑ᶠ i ∈ s, (1 : ℤ) = s.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, Set.ncard_eq_toFinset_card s hs]
  simp

/-- **Counting by signs**: if every solution of `x² + k y² + c z² = n` has `x, y ≠ 0`, the number of
solutions is `4 r₀ + 8 r₁` with `r₀ = #{x, y > 0 : x² + k y² = n}` and
`r₁ = #{x, y, z > 0 : x² + k y² + c z² = n}`. -/
theorem ncard_ternary_eq {k c n : ℤ} (hk : 0 < k) (hc : 0 < c)
    (hxy : ∀ x y z : ℤ, x ^ 2 + k * y ^ 2 + c * z ^ 2 = n → x ≠ 0 ∧ y ≠ 0) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}.ncard =
      4 * {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + k * w.2 ^ 2 = n}.ncard +
        8 * {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
          v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}.ncard := by
  set T := {v : ℤ × ℤ × ℤ | v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard T {v | v.2.2 = 0} (finite_ternary hk hc)]
  congr 1
  · -- `z = 0`
    have himg : T ∩ {v | v.2.2 = 0} =
        (fun w : ℤ × ℤ ↦ (w.1, w.2, (0 : ℤ))) '' {w : ℤ × ℤ | w.1 ^ 2 + k * w.2 ^ 2 = n} := by
      ext ⟨x, y, z⟩
      simp only [T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq,
        Prod.exists]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨x, y, by simpa using h, rfl, rfl, rfl⟩
      · rintro ⟨a, b, h, rfl, rfl, rfl⟩
        exact ⟨by simpa using h, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ (fun w w' h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have := natCard_signs₂ (fun a b ↦ a + k * b = n) (fun x y h ↦ hxy x y 0 (by simpa using h))
    exact this
  · -- `z ≠ 0`
    have e₁ : T \ {v | v.2.2 = 0} = {v : ℤ × ℤ × ℤ |
        v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n ∧ v.2.2 ^ 2 ≠ 0} := by
      ext v
      simp only [T, Set.mem_sdiff, Set.mem_ofPred_eq, ne_eq, pow_eq_zero_iff two_ne_zero]
    have e₂ : {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
        v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n} = {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧
          0 < v.2.2 ∧ (v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n ∧ v.2.2 ^ 2 ≠ 0)} := by
      ext v
      simp only [Set.mem_ofPred_eq, ne_eq, pow_eq_zero_iff two_ne_zero]
      constructor
      · rintro ⟨h₁, h₂, h₃, h⟩; exact ⟨h₁, h₂, h₃, h, h₃.ne'⟩
      · rintro ⟨h₁, h₂, h₃, h, -⟩; exact ⟨h₁, h₂, h₃, h⟩
    rw [e₁, e₂, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact natCard_signs₃ (fun a b d ↦ a + k * b + c * d = n ∧ d ≠ 0) (fun x y z h ↦
      ⟨(hxy x y z h.1).1, (hxy x y z h.1).2, fun hz ↦ h.2 (by rw [hz]; ring)⟩)

/-! ### `p = a² + k b²` -/

/-- An integer square is not a prime. -/
theorem sq_ne_prime {p : ℕ} (hp : p.Prime) (a : ℤ) : a ^ 2 ≠ p := by
  intro h
  have h' : a.natAbs ^ 2 = p := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_pow] using this
  have hd : a.natAbs ∣ p := ⟨a.natAbs, by rw [← h', sq]⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · rw [h1] at h'; exact hp.one_lt.ne (by simpa using h')
  · rw [h1] at h'
    have := hp.one_lt
    nlinarith

/-- **Uniqueness**: for `k ≥ 2` a prime has at most one representation `a² + k b²`, `a, b > 0`. -/
theorem eq_of_sq_add_mul_sq {p : ℕ} (hp : p.Prime) {k : ℤ} (hk : 2 ≤ k) {a b c d : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h₁ : a ^ 2 + k * b ^ 2 = p)
    (h₂ : c ^ 2 + k * d ^ 2 = p) : a = c ∧ b = d := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hprod : (a * d - b * c) * (a * d + b * c) = p * (d ^ 2 - b ^ 2) := by
    linear_combination d ^ 2 * h₁ - b ^ 2 * h₂
  have hs₁ : (a * c + k * b * d) ^ 2 + k * (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination (c ^ 2 + k * d ^ 2) * h₁ + (p : ℤ) * h₂
  have hs₂ : (a * c - k * b * d) ^ 2 + k * (a * d + b * c) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination (c ^ 2 + k * d ^ 2) * h₁ + (p : ℤ) * h₂
  have hdvd : (p : ℤ) ∣ (a * d - b * c) * (a * d + b * c) := ⟨_, hprod⟩
  have hp2 : 0 < (p : ℤ) ^ 2 := pow_pos hp0 2
  have hk1 : ∀ t : ℤ, 2 * t ^ 2 ≤ k * t ^ 2 := fun t ↦ mul_le_mul_of_nonneg_right hk (sq_nonneg t)
  have hbig : ∀ t m : ℤ, t = p * m → m ≠ 0 → (p : ℤ) ^ 2 ≤ t ^ 2 := by
    intro t m ht hm
    have hm2 : 1 ≤ m ^ 2 := by
      rcases lt_or_gt_of_ne hm with h | h <;> nlinarith
    rw [ht, mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) hm2
  have hzero : a * d - b * c = 0 := by
    rcases hpZ.dvd_or_dvd hdvd with ⟨m, hm⟩ | ⟨m, hm⟩
    · by_contra hne
      have hm0 : m ≠ 0 := by rintro rfl; exact hne (by rw [hm, mul_zero])
      have := hbig _ m hm hm0
      nlinarith [sq_nonneg (a * c + k * b * d), hk1 (a * d - b * c)]
    · exfalso
      have hpos : 0 < a * d + b * c := by positivity
      have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; linarith
      have := hbig _ m hm hm0
      nlinarith [sq_nonneg (a * c - k * b * d), hk1 (a * d + b * c)]
  rw [hzero, zero_mul] at hprod
  have hbd : d ^ 2 = b ^ 2 := by
    have := (mul_eq_zero.mp hprod.symm).resolve_left hp0.ne'
    linarith
  have hbd' : b = d := by nlinarith [sq_nonneg (b - d), sq_nonneg (b + d)]
  subst hbd'
  refine ⟨?_, rfl⟩
  have : (a - c) * b = 0 := by linear_combination hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb.ne')

/-- **Thue's lemma for `x² + 2y²`**: a prime `p ≠ 2` with `-2` a square modulo `p` is `a² + 2b²`,
`a, b > 0`. -/
theorem exists_sq_add_two_sq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (h : IsSquare (-2 : ZMod p)) : ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ^ 2 + 2 * b ^ 2 = p := by
  obtain ⟨u, hu⟩ := h
  set k := Nat.sqrt p
  have hk1 : k * k ≤ p := Nat.sqrt_le' p |>.trans_eq' (by ring)
  have hk2 : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
  have hkp : k * k ≠ p := fun h ↦ sq_ne_prime hp.out (k : ℤ) (by rw [sq]; exact_mod_cast h)
  -- pigeonhole
  set s := Finset.range (k + 1) ×ˢ Finset.range (k + 1)
  have hcard : (Finset.univ : Finset (ZMod p)).card < s.card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]; exact hk2
  obtain ⟨⟨i, j⟩, hij, ⟨i', j'⟩, hij', hne, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    hcard (f := fun w : ℕ × ℕ ↦ (w.1 : ZMod p) - u * w.2) (fun _ _ ↦ Finset.mem_univ _)
  simp only [s, Finset.mem_product, Finset.mem_range] at hij hij'
  set a : ℤ := i - i'
  set b : ℤ := j - j'
  have hab : (a : ZMod p) = u * b := by
    simp only [a, b]; push_cast; linear_combination hf
  have hmod : ((a ^ 2 + 2 * b ^ 2 : ℤ) : ZMod p) = 0 := by
    push_cast; rw [hab]; linear_combination (-(b : ZMod p) ^ 2) * hu
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hkp' : (k : ℤ) * k < p := by
    have := lt_of_le_of_ne hk1 hkp; exact_mod_cast this
  have ha2 : a ^ 2 ≤ (k : ℤ) * k := by
    have h1 : (i : ℤ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp hij.1
    have h2 : (i' : ℤ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp hij'.1
    have h3 : (0 : ℤ) ≤ i := by positivity
    have h4 : (0 : ℤ) ≤ i' := by positivity
    simp only [a]; nlinarith
  have hb2 : b ^ 2 ≤ (k : ℤ) * k := by
    have h1 : (j : ℤ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp hij.2
    have h2 : (j' : ℤ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp hij'.2
    have h3 : (0 : ℤ) ≤ j := by positivity
    have h4 : (0 : ℤ) ≤ j' := by positivity
    simp only [b]; nlinarith
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases eq_or_ne b 0 with hb0 | hb0
    · have ha0 : a ≠ 0 := by
        intro ha0
        apply hne
        simp only [a, b, sub_eq_zero] at ha0 hb0
        exact Prod.ext (by exact_mod_cast ha0) (by exact_mod_cast hb0)
      positivity
    · positivity
  have ht1 : 0 < t := by
    by_contra h; push Not at h; nlinarith
  have ht3 : t < 3 := by
    by_contra h; push Not at h; nlinarith
  -- `a² + 2b² = tp`, `t ∈ {1, 2}`
  have hgood : ∀ a b : ℤ, a ^ 2 + 2 * b ^ 2 = p →
      ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ^ 2 + 2 * b ^ 2 = p := by
    intro a b h
    have ha : a ≠ 0 := by
      rintro rfl
      have : (2 : ℤ) ∣ p := ⟨b ^ 2, by linarith⟩
      have h2 : (2 : ℕ) ∣ p := by exact_mod_cast this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2).symm
    have hb : b ≠ 0 := by
      rintro rfl
      exact sq_ne_prime hp.out a (by linarith)
    exact ⟨|a|, |b|, abs_pos.mpr ha, abs_pos.mpr hb, by rw [sq_abs, sq_abs]; exact h⟩
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
  · exact hgood a b (by linarith)
  · -- `a` is even: `a = 2a'`, `b² + 2a'² = p`
    have ha_even : Even a := by
      have : Even (a ^ 2) := ⟨p - b ^ 2, by linarith⟩
      exact (Int.even_pow' two_ne_zero).mp this
    obtain ⟨a', ha'⟩ := ha_even
    exact hgood b a' (by rw [ha'] at ht; linarith)

/-- **`p = a² + 4b²`** for a prime `p ≡ 1 (mod 4)` (from Fermat's two-squares theorem). -/
theorem exists_sq_add_four_sq {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ^ 2 + 4 * b ^ 2 = p := by
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hxy' : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = p := by exact_mod_cast hxy
  have hgood : ∀ a b : ℤ, a ^ 2 + 4 * b ^ 2 = p →
      ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ^ 2 + 4 * b ^ 2 = p := by
    intro a b h
    have ha : a ≠ 0 := by
      rintro rfl
      exact sq_ne_prime hp.out (2 * b) (by linarith)
    have hb : b ≠ 0 := by
      rintro rfl
      exact sq_ne_prime hp.out a (by linarith)
    exact ⟨|a|, |b|, abs_pos.mpr ha, abs_pos.mpr hb, by rw [sq_abs, sq_abs]; exact h⟩
  -- one of `x, y` is even
  rcases Int.even_or_odd (y : ℤ) with ⟨y', hy'⟩ | hyo
  · exact hgood x y' (by rw [hy'] at hxy'; linarith)
  · rcases Int.even_or_odd (x : ℤ) with ⟨x', hx'⟩ | hxo
    · exact hgood y x' (by rw [hx'] at hxy'; linarith)
    · exfalso
      have hodd : Odd (p : ℤ) := by
        have : Odd ((p : ℕ)) := hp.out.odd_of_ne_two (by omega)
        exact_mod_cast this
      have heven : Even ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) := (hxo.pow).add_odd hyo.pow
      rw [hxy'] at heven
      exact (Int.not_even_iff_odd.mpr hodd) heven

/-- **Exactly one representation** `p = a² + k b²`, `a, b > 0`, once one exists (`k ≥ 2`). -/
theorem ncard_sq_add_mul_sq_eq_one {p : ℕ} (hp : p.Prime) {k : ℤ} (hk : 2 ≤ k)
    (h : ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ^ 2 + k * b ^ 2 = p) :
    {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + k * w.2 ^ 2 = p}.ncard = 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  rw [Set.ncard_eq_one]
  refine ⟨(a, b), Set.eq_singleton_iff_unique_mem.mpr ⟨⟨ha, hb, hab⟩, ?_⟩⟩
  rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩
  obtain ⟨h1, h2⟩ := eq_of_sq_add_mul_sq hp hk hc hd ha hb hcd hab
  exact Prod.ext h1 h2

end TauTrack.CongruentDescent
