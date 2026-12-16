/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.TunnellFamilies

/-!
# Tunnell's coefficient for `n = pq`, `p ≡ q ≡ 3 (mod 8)`

For `n = pq ≡ 1 (mod 8)` every solution of `x² + 2y² + cz² = n` (`c = 8, 32`) has `x` odd and `y`
even, and `y = 0` is allowed. Counting by signs (`ncard_ternary_eq'`),

  `#{x² + 2y² + cz² = n} = 4Z + 4Y_c + 8P_c`,

`Z = #{x, y > 0 : x² + 2y² = n}`, `Y_c = #{x, z > 0 : x² + cz² = n}`, `P_c` the positive solutions.
Since `y` is even, `Y₈ = Z`, and `c(n) = 4Y₃₂ + 8P₃₂ - 4P₈`. Then

* `P₈` is even: `(x, y, z) ↦ (x, 2z, y/2)` is an involution of the positive solutions of
  `x² + 2y² + 8z² = n`, with no fixed point since `pq` is not a sum of two squares;
* `Y₃₂ = 1`: writing `p = a² + 2b²`, `q = c² + 2d²` (all odd), every positive representation
  `pq = x² + 2y²` has `y ∈ {ad + bc, |ad - bc|}` (`y_eq_of_sq_add_two_sq_mul`, composition in
  `ℤ[√-2]` written out), and exactly one of these is divisible by `4`.

So **`tunnellCoeff_mod_eight_of_primes_three_mod_eight`**: `c(pq) ≡ 4 (mod 8)`.
-/

open PowerSeries
open TauTrack.Siegel.Tunnell TauTrack.CentralValue32

namespace TauTrack.CongruentDescent

/-! ### Counting with `y = 0` allowed -/

/-- **Counting by signs, `y = 0` allowed**: if every solution of `x² + k y² + c z² = n` has
`x ≠ 0` and `n` is not a square, the number of solutions is `4Z + 4Y + 8P`. -/
theorem ncard_ternary_eq' {k c n : ℤ} (hk : 0 < k) (hc : 0 < c)
    (hx : ∀ x y z : ℤ, x ^ 2 + k * y ^ 2 + c * z ^ 2 = n → x ≠ 0) (hsq : ∀ x : ℤ, x ^ 2 ≠ n) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}.ncard =
      4 * {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + k * w.2 ^ 2 = n}.ncard +
        4 * {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + c * w.2 ^ 2 = n}.ncard +
        8 * {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
          v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}.ncard := by
  set T := {v : ℤ × ℤ × ℤ | v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}
  have hT := finite_ternary (n := n) hk hc
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard T {v | v.2.2 = 0} hT, add_assoc]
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
    exact natCard_signs₂ (fun a b ↦ a + k * b = n) (fun x y h ↦
      ⟨hx x y 0 (by simpa using h), fun hy ↦ hsq x (by rw [hy] at h; simpa using h)⟩)
  · -- `z ≠ 0`
    set U := T \ {v | v.2.2 = 0}
    rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard U {v | v.2.1 = 0} (hT.subset Set.sdiff_subset)]
    congr 1
    · -- `y = 0`
      have himg : U ∩ {v | v.2.1 = 0} =
          (fun w : ℤ × ℤ ↦ (w.1, (0 : ℤ), w.2)) '' {w : ℤ × ℤ | w.1 ^ 2 + c * w.2 ^ 2 = n} := by
        ext ⟨x, y, z⟩
        simp only [U, T, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_image,
          Prod.mk.injEq, Prod.exists]
        constructor
        · rintro ⟨⟨h, -⟩, rfl⟩
          exact ⟨x, z, by simpa using h, rfl, rfl, rfl⟩
        · rintro ⟨a, b, h, rfl, rfl, rfl⟩
          refine ⟨⟨by simpa using h, fun hb ↦ hsq a (by rw [hb] at h; simpa using h)⟩, rfl⟩
      rw [himg, Set.ncard_image_of_injective _ (fun w w' h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)]
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact natCard_signs₂ (fun a b ↦ a + c * b = n) (fun x z h ↦
        ⟨hx x 0 z (by simpa using h), fun hz ↦ hsq x (by rw [hz] at h; simpa using h)⟩)
    · -- `y ≠ 0`, `z ≠ 0`
      have e₁ : U \ {v | v.2.1 = 0} = {v : ℤ × ℤ × ℤ |
          (v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n ∧ v.2.1 ^ 2 ≠ 0) ∧ v.2.2 ^ 2 ≠ 0} := by
        ext v
        simp only [U, T, Set.mem_sdiff, Set.mem_ofPred_eq, ne_eq, pow_eq_zero_iff two_ne_zero]
        tauto
      have e₂ : {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
          v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n} = {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧
            0 < v.2.2 ∧ ((v.1 ^ 2 + k * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n ∧ v.2.1 ^ 2 ≠ 0) ∧
              v.2.2 ^ 2 ≠ 0)} := by
        ext v
        simp only [Set.mem_ofPred_eq, ne_eq, pow_eq_zero_iff two_ne_zero]
        constructor
        · rintro ⟨h₁, h₂, h₃, h⟩; exact ⟨h₁, h₂, h₃, ⟨h, h₂.ne'⟩, h₃.ne'⟩
        · rintro ⟨h₁, h₂, h₃, ⟨h, -⟩, -⟩; exact ⟨h₁, h₂, h₃, h⟩
      rw [e₁, e₂, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact natCard_signs₃ (fun a b d ↦ (a + k * b + c * d = n ∧ b ≠ 0) ∧ d ≠ 0) (fun x y z h ↦
        ⟨hx x y z h.1.1, fun hy ↦ h.1.2 (by rw [hy]; ring), fun hz ↦ h.2 (by rw [hz]; ring)⟩)

/-! ### Parity by an involution -/

theorem even_ncard_of_involution {α : Type*} {S : Set α} (hS : S.Finite) (σ : α → α)
    (hmem : ∀ a ∈ S, σ a ∈ S) (hinv : ∀ a ∈ S, σ (σ a) = a) (hfix : ∀ a ∈ S, σ a ≠ a) :
    Even S.ncard := by
  rw [Set.ncard_eq_toFinset_card S hS]
  have h : ∑ _x ∈ hS.toFinset, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ ↦ σ a) (fun _ _ ↦ by decide)
      (fun a ha _ ↦ hfix a ((Set.Finite.mem_toFinset hS).mp ha))
      (fun a ha ↦ (Set.Finite.mem_toFinset hS).mpr (hmem a ((Set.Finite.mem_toFinset hS).mp ha)))
      (fun a ha ↦ hinv a ((Set.Finite.mem_toFinset hS).mp ha))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
  exact even_iff_two_dvd.mpr h

/-! ### Congruences -/

/-- `x² + 2y² + 8w ≡ 1 (mod 8)` forces `y` even. -/
theorem even_of_sq_add_two_sq {x y w n : ℤ} (h : x ^ 2 + 2 * y ^ 2 + 8 * w = n)
    (hn : (n : ZMod 8) = 1) : Even y := by
  rcases Int.even_or_odd y with hy | ⟨t, rfl⟩
  · exact hy
  · exfalso
    have h' := congrArg (Int.cast : ℤ → ZMod 8) h
    push_cast at h'
    rw [hn, show (8 : ZMod 8) = 0 from rfl, zero_mul, add_zero] at h'
    revert h'
    generalize (x : ZMod 8) = X
    generalize (t : ZMod 8) = T
    revert X T
    decide

/-- A prime `p ≡ 3 (mod 4)` dividing `u² + v²` divides `u` and `v`. -/
theorem dvd_of_dvd_sq_add_sq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {u v : ℤ}
    (h : (p : ℤ) ∣ u ^ 2 + v ^ 2) : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  have hm1 : ¬ IsSquare (-1 : ZMod p) := fun h ↦ ZMod.exists_sq_eq_neg_one_iff.mp h hp4
  have h0 : ((u ^ 2 + v ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at h0
  have hv : (v : ZMod p) = 0 := by
    by_contra hv
    refine hm1 ⟨(u : ZMod p) / v, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv hv)]
    linear_combination -h0
  have hu : (u : ZMod p) = 0 := by
    rw [hv] at h0
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by simpa using h0)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu, (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv⟩

/-- `pq` is not a square. -/
theorem sq_ne_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (x : ℤ) :
    x ^ 2 ≠ (p : ℤ) * q := by
  intro h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow (n := 2) ⟨q, h⟩
  obtain ⟨t, rfl⟩ := h1
  have h2 : (p : ℤ) ∣ q := ⟨t ^ 2, by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0; linear_combination -h⟩
  have h3 : p ∣ q := by exact_mod_cast h2
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h3)

/-! ### Representations of `pq` by `x² + k y²` -/

/-- **Composition**: if `p = a² + k b²` and `x² + k y² = pq`, then `y = εbe + af` with
`e² + k f² = q` and `ε = ±1`. -/
theorem exists_of_sq_add_mul_sq_mul {p q : ℕ} (hp : p.Prime) {k a b x y : ℤ}
    (hab : a ^ 2 + k * b ^ 2 = p) (hxy : x ^ 2 + k * y ^ 2 = (p : ℤ) * q) :
    ∃ ε e f : ℤ, (ε = 1 ∨ ε = -1) ∧ e ^ 2 + k * f ^ 2 = q ∧ y = ε * b * e + a * f := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hprod : (x * b - y * a) * (x * b + y * a) = p * (b ^ 2 * q - y ^ 2) := by
    linear_combination b ^ 2 * hxy - y ^ 2 * hab
  have key : ∀ ε : ℤ, ε ^ 2 = 1 → (p : ℤ) ∣ y * a - ε * x * b →
      ∃ e f : ℤ, e ^ 2 + k * f ^ 2 = q ∧ y = ε * b * e + a * f := by
    intro ε hε ⟨f, hf⟩
    have hid : (x * a + k * ε * y * b) ^ 2 + k * (y * a - ε * x * b) ^ 2 =
        (x ^ 2 + k * y ^ 2) * (a ^ 2 + k * b ^ 2) := by
      linear_combination (k ^ 2 * y ^ 2 * b ^ 2 + k * x ^ 2 * b ^ 2) * hε
    rw [hxy, hab, hf] at hid
    have hdvd : (p : ℤ) ∣ (x * a + k * ε * y * b) ^ 2 :=
      ⟨p * q - k * p * f ^ 2, by linear_combination hid⟩
    obtain ⟨e, he⟩ := hpZ.dvd_of_dvd_pow hdvd
    refine ⟨e, f, ?_, ?_⟩
    · rw [he] at hid
      have : (p : ℤ) ^ 2 * (e ^ 2 + k * f ^ 2) = (p : ℤ) ^ 2 * q := by linear_combination hid
      exact mul_left_cancel₀ (pow_ne_zero 2 hp0) this
    · have : (p : ℤ) * y = p * (ε * b * e + a * f) := by
        linear_combination (ε * b) * he + a * hf - y * hab - (k * y * b ^ 2) * hε
      exact mul_left_cancel₀ hp0 this
  rcases hpZ.dvd_or_dvd ⟨_, hprod⟩ with h | h
  · obtain ⟨e, f, h1, h2⟩ := key 1 (by norm_num) (by
      have : y * a - 1 * x * b = -(x * b - y * a) := by ring
      rw [this]; exact h.neg_right)
    exact ⟨1, e, f, Or.inl rfl, h1, h2⟩
  · obtain ⟨e, f, h1, h2⟩ := key (-1) (by norm_num) (by
      have : y * a - (-1) * x * b = x * b + y * a := by ring
      rw [this]; exact h)
    exact ⟨-1, e, f, Or.inr rfl, h1, h2⟩

/-- **The positive representations of `pq` by `x² + k y²`** (`k ≥ 2` even, `q` odd): with
`p = a² + k b²`, `q = c² + k d²` (`a, b, c, d > 0`), every `x² + k y² = pq` with `y > 0` has
`y ∈ {ad + bc, ad - bc, bc - ad}`. -/
theorem y_eq_of_sq_add_mul_sq_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {k : ℤ} (hk : 2 ≤ k)
    (hk2 : (2 : ℤ) ∣ k) (hq2 : ¬ (2 : ℤ) ∣ q)
    {a b c d x y : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ^ 2 + k * b ^ 2 = p) (hcd : c ^ 2 + k * d ^ 2 = q) (hy : 0 < y)
    (hxy : x ^ 2 + k * y ^ 2 = (p : ℤ) * q) :
    y = a * d + b * c ∨ y = a * d - b * c ∨ y = b * c - a * d := by
  obtain ⟨ε, e, f, hε, hef, hyef⟩ := exists_of_sq_add_mul_sq_mul hp hab hxy
  have hf0 : f ≠ 0 := by
    rintro rfl; exact sq_ne_prime hq e (by linarith)
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hq2 (hk2.mul_right (f ^ 2) |>.trans (by rw [← hef]; ring_nf; exact dvd_rfl))
  obtain ⟨h1, h2⟩ := eq_of_sq_add_mul_sq hq hk (abs_pos.mpr he0) (abs_pos.mpr hf0)
    hc hd (by rw [sq_abs, sq_abs]; exact hef) hcd
  have he : e = c ∨ e = -c := by
    rcases (abs_eq hc.le).mp h1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hf : f = d ∨ f = -d := by
    rcases (abs_eq hd.le).mp h2 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hbc := mul_pos hb hc
  have had := mul_pos ha hd
  rcases hε with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [one_mul, neg_mul, mul_neg, neg_neg] at hyef <;>
    first
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; linarith)

/-! ### The three counts for `n = pq` -/

/-- `a² + 2b² ≡ 3 (mod 8)` forces `a` and `b` odd. -/
theorem odd_of_sq_add_two_sq_three {a b n : ℤ} (h : a ^ 2 + 2 * b ^ 2 = n)
    (hn : (n : ZMod 8) = 3) : Odd a ∧ Odd b := by
  have h' := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h'
  rw [hn] at h'
  constructor
  · rcases Int.even_or_odd a with ⟨s, rfl⟩ | ha
    · exfalso
      push_cast at h'
      revert h'
      generalize (s : ZMod 8) = S
      generalize (b : ZMod 8) = B
      revert S B
      decide
    · exact ha
  · rcases Int.even_or_odd b with ⟨t, rfl⟩ | hb
    · exfalso
      push_cast at h'
      revert h'
      generalize (t : ZMod 8) = T
      generalize (a : ZMod 8) = A
      revert T A
      decide
    · exact hb

/-- `Y₈ = Z`: for `N ≡ 1 (mod 8)`, `(x, z) ↦ (x, 2z)` matches `x² + 8z² = N` with
`x² + 2y² = N` (`y` is even). -/
theorem ncard_eight_eq_ncard_two {N : ℤ} (hN : (N : ZMod 8) = 1) :
    {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 8 * w.2 ^ 2 = N}.ncard =
      {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 2 * w.2 ^ 2 = N}.ncard := by
  have himg : {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 2 * w.2 ^ 2 = N} =
      (fun w : ℤ × ℤ ↦ (w.1, 2 * w.2)) ''
        {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 8 * w.2 ^ 2 = N} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨hx, hy, h⟩
      obtain ⟨t, rfl⟩ := even_of_sq_add_two_sq (w := 0) (by rw [mul_zero, add_zero]; exact h) hN
      exact ⟨x, t, ⟨hx, by linarith, by linear_combination h⟩, rfl, by ring⟩
    · rintro ⟨a, t, ⟨ha, ht, h⟩, rfl, rfl⟩
      exact ⟨ha, by linarith, by linear_combination h⟩
  rw [himg, Set.ncard_image_of_injective _ (fun w w' h ↦ by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by linarith [h.2]))]

/-- A set of positive representations `x² + c z² = N` is a singleton once `z` is determined. -/
theorem ncard_eq_one_of_unique {c N x₀ z₀ : ℤ} (hx₀ : 0 < x₀) (hz₀ : 0 < z₀)
    (h₀ : x₀ ^ 2 + c * z₀ ^ 2 = N)
    (huniq : ∀ x z : ℤ, 0 < x → 0 < z → x ^ 2 + c * z ^ 2 = N → z = z₀) :
    {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + c * w.2 ^ 2 = N}.ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨(x₀, z₀), Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hx₀, hz₀, h₀⟩, ?_⟩⟩
  rintro ⟨x, z⟩ ⟨hx, hz, h⟩
  dsimp only at hx hz h
  obtain rfl := huniq x z hx hz h
  have hm : (x - x₀) * (x + x₀) = 0 := by linear_combination h - h₀
  have hx' : x - x₀ = 0 := (mul_eq_zero.mp hm).resolve_right (by linarith)
  exact Prod.ext (by linarith) rfl

/-- **`Y₃₂ = 1`**: from the two compositions of `a² + 2b²` and `c² + 2d²` (all odd), exactly one
of `ad + bc`, `|ad - bc|` is divisible by `4`. -/
theorem ncard_thirtytwo_eq_one {N a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (had : Odd (a * d)) (hbc : Odd (b * c)) (hac : Odd (a * c))
    (h₁ : (a * c - 2 * b * d) ^ 2 + 2 * (a * d + b * c) ^ 2 = N)
    (h₂ : (a * c + 2 * b * d) ^ 2 + 2 * (a * d - b * c) ^ 2 = N)
    (hsq : ∀ x : ℤ, x ^ 2 ≠ N)
    (hy : ∀ x y : ℤ, 0 < y → x ^ 2 + 2 * y ^ 2 = N →
      y = a * d + b * c ∨ y = a * d - b * c ∨ y = b * c - a * d) :
    {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 32 * w.2 ^ 2 = N}.ncard = 1 := by
  obtain ⟨s, hs⟩ := had
  obtain ⟨t, ht⟩ := hbc
  have hpos : 0 < a * d + b * c := by positivity
  have hX₁ : a * c - 2 * b * d ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := hac
    have : a * c = 2 * (b * d) := by linear_combination h0
    omega
  have hX₂ : a * c + 2 * b * d ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := hac
    have : a * c = -(2 * (b * d)) := by linear_combination h0
    omega
  rcases Int.emod_two_eq_zero_or_one (s + t) with hst | hst
  · -- `4 ∣ ad - bc`
    obtain ⟨w, hw⟩ : ∃ w, a * d - b * c = 4 * w := ⟨(s - t) / 2, by rw [hs, ht]; omega⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hsq (a * c + 2 * b * d) (by rw [← h₂, hw]; ring)
    refine ncard_eq_one_of_unique (x₀ := |a * c + 2 * b * d|) (z₀ := |w|) (abs_pos.mpr hX₂)
      (abs_pos.mpr hw0) (by rw [sq_abs, sq_abs, ← h₂, hw]; ring) ?_
    intro x z hx hz h
    have h4 := hy x (4 * z) (by omega) (by linear_combination h)
    rw [hs, ht] at h4 hw
    rcases abs_cases w with ⟨hw', hw''⟩ | ⟨hw', hw''⟩ <;> rw [hw'] <;> omega
  · -- `4 ∣ ad + bc`
    obtain ⟨w, hw⟩ : ∃ w, a * d + b * c = 4 * w := ⟨(s + t + 1) / 2, by rw [hs, ht]; omega⟩
    refine ncard_eq_one_of_unique (x₀ := |a * c - 2 * b * d|) (z₀ := w) (abs_pos.mpr hX₁)
      (by omega) (by rw [sq_abs, ← h₁, hw]; ring) ?_
    intro x z hx hz h
    have h4 := hy x (4 * z) (by omega) (by linear_combination h)
    rw [hs, ht] at h4 hw
    omega

/-- **`P₈` is even**: `(x, y, z) ↦ (x, 2z, y/2)` is a fixed-point-free involution of the positive
solutions of `x² + 2y² + 8z² = pq`, `p ≡ 3 (mod 4)`, `p ≠ q`. -/
theorem even_ncard_eight_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp4 : p % 4 = 3)
    (hpq : p ≠ q) {N : ℤ} (hN : N = (p : ℤ) * q) (hN8 : (N : ZMod 8) = 1) :
    Even {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
      v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = N}.ncard := by
  have : Fact p.Prime := ⟨hp⟩
  refine even_ncard_of_involution ((finite_ternary (n := N) (by norm_num : (0 : ℤ) < 2)
    (by norm_num : (0 : ℤ) < 8)).subset (fun v hv ↦ hv.2.2.2))
    (fun v ↦ (v.1, 2 * v.2.2, v.2.1 / 2)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz, h⟩
    dsimp only at hx hy hz h
    obtain ⟨t, rfl⟩ := even_of_sq_add_two_sq (x := x) (y := y) (w := z ^ 2)
      (by linear_combination h) hN8
    have ht : (t + t) / 2 = t := by omega
    show 0 < x ∧ 0 < 2 * z ∧ 0 < (t + t) / 2 ∧
      x ^ 2 + 2 * (2 * z) ^ 2 + 8 * ((t + t) / 2) ^ 2 = N
    rw [ht]
    exact ⟨hx, by linarith, by linarith, by linear_combination h⟩
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz, h⟩
    dsimp only at hx hy hz h
    obtain ⟨t, rfl⟩ := even_of_sq_add_two_sq (x := x) (y := y) (w := z ^ 2)
      (by linear_combination h) hN8
    show (x, 2 * ((t + t) / 2), 2 * z / 2) = (x, t + t, z)
    have e₁ : 2 * ((t + t) / 2) = t + t := by omega
    have e₂ : 2 * z / 2 = z := by omega
    rw [e₁, e₂]
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz, h⟩ heq
    dsimp only at hx hy hz h
    have hy2 : 2 * z = y := congrArg (fun v : ℤ × ℤ × ℤ ↦ v.2.1) heq
    subst hy2
    have h' : x ^ 2 + (4 * z) ^ 2 = (p : ℤ) * q := by rw [← hN]; linear_combination h
    obtain ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ := dvd_of_dvd_sq_add_sq hp4 ⟨q, h'⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hm : (p : ℤ) * (p * (s ^ 2 + r ^ 2)) = p * q := by rw [← h', hs, hr]; ring
    have hpq' : (p : ℤ) ∣ q := ⟨s ^ 2 + r ^ 2, (mul_left_cancel₀ hp0 hm).symm⟩
    have : p ∣ q := by exact_mod_cast hpq'
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp this)

/-! ### The coefficient -/

/-- **F3, analytic side**: `c(pq) ≡ 4 (mod 8)` for primes `p ≡ q ≡ 3 (mod 8)`, `p ≠ q`. -/
theorem tunnellCoeff_mod_eight_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) : tunnellCoeff (p * q) % 8 = 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hodd : Odd (p * q) := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  have hN : ((p * q : ℕ) : ℤ) = (p : ℤ) * q := by push_cast; ring
  have hpq8 : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hp8, hq8]
  have hN8 : (((p * q : ℕ) : ℤ) : ZMod 8) = 1 := by
    rw [Int.cast_natCast, natCast_zmod_eight hpq8]; rfl
  have hp8' : ((p : ℤ) : ZMod 8) = 3 := by rw [Int.cast_natCast, natCast_zmod_eight hp8]; rfl
  have hq8' : ((q : ℤ) : ZMod 8) = 3 := by rw [Int.cast_natCast, natCast_zmod_eight hq8]; rfl
  have hx : ∀ c : ℤ, (c : ZMod 8) = 0 →
      ∀ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + c * z ^ 2 = ((p * q : ℕ) : ℤ) → x ≠ 0 := by
    intro c hc x y z h
    rintro rfl
    have h' := congrArg (Int.cast : ℤ → ZMod 8) h
    rw [hN8] at h'
    push_cast at h'
    rw [hc] at h'
    have h2 : (2 : ZMod 8) * (y : ZMod 8) ^ 2 = 1 := by linear_combination h'
    revert h2
    generalize (y : ZMod 8) = Y
    revert Y
    decide
  have hsq : ∀ x : ℤ, x ^ 2 ≠ ((p * q : ℕ) : ℤ) := fun x h ↦
    sq_ne_mul_primes hp hq hpq x (h.trans hN)
  have h := two_mul_coeff_tunnellSeries 1 hodd
  simp only [Nat.cast_one, mul_one] at h
  have hk : (0 : ℤ) < 2 := by norm_num
  rw [finsum_mem_one_int (finite_ternary hk (by norm_num : (0 : ℤ) < 32)),
    finsum_mem_one_int (finite_ternary hk (by norm_num : (0 : ℤ) < 8)),
    ncard_ternary_eq' hk (by norm_num) (hx 32 (by decide)) hsq,
    ncard_ternary_eq' hk (by norm_num) (hx 8 (by decide)) hsq,
    ncard_eight_eq_ncard_two hN8] at h
  -- `Y₃₂ = 1`
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sq_add_two_sq (p := p) (by omega)
    ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (by omega))
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_sq_add_two_sq (p := q) (by omega)
    ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (by omega))
  obtain ⟨hao, hbo⟩ := odd_of_sq_add_two_sq_three hab hp8'
  obtain ⟨hco, hdo⟩ := odd_of_sq_add_two_sq_three hcd hq8'
  have hq2 : ¬ (2 : ℤ) ∣ q := by
    intro h2
    have : 2 ∣ q := by exact_mod_cast h2
    omega
  have hY : {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 32 * w.2 ^ 2 = ((p * q : ℕ) : ℤ)}.ncard =
      1 := by
    refine ncard_thirtytwo_eq_one ha hb hc hd (hao.mul hdo) (hbo.mul hco) (hao.mul hco)
      (by rw [hN, ← hab, ← hcd]; ring) (by rw [hN, ← hab, ← hcd]; ring) hsq ?_
    intro x y hy hxy
    exact y_eq_of_sq_add_mul_sq_mul hp hq le_rfl (dvd_refl 2) hq2 ha hb hc hd hab hcd hy
      (hxy.trans hN)
  have hP := even_ncard_eight_of_primes hp hq (by omega) hpq hN hN8
  rw [hY] at h
  obtain ⟨r, hr⟩ := hP
  rw [hr] at h
  push_cast at h
  rw [tunnellCoeff, ite_eq_left (Nat.odd_iff.mp hodd)]
  omega

/-- **F3**: `c(pq) ≠ 0` for primes `p ≡ q ≡ 3 (mod 8)`, `p ≠ q`. -/
theorem tunnellCoeff_ne_zero_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) : tunnellCoeff (p * q) ≠ 0 := fun h ↦ by
  have := tunnellCoeff_mod_eight_of_primes_three_mod_eight hp hq hp8 hq8 hpq
  rw [h] at this
  norm_num at this

end TauTrack.CongruentDescent
