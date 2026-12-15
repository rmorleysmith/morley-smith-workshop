/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.ClassNumberParity
import TauTrack.CongruentDescent.TunnellPQFive

/-!
# The parity of `P₈` for `n = 2pq`, `p ≡ q ≡ 5 (mod 8)`, and weak BSD for `E_{2pq}`

For `m ≡ 1 (mod 8)` the three ternary counts are tied by elementary substitutions:

* `x² + y² + z² = 2m` has exactly one even coordinate; the three positions are exchanged by
  swaps, so `r₃(2m) = 3·#{u, v odd}` (`ncard_sum_three_sq_eq_three_mul`);
* `(u, v, w) ↦ ((u + v)/2, (u − v)/2, w/2)` identifies the solutions with `u, v` odd with
  `a² + b² + 2c² = m` (`ncard_odd_odd_eq`);
* exactly one of `a, b` is odd, and for odd `a` both `b` and `c` are even, so
  `#{a² + b² + 2c² = m} = 2·#{x² + 4y² + 8z² = m}` (`ncard_one_one_two_eq`).

Hence **`r₃(2m) = 6·#{x² + 4y² + 8z² = m}`** (`card_vec3_two_mul_eq`). For `m = pq` the sign count
of `TunnellPQFive.lean` gives `#{x² + 4y² + 8z² = pq} = 8 + 8P₈`, and `r₃(2pq) ≡ 48 (mod 96)`
(`card_vec3_two_mul_mod_ninetysix`, from `h(−8pq) ≡ 4 (mod 8)`) gives **`P₈` even**
(`even_ncard_eight_of_primes_five_mod_eight`). So `c(2pq) ≡ 4 (mod 8)` and

  **`weakBSD_congruentCurve_of_primes_five_mod_eight`**: `E_{2pq}` satisfies weak BSD for distinct
  primes `p ≡ q ≡ 5 (mod 8)`.

In terms of class numbers: `#{x² + 4y² + 8z² = pq} = 2h(−8pq)`, so `P₈` is even exactly when
`8 ∤ h(−8pq)`, the `4`-rank statement of `ClassNumberParity.lean`.
-/

open Module TauTrack.Siegel.Tunnell TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.CentralValue32 TauTrack.BSDBridge

namespace TauTrack.CongruentDescent

/-! ### Parities of squares -/

/-- An even square is `4l`, an odd square is `8j + 1`. -/
theorem sq_cases (a : ℤ) : (Even a ∧ ∃ l, a ^ 2 = 4 * l) ∨ (Odd a ∧ ∃ j, a ^ 2 = 8 * j + 1) := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨⟨k, rfl⟩, k ^ 2, by ring⟩
  · obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
    exact Or.inr ⟨⟨k, rfl⟩, j, by linear_combination 4 * hj⟩

/-- For `u² + v² + w² = 2M`, `M` odd, exactly one of `u, v, w` is even. -/
theorem parity_of_sum_three_sq {u v w M : ℤ} (h : u ^ 2 + v ^ 2 + w ^ 2 = 2 * M) (hM : Odd M) :
    (Even u ∧ Odd v ∧ Odd w) ∨ (Odd u ∧ Even v ∧ Odd w) ∨ (Odd u ∧ Odd v ∧ Even w) := by
  obtain ⟨t, ht⟩ := hM
  rcases sq_cases u with ⟨hu, l₁, h₁⟩ | ⟨hu, l₁, h₁⟩ <;>
  rcases sq_cases v with ⟨hv, l₂, h₂⟩ | ⟨hv, l₂, h₂⟩ <;>
  rcases sq_cases w with ⟨hw, l₃, h₃⟩ | ⟨hw, l₃, h₃⟩ <;>
  first
  | (exfalso; omega)
  | exact Or.inl ⟨hu, hv, hw⟩
  | exact Or.inr (Or.inl ⟨hu, hv, hw⟩)
  | exact Or.inr (Or.inr ⟨hu, hv, hw⟩)

/-- For `a² + b² + 2c² = M`, `M` odd, exactly one of `a, b` is odd. -/
theorem parity_of_sq_add_sq_add_two_sq {a b c M : ℤ} (h : a ^ 2 + b ^ 2 + 2 * c ^ 2 = M)
    (hM : Odd M) : (Odd a ∧ Even b) ∨ (Even a ∧ Odd b) := by
  obtain ⟨t, ht⟩ := hM
  rcases sq_cases a with ⟨ha, l₁, h₁⟩ | ⟨ha, l₁, h₁⟩ <;>
  rcases sq_cases b with ⟨hb, l₂, h₂⟩ | ⟨hb, l₂, h₂⟩ <;>
  first
  | (exfalso; omega)
  | exact Or.inl ⟨ha, hb⟩
  | exact Or.inr ⟨ha, hb⟩

/-- For `a² + b² + 2c² = M`, `M ≡ 1 (mod 8)`, `a` odd: `b` and `c` are even. -/
theorem even_of_sq_add_sq_add_two_sq {a b c M : ℤ} (h : a ^ 2 + b ^ 2 + 2 * c ^ 2 = M)
    (hM : M % 8 = 1) (ha : Odd a) : Even b ∧ Even c := by
  rcases sq_cases a with ⟨ha', -⟩ | ⟨-, j₁, h₁⟩
  · exact absurd ha' (Int.not_even_iff_odd.mpr ha)
  rcases sq_cases b with ⟨hb, l₂, h₂⟩ | ⟨-, j₂, h₂⟩
  · rcases sq_cases c with ⟨hc, -⟩ | ⟨-, j₃, h₃⟩
    · exact ⟨hb, hc⟩
    · exfalso; omega
  · exfalso; omega

/-! ### `r₃(2m) = 6·#{x² + 4y² + 8z² = m}` for `m ≡ 1 (mod 8)` -/

/-- **`r₃(2M) = 3·#{u, v odd}`**: exactly one coordinate is even, and swaps exchange the three
positions. -/
theorem ncard_sum_three_sq_eq_three_mul {M : ℤ} (hM : Odd M)
    (hV : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * M}.Finite) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * M}.ncard =
      3 * {v : ℤ × ℤ × ℤ |
        v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * M ∧ Odd v.1 ∧ Odd v.2.1}.ncard := by
  set V := {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * M}
  set W := {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * M ∧ Odd v.1 ∧ Odd v.2.1}
  have notEven : ∀ {x : ℤ}, Odd x → ¬ Even x := fun h ↦ Int.not_even_iff_odd.mpr h
  have hA : (V ∩ {v | Even v.1}).ncard = W.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.2.2, v.2.1, v.1)) ?_ ?_ ?_
    · rintro ⟨u, v, w⟩ ⟨h, hu⟩
      simp only [V, Set.mem_ofPred_eq] at h hu
      rcases parity_of_sum_three_sq h hM with ⟨-, hv, hw⟩ | ⟨hu', -, -⟩ | ⟨hu', -, -⟩
      · exact ⟨by linear_combination h, hw, hv⟩
      · exact absurd hu (notEven hu')
      · exact absurd hu (notEven hu')
    · rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ - - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · rintro ⟨u, v, w⟩ ⟨h, hu, hv⟩
      rcases parity_of_sum_three_sq h hM with ⟨hu', -, -⟩ | ⟨-, hv', -⟩ | ⟨-, -, hw⟩
      · exact absurd hu' (notEven hu)
      · exact absurd hv' (notEven hv)
      · exact ⟨(w, v, u), ⟨by simp only [V, Set.mem_ofPred_eq]; linear_combination h, hw⟩, rfl⟩
  have hB : ((V \ {v | Even v.1}) ∩ {v | Even v.2.1}).ncard = W.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.2, v.2.1)) ?_ ?_ ?_
    · rintro ⟨u, v, w⟩ ⟨⟨h, hu⟩, hv⟩
      simp only [V, Set.mem_ofPred_eq] at h hu hv
      rcases parity_of_sum_three_sq h hM with ⟨hu', -, -⟩ | ⟨hu', -, hw⟩ | ⟨-, hv', -⟩
      · exact absurd hu' hu
      · exact ⟨by linear_combination h, hu', hw⟩
      · exact absurd hv (notEven hv')
    · rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ - - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · rintro ⟨u, v, w⟩ ⟨h, hu, hv⟩
      rcases parity_of_sum_three_sq h hM with ⟨hu', -, -⟩ | ⟨-, hv', -⟩ | ⟨-, -, hw⟩
      · exact absurd hu' (notEven hu)
      · exact absurd hv' (notEven hv)
      · refine ⟨(u, w, v), ⟨⟨?_, notEven hu⟩, hw⟩, rfl⟩
        simp only [V, Set.mem_ofPred_eq]
        linear_combination h
  have hC : (V \ {v | Even v.1}) \ {v | Even v.2.1} = W := by
    ext ⟨u, v, w⟩
    simp only [V, W, Set.mem_sdiff, Set.mem_ofPred_eq, Int.not_even_iff_odd]
    tauto
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard V {v | Even v.1} hV,
    ← Set.ncard_inter_add_ncard_sdiff_eq_ncard (V \ {v | Even v.1}) {v | Even v.2.1}
      (hV.subset Set.sdiff_subset), hA, hB, hC]
  ring

/-- **The solutions of `u² + v² + w² = 2M` with `u, v` odd** correspond to `a² + b² + 2c² = M`
under `(a, b, c) ↦ (a + b, a − b, 2c)`. -/
theorem ncard_odd_odd_eq {M : ℤ} (hM : Odd M) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * M ∧ Odd v.1 ∧ Odd v.2.1}.ncard =
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + 2 * v.2.2 ^ 2 = M}.ncard := by
  symm
  refine Set.ncard_congr (fun v _ ↦ (v.1 + v.2.1, v.1 - v.2.1, 2 * v.2.2)) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ h
    simp only [Set.mem_ofPred_eq] at h ⊢
    refine ⟨by linear_combination 2 * h, ?_⟩
    rcases parity_of_sq_add_sq_add_two_sq h hM with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha.add_even hb, ha.sub_even hb⟩
    · exact ⟨ha.add_odd hb, ha.sub_odd hb⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ - - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨u, v, w⟩ ⟨h, hu, hv⟩
    dsimp only at h hu hv
    obtain ⟨s, hs⟩ := hu.add_odd hv
    obtain ⟨t, ht⟩ := hu.sub_odd hv
    rcases parity_of_sum_three_sq h hM with ⟨hu', -, -⟩ | ⟨-, hv', -⟩ | ⟨-, -, ⟨r, hr⟩⟩
    · exact absurd hu' (Int.not_even_iff_odd.mpr hu)
    · exact absurd hv' (Int.not_even_iff_odd.mpr hv)
    · have hu' : u = s + t := by omega
      have hv' : v = s - t := by omega
      refine ⟨(s, t, r), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        subst hu' hv' hr
        have : 2 * (s ^ 2 + t ^ 2 + 2 * r ^ 2) = 2 * M := by linear_combination h
        linarith
      · show (s + t, s - t, 2 * r) = (u, v, w)
        rw [hu', hv', hr, two_mul]

/-- **`#{a² + b² + 2c² = M} = 2·#{x² + 4y² + 8z² = M}`** for `M ≡ 1 (mod 8)`. -/
theorem ncard_one_one_two_eq {M : ℤ} (hM8 : M % 8 = 1) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + 2 * v.2.2 ^ 2 = M}.ncard =
      2 * {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = M}.ncard := by
  have hM : Odd M := ⟨M / 2, by omega⟩
  set S := {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + 2 * v.2.2 ^ 2 = M}
  have hS : S.Finite := (finite_ternary (k := 1) (c := 2) (n := M) one_pos two_pos).subset
    fun v hv ↦ by simp only [S, Set.mem_ofPred_eq] at hv ⊢; linear_combination hv
  have hswap : (S \ {v | Odd v.1}).ncard = (S ∩ {v | Odd v.1}).ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.2.1, v.1, v.2.2)) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ ⟨h, ha⟩
      simp only [S, Set.mem_ofPred_eq] at h ha
      refine ⟨by simp only [S, Set.mem_ofPred_eq]; linear_combination h, ?_⟩
      rcases parity_of_sq_add_sq_add_two_sq h hM with ⟨ha', -⟩ | ⟨-, hb⟩
      · exact absurd ha' ha
      · exact hb
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ - - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · rintro ⟨a, b, c⟩ ⟨h, ha⟩
      simp only [S, Set.mem_ofPred_eq] at h ha
      refine ⟨(b, a, c), ⟨by simp only [S, Set.mem_ofPred_eq]; linear_combination h, ?_⟩, rfl⟩
      rcases parity_of_sq_add_sq_add_two_sq h hM with ⟨-, hb⟩ | ⟨ha', -⟩
      · exact Int.not_odd_iff_even.mpr hb
      · exact absurd ha' (Int.not_even_iff_odd.mpr ha)
  have hodd : (S ∩ {v | Odd v.1}).ncard =
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = M}.ncard := by
    symm
    refine Set.ncard_congr (fun v _ ↦ (v.1, 2 * v.2.1, 2 * v.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ h
      simp only [Set.mem_ofPred_eq] at h
      refine ⟨by simp only [S, Set.mem_ofPred_eq]; linear_combination h, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rcases sq_cases x with ⟨-, l, hl⟩ | ⟨hx, -⟩
      · exfalso; omega
      · exact hx
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ - - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, h₂, h₃⟩ := h
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨a, b, c⟩ ⟨h, ha⟩
      simp only [S, Set.mem_ofPred_eq] at h ha
      obtain ⟨⟨l, hl⟩, ⟨n, hn⟩⟩ := even_of_sq_add_sq_add_two_sq h hM8 ha
      refine ⟨(a, l, n), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        subst hl hn
        linear_combination h
      · show (a, 2 * l, 2 * n) = (a, b, c)
        rw [hl, hn, two_mul, two_mul]
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard S {v | Odd v.1} hS, hswap, hodd]
  ring

/-- **`r₃(2m) = 6·#{x² + 4y² + 8z² = m}`** for `m ≡ 1 (mod 8)`. -/
theorem card_vec3_two_mul_eq {N : ℕ} {M : ℤ} (hN : (N : ℤ) = 2 * M) (hM8 : M % 8 = 1) :
    (TauTrack.GrossZagier.TunnellClasses.vec3 N).card =
      6 * {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = M}.ncard := by
  have hM : Odd M := ⟨M / 2, by omega⟩
  have hset : ((TauTrack.GrossZagier.TunnellClasses.vec3 N : Finset (ℤ × ℤ × ℤ)) :
      Set (ℤ × ℤ × ℤ)) = {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * M} := by
    ext v
    simp only [Finset.mem_coe, TauTrack.GrossZagier.TunnellClasses.mem_vec3, hN,
      Set.mem_ofPred_eq]
  have hV : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 2 * M}.Finite :=
    hset ▸ Finset.finite_toSet _
  rw [← Set.ncard_coe_finset, hset, ncard_sum_three_sq_eq_three_mul hM hV, ncard_odd_odd_eq hM,
    ncard_one_one_two_eq hM8]
  ring

/-! ### `#{x² + 4y² + 8z² = pq} = 8 + 8P₈` and the parity -/

/-- **`#{x² + 4y² + 8z² = pq} = 8 + 8P₈`** for distinct primes `p ≡ q ≡ 5 (mod 8)`: by signs,
with `Z = 2`, `Y₈ = 0` (`TunnellPQFive.lean`). -/
theorem ncard_ternary_four_eight_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (p : ℤ) * q}.ncard =
      8 + 8 * {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
        v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (p : ℤ) * q}.ncard := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpq8 : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hp8, hq8]
  have hN8 : (((p : ℤ) * q : ℤ) : ZMod 8) = 1 := by
    have : (((p * q : ℕ) : ℤ) : ZMod 8) = 1 := by
      rw [Int.cast_natCast, natCast_zmod_eight hpq8]; rfl
    simpa using this
  have hx : ∀ x y z : ℤ, x ^ 2 + 4 * y ^ 2 + 8 * z ^ 2 = (p : ℤ) * q → x ≠ 0 := by
    intro x y z h
    rintro rfl
    have h' := congrArg (Int.cast : ℤ → ZMod 8) h
    rw [hN8] at h'
    push_cast at h'
    have h2 : (4 : ZMod 8) * (y : ZMod 8) ^ 2 + 8 * (z : ZMod 8) ^ 2 = 1 := by
      linear_combination h'
    rw [show (8 : ZMod 8) = 0 by decide, zero_mul, add_zero] at h2
    revert h2
    generalize (y : ZMod 8) = Y
    revert Y
    decide
  have hsq : ∀ x : ℤ, x ^ 2 ≠ (p : ℤ) * q := sq_ne_mul_primes hp hq hpq
  have hn2 : ¬ IsSquare (-2 : ZMod p) := fun h2 ↦ by
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mp h2
    omega
  rw [ncard_ternary_eq' (by norm_num) (by norm_num) hx hsq,
    ncard_eq_zero_of_not_isSquare_neg_two hp hq hpq hn2 (c := 8) (k := 2) (by norm_num)]
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sq_add_four_sq (p := p) (by omega)
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_sq_add_four_sq (p := q) (by omega)
  have hodd_of : ∀ {a b : ℤ} {r : ℕ}, a ^ 2 + 4 * b ^ 2 = r → r % 2 = 1 → Odd a := by
    intro a b r h hr
    rcases Int.even_or_odd a with ⟨s, rfl⟩ | ha
    · exfalso
      have : (2 : ℤ) ∣ r := ⟨2 * s ^ 2 + 2 * b ^ 2, by rw [← h]; ring⟩
      have : 2 ∣ r := by exact_mod_cast this
      omega
    · exact ha
  have hq2 : ¬ (2 : ℤ) ∣ q := by
    intro h2
    have : 2 ∣ q := by exact_mod_cast h2
    omega
  have hZ : {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 4 * w.2 ^ 2 = (p : ℤ) * q}.ncard = 2 :=
    ncard_four_eq_two ha hb hc hd ((hodd_of hab (by omega)).mul (hodd_of hcd (by omega)))
      (by rw [← hab, ← hcd]; ring) (by rw [← hab, ← hcd]; ring) hsq
      (fun x y hy hxy ↦ y_eq_of_sq_add_mul_sq_mul hp hq (by norm_num) ⟨2, by norm_num⟩ hq2
        ha hb hc hd hab hcd hy hxy)
  rw [hZ]

/-- **F4, the parity**: `P₈ = #{x, y, z > 0 : x² + 4y² + 8z² = pq}` is even for distinct primes
`p ≡ q ≡ 5 (mod 8)`. -/
theorem even_ncard_eight_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) :
    Even {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
      v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (p : ℤ) * q}.ncard := by
  have hM8 : ((p : ℤ) * q) % 8 = 1 := by
    have : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hp8, hq8]
    exact_mod_cast this
  have h6 := card_vec3_two_mul_eq (N := 2 * p * q) (M := (p : ℤ) * q) (by push_cast; ring) hM8
  rw [ncard_ternary_four_eight_of_primes_five_mod_eight hp hq hp8 hq8 hpq] at h6
  have h96 := card_vec3_two_mul_mod_ninetysix hp hq hp8 hq8 hpq
  rw [h6] at h96
  exact Nat.even_iff.mpr (by omega)

/-- **F4**: `c(2pq) ≡ 4 (mod 8)`, so `c(2pq) ≠ 0`, for distinct primes `p ≡ q ≡ 5 (mod 8)`. -/
theorem tunnellCoeff_two_mul_ne_zero_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) :
    tunnellCoeff (2 * p * q) ≠ 0 :=
  tunnellCoeff_two_mul_ne_zero_of_primes_five_mod_eight_of_even hp hq hp8 hq8 hpq
    (even_ncard_eight_of_primes_five_mod_eight hp hq hp8 hq8 hpq)

/-- **F4, weak BSD**: for distinct primes `p ≡ q ≡ 5 (mod 8)`, `E_{2pq}` has rank `0` and
`L(E_{2pq}, 1) ≠ 0`. -/
theorem weakBSD_congruentCurve_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) :
    FormalConjectures.WeakBSD (congruentCurve (2 * p * q)).toAffine :=
  weakBSD_congruentCurve_of_primes_five_mod_eight_of_even hp hq hp8 hq8 hpq
    (even_ncard_eight_of_primes_five_mod_eight hp hq hp8 hq8 hpq)

end TauTrack.CongruentDescent
