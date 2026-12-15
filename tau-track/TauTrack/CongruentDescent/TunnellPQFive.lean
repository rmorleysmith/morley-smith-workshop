/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.TunnellPQ
import TauTrack.CongruentDescent.RankFamiliesPQ
import TauTrack.CongruentDescent.WeakBSDFamilies

/-!
# Tunnell's coefficient for `n = 2pq`, `p ≡ q ≡ 5 (mod 8)`: reduction to one parity

For `m = pq ≡ 1 (mod 8)`, counting by signs (`ncard_ternary_eq'`) in
`2c(2m) = 2#{x² + 4y² + 32z² = m} - #{x² + 4y² + 8z² = m}` gives

  `c(2pq) = 2Z - 2Y₈ + 4Y₃₂ + 8P₃₂ - 4P₈`,

and here

* `Y₈ = Y₃₂ = 0`: `-2` is not a square modulo `p` (`p ≡ 5 (mod 8)`), so `x² + 2(kz)² = pq` forces
  `p² ∣ pq`;
* `Z = 2`: the positive representations of `pq` by `x² + 4y²` are exactly the two compositions
  `(|ac - 4bd|, ad + bc)` and `(|ac + 4bd|, |ad - bc|)` of `p = a² + 4b²`, `q = c² + 4d²`.

So **`tunnellCoeff_two_mul_mod_eight_of_primes_five_mod_eight`**:
`c(2pq) ≡ 4 + 4P₈ (mod 8)`, `P₈ = #{x, y, z > 0 : x² + 4y² + 8z² = pq}`. The parity of `P₈` is the
one statement left; given it, `c(2pq) ≠ 0` and weak BSD for `E_{2pq}` follow
(`weakBSD_congruentCurve_of_primes_five_mod_eight_of_even`).
-/

open PowerSeries
open Module TauTrack.Siegel.Tunnell TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.CentralValue32 TauTrack.BSDBridge

namespace TauTrack.CongruentDescent

/-- A prime `p` with `-2` not a square modulo `p` dividing `u² + 2v²` divides `u` and `v`. -/
theorem dvd_of_dvd_sq_add_two_sq {p : ℕ} [Fact p.Prime] (h2 : ¬ IsSquare (-2 : ZMod p))
    {u v : ℤ} (h : (p : ℤ) ∣ u ^ 2 + 2 * v ^ 2) : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  have h0 : ((u ^ 2 + 2 * v ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at h0
  have hv : (v : ZMod p) = 0 := by
    by_contra hv
    refine h2 ⟨(u : ZMod p) / v, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv hv)]
    linear_combination -h0
  have hu : (u : ZMod p) = 0 := by
    rw [hv] at h0
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by simpa using h0)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu, (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv⟩

/-- **`Y₈ = Y₃₂ = 0`**: `pq` is not `x² + 2(kz)²` when `-2` is not a square modulo `p`. -/
theorem ncard_eq_zero_of_not_isSquare_neg_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h2 : ¬ IsSquare (-2 : ZMod p)) {c k : ℤ} (hc : c = 2 * k ^ 2) :
    {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + c * w.2 ^ 2 = (p : ℤ) * q}.ncard = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hempty : {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + c * w.2 ^ 2 = (p : ℤ) * q} = ∅ := by
    ext ⟨x, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, h⟩
    have h' : x ^ 2 + 2 * (k * z) ^ 2 = (p : ℤ) * q := by rw [← h, hc]; ring
    obtain ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ := dvd_of_dvd_sq_add_two_sq h2 ⟨q, h'⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hm : (p : ℤ) * (p * (s ^ 2 + 2 * r ^ 2)) = p * q := by rw [← h', hs, hr]; ring
    have hpq' : (p : ℤ) ∣ q := ⟨s ^ 2 + 2 * r ^ 2, (mul_left_cancel₀ hp0 hm).symm⟩
    have : p ∣ q := by exact_mod_cast hpq'
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp this)
  rw [hempty, Set.ncard_empty]

/-- `x = |X|` from `x² = X²`, `x > 0`. -/
theorem eq_abs_of_sq_eq {x X : ℤ} (hx : 0 < x) (h : x ^ 2 = X ^ 2) : x = |X| := by
  have hm : (x - |X|) * (x + |X|) = 0 := by rw [← sq_abs X] at h; linear_combination h
  have := abs_nonneg X
  have := (mul_eq_zero.mp hm).resolve_right (by linarith)
  linarith

/-- **`Z = 2`**: the positive representations of `pq` by `x² + 4y²` are the two compositions. -/
theorem ncard_four_eq_two {N a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hac : Odd (a * c))
    (h₁ : (a * c - 4 * b * d) ^ 2 + 4 * (a * d + b * c) ^ 2 = N)
    (h₂ : (a * c + 4 * b * d) ^ 2 + 4 * (a * d - b * c) ^ 2 = N)
    (hsq : ∀ x : ℤ, x ^ 2 ≠ N)
    (hy : ∀ x y : ℤ, 0 < y → x ^ 2 + 4 * y ^ 2 = N →
      y = a * d + b * c ∨ y = a * d - b * c ∨ y = b * c - a * d) :
    {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 4 * w.2 ^ 2 = N}.ncard = 2 := by
  have had := mul_pos ha hd
  have hbc := mul_pos hb hc
  have hX₁ : 0 < |a * c - 4 * b * d| := abs_pos.mpr (by
    intro h0
    obtain ⟨r, hr⟩ := hac
    have : a * c = 2 * (2 * (b * d)) := by linear_combination h0
    omega)
  have hX₂ : 0 < |a * c + 4 * b * d| := abs_pos.mpr (by
    intro h0
    obtain ⟨r, hr⟩ := hac
    have : a * c = -(2 * (2 * (b * d))) := by linear_combination h0
    omega)
  have hv : 0 < |a * d - b * c| := abs_pos.mpr (by
    intro h0
    exact hsq (a * c + 4 * b * d) (by rw [← h₂, h0]; ring))
  rw [Set.ncard_eq_two]
  refine ⟨(|a * c - 4 * b * d|, a * d + b * c), (|a * c + 4 * b * d|, |a * d - b * c|), ?_, ?_⟩
  · intro h
    have h' := congrArg Prod.snd h
    dsimp only at h'
    rcases abs_cases (a * d - b * c) with ⟨h'', -⟩ | ⟨h'', -⟩ <;> rw [h''] at h' <;> linarith
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy0, h⟩
      rcases hy x y hy0 h with rfl | rfl | rfl
      · exact Or.inl ⟨eq_abs_of_sq_eq hx (by linear_combination h - h₁), rfl⟩
      · refine Or.inr ⟨eq_abs_of_sq_eq hx (by linear_combination h - h₂), (abs_of_pos hy0).symm⟩
      · refine Or.inr ⟨eq_abs_of_sq_eq hx (by linear_combination h - h₂), ?_⟩
        rw [abs_sub_comm, abs_of_pos hy0]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hX₁, by linarith, by rw [sq_abs]; exact h₁⟩
      · exact ⟨hX₂, hv, by rw [sq_abs, sq_abs]; exact h₂⟩

/-- **F4, the reduction**: `c(2pq) ≡ 4 + 4P₈ (mod 8)` for primes `p ≡ q ≡ 5 (mod 8)`, `p ≠ q`, with
`P₈ = #{x, y, z > 0 : x² + 4y² + 8z² = pq}`. -/
theorem tunnellCoeff_two_mul_mod_eight_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) :
    tunnellCoeff (2 * p * q) % 8 = (4 + 4 * ({v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
      v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (p : ℤ) * q}.ncard : ℤ)) % 8 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hodd : Odd (p * q) := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  have hpq8 : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hp8, hq8]
  have hN8 : (((p : ℤ) * q : ℤ) : ZMod 8) = 1 := by
    have : (((p * q : ℕ) : ℤ) : ZMod 8) = 1 := by
      rw [Int.cast_natCast, natCast_zmod_eight hpq8]; rfl
    simpa using this
  have hx : ∀ c : ℤ, (c : ZMod 8) = 0 →
      ∀ x y z : ℤ, x ^ 2 + 4 * y ^ 2 + c * z ^ 2 = (p : ℤ) * q → x ≠ 0 := by
    intro c hc x y z h
    rintro rfl
    have h' := congrArg (Int.cast : ℤ → ZMod 8) h
    rw [hN8] at h'
    push_cast at h'
    rw [hc] at h'
    have h2 : (4 : ZMod 8) * (y : ZMod 8) ^ 2 = 1 := by linear_combination h'
    revert h2
    generalize (y : ZMod 8) = Y
    revert Y
    decide
  have hsq : ∀ x : ℤ, x ^ 2 ≠ (p : ℤ) * q := sq_ne_mul_primes hp hq hpq
  have h := two_mul_coeff_tunnellSeries 2 hodd
  have e4 : (2 : ℤ) * ((2 : ℕ) : ℤ) = 4 := by norm_num
  simp only [e4, Nat.cast_mul] at h
  have hk : (0 : ℤ) < 4 := by norm_num
  have hn2 : ¬ IsSquare (-2 : ZMod p) := fun h2 ↦ by
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mp h2
    omega
  rw [finsum_mem_one_int (finite_ternary hk (by norm_num : (0 : ℤ) < 32)),
    finsum_mem_one_int (finite_ternary hk (by norm_num : (0 : ℤ) < 8)),
    ncard_ternary_eq' hk (by norm_num) (hx 32 (by decide)) hsq,
    ncard_ternary_eq' hk (by norm_num) (hx 8 (by decide)) hsq,
    ncard_eq_zero_of_not_isSquare_neg_two hp hq hpq hn2 (c := 32) (k := 4) (by norm_num),
    ncard_eq_zero_of_not_isSquare_neg_two hp hq hpq hn2 (c := 8) (k := 2) (by norm_num)] at h
  -- `Z = 2`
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
  rw [hZ] at h
  push_cast at h
  have h2pq : ¬ (2 * p * q) % 2 = 1 := by rw [mul_assoc, Nat.mul_mod_right]; omega
  rw [tunnellCoeff, ite_eq_right h2pq, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  omega

/-- **F4, conditional on one parity**: if `P₈` is even, then `c(2pq) ≡ 4 (mod 8)`, so `c(2pq) ≠ 0`. -/
theorem tunnellCoeff_two_mul_ne_zero_of_primes_five_mod_eight_of_even {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q)
    (hP : Even {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
      v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (p : ℤ) * q}.ncard) :
    tunnellCoeff (2 * p * q) ≠ 0 := fun h ↦ by
  have := tunnellCoeff_two_mul_mod_eight_of_primes_five_mod_eight hp hq hp8 hq8 hpq
  obtain ⟨r, hr⟩ := hP
  rw [h, hr] at this
  push_cast at this
  omega

/-- **F4, weak BSD conditional on one parity**: for distinct primes `p ≡ q ≡ 5 (mod 8)`, if
`#{x, y, z > 0 : x² + 4y² + 8z² = pq}` is even then `E_{2pq}` satisfies weak BSD (the rank side,
`finrank_point_congruentCurve_eq_zero_of_primes_five_mod_eight`, is unconditional). -/
theorem weakBSD_congruentCurve_of_primes_five_mod_eight_of_even {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q)
    (hP : Even {v : ℤ × ℤ × ℤ | 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
      v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (p : ℤ) * q}.ncard) :
    FormalConjectures.WeakBSD (congruentCurve (2 * p * q)).toAffine := by
  have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hsq : Squarefree (2 * p * q) :=
    (Nat.squarefree_mul (Nat.coprime_mul_iff_left.mpr ⟨h2q, (Nat.coprime_primes hp hq).mpr hpq⟩)).mpr
      ⟨(Nat.squarefree_mul h2p).mpr ⟨Nat.prime_two.squarefree, hp.squarefree⟩, hq.squarefree⟩
  exact weakBSD_congruentCurve_of_tunnellCoeff_ne_zero
    (Nat.mul_pos (Nat.mul_pos two_pos hp.pos) hq.pos) hsq
    (tunnellCoeff_two_mul_ne_zero_of_primes_five_mod_eight_of_even hp hq hp8 hq8 hpq hP)
    (finrank_point_congruentCurve_eq_zero_of_primes_five_mod_eight hp hq hp8 hq8 hpq)

end TauTrack.CongruentDescent
