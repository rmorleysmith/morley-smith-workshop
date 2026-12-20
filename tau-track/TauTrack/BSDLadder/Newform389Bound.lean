module

public import TauTrack.BSDLadder.Newform389Data

/-!
# A box bound for the shells: `r(n) ≤ S n²`

A shell `Q = n` of a lattice of level 389 lies in the box `389 xᵢ² ≤ n Aᵢᵢ`
(`Gram389.coord_sq_le`). Counting the box crudely, with `bᵢ = ⌊√(n Aᵢᵢ/389)⌋`, gives
`389 (2bᵢ + 1)² ≤ n (8Aᵢᵢ + 778)` and so `r(n) ≤ S n²` as soon as
`∏ (8Aᵢᵢ + 778) ≤ 389⁴ S²`.

* `sumZ_le`, `shellCount_le`: a count over a box is at most the size of the box.
* `Gram389.rep_le`: **`r(n) ≤ S n²` for `n ≥ 1`**.
* `rep_Gs_le`: for the 22 lattices of `Newform389Data.lean`, **`rₖ(n) ≤ 9 n²`**.

This is far from the truth (`r(n) = O(n^{1+ε})`), but it is uniform in `n` and elementary, which
is all the second-derivative series for `L(f, s)` needs (`Rank389Poly.lean`).

Lane D of the 8 Dec 2026 push (round 3).
-/

@[expose] public section

namespace TauTrack.BSDLadder.Newform389

open TauTrack.S52

theorem sumZ_le (b : ℕ) (g : ℤ → ℕ) (M : ℕ) (h : ∀ x, g x ≤ M) : sumZ b g ≤ (2 * b + 1) * M := by
  rw [sumZ]
  calc ∑ k ∈ Finset.range (2 * b + 1), g ((k : ℤ) - b) ≤ ∑ _k ∈ Finset.range (2 * b + 1), M :=
        Finset.sum_le_sum fun k _ ↦ h _
    _ = (2 * b + 1) * M := by simp

/-- **A count over a box is at most the size of the box.** -/
theorem shellCount_le (G : Matrix (Fin 4) (Fin 4) ℤ) (b0 b1 b2 b3 : ℕ) (n : ℤ) :
    shellCount G b0 b1 b2 b3 n ≤ (2 * b0 + 1) * ((2 * b1 + 1) * ((2 * b2 + 1) * (2 * b3 + 1))) := by
  refine sumZ_le _ _ _ fun a ↦ sumZ_le _ _ _ fun b ↦ sumZ_le _ _ _ fun c ↦ ?_
  calc sumZ b3 (fun d ↦ if qf G a b c d = n then 1 else 0) ≤ (2 * b3 + 1) * 1 :=
        sumZ_le _ _ _ fun d ↦ by split_ifs <;> simp
    _ = 2 * b3 + 1 := mul_one _

/-- The radius `⌊√(n a/389)⌋` of the box in one coordinate. -/
def rad (n a : ℕ) : ℕ := Nat.sqrt (n * a / 389)

theorem lt_rad (n a : ℕ) : n * a < 389 * (rad n a + 1) ^ 2 := by
  have h1 := Nat.lt_succ_sqrt' (n * a / 389)
  have h2 := Nat.lt_mul_div_succ (n * a) (by norm_num : 0 < 389)
  rw [rad]
  calc n * a < 389 * (n * a / 389 + 1) := h2
    _ ≤ 389 * (Nat.sqrt (n * a / 389) + 1) ^ 2 := Nat.mul_le_mul_left _ h1

theorem rad_sq_le (n a : ℕ) (hn : 1 ≤ n) : 389 * (2 * rad n a + 1) ^ 2 ≤ n * (8 * a + 778) := by
  have h1 := Nat.sqrt_le' (n * a / 389)
  have h2 := Nat.div_mul_le_self (n * a) 389
  rw [rad]
  set b := Nat.sqrt (n * a / 389)
  have hb : 389 * b ^ 2 ≤ n * a := by
    calc 389 * b ^ 2 ≤ 389 * (n * a / 389) := Nat.mul_le_mul_left _ h1
      _ = n * a / 389 * 389 := Nat.mul_comm _ _
      _ ≤ n * a := h2
  have h4 : 4 * b ≤ 4 * b ^ 2 + 1 := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · nlinarith
  nlinarith

/-- **The box bound `r(n) ≤ S n²`** for `n ≥ 1`, when `∏ (8Aᵢᵢ + 778) ≤ 389⁴ S²`. -/
theorem Gram389.rep_le (c : Gram389) (S : ℕ) (hA : ∀ i, 0 ≤ c.A i i)
    (hS : (8 * c.A 0 0 + 778) * (8 * c.A 1 1 + 778) * (8 * c.A 2 2 + 778) * (8 * c.A 3 3 + 778) ≤
      389 ^ 4 * (S : ℤ) ^ 2) (n : ℕ) (hn : 1 ≤ n) : rep c.G n ≤ S * n ^ 2 := by
  set a : Fin 4 → ℕ := fun i ↦ (c.A i i).toNat with ha
  have hai : ∀ i, c.A i i = a i := fun i ↦ (Int.toNat_of_nonneg (hA i)).symm
  have hbox : ∀ i, (n : ℤ) * c.A i i < 389 * ((rad n (a i) : ℤ) + 1) ^ 2 := by
    intro i
    rw [hai i]
    exact_mod_cast lt_rad n (a i)
  rw [c.rep_eq_shellCount n _ _ _ _ (hbox 0) (hbox 1) (hbox 2) (hbox 3)]
  refine (shellCount_le _ _ _ _ _ _).trans ?_
  set X := (2 * rad n (a 0) + 1) * ((2 * rad n (a 1) + 1) * ((2 * rad n (a 2) + 1) *
    (2 * rad n (a 3) + 1))) with hX
  have hP : 389 ^ 4 * X ^ 2 ≤ n ^ 4 * ((8 * a 0 + 778) * (8 * a 1 + 778) * (8 * a 2 + 778) *
      (8 * a 3 + 778)) := by
    have e0 := rad_sq_le n (a 0) hn
    have e1 := rad_sq_le n (a 1) hn
    have e2 := rad_sq_le n (a 2) hn
    have e3 := rad_sq_le n (a 3) hn
    calc 389 ^ 4 * X ^ 2 = (389 * (2 * rad n (a 0) + 1) ^ 2) * (389 * (2 * rad n (a 1) + 1) ^ 2) *
          (389 * (2 * rad n (a 2) + 1) ^ 2) * (389 * (2 * rad n (a 3) + 1) ^ 2) := by
          rw [hX]; ring
      _ ≤ (n * (8 * a 0 + 778)) * (n * (8 * a 1 + 778)) * (n * (8 * a 2 + 778)) *
          (n * (8 * a 3 + 778)) := by gcongr
      _ = _ := by ring
  have hS' : (8 * a 0 + 778) * (8 * a 1 + 778) * (8 * a 2 + 778) * (8 * a 3 + 778) ≤
      389 ^ 4 * S ^ 2 := by
    rw [hai 0, hai 1, hai 2, hai 3] at hS
    exact_mod_cast hS
  have hsq : X ^ 2 ≤ (S * n ^ 2) ^ 2 := by
    have := hP.trans (Nat.mul_le_mul_left (n ^ 4) hS')
    have e : n ^ 4 * (389 ^ 4 * S ^ 2) = 389 ^ 4 * (S * n ^ 2) ^ 2 := by ring
    rw [e] at this
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp hsq

theorem Ls_A_nonneg : ∀ k : Fin 22, ∀ i, 0 ≤ (Ls k).A i i := by decide

theorem Ls_A_prod : ∀ k : Fin 22, (8 * (Ls k).A 0 0 + 778) * (8 * (Ls k).A 1 1 + 778) *
    (8 * (Ls k).A 2 2 + 778) * (8 * (Ls k).A 3 3 + 778) ≤ 389 ^ 4 * (9 : ℤ) ^ 2 := by decide

/-- **`rₖ(n) ≤ 9 n²`** for the 22 lattices and `n ≥ 1`. -/
theorem rep_Gs_le (k : ℕ) (hk : k < 22) (n : ℕ) (hn : 1 ≤ n) : rep (Gs k) n ≤ 9 * n ^ 2 := by
  have h := (Ls ⟨k, hk⟩).rep_le 9 (Ls_A_nonneg _) (Ls_A_prod _) n hn
  rwa [Ls_G] at h

end TauTrack.BSDLadder.Newform389
