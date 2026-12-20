/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.BipartiteProfile

/-!
# The root of a bipartite system

Evaluate integral scalars in the coefficient ring and count the paired
cyclic factors by summing the successive differences.
-/

@[expose] public section

open TauTrack.KolyvaginDeep
noncomputable section
namespace TauTrack.Corners.InertTwists.Bipartite
variable {p k : ℕ} [hp : Fact p.Prime]

theorem depth_cast {b : ℤ} (hb : b ≠ 0) :
    divExp p k (b : ZMod (p^k)) = min k (b.natAbs.factorization p) := by
  have hx := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) (b : ZMod (p^k))
  have he (a : ℕ) : ordExp p (b : ZMod (p^k)) ≤ a ↔ k ≤ a + b.natAbs.factorization p := by
    rw [← pow_nsmul_eq_zero_iff_ordExp_le hx, nsmul_eq_mul,
      ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      hp.out.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero a hp.out.ne_zero)
        (Int.natAbs_ne_zero.mpr hb)),
      Nat.factorization_mul (pow_ne_zero a hp.out.ne_zero) (Int.natAbs_ne_zero.mpr hb),
      Finsupp.add_apply,hp.out.factorization_pow,Finsupp.single_eq_same]
  have hu := (he (k - b.natAbs.factorization p)).mpr (by omega)
  have hl := (he _).mp le_rfl
  unfold divExp
  omega

omit hp in
theorem sum_rows (c : Fin k → ℕ) (m : ℕ) :
    (∑ r ∈ Finset.range m, row c r) + tailLen c m = tailLen c 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have := peel c m
    omega

/-- Two copies of each row. Indexing through the half-length pads by trivial
groups. The root model below can be used without choosing a decomposition
at any of the raised levels. -/
abbrev Paired (p : ℕ) (c : Fin k → ℕ) :=
  Fin 2 → (r : Fin (tailLen c 0)) → ZMod (p ^ row c r.val)

omit hp in
theorem card_paired (c : Fin k → ℕ) : Nat.card (Paired p c) = p ^ (2 * tailLen c 0) := by
  have ht : tailLen c (tailLen c 0) = 0 := (tail_zero _).mpr (column_le c)
  have he := sum_rows c (tailLen c 0)
  rw [ht,add_zero] at he
  unfold Paired
  rw [Nat.card_fun, Nat.card_pi, Nat.card_fin]
  simp_rw [Nat.card_zmod]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_range (row c), he, mul_comm, pow_mul]

end TauTrack.Corners.InertTwists.Bipartite
