/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S51.RankLower

/-!
# Lower bounds for the rank through an odd prime `ℓ`

`S51.RankLower` certifies independence through parity functionals and the descent by `2`, which
needs `E(ℚ)` to have no `2`-torsion. For a curve with a rational point of order `2` the same
certificate works with an odd prime `ℓ` in place of `2`:

* `dvd_sum_mul_of_sum_zsmul_eq_zero`: **an `ℓ`-functional.** In an abelian group, let `T ≠ 0`
  with `ℓT = 0` (`ℓ` prime) and `m·R_i = e_i·T` for all `i`. Then every relation `Σ a_i R_i = 0`
  has `ℓ ∣ Σ a_i e_i`.
* `linearIndependent_of_forall_dvd`: **descent by `ℓ`.** In an abelian group without
  `ℓ`-torsion, if every relation `Σ a_i P_i = 0` has `ℓ ∣ a_i` for all `i`, the `P_i` are
  linearly independent over `ℤ`.
* `nsmul_eq_zero_of_not_dvd`: **no `ℓ`-torsion from one prime.** For `E` over `ℤ`, a prime
  `p ∤ Δ` and a prime `ℓ ∤ p · #E(𝔽_p)`, `E(ℚ)` has no point of order `ℓ` (TauCeti's
  `prime_dvd_mul_of_dvd_addOrderOf`, Silverman VII.3.1).
-/

open WeierstrassCurve Affine IsDedekindDomain IsLocalRing

namespace TauTrack.RankLadder.Rung4

/-- **An `ℓ`-functional.** If `T ≠ 0`, `ℓT = 0` with `ℓ` prime and `m·R_i = e_i·T` for all `i`,
then every relation `Σ a_i R_i = 0` has `ℓ ∣ Σ a_i e_i`. -/
theorem dvd_sum_mul_of_sum_zsmul_eq_zero {G ι : Type*} [AddCommGroup G] [Fintype ι] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (R : ι → G) (T : G) (m : ℕ) (e : ι → ℕ) (hT : T ≠ 0) (hℓT : ℓ • T = 0)
    (hR : ∀ i, m • R i = e i • T) (a : ι → ℤ) (h : ∑ i, a i • R i = 0) :
    (ℓ : ℤ) ∣ ∑ i, a i * (e i : ℤ) := by
  have key : (∑ i, a i * (e i : ℤ)) • T = 0 := by
    calc (∑ i, a i * (e i : ℤ)) • T = ∑ i, (a i * (e i : ℤ)) • T := Finset.sum_smul
      _ = ∑ i, m • (a i • R i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm m (a i) (R i), hR i, mul_smul, natCast_zsmul]
      _ = m • ∑ i, a i • R i := Finset.smul_sum.symm
      _ = 0 := by rw [h, smul_zero]
  have := Fact.mk hℓ
  have hord : addOrderOf T = ℓ := addOrderOf_eq_prime hℓT hT
  rw [← hord]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.2 key

/-- **Descent by `ℓ`.** In an abelian group without `ℓ`-torsion (`ℓ ≥ 2`), if every relation
among the `P_i` has all its coefficients divisible by `ℓ`, the `P_i` are linearly independent
over `ℤ`. -/
theorem linearIndependent_of_forall_dvd {A ι : Type*} [AddCommGroup A] [Fintype ι] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (P : ι → A) (htors : ∀ x : A, ℓ • x = 0 → x = 0)
    (hdvd : ∀ a : ι → ℤ, ∑ i, a i • P i = 0 → ∀ i, (ℓ : ℤ) ∣ a i) :
    LinearIndependent ℤ P := by
  rw [Fintype.linearIndependent_iff]
  suffices H : ∀ N : ℕ, ∀ g : ι → ℤ, ∑ i, (g i).natAbs = N → ∑ i, g i • P i = 0 → ∀ i, g i = 0 from
    fun g hg => H _ g rfl hg
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g hN hg
    have hd := hdvd g hg
    choose g' hg' using hd
    have hg'0 : ∑ i, g' i • P i = 0 := by
      apply htors
      rw [Finset.smul_sum, ← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg' i, mul_smul, natCast_zsmul]
    by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have hj' : g' j ≠ 0 := by
      intro h0
      apply hj
      rw [hg' j, h0, mul_zero]
    have hℓ' : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
    have hlt : ∑ i, (g' i).natAbs < N := by
      rw [← hN]
      apply Finset.sum_lt_sum
      · intro i _
        rw [hg' i, Int.natAbs_mul]
        exact Nat.le_mul_of_pos_left _ (by omega)
      · refine ⟨j, Finset.mem_univ _, ?_⟩
        rw [hg' j, Int.natAbs_mul]
        have : 0 < (g' j).natAbs := Int.natAbs_pos.2 hj'
        have h2 : 2 ≤ (ℓ : ℤ).natAbs := by omega
        nlinarith
    have hz := ih _ hlt g' rfl hg'0 j
    exact hj' hz

/-- **No `ℓ`-torsion from one prime of good reduction**: if `p ∤ Δ` and the prime `ℓ` does not
divide `p · #E(𝔽_p)`, then `ℓ • x = 0` forces `x = 0` in `E(ℚ)`. -/
theorem nsmul_eq_zero_of_not_dvd (E : WeierstrassCurve ℤ) {p ℓ : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime)
    (hp : ¬(p : ℤ) ∣ E.Δ) {m : ℕ}
    (hm : Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point = m) (hℓm : ¬ ℓ ∣ p * m)
    (x : (E.baseChange ℚ).toAffine.Point) (hx : ℓ • x = 0) : x = 0 := by
  classical
  let v : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)))
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} := rfl
  have := E.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [hv, Ideal.mem_span_singleton]; exact hp)
  by_contra hx0
  have hfin : IsOfFinAddOrder x := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ, hℓ.pos, hx⟩
  have := Fact.mk hℓ
  have hord : addOrderOf x = ℓ := addOrderOf_eq_prime hx hx0
  exact hℓm (Point.prime_dvd_mul_of_dvd_addOrderOf v hfin hℓ (hord ▸ dvd_rfl)
    (hv ▸ Ideal.mem_span_singleton_self _)
    (by simpa only [hm] using E.card_nsmul_reductionHom_baseChange_eq_zero v p hv x))

end TauTrack.RankLadder.Rung4
