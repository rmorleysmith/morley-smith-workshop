/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.RankFamilies
import TauTrack.CongruentDescent.TunnellFamilies
import TauTrack.BSDBridge.LSeriesBridge

/-!
# Weak BSD for `E_n` when the rank is `0` and Tunnell's coefficient is non-zero

`weakBSD_congruentCurve_of_tunnellCoeff_ne_zero`: for squarefree `n`, if `rank E_n(ℚ) = 0` and
`c(n) ≠ 0`, then `L(E_n, 1) ≠ 0` (`L_congruentCurve_one_ne_zero_of_tunnellCoeff_ne_zero`), so the
analytic order at `1` is `0 = rank`, which is `FormalConjectures.WeakBSD` for `E_n`
(`weakBSD_of_analyticOrderAt_eq_finrank`). Both inputs are proved for the families

* **F1** `n = p ≡ 3 (mod 8)`: `weakBSD_congruentCurve_of_prime_three_mod_eight`;
* **F2** `n = 2p`, `p ≡ 5 (mod 8)`: `weakBSD_congruentCurve_of_prime_five_mod_eight`.
-/

open Module TauTrack.GrossZagier.TunnellCongruentNumber TauTrack.CentralValue32
open TauTrack.BSDBridge

namespace TauTrack.CongruentDescent

/-- **Weak BSD for `E_n` from rank `0` and `c(n) ≠ 0`.** -/
theorem weakBSD_congruentCurve_of_tunnellCoeff_ne_zero {n : ℕ} (hn : 0 < n) (hsq : Squarefree n)
    (hc : tunnellCoeff n ≠ 0) (hr : finrank ℤ (congruentCurve n).toAffine.Point = 0) :
    FormalConjectures.WeakBSD (congruentCurve n).toAffine := by
  refine weakBSD_of_analyticOrderAt_eq_finrank (congruentCurve n)
    (exists_isContinuationOn_univ_congruentCurve_of_squarefree hn hsq) ?_
  intro F U hF h₁
  rw [hr, Nat.cast_zero]
  exact (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero.mpr
    (L_congruentCurve_one_ne_zero_of_tunnellCoeff_ne_zero hn hsq hc hF h₁)

/-- **F1, weak BSD**: `FormalConjectures.WeakBSD` for `E_p : y² = x³ - p²x`, `p ≡ 3 (mod 8)` prime
(both sides `0`). -/
theorem weakBSD_congruentCurve_of_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    FormalConjectures.WeakBSD (congruentCurve p).toAffine :=
  weakBSD_congruentCurve_of_tunnellCoeff_ne_zero hp.pos hp.squarefree
    (tunnellCoeff_ne_zero_of_prime_three_mod_eight hp h8)
    (finrank_point_congruentCurve_eq_zero_of_prime_three_mod_eight hp h8)

/-- **F2, weak BSD**: `FormalConjectures.WeakBSD` for `E_{2p}`, `p ≡ 5 (mod 8)` prime (both sides
`0`). -/
theorem weakBSD_congruentCurve_of_prime_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) :
    FormalConjectures.WeakBSD (congruentCurve (2 * p)).toAffine :=
  weakBSD_congruentCurve_of_tunnellCoeff_ne_zero (by have := hp.pos; omega)
    ((Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))).mpr
      ⟨Nat.prime_two.squarefree, hp.squarefree⟩)
    (tunnellCoeff_two_mul_ne_zero_of_prime_five_mod_eight hp h8)
    (finrank_point_congruentCurve_eq_zero_of_prime_five_mod_eight hp h8)

end TauTrack.CongruentDescent
