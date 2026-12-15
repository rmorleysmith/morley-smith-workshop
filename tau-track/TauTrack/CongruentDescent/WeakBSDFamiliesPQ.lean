/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.TunnellPQ
import TauTrack.CongruentDescent.RankFamiliesPQ
import TauTrack.CongruentDescent.WeakBSDFamilies

/-!
# Weak BSD for `E_{pq}`, `p ≡ q ≡ 3 (mod 8)`

The rank is `0` (`finrank_point_congruentCurve_eq_zero_of_primes_three_mod_eight`, by descent) and
`c(pq) ≡ 4 (mod 8)` (`tunnellCoeff_mod_eight_of_primes_three_mod_eight`, by counting), so
`L(E_{pq}, 1) ≠ 0` by Tunnell's formula and the analytic rank is `0` as well.
-/

namespace TauTrack.CongruentDescent

open Module TauTrack.GrossZagier.TunnellCongruentNumber TauTrack.CentralValue32
open TauTrack.BSDBridge

/-- **F3, weak BSD**: for distinct primes `p ≡ q ≡ 3 (mod 8)`, `E_{pq}` satisfies weak BSD. -/
theorem weakBSD_congruentCurve_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    FormalConjectures.WeakBSD (congruentCurve (p * q)).toAffine :=
  weakBSD_congruentCurve_of_tunnellCoeff_ne_zero (Nat.mul_pos hp.pos hq.pos)
    ((Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hpq)).mpr ⟨hp.squarefree, hq.squarefree⟩)
    (tunnellCoeff_ne_zero_of_primes_three_mod_eight hp hq hp8 hq8 hpq)
    (finrank_point_congruentCurve_eq_zero_of_primes_three_mod_eight hp hq hp8 hq8 hpq)

end TauTrack.CongruentDescent
