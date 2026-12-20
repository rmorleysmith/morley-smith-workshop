/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.BSDReduction.LeadingTerm
import TauTrack.CentralValue32.TunnellAllN

/-!
# Congruent numbers from the rank statement

Tunnell's formula for the central value of `y² = x³ - n²x` is proved for every squarefree `n` in
`CentralValue32/TunnellAllN.lean`, where the congruent number criterion takes the rank clause of
the Birch–Swinnerton-Dyer conjecture for that curve as a hypothesis (J. Tunnell, *A classical
Diophantine problem and modular forms of weight 3/2*, 1983). This module states the criterion
under `BSDReduction.RankStatement`, the rank clause for every elliptic curve over `ℚ` in the
vocabulary of `google-deepmind/formal-conjectures`.

## Main results

* `isCongruentNumber_iff_tunnellCoeff`: a squarefree `n ≥ 1` is congruent exactly when
  Tunnell's coefficient `c(n)` vanishes.
* `isCongruentNumber_of_mod8`: every squarefree `n ≡ 5, 6, 7 (mod 8)` is congruent.
-/

open WeierstrassCurve TauCeti TauTrack.BSDBridge
open TauTrack.GrossZagier.TunnellCongruentNumber TauTrack.CentralValue32

namespace TauTrack.BSDReduction

/-- Under the rank statement, the rank clause of Tau Ceti holds for the congruent number curve
of a squarefree `n`. -/
theorem rankClause_congruentCurve (hR : RankStatement) {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) :
    ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point :=
  haveI : NeZero n := ⟨hn.ne'⟩
  analyticOrderAt_eq_finrank_of_weakBSD (congruentCurve n)
    (exists_isContinuationOn_univ_congruentCurve_of_squarefree hn hsq) (hR (congruentCurve n))

/-- **Tunnell's criterion under the rank statement**: a squarefree `n ≥ 1` is a congruent number
exactly when Tunnell's coefficient `c(n)` vanishes. -/
theorem isCongruentNumber_iff_tunnellCoeff (hR : RankStatement) {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) : IsCongruentNumber n ↔ tunnellCoeff n = 0 :=
  tunnell_congruent_number_iff_of_rankClause_all hn hsq (rankClause_congruentCurve hR hn hsq)

/-- **Under the rank statement, every squarefree `n ≡ 5, 6, 7 (mod 8)` is a congruent number.** -/
theorem isCongruentNumber_of_mod8 (hR : RankStatement) {n : ℕ} (hsq : Squarefree n)
    (hn8 : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : IsCongruentNumber n :=
  isCongruentNumber_of_rankClause_of_mod8 hsq hn8
    (rankClause_congruentCurve hR (by omega) hsq)

end TauTrack.BSDReduction
