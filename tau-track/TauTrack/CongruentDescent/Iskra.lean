/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.MonskyDescent
import TauTrack.CongruentDescent.MonskyIskra
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Iskra's non-congruent numbers with any number of prime factors

Let `p₁, …, p_k` be distinct primes `≡ 3 (mod 8)` with `(p_j/p_i) = −1` for all `j < i`
(Iskra 1996, recalled). Then `n = p₁ ⋯ p_k` is not a congruent number, `E_n : y² = x³ − n²x` has
rank `0`, and `Ш(E_n)[2] = 0`.

The proof joins the two halves of task T015 (STRUCTURES 1.301):

* the descent side, `monsky_criterion` (`MonskyDescent.lean`): an invertible Monsky matrix bounds
  `Sel₂(E_n)` by the image of the rational `2`-torsion;
* the matrix side, `monskyMatrix_det_ne_zero_of_iskra` (`MonskyIskra.lean`): for Iskra's primes,
  `D₂ = 1`, `D₋₂ = 0` and quadratic reciprocity make the Rédei block lower triangular, and the
  determinant of Monsky's matrix is `det(A² + A + 1) = 1`.

A descent through a single `2`-isogeny does not reach these `n` for odd `k ≥ 3`: for
`n = 3·19·43`, `Ш(E'_n)[2] ≅ (ℤ/2)²` on the isogenous curve `y² = x³ + 4n²x` (PARI, 15 Dec 2026).
The instance `iskra_2451` records that case.
-/

namespace TauTrack.CongruentDescent

open TauTrack.GrossZagier.TunnellCongruentNumber

/-- **Iskra's theorem.** Distinct primes `p_i ≡ 3 (mod 8)` with `(p_j/p_i) = −1` for `j < i`:
`n = ∏ p_i` has rank `0`, is not congruent, and `Ш(E_n)[2] = 0`. -/
theorem iskra_criterion {k : ℕ} {ps : Fin k → ℕ} (hps : OddPrimes ps)
    (h8 : ∀ i, ps i % 8 = 3)
    (hchain : ∀ i j, j < i → jacobiSym (ps j : ℤ) (ps i) = -1) :
    Module.finrank ℤ (congruentCurve (∏ i, ps i)).toAffine.Point = 0 ∧
      ¬ IsCongruentNumber (∏ i, ps i) ∧
      ∀ c ∈ (congruentCurve (∏ i, ps i)).sha, 2 • c = 0 → c = 0 := by
  have h := monsky_criterion hps false (monskyMatrix_det_ne_zero_of_iskra ps hps h8 hchain)
  rwa [monskyN_false] at h

/-- `3, 19, 43` form an Iskra chain. -/
theorem oddPrimes_3_19_43 : OddPrimes ![3, 19, 43] where
  prime i := by fin_cases i <;> norm_num
  ne_two i := by fin_cases i <;> simp
  injective := by decide

/-- **`2451 = 3·19·43` is not congruent**, `E₂₄₅₁` has rank `0` and `Ш(E₂₄₅₁)[2] = 0`: the first
case of Iskra's family beyond the reach of a single `2`-isogeny. -/
theorem iskra_2451 :
    Module.finrank ℤ (congruentCurve 2451).toAffine.Point = 0 ∧
      ¬ IsCongruentNumber 2451 ∧
      ∀ c ∈ (congruentCurve 2451).sha, 2 • c = 0 → c = 0 := by
  have h := iskra_criterion oddPrimes_3_19_43 (fun i => by fin_cases i <;> rfl)
    (fun i j hji => by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> norm_num)
  have hprod : (∏ i, ![3, 19, 43] i : ℕ) = 2451 := by
    simp [Fin.prod_univ_succ]
  rwa [hprod] at h

end TauTrack.CongruentDescent
