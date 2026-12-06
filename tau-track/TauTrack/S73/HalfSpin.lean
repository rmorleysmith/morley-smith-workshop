import TauTrack.S73.ParityLambda
import TauCeti.RingTheory.LambdaRing.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The half-spin modules: ranks, and the Euler factor at `X = 1`

S73 (`docs/S73-PLAN.md` §8.17), the open points of §8.16.

**Ranks by augmentation.**
* `rank : ℤ[S] → ℤ`, `[s] ↦ 1`, is a λ-map to the binomial structure on `ℤ` (`liftLines` from
  `TauTrack/LambdaRing/Lines.lean`: every `1` is a line). So `rank(λᵏ z) = C(rank z, k)`
  (`rank_lambda_of_rank_eq`).
* `rank_evenPart_spinor`, `rank_oddPart_spinor`: **`Λ^{even}` and `Λ^{odd}` of the genus-two
  class `V` both have rank `8`**, the two half-spin modules of `Spin(4, 4)` (Lefschetz `3` plus
  primitive `5`; `H¹ ⊕ H³`).
* `rank_supertrace`, `rank_trace`: for `z` of rank `n ≥ 1`, `Σ(−1)ᵏλᵏz` has rank `0` and `Σλᵏz`
  has rank `2ⁿ`, so each half has rank `2ⁿ⁻¹`: the Euler characteristic of an exterior algebra is
  zero.

**The Euler factor at `X = 1`.**
* `coeff_eulerFactor`: the `Xᵏ`-coefficient of `ε(λ_{−X} z)` is `(−1)ᵏ ε(λᵏ z)`.
* `LambdaDimLE n z`: `λᵏ z = 0` for `k > n`; sums of `n` lines satisfy it
  (`lambdaDimLE_sum_lines`).
* `eulerFactor_eq_trunc`: then the Euler factor is a polynomial of degree `≤ n`, and
  **`eval_one_eulerFactor`**: its value at `X = 1` is `ε(λ₋₁ z) = ε(Σ(−1)ᵏλᵏz)`, the supertrace.
* `eval_one_eulerFactor_sum_lines`: for lines `ℓᵢ` this is `∏(1 − ℓᵢ)`; for genus two,
  `eval_one_eulerFactor_spinor`: `(1 − a)(1 − a′)(1 − b)(1 − b′)`.

Read for a curve or abelian surface over `𝔽_q`: the Euler factor `det(1 − Frob·X | H¹)` at
`X = 1` is `det(1 − Frob | H¹) = Σ(−1)ᵏ tr(Frob | Λᵏ H¹)`, Lefschetz's fixed-point count, and it
equals `#A(𝔽_q)` (Weil `[memory]`). In the λ-ring it is the parity `(−1)^F` of §8.16 taken
through `ε`.
-/

open PowerSeries TauCeti TauCeti.PreLambdaStructure
open MonoidAlgebra (of single)
open TauTrack.S73.LambdaH2 TauTrack.S73.GenusTwoLambda TauTrack.S73.ParityLambda
open TauTrack.LambdaRing

namespace TauTrack.S73.HalfSpin

/-! ## The rank -/

section Rank

variable (S : Type*) [CommRing S]

/-- **The rank** `ℤ[S] → ℤ`, `[s] ↦ 1`, a λ-map to the binomial structure. -/
noncomputable def rank : PreLambdaHom (lineMonomial S) (binomial ℤ) :=
  liftLines (1 : S →* ℤ) fun _ => isLine_binomial_one

variable {S}

@[simp] theorem rank_of (s : S) : rank S (of ℤ S s) = 1 := by
  rw [rank, liftLines_of, MonoidHom.one_apply]

/-- `rank(λᵏ z) = C(rank z, k)`. -/
theorem rank_lambda_of_rank_eq {n : ℕ} {z : MonoidAlgebra ℤ S} (hz : rank S z = n) (k : ℕ) :
    rank S ((lineMonomial S).lambda k z) = n.choose k := by
  rw [PreLambdaHom.map_lambda, hz, binomial_lambda_natCast]

theorem rank_spinor (a a' b b' : S) : rank S (spinor a a' b b') = (4 : ℕ) := by
  simp only [spinor, map_add, rank_of]
  norm_num

/-- **`Λ^{even} V` has rank `8`**: `1 + 6 + 1`. -/
theorem rank_evenPart_spinor (a a' b b' : S) : rank S (evenPart (spinor a a' b b')) = 8 := by
  rw [evenPart, map_add, map_add, map_one, rank_lambda_of_rank_eq (rank_spinor a a' b b'),
    rank_lambda_of_rank_eq (rank_spinor a a' b b')]
  decide

/-- **`Λ^{odd} V` has rank `8`**: `4 + 4`. -/
theorem rank_oddPart_spinor (a a' b b' : S) : rank S (oddPart (spinor a a' b b')) = 8 := by
  rw [oddPart, map_add, rank_spinor, rank_lambda_of_rank_eq (rank_spinor a a' b b')]
  decide

/-- **The supertrace has rank zero**: `Σ(−1)ᵏ C(n, k) = 0` for `n ≥ 1`. -/
theorem rank_supertrace {n : ℕ} (hn : n ≠ 0) {z : MonoidAlgebra ℤ S} (hz : rank S z = n) :
    rank S (∑ k ∈ Finset.range (n + 1), (-1) ^ k * (lineMonomial S).lambda k z) = 0 := by
  rw [map_sum]
  simp only [map_mul, map_pow, map_neg, map_one, rank_lambda_of_rank_eq hz]
  exact Int.alternating_sum_range_choose_of_ne hn

/-- **The trace has rank `2ⁿ`**. -/
theorem rank_trace {n : ℕ} {z : MonoidAlgebra ℤ S} (hz : rank S z = n) :
    rank S (∑ k ∈ Finset.range (n + 1), (lineMonomial S).lambda k z) = 2 ^ n := by
  rw [map_sum]
  simp only [rank_lambda_of_rank_eq hz]
  exact_mod_cast Nat.sum_range_choose n

end Rank

/-! ## The Euler factor at `X = 1` -/

section Euler

variable {S : Type*} [CommRing S]

/-- The `Xᵏ`-coefficient of `ε(λ_{−X} z)` is `(−1)ᵏ ε(λᵏ z)`. -/
theorem coeff_eulerFactor (k : ℕ) (z : MonoidAlgebra ℤ S) :
    coeff k (eulerFactor z) = (-1) ^ k * ev S ((lineMonomial S).lambda k z) := by
  rw [eulerFactor, PowerSeries.coeff_map, coeff_rescale, coeff_totalSeries, map_mul, map_pow,
    map_neg, map_one]

/-- `z` has λ-dimension at most `n`: `λᵏ z = 0` for `k > n`. -/
def LambdaDimLE (n : ℕ) (z : MonoidAlgebra ℤ S) : Prop :=
  ∀ k, n < k → (lineMonomial S).lambda k z = 0

theorem lambdaDimLE_sum_lines {ι : Type*} (s : Finset ι) (ℓ : ι → S) :
    LambdaDimLE s.card (∑ i ∈ s, of ℤ S (ℓ i)) :=
  fun _ hk => lambda_sum_lines_eq_zero _ s _ (fun i _ => isLine_lineMonomial_of (ℓ i)) hk

/-- **The Euler factor is a polynomial** of degree `≤ n`. -/
theorem eulerFactor_eq_trunc {n : ℕ} {z : MonoidAlgebra ℤ S} (h : LambdaDimLE n z) :
    eulerFactor z = (trunc (n + 1) (eulerFactor z) : S⟦X⟧) := by
  ext k
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hk
  · rfl
  · rw [coeff_eulerFactor, h k (by omega), map_zero, mul_zero]

/-- **The Euler factor at `X = 1` is `ε(λ₋₁ z)`**, the supertrace. -/
theorem eval_one_eulerFactor {n : ℕ} {z : MonoidAlgebra ℤ S} :
    (trunc (n + 1) (eulerFactor z)).eval 1 =
      ev S (∑ k ∈ Finset.range (n + 1), (-1) ^ k * (lineMonomial S).lambda k z) := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ n), map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [coeff_trunc, Finset.mem_range.1 hk, ↓reduceIte]
  rw [coeff_eulerFactor, one_pow, mul_one, map_mul, map_pow, map_neg, map_one]

/-- For lines: **`∏(1 − ℓᵢ)`**. -/
theorem eval_one_eulerFactor_sum_lines {ι : Type*} (s : Finset ι) (ℓ : ι → S) :
    (trunc (s.card + 1) (eulerFactor (∑ i ∈ s, of ℤ S (ℓ i)))).eval 1 = ∏ i ∈ s, (1 - ℓ i) := by
  rw [eval_one_eulerFactor, sum_pow_mul_lambda_sum_lines (lineMonomial S) s (fun i => of ℤ S (ℓ i))
    (fun i _ => isLine_lineMonomial_of (ℓ i)) (-1), map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_add, map_one, map_mul, map_neg, map_one, ev_of]
  ring

theorem spinor_eq_sum_of (a a' b b' : S) :
    spinor a a' b b' = ∑ i : Fin 4, of ℤ S (![a, a', b, b'] i) := by
  simp only [spinor, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  abel

/-- **Genus two**: the Euler factor of `H¹` at `X = 1` is `(1 − a)(1 − a′)(1 − b)(1 − b′)`. -/
theorem eval_one_eulerFactor_spinor (a a' b b' : S) :
    (trunc 5 (eulerFactor (spinor a a' b b'))).eval 1 =
      (1 - a) * (1 - a') * (1 - b) * (1 - b') := by
  have h := eval_one_eulerFactor_sum_lines (Finset.univ : Finset (Fin 4)) ![a, a', b, b']
  rw [Finset.card_univ, Fintype.card_fin, ← spinor_eq_sum_of, Fin.prod_univ_four] at h
  simpa [mul_assoc] using h

/-- The genus-two Euler factor is a polynomial of degree `≤ 4`. -/
theorem eulerFactor_spinor_eq_trunc (a a' b b' : S) :
    eulerFactor (spinor a a' b b') = (trunc 5 (eulerFactor (spinor a a' b b')) : S⟦X⟧) := by
  have h := lambdaDimLE_sum_lines (Finset.univ : Finset (Fin 4)) ![a, a', b, b']
  rw [Finset.card_univ, Fintype.card_fin, ← spinor_eq_sum_of] at h
  exact eulerFactor_eq_trunc h

end Euler

end TauTrack.S73.HalfSpin
