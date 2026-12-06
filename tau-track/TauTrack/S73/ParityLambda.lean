import TauTrack.S73.GenusTwoLambda
import TauTrack.S73.QuaternionicK

/-!
# The parity in the λ-ring: `(−1)^F` as the twist by the sign line

S73-PLAN §8.16, proposal P4 of §8.12. The parity operator of S49 acts on `ΛV` by `(−1)ᵏ` on
`Λᵏ`. In a λ-ring it is the twist by the line `[−1]`, its supertrace is `λ₋₁`, and on `K(ℂPᵐ)`
complex conjugation acts on the associated graded by the same sign.

**Lines in any pre-λ-ring.**
* `totalSeries_sum_lines`: `λ_t(Σ ℓᵢ) = ∏(1 + ℓᵢt)`, a polynomial; `lambda_sum_lines_eq_zero`:
  `λᵏ` of `n` lines vanishes for `k > n`.
* `sum_pow_mul_lambda_sum_lines`: **`Σ_k cᵏ λᵏ(Σ ℓᵢ) = ∏(1 + cℓᵢ)`**. At `c = −1` this is the
  supertrace `str = Σ(−1)ᵏλᵏ = ∏(1 − ℓᵢ)`, at `c = 1` the trace `∏(1 + ℓᵢ)`.

**The parity is the twist by `[−1]`** (`ℤ[S]`).
* `lambda_of_mul`: `λᵏ([r]z) = [rᵏ]λᵏz` (from `ProjectiveK`'s twisting); `lambda_neg_one_mul`:
  `λᵏ([−1]z) = [(−1)ᵏ]λᵏz`, so `[−1]` is `(−1)^F` on `ΛV`.
* `ev_lambda_neg_one_mul`: after `ε`, the sign `(−1)ᵏ`.

**Genus one.** `str_E`: `1 − V + λ²V = (1 − [α])(1 − [β])`; `ev_str_E`: `ε` of it is
`1 − (α + β) + αβ`, which is `#E(𝔽_p) = 1 − a_p + p` when `α + β = a_p`, `αβ = p`;
`ev_str_E_twist`: the twist gives `1 + a_p + p`.

**Genus two: the two half-spin modules.** For `V = spinor a a′ b b′` (`aa′ = bb′ = q`),
`evenPart V = 1 + λ²V + λ⁴V` and `oddPart V = V + λ³V` are `Λ^{even}` and `Λ^{odd}` (rank four).
* `evenPart_spinor`: **`Λ^{even} = (1 + [q] + [q²]) + W`**, and `oddPart_spinor`:
  **`Λ^{odd} = (1 + [q]) V`**. This is the Lefschetz decomposition: the classes `1, ω, ω²` and
  the primitive part `W` of `H²`, and `H¹ ⊕ H³ = V ⊗ (1 + [q])`.
* `evenPart_sub_oddPart`, `evenPart_add_oddPart`: `Λ^{even} ∓ Λ^{odd} = ∏(1 ∓ [ℓ])`, for any
  four eigenvalues; `ev_evenPart_sub_oddPart`: `ε(str) = 1 − a₁ + a₂ − qa₁ + q²`, the Euler
  factor of `spinor` at `X = 1`.
* `evenPart_neg_one_mul`, `oddPart_neg_one_mul`: the twist fixes `Λ^{even}` and negates
  `Λ^{odd}`.

**`K(ℂPᵐ)`: conjugation on the associated graded** (§8.12).
* `x_dvd_conj_sub`: `conj c ≡ c (mod x)`.
* `conj_x_pow_mul`: **`conj(xᵃc) ≡ (−1)ᵃ xᵃc (mod x^{a+1})`**: `σ = (−1)ᵃ` on `xᵃ/x^{a+1}`. With
  `fixedConj_eq_range` (§8.12) the invariants are `ℤ[y]`, `K(ℍPⁿ)`.

The Lefschetz trace formula `#A(𝔽_q) = Σ(−1)ⁱ tr(F | Hⁱ) = det(1 − F | H¹)` (Weil), the
Lefschetz decomposition of `H*` of an abelian surface, and the action of conjugation on
`H^{2a}(ℂPᵐ)` by `(−1)ᵃ` are classical.
-/

open PowerSeries TauCeti TauCeti.PreLambdaStructure
open MonoidAlgebra (of single of_apply)
open TauTrack.S73.LambdaH2 TauTrack.S73.GenusTwoLambda

namespace TauTrack.S73.ParityLambda

/-! ## Sums of lines in a pre-λ-ring -/

section Lines

variable {R : Type*} [CommRing R] (L : PreLambdaStructure R) {ι : Type*}

theorem natDegree_one_add_C_mul_X_le (r : R) :
    (1 + Polynomial.C r * Polynomial.X).natDegree ≤ 1 := by
  have h := Polynomial.natDegree_linear_le (a := r) (b := (1 : R))
  rwa [Polynomial.C_1, add_comm] at h

theorem natDegree_prod_one_add_le (s : Finset ι) (ℓ : ι → R) :
    (∏ i ∈ s, (1 + Polynomial.C (ℓ i) * Polynomial.X)).natDegree ≤ s.card := by
  refine (Polynomial.natDegree_prod_le s _).trans ?_
  refine (Finset.sum_le_sum fun i _ => natDegree_one_add_C_mul_X_le (ℓ i)).trans ?_
  simp

/-- **`λ_t(Σ ℓᵢ) = ∏(1 + ℓᵢt)`** for lines `ℓᵢ`. -/
theorem totalSeries_sum_lines (s : Finset ι) (ℓ : ι → R) (h : ∀ i ∈ s, L.IsLine (ℓ i)) :
    L.totalSeries (∑ i ∈ s, ℓ i) =
      ((∏ i ∈ s, (1 + Polynomial.C (ℓ i) * Polynomial.X) : Polynomial R) : R⟦X⟧) := by
  rw [L.totalSeries_sum, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [(h i hi).totalSeries_eq, Polynomial.coeToPowerSeries.ringHom_apply]
  simp

theorem lambda_sum_lines (s : Finset ι) (ℓ : ι → R) (h : ∀ i ∈ s, L.IsLine (ℓ i)) (k : ℕ) :
    L.lambda k (∑ i ∈ s, ℓ i) =
      (∏ i ∈ s, (1 + Polynomial.C (ℓ i) * Polynomial.X)).coeff k := by
  rw [← L.coeff_totalSeries, totalSeries_sum_lines L s ℓ h, Polynomial.coeff_coe]

/-- **Rank**: `λᵏ` of a sum of `n` lines vanishes for `k > n`. -/
theorem lambda_sum_lines_eq_zero (s : Finset ι) (ℓ : ι → R) (h : ∀ i ∈ s, L.IsLine (ℓ i))
    {k : ℕ} (hk : s.card < k) : L.lambda k (∑ i ∈ s, ℓ i) = 0 := by
  rw [lambda_sum_lines L s ℓ h]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_prod_one_add_le s ℓ).trans_lt hk)

/-- **`Σ_k cᵏ λᵏ(Σ ℓᵢ) = ∏(1 + cℓᵢ)`**: at `c = −1` the supertrace, at `c = 1` the trace. -/
theorem sum_pow_mul_lambda_sum_lines (s : Finset ι) (ℓ : ι → R) (h : ∀ i ∈ s, L.IsLine (ℓ i))
    (c : R) :
    ∑ k ∈ Finset.range (s.card + 1), c ^ k * L.lambda k (∑ i ∈ s, ℓ i) =
      ∏ i ∈ s, (1 + c * ℓ i) := by
  calc ∑ k ∈ Finset.range (s.card + 1), c ^ k * L.lambda k (∑ i ∈ s, ℓ i)
      = ∑ k ∈ Finset.range (s.card + 1),
          (∏ i ∈ s, (1 + Polynomial.C (ℓ i) * Polynomial.X)).coeff k * c ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [lambda_sum_lines L s ℓ h, mul_comm]
    _ = (∏ i ∈ s, (1 + Polynomial.C (ℓ i) * Polynomial.X)).eval c :=
        (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_prod_one_add_le s ℓ)) c).symm
    _ = ∏ i ∈ s, (1 + c * ℓ i) := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        ring

end Lines

/-! ## The parity is the twist by `[−1]` -/

section Twist

variable {S : Type*} [CommRing S]

/-- `λᵏ([r]z) = [rᵏ]λᵏz`: twisting by a line. -/
theorem lambda_of_mul (r : S) (k : ℕ) (z : MonoidAlgebra ℤ S) :
    (lineMonomial S).lambda k (of ℤ S r * z) = of ℤ S (r ^ k) * (lineMonomial S).lambda k z := by
  rw [← (lineMonomial S).coeff_totalSeries,
    (ComplexProjectiveK.isLineGenerating_lineMonomial S).totalSeries_mul ⟨r, rfl⟩ z,
    coeff_rescale, (lineMonomial S).coeff_totalSeries, map_pow]

/-- **`(−1)^F`**: the twist by the sign line acts on `λᵏ` by `[(−1)ᵏ]`. -/
theorem lambda_neg_one_mul (k : ℕ) (z : MonoidAlgebra ℤ S) :
    (lineMonomial S).lambda k (of ℤ S (-1) * z) =
      of ℤ S ((-1) ^ k) * (lineMonomial S).lambda k z :=
  lambda_of_mul (-1) k z

theorem ev_lambda_neg_one_mul (k : ℕ) (z : MonoidAlgebra ℤ S) :
    ev S ((lineMonomial S).lambda k (of ℤ S (-1) * z)) =
      (-1) ^ k * ev S ((lineMonomial S).lambda k z) := by
  rw [lambda_neg_one_mul, map_mul, ev_of]

end Twist

/-! ## Genus one: the point count as a supertrace -/

section GenusOne

variable {S : Type*} [CommRing S]

/-- **The supertrace of `ΛH¹(E)`**: `1 − V + λ²V = (1 − [α])(1 − [β])`. -/
theorem str_E (α β : S) :
    1 - (of ℤ S α + of ℤ S β) + (lineMonomial S).lambda 2 (of ℤ S α + of ℤ S β) =
      (1 - of ℤ S α) * (1 - of ℤ S β) := by
  rw [lambda_two_E, map_mul]
  ring

/-- `ε(str) = 1 − (α + β) + αβ`, i.e. `#E(𝔽_p) = 1 − a_p + p`. -/
theorem ev_str_E (α β : S) :
    ev S (1 - (of ℤ S α + of ℤ S β) + (lineMonomial S).lambda 2 (of ℤ S α + of ℤ S β)) =
      1 - (α + β) + α * β := by
  rw [str_E, map_mul, map_sub, map_sub, map_one, ev_of, ev_of]
  ring

/-- **The quadratic twist**: the supertrace of `[−1]V` is the trace of `V`, `1 + a_p + p`. -/
theorem ev_str_E_twist (α β : S) :
    ev S (1 - of ℤ S (-1) * (of ℤ S α + of ℤ S β) +
        (lineMonomial S).lambda 2 (of ℤ S (-1) * (of ℤ S α + of ℤ S β))) =
      1 + (α + β) + α * β := by
  rw [lambda_neg_one_mul, lambda_two_E]
  simp only [map_add, map_sub, map_mul, map_one, map_pow, ev_of]
  ring

end GenusOne

/-! ## Genus two: the two half-spin modules -/

section GenusTwo

variable {S : Type*} [CommRing S]

/-- `Λ^{even}` of a class of rank four. -/
noncomputable def evenPart (z : MonoidAlgebra ℤ S) : MonoidAlgebra ℤ S :=
  1 + (lineMonomial S).lambda 2 z + (lineMonomial S).lambda 4 z

/-- `Λ^{odd}` of a class of rank four. -/
noncomputable def oddPart (z : MonoidAlgebra ℤ S) : MonoidAlgebra ℤ S :=
  z + (lineMonomial S).lambda 3 z

variable {q a a' b b' : S}

/-- **`Λ^{even} = (1 + [q] + [q²]) + W`**: the Lefschetz classes `1, ω, ω²` and the primitive
part `W` of `H²`. -/
theorem evenPart_spinor (ha : a * a' = q) (hb : b * b' = q) :
    evenPart (spinor a a' b b') = (1 + of ℤ S q + of ℤ S (q ^ 2)) + standard q a a' b b' := by
  rw [evenPart, lambda_two_spinor ha hb, lambda_four_spinor ha hb]
  abel

/-- **`Λ^{odd} = (1 + [q])V`**: `H¹ ⊕ H³`, with `H³ = [q]H¹` by Lefschetz. -/
theorem oddPart_spinor (ha : a * a' = q) (hb : b * b' = q) :
    oddPart (spinor a a' b b') = (1 + of ℤ S q) * spinor a a' b b' := by
  rw [oddPart, lambda_three_spinor ha hb]
  ring

theorem spinor_eq_sum (a a' b b' : S) :
    spinor a a' b b' = ∑ i : Fin 4, ![of ℤ S a, of ℤ S a', of ℤ S b, of ℤ S b'] i := by
  rw [spinor, Fin.sum_univ_four]
  simp [add_assoc]

theorem sum_pow_mul_lambda_spinor (a a' b b' : S) (c : MonoidAlgebra ℤ S) :
    ∑ k ∈ Finset.range 5, c ^ k * (lineMonomial S).lambda k (spinor a a' b b') =
      (1 + c * of ℤ S a) * (1 + c * of ℤ S a') * (1 + c * of ℤ S b) * (1 + c * of ℤ S b') := by
  have h := sum_pow_mul_lambda_sum_lines (lineMonomial S) Finset.univ
    ![of ℤ S a, of ℤ S a', of ℤ S b, of ℤ S b']
    (fun i _ => by fin_cases i <;> exact isLine_lineMonomial_of _) c
  rw [Finset.card_univ, Fintype.card_fin, Fin.prod_univ_four, ← spinor_eq_sum] at h
  simpa using h

/-- **The supertrace**: `Λ^{even} − Λ^{odd} = ∏(1 − [ℓ])`. -/
theorem evenPart_sub_oddPart (a a' b b' : S) :
    evenPart (spinor a a' b b') - oddPart (spinor a a' b b') =
      (1 - of ℤ S a) * (1 - of ℤ S a') * (1 - of ℤ S b) * (1 - of ℤ S b') := by
  have h := sum_pow_mul_lambda_spinor a a' b b' (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, (lineMonomial S).lambda_zero,
    (lineMonomial S).lambda_one] at h
  rw [evenPart, oddPart]
  linear_combination h

/-- **The trace**: `Λ^{even} + Λ^{odd} = ∏(1 + [ℓ])`. -/
theorem evenPart_add_oddPart (a a' b b' : S) :
    evenPart (spinor a a' b b') + oddPart (spinor a a' b b') =
      (1 + of ℤ S a) * (1 + of ℤ S a') * (1 + of ℤ S b) * (1 + of ℤ S b') := by
  have h := sum_pow_mul_lambda_spinor a a' b b' 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, (lineMonomial S).lambda_zero,
    (lineMonomial S).lambda_one] at h
  rw [evenPart, oddPart]
  linear_combination h

/-- **The Lefschetz number**: `ε(str) = 1 − a₁ + a₂ − qa₁ + q²`, the spinor Euler factor at
`X = 1`. -/
theorem ev_evenPart_sub_oddPart (ha : a * a' = q) (hb : b * b' = q) :
    ev S (evenPart (spinor a a' b b') - oddPart (spinor a a' b b')) =
      1 - (a + a' + b + b') + (2 * q + (a + a') * (b + b')) - q * (a + a' + b + b') + q ^ 2 := by
  rw [evenPart_sub_oddPart]
  simp only [map_mul, map_sub, map_one, ev_of]
  subst ha
  linear_combination (1 - (a + a') + a * a') * hb

theorem evenPart_neg_one_mul (z : MonoidAlgebra ℤ S) :
    evenPart (of ℤ S (-1) * z) = evenPart z := by
  rw [evenPart, evenPart, lambda_neg_one_mul, lambda_neg_one_mul,
    show ((-1 : S) ^ 2) = 1 by norm_num, show ((-1 : S) ^ 4) = 1 by norm_num, map_one, one_mul,
    one_mul]

theorem oddPart_neg_one_mul (z : MonoidAlgebra ℤ S) :
    oddPart (of ℤ S (-1) * z) = of ℤ S (-1) * oddPart z := by
  rw [oddPart, oddPart, lambda_neg_one_mul, mul_add, show ((-1 : S) ^ 3) = -1 by norm_num]

end GenusTwo

/-! ## `K(ℂPᵐ)`: conjugation on the associated graded -/

section Graded

open TauTrack.S73.ProjectiveK (KP x basisP basisP_apply)
open TauTrack.S73.QuaternionicK (conj conj_x v)

variable {m : ℕ}

theorem x_dvd_v_sub_one (m : ℕ) : x m ∣ v m - 1 := by
  rw [QuaternionicK.v, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
  exact Finset.dvd_sum fun j _ => by
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (⟨-1, by ring⟩ : x m ∣ -x m) _

/-- **Conjugation is the identity on `gr⁰`**: `conj c ≡ c (mod x)`. -/
theorem x_dvd_conj_sub (c : KP m) : x m ∣ conj m c - c := by
  rw [← (basisP m).sum_repr c, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [map_zsmul, ← smul_sub, basisP_apply, map_pow, conj_x, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · rw [h, pow_zero, pow_zero, sub_self]
    exact dvd_zero _
  · exact dvd_sub (dvd_pow (⟨-v m, by ring⟩ : x m ∣ -(x m * v m)) h.ne')
      (dvd_pow_self _ h.ne')

theorem conj_x_pow (a : ℕ) : conj m (x m ^ a) = (-1) ^ a * x m ^ a * v m ^ a := by
  have h : (-(x m * v m)) ^ a = (-1) ^ a * (x m * v m) ^ a := neg_pow (x m * v m) a
  rw [map_pow, conj_x, h, mul_pow, mul_assoc]

/-- **`σ = (−1)ᵃ` on the associated graded**: `conj(xᵃc) ≡ (−1)ᵃxᵃc (mod x^{a+1})`. -/
theorem conj_x_pow_mul (a : ℕ) (c : KP m) :
    ∃ w, conj m (x m ^ a * c) = (-1) ^ a * (x m ^ a * c) + x m ^ (a + 1) * w := by
  obtain ⟨d, hd⟩ := x_dvd_conj_sub c
  have hva : v m - 1 ∣ v m ^ a - 1 := by simpa using sub_dvd_pow_sub_pow (v m) 1 a
  obtain ⟨e, he⟩ := (x_dvd_v_sub_one m).trans hva
  refine ⟨(-1) ^ a * (e * conj m c + d), ?_⟩
  rw [map_mul, conj_x_pow]
  have hc : conj m c = c + x m * d := by rw [← hd]; ring
  have hv : v m ^ a = 1 + x m * e := by rw [← he]; ring
  rw [hv, hc, pow_succ]
  ring

end Graded

end TauTrack.S73.ParityLambda
