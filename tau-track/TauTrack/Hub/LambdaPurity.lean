import TauTrack.S73.LambdaH2
import TauTrack.Hub.RHPencil

/-!
# Hub: local Weil RH for every `λᵏ(n·H¹)`, by purity of the λ-operations

Frobenius eigenvalues live in the line-monomial λ-ring `ℤ[ℂ]` (TauCeti's `lineMonomial`), where
`λᵏ` of a sum of lines is the elementary symmetric expression (`S73/LambdaH2.lean`). Call
`z ∈ ℤ[ℂ]` **pure of weight `w`** over `q` (`IsPure q w z`) when every eigenvalue in its support
satisfies `|γ|² = qʷ`.

* `IsPure.add`, `IsPure.mul`, `IsPure.sum`: weights are preserved by sums and add under products.
* `IsPure.lambda`: **if `z` is pure of weight `w`, then `λᵏ z` is pure of weight `kw`.** The
  proof is one induction over the support of `z` with TauCeti's axiom `λᵏ(x + y) = Σ λⁱx λʲy`.
* `isPure_lambda_hodge`: **local Weil RH for every `λᵏ(n·H¹)`**, i.e. for `Hᵏ(Eⁿ)`: if the two
  eigenvalues `α, β` of `H¹(E)` lie on `|·|² = q`, every eigenvalue of `λᵏ(n([α] + [β]))` lies on
  `|·|² = qᵏ`. `isPure_H2`: the case `H²(E × E)` of S62/S73, whose Euler factor is S62's
  `h2CharPoly` (`eulerFactor_H2_eq_h2CharPoly`).
* `isPure_lambda_hodge_iff`: for `1 ≤ k ≤ n` the converse holds: **RH for `Hᵏ(Eⁿ)` is
  equivalent to Hasse's bound for `E`.**
* `IsEffective.lambda`, `eulerFactor_eq_prod`: for an effective `z` (non-negative
  multiplicities), `ε(λ_{−X} z) = ∏_{γ ∈ R(z)} (1 − γX)` with `R(z)` the eigenvalue multiset
  (`rootMultiset`); so `R(λᵏ(n·H¹))` is the multiset of reciprocal roots of
  `det(1 − Frob·X | Hᵏ(Eⁿ))`.
* `pencil_nonneg_of_isPure`, `pencil_lambda_hodge`: through `rh_iff_pencil_nonneg`, **the
  Frobenius pencil of `Hᵏ(Eⁿ)` at `qᵏ` is positive semi-definite**.
* `weil_rh_power_elliptic`: for an elliptic curve over `𝔽_q`, TauCeti's Hasse bound
  (`frobenius_rh`) gives all of the above for every `k` and `n`.

Classical: Weil (1948) for abelian varieties, here only for powers of an elliptic curve; the
λ-ring reading of `Hᵏ` (Grothendieck); purity of exterior powers is the weight argument of
Deligne's Weil I at its simplest. S75, task T3 (`docs/ZETA-TATE-CONSOLIDATION.md`).
-/

open MonoidAlgebra TauCeti TauCeti.PreLambdaStructure Complex
open TauTrack.S73.LambdaH2

namespace TauTrack.Hub

/-! ### Purity -/

/-- `z ∈ ℤ[ℂ]` is **pure of weight `w`** over `q`: every eigenvalue in its support has
`|γ|² = qʷ`. -/
def IsPure (q : ℝ) (w : ℕ) (z : MonoidAlgebra ℤ ℂ) : Prop :=
  ∀ γ ∈ z.coeff.support, normSq γ = q ^ w

variable {q : ℝ}

theorem isPure_zero (w : ℕ) : IsPure q w 0 := fun γ h ↦ by simp at h

theorem IsPure.add {w : ℕ} {x y : MonoidAlgebra ℤ ℂ} (hx : IsPure q w x) (hy : IsPure q w y) :
    IsPure q w (x + y) := fun γ hγ ↦ by
  classical
  rw [coeff_add] at hγ
  rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h | h
  · exact hx γ h
  · exact hy γ h

theorem IsPure.mul {v w : ℕ} {x y : MonoidAlgebra ℤ ℂ} (hx : IsPure q v x) (hy : IsPure q w y) :
    IsPure q (v + w) (x * y) := fun γ hγ ↦ by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset x y hγ)
  rw [map_mul, hx a ha, hy b hb, pow_add]

theorem IsPure.sum {ι : Type*} {w : ℕ} (s : Finset ι) {f : ι → MonoidAlgebra ℤ ℂ}
    (h : ∀ i ∈ s, IsPure q w (f i)) : IsPure q w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPure_zero (q := q) w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem IsPure.nsmul {w : ℕ} {x : MonoidAlgebra ℤ ℂ} (hx : IsPure q w x) (n : ℕ) :
    IsPure q w (n • x) := fun γ hγ ↦ by
  rw [coeff_smul] at hγ
  exact hx γ (Finsupp.support_smul hγ)

theorem isPure_single {w : ℕ} {m : ℂ} {r : ℤ} (h : r ≠ 0 → normSq m = q ^ w) :
    IsPure q w (single m r) := fun γ hγ ↦ by
  by_cases hr : r = 0
  · simp [hr] at hγ
  · rw [coeff_single, Finsupp.support_single _ hr, Finset.mem_singleton] at hγ
    rw [hγ]
    exact h hr

theorem isPure_of {m : ℂ} (hm : normSq m = q) : IsPure q 1 (of ℤ ℂ m) :=
  isPure_single fun _ ↦ by rw [hm, pow_one]

theorem isPure_lambda_single {w : ℕ} {m : ℂ} {r : ℤ} (h : r ≠ 0 → normSq m = q ^ w) (k : ℕ) :
    IsPure q (k * w) ((lineMonomial ℂ).lambda k (single m r)) := by
  rw [lineMonomial_lambda_single]
  refine isPure_single fun hc ↦ ?_
  by_cases hr : r = 0
  · subst hr
    rcases k with _ | k
    · simp
    · exact absurd (Ring.choose_zero_succ ℤ k) hc
  · rw [map_pow, h hr, ← pow_mul, mul_comm w k]

/-- **Purity of the λ-operations**: if `z` is pure of weight `w`, `λᵏ z` is pure of weight `kw`. -/
theorem IsPure.lambda {w : ℕ} {z : MonoidAlgebra ℤ ℂ} (hz : IsPure q w z) (k : ℕ) :
    IsPure q (k * w) ((lineMonomial ℂ).lambda k z) := by
  revert k
  induction z using MonoidAlgebra.induction with
  | zero =>
    intro k
    rw [← single_zero (1 : ℂ)]
    exact isPure_lambda_single (fun h ↦ absurd rfl h) k
  | single_add m r x hm hr ih =>
    intro k
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hpm : normSq m = q ^ w := hz m (by
      rw [Finsupp.mem_support_iff, coeff_add, Finsupp.add_apply, hxm, add_zero, coeff_single,
        Finsupp.single_eq_same]
      exact hr)
    have hpx : IsPure q w x := fun γ hγ ↦ by
      have hγm : γ ≠ m := fun h ↦ hm (h ▸ hγ)
      refine hz γ ?_
      rw [Finsupp.mem_support_iff, coeff_add, Finsupp.add_apply, coeff_single,
        Finsupp.single_eq_of_ne hγm, zero_add]
      exact Finsupp.mem_support_iff.mp hγ
    rw [(lineMonomial ℂ).lambda_add]
    refine IsPure.sum _ fun ij hij ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have := (isPure_lambda_single (r := r) (fun _ ↦ hpm) ij.1).mul (ih hpx ij.2)
    rwa [← add_mul, hij] at this

/-! ### `Hᵏ(Eⁿ) = λᵏ(n·H¹)` -/

/-- **Local Weil RH for `Hᵏ(Eⁿ)`**: if `|α|² = |β|² = q`, every eigenvalue of
`λᵏ(n([α] + [β]))` has `|γ|² = qᵏ`. -/
theorem isPure_lambda_hodge {α β : ℂ} (hα : normSq α = q) (hβ : normSq β = q) (n k : ℕ) :
    IsPure q k ((lineMonomial ℂ).lambda k (n • (of ℤ ℂ α + of ℤ ℂ β))) := by
  have h := (((isPure_of hα).add (isPure_of hβ)).nsmul n).lambda k
  rwa [mul_one] at h

/-- `H²(E × E)` is pure of weight `2`. -/
theorem isPure_H2 {α β : ℂ} (hα : normSq α = q) (hβ : normSq β = q) : IsPure q 2 (H2 α β) :=
  isPure_lambda_hodge hα hβ 2 2

theorem coeff_lambda_hodge_nonneg_le (n k : ℕ) (α β : ℂ) (ij : ℕ × ℕ)
    (hij : ij ∈ Finset.HasAntidiagonal.antidiagonal k) :
    ((n.choose ij.1 * n.choose ij.2 : ℕ) : ℤ) ≤
      ((lineMonomial ℂ).lambda k (n • (of ℤ ℂ α + of ℤ ℂ β))).coeff (α ^ ij.1 * β ^ ij.2) := by
  classical
  rw [lambda_hodge, coeff_sum, Finsupp.finsetSum_apply]
  have hle := Finset.single_le_sum (f := fun ij' : ℕ × ℕ ↦
      (single (α ^ ij'.1 * β ^ ij'.2) ((n.choose ij'.1 * n.choose ij'.2 : ℕ) : ℤ)).coeff
        (α ^ ij.1 * β ^ ij.2))
    (fun ij' _ ↦ by
      rw [coeff_single, Finsupp.single_apply]
      split_ifs <;> positivity) hij
  simpa [coeff_single] using hle

/-- **The converse, for `1 ≤ k ≤ n`**: RH for `Hᵏ(Eⁿ)` forces Hasse's bound for `E`. -/
theorem isPure_lambda_hodge_iff (hq : 0 < q) {α β : ℂ} {n k : ℕ} (hk : k ≠ 0) (hkn : k ≤ n) :
    IsPure q k ((lineMonomial ℂ).lambda k (n • (of ℤ ℂ α + of ℤ ℂ β))) ↔
      normSq α = q ∧ normSq β = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ isPure_lambda_hodge h.1 h.2 n k⟩
  have hpos : 0 < ((n.choose k * n.choose 0 : ℕ) : ℤ) := by
    have := Nat.choose_pos hkn
    simp only [Nat.choose_zero_right, mul_one]
    exact_mod_cast this
  have hpos' : 0 < ((n.choose 0 * n.choose k : ℕ) : ℤ) := by
    rw [mul_comm]; exact hpos
  have hα := coeff_lambda_hodge_nonneg_le n k α β (k, 0)
    (by simp [Finset.HasAntidiagonal.mem_antidiagonal])
  have hβ := coeff_lambda_hodge_nonneg_le n k α β (0, k)
    (by simp [Finset.HasAntidiagonal.mem_antidiagonal])
  have hα' := h _ (Finsupp.mem_support_iff.mpr (hpos.trans_le hα).ne')
  have hβ' := h _ (Finsupp.mem_support_iff.mpr (hpos'.trans_le hβ).ne')
  simp only [pow_zero, mul_one, one_mul, map_pow] at hα' hβ'
  exact ⟨(pow_left_inj₀ (normSq_nonneg α) hq.le hk).mp hα',
    (pow_left_inj₀ (normSq_nonneg β) hq.le hk).mp hβ'⟩

/-! ### Effective classes and their eigenvalue multisets -/

/-- `z` is effective: every multiplicity is non-negative. -/
def IsEffective (z : MonoidAlgebra ℤ ℂ) : Prop := ∀ γ, 0 ≤ z.coeff γ

theorem isEffective_zero : IsEffective 0 := fun γ ↦ by simp

theorem IsEffective.add {x y : MonoidAlgebra ℤ ℂ} (hx : IsEffective x) (hy : IsEffective y) :
    IsEffective (x + y) := fun γ ↦ by
  rw [coeff_add, Finsupp.add_apply]
  exact add_nonneg (hx γ) (hy γ)

theorem IsEffective.mul {x y : MonoidAlgebra ℤ ℂ} (hx : IsEffective x) (hy : IsEffective y) :
    IsEffective (x * y) := fun γ ↦ by
  classical
  rw [coeff_mul]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (hx a) (hy b)
  · exact le_rfl

theorem IsEffective.sum {ι : Type*} (s : Finset ι) {f : ι → MonoidAlgebra ℤ ℂ}
    (h : ∀ i ∈ s, IsEffective (f i)) : IsEffective (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isEffective_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem isEffective_single {m : ℂ} {r : ℤ} (hr : 0 ≤ r) : IsEffective (single m r) := fun γ ↦ by
  rw [coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hr
  · exact le_rfl

theorem isEffective_lambda_single {m : ℂ} {r : ℤ} (hr : 0 ≤ r) (k : ℕ) :
    IsEffective ((lineMonomial ℂ).lambda k (single m r)) := by
  rw [lineMonomial_lambda_single]
  refine isEffective_single ?_
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  rw [Ring.choose_natCast]
  positivity

/-- **`λᵏ` of an effective class is effective.** -/
theorem IsEffective.lambda {z : MonoidAlgebra ℤ ℂ} (hz : IsEffective z) (k : ℕ) :
    IsEffective ((lineMonomial ℂ).lambda k z) := by
  revert k
  induction z using MonoidAlgebra.induction with
  | zero =>
    intro k
    rw [← single_zero (1 : ℂ)]
    exact isEffective_lambda_single le_rfl k
  | single_add m r x hm _ ih =>
    intro k
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hr : 0 ≤ r := by
      have := hz m
      rwa [coeff_add, Finsupp.add_apply, hxm, add_zero, coeff_single, Finsupp.single_eq_same]
        at this
    have hx : IsEffective x := fun γ ↦ by
      by_cases hγ : γ = m
      · rw [hγ, hxm]
      · have := hz γ
        rwa [coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_eq_of_ne hγ,
          zero_add] at this
    rw [(lineMonomial ℂ).lambda_add]
    exact IsEffective.sum _ fun ij _ ↦ (isEffective_lambda_single hr ij.1).mul (ih hx ij.2)

theorem isEffective_lambda_hodge (n k : ℕ) (α β : ℂ) :
    IsEffective ((lineMonomial ℂ).lambda k (n • (of ℤ ℂ α + of ℤ ℂ β))) := by
  refine IsEffective.lambda (fun γ ↦ ?_) k
  rw [coeff_smul, Finsupp.smul_apply, coeff_add, Finsupp.add_apply]
  refine nsmul_nonneg (add_nonneg ?_ ?_) n <;>
    · rw [of_apply, coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num

/-- The eigenvalue multiset of `z`: each `γ` in the support with multiplicity `z(γ)`. -/
noncomputable def rootMultiset (z : MonoidAlgebra ℤ ℂ) : Multiset ℂ :=
  z.coeff.support.val.bind fun m ↦ Multiset.replicate (z.coeff m).toNat m

theorem mem_support_of_mem_rootMultiset {z : MonoidAlgebra ℤ ℂ} {γ : ℂ}
    (h : γ ∈ rootMultiset z) : γ ∈ z.coeff.support := by
  obtain ⟨m, hm, hγ⟩ := Multiset.mem_bind.mp h
  rw [Multiset.eq_of_mem_replicate hγ]
  exact hm

theorem eulerFactor_zero' : eulerFactor (0 : MonoidAlgebra ℤ ℂ) = 1 := by
  have h := eulerFactor_add (0 : MonoidAlgebra ℤ ℂ) 0
  rw [add_zero] at h
  have hu : IsUnit (eulerFactor (0 : MonoidAlgebra ℤ ℂ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_eulerFactor]
    exact isUnit_one
  exact hu.mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem eulerFactor_sum {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℤ ℂ) :
    eulerFactor (∑ i ∈ s, f i) = ∏ i ∈ s, eulerFactor (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eulerFactor_zero'
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eulerFactor_add, ih]

/-- **For an effective class, `ε(λ_{−X} z) = ∏_{γ ∈ R(z)} (1 − γX)`.** -/
theorem eulerFactor_eq_prod {z : MonoidAlgebra ℤ ℂ} (hz : IsEffective z) :
    eulerFactor z =
      ((rootMultiset z).map fun γ ↦ 1 - PowerSeries.C γ * PowerSeries.X).prod := by
  conv_lhs => rw [← sum_coeff_single z]
  rw [Finsupp.sum, eulerFactor_sum, rootMultiset, Multiset.map_bind, Multiset.prod_bind,
    ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate, ← Int.toNat_of_nonneg (hz m), ← nsmul_of,
    eulerFactor_nsmul, eulerFactor_of, Int.toNat_natCast]

/-! ### The pencil -/

theorem normSq_of_mem_rootMultiset {w : ℕ} {z : MonoidAlgebra ℤ ℂ} (hz : IsPure q w z) {γ : ℂ}
    (h : γ ∈ rootMultiset z) : normSq γ = q ^ w :=
  hz γ (mem_support_of_mem_rootMultiset h)

/-- **Purity is the positivity of the Frobenius pencil** at `qʷ` (`rh_iff_pencil_nonneg`). -/
theorem pencil_nonneg_of_isPure (hq : 0 < q) {w : ℕ} {z : MonoidAlgebra ℤ ℂ} (hz : IsPure q w z) :
    ∀ f : Polynomial ℂ, f.degree < (rootMultiset z).card →
      0 ≤ (pencilForm (q ^ w) (rootMultiset z) f).re := by
  have hqw : 0 < q ^ w := pow_pos hq w
  have hne : ∀ γ ∈ rootMultiset z, γ ≠ 0 := fun γ hγ h0 ↦ by
    have := normSq_of_mem_rootMultiset hz hγ
    rw [h0, map_zero] at this
    exact hqw.ne this
  refine (rh_iff_pencil_nonneg hqw _ (fun h0 ↦ hne 0 h0 rfl) fun γ hγ ↦ ?_).mpr
    fun γ hγ ↦ normSq_of_mem_rootMultiset hz hγ
  rw [(circInv_eq_self_iff (hne γ hγ)).mpr (normSq_of_mem_rootMultiset hz hγ)]
  exact hγ

/-- **The Frobenius pencil of `Hᵏ(Eⁿ)` is positive semi-definite**, given Hasse for `E`. -/
theorem pencil_lambda_hodge (hq : 0 < q) {α β : ℂ} (hα : normSq α = q) (hβ : normSq β = q)
    (n k : ℕ) (f : Polynomial ℂ)
    (hf : f.degree <
      (rootMultiset ((lineMonomial ℂ).lambda k (n • (of ℤ ℂ α + of ℤ ℂ β)))).card) :
    0 ≤ (pencilForm (q ^ k)
      (rootMultiset ((lineMonomial ℂ).lambda k (n • (of ℤ ℂ α + of ℤ ℂ β)))) f).re :=
  pencil_nonneg_of_isPure hq (isPure_lambda_hodge hα hβ n k) f hf

/-- **Weil's RH for the powers of an elliptic curve over `𝔽_q`**: with `α` a root of
`X² − a_qX + q` and `β = a_q − α`, every reciprocal root of `det(1 − Frob·X | Hᵏ(Eⁿ))` has
`|γ|² = qᵏ`, from TauCeti's Hasse bound. -/
theorem weil_rh_power_elliptic {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) (α : ℂ)
    (hα : α ^ 2 - (W.frobeniusTrace : ℂ) * α + (Nat.card F : ℂ) = 0) (n k : ℕ) :
    IsPure (Nat.card F) k
      ((lineMonomial ℂ).lambda k (n • (of ℤ ℂ α + of ℤ ℂ ((W.frobeniusTrace : ℂ) - α)))) := by
  refine isPure_lambda_hodge (frobenius_rh W α hα) (frobenius_rh W _ ?_) n k
  linear_combination hα

end TauTrack.Hub
