module

public import TauTrack.Unramified.Approximation
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Filtration
public import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
import all Mathlib.Basic.Logic.Basic
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.PairEval
import all TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Filtration

/-!
# A cyclic action on the elliptic formal group: elements of norm zero

Let `O` be a complete linearly topologised ring with an adic ideal `I`, `W` a Weierstrass curve
over `O`, and `Ê(I)` the group of parameters in `I` under the formal group law of `W`
(Tau Ceti's `WeierstrassCurve.FormalGroupPoint`), filtered by the subgroups `Ê(I ^ k)`.

* **Congruences** (`coe_sub_coe_mem_iff`). Two points of `Ê(I)` are congruent modulo `Ê(I ^ k)`
  exactly when their parameters are congruent modulo `I ^ k`.
* **Completeness** (`exists_sub_sum_mem_filtration`). If `O` is `I`-adically precomplete, every
  series `∑ x k` with `x k ∈ Ê(I ^ (k + 1))` has a limit in `Ê(I)`.
* **Graded pieces** (`gradedHom`). For `k ≥ 1` the parameter modulo `I ^ (k + 1)` is additive on
  `Ê(I ^ k)`, with kernel `Ê(I ^ (k + 1))`.
* **Norm zero** (`exists_eq_sub_of_cyclicNorm_eq_zero`). Let `Φ` be a ring endomorphism of `O`
  with `Φ^n = 1` and `Φ I ⊆ I`, acting additively on `Ê(I)` through the parameters. If on every
  graded piece `I ^ k / I ^ (k + 1)` an element of trace zero has the form `Φ y - y`, then every
  point of `Ê(I)` of norm zero has the form `Φ Q - Q`.

Classical: Serre, *Local Fields*, Chapter IX, §3; Silverman, *The Arithmetic of Elliptic Curves*,
IV.3.2.
-/

@[expose] public section

namespace TauTrack.Unramified

open WeierstrassCurve Finset

variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
  {W : WeierstrassCurve O} {I : Ideal O} [Fact (IsAdic I)]

omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsLinearTopology O O]
  [IsTopologicalRing O] in
private theorem hasEval_pair' {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    MvPowerSeries.HasEval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂ : Unit ⊕ Unit → O) :=
  MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent <| by rintro (_ | _) <;> assumption

/-- **The addition series preserves congruences in its first argument.** -/
theorem formalAddEval_sub_formalAddEval_mem {k : ℕ} {a b c : O} (ha : a ∈ I) (hb : b ∈ I)
    (hc : c ∈ I) (h : a - b ∈ I ^ k) :
    W.formalAddEval a c - W.formalAddEval b c ∈ I ^ k := by
  have hI : IsAdic I := Fact.out
  rw [W.formalAddEval_def, W.formalAddEval_def]
  refine MvPowerSeries.eval₂_sub_eval₂_mem (by simpa using continuous_id)
    (hasEval_pair' (hI.isTopologicallyNilpotent_of_mem ha) (hI.isTopologicallyNilpotent_of_mem hc))
    (hasEval_pair' (hI.isTopologicallyNilpotent_of_mem hb) (hI.isTopologicallyNilpotent_of_mem hc))
    (hI.isClosed_pow k) ?_ _
  rintro (_ | _)
  · simpa using h
  · simp

/-- **Congruence of points is congruence of parameters**: `P - Q ∈ Ê(I ^ k)` exactly when the
parameters of `P` and `Q` differ by an element of `I ^ k`. -/
theorem coe_sub_coe_mem_iff {k : ℕ} (P Q : FormalGroupPoint W I) :
    (P : O) - (Q : O) ∈ I ^ k ↔ P - Q ∈ FormalGroupPoint.filtration W I k := by
  constructor
  · intro h
    have h1 := formalAddEval_sub_formalAddEval_mem (W := W) P.property Q.property
      (-Q).property h
    rw [FormalGroupPoint.mem_filtration, sub_eq_add_neg, FormalGroupPoint.coe_add]
    have h2 : W.formalAddEval (Q : O) ((-Q : FormalGroupPoint W I) : O) = 0 := by
      rw [← FormalGroupPoint.coe_add, add_neg_cancel, FormalGroupPoint.coe_zero]
    rwa [h2, sub_zero] at h1
  · intro h
    set D := P - Q with hD
    have hP : P = D + Q := by rw [hD, sub_add_cancel]
    have h1 := formalAddEval_sub_formalAddEval_mem (W := W) D.property (0 : FormalGroupPoint W I).property
      Q.property (k := k) (by simpa using h)
    rw [← FormalGroupPoint.coe_add, ← FormalGroupPoint.coe_add, zero_add, ← hP] at h1
    exact h1

/-- **The filtration of the formal group is separated** when the `I`-adic filtration of `O` is. -/
theorem eq_zero_of_forall_mem_filtration (hsep : ∀ x : O, (∀ k, x ∈ I ^ k) → x = 0)
    {P : FormalGroupPoint W I} (hP : ∀ k, P ∈ FormalGroupPoint.filtration W I k) : P = 0 :=
  FormalGroupPoint.ext (hsep _ fun k => hP k)

/-- **The filtration of the formal group is complete** when `O` is `I`-adically precomplete: a
series `∑ x k` with `x k ∈ Ê(I ^ (k + 1))` has a limit `s`, with
`s - ∑ i < k, x i ∈ Ê(I ^ (k + 1))`. -/
theorem exists_sub_sum_mem_filtration [IsPrecomplete I O] (x : ℕ → FormalGroupPoint W I)
    (hx : ∀ k, x k ∈ FormalGroupPoint.filtration W I (k + 1)) :
    ∃ s : FormalGroupPoint W I,
      ∀ k, s - ∑ i ∈ range k, x i ∈ FormalGroupPoint.filtration W I (k + 1) := by
  set S : ℕ → FormalGroupPoint W I := fun k => ∑ i ∈ range k, x i with hS
  have hmono : ∀ {m n : ℕ}, m ≤ n → S n - S m ∈ FormalGroupPoint.filtration W I (m + 1) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : S (n + 1) - S m = S n - S m + x n := by
        simp only [hS, sum_range_succ]
        abel
      rw [this]
      exact add_mem ih (FormalGroupPoint.filtration_antitone (by omega) (hx n))
  have hcoe : ∀ {m n : ℕ}, m ≤ n → ((S n : FormalGroupPoint W I) : O) - (S m : O) ∈ I ^ (m + 1) :=
    fun hmn => (coe_sub_coe_mem_iff _ _).2 (hmono hmn)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (M := O) (fun k => ((S k : FormalGroupPoint W I) : O))
    (fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have := Ideal.pow_le_pow_right (I := I) (Nat.le_succ m) (hcoe hmn)
      rw [← neg_sub]
      exact neg_mem this)
  have hL' : ∀ k, L - ((S k : FormalGroupPoint W I) : O) ∈ I ^ (k + 1) := by
    intro k
    have h1 := hL (k + 1)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
    have h2 := hcoe (Nat.le_succ k)
    have : L - ((S k : FormalGroupPoint W I) : O) =
        -(((S (k + 1) : FormalGroupPoint W I) : O) - L) +
          (((S (k + 1) : FormalGroupPoint W I) : O) - (S k : O)) := by ring
    rw [this]
    exact add_mem (neg_mem h1) h2
  have hLI : L ∈ I := by
    have h := hL' 0
    have h0 : ((S 0 : FormalGroupPoint W I) : O) = 0 := by simp [hS]
    rw [h0, sub_zero, zero_add, pow_one] at h
    exact h
  exact ⟨⟨L, hLI⟩, fun k => (coe_sub_coe_mem_iff _ _).1 (hL' k)⟩

/-- **The graded pieces of the formal group**: for `k ≥ 1`, the parameter modulo `I ^ (k + 1)` is
an additive map on `Ê(I ^ k)`, the group law being `t₁ + t₂` modulo `I ^ (2 k)`. -/
noncomputable def gradedHom {k : ℕ} (hk : k ≠ 0) :
    FormalGroupPoint.filtration W I k →+ O ⧸ I ^ (k + 1) where
  toFun P := Ideal.Quotient.mk _ ((P : FormalGroupPoint W I) : O)
  map_zero' := by simp
  map_add' P Q := by
    rw [← map_add, Ideal.Quotient.eq, AddSubgroup.coe_add, FormalGroupPoint.coe_add]
    have h := W.formalAddEval_sub_add_mem (Fact.out : IsAdic I) P.property Q.property
    exact Ideal.pow_le_pow_right (by omega) h

@[simp]
theorem gradedHom_apply {k : ℕ} (hk : k ≠ 0) (P : FormalGroupPoint.filtration W I k) :
    gradedHom hk P = Ideal.Quotient.mk _ ((P : FormalGroupPoint W I) : O) :=
  rfl

theorem gradedHom_eq_zero_iff {k : ℕ} (hk : k ≠ 0) (P : FormalGroupPoint.filtration W I k) :
    gradedHom hk P = 0 ↔ (P : FormalGroupPoint W I) ∈ FormalGroupPoint.filtration W I (k + 1) := by
  rw [gradedHom_apply, Ideal.Quotient.eq_zero_iff_mem, FormalGroupPoint.mem_filtration]

omit [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] [Fact (IsAdic I)] in
private theorem map_mem_pow {Φ : O →+* O} (hΦ : ∀ x ∈ I, Φ x ∈ I) {k : ℕ} {x : O}
    (hx : x ∈ I ^ k) : Φ x ∈ I ^ k := by
  have h1 : (I ^ k).map Φ ≤ I ^ k := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => hΦ x hx) k
  exact h1 (Ideal.mem_map_of_mem Φ hx)

/-- **Points of norm zero under a cyclic action.** Let `Φ` be a ring endomorphism of `O` with
`Φ^n = 1` and `Φ I ⊆ I`, and `φ` an additive endomorphism of `Ê(I)` acting by `Φ` on parameters.
Suppose that `O` is `I`-adically separated and precomplete, and that for every `k ≥ 1` an element
`x` of `I ^ k` whose trace `∑ i < n, Φ^i x` lies in `I ^ (k + 1)` is congruent modulo
`I ^ (k + 1)` to `Φ y - y` for some `y ∈ I ^ k`. Then every point `P` of `Ê(I)` with
`∑ i < n, φ^i P = 0` is `φ Q - Q` for some `Q`. -/
theorem exists_eq_sub_of_cyclicNorm_eq_zero [IsPrecomplete I O]
    (hsep : ∀ x : O, (∀ k, x ∈ I ^ k) → x = 0)
    (Φ : O →+* O) (hΦ : ∀ x ∈ I, Φ x ∈ I)
    (φ : FormalGroupPoint W I →+ FormalGroupPoint W I)
    (hφ : ∀ P, ((φ P : FormalGroupPoint W I) : O) = Φ (P : O))
    (n : ℕ) (hn : ∀ x, (Φ^[n]) x = x)
    (H90 : ∀ k, k ≠ 0 → ∀ x ∈ I ^ k, ∑ i ∈ range n, (Φ^[i]) x ∈ I ^ (k + 1) →
      ∃ y ∈ I ^ k, x - (Φ y - y) ∈ I ^ (k + 1))
    {P : FormalGroupPoint W I} (hP : cyclicNorm φ n P = 0) : ∃ Q, P = φ Q - Q := by
  have hiter : ∀ (i : ℕ) (P : FormalGroupPoint W I),
      (((φ^[i]) P : FormalGroupPoint W I) : O) = (Φ^[i]) (P : O) := by
    intro i
    induction i with
    | zero => intro P; rfl
    | succ i ih => intro P; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hφ, ih]
  have hstab : ∀ k, ∀ x ∈ FormalGroupPoint.filtration W I k,
      φ x ∈ FormalGroupPoint.filtration W I k := by
    intro k x hx
    rw [FormalGroupPoint.mem_filtration, hφ]
    exact map_mem_pow hΦ hx
  have hstabi : ∀ (i k : ℕ), ∀ x ∈ FormalGroupPoint.filtration W I k,
      (φ^[i]) x ∈ FormalGroupPoint.filtration W I k := by
    intro i
    induction i with
    | zero => intro k x hx; exact hx
    | succ i ih => intro k x hx; rw [Function.iterate_succ_apply']; exact hstab k _ (ih k x hx)
  refine exists_eq_sub_of_filtration φ n
    (fun x => FormalGroupPoint.ext (by rw [hiter, hn]))
    (fun k => FormalGroupPoint.filtration W I (k + 1)) (fun k => hstab (k + 1))
    (fun x hx => eq_zero_of_forall_mem_filtration hsep fun k => by
      rcases k with _ | k
      · simp
      · exact hx k)
    (fun x hx => exists_sub_sum_mem_filtration x hx) ?_ (by simp) hP
  intro k m hm hNm
  have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
  -- the trace of the parameter lies in `I ^ (k + 2)`
  have htr : ∑ i ∈ range n, (Φ^[i]) (m : O) ∈ I ^ (k + 1 + 1) := by
    have h0 : (∑ i ∈ range n, (⟨(φ^[i]) m, hstabi i _ m hm⟩ :
        FormalGroupPoint.filtration W I (k + 1))) = 0 := by
      apply Subtype.ext
      change (FormalGroupPoint.filtration W I (k + 1)).subtype _ = 0
      rw [map_sum]
      exact hNm
    have h1 := congrArg (gradedHom hk) h0
    rw [map_sum, map_zero] at h1
    simp only [gradedHom_apply, hiter] at h1
    rwa [← map_sum, Ideal.Quotient.eq_zero_iff_mem] at h1
  obtain ⟨y, hy, hxy⟩ := H90 (k + 1) hk (m : O) hm htr
  have hyI : y ∈ I := Ideal.pow_le_self hk hy
  let Y : FormalGroupPoint W I := ⟨y, hyI⟩
  have hY : Y ∈ FormalGroupPoint.filtration W I (k + 1) := hy
  refine ⟨Y, hY, ?_⟩
  have h2 : gradedHom hk (⟨m, hm⟩ - (⟨φ Y, hstab _ _ hY⟩ - ⟨Y, hY⟩)) = 0 := by
    rw [map_sub, map_sub]
    simp only [gradedHom_apply, hφ]
    rw [← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hxy
  exact (gradedHom_eq_zero_iff hk _).1 h2

end TauTrack.Unramified
