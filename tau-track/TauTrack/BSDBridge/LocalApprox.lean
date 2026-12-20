/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Depth
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.RealPlace
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.FieldTheory.SquareClassGroup.Real
public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import all Mathlib.Algebra.Group.Equiv.Defs
import all Mathlib.Order.Defs.Unbundled
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# Local algebraic approximation for elliptic curves over completions of number fields

This file proves the local density/approximation inputs needed to identify the two definitions
of the Tate–Shafarevich group of an elliptic curve `E` over a number field `K`:
`H¹(G_K, E(K̄)) → H¹(G_{K_v}, E(K̄))` versus `H¹(G_K, E(K̄)) → H¹(G_{K_v}, E(K_v̄))`
(Milne, *Arithmetic Duality Theorems*, Remark I.3.10).

Specifically, for a completion `L` of `K` at a place `v`, we prove that every point `T ∈ E(L)`
differs by an `n`-multiple in `E(L)` from a point `T₀ ∈ E(L)` whose coordinates are algebraic over
`K` (and hence lies in the image of `E(K̄) ↪ E(L̄)`):

* **Archimedean real places** (`exists_approx_two_real`): for `n = 2` (which kills `H¹(G_ℝ, -)`),
  every point `T ∈ E(ℝ)` lies either in `2 E(ℝ)` or in `P_e + 2 E(ℝ)`, where `P_e = (e, 0)` is
  the 2-torsion point at the smallest real root `e` of the cubic of a `char ≠ 2` normal form of
  `E` (and `e` is algebraic over `K`). This uses Tau Ceti's explicit real `2`-descent
  (`WeierstrassCurve.Affine.eq_one_iff_forall_evalM_eq_one_real`, `evalM_μ₀_eq_one_real`, and
  `ker_μ_eq`).
* **Nonarchimedean places** (`exists_approx_nsmul_adicCompletion`): for every `n ≠ 0`, after
  clearing denominators over `K` to make `E` integral over `O_v`, deep levels `E_M(K_v)` of the
  formal group lie in `n E(K_v)` (`WeierstrassCurve.map_nsmul_formalPointFiltration`). Approximating
  the `x`-coordinate by `x₀ ∈ K` and lifting the `y`-coordinate via Hensel's lemma on
  `Z² + Z - a = 0` (which is smooth even in residue characteristic `2`) produces an algebraic point
  `T₀ ∈ E(K_v)` with `T - T₀ ∈ E_M(K_v) ⊆ n E(K_v)`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.BSDBridge

open Polynomial IsDedekindDomain IsLocalRing NumberField WithZero
open scoped NumberField

/-! ### Points algebraic over the base field -/

/-- A point of a Weierstrass curve `V` over an extension `L / K` is algebraic over `K` if it is
`0` or both of its affine coordinates are algebraic over `K`. -/
def IsAlgebraicPoint (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    {V : WeierstrassCurve L} : V.toAffine.Point → Prop
  | 0 => True
  | .some x y _ => IsAlgebraic K x ∧ IsAlgebraic K y

@[simp]
theorem isAlgebraicPoint_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V : WeierstrassCurve L} :
    IsAlgebraicPoint K (0 : V.toAffine.Point) := trivial

@[simp]
theorem isAlgebraicPoint_some {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V : WeierstrassCurve L} {x y : L} {h : V.toAffine.Nonsingular x y} :
    IsAlgebraicPoint K (.some x y h) ↔ IsAlgebraic K x ∧ IsAlgebraic K y := Iff.rfl

theorem isAlgebraicPoint_cast {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    {V₁ V₂ : WeierstrassCurve L} (hV : V₁ = V₂) (P : V₁.toAffine.Point) :
    IsAlgebraicPoint K (AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point) hV P) ↔
      IsAlgebraicPoint K P := by
  subst hV; rfl

/-- Every element of `AlgebraicClosure L` that is algebraic over `K` lies in the image of any
`K`-algebra embedding `AlgebraicClosure K →ₐ[K] AlgebraicClosure L`. -/
theorem mem_range_algebraicClosure_of_isAlgebraic {K L : Type*} [Field K] [Field L]
    [Algebra K L] (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    {α : AlgebraicClosure L} (hα : IsAlgebraic K α) :
    α ∈ Set.range ι := by
  have hint : IsIntegral K α := isAlgebraic_iff_isIntegral.mp hα
  set p : K[X] := minpoly K α
  have hp_mon : p.Monic := minpoly.monic hint
  have hsplit : (p.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
  have hfac : p.map (algebraMap K (AlgebraicClosure K)) =
      ((p.map (algebraMap K (AlgebraicClosure K))).roots.map fun r ↦ X - C r).prod := by
    have h := hsplit.eq_prod_roots
    rw [(hp_mon.map _).leadingCoeff, map_one, one_mul] at h
    exact h
  have hmap : p.map (algebraMap K (AlgebraicClosure L)) =
      ((p.map (algebraMap K (AlgebraicClosure K))).roots.map fun r ↦ X - C (ι r)).prod := by
    have hcomp : algebraMap K (AlgebraicClosure L) =
        ι.toRingHom.comp (algebraMap K (AlgebraicClosure K)) := by
      ext x; exact (ι.commutes x).symm
    conv_lhs => rw [hcomp, ← Polynomial.map_map, hfac]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ ↦ by
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
  have heval : (p.map (algebraMap K (AlgebraicClosure L))).eval α = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  rw [hmap, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at heval
  rw [Multiset.mem_map] at heval
  obtain ⟨q, hq, hq0⟩ := heval
  rw [Multiset.mem_map] at hq
  obtain ⟨r, _, rfl⟩ := hq
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
  exact ⟨r, hq0.symm⟩

/-- If `x` is algebraic over `K` and `(x, y)` lies on `W⁄L`, then `y` is algebraic over `K`. -/
theorem isAlgebraic_y_of_equation {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) {x y : L} (hx : IsAlgebraic K x)
    (heq : (W.baseChange L).toAffine.Equation x y) :
    IsAlgebraic K y := by
  have hx_int : IsIntegral K x := isAlgebraic_iff_isIntegral.mp hx
  let S : IntermediateField K L := IntermediateField.adjoin K {x}
  have : FiniteDimensional K S := IntermediateField.adjoin.finiteDimensional hx_int
  have : Algebra.IsIntegral K S := Algebra.IsIntegral.of_finite K S
  have hxS : x ∈ S := IntermediateField.subset_adjoin K {x} (Set.mem_singleton x)
  let c₁ : S := ⟨algebraMap K L W.a₁ * x + algebraMap K L W.a₃,
    S.add_mem (S.mul_mem (S.algebraMap_mem W.a₁) hxS) (S.algebraMap_mem W.a₃)⟩
  let c₀ : S := ⟨x * x * x + algebraMap K L W.a₂ * (x * x) + algebraMap K L W.a₄ * x +
      algebraMap K L W.a₆,
    S.add_mem (S.add_mem (S.add_mem (S.mul_mem (S.mul_mem hxS hxS) hxS)
      (S.mul_mem (S.algebraMap_mem W.a₂) (S.mul_mem hxS hxS)))
      (S.mul_mem (S.algebraMap_mem W.a₄) hxS)) (S.algebraMap_mem W.a₆)⟩
  let q : S[X] := X ^ 2 + C c₁ * X - C c₀
  have hq_mon : q.Monic := by
    have hdeg1 : (C c₁ * X - C c₀ : S[X]).degree < (X ^ 2 : S[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le c₁) (by decide)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hq_eq : q = X ^ 2 + (C c₁ * X - C c₀) := by simp [q, add_sub_assoc]
    rw [hq_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
  have hq_root : Polynomial.eval₂ (algebraMap S L) y q = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    have heq' : y ^ 2 + algebraMap K L W.a₁ * x * y + algebraMap K L W.a₃ * y =
        x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x + algebraMap K L W.a₆ := by
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map] using heq
    simp only [q, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, IntermediateField.algebraMap_apply]
    change y ^ 2 + (algebraMap K L W.a₁ * x + algebraMap K L W.a₃) * y -
      (x * x * x + algebraMap K L W.a₂ * (x * x) + algebraMap K L W.a₄ * x + algebraMap K L W.a₆) = 0
    linear_combination heq'
  have hy_S : IsIntegral S y := ⟨q, hq_mon, hq_root⟩
  exact isAlgebraic_iff_isIntegral.mpr (isIntegral_trans (R := K) (A := S) _ hy_S)

/-- A point `(x, y)` on `W⁄L` with `2y + a₁x + a₃ = 0` over a field of characteristic `0` has
`x` and `y` algebraic over `K`. -/
theorem isAlgebraic_of_two_mul_y_add_eq_zero {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] (W : WeierstrassCurve K) {x y : L}
    (heq : (W.baseChange L).toAffine.Equation x y)
    (hd : 2 * y + algebraMap K L W.a₁ * x + algebraMap K L W.a₃ = 0) :
    IsAlgebraic K x ∧ IsAlgebraic K y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hx : IsAlgebraic K x := by
    let p : K[X] := X ^ 3 + C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
      C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)
    have hp_mon : p.Monic := by
      have h1 : (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 + C (W.a₄ + W.a₁ * W.a₃ / 2) * X +
          C (W.a₆ + W.a₃ ^ 2 / 4) : K[X]).degree < (X ^ 3 : K[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 _) (by decide)
          · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      have hp_eq : p = X ^ 3 + (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
          C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)) := by
        simp [p, add_assoc]
      rw [hp_eq]
      exact (Polynomial.monic_X_pow 3).add_of_left h1
    have hp_root : Polynomial.eval₂ (algebraMap K L) x p = 0 := by
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      have heq' : y ^ 2 + algebraMap K L W.a₁ * x * y + algebraMap K L W.a₃ * y =
          x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x + algebraMap K L W.a₆ := by
        simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map] using heq
      have h4 : (4 : L) ≠ 0 := by norm_num
      have h2 : (2 : L) ≠ 0 := by norm_num
      simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X, map_add, map_div₀, map_pow, map_mul, map_ofNat]
      have hsq : 4 * (x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x +
            algebraMap K L W.a₆) +
          (algebraMap K L W.a₁ * x + algebraMap K L W.a₃) ^ 2 = 0 := by
        linear_combination -4 * heq' + (2 * y + algebraMap K L W.a₁ * x + algebraMap K L W.a₃) * hd
      apply mul_left_cancel₀ h4
      rw [mul_zero]
      calc 4 * (x ^ 3 + (algebraMap K L W.a₂ + algebraMap K L W.a₁ ^ 2 / 4) * x ^ 2 +
              (algebraMap K L W.a₄ + algebraMap K L W.a₁ * algebraMap K L W.a₃ / 2) * x +
              (algebraMap K L W.a₆ + algebraMap K L W.a₃ ^ 2 / 4))
          = 4 * (x ^ 3 + algebraMap K L W.a₂ * x ^ 2 + algebraMap K L W.a₄ * x +
              algebraMap K L W.a₆) +
            (algebraMap K L W.a₁ * x + algebraMap K L W.a₃) ^ 2 := by field_simp [h4, h2]; ring
        _ = 0 := hsq
    exact isAlgebraic_iff_isIntegral.mpr ⟨p, hp_mon, hp_root⟩
  exact ⟨hx, isAlgebraic_y_of_equation W hx heq⟩

/-- A `K`-rational variable change preserves `IsAlgebraicPoint K`. -/
theorem isAlgebraicPoint_addEquivVariableChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] (W : WeierstrassCurve K) (vc : WeierstrassCurve.VariableChange K)
    (P : ((vc • W).baseChange L).toAffine.Point) (hP : IsAlgebraicPoint K P) :
    IsAlgebraicPoint K
      (((AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
        (WeierstrassCurve.baseChange_smul_baseChange L vc W).symm).trans
        (WeierstrassCurve.Affine.Point.addEquivVariableChange (W.baseChange L)
          (vc.baseChange L))) P) := by
  set Q : (vc.baseChange L • W.baseChange L).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
      (WeierstrassCurve.baseChange_smul_baseChange L vc W).symm P
  have hQ : IsAlgebraicPoint K Q :=
    (isAlgebraicPoint_cast (WeierstrassCurve.baseChange_smul_baseChange L vc W).symm P).mpr hP
  change IsAlgebraicPoint K (WeierstrassCurve.Affine.Point.equivVariableChange (W.baseChange L)
    (vc.baseChange L) Q)
  rcases Q with _ | ⟨x, y, h⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def,
      WeierstrassCurve.Affine.Point.equivVariableChange_zero]
    exact isAlgebraicPoint_zero
  · rw [isAlgebraicPoint_some] at hQ
    obtain ⟨hx, hy⟩ := hQ
    have hxI : IsIntegral K x := isAlgebraic_iff_isIntegral.mp hx
    have hyI : IsIntegral K y := isAlgebraic_iff_isIntegral.mp hy
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_some, isAlgebraicPoint_some]
    refine ⟨isAlgebraic_iff_isIntegral.mpr ?_, isAlgebraic_iff_isIntegral.mpr ?_⟩
    · exact ((isIntegral_algebraMap (x := (vc.u : K)).pow 2).mul hxI).add
        (isIntegral_algebraMap (x := vc.r))
    · exact ((((isIntegral_algebraMap (x := (vc.u : K)).pow 3).mul hyI).add
        (((isIntegral_algebraMap (x := (vc.u : K)).pow 2).mul
          (isIntegral_algebraMap (x := vc.s))).mul hxI)).add
        (isIntegral_algebraMap (x := vc.t)))

/-! ### Archimedean real approximation (`n = 2`) -/

/-- Every monic cubic polynomial `X³ + a₂ X² + a₄ X + a₆` over `ℝ` has a smallest real root. -/
private theorem exists_least_real_root_cubic (a₂ a₄ a₆ : ℝ) :
    let f : ℝ[X] := X ^ 3 + C a₂ * X ^ 2 + C a₄ * X + C a₆
    ∃ e : ℝ, f.eval e = 0 ∧ ∀ x : ℝ, f.eval x = 0 → e ≤ x := by
  intro f
  have hf_mon : f.Monic := by
    have hdeg1 : (C a₂ * X ^ 2 + C a₄ * X + C a₆ : ℝ[X]).degree < (X ^ 3 : ℝ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 _) (by decide)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hf_eq : f = X ^ 3 + (C a₂ * X ^ 2 + C a₄ * X + C a₆) := by simp [f, add_assoc]
    rw [hf_eq]
    exact (Polynomial.monic_X_pow 3).add_of_left hdeg1
  set M : ℝ := |a₂| + |a₄| + |a₆| + 2
  have hM_ge2 : 2 ≤ M := by
    have h1 := abs_nonneg a₂; have h2 := abs_nonneg a₄; have h3 := abs_nonneg a₆
    linarith
  have hM_pos : 0 < M := by linarith
  have hle : -M ≤ M := by linarith
  have hf_neg : f.eval (-M) ≤ 0 := by
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have h1 : a₂ * (-M) ^ 2 ≤ |a₂| * M ^ 2 := by
      have : (-M) ^ 2 = M ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_abs_self a₂) (sq_nonneg M)
    have h2 : a₄ * (-M) ≤ |a₄| * M := by
      have : a₄ * (-M) = (-a₄) * M := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (neg_le_abs a₄) hM_pos.le
    have h3 : a₆ ≤ |a₆| := le_abs_self a₆
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have hM1 : M ≤ M ^ 2 := by nlinarith
    have h4 : |a₂| * M ^ 2 + |a₄| * M + |a₆| ≤ (|a₂| + |a₄| + |a₆|) * M ^ 2 := by
      nlinarith [abs_nonneg a₄, abs_nonneg a₆]
    nlinarith [abs_nonneg a₂, abs_nonneg a₄, abs_nonneg a₆]
  have hf_pos : 0 ≤ f.eval M := by
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have h1 : -(|a₂| * M ^ 2) ≤ a₂ * M ^ 2 := by
      have : -(|a₂| * M ^ 2) = (-|a₂|) * M ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (neg_abs_le a₂) (sq_nonneg M)
    have h2 : -(|a₄| * M) ≤ a₄ * M := by
      have : -(|a₄| * M) = (-|a₄|) * M := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (neg_abs_le a₄) hM_pos.le
    have h3 : -|a₆| ≤ a₆ := neg_abs_le a₆
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have hM1 : M ≤ M ^ 2 := by nlinarith
    have h4 : |a₂| * M ^ 2 + |a₄| * M + |a₆| ≤ (|a₂| + |a₄| + |a₆|) * M ^ 2 := by
      nlinarith [abs_nonneg a₄, abs_nonneg a₆]
    nlinarith [abs_nonneg a₂, abs_nonneg a₄, abs_nonneg a₆]
  have hcont : ContinuousOn (fun x : ℝ ↦ f.eval x) (Set.Icc (-M) M) := f.continuous.continuousOn
  obtain ⟨r₀, _, hr₀⟩ := intermediate_value_Icc hle hcont ⟨hf_neg, hf_pos⟩
  have hne : f.roots.toFinset.Nonempty :=
    ⟨r₀, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_mon.ne_zero).mpr hr₀)⟩
  refine ⟨f.roots.toFinset.min' hne, ?_, ?_⟩
  · exact (Polynomial.mem_roots hf_mon.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.min'_mem _ hne))
  · intro x hx
    exact Finset.min'_le _ _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_mon.ne_zero).mpr hx))

/-- Over `ℝ`, for an elliptic curve in `char ≠ 2` normal form with smallest real cubic root `e`,
every point `T ∈ W(ℝ)` lies either in `2 W(ℝ)` or in `(e, 0) + 2 W(ℝ)`. -/
private theorem exists_eq_two_smul_or_sub_root_real (W : WeierstrassCurve.Affine ℝ)
    [W.IsElliptic] [W.IsCharNeTwoNF] {e : ℝ} (he : W.f.eval e = 0)
    (hmin : ∀ x : ℝ, W.f.eval x = 0 → e ≤ x) (T : W.Point) :
    (∃ R : W.Point, T = 2 • R) ∨
      (∃ R : W.Point, T - .some e 0 (W.nonsingular_of_eval_f_eq_zero he) = 2 • R) := by
  classical
  let m : W.M := W.μ (Multiplicative.ofAdd T)
  by_cases hm : m = 1
  · left
    have hmem : Multiplicative.ofAdd T ∈ W.μ.ker := hm
    rw [W.ker_μ_eq] at hmem
    obtain ⟨R, hR⟩ := hmem
    exact ⟨R, hR.symm⟩
  · right
    let P_e : W.Point := .some e 0 (W.nonsingular_of_eval_f_eq_zero he)
    have hprod_one : m * W.μ (Multiplicative.ofAdd P_e) = 1 := by
      rw [W.eq_one_iff_forall_evalM_eq_one_real]
      intro t ht
      rw [map_mul]
      by_cases hte : t = e
      · subst hte
        have h1 : W.evalM ht m = 1 := by
          dsimp only [m]
          rw [WeierstrassCurve.Affine.μ_apply]
          exact W.evalM_μ₀_eq_one_real he hmin T
        have h2 : W.evalM ht (W.μ (Multiplicative.ofAdd P_e)) = 1 := by
          rw [WeierstrassCurve.Affine.μ_apply]
          exact W.evalM_μ₀_eq_one_real he hmin P_e
        rw [h1, h2]
        exact mul_one (1 : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range)
      · have hnotall : ¬ ∀ (s : ℝ) (hs : W.f.eval s = 0), W.evalM hs m = 1 := fun hall ↦
          hm ((W.eq_one_iff_forall_evalM_eq_one_real m).mpr hall)
        push Not at hnotall
        obtain ⟨t₀, ht₀, hmt₀⟩ := hnotall
        have hm_e : W.evalM he m = 1 := by
          dsimp only [m]
          rw [WeierstrassCurve.Affine.μ_apply]
          exact W.evalM_μ₀_eq_one_real he hmin T
        have hm_norm : W.normM m = 1 := by
          dsimp only [m]
          rw [WeierstrassCurve.Affine.μ_apply]
          exact WeierstrassCurve.Affine.normM_μ₀_eq_one T
        have hm_neg : ∀ u : W.Aˣ, (u : W.M) = m → W.evalA ht (u : W.A) < 0 := by
          intro u hu
          obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (u : W.A)
          have hev : ∀ (s : ℝ) (hs : W.f.eval s = 0), W.evalA hs (u : W.A) = p.eval s :=
            fun s hs ↦ by simp [← hp]
          have hpe : 0 < p.eval e :=
            hev e he ▸ (W.evalM_mk_eq_one_iff_real he u).mp (hu ▸ hm_e)
          have hpt₀ : p.eval t₀ < 0 := by
            refine lt_of_le_of_ne (not_lt.mp fun h ↦ hmt₀ ?_) fun h ↦ ?_
            · exact hu ▸ (W.evalM_mk_eq_one_iff_real ht₀ u).mpr (hev t₀ ht₀ ▸ h)
            · exact (u.isUnit.map (W.evalA ht₀)).ne_zero (hev t₀ ht₀ ▸ h)
          have hnorm : 0 < Algebra.norm ℝ (AdjoinRoot.mk W.f p) := by
            rw [← hu, WeierstrassCurve.Affine.normM_mk,
              TauCeti.powMonoidHom_two_range_mk_eq_one_iff_pos_real] at hm_norm
            simpa [hp] using hm_norm
          have ht₀e : t₀ ≠ e := by rintro rfl; exact hpt₀.not_gt hpe
          have hfac := W.fCofactor_eq_mul_of_isRoot (W.isRoot_fCofactor_of_ne he ht₀ ht₀e)
          set t₁ := -(e + W.a₂) - t₀
          have hnorm_prod : Algebra.norm ℝ (AdjoinRoot.mk W.f p) =
              p.eval e * (p.eval t₀ * p.eval t₁) := by
            rw [AdjoinRoot.norm_mk_eq_prod_eval (r := ![e, t₀, t₁]), Fin.prod_univ_three]
            · simp [mul_assoc]
            · rw [W.f_eq_mul_of_eval_eq_zero he, hfac, Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons]
              ring
          have hpt₁ : p.eval t₁ < 0 := by
            rw [hnorm_prod] at hnorm
            nlinarith [mul_pos_iff.mp hnorm, pos_of_mul_pos_right hnorm hpe.le]
          have hroot := W.isRoot_fCofactor_of_ne he ht hte
          rw [hfac, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
            mul_eq_zero, sub_eq_zero, sub_eq_zero] at hroot
          rw [hev t ht]
          rcases hroot with rfl | rfl
          exacts [hpt₀, hpt₁]
        obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective m
        have hu_neg : W.evalA ht (u : W.A) < 0 := hm_neg u hu
        have hpe_val : W.evalM ht (W.μ (Multiplicative.ofAdd P_e)) =
            (Units.mk0 (e - t) (sub_ne_zero.mpr (Ne.symm hte)) :
              ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) := by
          rw [WeierstrassCurve.Affine.μ_apply, WeierstrassCurve.Affine.μ₀_some]
          exact W.evalM_μX_of_ne ht (Ne.symm hte)
        rw [← hu, WeierstrassCurve.Affine.evalM_mk, hpe_val, ← QuotientGroup.mk_mul,
          TauCeti.powMonoidHom_two_range_mk_eq_one_iff_pos_real]
        simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0]
        exact mul_pos_of_neg_of_neg hu_neg (sub_neg.mpr (lt_of_le_of_ne (hmin t ht) (Ne.symm hte)))
    have hker : Multiplicative.ofAdd (T - P_e) ∈ W.μ.ker := by
      rw [MonoidHom.mem_ker, sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv,
        WeierstrassCurve.Affine.M.inv_eq_self]
      exact hprod_one
    rw [W.ker_μ_eq] at hker
    obtain ⟨R, hR⟩ := hker
    exact ⟨R, hR.symm⟩

/-- **Real local approximation**: for any elliptic curve `W` over a field `K` of characteristic `0`
and an embedding `K →+* ℝ`, every point `T ∈ (W⁄ℝ)(ℝ)` differs by `2 • R` from a point `T₀` whose
coordinates are algebraic over `K`. -/
theorem exists_approx_two_real {K : Type*} [Field K] [CharZero K] [Algebra K ℝ]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : (W.baseChange ℝ).toAffine.Point) :
    ∃ T₀ : (W.baseChange ℝ).toAffine.Point,
      IsAlgebraicPoint K T₀ ∧ ∃ R : (W.baseChange ℝ).toAffine.Point, T - T₀ = 2 • R := by
  classical
  let vc : WeierstrassCurve.VariableChange K := W.toCharNeTwoNF
  let W' : WeierstrassCurve K := vc • W
  have hW'_nf : W'.IsCharNeTwoNF := W.toCharNeTwoNF_spec
  have hW'_ell : W'.IsElliptic := inferInstance
  let W'_R : WeierstrassCurve ℝ := W'.baseChange ℝ
  have hW'_R_nf : W'_R.toAffine.IsCharNeTwoNF :=
    ⟨by simp [W'_R, WeierstrassCurve.baseChange, WeierstrassCurve.map],
     by simp [W'_R, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
  have hW'_R_ell : W'_R.toAffine.IsElliptic := inferInstance
  let eC : (W'.baseChange ℝ).toAffine.Point ≃+ (W.baseChange ℝ).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve ℝ ↦ V.toAffine.Point)
      (WeierstrassCurve.baseChange_smul_baseChange ℝ vc W).symm).trans
      (WeierstrassCurve.Affine.Point.addEquivVariableChange (W.baseChange ℝ) (vc.baseChange ℝ))
  let T' : W'_R.toAffine.Point := eC.symm T
  obtain ⟨e, he, hmin⟩ := exists_least_real_root_cubic W'_R.a₂ W'_R.a₄ W'_R.a₆
  have he' : W'_R.toAffine.f.eval e = 0 := he
  have hmin' : ∀ x : ℝ, W'_R.toAffine.f.eval x = 0 → e ≤ x := hmin
  have he_alg : IsAlgebraic K e := by
    have hfK_mon : W'.toAffine.f.Monic := by
      have hdeg1 : (C W'.a₂ * X ^ 2 + C W'.a₄ * X + C W'.a₆ : K[X]).degree <
          (X ^ 3 : K[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 _) (by decide)
          · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      have hf_eq : W'.toAffine.f = X ^ 3 + (C W'.a₂ * X ^ 2 + C W'.a₄ * X + C W'.a₆) := by
        simp [WeierstrassCurve.Affine.f, add_assoc]
      rw [hf_eq]
      exact (Polynomial.monic_X_pow 3).add_of_left hdeg1
    have hroot : Polynomial.eval₂ (algebraMap K ℝ) e W'.toAffine.f = 0 := by
      simpa [W'_R, WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.Affine.f,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X] using he'
    exact isAlgebraic_iff_isIntegral.mpr ⟨W'.toAffine.f, hfK_mon, hroot⟩
  rcases exists_eq_two_smul_or_sub_root_real W'_R.toAffine he' hmin' T' with
      ⟨R', hR'⟩ | ⟨R', hR'⟩
  · refine ⟨0, isAlgebraicPoint_zero, eC R', ?_⟩
    rw [sub_zero, ← map_nsmul, ← hR']
    exact (eC.apply_symm_apply T).symm
  · let P_e : W'_R.toAffine.Point :=
      .some e 0 (W'_R.toAffine.nonsingular_of_eval_f_eq_zero he')
    have hPe_alg : IsAlgebraicPoint K P_e := ⟨he_alg, isAlgebraic_zero⟩
    refine ⟨eC P_e, isAlgebraicPoint_addEquivVariableChange W vc P_e hPe_alg, eC R', ?_⟩
    rw [← map_nsmul, ← hR', map_sub, eC.apply_symm_apply]

/-! ### Nonarchimedean local approximation (arbitrary `n ≠ 0`) -/

/-- Scaling a Weierstrass curve over a number field `K` by a nonzero `K`-rational variable change
makes it integral over `𝓞 K`. -/
private theorem exists_variableChange_isIntegral_ringOfIntegers {K : Type*} [Field K]
    [NumberField K] (W : WeierstrassCurve K) :
    ∃ vc : WeierstrassCurve.VariableChange K, (vc • W).IsIntegral (𝓞 K) := by
  classical
  obtain ⟨⟨r₁, hr₁⟩, h₁⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (𝓞 K)) ({W.a₁, W.a₂, W.a₃, W.a₄, W.a₆} : Finset K)
  have hr₁_ne : (algebraMap (𝓞 K) K r₁ : K) ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hr₁ ((FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).mp h)
  let u : Kˣ := (Units.mk0 (algebraMap (𝓞 K) K r₁) hr₁_ne)⁻¹
  let vc : WeierstrassCurve.VariableChange K := ⟨u, 0, 0, 0⟩
  have hmem : ∀ a ∈ ({W.a₁, W.a₂, W.a₃, W.a₄, W.a₆} : Finset K),
      ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K r₁ * a := by
    intro a ha
    obtain ⟨b, hb⟩ := h₁ a ha
    exact ⟨b, by simpa [Algebra.smul_def] using hb⟩
  obtain ⟨b₁, hb₁⟩ := hmem W.a₁ (by simp)
  obtain ⟨b₂, hb₂⟩ := hmem W.a₂ (by simp)
  obtain ⟨b₃, hb₃⟩ := hmem W.a₃ (by simp)
  obtain ⟨b₄, hb₄⟩ := hmem W.a₄ (by simp)
  obtain ⟨b₆, hb₆⟩ := hmem W.a₆ (by simp)
  refine ⟨vc, ⟨⟨b₁, r₁ * b₂, r₁ ^ 2 * b₃, r₁ ^ 3 * b₄, r₁ ^ 5 * b₆⟩, ?_⟩⟩
  ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, vc, u, inv_inv, Units.val_mk0, map_mul, map_pow,
    hb₁, hb₂, hb₃, hb₄, hb₆] <;> ring

/-- Generic Hensel lift for `z² + z = a` over any Henselian local ring. -/
private theorem exists_sq_add_self_eq_henselian {O : Type*} [CommRing O] [HenselianLocalRing O]
    {a : O} (ha : a ∈ maximalIdeal O) :
    ∃ z : O, z ^ 2 + z = a ∧ IsUnit (z + 1) := by
  let f : O[X] := X ^ 2 + X - C a
  have hf_mon : f.Monic := by
    have hdeg : (X - C a : O[X]).degree < (X ^ 2 : O[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · simp
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hf_eq : f = X ^ 2 + (X - C a) := by simp [f, add_sub_assoc]
    rw [hf_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg
  have hf_eval : f.eval 0 ∈ maximalIdeal O := by
    simpa [f] using neg_mem ha
  have hf_deriv : IsUnit (f.derivative.eval 0) := by
    have hder : f.derivative.eval 0 = 1 := by
      simp [f, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_pow]
    rw [hder]
    exact isUnit_one
  obtain ⟨z, hz_root, hz_mem⟩ := HenselianLocalRing.is_henselian f hf_mon 0 hf_eval hf_deriv
  rw [sub_zero] at hz_mem
  have hz_eq : z ^ 2 + z = a := by
    have h0 : z ^ 2 + z - a = 0 := by simpa [f, Polynomial.IsRoot] using hz_root
    exact sub_eq_zero.mp h0
  have hz_unit : IsUnit (z + 1) := by
    by_contra hnu
    have hmem : z + 1 ∈ maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h1 : (1 : O) ∈ maximalIdeal O := by
      simpa using Ideal.sub_mem _ hmem hz_mem
    exact (maximalIdeal O).ne_top_iff_one.mp (Ideal.IsMaximal.ne_top inferInstance) h1
  exact ⟨z, hz_eq, hz_unit⟩

/-- Generic Hensel square-root lift `s² = 1 + u` over any valued field of characteristic `0` whose
valuation subring is Henselian (works uniformly in every residue characteristic, including `2`). -/
private theorem exists_sq_eq_one_add_valued {F : Type*} [Field F] [CharZero F]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued F Γ₀]
    [HenselianLocalRing (Valued.v : Valuation F Γ₀).valuationSubring]
    {u : F} (hu : Valued.v u < Valued.v (4 : F)) :
    ∃ z : F, (1 + 2 * z) ^ 2 = 1 + u ∧ Valued.v z = Valued.v (u / 4) := by
  set O := (Valued.v : Valuation F Γ₀).valuationSubring
  have h4_ne : (4 : F) ≠ 0 := by norm_num
  have h4_pos : (0 : Γ₀) < Valued.v (4 : F) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr h4_ne)
  have ha_lt : Valued.v (u / 4 : F) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ h4_pos).mpr hu
  let a : O := ⟨u / 4, ha_lt.le⟩
  have ha_mem : a ∈ maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ((Valuation.integer.integers
      (Valued.v : Valuation F Γ₀)).isUnit_iff_valuation_eq_one).not.mpr ha_lt.ne
  obtain ⟨zO, hz_eq, hz_unit⟩ := exists_sq_add_self_eq_henselian ha_mem
  have hv_z1 : Valued.v ((zO + 1 : O) : F) = 1 :=
    (Valuation.integer.integers
      (Valued.v : Valuation F Γ₀)).isUnit_iff_valuation_eq_one.mp hz_unit
  refine ⟨(zO : F), ?_, ?_⟩
  · have hzF : (zO : F) ^ 2 + (zO : F) = u / 4 := by
      have h := congrArg (fun x : O ↦ (x : F)) hz_eq
      simpa [a] using h
    calc (1 + 2 * (zO : F)) ^ 2 = 1 + 4 * ((zO : F) ^ 2 + (zO : F)) := by ring
      _ = 1 + 4 * (u / 4) := by rw [hzF]
      _ = 1 + u := by field_simp [h4_ne]
  · have hmul : (zO : F) * ((zO + 1 : O) : F) = u / 4 := by
      have h := congrArg (fun x : O ↦ (x : F)) hz_eq
      simpa [a, sq, mul_add] using h
    have hv := congrArg (Valued.v : F → Γ₀) hmul
    rwa [map_mul, hv_z1, mul_one] at hv

/-- Density of `K` in `v.adicCompletion K`: every neighborhood of `x` contains an image of `K`. -/
private theorem exists_algebraMap_mem_nhds_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K} {s : Set (v.adicCompletion K)}
    (hs : s ∈ nhds x) :
    ∃ x₀ : K, algebraMap K (v.adicCompletion K) x₀ ∈ s := by
  obtain ⟨x₀, hx₀⟩ :=
    (v.denseRange_algebraMap (K := K)).exists_mem_open isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.mpr hs⟩
  exact ⟨x₀, interior_subset hx₀⟩

/-- For any positive threshold `γ : WithZero (Multiplicative ℤ)` in `v.adicCompletion K`, the open
ball `{z | Valued.v z < γ}` is a neighborhood of `0`. -/
private theorem valued_ball_mem_nhds_zero {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {γ : WithZero (Multiplicative ℤ)} (hγ : 0 < γ) :
    {z : v.adicCompletion K | Valued.v z < γ} ∈ nhds (0 : v.adicCompletion K) := by
  set Kv := v.adicCompletion K
  set Ov := v.adicCompletionIntegers K
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
  have hϖ_ne : (ϖ : Kv) ≠ 0 := by
    intro h
    exact hϖ.ne_zero (ZeroMemClass.coe_eq_zero.mp h)
  have hϖ_lt1 : Valued.v (ϖ : Kv) < 1 := by
    have hnu : ¬ IsUnit ϖ := hϖ.not_isUnit
    have hne1 : Valued.v (ϖ : Kv) ≠ 1 :=
      ((Valuation.integer.integers
        (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ)))).isUnit_iff_valuation_eq_one).not.mp
        hnu
    exact lt_of_le_of_ne ϖ.property hne1
  have hϖ_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (ϖ : Kv) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hϖ_ne)
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hϖ_pos.ne'
  obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.mp hγ.ne'
  have ha_neg : Multiplicative.toAdd a < 0 := by
    have : (a : WithZero (Multiplicative ℤ)) < 1 := ha ▸ hϖ_lt1
    have : a < 1 := WithZero.coe_lt_coe.mp this
    exact Multiplicative.toAdd_lt.mpr this
  let k : ℕ := (-(Multiplicative.toAdd b)).toNat + 1
  have hpow_lt : Valued.v ((ϖ : Kv) ^ k) < γ := by
    rw [map_pow, ← ha, ← hb, ← WithZero.coe_pow, WithZero.coe_lt_coe,
      ← Multiplicative.toAdd_lt, toAdd_pow, nsmul_eq_mul]
    have hk : -(Multiplicative.toAdd b) < (k : ℤ) := by omega
    nlinarith
  let t : Kv := (ϖ : Kv) ^ k
  have ht_ne : t ≠ 0 := pow_ne_zero k hϖ_ne
  let u : (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ))).ValueGroup₀ˣ :=
    Units.mk0 (Valued.v.restrict t) (by
      rw [ne_eq, Valuation.restrict_eq_zero_iff]
      exact (Valuation.ne_zero_iff _).mpr ht_ne)
  refine Valued.mem_nhds_zero.mpr ⟨u, fun z hz ↦ ?_⟩
  have hzt : Valued.v z < Valued.v t := (Valuation.restrict_lt_iff _).mp hz
  exact hzt.trans hpow_lt

open scoped Classical in
/-- **Nonarchimedean local approximation**: for any elliptic curve `W` over a number field `K`,
any finite place `v : HeightOneSpectrum (𝓞 K)`, and any `n ≠ 0`, every point
`T ∈ (W⁄K_v)(K_v)` differs by `n • R` from a point `T₀ ∈ (W⁄K_v)(K_v)` whose coordinates are
algebraic over `K`. -/
theorem exists_approx_nsmul_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (W : WeierstrassCurve K) [W.IsElliptic]
    {n : ℕ} (hn : n ≠ 0) (T : (W.baseChange (v.adicCompletion K)).toAffine.Point) :
    ∃ T₀ : (W.baseChange (v.adicCompletion K)).toAffine.Point,
      IsAlgebraicPoint K T₀ ∧
      ∃ R : (W.baseChange (v.adicCompletion K)).toAffine.Point, T - T₀ = n • R := by
  set Kv := v.adicCompletion K
  set Ov := v.adicCompletionIntegers K
  obtain ⟨vc, hvc_int⟩ := exists_variableChange_isIntegral_ringOfIntegers W
  set W' : WeierstrassCurve K := vc • W
  obtain ⟨W'₀, hW'₀⟩ := hvc_int.integral
  let W'_Ov : WeierstrassCurve Ov := W'₀.map (algebraMap (𝓞 K) Ov)
  have hW'_eq : W'_Ov.baseChange Kv = W'.baseChange Kv := by
    rw [hW'₀, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
  let e1 : (W'.baseChange Kv).toAffine.Point ≃+ (W.baseChange Kv).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve Kv ↦ V.toAffine.Point)
      (WeierstrassCurve.baseChange_smul_baseChange Kv vc W).symm).trans
      (WeierstrassCurve.Affine.Point.addEquivVariableChange (W.baseChange Kv) (vc.baseChange Kv))
  let e2 : (W'_Ov.baseChange Kv).toAffine.Point ≃+ (W'.baseChange Kv).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve Kv ↦ V.toAffine.Point) hW'_eq
  have : (W'_Ov.baseChange Kv).IsElliptic := by rw [hW'_eq]; infer_instance
  suffices hmain : ∀ P : (W'_Ov.baseChange Kv).toAffine.Point,
      ∃ P₀ : (W'_Ov.baseChange Kv).toAffine.Point,
        IsAlgebraicPoint K (e2 P₀) ∧
        ∃ R : (W'_Ov.baseChange Kv).toAffine.Point, P - P₀ = n • R by
    obtain ⟨P₀, hP₀_alg, R, hR⟩ := hmain (e2.symm (e1.symm T))
    refine ⟨e1 (e2 P₀), isAlgebraicPoint_addEquivVariableChange W vc (e2 P₀) hP₀_alg, e1 (e2 R), ?_⟩
    have hR' := congrArg (fun Z ↦ e1 (e2 Z)) hR
    simp only [map_sub, map_nsmul, AddEquiv.apply_symm_apply] at hR'
    exact hR'
  intro P
  have hn_ne : (n : Ov) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Ov
  obtain ⟨e, he_span⟩ : ∃ e : ℕ, Ideal.span {(n : Ov)} = maximalIdeal Ov ^ e := by
    have hne_bot : Ideal.span {(n : Ov)} ≠ ⊥ := by
      rwa [ne_eq, Ideal.span_singleton_eq_bot]
    obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne_bot hϖ
    exact ⟨e, by rw [he, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩
  set M : ℕ := e + 1 + e
  have hM_ne : M ≠ 0 := by omega
  have hfil_le : W'_Ov.formalPointFiltration v M ≤
      (nsmulAddMonoidHom (α := (W'_Ov.baseChange Kv).toAffine.Point) n).range := by
    rw [← W'_Ov.map_nsmul_formalPointFiltration v he_span (k := e + 1) (by omega)]
    rintro _ ⟨Q, _, rfl⟩
    exact ⟨Q, rfl⟩
  rcases P with _ | ⟨x, y, hP⟩
  · exact ⟨0, by rw [map_zero]; exact isAlgebraicPoint_zero, 0, by
      rw [← WeierstrassCurve.Affine.Point.zero_def]; simp⟩
  set P_pt : (W'_Ov.baseChange Kv).toAffine.Point := .some x y hP
  set a₁ : Kv := (W'_Ov.baseChange Kv).a₁
  set a₂ : Kv := (W'_Ov.baseChange Kv).a₂
  set a₃ : Kv := (W'_Ov.baseChange Kv).a₃
  set a₄ : Kv := (W'_Ov.baseChange Kv).a₄
  set a₆ : Kv := (W'_Ov.baseChange Kv).a₆
  have he2_alg : ∀ (x' y' : Kv) (h' : (W'_Ov.baseChange Kv).toAffine.Nonsingular x' y'),
      IsAlgebraic K x' → IsAlgebraic K y' →
      IsAlgebraicPoint K (e2 (.some x' y' h')) := by
    intro x' y' h' hx' hy'
    exact (isAlgebraicPoint_cast hW'_eq (.some x' y' h')).mpr ⟨hx', hy'⟩
  -- Subcase 3a: `x` is already algebraic over `K`.
  by_cases hx_alg : IsAlgebraic K x
  · have hy_alg : IsAlgebraic K y := by
      have heq' : (W'.baseChange Kv).toAffine.Equation x y := hW'_eq ▸ hP.1
      exact isAlgebraic_y_of_equation W' hx_alg heq'
    exact ⟨P_pt, he2_alg x y hP hx_alg hy_alg, 0, by simp⟩
  -- Subcase 3b: `2 * y + a₁ * x + a₃ = 0` (`2`-torsion point, hence already algebraic).
  set d : Kv := 2 * y + a₁ * x + a₃
  by_cases hd : d = 0
  · have heq' : (W'.baseChange Kv).toAffine.Equation x y := hW'_eq ▸ hP.1
    have hd' : 2 * y + algebraMap K Kv W'.a₁ * x + algebraMap K Kv W'.a₃ = 0 := by
      have ha1 : a₁ = algebraMap K Kv W'.a₁ := congrArg WeierstrassCurve.a₁ hW'_eq
      have ha3 : a₃ = algebraMap K Kv W'.a₃ := congrArg WeierstrassCurve.a₃ hW'_eq
      rw [← ha1, ← ha3]; exact hd
    obtain ⟨hx', _⟩ := isAlgebraic_of_two_mul_y_add_eq_zero W' heq' hd'
    exact (hx_alg hx').elim
  -- Subcase 3c: `d ≠ 0` and `x` is transcendental over `K`.
  have hd_val_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v d :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hd)
  let D : Kv → Kv := fun t ↦ (a₁ * t + a₃) ^ 2 + 4 * (t ^ 3 + a₂ * t ^ 2 + a₄ * t + a₆)
  have hDx : D x = d ^ 2 := by
    have heq := (WeierstrassCurve.Affine.equation_iff (W := (W'_Ov.baseChange Kv).toAffine) x y).mp
      hP.1
    have heq' : y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆ := heq
    simp only [D, d]
    linear_combination -4 * heq'
  set B : WithZero (Multiplicative ℤ) :=
    max (exp (M : ℤ)) (max 1 (max (Valued.v a₁) (max (Valued.v a₂) (max (Valued.v x) 1))))
  have hB_ge1 : (1 : WithZero (Multiplicative ℤ)) ≤ B :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_pos : (0 : WithZero (Multiplicative ℤ)) < B := zero_lt_one.trans_le hB_ge1
  have h4_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (4 : Kv) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr (by norm_num))
  set γ_target : WithZero (Multiplicative ℤ) :=
    min 1 (min (Valued.v d / B) (Valued.v d / max (Valued.v (a₁ / 2)) 1))
  have hm_a12_pos : (0 : WithZero (Multiplicative ℤ)) < max (Valued.v (a₁ / 2)) 1 :=
    zero_lt_one.trans_le (le_max_right _ _)
  have hγ_pos : (0 : WithZero (Multiplicative ℤ)) < γ_target :=
    lt_min zero_lt_one (lt_min (pos_iff_ne_zero.mpr (div_ne_zero hd_val_pos.ne' hB_pos.ne'))
      (pos_iff_ne_zero.mpr (div_ne_zero hd_val_pos.ne' hm_a12_pos.ne')))
  have hU₁ : {t : Kv | Valued.v (D t / d ^ 2 - 1) < Valued.v (4 : Kv)} ∈ nhds x := by
    have hcont : Continuous (fun t : Kv ↦ D t / d ^ 2 - 1) := by fun_prop
    have h0 : D x / d ^ 2 - 1 = 0 := by
      rw [hDx, div_self (pow_ne_zero 2 hd), sub_self]
    exact hcont.continuousAt.preimage_mem_nhds (h0 ▸ valued_ball_mem_nhds_zero v h4_pos)
  have hU₂ : {t : Kv | Valued.v (t - x) < γ_target} ∈ nhds x := by
    have hcont : Continuous (fun t : Kv ↦ t - x) := by fun_prop
    have h0 : x - x = 0 := sub_self x
    exact hcont.continuousAt.preimage_mem_nhds (h0 ▸ valued_ball_mem_nhds_zero v hγ_pos)
  obtain ⟨x₀K, hx₀_mem⟩ := exists_algebraMap_mem_nhds_adicCompletion v (Filter.inter_mem hU₁ hU₂)
  set x₀ : Kv := algebraMap K Kv x₀K
  have hx₀_u : Valued.v (D x₀ / d ^ 2 - 1) < Valued.v (4 : Kv) := hx₀_mem.1
  have hx₀_dx : Valued.v (x₀ - x) < γ_target := hx₀_mem.2
  have hx₀_ne : x ≠ x₀ := fun h ↦ hx_alg (h ▸ isAlgebraic_algebraMap x₀K)
  have : HenselianLocalRing (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ))).valuationSubring :=
    inferInstanceAs (HenselianLocalRing (v.adicCompletionIntegers K))
  obtain ⟨z, hz_sq, hz_val⟩ := exists_sq_eq_one_add_valued hx₀_u
  set y₀ : Kv := (d * (1 + 2 * z) - (a₁ * x₀ + a₃)) / 2
  have h2_ne : (2 : Kv) ≠ 0 := by norm_num
  have h2y0 : 2 * y₀ + a₁ * x₀ + a₃ = d * (1 + 2 * z) := by
    dsimp only [y₀]; field_simp; ring
  have hEq0 : (W'_Ov.baseChange Kv).toAffine.Equation x₀ y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    have h4_ne : (4 : Kv) ≠ 0 := by norm_num
    have hds : (2 * y₀ + a₁ * x₀ + a₃) ^ 2 = D x₀ := by
      rw [h2y0, mul_pow, hz_sq]
      have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
      field_simp
      ring
    apply mul_left_cancel₀ h4_ne
    change 4 * (y₀ ^ 2 + a₁ * x₀ * y₀ + a₃ * y₀) =
      4 * (x₀ ^ 3 + a₂ * x₀ ^ 2 + a₄ * x₀ + a₆)
    simp only [D] at hds
    linear_combination hds
  have hP0_ns : (W'_Ov.baseChange Kv).toAffine.Nonsingular x₀ y₀ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq0
  set P₀ : (W'_Ov.baseChange Kv).toAffine.Point := .some x₀ y₀ hP0_ns
  have hx₀_alg : IsAlgebraic K x₀ := isAlgebraic_algebraMap x₀K
  have hy₀_alg : IsAlgebraic K y₀ :=
    isAlgebraic_y_of_equation W' hx₀_alg (hW'_eq ▸ hEq0)
  have hdiff_mem : P_pt - P₀ ∈ W'_Ov.formalPointFiltration v M := by
    rw [W'_Ov.mem_formalPointFiltration_iff_valuation_xCoord v hM_ne]
    right
    have hsub_eq : P_pt - P₀ =
        .some _ _ (WeierstrassCurve.Affine.nonsingular_add hP
          ((WeierstrassCurve.Affine.nonsingular_neg x₀ y₀).mpr hP0_ns) fun hxy ↦ hx₀_ne hxy.1) := by
      change WeierstrassCurve.Affine.Point.some x y hP - P₀ = _
      rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some]
      exact WeierstrassCurve.Affine.Point.add_of_X_ne hx₀_ne
    rw [hsub_eq, WeierstrassCurve.Affine.Point.xCoord_some]
    set L : Kv := (W'_Ov.baseChange Kv).toAffine.slope x x₀ y
      ((W'_Ov.baseChange Kv).toAffine.negY x₀ y₀)
    have hL_eq : L = (y + y₀ + a₁ * x₀ + a₃) / (x - x₀) := by
      simp only [L, WeierstrassCurve.Affine.slope_of_X_ne hx₀_ne, WeierstrassCurve.Affine.negY]
      change (y - (-y₀ - a₁ * x₀ - a₃)) / (x - x₀) = (y + y₀ + a₁ * x₀ + a₃) / (x - x₀)
      ring
    have hnum_eq : y + y₀ + a₁ * x₀ + a₃ = d + (d * z + (a₁ / 2) * (x₀ - x)) := by
      have : 2 * (y + y₀ + a₁ * x₀ + a₃) = 2 * (d + (d * z + (a₁ / 2) * (x₀ - x))) := by
        linear_combination h2y0
      exact mul_left_cancel₀ h2_ne this
    have hv_dz : Valued.v (d * z) < Valued.v d := by
      rw [map_mul, hz_val, map_div₀]
      have hlt1 : Valued.v (D x₀ / d ^ 2 - 1) / Valued.v (4 : Kv) < 1 :=
        (div_lt_one₀ h4_pos).mpr hx₀_u
      calc Valued.v d * (Valued.v (D x₀ / d ^ 2 - 1) / Valued.v (4 : Kv))
          < Valued.v d * 1 := mul_lt_mul_of_pos_left hlt1 hd_val_pos
        _ = Valued.v d := mul_one _
    have hv_a1dx : Valued.v ((a₁ / 2) * (x₀ - x)) < Valued.v d := by
      have h1 : Valued.v (x₀ - x) < Valued.v d / max (Valued.v (a₁ / 2)) 1 :=
        hx₀_dx.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))
      rw [map_mul]
      calc Valued.v (a₁ / 2) * Valued.v (x₀ - x)
          ≤ max (Valued.v (a₁ / 2)) 1 * Valued.v (x₀ - x) :=
            mul_le_mul' (le_max_left _ _) le_rfl
        _ < max (Valued.v (a₁ / 2)) 1 * (Valued.v d / max (Valued.v (a₁ / 2)) 1) :=
            mul_lt_mul_of_pos_left h1 hm_a12_pos
        _ = Valued.v d := mul_div_cancel₀ _ hm_a12_pos.ne'
    have hv_err : Valued.v (d * z + (a₁ / 2) * (x₀ - x)) < Valued.v d :=
      (Valued.v.map_add _ _).trans_lt (max_lt hv_dz hv_a1dx)
    have hv_num : Valued.v (y + y₀ + a₁ * x₀ + a₃) = Valued.v d := by
      rw [hnum_eq]
      exact Valuation.map_add_eq_of_lt_left _ hv_err
    have hv_dx_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (x - x₀) :=
      pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hx₀_ne))
    have hv_dx_lt : Valued.v (x - x₀) < Valued.v d / B := by
      rw [← Valuation.map_neg, neg_sub]
      exact hx₀_dx.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
    have hB_lt_L : B < Valued.v L := by
      rw [hL_eq, map_div₀, hv_num, lt_div_iff₀ hv_dx_pos]
      calc B * Valued.v (x - x₀) < B * (Valued.v d / B) := mul_lt_mul_of_pos_left hv_dx_lt hB_pos
        _ = Valued.v d := mul_div_cancel₀ _ hB_pos.ne'
    have hL_gt1 : 1 < Valued.v L := hB_ge1.trans_lt hB_lt_L
    have hL_pos : 0 < Valued.v L := zero_lt_one.trans hL_gt1
    have hL_lt_L2 : Valued.v L < Valued.v L ^ 2 := by
      simpa [sq] using mul_lt_mul_of_pos_left hL_gt1 hL_pos
    have h_a1L : Valued.v (a₁ * L) < Valued.v (L ^ 2) := by
      rw [map_mul, map_pow, sq]
      have ha1_lt : Valued.v a₁ < Valued.v L :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans_lt hB_lt_L
      exact mul_lt_mul_of_pos_right ha1_lt hL_pos
    have h_a2 : Valued.v a₂ < Valued.v (L ^ 2) := by
      have ha2_lt : Valued.v a₂ < Valued.v L :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans_lt hB_lt_L
      rw [map_pow]; exact ha2_lt.trans hL_lt_L2
    have h_x : Valued.v x < Valued.v (L ^ 2) := by
      have hx_lt : Valued.v x < Valued.v L :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans_lt
            hB_lt_L
      rw [map_pow]; exact hx_lt.trans hL_lt_L2
    have h_x0 : Valued.v x₀ < Valued.v (L ^ 2) := by
      have hx0_le : Valued.v x₀ ≤ max (Valued.v x) 1 := by
        have hx0_eq : x₀ = (x₀ - x) + x := by ring
        rw [hx0_eq]
        refine (Valued.v.map_add _ _).trans (max_le ?_ (le_max_left _ _))
        exact (hx₀_dx.trans_le (min_le_left _ _)).le.trans (le_max_right _ _)
      have hx0_lt : Valued.v x₀ < Valued.v L :=
        (hx0_le.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))).trans_lt hB_lt_L
      rw [map_pow]; exact hx0_lt.trans hL_lt_L2
    have h_tail : Valued.v (a₁ * L - a₂ - x - x₀) < Valued.v (L ^ 2) := by
      have h1 : Valued.v (a₁ * L - a₂) < Valued.v (L ^ 2) :=
        (Valued.v.map_sub _ _).trans_lt (max_lt h_a1L h_a2)
      have h2 : Valued.v (a₁ * L - a₂ - x) < Valued.v (L ^ 2) :=
        (Valued.v.map_sub _ _).trans_lt (max_lt h1 h_x)
      exact (Valued.v.map_sub _ _).trans_lt (max_lt h2 h_x0)
    have haddX_eq : (W'_Ov.baseChange Kv).toAffine.addX x x₀ L =
        L ^ 2 + (a₁ * L - a₂ - x - x₀) := by
      change L ^ 2 + a₁ * L - a₂ - x - x₀ = L ^ 2 + (a₁ * L - a₂ - x - x₀)
      ring
    rw [haddX_eq, Valuation.map_add_eq_of_lt_left _ h_tail, map_pow]
    have hM_le : exp (M : ℤ) ≤ Valued.v L := (le_max_left _ _).trans hB_lt_L.le
    exact pow_le_pow_left' hM_le 2
  obtain ⟨R, hR⟩ := hfil_le hdiff_mem
  exact ⟨P₀, he2_alg x₀ y₀ hP0_ns hx₀_alg hy₀_alg, R, hR.symm⟩

end TauTrack.BSDBridge
