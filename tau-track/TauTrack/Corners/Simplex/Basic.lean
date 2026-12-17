/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Trace.CuspSpace

/-!
# The Gross point in the simplex: amplitude, equilibrium and hyperplanes

Let `O_1, …, O_h` be the maximal orders of the definite quaternion algebra of prime level `p`, with
weights `w_i = #O_i^×/2`. For a negative discriminant `D` let `e_i = e_i(D)` be the number of
embeddings of `O_D` into `O_i`. The *Gross point* is the measure `m_i = e_i/w_i` on the classes
(up to the constant `u_D`), and its normalisation `μ(e)_i = (e_i/w_i)/Σ_j e_j/w_j` is a point of the
standard simplex (`simplexPoint`). The *equilibrium* is `μ₀ = μ(1)`, `μ₀_i ∝ 1/w_i`
(`equilibrium`): it is the Eisenstein vector, and by Eichler's mass formula `Σ_i 1/w_i = (p − 1)/12`.

A Brandt eigenvector of a cusp form is a *module vector* `ψ` of degree zero, `Σ_i ψ_i = 0`
(`degZero`); its function on the classes is `φ_i = w_i ψ_i`, which lies on the cusp hyperplane
`Σ_i φ_i/w_i = 0` (`Corners.Trace.cuspSpace`). The *amplitude* of `D` is `t = Σ_i ψ_i e_i = ψ ⬝ᵥ e`,
the quantity whose square Gross's formula equates with `L(f, 1) L(f ⊗ χ_D, 1)`
(`GrossPrime.gross_formula`). In embedding coordinates the equilibrium is the line of constant
vectors (`Corners.Trace.eisLine`).

This file proves, over any field:

* `dotProduct_add_of_mem_eisLine`, `dotProduct_add_smul_one`: **the amplitude is unchanged by
  adding any vector of the equilibrium line** (`ψ` has degree zero);
* `dotProduct_eq_mass_mul_displacement`: **the amplitude is the displacement of the Gross point
  from the equilibrium**, `ψ ⬝ᵥ e = M(e) · Σ_i w_i ψ_i (μ(e)_i − μ₀_i)` with `M(e) = Σ_j e_j/w_j`;
* `mem_eisLine_iff_forall_degZero`: **the equilibrium line is the intersection of the hyperplanes
  `ψ^⊥` over all `ψ` of degree zero**; `mem_eisLine_iff_of_span` and `eisLine_eq_iInf_hyperplane`:
  the same over any family spanning the degree-zero space (`hyperplane ψ = ψ^⊥`);
  `eisLine_eq_iInf_degZero`: the intersection as an identity of submodules;
* `mem_eisLine_iff_forall_cuspSpace`: the same, with the functions `φ` of the cusp hyperplane and
  the pairing `Σ_i φ_i e_i / w_i`;
* `dotProduct_eq_zero_iff_of_fin_two`: **for two classes and `ψ ≠ 0` of degree zero,
  `ψ ⬝ᵥ e = 0 ⟺ e` lies on the equilibrium line**;
* `simplexPoint_eq_equilibrium_iff`: `μ(e) = μ₀ ⟺ e` lies on the equilibrium line (`M(e) ≠ 0`);
* `simplexPoint_mem_simplex`: `μ(e)` lies in the standard simplex (ordered fields, `e ≥ 0`);
* `simplexPoint_eq_single`: **a Gross point supported on one class is the vertex of that class**.

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987), §§1–3
(the Gross point `c_D` and the Eisenstein vector `e_0 = Σ_i e_i/w_i`); W. Duke (1988) and
P. Michel (2004) for the equidistribution of the Gross points towards `μ₀`; M. Eichler (1955) for
the mass formula. No novelty is claimed.
-/

open Finset Matrix

namespace TauTrack.Corners.Simplex

open TauTrack.Corners.Trace

variable {ι K : Type*} [Fintype ι]

section Field

variable [Field K]

/-! ### Degree zero and the equilibrium line -/

/-- The degree map `ψ ↦ Σ_i ψ_i`. -/
def degForm : (ι → K) →ₗ[K] K where
  toFun v := ∑ i, v i
  map_add' u v := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- **The module vectors of degree zero**, `Σ_i ψ_i = 0`: the Brandt eigenvectors of cusp forms. -/
def degZero : Submodule K (ι → K) := LinearMap.ker (degForm (ι := ι) (K := K))

theorem mem_degZero {ψ : ι → K} : ψ ∈ degZero ↔ ∑ i, ψ i = 0 := LinearMap.mem_ker

/-- The amplitude `ψ ↦ ψ ⬝ᵥ e` as a linear form in `ψ`. -/
def ampForm (e : ι → K) : (ι → K) →ₗ[K] K where
  toFun ψ := ψ ⬝ᵥ e
  map_add' u v := add_dotProduct u v e
  map_smul' c v := by simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply]

theorem ampForm_apply (e ψ : ι → K) : ampForm e ψ = ψ ⬝ᵥ e := rfl

omit [Fintype ι] in
theorem mem_eisLine_iff {e : ι → K} : e ∈ (eisLine : Submodule K (ι → K)) ↔ ∃ a : K, ∀ i, e i = a := by
  rw [eisLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun i ↦ by simp⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, funext fun i ↦ by simp [ha i]⟩

omit [Fintype ι] in
/-- **The equilibrium line in embedding coordinates is the line of constant vectors.** -/
theorem mem_eisLine_iff_forall_eq {e : ι → K} :
    e ∈ (eisLine : Submodule K (ι → K)) ↔ ∀ i j, e i = e j := by
  rw [mem_eisLine_iff]
  constructor
  · rintro ⟨a, ha⟩ i j
    rw [ha i, ha j]
  · intro h
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      exact ⟨e i₀, fun i ↦ h i i₀⟩
    · exact ⟨0, fun i ↦ (hι ⟨i⟩).elim⟩

theorem dotProduct_one_of_mem_degZero {ψ : ι → K} (hψ : ψ ∈ degZero) :
    ψ ⬝ᵥ (fun _ ↦ (1 : K)) = 0 := by
  rw [mem_degZero] at hψ
  simp [dotProduct, hψ]

/-- A degree-zero vector is orthogonal to the equilibrium line. -/
theorem dotProduct_eq_zero_of_mem_eisLine {ψ e : ι → K} (hψ : ψ ∈ degZero)
    (he : e ∈ (eisLine : Submodule K (ι → K))) : ψ ⬝ᵥ e = 0 := by
  rw [eisLine, Submodule.mem_span_singleton] at he
  obtain ⟨a, rfl⟩ := he
  rw [dotProduct_smul, dotProduct_one_of_mem_degZero hψ, smul_zero]

/-- **The amplitude is unchanged by moving `e` along the equilibrium line.** -/
theorem dotProduct_add_of_mem_eisLine {ψ e v : ι → K} (hψ : ψ ∈ degZero)
    (hv : v ∈ (eisLine : Submodule K (ι → K))) : ψ ⬝ᵥ (e + v) = ψ ⬝ᵥ e := by
  rw [dotProduct_add, dotProduct_eq_zero_of_mem_eisLine hψ hv, add_zero]

/-- **The amplitude is unchanged by adding any multiple of the equilibrium vector.** -/
theorem dotProduct_add_smul_one {ψ : ι → K} (hψ : ψ ∈ degZero) (e : ι → K) (a : K) :
    ψ ⬝ᵥ (e + a • fun _ ↦ (1 : K)) = ψ ⬝ᵥ e :=
  dotProduct_add_of_mem_eisLine hψ (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _))

/-- The degree-zero vector `δ_i − δ_j`. -/
theorem single_sub_single_mem_degZero [DecidableEq ι] (i j : ι) :
    (Pi.single i (1 : K) - Pi.single j 1 : ι → K) ∈ degZero := by
  rw [mem_degZero]
  simp [Finset.sum_sub_distrib]

/-- **The equilibrium line is the intersection of the hyperplanes `ψ^⊥`, `ψ` of degree zero.** -/
theorem mem_eisLine_iff_forall_degZero {e : ι → K} :
    e ∈ (eisLine : Submodule K (ι → K)) ↔ ∀ ψ ∈ (degZero : Submodule K (ι → K)), ψ ⬝ᵥ e = 0 := by
  classical
  refine ⟨fun he ψ hψ ↦ dotProduct_eq_zero_of_mem_eisLine hψ he, fun h ↦ ?_⟩
  rw [mem_eisLine_iff_forall_eq]
  intro i j
  have hij := h _ (single_sub_single_mem_degZero (K := K) i j)
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul] at hij
  exact sub_eq_zero.mp hij

/-- **The equilibrium line from a spanning family of degree-zero vectors**: if the `ψ_k` have
degree zero and span the degree-zero space, `e` lies on the equilibrium line exactly when
`ψ_k ⬝ᵥ e = 0` for every `k`. -/
theorem mem_eisLine_iff_of_span {κ : Type*} (ψs : κ → ι → K) (hdeg : ∀ k, ψs k ∈ degZero)
    (hspan : (degZero : Submodule K (ι → K)) ≤ Submodule.span K (Set.range ψs)) {e : ι → K} :
    e ∈ (eisLine : Submodule K (ι → K)) ↔ ∀ k, ψs k ⬝ᵥ e = 0 := by
  rw [mem_eisLine_iff_forall_degZero]
  refine ⟨fun h k ↦ h _ (hdeg k), fun h ψ hψ ↦ ?_⟩
  have hle : Submodule.span K (Set.range ψs) ≤ LinearMap.ker (ampForm e) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact h k
  exact hle (hspan hψ)

/-- The linear form `e ↦ ψ ⬝ᵥ e`. -/
def hyperForm (ψ : ι → K) : (ι → K) →ₗ[K] K where
  toFun e := ψ ⬝ᵥ e
  map_add' u v := dotProduct_add ψ u v
  map_smul' c v := by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]

/-- **The hyperplane `ψ^⊥`** of the vectors `e` with amplitude `ψ ⬝ᵥ e = 0`. -/
def hyperplane (ψ : ι → K) : Submodule K (ι → K) := LinearMap.ker (hyperForm ψ)

theorem mem_hyperplane {ψ e : ι → K} : e ∈ hyperplane ψ ↔ ψ ⬝ᵥ e = 0 := LinearMap.mem_ker

/-- The equilibrium line lies in every hyperplane `ψ^⊥` with `ψ` of degree zero. -/
theorem eisLine_le_hyperplane {ψ : ι → K} (hψ : ψ ∈ degZero) :
    (eisLine : Submodule K (ι → K)) ≤ hyperplane ψ :=
  fun _ he ↦ mem_hyperplane.mpr (dotProduct_eq_zero_of_mem_eisLine hψ he)

/-- **The equilibrium line is the intersection of the hyperplanes** `ψ_k^⊥` of a spanning family
of degree-zero vectors. -/
theorem eisLine_eq_iInf_hyperplane {κ : Type*} (ψs : κ → ι → K) (hdeg : ∀ k, ψs k ∈ degZero)
    (hspan : (degZero : Submodule K (ι → K)) ≤ Submodule.span K (Set.range ψs)) :
    (eisLine : Submodule K (ι → K)) = ⨅ k, hyperplane (ψs k) := by
  ext e
  rw [Submodule.mem_iInf, mem_eisLine_iff_of_span ψs hdeg hspan]
  simp only [mem_hyperplane]

/-- **The equilibrium line is the intersection of all the hyperplanes `ψ^⊥`, `ψ` of degree
zero.** -/
theorem eisLine_eq_iInf_degZero :
    (eisLine : Submodule K (ι → K)) = ⨅ ψ : (degZero : Submodule K (ι → K)), hyperplane (ψ : ι → K) := by
  ext e
  rw [Submodule.mem_iInf, mem_eisLine_iff_forall_degZero]
  simp only [mem_hyperplane, Subtype.forall]

/-! ### Two classes -/

/-- **For two classes the hyperplane of a nonzero degree-zero vector is the equilibrium line**:
`ψ ⬝ᵥ e = 0 ⟺ e₀ = e₁`. -/
theorem dotProduct_eq_zero_iff_of_fin_two {ψ : Fin 2 → K} (hψ : ψ ∈ degZero) (h0 : ψ ≠ 0)
    (e : Fin 2 → K) : ψ ⬝ᵥ e = 0 ↔ e ∈ (eisLine : Submodule K (Fin 2 → K)) := by
  rw [mem_degZero, Fin.sum_univ_two] at hψ
  have h1 : ψ 1 = -ψ 0 := by linear_combination hψ
  have hψ0 : ψ 0 ≠ 0 := by
    intro h
    apply h0
    funext i
    fin_cases i
    · exact h
    · simp [h1, h]
  have hdot : ψ ⬝ᵥ e = ψ 0 * (e 0 - e 1) := by
    rw [dotProduct, Fin.sum_univ_two, h1]
    ring
  rw [hdot, mul_eq_zero, sub_eq_zero, mem_eisLine_iff_forall_eq]
  constructor
  · rintro (h | h)
    · exact absurd h hψ0
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [h]
  · intro h
    exact Or.inr (h 0 1)

theorem eisLine_eq_hyperplane_of_fin_two {ψ : Fin 2 → K} (hψ : ψ ∈ degZero) (h0 : ψ ≠ 0) :
    (eisLine : Submodule K (Fin 2 → K)) = hyperplane ψ := by
  ext e
  rw [mem_hyperplane, dotProduct_eq_zero_iff_of_fin_two hψ h0]

/-! ### The function side: the cusp hyperplane -/

/-- The amplitude in function coordinates: for `φ = w·ψ`, `Σ_i φ_i e_i / w_i = ψ ⬝ᵥ e`. -/
theorem sum_mul_div_eq_dotProduct {w : ι → K} (hw : ∀ i, w i ≠ 0) (ψ e : ι → K) :
    ∑ i, (w i * ψ i) * e i / w i = ψ ⬝ᵥ e := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hw i]

/-- **The equilibrium line is orthogonal to the cusp hyperplane** for the pairing
`⟨φ, e⟩ = Σ_i φ_i e_i / w_i`, and is cut out by it. -/
theorem mem_eisLine_iff_forall_cuspSpace {w : ι → K} (hw : ∀ i, w i ≠ 0) {e : ι → K} :
    e ∈ (eisLine : Submodule K (ι → K)) ↔ ∀ φ ∈ cuspSpace w, ∑ i, φ i * e i / w i = 0 := by
  rw [mem_eisLine_iff_forall_degZero]
  constructor
  · intro h φ hφ
    have hψ : (fun i ↦ φ i / w i) ∈ (degZero : Submodule K (ι → K)) := by
      rw [mem_degZero]
      exact hφ
    have := h _ hψ
    rw [← sum_mul_div_eq_dotProduct hw] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hw i]
  · intro h ψ hψ
    have hφ : (fun i ↦ w i * ψ i) ∈ cuspSpace w := by
      show massForm w _ = 0
      rw [massForm_apply]
      rw [mem_degZero] at hψ
      rw [← hψ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hw i]
    rw [← sum_mul_div_eq_dotProduct hw]
    exact h _ hφ

/-! ### The simplex -/

/-- **The Gross point in the simplex**: `μ(e)_i = (e_i/w_i) / Σ_j e_j/w_j`. -/
def simplexPoint (w e : ι → K) : ι → K := fun i ↦ e i / w i / massForm w e

/-- **The equilibrium** `μ₀ = μ(1)`, `μ₀_i = (1/w_i) / Σ_j 1/w_j`. -/
def equilibrium (w : ι → K) : ι → K := simplexPoint w fun _ ↦ 1

theorem equilibrium_apply (w : ι → K) (i : ι) :
    equilibrium w i = 1 / w i / ∑ j, 1 / w j := rfl

theorem sum_simplexPoint {w e : ι → K} (he : massForm w e ≠ 0) : ∑ i, simplexPoint w e i = 1 := by
  simp only [simplexPoint]
  rw [← Finset.sum_div, ← massForm_apply, div_self he]

/-- **The amplitude is the displacement from the equilibrium**: for `ψ` of degree zero,
`ψ ⬝ᵥ e = M(e) · Σ_i w_i ψ_i (μ(e)_i − μ₀_i)`, `M(e) = Σ_j e_j/w_j`. -/
theorem dotProduct_eq_mass_mul_displacement {w : ι → K} (hw : ∀ i, w i ≠ 0) {ψ : ι → K}
    (hψ : ψ ∈ degZero) {e : ι → K} (he : massForm w e ≠ 0) :
    ψ ⬝ᵥ e = massForm w e * ∑ i, w i * ψ i * (simplexPoint w e i - equilibrium w i) := by
  rw [mem_degZero] at hψ
  have h1 : ∑ i, w i * ψ i * simplexPoint w e i = (ψ ⬝ᵥ e) / massForm w e := by
    rw [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [simplexPoint]
    field_simp [hw i]
  have h2 : ∑ i, w i * ψ i * equilibrium w i = 0 := by
    have : ∀ i, w i * ψ i * equilibrium w i = ψ i / massForm w (fun _ ↦ (1 : K)) := by
      intro i
      simp only [equilibrium, simplexPoint]
      field_simp [hw i]
    simp only [this, ← Finset.sum_div, hψ, zero_div]
  simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]
  field_simp

/-- **The Gross point is at the equilibrium exactly when `e` lies on the equilibrium line.** -/
theorem simplexPoint_eq_equilibrium_iff {w : ι → K} (hw : ∀ i, w i ≠ 0) {e : ι → K}
    (he : massForm w e ≠ 0) (hM : massForm w (fun _ ↦ (1 : K)) ≠ 0) :
    simplexPoint w e = equilibrium w ↔ e ∈ (eisLine : Submodule K (ι → K)) := by
  rw [mem_eisLine_iff]
  constructor
  · intro h
    refine ⟨massForm w e / massForm w (fun _ ↦ (1 : K)), fun i ↦ ?_⟩
    have hi := congrFun h i
    simp only [equilibrium, simplexPoint] at hi
    field_simp [hw i] at hi
    field_simp
    linear_combination hi
  · rintro ⟨a, ha⟩
    have he' : e = a • fun _ ↦ (1 : K) := funext fun i ↦ by simp [ha i]
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply he
      rw [he', zero_smul, map_zero]
    funext i
    simp only [equilibrium, simplexPoint, he', map_smul, smul_eq_mul, Pi.smul_apply]
    field_simp [hw i]

/-- **A Gross point supported on one class is the vertex of that class.** -/
theorem simplexPoint_eq_single [DecidableEq ι] {w e : ι → K} (c : ι) (hwc : w c ≠ 0)
    (hsupp : ∀ i, i ≠ c → e i = 0) (hc : e c ≠ 0) : simplexPoint w e = Pi.single c 1 := by
  have hM : massForm w e = e c / w c := by
    rw [massForm_apply, Finset.sum_eq_single c (fun i _ hi ↦ by rw [hsupp i hi, zero_div])
      (fun h ↦ absurd (Finset.mem_univ c) h)]
  have hM0 : e c / w c ≠ 0 := div_ne_zero hc hwc
  funext i
  simp only [simplexPoint, hM]
  by_cases hi : i = c
  · subst hi
    rw [Pi.single_eq_same, div_self hM0]
  · rw [Pi.single_eq_of_ne hi, hsupp i hi, zero_div, zero_div]

end Field

section Ordered

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The Gross point lies in the standard simplex**: `μ(e)` has non-negative coordinates summing
to `1`, for `w > 0`, `e ≥ 0`, `M(e) ≠ 0`. -/
theorem simplexPoint_mem_simplex {w e : ι → K} (hw : ∀ i, 0 < w i) (he : ∀ i, 0 ≤ e i)
    (hM : massForm w e ≠ 0) :
    (∀ i, 0 ≤ simplexPoint w e i) ∧ ∑ i, simplexPoint w e i = 1 := by
  refine ⟨fun i ↦ ?_, sum_simplexPoint hM⟩
  have hM' : 0 ≤ massForm w e := by
    rw [massForm_apply]
    exact Finset.sum_nonneg fun j _ ↦ div_nonneg (he j) (hw j).le
  exact div_nonneg (div_nonneg (he i) (hw i).le) hM'

end Ordered

end TauTrack.Corners.Simplex
