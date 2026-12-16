/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Trace.Equilibrium
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The trace on the cusp hyperplane

Let `B` be a square matrix over a field with constant row sums `λ` and detailed balance
`w_j B_ij = w_i B_ji`, `w_i ≠ 0`, `Σ_i 1/w_i ≠ 0`. The space splits as the Eisenstein line (the
constant vectors, eigenvalue `λ`) and the **cusp hyperplane** `{v : Σ_i v_i/w_i = 0}`
(`cuspSpace w`), both stable under `B`.

* `sum_mulVec_div`: `Σ_i (B v)_i/w_i = λ Σ_i v_i/w_i`: the weights `1/w_i` are a left eigenvector;
* `isCompl_line_cuspSpace`: the line and the hyperplane are complements;
* `trace_eq_add_cuspTrace`: **`tr B = λ + tr(B | cusp hyperplane)`**.

With Eichler's trace formula this gives the trace of `B(m)` on the cusp hyperplane as shapes minus
equilibrium (`CuspHyperplane.lean`). By Eichler (1973) and Jacquet–Langlands, `B(m)` on the cusp
hyperplane is the Hecke operator `T_m` on `S₂(Γ₀(p))`; that identification is not used here.
-/

open Matrix Finset

namespace TauTrack.Corners.Trace

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The mass functional `v ↦ Σ_i v_i/w_i`. -/
def massForm (w : ι → K) : (ι → K) →ₗ[K] K where
  toFun v := ∑ i, v i / w i
  map_add' u v := by simp only [Pi.add_apply, add_div, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_div_assoc]

theorem massForm_apply (w : ι → K) (v : ι → K) : massForm w v = ∑ i, v i / w i := rfl

/-- **The cusp hyperplane** `{v : Σ_i v_i/w_i = 0}`. -/
def cuspSpace (w : ι → K) : Submodule K (ι → K) := LinearMap.ker (massForm w)

/-- The Eisenstein line, the constant vectors. -/
def eisLine : Submodule K (ι → K) := K ∙ (fun _ ↦ (1 : K))

/-- **The weights `1/w_i` are a left eigenvector** for the row sum. -/
theorem sum_mulVec_div (B : Matrix ι ι K) (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (hbal : ∀ i j, w j * B i j = w i * B j i) {lam : K} (hrow : ∀ i, ∑ j, B i j = lam)
    (v : ι → K) : ∑ i, (B *ᵥ v) i / w i = lam * ∑ i, v i / w i := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : ∀ i, B i j * v j / w i = B j i * v j / w j := by
    intro i
    have := hbal i j
    field_simp [hw i, hw j]
    linear_combination v j * this
  simp_rw [h]
  rw [← Finset.sum_div, ← Finset.sum_mul, hrow j]
  ring

/-- **The Eisenstein line and the cusp hyperplane are complements** when `Σ_i 1/w_i ≠ 0`. -/
theorem isCompl_line_cuspSpace (w : ι → K) (hM : ∑ i, 1 / w i ≠ 0) :
    IsCompl (eisLine (ι := ι) (K := K)) (cuspSpace w) := by
  have h1 : massForm w (fun _ ↦ (1 : K)) = ∑ i, 1 / w i := rfl
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hker
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [cuspSpace, LinearMap.mem_ker, map_smul, h1, smul_eq_mul] at hker
    rw [(mul_eq_zero.mp hker).resolve_right hM, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    refine ⟨(massForm w v / ∑ i, 1 / w i) • (fun _ ↦ (1 : K)),
      Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
      v - (massForm w v / ∑ i, 1 / w i) • (fun _ ↦ (1 : K)), ?_, by abel⟩
    rw [cuspSpace, LinearMap.mem_ker, map_sub, map_smul, h1, smul_eq_mul, div_mul_cancel₀ _ hM,
      sub_self]

variable [DecidableEq ι]

theorem cuspSpace_mapsTo (B : Matrix ι ι K) (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (hbal : ∀ i j, w j * B i j = w i * B j i) {lam : K} (hrow : ∀ i, ∑ j, B i j = lam) :
    ∀ v ∈ cuspSpace w, Matrix.toLin' B v ∈ cuspSpace w := by
  intro v hv
  simp only [cuspSpace, LinearMap.mem_ker, massForm_apply,
    Matrix.toLin'_apply] at hv ⊢
  rw [sum_mulVec_div B w hw hbal hrow, hv, mul_zero]

theorem eisLine_mapsTo (B : Matrix ι ι K) {lam : K} (hrow : ∀ i, ∑ j, B i j = lam) :
    ∀ v ∈ eisLine (ι := ι) (K := K), Matrix.toLin' B v ∈ eisLine (ι := ι) (K := K) := by
  intro v hv
  simp only [eisLine, Submodule.mem_span_singleton] at hv ⊢
  obtain ⟨c, rfl⟩ := hv
  refine ⟨c * lam, ?_⟩
  ext i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hrow i, mul_comm]

/-- On the Eisenstein line `B` acts as `λ`. -/
theorem trace_restrict_eisLine (B : Matrix ι ι K) {lam : K} (hrow : ∀ i, ∑ j, B i j = lam)
    (i₀ : ι) :
    LinearMap.trace K (eisLine (ι := ι) (K := K))
      ((Matrix.toLin' B).restrict (eisLine_mapsTo B hrow)) = lam := by
  have hres : (Matrix.toLin' B).restrict (eisLine_mapsTo B hrow) = lam • LinearMap.id := by
    refine LinearMap.ext fun ⟨v, hv⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine Subtype.ext (funext fun i ↦ ?_)
    rw [LinearMap.coe_restrict_apply, Matrix.toLin'_apply]
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, mul_one]
    rw [← Finset.sum_mul, hrow i, mul_comm]
  have h1 : Module.finrank K (eisLine (ι := ι) (K := K)) = 1 := finrank_span_singleton (by
    intro h
    simpa using congrFun h i₀)
  rw [hres, map_smul, LinearMap.trace_id, smul_eq_mul, h1, Nat.cast_one, mul_one]

/-- **The trace of `B` on the cusp hyperplane.** -/
noncomputable def cuspTrace (B : Matrix ι ι K) (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (hbal : ∀ i j, w j * B i j = w i * B j i) {lam : K} (hrow : ∀ i, ∑ j, B i j = lam) : K :=
  LinearMap.trace K (cuspSpace w) ((Matrix.toLin' B).restrict (cuspSpace_mapsTo B w hw hbal hrow))

/-- **`tr B = λ + tr(B | cusp hyperplane)`**: the equilibrium contributes the row sum, the
fluctuations the rest. -/
theorem trace_eq_add_cuspTrace (B : Matrix ι ι K) (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (hbal : ∀ i j, w j * B i j = w i * B j i) {lam : K} (hrow : ∀ i, ∑ j, B i j = lam)
    (hM : ∑ i, 1 / w i ≠ 0) : B.trace = lam + cuspTrace B w hw hbal hrow := by
  let N : Fin 2 → Submodule K (ι → K) := ![eisLine, cuspSpace w]
  have hN : DirectSum.IsInternal N :=
    (DirectSum.isInternal_submodule_iff_isCompl N (i := 0) (j := 1) (by decide)
      (by ext k; fin_cases k <;> simp)).mpr (isCompl_line_cuspSpace w hM)
  have hf : ∀ k, Set.MapsTo (Matrix.toLin' B) (N k) (N k) := by
    intro k
    fin_cases k
    · exact fun v hv ↦ eisLine_mapsTo B hrow v hv
    · exact fun v hv ↦ cuspSpace_mapsTo B w hw hbal hrow v hv
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_sum_trace_restrict hN hf, Fin.sum_univ_two]
  congr 1
  · obtain ⟨i₀⟩ : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hM (by simp)
    exact trace_restrict_eisLine B hrow i₀

end TauTrack.Corners.Trace
