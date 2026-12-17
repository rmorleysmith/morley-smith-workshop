/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Simplex.Basic
import TauTrack.GrossPrime.SmallD

/-!
# Gross's formula read in the simplex

The corpus's Gross formula (`GrossPrime.gross_formula`) has the shape

`√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 2π² · ⟨f, f⟩ · t² / q`, `t = Σ_i ψ_i e_i(D)`, `q = ⟨ψ, ψ⟩ ≠ 0`.

This file turns that shape into statements about the Gross point.

* `mul_eq_zero_iff_of_gross_formula`: **`L(f, 1) · L(f ⊗ χ_D, 1) = 0 ⟺ t = 0`**, i.e. `e(D)` lies on
  the hyperplane `ψ^⊥` (`Simplex.hyperplane`);
* `eq_zero_iff_of_gross_formula`: with `L(f, 1) ≠ 0`, **`L(f ⊗ χ_D, 1) = 0 ⟺ t = 0`**;
* `twist_eq_zero_iff_mem_eisLine_of_fin_two`: for two classes, `ψ ≠ 0` of degree zero and
  `L(f, 1) ≠ 0`: **`L(f ⊗ χ_D, 1) = 0 ⟺ e(D)` lies on the equilibrium line**;
* `grossPoint_eq_half_smul`, `simplexPoint_eq_grossPoint_div`: the corpus's Gross point
  `c_D = (e_i/2w_i)_i` (`GrossPrime.grossPoint`) and the point `μ(e)` of the simplex are the same
  measure, normalised differently;
* `simplexPoint_eq_equilibrium_iff_of_nat`, `simplexPoint_eq_single_of_nat`: the simplex statements
  for natural-number weights and embedding numbers;
* `fixed_of_comp_eq_of_single`: a Gross point supported on one class `c`, invariant under a
  permutation `σ`, forces `σ c = c`: pure vertices sit on fixed classes;
* `wpair_eis`, `wpair_add_eis`: in the corpus's height pairing `⟨u, v⟩ = Σ_i w_i u_i v_i`
  (`GrossPrime.wpair`), the Eisenstein vector `(1/w_i)_i` is orthogonal to every `ψ` of degree zero,
  so `⟨ψ, c_D⟩` is unchanged by moving `c_D` along it.

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),
Prop. 11.2 and Cor. 11.6; J.-L. Waldspurger (1981). No novelty is claimed.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Simplex

open TauTrack.Corners.Trace TauTrack.GrossPrime TauTrack.GrossZagier.RankinSelbergOne
open Matrix

variable {N : ℕ} [NeZero N]

/-! ### The central values from the amplitude -/

/-- **Gross's formula decides the vanishing of `L(f, 1) · L(f ⊗ χ_D, 1)` by the amplitude.** -/
theorem mul_eq_zero_iff_of_gross_formula {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} (hf : f ≠ 0)
    {D : ℤ} (hD : D ≠ 0) {a b : ℂ} {t q : ℚ} (hq : q ≠ 0)
    (h : (Real.sqrt (D.natAbs : ℝ) : ℂ) * a * b =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        ((t ^ 2 / q : ℚ) : ℂ)) :
    a * b = 0 ↔ t = 0 := by
  have hs : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact Real.sqrt_ne_zero'.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD)
  have hP : peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) ≠ 0 :=
    (TauTrack.GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos hf).1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hC : 2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hpi)) hP
  have hab : a * b = 0 ↔ (Real.sqrt (D.natAbs : ℝ) : ℂ) * a * b = 0 := by
    rw [mul_assoc]
    exact ⟨fun h0 ↦ by rw [h0, mul_zero], fun h0 ↦ (mul_eq_zero.mp h0).resolve_left hs⟩
  rw [hab, h, mul_eq_zero, or_iff_right hC]
  constructor
  · intro h0
    have h0' : (t ^ 2 / q : ℚ) = 0 := by exact_mod_cast h0
    rcases div_eq_zero_iff.mp h0' with h1 | h1
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    · exact absurd h1 hq
  · rintro rfl
    simp

/-- **With `L(f, 1) ≠ 0`, Gross's formula decides `L(f ⊗ χ_D, 1) = 0` by the amplitude.** -/
theorem eq_zero_iff_of_gross_formula {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} (hf : f ≠ 0)
    {D : ℤ} (hD : D ≠ 0) {a b : ℂ} {t q : ℚ} (hq : q ≠ 0) (ha : a ≠ 0)
    (h : (Real.sqrt (D.natAbs : ℝ) : ℂ) * a * b =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        ((t ^ 2 / q : ℚ) : ℂ)) :
    b = 0 ↔ t = 0 := by
  rw [← mul_eq_zero_iff_of_gross_formula hf hD hq h, mul_eq_zero, or_iff_right ha]

/-- **Two classes: the central value of the twist vanishes exactly at the equilibrium.** If
`ψ : Fin 2 → ℤ` is nonzero of degree zero, `L(f, 1) ≠ 0`, and Gross's formula holds with amplitude
`Σ_i ψ_i e_i`, then `L(f ⊗ χ_D, 1) = 0 ⟺ (e_i)_i` lies on the equilibrium line. -/
theorem twist_eq_zero_iff_mem_eisLine_of_fin_two {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}
    (hf : f ≠ 0) {D : ℤ} (hD : D ≠ 0) {a b : ℂ} {q : ℚ} (hq : q ≠ 0) (ha : a ≠ 0)
    {ψ : Fin 2 → ℤ} (hψ : ψ 0 + ψ 1 = 0) (hψ0 : ψ ≠ 0) (e : Fin 2 → ℕ)
    (h : (Real.sqrt (D.natAbs : ℝ) : ℂ) * a * b =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((∑ i, (ψ i : ℚ) * e i) ^ 2 / q : ℚ) : ℂ)) :
    b = 0 ↔ (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 2 → ℚ)) := by
  rw [eq_zero_iff_of_gross_formula hf hD hq ha h]
  have hdeg : (fun i ↦ (ψ i : ℚ)) ∈ (degZero : Submodule ℚ (Fin 2 → ℚ)) := by
    rw [mem_degZero, Fin.sum_univ_two]
    exact_mod_cast hψ
  have hne : (fun i ↦ (ψ i : ℚ)) ≠ 0 := by
    intro h0
    apply hψ0
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply, Int.cast_eq_zero] at this
    exact this
  exact dotProduct_eq_zero_iff_of_fin_two hdeg hne _

/-! ### The corpus's Gross point -/

/-- `c_D = (e_i / 2w_i)_i = ½ (e_i/w_i)_i`. -/
theorem grossPoint_eq_half_smul {ι : Type*} (w e : ι → ℕ) :
    grossPoint w e = (1 / 2 : ℚ) • fun i ↦ (e i : ℚ) / w i := by
  funext i
  simp only [grossPoint, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne (w i : ℚ) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- **The point of the simplex is the normalised Gross point**: `μ(e)_i = c_i / Σ_j c_j`. -/
theorem simplexPoint_eq_grossPoint_div {ι : Type*} [Fintype ι] (w e : ι → ℕ) :
    simplexPoint (fun i ↦ (w i : ℚ)) (fun i ↦ (e i : ℚ)) =
      fun i ↦ grossPoint w e i / ∑ j, grossPoint w e j := by
  funext i
  simp only [simplexPoint, massForm_apply, grossPoint_eq_half_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  rcases eq_or_ne (∑ j, (e j : ℚ) / w j) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- The Eisenstein vector `(1/w_i)_i` in Gross-point coordinates is orthogonal, for the height
pairing `⟨u, v⟩ = Σ_i w_i u_i v_i`, to every `ψ` of degree zero. -/
theorem wpair_eis {ι : Type*} [Fintype ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) {ψ : ι → ℚ}
    (hψ : ψ ∈ (degZero : Submodule ℚ (ι → ℚ))) : wpair w ψ (fun i ↦ 1 / (w i : ℚ)) = 0 := by
  rw [mem_degZero] at hψ
  rw [← hψ, wpair]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : (w i : ℚ) ≠ 0 := by exact_mod_cast (hw i).ne'
  field_simp

/-- **`⟨ψ, c⟩` is unchanged by moving `c` along the Eisenstein vector.** -/
theorem wpair_add_eis {ι : Type*} [Fintype ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) {ψ : ι → ℚ}
    (hψ : ψ ∈ (degZero : Submodule ℚ (ι → ℚ))) (c : ι → ℚ) (s : ℚ) :
    wpair w ψ (c + s • fun i ↦ 1 / (w i : ℚ)) = wpair w ψ c := by
  have h := wpair_eis hw hψ
  simp only [wpair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib] at h ⊢
  have : ∑ i, (w i : ℚ) * ψ i * (s * (1 / (w i : ℚ))) = s * ∑ i, (w i : ℚ) * ψ i * (1 / (w i : ℚ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [this, h, mul_zero, add_zero]

/-! ### Natural-number weights and embedding numbers -/

theorem massForm_natCast_ne_zero {ι : Type*} [Fintype ι] {w e : ι → ℕ} (hw : ∀ i, 0 < w i)
    (he : e ≠ 0) : massForm (fun i ↦ (w i : ℚ)) (fun i ↦ (e i : ℚ)) ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp he
  rw [massForm_apply]
  refine (Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i₀, Finset.mem_univ _, ?_⟩).ne'
  have h1 : (0 : ℚ) < e i₀ := by exact_mod_cast Nat.pos_of_ne_zero hi₀
  have h2 : (0 : ℚ) < w i₀ := by exact_mod_cast hw i₀
  positivity

/-- **The Gross point of a nonzero embedding vector is at the equilibrium exactly when the vector
lies on the equilibrium line.** -/
theorem simplexPoint_eq_equilibrium_iff_of_nat {ι : Type*} [Fintype ι] [Nonempty ι]
    {w e : ι → ℕ} (hw : ∀ i, 0 < w i) (he : e ≠ 0) :
    simplexPoint (fun i ↦ (w i : ℚ)) (fun i ↦ (e i : ℚ)) = equilibrium (fun i ↦ (w i : ℚ)) ↔
      (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (ι → ℚ)) := by
  have hw' : ∀ i, (w i : ℚ) ≠ 0 := fun i ↦ by exact_mod_cast (hw i).ne'
  have h1 : (fun _ : ι ↦ (1 : ℕ)) ≠ 0 := fun h ↦ by
    have := congrFun h (Classical.arbitrary ι)
    simp at this
  have hM := massForm_natCast_ne_zero hw h1
  simp only [Nat.cast_one] at hM
  exact simplexPoint_eq_equilibrium_iff hw' (massForm_natCast_ne_zero hw he) hM

/-- **A Gross point supported on one class is the vertex of that class** (natural numbers). -/
theorem simplexPoint_eq_single_of_nat {ι : Type*} [Fintype ι] [DecidableEq ι] (w e : ι → ℕ)
    (c : ι) (hwc : 0 < w c) (hsupp : ∀ i, i ≠ c → e i = 0) (hc : e c ≠ 0) :
    simplexPoint (fun i ↦ (w i : ℚ)) (fun i ↦ (e i : ℚ)) = Pi.single c 1 :=
  simplexPoint_eq_single c (by exact_mod_cast hwc.ne') (fun i hi ↦ by simp [hsupp i hi])
    (by exact_mod_cast hc)

/-! ### Integer coordinates -/

/-- An integer vector of degree zero is a rational vector of degree zero. -/
theorem intCast_mem_degZero {ι : Type*} [Fintype ι] {ψ : ι → ℤ} (h : ∑ i, ψ i = 0) :
    (fun i ↦ (ψ i : ℚ)) ∈ (degZero : Submodule ℚ (ι → ℚ)) := by
  rw [mem_degZero]
  exact_mod_cast h

/-- The equilibrium line on natural-number vectors: the constant vectors. -/
theorem natCast_mem_eisLine_iff {ι : Type*} (e : ι → ℕ) :
    (fun i ↦ (e i : ℚ)) ∈ (eisLine : Submodule ℚ (ι → ℚ)) ↔ ∀ i j, e i = e j := by
  rw [mem_eisLine_iff_forall_eq]
  exact forall₂_congr fun i j ↦ Nat.cast_inj

/-- The hyperplane `ψ^⊥` on integer data: `Σ_i ψ_i e_i = 0` in `ℤ`. -/
theorem natCast_mem_hyperplane_iff {ι : Type*} [Fintype ι] (ψ : ι → ℤ) (e : ι → ℕ) :
    (fun i ↦ (e i : ℚ)) ∈ hyperplane (fun i ↦ (ψ i : ℚ)) ↔ ∑ i, ψ i * (e i : ℤ) = 0 := by
  rw [mem_hyperplane, dotProduct]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- **A pure vertex is a fixed class of any symmetry of `e`**: if `e ∘ σ = e` and `e` is supported
on the single class `c`, then `σ c = c`. -/
theorem fixed_of_comp_eq_of_single {ι : Type*} {e : ι → ℕ} {σ : ι → ι} (hσ : e ∘ σ = e) (c : ι)
    (hsupp : ∀ i, i ≠ c → e i = 0) (hc : e c ≠ 0) : σ c = c := by
  by_contra h
  have h1 := congrFun hσ c
  simp only [Function.comp_apply] at h1
  rw [hsupp _ h] at h1
  exact hc h1.symm

end TauTrack.Corners.Simplex
