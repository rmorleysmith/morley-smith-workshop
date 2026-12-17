/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Simplex.GrossLine
import TauTrack.GrossPrime.Agree
import TauTrack.S52.Hecke37

/-!
# Level 37: the equilibrium line is cut out by both newforms

At level `37` the definite quaternion algebra has three classes of maximal orders, all with
`w_i = 1`, and `S₂(Γ₀(37))` is spanned by the two rational newforms `37a` (rank one,
`L(37a, 1) = 0`) and `37b` (rank zero, `L(37b, 1) ≠ 0`). Their Brandt eigenvectors are
`ψ_a = (0, 1, −1)` and `ψ_b = (2, −1, −1)` (`GrossPrime.psi37b`), and the corpus's Gross point is
`e(D) = (e_A(D), e_C(D), e_C(D))` (`GrossPrime.emb37`): the orders `O_B` and `O_C` are conjugate, so
the transposition `σ = (1 2)` of the classes fixes every `e(D)`.

* `eisLine_eq_hyperplane_inf_37`: **the equilibrium line is `ψ_a^⊥ ∩ ψ_b^⊥`.**
* `emb37_mem_hyperplane_37a`, `emb37_comp_swap`: `e(D) ∈ ψ_a^⊥` and `e(D) ∘ σ = e(D)` for every `D`.
* `mul_eq_zero_iff_mem_hyperplane_37b`: **`L(37b, 1)·L(37b ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ_b^⊥`**, for every
  negative fundamental `D` inert at `37`, unconditionally (from the corpus's
  `GrossDefiniteFormula.gross_definite_formula_37b`).
* `twist_eq_zero_iff_equilibrium_37b`: **`L(37b ⊗ χ_D, 1) = 0 ⟺ e(D)` lies on the equilibrium
  line**, for every such `D`, unconditionally.
* `mul_eq_zero_iff_mem_hyperplane_37a`: `L(37a, 1)·L(37a ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ_a^⊥` (both sides
  hold for every `D`).
* `equilibrium_iff_both_newforms_37`: **`e(D)` lies on the equilibrium line if and only if
  `L(g, 1)·L(g ⊗ χ_D, 1) = 0` for both newforms `g = 37a, 37b`.**
* `twist_eq_zero_37b_m23`, `_m31`, `_m59`: the instances `e(−23) = e(−31) = e(−59) = (2, 2, 2)`, so
  `L(37b ⊗ χ_D, 1) = 0` there (the corpus's tables `GrossZagier.embA_eq`, `embC_eq`).

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),
Prop. 11.2 and the example of `37` in §§11–12; J.-L. Waldspurger (1981). No novelty is claimed.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Simplex.Q37

open TauTrack.Corners.Trace TauTrack.Corners.Simplex TauTrack.GrossPrime TauTrack.GrossZagier
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.S52 (cusp37a cusp37b)

/-- The `37a` line `ψ_a = (0, 1, −1)`. -/
def psi37a : Fin 3 → ℤ := ![0, 1, -1]

theorem psi37a_deg : (fun i ↦ (psi37a i : ℚ)) ∈ (degZero : Submodule ℚ (Fin 3 → ℚ)) :=
  intCast_mem_degZero (by decide)

theorem psi37b_deg : (fun i ↦ (psi37b i : ℚ)) ∈ (degZero : Submodule ℚ (Fin 3 → ℚ)) :=
  intCast_mem_degZero (by decide)

/-- **The equilibrium line at 37 is the intersection of the two newform hyperplanes.** -/
theorem eisLine_eq_hyperplane_inf_37 :
    (eisLine : Submodule ℚ (Fin 3 → ℚ)) =
      hyperplane (fun i ↦ (psi37a i : ℚ)) ⊓ hyperplane (fun i ↦ (psi37b i : ℚ)) := by
  ext x
  rw [Submodule.mem_inf, mem_hyperplane, mem_hyperplane, mem_eisLine_iff_forall_eq]
  simp only [dotProduct, Fin.sum_univ_three, psi37a, psi37b]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  constructor
  · intro h
    have h01 := h 0 1
    have h12 := h 1 2
    constructor <;> linarith
  · rintro ⟨ha, hb⟩ i j
    have h12 : x 1 = x 2 := by linarith
    have h01 : x 0 = x 1 := by linarith
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith

/-- **`e(D)` lies on the `37a` hyperplane for every `D`.** -/
theorem emb37_mem_hyperplane_37a (D : ℤ) :
    (fun i ↦ (emb37 D i : ℚ)) ∈ hyperplane (fun i ↦ (psi37a i : ℚ)) := by
  rw [natCast_mem_hyperplane_iff]
  simp [Fin.sum_univ_three, psi37a, emb37]

/-- **The transposition `(1 2)` of the classes fixes `e(D)`** (`O_B ≅ O_C`). -/
theorem emb37_comp_swap (D : ℤ) : emb37 D ∘ Equiv.swap (1 : Fin 3) 2 = emb37 D := by
  funext i
  fin_cases i <;> rfl

/-- `e(D)` lies on the equilibrium line iff `m_D = e_A(D) − e_C(D) = 0`. -/
theorem emb37_mem_eisLine_iff (D : ℤ) :
    (fun i ↦ (emb37 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 3 → ℚ)) ↔ grossM D = 0 := by
  rw [natCast_mem_eisLine_iff, grossM, sub_eq_zero, Nat.cast_inj]
  constructor
  · intro h
    exact h 0 1
  · intro h i j
    fin_cases i <;> fin_cases j <;> simp [emb37, h]

/-- `e(D) ∈ ψ_b^⊥` iff `m_D = 0`. -/
theorem emb37_mem_hyperplane_37b_iff (D : ℤ) :
    (fun i ↦ (emb37 D i : ℚ)) ∈ hyperplane (fun i ↦ (psi37b i : ℚ)) ↔ grossM D = 0 := by
  rw [natCast_mem_hyperplane_iff, grossM]
  simp only [Fin.sum_univ_three, psi37b, emb37, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  omega

/-- **Central vanishing for `37b` is the `37b` hyperplane**, for every negative fundamental `D`
inert at `37`, unconditionally. -/
theorem mul_eq_zero_iff_mem_hyperplane_37b {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos cusp37b 1 * ModularForm.L two_pos (twistChiD 37 hD_fund cusp37b) 1 = 0 ↔
      (fun i ↦ (emb37 D i : ℚ)) ∈ hyperplane (fun i ↦ (psi37b i : ℚ)) := by
  have h := gross_definite_formula_37b hD_neg hD_fund hχ
  have h' : (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp37b 1 *
      ModularForm.L two_pos (twistChiD 37 hD_fund cusp37b) 1 =
        2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp37b (CuspForm.toModularFormₗ cusp37b) *
          (((((2 * grossM D : ℤ) : ℚ)) ^ 2 / 6 : ℚ) : ℂ) := by
    rw [h]
    push_cast
    ring
  rw [mul_eq_zero_iff_of_gross_formula cusp37b_ne_zero hD_neg.ne (by norm_num) h',
    emb37_mem_hyperplane_37b_iff]
  push_cast
  constructor
  · intro h0
    have : (grossM D : ℚ) = 0 := by linarith
    exact_mod_cast this
  · intro h0
    rw [h0]
    simp

/-- **Central vanishing of the `37b` twist is equilibrium**: for every negative fundamental `D`
inert at `37`, `L(37b ⊗ χ_D, 1) = 0` iff `e(D)` lies on the equilibrium line. Unconditional. -/
theorem twist_eq_zero_iff_equilibrium_37b {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 37 hD_fund cusp37b) 1 = 0 ↔
      (fun i ↦ (emb37 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 3 → ℚ)) := by
  rw [emb37_mem_eisLine_iff, ← emb37_mem_hyperplane_37b_iff,
    ← mul_eq_zero_iff_mem_hyperplane_37b hD_neg hD_fund hχ, mul_eq_zero,
    or_iff_right L_cusp37b_one_ne_zero]

/-- `L(37a, 1) = 0` (the corpus's `S52.L_cusp37a_one`). -/
theorem L_cusp37a_one_eq_zero' : ModularForm.L two_pos cusp37a 1 = 0 := TauTrack.S52.L_cusp37a_one

/-- **Central vanishing for `37a` is the `37a` hyperplane**: both sides hold for every `D`
(`L(37a, 1) = 0`, and `e(D) ∈ ψ_a^⊥` by the symmetry `O_B ≅ O_C`). -/
theorem mul_eq_zero_iff_mem_hyperplane_37a {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) :
    ModularForm.L two_pos cusp37a 1 * ModularForm.L two_pos (twistChiD 37 hD_fund cusp37a) 1 = 0 ↔
      (fun i ↦ (emb37 D i : ℚ)) ∈ hyperplane (fun i ↦ (psi37a i : ℚ)) := by
  rw [L_cusp37a_one_eq_zero', zero_mul]
  exact ⟨fun _ ↦ emb37_mem_hyperplane_37a D, fun _ ↦ rfl⟩

/-- **The equilibrium at 37 is cut out by both newforms**: for every negative fundamental `D`
inert at `37`, `e(D)` lies on the equilibrium line iff `L(g, 1)·L(g ⊗ χ_D, 1) = 0` for both
newforms `g = 37a, 37b` of level `37`. -/
theorem equilibrium_iff_both_newforms_37 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (fun i ↦ (emb37 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 3 → ℚ)) ↔
      (ModularForm.L two_pos cusp37a 1 * ModularForm.L two_pos (twistChiD 37 hD_fund cusp37a) 1 = 0 ∧
        ModularForm.L two_pos cusp37b 1 *
          ModularForm.L two_pos (twistChiD 37 hD_fund cusp37b) 1 = 0) := by
  rw [mul_eq_zero_iff_mem_hyperplane_37a hD_fund,
    mul_eq_zero_iff_mem_hyperplane_37b hD_neg hD_fund hχ, eisLine_eq_hyperplane_inf_37,
    Submodule.mem_inf]

/-! ### Instances: `e(D) = (2, 2, 2)` at `D = −23, −31, −59` -/

/-- `χ_D(37) = −1` when `D` is not a square modulo `37` (quadratic reciprocity in the corpus's
normalisation of `χ_D`). -/
theorem chiD_37_of_not_isSquare {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hnsq : ¬IsSquare (D : ZMod 37)) : chiD hD (37 : ZMod D.natAbs) = -1 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have hcast : (37 : ZMod D.natAbs) = (((37 : ℕ) : ℤ) : ZMod D.natAbs) := by norm_num
  rw [hcast, chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym hD
      (by decide : Odd 37),
    ← jacobiSym.legendreSym.to_jacobiSym]
  have hj : legendreSym 37 D = -1 := (legendreSym.eq_neg_one_iff 37).mpr hnsq
  rw [hj]
  norm_num

instance : NeZero (-(23 : ℤ)).natAbs := ⟨by decide⟩
instance : NeZero (-(31 : ℤ)).natAbs := ⟨by decide⟩
instance : NeZero (-(59 : ℤ)).natAbs := ⟨by decide⟩

theorem isFundamentalDiscr_m23 : Int.IsFundamentalDiscr (-(23 : ℤ)) :=
  TauTrack.S75.TwistFricke.isFundamentalDiscr_neg (t := 23) (by decide)
    (by decide : Nat.Prime 23).squarefree

theorem isFundamentalDiscr_m31 : Int.IsFundamentalDiscr (-(31 : ℤ)) :=
  TauTrack.S75.TwistFricke.isFundamentalDiscr_neg (t := 31) (by decide)
    (by decide : Nat.Prime 31).squarefree

theorem isFundamentalDiscr_m59 : Int.IsFundamentalDiscr (-(59 : ℤ)) :=
  TauTrack.S75.TwistFricke.isFundamentalDiscr_neg (t := 59) (by decide)
    (by decide : Nat.Prime 59).squarefree

theorem emb37_m23 : emb37 (-23) = ![2, 2, 2] := by
  have hA : embA (-23) = 2 := (embA_eq (n := 23) (by norm_num) (by norm_num)).trans (by decide)
  have hC : embC (-23) = 2 := (embC_eq (n := 23) (by norm_num) (by norm_num)).trans (by decide)
  simp [emb37, hA, hC]

theorem emb37_m31 : emb37 (-31) = ![2, 2, 2] := by
  have hA : embA (-31) = 2 := (embA_eq (n := 31) (by norm_num) (by norm_num)).trans (by decide)
  have hC : embC (-31) = 2 := (embC_eq (n := 31) (by norm_num) (by norm_num)).trans (by decide)
  simp [emb37, hA, hC]

theorem emb37_m59 : emb37 (-59) = ![2, 2, 2] := by
  have hA : embA (-59) = 2 := (embA_eq (n := 59) (by norm_num) (by norm_num)).trans (by decide)
  have hC : embC (-59) = 2 := (embC_eq (n := 59) (by norm_num) (by norm_num)).trans (by decide)
  simp [emb37, hA, hC]

theorem equilibrium_of_eq_two {D : ℤ} (h : emb37 D = ![2, 2, 2]) :
    (fun i ↦ (emb37 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 3 → ℚ)) := by
  rw [natCast_mem_eisLine_iff, h]
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **`L(37b ⊗ χ_{−23}, 1) = 0`**: `e(−23) = (2, 2, 2)` is at the equilibrium. -/
theorem twist_eq_zero_37b_m23 :
    ModularForm.L two_pos (twistChiD 37 isFundamentalDiscr_m23 cusp37b) 1 = 0 :=
  (twist_eq_zero_iff_equilibrium_37b (by norm_num) isFundamentalDiscr_m23
    (chiD_37_of_not_isSquare _ (by decide))).mpr (equilibrium_of_eq_two emb37_m23)

/-- **`L(37b ⊗ χ_{−31}, 1) = 0`**: `e(−31) = (2, 2, 2)` is at the equilibrium. -/
theorem twist_eq_zero_37b_m31 :
    ModularForm.L two_pos (twistChiD 37 isFundamentalDiscr_m31 cusp37b) 1 = 0 :=
  (twist_eq_zero_iff_equilibrium_37b (by norm_num) isFundamentalDiscr_m31
    (chiD_37_of_not_isSquare _ (by decide))).mpr (equilibrium_of_eq_two emb37_m31)

/-- **`L(37b ⊗ χ_{−59}, 1) = 0`**: `e(−59) = (2, 2, 2)` is at the equilibrium. -/
theorem twist_eq_zero_37b_m59 :
    ModularForm.L two_pos (twistChiD 37 isFundamentalDiscr_m59 cusp37b) 1 = 0 :=
  (twist_eq_zero_iff_equilibrium_37b (by norm_num) isFundamentalDiscr_m59
    (chiD_37_of_not_isSquare _ (by decide))).mpr (equilibrium_of_eq_two emb37_m59)

end TauTrack.Corners.Simplex.Q37
