import TauTrack.MassFormula.ClassList
import TauTrack.TernarySplit.Q11System

/-!
# Level 11: the class list of `B_{11,∞}` as a `ClassList`

The two left `O_0`-ideals `I_0 = O_0`, `I_1` of `Q11Orders.lean` (`O_0` is Pizer's maximal order,
`order11_zero_eq_pizer`) form a `MassFormula.ClassList 11 (-1) (-11) 2`. Hence:

* `natCard_idealsOfNorm11`: the number of integral left `O_0`-ideals of reduced norm `m` in the class
  of `I_j` is `B(m)_0j = r_0j(2m)/(2 w_j)`;
* `eq_of_rmul_eq11`: the classes of `I_0` and `I_1` are distinct;
* `sum_natCard_idealsOfNorm11`: the two classes contain `σ₁⁽¹¹⁾(m)` integral ideals of norm `m`.

Classical (recalled): Eichler (1955), Pizer (1980), Gross (1987, §1). No novelty is claimed.
-/

open Quaternion

namespace TauTrack.MassFormula.Level11

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.TernarySplit.Q11 TauTrack.TernarySplit.ThetaBrandt

theorem toAddSubgroup_order11 (i : Fin 2) : (order11 i).toAddSubgroup = latt (ordB11 i) :=
  SetLike.coe_injective (coe_order11 i)

theorem idB11_zero : idB11 0 = ordB11 0 := by
  have h1 : IM11 0 = OM11 0 := by decide
  have h2 : dI11 0 = dO11 0 := by decide
  funext r
  simp only [idB11, ordB11, h1, h2]

theorem ideal11_zero : ideal11 0 = (order11 0).toAddSubgroup := by
  rw [toAddSubgroup_order11, ideal11, idB11_zero]

theorem n_qglueAll11_zero (j : Fin 2) : (qglueAll11 0 j).n = nI11 j := by
  fin_cases j <;> simp [qglueAll11, qglueUp11, qglueUp11Row_0, qglue11_0_0, qglue11_0_1,
    QuatGlue.ofZ, nI11]

theorem r2_one11 (i j : Fin 2) (hij : i ≠ j) : r2 (qglueAll11 i j).L 1 = 0 := by
  rw [qglueAll11_L, rep_latAll11 i j (by norm_num), sh_one11,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

theorem row_sum11 (m : ℕ) (hm : 0 < m) :
    ∑ j, (r2 (qglueAll11 0 j).L m : ℚ) / (2 * w11 j) = sigmaN 11 m := by
  have h := ThetaBrandtData.rowSum prime_11 rowCheck11 0 m
  simp only [ThetaBrandtData.bQ, thetaData11, eisCoeffN, hm.ne', ↓reduceIte] at h
  simp only [qglueAll11_L, h]
  ring

/-- **The class list at level 11.** -/
noncomputable def classList11 : ClassList 11 (-1) (-11) 2 where
  O := order11
  I := ideal11
  nI := nI11
  s := sI11
  w := w11
  glue := qglueAll11
  hc₁ := by norm_num
  hc₃ := by norm_num
  s_mul i := by
    have : (nI11 i : ℚ) ≠ 0 := by exact_mod_cast nI11_ne i
    rw [sI11]
    push_cast
    exact one_div_mul_cancel this
  I_zero := ideal11_zero
  star_mem i _ hx := star_mem_order11 i hx
  left_mul i o ho y hy := by
    rw [← SetLike.mem_coe, ← leftOrder_ideal11 i] at ho
    exact ho y hy
  right_order i := (rightOrder_ideal11 i).symm
  mul_star i y hy y' hy' := by
    have := ideal_mul_star_mem11 i hy hy'
    rwa [← toAddSubgroup_order11] at this
  star_mul i y hy y' hy' := by
    have := star_ideal_mul_mem11 i hy hy'
    rwa [← toAddSubgroup_order11] at this
  one_mem := one_mem_star_ideal11
  latt_glue := latt_qglueAll11
  n_glue_zero := n_qglueAll11_zero
  n_glue_diag := qglueAll11_n_diag
  card_units := card_units_order11
  w_pos := wSys11_pos
  r2_one := r2_one11
  row_sum := row_sum11

/-- **The shared lemma at level 11.** -/
theorem natCard_idealsOfNorm11 (j : Fin 2) {m : ℕ} (hm : 0 < m) :
    (Nat.card (classList11.idealsOfNorm j m) : ℚ) = (r2 (latAll11 0 j) m : ℚ) / (2 * w11 j) := by
  rw [classList11.natCard_idealsOfNorm j hm, ← qglueAll11_L]
  rfl

/-- **The listed classes are distinct at level 11.** -/
theorem eq_of_rmul_eq11 {i j : Fin 2} {α β : Q11.B11} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : rmul (ideal11 i) α = rmul (ideal11 j) β) : i = j :=
  classList11.eq_of_rmul_eq hα hβ h

theorem sum_natCard_idealsOfNorm11 {m : ℕ} (hm : 0 < m) :
    ∑ j, (Nat.card (classList11.idealsOfNorm j m) : ℚ) = sigmaN 11 m :=
  classList11.sum_natCard_idealsOfNorm hm

end TauTrack.MassFormula.Level11
