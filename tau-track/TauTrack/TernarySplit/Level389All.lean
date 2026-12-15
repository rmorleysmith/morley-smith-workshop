import TauTrack.TernarySplit.Level389AllSpec
import TauTrack.TernarySplit.Level389Bilinear
import TauTrack.TernarySplit.Level389Row0

/-!
# 389a1: the Böcherer sums over all 33 × 33 classes

The statements of `Level389Bilinear.lean` (over the 22 classes with `φ ≠ 0`) and
`Level389Row0.lean` (the row of `I_0 = O_0`), for all 33 rows and columns, with the lattices
`latAll389 i j = I_i⁻¹ I_j` and the gluings `glueAll389 i j` of `Level389AllSpec.lean`
(the 275 pairs missing from `Level389Pair*`, `Level389Row0*` are in `Level389AllPair*`; every
gluing is the quaternionic one, `qglueAll389_toTernaryGlue`).

* `bocherer389All_row`: **for every class `i` (also those with `φ_i = 0`) and every `D < 0`,
  `Σ_j (φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0`**;
* `bocherer389All_bilinear`: `Σ_{i,j} x_i (φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0` for every `x : Fin 33 → ℚ`;
* `bocherer389All`: `Σ_{i,j} (φ_i/w_i)(φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0`.
* `pairLattice389_eq`, `pairGlue389_eq`, `idealLattice389_eq`, `idealGlue389_eq`: the tables of
  `Level389Bilinear.lean` and `Level389Row0.lean` are restrictions of the 33 × 33 tables, so their
  lattices are the quaternion lattices `I_i⁻¹ I_j` (`latt_qglueAll389`, `leftOrder_qglueAll389`,
  `rightOrder_qglueAll389`).

The proof of each row is that of `Level389Bilinear.bocherer389_row`: the first ternary form `S_i` is
shared along the row and `Σ_j (φ_j/w_j) R_{S_j}(n) = 0` (Gross's relation,
`Gross389.grossRelation389_classes`), so `TernaryGlue.sum_orbitalSum_eq_zero` applies.

Classical links (recalled): B. Gross (1987); S. Böcherer and R. Schulze-Pillot (1991, 1997).
-/

open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.Gross389
open TauTrack.GrossZagier.PrimeLevelDuality

/-- **Every row vanishes**: for every class `i` and every `D < 0`,
`Σ_j (φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0`. -/
theorem bocherer389All_row (i : Fin 33) {D : ℤ} (hD : D < 0) :
    ∑ j, (phi389 j : ℚ) / w389 j * orbitalSum (latAll389 i j).G D = 0 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ D = -(m : ℤ) := ⟨D.natAbs, by omega, by omega⟩
  have h := TernaryGlue.sum_orbitalSum_eq_zero (glueAll389 i) (fun j ↦ (phi389 j : ℚ) / w389 j)
    (q := 389) (fun j ↦ (glueAll389_spec i j).1) (R (S389 i))
    (fun j n ↦ by rw [(glueAll389_spec i j).2.1])
    (fun n ↦ by simp_rw [fun j ↦ (glueAll389_spec i j).2.2.1]; exact grossRelation389_classes n) hm
  simpa only [fun j ↦ (glueAll389_spec i j).2.2.2] using h

/-- **The bilinear sums vanish** over all 33 × 33 classes. -/
theorem bocherer389All_bilinear (x : Fin 33 → ℚ) {D : ℤ} (hD : D < 0) :
    ∑ i, ∑ j, x i * ((phi389 j : ℚ) / w389 j) * orbitalSum (latAll389 i j).G D = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, bocherer389All_row i hD, mul_zero]

/-- **The Böcherer sums of `Σ_{i,j} (φ_i φ_j / w_i w_j) θ⁽²⁾_{I_i⁻¹ I_j}` vanish**, the sum over all
33 × 33 classes. -/
theorem bocherer389All {D : ℤ} (hD : D < 0) :
    ∑ i, ∑ j, ((phi389 i : ℚ) / w389 i) * ((phi389 j : ℚ) / w389 j) *
      orbitalSum (latAll389 i j).G D = 0 :=
  bocherer389All_bilinear (fun i ↦ (phi389 i : ℚ) / w389 i) hD

set_option maxRecDepth 20000 in
/-- The lattices of `Level389Bilinear.lean` are those of the 33 × 33 table. -/
theorem pairLattice389_eq (s t : Fin 22) :
    pairLattice389 s t = latAll389 (supp389 s) (supp389 t) := by
  fin_cases s <;> fin_cases t <;> rfl

set_option maxRecDepth 20000 in
/-- The gluings of `Level389Bilinear.lean` are those of the 33 × 33 table. -/
theorem pairGlue389_eq (s t : Fin 22) :
    pairGlue389 s t = glueAll389 (supp389 s) (supp389 t) := by
  fin_cases s <;> fin_cases t <;> rfl

set_option maxRecDepth 20000 in
/-- The lattices of `Level389Row0.lean` are the row `0` of the 33 × 33 table. -/
theorem idealLattice389_eq (j : Fin 33) : idealLattice389 j = latAll389 0 j := by
  fin_cases j <;> rfl

set_option maxRecDepth 20000 in
/-- The gluings of `Level389Row0.lean` are the row `0` of the 33 × 33 table. -/
theorem idealGlue389_eq (j : Fin 33) : idealGlue389 j = glueAll389 0 j := by
  fin_cases j <;> rfl

end TauTrack.TernarySplit.Level389
