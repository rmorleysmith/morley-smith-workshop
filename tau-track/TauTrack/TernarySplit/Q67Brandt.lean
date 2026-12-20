module

public import TauTrack.TernarySplit.Q67Spec
public import TauTrack.TernarySplit.Q67ThetaTable
public import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 67: unit groups and Brandt matrices

Let `O_0, …, O_5` be the orders of `Q67Orders.lean` (the right orders of the ideals
`I_0, …, I_5` of `O_0`), `L_ij = latAll67 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q67Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w67`.

* `rep_latAll67`: `r_ij(2m)` for `m ≤ 11` (Sturm's bound), from the theta table.
* `card_units_order67`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass67`: `Σ_i 1/w_i = (67 − 1)/12`; `mass_units67`: `Σ_i 2/#O_i^× = (67 − 1)/12`.
* `brandt67 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt67_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 67 by
`scripts/numerics/ternary_split/gen_quat.py 67`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 6 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q67

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 11`, for all `i, j`. -/
def shAll67 (i j : Fin 6) : List ℕ := if i ≤ j then shUp67 i j else shUp67 j i

theorem agreeAll67 (i j : Fin 6) : AgreeTo 11 (thetaZ (latAll67 i j)) (zN (shAll67 i j)) := by
  unfold latAll67 shAll67
  split_ifs with h
  · exact agreeUp67 i j h
  · exact agreeUp67 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 11`**, from the theta table. -/
theorem rep_latAll67 (i j : Fin 6) {m : ℕ} (hm : m ≤ 11) :
    r2 (latAll67 i j) m = (shAll67 i j).getD m 0 := by
  have h := agreeAll67 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll67_n_diag (i : Fin 6) : (qglueAll67 i i).n = 1 := by
  simp only [qglueAll67, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag67 : ∀ i : Fin 6, (shAll67 i i).getD 1 0 = 2 * w67 i := by
  decide +kernel

theorem w67_pos (j : Fin 6) : 0 < w67 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order67 (i : Fin 6) : Nat.card (order67 i)ˣ = 2 * w67 i := by
  have hl := latt_qglueAll67 i i
  rw [min_self, unitOrder67_eq] at hl
  have hO : (order67 i : Set B67) = Set.range (ofCoord (qglueAll67 i i).b) := by
    rw [coe_order67, ← hl, coe_latt]
  rw [(qglueAll67 i i).card_units (qglueAll67_n_diag i) (order67 i) hO
    (fun x hx ↦ star_mem_order67 i hx), qglueAll67_L]
  have e := rep_latAll67 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag67 i]

/-- The mass: `Σ_i 1/w_i = (67 − 1)/12`. -/
theorem mass67 : ∑ i : Fin 6, (1 : ℚ) / w67 i = (67 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w67]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (67 − 1)/12`. -/
theorem mass_units67 : ∑ i : Fin 6, (2 : ℚ) / Nat.card (order67 i)ˣ = (67 - 1) / 12 := by
  rw [← mass67]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order67]
  have : (w67 i : ℚ) ≠ 0 := by exact_mod_cast (w67_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt67 (m : ℕ) : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j ↦ (r2 (latAll67 i j) m : ℚ) / (2 * w67 j)

theorem sh_one67 : ∀ i j : Fin 6, (shAll67 i j).getD 1 0 = if i = j then 2 * w67 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt67_one : brandt67 1 = 1 := by
  ext i j
  have : (w67 j : ℚ) ≠ 0 := by exact_mod_cast (w67_pos j).ne'
  simp only [brandt67, Matrix.one_apply]
  rw [rep_latAll67 i j (m := 1) (by norm_num), sh_one67]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q67
