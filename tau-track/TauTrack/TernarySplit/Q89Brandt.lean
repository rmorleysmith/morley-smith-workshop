module

public import TauTrack.TernarySplit.Q89Spec
public import TauTrack.TernarySplit.Q89ThetaTable
public import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 89: unit groups and Brandt matrices

Let `O_0, …, O_7` be the orders of `Q89Orders.lean` (the right orders of the ideals
`I_0, …, I_7` of `O_0`), `L_ij = latAll89 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q89Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w89`.

* `rep_latAll89`: `r_ij(2m)` for `m ≤ 15` (Sturm's bound), from the theta table.
* `card_units_order89`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass89`: `Σ_i 1/w_i = (89 − 1)/12`; `mass_units89`: `Σ_i 2/#O_i^× = (89 − 1)/12`.
* `brandt89 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt89_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 89 by
`scripts/numerics/ternary_split/gen_quat.py 89`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 8 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q89

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 15`, for all `i, j`. -/
def shAll89 (i j : Fin 8) : List ℕ := if i ≤ j then shUp89 i j else shUp89 j i

theorem agreeAll89 (i j : Fin 8) : AgreeTo 15 (thetaZ (latAll89 i j)) (zN (shAll89 i j)) := by
  unfold latAll89 shAll89
  split_ifs with h
  · exact agreeUp89 i j h
  · exact agreeUp89 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 15`**, from the theta table. -/
theorem rep_latAll89 (i j : Fin 8) {m : ℕ} (hm : m ≤ 15) :
    r2 (latAll89 i j) m = (shAll89 i j).getD m 0 := by
  have h := agreeAll89 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll89_n_diag (i : Fin 8) : (qglueAll89 i i).n = 1 := by
  simp only [qglueAll89, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag89 : ∀ i : Fin 8, (shAll89 i i).getD 1 0 = 2 * w89 i := by
  decide +kernel

theorem w89_pos (j : Fin 8) : 0 < w89 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order89 (i : Fin 8) : Nat.card (order89 i)ˣ = 2 * w89 i := by
  have hl := latt_qglueAll89 i i
  rw [min_self, unitOrder89_eq] at hl
  have hO : (order89 i : Set B89) = Set.range (ofCoord (qglueAll89 i i).b) := by
    rw [coe_order89, ← hl, coe_latt]
  rw [(qglueAll89 i i).card_units (qglueAll89_n_diag i) (order89 i) hO
    (fun x hx ↦ star_mem_order89 i hx), qglueAll89_L]
  have e := rep_latAll89 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag89 i]

/-- The mass: `Σ_i 1/w_i = (89 − 1)/12`. -/
theorem mass89 : ∑ i : Fin 8, (1 : ℚ) / w89 i = (89 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w89]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (89 − 1)/12`. -/
theorem mass_units89 : ∑ i : Fin 8, (2 : ℚ) / Nat.card (order89 i)ˣ = (89 - 1) / 12 := by
  rw [← mass89]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order89]
  have : (w89 i : ℚ) ≠ 0 := by exact_mod_cast (w89_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt89 (m : ℕ) : Matrix (Fin 8) (Fin 8) ℚ :=
  fun i j ↦ (r2 (latAll89 i j) m : ℚ) / (2 * w89 j)

theorem sh_one89 : ∀ i j : Fin 8, (shAll89 i j).getD 1 0 = if i = j then 2 * w89 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt89_one : brandt89 1 = 1 := by
  ext i j
  have : (w89 j : ℚ) ≠ 0 := by exact_mod_cast (w89_pos j).ne'
  simp only [brandt89, Matrix.one_apply]
  rw [rep_latAll89 i j (m := 1) (by norm_num), sh_one89]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q89
