module

public import TauTrack.TernarySplit.Q109Spec
public import TauTrack.TernarySplit.Q109ThetaTable
public import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 109: unit groups and Brandt matrices

Let `O_0, …, O_8` be the orders of `Q109Orders.lean` (the right orders of the ideals
`I_0, …, I_8` of `O_0`), `L_ij = latAll109 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q109Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w109`.

* `rep_latAll109`: `r_ij(2m)` for `m ≤ 18` (Sturm's bound), from the theta table.
* `card_units_order109`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass109`: `Σ_i 1/w_i = (109 − 1)/12`; `mass_units109`: `Σ_i 2/#O_i^× = (109 − 1)/12`.
* `brandt109 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt109_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 109 by
`scripts/numerics/ternary_split/gen_quat.py 109`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 9 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q109

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 18`, for all `i, j`. -/
def shAll109 (i j : Fin 9) : List ℕ := if i ≤ j then shUp109 i j else shUp109 j i

theorem agreeAll109 (i j : Fin 9) : AgreeTo 18 (thetaZ (latAll109 i j)) (zN (shAll109 i j)) := by
  unfold latAll109 shAll109
  split_ifs with h
  · exact agreeUp109 i j h
  · exact agreeUp109 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 18`**, from the theta table. -/
theorem rep_latAll109 (i j : Fin 9) {m : ℕ} (hm : m ≤ 18) :
    r2 (latAll109 i j) m = (shAll109 i j).getD m 0 := by
  have h := agreeAll109 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll109_n_diag (i : Fin 9) : (qglueAll109 i i).n = 1 := by
  simp only [qglueAll109, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag109 : ∀ i : Fin 9, (shAll109 i i).getD 1 0 = 2 * w109 i := by
  decide +kernel

theorem w109_pos (j : Fin 9) : 0 < w109 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order109 (i : Fin 9) : Nat.card (order109 i)ˣ = 2 * w109 i := by
  have hl := latt_qglueAll109 i i
  rw [min_self, unitOrder109_eq] at hl
  have hO : (order109 i : Set B109) = Set.range (ofCoord (qglueAll109 i i).b) := by
    rw [coe_order109, ← hl, coe_latt]
  rw [(qglueAll109 i i).card_units (qglueAll109_n_diag i) (order109 i) hO
    (fun x hx ↦ star_mem_order109 i hx), qglueAll109_L]
  have e := rep_latAll109 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag109 i]

/-- The mass: `Σ_i 1/w_i = (109 − 1)/12`. -/
theorem mass109 : ∑ i : Fin 9, (1 : ℚ) / w109 i = (109 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w109]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (109 − 1)/12`. -/
theorem mass_units109 : ∑ i : Fin 9, (2 : ℚ) / Nat.card (order109 i)ˣ = (109 - 1) / 12 := by
  rw [← mass109]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order109]
  have : (w109 i : ℚ) ≠ 0 := by exact_mod_cast (w109_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt109 (m : ℕ) : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j ↦ (r2 (latAll109 i j) m : ℚ) / (2 * w109 j)

theorem sh_one109 : ∀ i j : Fin 9, (shAll109 i j).getD 1 0 = if i = j then 2 * w109 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt109_one : brandt109 1 = 1 := by
  ext i j
  have : (w109 j : ℚ) ≠ 0 := by exact_mod_cast (w109_pos j).ne'
  simp only [brandt109, Matrix.one_apply]
  rw [rep_latAll109 i j (m := 1) (by norm_num), sh_one109]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q109
