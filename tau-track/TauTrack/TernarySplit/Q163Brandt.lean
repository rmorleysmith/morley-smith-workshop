import TauTrack.TernarySplit.Q163Spec
import TauTrack.TernarySplit.Q163ThetaTable
import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 163: unit groups and Brandt matrices

Let `O_0, …, O_13` be the orders of `Q163Orders.lean` (the right orders of the ideals
`I_0, …, I_13` of `O_0`), `L_ij = latAll163 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q163Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w163`.

* `rep_latAll163`: `r_ij(2m)` for `m ≤ 27` (Sturm's bound), from the theta table.
* `card_units_order163`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass163`: `Σ_i 1/w_i = (163 − 1)/12`; `mass_units163`: `Σ_i 2/#O_i^× = (163 − 1)/12`.
* `brandt163 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt163_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 163 by
`scripts/numerics/ternary_split/gen_quat.py 163`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 14 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q163

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 27`, for all `i, j`. -/
def shAll163 (i j : Fin 14) : List ℕ := if i ≤ j then shUp163 i j else shUp163 j i

theorem agreeAll163 (i j : Fin 14) : AgreeTo 27 (thetaZ (latAll163 i j)) (zN (shAll163 i j)) := by
  unfold latAll163 shAll163
  split_ifs with h
  · exact agreeUp163 i j h
  · exact agreeUp163 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 27`**, from the theta table. -/
theorem rep_latAll163 (i j : Fin 14) {m : ℕ} (hm : m ≤ 27) :
    r2 (latAll163 i j) m = (shAll163 i j).getD m 0 := by
  have h := agreeAll163 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll163_n_diag (i : Fin 14) : (qglueAll163 i i).n = 1 := by
  simp only [qglueAll163, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag163 : ∀ i : Fin 14, (shAll163 i i).getD 1 0 = 2 * w163 i := by
  decide +kernel

theorem w163_pos (j : Fin 14) : 0 < w163 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order163 (i : Fin 14) : Nat.card (order163 i)ˣ = 2 * w163 i := by
  have hl := latt_qglueAll163 i i
  rw [min_self, unitOrder163_eq] at hl
  have hO : (order163 i : Set B163) = Set.range (ofCoord (qglueAll163 i i).b) := by
    rw [coe_order163, ← hl, coe_latt]
  rw [(qglueAll163 i i).card_units (qglueAll163_n_diag i) (order163 i) hO
    (fun x hx ↦ star_mem_order163 i hx), qglueAll163_L]
  have e := rep_latAll163 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag163 i]

/-- The mass: `Σ_i 1/w_i = (163 − 1)/12`. -/
theorem mass163 : ∑ i : Fin 14, (1 : ℚ) / w163 i = (163 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w163]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (163 − 1)/12`. -/
theorem mass_units163 : ∑ i : Fin 14, (2 : ℚ) / Nat.card (order163 i)ˣ = (163 - 1) / 12 := by
  rw [← mass163]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order163]
  have : (w163 i : ℚ) ≠ 0 := by exact_mod_cast (w163_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt163 (m : ℕ) : Matrix (Fin 14) (Fin 14) ℚ :=
  fun i j ↦ (r2 (latAll163 i j) m : ℚ) / (2 * w163 j)

theorem sh_one163 : ∀ i j : Fin 14, (shAll163 i j).getD 1 0 = if i = j then 2 * w163 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt163_one : brandt163 1 = 1 := by
  ext i j
  have : (w163 j : ℚ) ≠ 0 := by exact_mod_cast (w163_pos j).ne'
  simp only [brandt163, Matrix.one_apply]
  rw [rep_latAll163 i j (m := 1) (by norm_num), sh_one163]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q163
