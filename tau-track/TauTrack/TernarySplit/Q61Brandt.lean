import TauTrack.TernarySplit.Q61Spec
import TauTrack.TernarySplit.Q61ThetaTable
import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 61: unit groups and Brandt matrices

Let `O_0, …, O_4` be the orders of `Q61Orders.lean` (the right orders of the ideals
`I_0, …, I_4` of `O_0`), `L_ij = latAll61 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q61Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w61`.

* `rep_latAll61`: `r_ij(2m)` for `m ≤ 10` (Sturm's bound), from the theta table.
* `card_units_order61`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass61`: `Σ_i 1/w_i = (61 − 1)/12`; `mass_units61`: `Σ_i 2/#O_i^× = (61 − 1)/12`.
* `brandt61 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt61_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 61 by
`scripts/numerics/ternary_split/gen_quat.py 61`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 5 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q61

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 10`, for all `i, j`. -/
def shAll61 (i j : Fin 5) : List ℕ := if i ≤ j then shUp61 i j else shUp61 j i

theorem agreeAll61 (i j : Fin 5) : AgreeTo 10 (thetaZ (latAll61 i j)) (zN (shAll61 i j)) := by
  unfold latAll61 shAll61
  split_ifs with h
  · exact agreeUp61 i j h
  · exact agreeUp61 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 10`**, from the theta table. -/
theorem rep_latAll61 (i j : Fin 5) {m : ℕ} (hm : m ≤ 10) :
    r2 (latAll61 i j) m = (shAll61 i j).getD m 0 := by
  have h := agreeAll61 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll61_n_diag (i : Fin 5) : (qglueAll61 i i).n = 1 := by
  simp only [qglueAll61, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag61 : ∀ i : Fin 5, (shAll61 i i).getD 1 0 = 2 * w61 i := by
  decide +kernel

theorem w61_pos (j : Fin 5) : 0 < w61 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order61 (i : Fin 5) : Nat.card (order61 i)ˣ = 2 * w61 i := by
  have hl := latt_qglueAll61 i i
  rw [min_self, unitOrder61_eq] at hl
  have hO : (order61 i : Set B61) = Set.range (ofCoord (qglueAll61 i i).b) := by
    rw [coe_order61, ← hl, coe_latt]
  rw [(qglueAll61 i i).card_units (qglueAll61_n_diag i) (order61 i) hO
    (fun x hx ↦ star_mem_order61 i hx), qglueAll61_L]
  have e := rep_latAll61 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag61 i]

/-- The mass: `Σ_i 1/w_i = (61 − 1)/12`. -/
theorem mass61 : ∑ i : Fin 5, (1 : ℚ) / w61 i = (61 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w61]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (61 − 1)/12`. -/
theorem mass_units61 : ∑ i : Fin 5, (2 : ℚ) / Nat.card (order61 i)ˣ = (61 - 1) / 12 := by
  rw [← mass61]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order61]
  have : (w61 i : ℚ) ≠ 0 := by exact_mod_cast (w61_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt61 (m : ℕ) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun i j ↦ (r2 (latAll61 i j) m : ℚ) / (2 * w61 j)

theorem sh_one61 : ∀ i j : Fin 5, (shAll61 i j).getD 1 0 = if i = j then 2 * w61 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt61_one : brandt61 1 = 1 := by
  ext i j
  have : (w61 j : ℚ) ≠ 0 := by exact_mod_cast (w61_pos j).ne'
  simp only [brandt61, Matrix.one_apply]
  rw [rep_latAll61 i j (m := 1) (by norm_num), sh_one61]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q61
