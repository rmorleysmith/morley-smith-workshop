import TauTrack.TernarySplit.Q197Spec
import TauTrack.TernarySplit.Q197ThetaTable
import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 197: unit groups and Brandt matrices

Let `O_0, …, O_16` be the orders of `Q197Orders.lean` (the right orders of the ideals
`I_0, …, I_16` of `O_0`), `L_ij = latAll197 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q197Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w197`.

* `rep_latAll197`: `r_ij(2m)` for `m ≤ 33` (Sturm's bound), from the theta table.
* `card_units_order197`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass197`: `Σ_i 1/w_i = (197 − 1)/12`; `mass_units197`: `Σ_i 2/#O_i^× = (197 − 1)/12`.
* `brandt197 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt197_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 197 by
`scripts/numerics/ternary_split/gen_quat.py 197`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 17 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q197

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 33`, for all `i, j`. -/
def shAll197 (i j : Fin 17) : List ℕ := if i ≤ j then shUp197 i j else shUp197 j i

theorem agreeAll197 (i j : Fin 17) : AgreeTo 33 (thetaZ (latAll197 i j)) (zN (shAll197 i j)) := by
  unfold latAll197 shAll197
  split_ifs with h
  · exact agreeUp197 i j h
  · exact agreeUp197 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 33`**, from the theta table. -/
theorem rep_latAll197 (i j : Fin 17) {m : ℕ} (hm : m ≤ 33) :
    r2 (latAll197 i j) m = (shAll197 i j).getD m 0 := by
  have h := agreeAll197 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll197_n_diag (i : Fin 17) : (qglueAll197 i i).n = 1 := by
  simp only [qglueAll197, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag197 : ∀ i : Fin 17, (shAll197 i i).getD 1 0 = 2 * w197 i := by
  decide +kernel

theorem w197_pos (j : Fin 17) : 0 < w197 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order197 (i : Fin 17) : Nat.card (order197 i)ˣ = 2 * w197 i := by
  have hl := latt_qglueAll197 i i
  rw [min_self, unitOrder197_eq] at hl
  have hO : (order197 i : Set B197) = Set.range (ofCoord (qglueAll197 i i).b) := by
    rw [coe_order197, ← hl, coe_latt]
  rw [(qglueAll197 i i).card_units (qglueAll197_n_diag i) (order197 i) hO
    (fun x hx ↦ star_mem_order197 i hx), qglueAll197_L]
  have e := rep_latAll197 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag197 i]

/-- The mass: `Σ_i 1/w_i = (197 − 1)/12`. -/
theorem mass197 : ∑ i : Fin 17, (1 : ℚ) / w197 i = (197 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w197]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (197 − 1)/12`. -/
theorem mass_units197 : ∑ i : Fin 17, (2 : ℚ) / Nat.card (order197 i)ˣ = (197 - 1) / 12 := by
  rw [← mass197]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order197]
  have : (w197 i : ℚ) ≠ 0 := by exact_mod_cast (w197_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt197 (m : ℕ) : Matrix (Fin 17) (Fin 17) ℚ :=
  fun i j ↦ (r2 (latAll197 i j) m : ℚ) / (2 * w197 j)

theorem sh_one197 : ∀ i j : Fin 17, (shAll197 i j).getD 1 0 = if i = j then 2 * w197 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt197_one : brandt197 1 = 1 := by
  ext i j
  have : (w197 j : ℚ) ≠ 0 := by exact_mod_cast (w197_pos j).ne'
  simp only [brandt197, Matrix.one_apply]
  rw [rep_latAll197 i j (m := 1) (by norm_num), sh_one197]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q197
