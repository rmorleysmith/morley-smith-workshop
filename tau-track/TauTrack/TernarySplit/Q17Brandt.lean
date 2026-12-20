module

public import TauTrack.TernarySplit.Q17Spec
public import TauTrack.TernarySplit.Q17ThetaTable
public import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 17: unit groups and Brandt matrices

Let `O_0, …, O_1` be the orders of `Q17Orders.lean` (the right orders of the ideals
`I_0, …, I_1` of `O_0`), `L_ij = latAll17 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q17Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w17`.

* `rep_latAll17`: `r_ij(2m)` for `m ≤ 3` (Sturm's bound), from the theta table.
* `card_units_order17`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass17`: `Σ_i 1/w_i = (17 − 1)/12`; `mass_units17`: `Σ_i 2/#O_i^× = (17 − 1)/12`.
* `brandt17 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt17_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 17 by
`scripts/numerics/ternary_split/gen_quat.py 17`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 2 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q17

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 3`, for all `i, j`. -/
def shAll17 (i j : Fin 2) : List ℕ := if i ≤ j then shUp17 i j else shUp17 j i

theorem agreeAll17 (i j : Fin 2) : AgreeTo 3 (thetaZ (latAll17 i j)) (zN (shAll17 i j)) := by
  unfold latAll17 shAll17
  split_ifs with h
  · exact agreeUp17 i j h
  · exact agreeUp17 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 3`**, from the theta table. -/
theorem rep_latAll17 (i j : Fin 2) {m : ℕ} (hm : m ≤ 3) :
    r2 (latAll17 i j) m = (shAll17 i j).getD m 0 := by
  have h := agreeAll17 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll17_n_diag (i : Fin 2) : (qglueAll17 i i).n = 1 := by
  simp only [qglueAll17, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag17 : ∀ i : Fin 2, (shAll17 i i).getD 1 0 = 2 * w17 i := by
  decide +kernel

theorem w17_pos (j : Fin 2) : 0 < w17 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order17 (i : Fin 2) : Nat.card (order17 i)ˣ = 2 * w17 i := by
  have hl := latt_qglueAll17 i i
  rw [min_self, unitOrder17_eq] at hl
  have hO : (order17 i : Set B17) = Set.range (ofCoord (qglueAll17 i i).b) := by
    rw [coe_order17, ← hl, coe_latt]
  rw [(qglueAll17 i i).card_units (qglueAll17_n_diag i) (order17 i) hO
    (fun x hx ↦ star_mem_order17 i hx), qglueAll17_L]
  have e := rep_latAll17 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag17 i]

/-- The mass: `Σ_i 1/w_i = (17 − 1)/12`. -/
theorem mass17 : ∑ i : Fin 2, (1 : ℚ) / w17 i = (17 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w17]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (17 − 1)/12`. -/
theorem mass_units17 : ∑ i : Fin 2, (2 : ℚ) / Nat.card (order17 i)ˣ = (17 - 1) / 12 := by
  rw [← mass17]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order17]
  have : (w17 i : ℚ) ≠ 0 := by exact_mod_cast (w17_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt17 (m : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j ↦ (r2 (latAll17 i j) m : ℚ) / (2 * w17 j)

theorem sh_one17 : ∀ i j : Fin 2, (shAll17 i j).getD 1 0 = if i = j then 2 * w17 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt17_one : brandt17 1 = 1 := by
  ext i j
  have : (w17 j : ℚ) ≠ 0 := by exact_mod_cast (w17_pos j).ne'
  simp only [brandt17, Matrix.one_apply]
  rw [rep_latAll17 i j (m := 1) (by norm_num), sh_one17]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q17
