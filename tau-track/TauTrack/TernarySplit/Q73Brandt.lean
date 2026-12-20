module

public import TauTrack.TernarySplit.Q73Spec
public import TauTrack.TernarySplit.Q73ThetaTable
public import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 73: unit groups and Brandt matrices

Let `O_0, …, O_5` be the orders of `Q73Orders.lean` (the right orders of the ideals
`I_0, …, I_5` of `O_0`), `L_ij = latAll73 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q73Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w73`.

* `rep_latAll73`: `r_ij(2m)` for `m ≤ 12` (Sturm's bound), from the theta table.
* `card_units_order73`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass73`: `Σ_i 1/w_i = (73 − 1)/12`; `mass_units73`: `Σ_i 2/#O_i^× = (73 − 1)/12`.
* `brandt73 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt73_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 73 by
`scripts/numerics/ternary_split/gen_quat.py 73`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 6 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q73

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 12`, for all `i, j`. -/
def shAll73 (i j : Fin 6) : List ℕ := if i ≤ j then shUp73 i j else shUp73 j i

theorem agreeAll73 (i j : Fin 6) : AgreeTo 12 (thetaZ (latAll73 i j)) (zN (shAll73 i j)) := by
  unfold latAll73 shAll73
  split_ifs with h
  · exact agreeUp73 i j h
  · exact agreeUp73 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 12`**, from the theta table. -/
theorem rep_latAll73 (i j : Fin 6) {m : ℕ} (hm : m ≤ 12) :
    r2 (latAll73 i j) m = (shAll73 i j).getD m 0 := by
  have h := agreeAll73 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll73_n_diag (i : Fin 6) : (qglueAll73 i i).n = 1 := by
  simp only [qglueAll73, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag73 : ∀ i : Fin 6, (shAll73 i i).getD 1 0 = 2 * w73 i := by
  decide +kernel

theorem w73_pos (j : Fin 6) : 0 < w73 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order73 (i : Fin 6) : Nat.card (order73 i)ˣ = 2 * w73 i := by
  have hl := latt_qglueAll73 i i
  rw [min_self, unitOrder73_eq] at hl
  have hO : (order73 i : Set B73) = Set.range (ofCoord (qglueAll73 i i).b) := by
    rw [coe_order73, ← hl, coe_latt]
  rw [(qglueAll73 i i).card_units (qglueAll73_n_diag i) (order73 i) hO
    (fun x hx ↦ star_mem_order73 i hx), qglueAll73_L]
  have e := rep_latAll73 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag73 i]

/-- The mass: `Σ_i 1/w_i = (73 − 1)/12`. -/
theorem mass73 : ∑ i : Fin 6, (1 : ℚ) / w73 i = (73 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w73]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (73 − 1)/12`. -/
theorem mass_units73 : ∑ i : Fin 6, (2 : ℚ) / Nat.card (order73 i)ˣ = (73 - 1) / 12 := by
  rw [← mass73]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order73]
  have : (w73 i : ℚ) ≠ 0 := by exact_mod_cast (w73_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt73 (m : ℕ) : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j ↦ (r2 (latAll73 i j) m : ℚ) / (2 * w73 j)

theorem sh_one73 : ∀ i j : Fin 6, (shAll73 i j).getD 1 0 = if i = j then 2 * w73 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt73_one : brandt73 1 = 1 := by
  ext i j
  have : (w73 j : ℚ) ≠ 0 := by exact_mod_cast (w73_pos j).ne'
  simp only [brandt73, Matrix.one_apply]
  rw [rep_latAll73 i j (m := 1) (by norm_num), sh_one73]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q73
