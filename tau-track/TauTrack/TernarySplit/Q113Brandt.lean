module

public import TauTrack.TernarySplit.Q113Spec
public import TauTrack.TernarySplit.Q113ThetaTable
public import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 113: unit groups and Brandt matrices

Let `O_0, …, O_9` be the orders of `Q113Orders.lean` (the right orders of the ideals
`I_0, …, I_9` of `O_0`), `L_ij = latAll113 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q113Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w113`.

* `rep_latAll113`: `r_ij(2m)` for `m ≤ 19` (Sturm's bound), from the theta table.
* `card_units_order113`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass113`: `Σ_i 1/w_i = (113 − 1)/12`; `mass_units113`: `Σ_i 2/#O_i^× = (113 − 1)/12`.
* `brandt113 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt113_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 113 by
`scripts/numerics/ternary_split/gen_quat.py 113`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 10 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q113

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 19`, for all `i, j`. -/
def shAll113 (i j : Fin 10) : List ℕ := if i ≤ j then shUp113 i j else shUp113 j i

theorem agreeAll113 (i j : Fin 10) : AgreeTo 19 (thetaZ (latAll113 i j)) (zN (shAll113 i j)) := by
  unfold latAll113 shAll113
  split_ifs with h
  · exact agreeUp113 i j h
  · exact agreeUp113 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 19`**, from the theta table. -/
theorem rep_latAll113 (i j : Fin 10) {m : ℕ} (hm : m ≤ 19) :
    r2 (latAll113 i j) m = (shAll113 i j).getD m 0 := by
  have h := agreeAll113 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll113_n_diag (i : Fin 10) : (qglueAll113 i i).n = 1 := by
  simp only [qglueAll113, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag113 : ∀ i : Fin 10, (shAll113 i i).getD 1 0 = 2 * w113 i := by
  decide +kernel

theorem w113_pos (j : Fin 10) : 0 < w113 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order113 (i : Fin 10) : Nat.card (order113 i)ˣ = 2 * w113 i := by
  have hl := latt_qglueAll113 i i
  rw [min_self, unitOrder113_eq] at hl
  have hO : (order113 i : Set B113) = Set.range (ofCoord (qglueAll113 i i).b) := by
    rw [coe_order113, ← hl, coe_latt]
  rw [(qglueAll113 i i).card_units (qglueAll113_n_diag i) (order113 i) hO
    (fun x hx ↦ star_mem_order113 i hx), qglueAll113_L]
  have e := rep_latAll113 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag113 i]

/-- The mass: `Σ_i 1/w_i = (113 − 1)/12`. -/
theorem mass113 : ∑ i : Fin 10, (1 : ℚ) / w113 i = (113 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w113]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (113 − 1)/12`. -/
theorem mass_units113 : ∑ i : Fin 10, (2 : ℚ) / Nat.card (order113 i)ˣ = (113 - 1) / 12 := by
  rw [← mass113]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order113]
  have : (w113 i : ℚ) ≠ 0 := by exact_mod_cast (w113_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt113 (m : ℕ) : Matrix (Fin 10) (Fin 10) ℚ :=
  fun i j ↦ (r2 (latAll113 i j) m : ℚ) / (2 * w113 j)

theorem sh_one113 : ∀ i j : Fin 10, (shAll113 i j).getD 1 0 = if i = j then 2 * w113 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt113_one : brandt113 1 = 1 := by
  ext i j
  have : (w113 j : ℚ) ≠ 0 := by exact_mod_cast (w113_pos j).ne'
  simp only [brandt113, Matrix.one_apply]
  rw [rep_latAll113 i j (m := 1) (by norm_num), sh_one113]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q113
