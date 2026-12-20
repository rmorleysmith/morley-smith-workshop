module

public import TauTrack.TernarySplit.Q43Spec
public import TauTrack.TernarySplit.Q43ThetaTable
public import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 43: unit groups and Brandt matrices

Let `O_0, …, O_3` be the orders of `Q43Orders.lean` (the right orders of the ideals
`I_0, …, I_3` of `O_0`), `L_ij = latAll43 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q43Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w43`.

* `rep_latAll43`: `r_ij(2m)` for `m ≤ 7` (Sturm's bound), from the theta table.
* `card_units_order43`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass43`: `Σ_i 1/w_i = (43 − 1)/12`; `mass_units43`: `Σ_i 2/#O_i^× = (43 − 1)/12`.
* `brandt43 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt43_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 43 by
`scripts/numerics/ternary_split/gen_quat.py 43`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 4 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q43

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 7`, for all `i, j`. -/
def shAll43 (i j : Fin 4) : List ℕ := if i ≤ j then shUp43 i j else shUp43 j i

theorem agreeAll43 (i j : Fin 4) : AgreeTo 7 (thetaZ (latAll43 i j)) (zN (shAll43 i j)) := by
  unfold latAll43 shAll43
  split_ifs with h
  · exact agreeUp43 i j h
  · exact agreeUp43 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 7`**, from the theta table. -/
theorem rep_latAll43 (i j : Fin 4) {m : ℕ} (hm : m ≤ 7) :
    r2 (latAll43 i j) m = (shAll43 i j).getD m 0 := by
  have h := agreeAll43 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll43_n_diag (i : Fin 4) : (qglueAll43 i i).n = 1 := by
  simp only [qglueAll43, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag43 : ∀ i : Fin 4, (shAll43 i i).getD 1 0 = 2 * w43 i := by
  decide +kernel

theorem w43_pos (j : Fin 4) : 0 < w43 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order43 (i : Fin 4) : Nat.card (order43 i)ˣ = 2 * w43 i := by
  have hl := latt_qglueAll43 i i
  rw [min_self, unitOrder43_eq] at hl
  have hO : (order43 i : Set B43) = Set.range (ofCoord (qglueAll43 i i).b) := by
    rw [coe_order43, ← hl, coe_latt]
  rw [(qglueAll43 i i).card_units (qglueAll43_n_diag i) (order43 i) hO
    (fun x hx ↦ star_mem_order43 i hx), qglueAll43_L]
  have e := rep_latAll43 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag43 i]

/-- The mass: `Σ_i 1/w_i = (43 − 1)/12`. -/
theorem mass43 : ∑ i : Fin 4, (1 : ℚ) / w43 i = (43 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w43]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (43 − 1)/12`. -/
theorem mass_units43 : ∑ i : Fin 4, (2 : ℚ) / Nat.card (order43 i)ˣ = (43 - 1) / 12 := by
  rw [← mass43]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order43]
  have : (w43 i : ℚ) ≠ 0 := by exact_mod_cast (w43_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt43 (m : ℕ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j ↦ (r2 (latAll43 i j) m : ℚ) / (2 * w43 j)

theorem sh_one43 : ∀ i j : Fin 4, (shAll43 i j).getD 1 0 = if i = j then 2 * w43 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt43_one : brandt43 1 = 1 := by
  ext i j
  have : (w43 j : ℚ) ≠ 0 := by exact_mod_cast (w43_pos j).ne'
  simp only [brandt43, Matrix.one_apply]
  rw [rep_latAll43 i j (m := 1) (by norm_num), sh_one43]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q43
