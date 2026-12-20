module

public import TauTrack.TernarySplit.Q53Spec
public import TauTrack.TernarySplit.Q53ThetaTable
public import TauTrack.TernarySplit.BrandtTheta

/-!
# Level 53: unit groups and Brandt matrices

Let `O_0, …, O_4` be the orders of `Q53Orders.lean` (the right orders of the ideals
`I_0, …, I_4` of `O_0`), `L_ij = latAll53 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Q53Spec.lean`), `r_ij(2m) = r2 L_ij m` its representation numbers and `w = w53`.

* `rep_latAll53`: `r_ij(2m)` for `m ≤ 9` (Sturm's bound), from the theta table.
* `card_units_order53`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass53`: `Σ_i 1/w_i = (53 − 1)/12`; `mass_units53`: `Σ_i 2/#O_i^× = (53 − 1)/12`.
* `brandt53 m i j = r_ij(2m) / (2 w_j)`, the Brandt matrices; `brandt53_one`: `B(1) = 1`.

The statements are those of `Brandt389.lean` (units, mass, `B(1)`), generated for level 53 by
`scripts/numerics/ternary_split/gen_quat.py 53`.

Classical links (recalled): H. Brandt (1943) and M. Eichler (1955) for Brandt matrices and the
mass formula `Σ 1/w_i = (p − 1)/12`; A. Pizer (1980); B. Gross (1987), §1–§2. That the 5 classes
are all the classes is Eichler's mass formula, which is not proved here: the mass is computed.
No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.TernarySplit.Q53

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.ThetaBrandt
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThreeEightyNine

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 9`, for all `i, j`. -/
def shAll53 (i j : Fin 5) : List ℕ := if i ≤ j then shUp53 i j else shUp53 j i

theorem agreeAll53 (i j : Fin 5) : AgreeTo 9 (thetaZ (latAll53 i j)) (zN (shAll53 i j)) := by
  unfold latAll53 shAll53
  split_ifs with h
  · exact agreeUp53 i j h
  · exact agreeUp53 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 9`**, from the theta table. -/
theorem rep_latAll53 (i j : Fin 5) {m : ℕ} (hm : m ≤ 9) :
    r2 (latAll53 i j) m = (shAll53 i j).getD m 0 := by
  have h := agreeAll53 i j m hm
  rw [coeff_thetaZ, zN] at h
  rw [r2]
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll53_n_diag (i : Fin 5) : (qglueAll53 i i).n = 1 := by
  simp only [qglueAll53, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag53 : ∀ i : Fin 5, (shAll53 i i).getD 1 0 = 2 * w53 i := by
  decide +kernel

theorem w53_pos (j : Fin 5) : 0 < w53 j := by
  fin_cases j <;> decide

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order53 (i : Fin 5) : Nat.card (order53 i)ˣ = 2 * w53 i := by
  have hl := latt_qglueAll53 i i
  rw [min_self, unitOrder53_eq] at hl
  have hO : (order53 i : Set B53) = Set.range (ofCoord (qglueAll53 i i).b) := by
    rw [coe_order53, ← hl, coe_latt]
  rw [(qglueAll53 i i).card_units (qglueAll53_n_diag i) (order53 i) hO
    (fun x hx ↦ star_mem_order53 i hx), qglueAll53_L]
  have e := rep_latAll53 i i (m := 1) (by norm_num)
  rw [r2, Nat.cast_one, mul_one] at e
  rw [e, sh_diag53 i]

/-- The mass: `Σ_i 1/w_i = (53 − 1)/12`. -/
theorem mass53 : ∑ i : Fin 5, (1 : ℚ) / w53 i = (53 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w53]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (53 − 1)/12`. -/
theorem mass_units53 : ∑ i : Fin 5, (2 : ℚ) / Nat.card (order53 i)ˣ = (53 - 1) / 12 := by
  rw [← mass53]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order53]
  have : (w53 i : ℚ) ≠ 0 := by exact_mod_cast (w53_pos i).ne'
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt53 (m : ℕ) : Matrix (Fin 5) (Fin 5) ℚ :=
  fun i j ↦ (r2 (latAll53 i j) m : ℚ) / (2 * w53 j)

theorem sh_one53 : ∀ i j : Fin 5, (shAll53 i j).getD 1 0 = if i = j then 2 * w53 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt53_one : brandt53 1 = 1 := by
  ext i j
  have : (w53 j : ℚ) ≠ 0 := by exact_mod_cast (w53_pos j).ne'
  simp only [brandt53, Matrix.one_apply]
  rw [rep_latAll53 i j (m := 1) (by norm_num), sh_one53]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

end TauTrack.TernarySplit.Q53
