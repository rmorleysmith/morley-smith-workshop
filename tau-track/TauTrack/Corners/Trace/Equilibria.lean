/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Corners.Trace.Equilibrium
import TauTrack.TernarySplit.Q11System
import TauTrack.TernarySplit.Q17System
import TauTrack.TernarySplit.Q19System
import TauTrack.TernarySplit.Q43System
import TauTrack.TernarySplit.Q53System
import TauTrack.TernarySplit.Q61System
import TauTrack.TernarySplit.Q67System
import TauTrack.TernarySplit.Q73System
import TauTrack.TernarySplit.Q89System
import TauTrack.TernarySplit.Q109System
import TauTrack.TernarySplit.Q113System
import TauTrack.TernarySplit.Q163System
import TauTrack.TernarySplit.Q197System
import TauTrack.TernarySplit.Q11Eigen
import TauTrack.TernarySplit.Q17Eigen
import TauTrack.TernarySplit.Q19Eigen
import TauTrack.TernarySplit.Q73Eigen
import TauTrack.TernarySplit.Q89Eigen
import TauTrack.TernarySplit.Q113Eigen

/-!
# Equilibrium and fluctuations at the TernarySplit levels

For the thirteen levels `p` of TernarySplit, with the Brandt matrices `brandt{p} m` and the weights
`w{p} i = #O_i^×/2`:

* `brandt{p}_row_sum`, `brandt{p}_balance`: the row sums are `σ_p(m)` and `w_j B_ij = w_i B_ji`, for `m ≠ 0`
  (from the corpus `BrandtSystem` `brandtTheta{p}`);
* `weightedTheta{p}`: **`Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_p(m)·(p − 1)/12`** for `m ≠ 0`: the `1/w`-weighted
  total of the theta series `θ_ij` is `2M` times the Eisenstein series, `M = Σ 1/w_i = (p − 1)/12`;
* `fluct{p}` (at 11, 17, 19, 73, 89, 113): **the integer eigenvector `φ = w·ψ` of the curve of conductor `p`
  satisfies `Σ_i φ_i/w_i = 0`**, from the general `sum_div_eq_zero_of_eigen` at `m = 2`, where
  `a_2(E) ≠ σ(2) = 3`.
-/

namespace TauTrack.Corners.Trace

open TauTrack.TernarySplit TauTrack.TernarySplit.ThetaBrandt

section Level11

open TauTrack.TernarySplit.Q11

theorem brandt11_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 2) :
    ∑ j, brandt11 m i j = (sigmaN 11 m : ℚ) := by
  rw [← brandtTheta11_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta11.row_sum m i, brandtTheta11_deg]

theorem brandt11_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 2) :
    (w11 j : ℚ) * brandt11 m i j = (w11 i : ℚ) * brandt11 m j i := by
  rw [← brandtTheta11_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta11.detailed_balance m i j
  rw [brandtTheta11_w] at this
  exact_mod_cast this

theorem mass_w11 : ∑ i, (1 : ℚ) / w11 i = (11 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w11]
  norm_num

/-- **The weighted theta total at level 11**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_11(m)·(11 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta11 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll11 i j) m : ℚ) / (w11 i * w11 j) =
      2 * sigmaN 11 m * ((11 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll11 i j) m : ℚ)) (fun i ↦ (w11 i : ℚ))
    (fun i ↦ brandt11_row_sum hm i) two_ne_zero, mass_w11]
  ring

/-- **The fluctuation of the curve of conductor 11 is orthogonal to the equilibrium**:
`Σ_i φ_i/w_i = 0` for the eigenvector `φ = w·ψ` (`brandt11_mulVec_phi11_0`), by
`sum_div_eq_zero_of_eigen` at `m = 2`. -/
theorem fluct11 : ∑ i, phi11_0 i / (w11 i : ℚ) = 0 :=
  sum_div_eq_zero_of_eigen (brandt11 2) (fun i ↦ (w11 i : ℚ))
    (fun i ↦ by exact_mod_cast (brandtTheta11.w_pos i).ne') (brandt11_balance two_ne_zero)
    (brandt11_row_sum two_ne_zero) (brandt11_mulVec_phi11_0 2)
    (by rw [lam11_0_eq 2 (by norm_num)]; exact_mod_cast (by decide +kernel : lamList11_0.getD 2 0 ≠ sigmaN 11 2))

end Level11

section Level17

open TauTrack.TernarySplit.Q17

theorem brandt17_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 2) :
    ∑ j, brandt17 m i j = (sigmaN 17 m : ℚ) := by
  rw [← brandtTheta17_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta17.row_sum m i, brandtTheta17_deg]

theorem brandt17_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 2) :
    (w17 j : ℚ) * brandt17 m i j = (w17 i : ℚ) * brandt17 m j i := by
  rw [← brandtTheta17_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta17.detailed_balance m i j
  rw [brandtTheta17_w] at this
  exact_mod_cast this

theorem mass_w17 : ∑ i, (1 : ℚ) / w17 i = (17 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w17]
  norm_num

/-- **The weighted theta total at level 17**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_17(m)·(17 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta17 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll17 i j) m : ℚ) / (w17 i * w17 j) =
      2 * sigmaN 17 m * ((17 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll17 i j) m : ℚ)) (fun i ↦ (w17 i : ℚ))
    (fun i ↦ brandt17_row_sum hm i) two_ne_zero, mass_w17]
  ring

/-- **The fluctuation of the curve of conductor 17 is orthogonal to the equilibrium**:
`Σ_i φ_i/w_i = 0` for the eigenvector `φ = w·ψ` (`brandt17_mulVec_phi17_0`), by
`sum_div_eq_zero_of_eigen` at `m = 2`. -/
theorem fluct17 : ∑ i, phi17_0 i / (w17 i : ℚ) = 0 :=
  sum_div_eq_zero_of_eigen (brandt17 2) (fun i ↦ (w17 i : ℚ))
    (fun i ↦ by exact_mod_cast (brandtTheta17.w_pos i).ne') (brandt17_balance two_ne_zero)
    (brandt17_row_sum two_ne_zero) (brandt17_mulVec_phi17_0 2)
    (by rw [lam17_0_eq 2 (by norm_num)]; exact_mod_cast (by decide +kernel : lamList17_0.getD 2 0 ≠ sigmaN 17 2))

end Level17

section Level19

open TauTrack.TernarySplit.Q19

theorem brandt19_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 2) :
    ∑ j, brandt19 m i j = (sigmaN 19 m : ℚ) := by
  rw [← brandtTheta19_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta19.row_sum m i, brandtTheta19_deg]

theorem brandt19_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 2) :
    (w19 j : ℚ) * brandt19 m i j = (w19 i : ℚ) * brandt19 m j i := by
  rw [← brandtTheta19_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta19.detailed_balance m i j
  rw [brandtTheta19_w] at this
  exact_mod_cast this

theorem mass_w19 : ∑ i, (1 : ℚ) / w19 i = (19 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w19]
  norm_num

/-- **The weighted theta total at level 19**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_19(m)·(19 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta19 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll19 i j) m : ℚ) / (w19 i * w19 j) =
      2 * sigmaN 19 m * ((19 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll19 i j) m : ℚ)) (fun i ↦ (w19 i : ℚ))
    (fun i ↦ brandt19_row_sum hm i) two_ne_zero, mass_w19]
  ring

/-- **The fluctuation of the curve of conductor 19 is orthogonal to the equilibrium**:
`Σ_i φ_i/w_i = 0` for the eigenvector `φ = w·ψ` (`brandt19_mulVec_phi19_0`), by
`sum_div_eq_zero_of_eigen` at `m = 2`. -/
theorem fluct19 : ∑ i, phi19_0 i / (w19 i : ℚ) = 0 :=
  sum_div_eq_zero_of_eigen (brandt19 2) (fun i ↦ (w19 i : ℚ))
    (fun i ↦ by exact_mod_cast (brandtTheta19.w_pos i).ne') (brandt19_balance two_ne_zero)
    (brandt19_row_sum two_ne_zero) (brandt19_mulVec_phi19_0 2)
    (by rw [lam19_0_eq 2 (by norm_num)]; exact_mod_cast (by decide +kernel : lamList19_0.getD 2 0 ≠ sigmaN 19 2))

end Level19

section Level43

open TauTrack.TernarySplit.Q43

theorem brandt43_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 4) :
    ∑ j, brandt43 m i j = (sigmaN 43 m : ℚ) := by
  rw [← brandtTheta43_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta43.row_sum m i, brandtTheta43_deg]

theorem brandt43_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 4) :
    (w43 j : ℚ) * brandt43 m i j = (w43 i : ℚ) * brandt43 m j i := by
  rw [← brandtTheta43_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta43.detailed_balance m i j
  rw [brandtTheta43_w] at this
  exact_mod_cast this

theorem mass_w43 : ∑ i, (1 : ℚ) / w43 i = (43 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w43]
  norm_num

/-- **The weighted theta total at level 43**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_43(m)·(43 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta43 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll43 i j) m : ℚ) / (w43 i * w43 j) =
      2 * sigmaN 43 m * ((43 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll43 i j) m : ℚ)) (fun i ↦ (w43 i : ℚ))
    (fun i ↦ brandt43_row_sum hm i) two_ne_zero, mass_w43]
  ring

end Level43

section Level53

open TauTrack.TernarySplit.Q53

theorem brandt53_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 5) :
    ∑ j, brandt53 m i j = (sigmaN 53 m : ℚ) := by
  rw [← brandtTheta53_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta53.row_sum m i, brandtTheta53_deg]

theorem brandt53_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 5) :
    (w53 j : ℚ) * brandt53 m i j = (w53 i : ℚ) * brandt53 m j i := by
  rw [← brandtTheta53_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta53.detailed_balance m i j
  rw [brandtTheta53_w] at this
  exact_mod_cast this

theorem mass_w53 : ∑ i, (1 : ℚ) / w53 i = (53 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w53]
  norm_num

/-- **The weighted theta total at level 53**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_53(m)·(53 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta53 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll53 i j) m : ℚ) / (w53 i * w53 j) =
      2 * sigmaN 53 m * ((53 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll53 i j) m : ℚ)) (fun i ↦ (w53 i : ℚ))
    (fun i ↦ brandt53_row_sum hm i) two_ne_zero, mass_w53]
  ring

end Level53

section Level61

open TauTrack.TernarySplit.Q61

theorem brandt61_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 5) :
    ∑ j, brandt61 m i j = (sigmaN 61 m : ℚ) := by
  rw [← brandtTheta61_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta61.row_sum m i, brandtTheta61_deg]

theorem brandt61_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 5) :
    (w61 j : ℚ) * brandt61 m i j = (w61 i : ℚ) * brandt61 m j i := by
  rw [← brandtTheta61_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta61.detailed_balance m i j
  rw [brandtTheta61_w] at this
  exact_mod_cast this

theorem mass_w61 : ∑ i, (1 : ℚ) / w61 i = (61 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w61]
  norm_num

/-- **The weighted theta total at level 61**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_61(m)·(61 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta61 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll61 i j) m : ℚ) / (w61 i * w61 j) =
      2 * sigmaN 61 m * ((61 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll61 i j) m : ℚ)) (fun i ↦ (w61 i : ℚ))
    (fun i ↦ brandt61_row_sum hm i) two_ne_zero, mass_w61]
  ring

end Level61

section Level67

open TauTrack.TernarySplit.Q67

theorem brandt67_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 6) :
    ∑ j, brandt67 m i j = (sigmaN 67 m : ℚ) := by
  rw [← brandtTheta67_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta67.row_sum m i, brandtTheta67_deg]

theorem brandt67_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 6) :
    (w67 j : ℚ) * brandt67 m i j = (w67 i : ℚ) * brandt67 m j i := by
  rw [← brandtTheta67_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta67.detailed_balance m i j
  rw [brandtTheta67_w] at this
  exact_mod_cast this

theorem mass_w67 : ∑ i, (1 : ℚ) / w67 i = (67 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w67]
  norm_num

/-- **The weighted theta total at level 67**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_67(m)·(67 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta67 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll67 i j) m : ℚ) / (w67 i * w67 j) =
      2 * sigmaN 67 m * ((67 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll67 i j) m : ℚ)) (fun i ↦ (w67 i : ℚ))
    (fun i ↦ brandt67_row_sum hm i) two_ne_zero, mass_w67]
  ring

end Level67

section Level73

open TauTrack.TernarySplit.Q73

theorem brandt73_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 6) :
    ∑ j, brandt73 m i j = (sigmaN 73 m : ℚ) := by
  rw [← brandtTheta73_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta73.row_sum m i, brandtTheta73_deg]

theorem brandt73_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 6) :
    (w73 j : ℚ) * brandt73 m i j = (w73 i : ℚ) * brandt73 m j i := by
  rw [← brandtTheta73_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta73.detailed_balance m i j
  rw [brandtTheta73_w] at this
  exact_mod_cast this

theorem mass_w73 : ∑ i, (1 : ℚ) / w73 i = (73 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w73]
  norm_num

/-- **The weighted theta total at level 73**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_73(m)·(73 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta73 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll73 i j) m : ℚ) / (w73 i * w73 j) =
      2 * sigmaN 73 m * ((73 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll73 i j) m : ℚ)) (fun i ↦ (w73 i : ℚ))
    (fun i ↦ brandt73_row_sum hm i) two_ne_zero, mass_w73]
  ring

/-- **The fluctuation of the curve of conductor 73 is orthogonal to the equilibrium**:
`Σ_i φ_i/w_i = 0` for the eigenvector `φ = w·ψ` (`brandt73_mulVec_phi73_0`), by
`sum_div_eq_zero_of_eigen` at `m = 2`. -/
theorem fluct73 : ∑ i, phi73_0 i / (w73 i : ℚ) = 0 :=
  sum_div_eq_zero_of_eigen (brandt73 2) (fun i ↦ (w73 i : ℚ))
    (fun i ↦ by exact_mod_cast (brandtTheta73.w_pos i).ne') (brandt73_balance two_ne_zero)
    (brandt73_row_sum two_ne_zero) (brandt73_mulVec_phi73_0 2)
    (by rw [lam73_0_eq 2 (by norm_num)]; exact_mod_cast (by decide +kernel : lamList73_0.getD 2 0 ≠ sigmaN 73 2))

end Level73

section Level89

open TauTrack.TernarySplit.Q89

theorem brandt89_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 8) :
    ∑ j, brandt89 m i j = (sigmaN 89 m : ℚ) := by
  rw [← brandtTheta89_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta89.row_sum m i, brandtTheta89_deg]

theorem brandt89_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 8) :
    (w89 j : ℚ) * brandt89 m i j = (w89 i : ℚ) * brandt89 m j i := by
  rw [← brandtTheta89_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta89.detailed_balance m i j
  rw [brandtTheta89_w] at this
  exact_mod_cast this

theorem mass_w89 : ∑ i, (1 : ℚ) / w89 i = (89 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w89]
  norm_num

/-- **The weighted theta total at level 89**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_89(m)·(89 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta89 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll89 i j) m : ℚ) / (w89 i * w89 j) =
      2 * sigmaN 89 m * ((89 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll89 i j) m : ℚ)) (fun i ↦ (w89 i : ℚ))
    (fun i ↦ brandt89_row_sum hm i) two_ne_zero, mass_w89]
  ring

/-- **The fluctuation of the curve of conductor 89 is orthogonal to the equilibrium**:
`Σ_i φ_i/w_i = 0` for the eigenvector `φ = w·ψ` (`brandt89_mulVec_phi89_0`), by
`sum_div_eq_zero_of_eigen` at `m = 2`. -/
theorem fluct89 : ∑ i, phi89_0 i / (w89 i : ℚ) = 0 :=
  sum_div_eq_zero_of_eigen (brandt89 2) (fun i ↦ (w89 i : ℚ))
    (fun i ↦ by exact_mod_cast (brandtTheta89.w_pos i).ne') (brandt89_balance two_ne_zero)
    (brandt89_row_sum two_ne_zero) (brandt89_mulVec_phi89_0 2)
    (by rw [lam89_0_eq 2 (by norm_num)]; exact_mod_cast (by decide +kernel : lamList89_0.getD 2 0 ≠ sigmaN 89 2))

end Level89

section Level109

open TauTrack.TernarySplit.Q109

theorem brandt109_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 9) :
    ∑ j, brandt109 m i j = (sigmaN 109 m : ℚ) := by
  rw [← brandtTheta109_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta109.row_sum m i, brandtTheta109_deg]

theorem brandt109_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 9) :
    (w109 j : ℚ) * brandt109 m i j = (w109 i : ℚ) * brandt109 m j i := by
  rw [← brandtTheta109_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta109.detailed_balance m i j
  rw [brandtTheta109_w] at this
  exact_mod_cast this

theorem mass_w109 : ∑ i, (1 : ℚ) / w109 i = (109 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w109]
  norm_num

/-- **The weighted theta total at level 109**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_109(m)·(109 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta109 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll109 i j) m : ℚ) / (w109 i * w109 j) =
      2 * sigmaN 109 m * ((109 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll109 i j) m : ℚ)) (fun i ↦ (w109 i : ℚ))
    (fun i ↦ brandt109_row_sum hm i) two_ne_zero, mass_w109]
  ring

end Level109

section Level113

open TauTrack.TernarySplit.Q113

theorem brandt113_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 10) :
    ∑ j, brandt113 m i j = (sigmaN 113 m : ℚ) := by
  rw [← brandtTheta113_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta113.row_sum m i, brandtTheta113_deg]

theorem brandt113_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 10) :
    (w113 j : ℚ) * brandt113 m i j = (w113 i : ℚ) * brandt113 m j i := by
  rw [← brandtTheta113_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta113.detailed_balance m i j
  rw [brandtTheta113_w] at this
  exact_mod_cast this

theorem mass_w113 : ∑ i, (1 : ℚ) / w113 i = (113 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w113]
  norm_num

/-- **The weighted theta total at level 113**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_113(m)·(113 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta113 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll113 i j) m : ℚ) / (w113 i * w113 j) =
      2 * sigmaN 113 m * ((113 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll113 i j) m : ℚ)) (fun i ↦ (w113 i : ℚ))
    (fun i ↦ brandt113_row_sum hm i) two_ne_zero, mass_w113]
  ring

/-- **The fluctuation of the curve of conductor 113 is orthogonal to the equilibrium**:
`Σ_i φ_i/w_i = 0` for the eigenvector `φ = w·ψ` (`brandt113_mulVec_phi113_0`), by
`sum_div_eq_zero_of_eigen` at `m = 2`. -/
theorem fluct113 : ∑ i, phi113_0 i / (w113 i : ℚ) = 0 :=
  sum_div_eq_zero_of_eigen (brandt113 2) (fun i ↦ (w113 i : ℚ))
    (fun i ↦ by exact_mod_cast (brandtTheta113.w_pos i).ne') (brandt113_balance two_ne_zero)
    (brandt113_row_sum two_ne_zero) (brandt113_mulVec_phi113_0 2)
    (by rw [lam113_0_eq 2 (by norm_num)]; exact_mod_cast (by decide +kernel : lamList113_0.getD 2 0 ≠ sigmaN 113 2))

end Level113

section Level163

open TauTrack.TernarySplit.Q163

theorem brandt163_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 14) :
    ∑ j, brandt163 m i j = (sigmaN 163 m : ℚ) := by
  rw [← brandtTheta163_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta163.row_sum m i, brandtTheta163_deg]

theorem brandt163_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 14) :
    (w163 j : ℚ) * brandt163 m i j = (w163 i : ℚ) * brandt163 m j i := by
  rw [← brandtTheta163_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta163.detailed_balance m i j
  rw [brandtTheta163_w] at this
  exact_mod_cast this

theorem mass_w163 : ∑ i, (1 : ℚ) / w163 i = (163 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w163]
  norm_num

/-- **The weighted theta total at level 163**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_163(m)·(163 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta163 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll163 i j) m : ℚ) / (w163 i * w163 j) =
      2 * sigmaN 163 m * ((163 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll163 i j) m : ℚ)) (fun i ↦ (w163 i : ℚ))
    (fun i ↦ brandt163_row_sum hm i) two_ne_zero, mass_w163]
  ring

end Level163

section Level197

open TauTrack.TernarySplit.Q197

theorem brandt197_row_sum {m : ℕ} (hm : m ≠ 0) (i : Fin 17) :
    ∑ j, brandt197 m i j = (sigmaN 197 m : ℚ) := by
  rw [← brandtTheta197_B hm]
  simp only [Matrix.map_apply]
  rw [← Int.cast_sum, brandtTheta197.row_sum m i, brandtTheta197_deg]

theorem brandt197_balance {m : ℕ} (hm : m ≠ 0) (i j : Fin 17) :
    (w197 j : ℚ) * brandt197 m i j = (w197 i : ℚ) * brandt197 m j i := by
  rw [← brandtTheta197_B hm]
  simp only [Matrix.map_apply]
  have := brandtTheta197.detailed_balance m i j
  rw [brandtTheta197_w] at this
  exact_mod_cast this

theorem mass_w197 : ∑ i, (1 : ℚ) / w197 i = (197 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w197]
  norm_num

/-- **The weighted theta total at level 197**: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_197(m)·(197 − 1)/12`
for `m ≠ 0`. -/
theorem weightedTheta197 {m : ℕ} (hm : m ≠ 0) :
    ∑ i, ∑ j, (r2 (latAll197 i j) m : ℚ) / (w197 i * w197 j) =
      2 * sigmaN 197 m * ((197 : ℚ) - 1) / 12 := by
  rw [sum_div_mul_eq_of_row_sum (fun i j ↦ (r2 (latAll197 i j) m : ℚ)) (fun i ↦ (w197 i : ℚ))
    (fun i ↦ brandt197_row_sum hm i) two_ne_zero, mass_w197]
  ring

end Level197

end TauTrack.Corners.Trace
