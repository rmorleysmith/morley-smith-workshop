import TauTrack.TernarySplit.Level389AllSpec
import TauTrack.TernarySplit.Brandt389Table
import TauTrack.BSDLadder.Newform389

/-!
# Level 389: unit groups, Brandt matrices and Eichler's theta identity

Let `O_0, …, O_32` be the orders of `Quat389Orders.lean` (the right orders of the ideals
`I_0, …, I_32` of `O_0`), `L_ij = latAll389 i j` the lattice `I_i⁻¹ I_j` with the form `2 nrd / n`
(`Level389AllSpec.lean`), `r_ij(2m)` its representation numbers, `φ = phi389`, `w = w389`, and
`f = newform389` the newform of 389a1 (`BSDLadder/Newform389.lean`).

**Units.**
* `card_units_order389`: **`#O_i^× = 2 w_i`**, from the elements of reduced norm `1`
  (`GrossZagier.unitsEquivNrdOne`) and the theta series of `O_i = I_i⁻¹ I_i`.
* `mass389`: `Σ_i 1/w_i = (389 − 1)/12`; `mass_units389`: `Σ_i 2/#O_i^× = (389 − 1)/12`.

**Brandt matrices.** `brandt389 m i j = r_ij(2m) / (2 w_j)` (the convention of
`GrossZagier/QuaternionBrandtSystem.lean`: `B₁₁(m)` there).
* `brandt389_one`: `B(1) = 1` (no two of the `I_i` differ by an element of the right norm).
* `eichler389`: **Eichler's theta identity** `Σ_j (φ_j / 2w_j) θ_{L_ij} = φ_i f` on `ℍ`, for every
  class `i`: a combination of 55 theta series with weights summing to 0 is a cusp form on
  `Γ₀(389)` (`Newform389.combCusp`), its first 66 coefficients vanish (`eichCheck389_k`, from the
  theta tables), so it is 0 by Sturm's bound (`Newform389.cuspForm389_eq_zero_of_coeff`).
* `eichler389_coeff`: `Σ_j φ_j r_ij(2m) = φ_i R(m)` for every `m`, `R(m) = 2 a_m(f)`.
* `brandt389_mulVec`: **`B(m) φ = a_m(f) φ` for every `m ≥ 0`** (with `a_m(f) = R(m)/2`,
  `coeff_newform389`); `brandt389_two`, `brandt389_three`, `brandt389_five`, `brandt389_seven`:
  `B(2) φ = −2 φ`, `B(3) φ = −2 φ`, `B(5) φ = −3 φ`, `B(7) φ = −5 φ`.

Classical links (recalled): H. Brandt (1943) and M. Eichler, *Über die Darstellbarkeit von
Modulformen durch Thetareihen* (1955), for Brandt matrices and the theta identity; A. Pizer,
*An algorithm for computing modular forms on `Γ₀(N)`* (1980); B. Gross, *Heights and the special
values of L-series* (1987), §2–§5, for the eigenvector of 389a1 and the mass `Σ 1/w_i = (p − 1)/12`
(Eichler's mass formula); J. Sturm (1987) for the bound.
-/

open Quaternion Matrix ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.General TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.Gross389
open TauTrack.TernarySplit.Quat389 TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder TauTrack.BSDLadder.X0ThreeEightyNine TauTrack.BSDLadder.Newform389

/-! ## The theta table -/

/-- `r_ij(2m)`, `m ≤ 65`, for all `i, j`. -/
def shAll389 (i j : Fin 33) : List ℕ := if i ≤ j then shUp389 i j else shUp389 j i

theorem agreeAll389 (i j : Fin 33) : AgreeTo 65 (thetaZ (latAll389 i j)) (zN (shAll389 i j)) := by
  unfold latAll389 shAll389
  split_ifs with h
  · exact agreeUp389 i j h
  · exact agreeUp389 j i (le_of_lt (not_le.mp h))

/-- **`r_ij(2m)` for `m ≤ 65`**, from the theta table. -/
theorem rep_latAll389 (i j : Fin 33) {m : ℕ} (hm : m ≤ 65) :
    Newform389.rep (latAll389 i j).G (2 * m) = (shAll389 i j).getD m 0 := by
  have h := agreeAll389 i j m hm
  rw [coeff_thetaZ, zN] at h
  have e := Gram389.representationNumber_eq_rep (latAll389 i j) (2 * m)
  push_cast at e h
  rw [e] at h
  exact_mod_cast h

/-! ## Units -/

set_option maxRecDepth 20000 in
theorem qglueAll389_n_diag (i : Fin 33) : (qglueAll389 i i).n = 1 := by
  simp only [qglueAll389, le_refl, ite_true]
  fin_cases i <;> exact (by norm_num : ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1)

theorem sh_diag389 : ∀ i : Fin 33, (shAll389 i i).getD 1 0 = 2 * w389 i := by
  decide +kernel

/-- **`#O_i^× = 2 w_i`**: the units of `O_i` are its elements of reduced norm `1`, counted by the
coefficient of `q` in the theta series of `O_i = I_i⁻¹ I_i`. -/
theorem card_units_order389 (i : Fin 33) : Nat.card (order389 i)ˣ = 2 * w389 i := by
  have hl := latt_qglueAll389 i i
  rw [min_self, unitOrder389_eq] at hl
  have hO : (order389 i : Set B389) = Set.range (ofCoord (qglueAll389 i i).b) := by
    rw [coe_order389, ← hl, coe_latt]
  rw [(qglueAll389 i i).card_units (qglueAll389_n_diag i) (order389 i) hO
    (fun x hx ↦ star_mem_order389 i hx), qglueAll389_L]
  have e := Gram389.representationNumber_eq_rep (latAll389 i i) 2
  have e2 := rep_latAll389 i i (m := 1) (by norm_num)
  rw [Nat.cast_one, mul_one] at e2
  push_cast at e
  rw [e, e2, sh_diag389 i]

/-- The mass: `Σ_i 1/w_i = (389 − 1)/12`. -/
theorem mass389 : ∑ i : Fin 33, (1 : ℚ) / w389 i = (389 - 1) / 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w389]
  norm_num

/-- **The mass from the unit groups**: `Σ_i 2/#O_i^× = Σ_i 1/w_i = (389 − 1)/12`. -/
theorem mass_units389 : ∑ i : Fin 33, (2 : ℚ) / Nat.card (order389 i)ˣ = (389 - 1) / 12 := by
  rw [← mass389]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_units_order389]
  have : (w389 i : ℚ) ≠ 0 := by
    have : w389 i ≠ 0 := by fin_cases i <;> decide
    exact_mod_cast this
  push_cast
  field_simp

/-! ## Brandt matrices -/

/-- **The Brandt matrix** `B(m)_ij = r_ij(2m) / (2 w_j)`, `r_ij` the representation numbers of
`I_i⁻¹ I_j` with the form `2 nrd / n`. -/
noncomputable def brandt389 (m : ℕ) : Matrix (Fin 33) (Fin 33) ℚ :=
  fun i j ↦ (Newform389.rep (latAll389 i j).G (2 * m) : ℚ) / (2 * w389 j)

theorem sh_one389 : ∀ i j : Fin 33, (shAll389 i j).getD 1 0 = if i = j then 2 * w389 i else 0 := by
  decide +kernel

/-- **`B(1) = 1`**: `I_i⁻¹ I_j` has no vector of norm `2` for `i ≠ j`, and `2 w_i` of them for
`i = j`. -/
theorem brandt389_one : brandt389 1 = 1 := by
  ext i j
  have e := rep_latAll389 i j (m := 1) (by norm_num)
  rw [Nat.cast_one, mul_one] at e
  have : (w389 j : ℚ) ≠ 0 := by
    have : w389 j ≠ 0 := by fin_cases j <;> decide
    exact_mod_cast this
  simp only [brandt389, Matrix.one_apply, Nat.cast_one, mul_one]
  rw [e, sh_one389]
  split_ifs with h
  · subst h; push_cast; field_simp
  · simp

/-! ## Eichler's theta identity -/

theorem sum_phi389 : ∑ j : Fin 33, phi389 j = 0 := by decide

theorem phi_div_w389 (j : Fin 33) : (phi389 j : ℚ) / w389 j = phi389 j := by
  fin_cases j <;> norm_num [phi389, w389]

/-- The lattices of row `i` followed by the 22 lattices of `Newform389`. -/
noncomputable def eichL389 (i : Fin 33) : Fin (33 + 22) → Gram389 :=
  Fin.append (fun j ↦ latAll389 i j) Ls

/-- The weights `φ_j` and `−φ_i vₖ`. -/
def eichW389 (i : Fin 33) : Fin (33 + 22) → ℤ :=
  Fin.append (fun j ↦ phi389 j) (fun k ↦ -(phi389 i * vv k))

theorem sum_eichW389 (i : Fin 33) : ∑ k, eichW389 i k = 0 := by
  rw [eichW389, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [sum_phi389, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_vv]
  simp

theorem R_eq_an389 {m : ℕ} (hm : m < 67) : Newform389.R m = 2 * an389.getD m 0 := by
  have h2 := qExpansion_newform389_coeff_eq m hm
  rw [qExpansion_newform389_coeff] at h2
  have : (Newform389.R m : ℂ) = ((2 * an389.getD m 0 : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * h2
  exact_mod_cast this

/-- The coefficients of the combination of row `i`: `½ (Σ_j φ_j r_ij(2m) − φ_i R(m))`. -/
theorem coeff_eich389 (i : Fin 33) (m : ℕ) :
    (qExpansion 1 (combCusp (eichL389 i) (eichW389 i) (sum_eichW389 i))).coeff m =
      (1 / 2 : ℂ) * ((∑ j, phi389 j * (Newform389.rep (latAll389 i j).G (2 * m) : ℤ) -
        phi389 i * Newform389.R m : ℤ) : ℂ) := by
  rw [qExpansion_combCusp_coeff, Fin.sum_univ_add]
  simp only [eichL389, eichW389, Fin.append_left, Fin.append_right, Ls_G]
  congr 1
  rw [Newform389.R, Fin.sum_univ_eq_sum_range
    (fun k ↦ ((-(phi389 i * vv k) : ℤ) : ℂ) * ((Newform389.rep (Gs k) (2 * m) : ℕ) : ℂ)) 22,
    Finset.mul_sum]
  push_cast
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The finite check of row `i`: `Σ_j φ_j r_ij(2m) = 2 φ_i a_m` for `m < 66`. -/
def eichCheck389 (i : Fin 33) : Prop :=
  ∀ m < 66, ∑ j : Fin 33, phi389 j * ((shAll389 i j).getD m 0 : ℤ) =
    phi389 i * (2 * an389.getD m 0)

instance (i : Fin 33) : Decidable (eichCheck389 i) := by
  unfold eichCheck389; infer_instance

theorem eichCheck389_0 : eichCheck389 0 := by
  decide +kernel

theorem eichCheck389_1 : eichCheck389 1 := by
  decide +kernel

theorem eichCheck389_2 : eichCheck389 2 := by
  decide +kernel

theorem eichCheck389_3 : eichCheck389 3 := by
  decide +kernel

theorem eichCheck389_4 : eichCheck389 4 := by
  decide +kernel

theorem eichCheck389_5 : eichCheck389 5 := by
  decide +kernel

theorem eichCheck389_6 : eichCheck389 6 := by
  decide +kernel

theorem eichCheck389_7 : eichCheck389 7 := by
  decide +kernel

theorem eichCheck389_8 : eichCheck389 8 := by
  decide +kernel

theorem eichCheck389_9 : eichCheck389 9 := by
  decide +kernel

theorem eichCheck389_10 : eichCheck389 10 := by
  decide +kernel

theorem eichCheck389_11 : eichCheck389 11 := by
  decide +kernel

theorem eichCheck389_12 : eichCheck389 12 := by
  decide +kernel

theorem eichCheck389_13 : eichCheck389 13 := by
  decide +kernel

theorem eichCheck389_14 : eichCheck389 14 := by
  decide +kernel

theorem eichCheck389_15 : eichCheck389 15 := by
  decide +kernel

theorem eichCheck389_16 : eichCheck389 16 := by
  decide +kernel

theorem eichCheck389_17 : eichCheck389 17 := by
  decide +kernel

theorem eichCheck389_18 : eichCheck389 18 := by
  decide +kernel

theorem eichCheck389_19 : eichCheck389 19 := by
  decide +kernel

theorem eichCheck389_20 : eichCheck389 20 := by
  decide +kernel

theorem eichCheck389_21 : eichCheck389 21 := by
  decide +kernel

theorem eichCheck389_22 : eichCheck389 22 := by
  decide +kernel

theorem eichCheck389_23 : eichCheck389 23 := by
  decide +kernel

theorem eichCheck389_24 : eichCheck389 24 := by
  decide +kernel

theorem eichCheck389_25 : eichCheck389 25 := by
  decide +kernel

theorem eichCheck389_26 : eichCheck389 26 := by
  decide +kernel

theorem eichCheck389_27 : eichCheck389 27 := by
  decide +kernel

theorem eichCheck389_28 : eichCheck389 28 := by
  decide +kernel

theorem eichCheck389_29 : eichCheck389 29 := by
  decide +kernel

theorem eichCheck389_30 : eichCheck389 30 := by
  decide +kernel

theorem eichCheck389_31 : eichCheck389 31 := by
  decide +kernel

theorem eichCheck389_32 : eichCheck389 32 := by
  decide +kernel

theorem eichCheck389_all (i : Fin 33) : eichCheck389 i := by
  fin_cases i
  · exact eichCheck389_0
  · exact eichCheck389_1
  · exact eichCheck389_2
  · exact eichCheck389_3
  · exact eichCheck389_4
  · exact eichCheck389_5
  · exact eichCheck389_6
  · exact eichCheck389_7
  · exact eichCheck389_8
  · exact eichCheck389_9
  · exact eichCheck389_10
  · exact eichCheck389_11
  · exact eichCheck389_12
  · exact eichCheck389_13
  · exact eichCheck389_14
  · exact eichCheck389_15
  · exact eichCheck389_16
  · exact eichCheck389_17
  · exact eichCheck389_18
  · exact eichCheck389_19
  · exact eichCheck389_20
  · exact eichCheck389_21
  · exact eichCheck389_22
  · exact eichCheck389_23
  · exact eichCheck389_24
  · exact eichCheck389_25
  · exact eichCheck389_26
  · exact eichCheck389_27
  · exact eichCheck389_28
  · exact eichCheck389_29
  · exact eichCheck389_30
  · exact eichCheck389_31
  · exact eichCheck389_32

/-- The combination of row `i` is the zero cusp form (Sturm's bound). -/
theorem eichCusp389_eq_zero (i : Fin 33) :
    combCusp (eichL389 i) (eichW389 i) (sum_eichW389 i) = 0 := by
  refine cuspForm389_eq_zero_of_coeff _ fun m hm ↦ ?_
  rw [coeff_eich389]
  have hsum : ∑ j, phi389 j * (Newform389.rep (latAll389 i j).G (2 * m) : ℤ) =
      ∑ j, phi389 j * ((shAll389 i j).getD m 0 : ℤ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [rep_latAll389 i j (by omega)]
  rw [hsum, eichCheck389_all i m hm, R_eq_an389 (by omega)]
  simp

/-- **Eichler's relation on coefficients**: `Σ_j φ_j r_ij(2m) = φ_i R(m)` for every `m`. -/
theorem eichler389_coeff (i : Fin 33) (m : ℕ) :
    ∑ j, phi389 j * (Newform389.rep (latAll389 i j).G (2 * m) : ℤ) = phi389 i * Newform389.R m := by
  have h := coeff_eich389 i m
  rw [eichCusp389_eq_zero, FunLike.coe_zero, qExpansion_zero, map_zero] at h
  have h' : ((∑ j, phi389 j * (Newform389.rep (latAll389 i j).G (2 * m) : ℤ) -
      phi389 i * Newform389.R m : ℤ) : ℂ) = 0 := by
    linear_combination -2 * h
  exact sub_eq_zero.mp (by exact_mod_cast h')

/-- **Eichler's theta identity** `Σ_j (φ_j / 2w_j) θ_{I_i⁻¹ I_j} = φ_i f` on `ℍ`, for every class
`i`, `f` the newform of 389a1. -/
theorem eichler389 (i : Fin 33) (τ : UpperHalfPlane) :
    ∑ j, ((phi389 j : ℂ) / (2 * w389 j)) * (latAll389 i j).thetaForm τ =
      (phi389 i : ℂ) * newform389.toCuspForm τ := by
  have h := congrFun (congrArg (⇑) (eichCusp389_eq_zero i)) τ
  rw [coe_combCusp, comb_apply, FunLike.coe_zero, Pi.zero_apply, Fin.sum_univ_add] at h
  simp only [eichL389, eichW389, Fin.append_left, Fin.append_right] at h
  rw [coe_newform389, cusp389, coe_combCusp, comb_apply]
  have hw : ∀ j, (phi389 j : ℂ) / (2 * w389 j) = (phi389 j : ℂ) / 2 := by
    intro j
    have h1 : (phi389 j : ℂ) / (w389 j : ℂ) = (phi389 j : ℂ) := by exact_mod_cast phi_div_w389 j
    calc (phi389 j : ℂ) / (2 * w389 j) = ((phi389 j : ℂ) / (w389 j : ℂ)) / 2 := by ring
      _ = _ := by rw [h1]
  simp_rw [hw]
  push_cast at h
  have e1 : ∑ x : Fin 22, -((phi389 i : ℂ) * (vv x : ℂ)) * (Ls x).thetaForm τ =
      -((phi389 i : ℂ) * ∑ k : Fin 22, (vv k : ℂ) * (Ls k).thetaForm τ) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have e2 : ∑ j, (phi389 j : ℂ) / 2 * (latAll389 i j).thetaForm τ =
      (1 / 2) * ∑ j, (phi389 j : ℂ) * (latAll389 i j).thetaForm τ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e1] at h
  rw [e2]
  linear_combination h

/-! ## `φ` is an eigenvector of every Brandt matrix -/

/-- `a_m(f) = R(m)/2`. -/
theorem coeff_newform389 (m : ℕ) :
    (qExpansion 1 newform389.toCuspForm).coeff m = (((Newform389.R m : ℚ) / 2 : ℚ) : ℂ) := by
  rw [qExpansion_newform389_coeff]
  push_cast
  ring

/-- **`B(m) φ = a_m(f) φ` for every `m`**, `a_m(f) = R(m)/2` (`coeff_newform389`). -/
theorem brandt389_mulVec (m : ℕ) :
    brandt389 m *ᵥ (fun j ↦ (phi389 j : ℚ)) =
      ((Newform389.R m : ℚ) / 2) • (fun j ↦ (phi389 j : ℚ)) := by
  funext i
  have h := eichler389_coeff i m
  have hq : (∑ j, (phi389 j : ℚ) * (Newform389.rep (latAll389 i j).G (2 * m) : ℚ)) =
      (phi389 i : ℚ) * Newform389.R m := by exact_mod_cast h
  simp only [Matrix.mulVec, dotProduct, brandt389, Pi.smul_apply, smul_eq_mul]
  have e : ∀ j, (Newform389.rep (latAll389 i j).G (2 * m) : ℚ) / (2 * w389 j) * phi389 j =
      (phi389 j : ℚ) * (Newform389.rep (latAll389 i j).G (2 * m) : ℚ) / 2 := by
    intro j
    calc (Newform389.rep (latAll389 i j).G (2 * m) : ℚ) / (2 * w389 j) * phi389 j =
        (Newform389.rep (latAll389 i j).G (2 * m) : ℚ) * ((phi389 j : ℚ) / w389 j) / 2 := by ring
      _ = _ := by rw [phi_div_w389]; ring
  simp_rw [e, ← Finset.sum_div, hq]
  ring

theorem brandt389_eigen_of_lt {m : ℕ} (hm : m < 67) :
    brandt389 m *ᵥ (fun j ↦ (phi389 j : ℚ)) = (an389.getD m 0 : ℚ) • (fun j ↦ (phi389 j : ℚ)) := by
  rw [brandt389_mulVec, R_eq_an389 hm]
  push_cast
  ring_nf

/-- **`B(2) φ = −2 φ`** (`a₂ = −2`). -/
theorem brandt389_two : brandt389 2 *ᵥ (fun j ↦ (phi389 j : ℚ)) = (-2 : ℚ) • fun j ↦ (phi389 j : ℚ) := by
  rw [brandt389_eigen_of_lt (by norm_num)]; rfl

/-- **`B(3) φ = −2 φ`** (`a₃ = −2`). -/
theorem brandt389_three : brandt389 3 *ᵥ (fun j ↦ (phi389 j : ℚ)) = (-2 : ℚ) • fun j ↦ (phi389 j : ℚ) := by
  rw [brandt389_eigen_of_lt (by norm_num)]; rfl

/-- **`B(5) φ = −3 φ`** (`a₅ = −3`). -/
theorem brandt389_five : brandt389 5 *ᵥ (fun j ↦ (phi389 j : ℚ)) = (-3 : ℚ) • fun j ↦ (phi389 j : ℚ) := by
  rw [brandt389_eigen_of_lt (by norm_num)]; rfl

/-- **`B(7) φ = −5 φ`** (`a₇ = −5`). -/
theorem brandt389_seven : brandt389 7 *ᵥ (fun j ↦ (phi389 j : ℚ)) = (-5 : ℚ) • fun j ↦ (phi389 j : ℚ) := by
  rw [brandt389_eigen_of_lt (by norm_num)]; rfl

end TauTrack.TernarySplit.Level389
