import TauTrack.TernarySplit.Gross389Weight2

/-!
# Gross's ternary lattices at 389 and the forms `S ⊕ ⟨1⟩` of level 3112

Data for Gross's ternary relation of 389a1 (task T016; STRUCTURES 1.304, 1.305).

* `S389_i`, `S389 i` (`i < 33`): **Gross's ternary lattice** `S_i = {2z − trd z : z ∈ O_i}` of the
  right order `O_i` of the `i`-th left ideal class of a maximal order of the quaternion algebra
  ramified at `389` and `∞`, as the (LLL-reduced) Gram matrix of `nrd`, so `tf (S389 i) y = nrd`
  of the vector `y` (determinant `4·389²`).
* `phi389`: the 389a1 vector `φ`, the kernel of `B(2) + 2` (the Brandt matrix at 2; `a₂ = −2`).
  `w389 i = |O_i^×|/2`.
* `quat389_t : EvenQuatGram 3112` for the 14 representatives `t` of the theta classes with nonzero
  weight: **`S_t ⊕ ⟨1⟩`, Gram matrix `2S_t ⊕ 2`, is an even quaternary form of level 3112 = 8·389**
  (`A = 3112·G⁻¹` integral with even diagonal, `det = 3112²`). `qf_quat389_t`: its form is
  `2(S_t(y) + d²)`.
* `R_S389_i`: inside each theta class the lattices are isometric (an explicit `U ∈ GL₃(ℤ)`), so
  their counts agree.

The quaternionic computations (classes, right orders, Gross lattices, the Brandt matrix and its
kernel, the theta classes and the isometries) are in `scripts/numerics/ternary_split/gen_gross389.py`,
which generated this file; the Lean statements below are about the Gram matrices.
-/

open Matrix

namespace TauTrack.TernarySplit.Gross389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit
open TauTrack.TernarySplit.Weight2

/-- Gross's lattice `S_0` (Gram of `nrd`). -/
def S389_0 : Matrix (Fin 3) (Fin 3) ℤ := !![8, -2, 4; -2, 195, -1; 4, -1, 391]

/-- Gross's lattice `S_1` (Gram of `nrd`). -/
def S389_1 : Matrix (Fin 3) (Fin 3) ℤ := !![32, -14, -6; -14, 152, -46; -6, -46, 147]

/-- Gross's lattice `S_2` (Gram of `nrd`). -/
def S389_2 : Matrix (Fin 3) (Fin 3) ℤ := !![32, -6, -14; -6, 147, -46; -14, -46, 152]

/-- Gross's lattice `S_3` (Gram of `nrd`). -/
def S389_3 : Matrix (Fin 3) (Fin 3) ℤ := !![39, 18, 4; 18, 128, -58; 4, -58, 160]

/-- Gross's lattice `S_4` (Gram of `nrd`). -/
def S389_4 : Matrix (Fin 3) (Fin 3) ℤ := !![56, -6, 2; -6, 84, -28; 2, -28, 139]

/-- Gross's lattice `S_5` (Gram of `nrd`). -/
def S389_5 : Matrix (Fin 3) (Fin 3) ℤ := !![56, -6, -2; -6, 84, 28; -2, 28, 139]

/-- Gross's lattice `S_6` (Gram of `nrd`). -/
def S389_6 : Matrix (Fin 3) (Fin 3) ℤ := !![39, 18, -4; 18, 128, 58; -4, 58, 160]

/-- Gross's lattice `S_7` (Gram of `nrd`). -/
def S389_7 : Matrix (Fin 3) (Fin 3) ℤ := !![39, -11, 14; -11, 43, 16; 14, 16, 404]

/-- Gross's lattice `S_8` (Gram of `nrd`). -/
def S389_8 : Matrix (Fin 3) (Fin 3) ℤ := !![39, -2, 1; -2, 40, -20; 1, -20, 399]

/-- Gross's lattice `S_9` (Gram of `nrd`). -/
def S389_9 : Matrix (Fin 3) (Fin 3) ℤ := !![71, -35, 6; -35, 83, 8; 6, 8, 132]

/-- Gross's lattice `S_10` (Gram of `nrd`). -/
def S389_10 : Matrix (Fin 3) (Fin 3) ℤ := !![56, -22, -26; -22, 92, 38; -26, 38, 151]

/-- Gross's lattice `S_11` (Gram of `nrd`). -/
def S389_11 : Matrix (Fin 3) (Fin 3) ℤ := !![56, -22, 26; -22, 92, -38; 26, -38, 151]

/-- Gross's lattice `S_12` (Gram of `nrd`). -/
def S389_12 : Matrix (Fin 3) (Fin 3) ℤ := !![71, -35, -6; -35, 83, -8; -6, -8, 132]

/-- Gross's lattice `S_13` (Gram of `nrd`). -/
def S389_13 : Matrix (Fin 3) (Fin 3) ℤ := !![15, -2, -1; -2, 104, 52; -1, 52, 415]

/-- Gross's lattice `S_14` (Gram of `nrd`). -/
def S389_14 : Matrix (Fin 3) (Fin 3) ℤ := !![40, 18, 20; 18, 47, 9; 20, 9, 399]

/-- Gross's lattice `S_15` (Gram of `nrd`). -/
def S389_15 : Matrix (Fin 3) (Fin 3) ℤ := !![71, -33, 32; -33, 103, 18; 32, 18, 124]

/-- Gross's lattice `S_16` (Gram of `nrd`). -/
def S389_16 : Matrix (Fin 3) (Fin 3) ℤ := !![47, -15, 8; -15, 71, 14; 8, 14, 200]

/-- Gross's lattice `S_17` (Gram of `nrd`). -/
def S389_17 : Matrix (Fin 3) (Fin 3) ℤ := !![48, 18, 16; 18, 104, 6; 16, 6, 135]

/-- Gross's lattice `S_18` (Gram of `nrd`). -/
def S389_18 : Matrix (Fin 3) (Fin 3) ℤ := !![23, -4, -1; -4, 136, 34; -1, 34, 203]

/-- Gross's lattice `S_19` (Gram of `nrd`). -/
def S389_19 : Matrix (Fin 3) (Fin 3) ℤ := !![23, -4, 1; -4, 136, -34; 1, -34, 203]

/-- Gross's lattice `S_20` (Gram of `nrd`). -/
def S389_20 : Matrix (Fin 3) (Fin 3) ℤ := !![48, 18, -16; 18, 104, -6; -16, -6, 135]

/-- Gross's lattice `S_21` (Gram of `nrd`). -/
def S389_21 : Matrix (Fin 3) (Fin 3) ℤ := !![47, 15, -8; 15, 71, 14; -8, 14, 200]

/-- Gross's lattice `S_22` (Gram of `nrd`). -/
def S389_22 : Matrix (Fin 3) (Fin 3) ℤ := !![71, -33, -32; -33, 103, -18; -32, -18, 124]

/-- Gross's lattice `S_23` (Gram of `nrd`). -/
def S389_23 : Matrix (Fin 3) (Fin 3) ℤ := !![15, 7, 4; 7, 107, -50; 4, -50, 416]

/-- Gross's lattice `S_24` (Gram of `nrd`). -/
def S389_24 : Matrix (Fin 3) (Fin 3) ℤ := !![47, 19, 11; 19, 107, 21; 11, 21, 135]

/-- Gross's lattice `S_25` (Gram of `nrd`). -/
def S389_25 : Matrix (Fin 3) (Fin 3) ℤ := !![47, -19, -11; -19, 107, 21; -11, 21, 135]

/-- Gross's lattice `S_26` (Gram of `nrd`). -/
def S389_26 : Matrix (Fin 3) (Fin 3) ℤ := !![27, -8, -4; -8, 60, 30; -4, 30, 404]

/-- Gross's lattice `S_27` (Gram of `nrd`). -/
def S389_27 : Matrix (Fin 3) (Fin 3) ℤ := !![31, 9, 10; 9, 103, 28; 10, 28, 204]

/-- Gross's lattice `S_28` (Gram of `nrd`). -/
def S389_28 : Matrix (Fin 3) (Fin 3) ℤ := !![12, 4, -6; 4, 131, -2; -6, -2, 392]

/-- Gross's lattice `S_29` (Gram of `nrd`). -/
def S389_29 : Matrix (Fin 3) (Fin 3) ℤ := !![23, -10, 5; -10, 72, -36; 5, -36, 407]

/-- Gross's lattice `S_30` (Gram of `nrd`). -/
def S389_30 : Matrix (Fin 3) (Fin 3) ℤ := !![31, -9, 10; -9, 103, -28; 10, -28, 204]

/-- Gross's lattice `S_31` (Gram of `nrd`). -/
def S389_31 : Matrix (Fin 3) (Fin 3) ℤ := !![31, 5, 13; 5, 51, -23; 13, -23, 407]

/-- Gross's lattice `S_32` (Gram of `nrd`). -/
def S389_32 : Matrix (Fin 3) (Fin 3) ℤ := !![3, 1, -1; 1, 519, 259; -1, 259, 519]

/-- Gross's lattices `S_i`, `i < 33`. -/
def S389 : Fin 33 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![S389_0, S389_1, S389_2, S389_3, S389_4, S389_5, S389_6, S389_7, S389_8, S389_9, S389_10, S389_11, S389_12, S389_13, S389_14, S389_15, S389_16, S389_17, S389_18, S389_19, S389_20, S389_21, S389_22, S389_23, S389_24, S389_25, S389_26, S389_27, S389_28, S389_29, S389_30, S389_31, S389_32]

/-- **The 389a1 vector** `φ`: `B(2)φ = −2φ` for the Brandt matrix `B(2)` at 389. -/
def phi389 : Fin 33 → ℤ := ![0, 0, 0, -1, 1, 1, -1, 0, 2, -1, -1, -1, -1, 2, -2, 1, 0, 0, 1, 1, 0, 0, 1, -2, 1, 1, 0, -1, 0, -2, -1, 2, 0]

/-- `w_i = |O_i^×|/2`. -/
def w389 : Fin 33 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3]

/-- `S_5 ≅ S_4`: `S_5 = Uᵀ S_4 U`. -/
theorem R_S389_5 (n : ℕ) : R S389_5 n = R S389_4 n :=
  R_eq_of_iso S389_5 S389_4
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ by ext <;> simp) (fun y ↦ by ext <;> simp)
    (fun y ↦ by simp [LatticeCholesky.tf, S389_5, S389_4]) n

/-- `S_6 ≅ S_3`: `S_6 = Uᵀ S_3 U`. -/
theorem R_S389_6 (n : ℕ) : R S389_6 n = R S389_3 n :=
  R_eq_of_iso S389_6 S389_3
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ by ext <;> simp) (fun y ↦ by ext <;> simp)
    (fun y ↦ by simp [LatticeCholesky.tf, S389_6, S389_3]) n

/-- `S_11 ≅ S_10`: `S_11 = Uᵀ S_10 U`. -/
theorem R_S389_11 (n : ℕ) : R S389_11 n = R S389_10 n :=
  R_eq_of_iso S389_11 S389_10
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ by ext <;> simp) (fun y ↦ by ext <;> simp)
    (fun y ↦ by simp [LatticeCholesky.tf, S389_11, S389_10]) n

/-- `S_12 ≅ S_9`: `S_12 = Uᵀ S_9 U`. -/
theorem R_S389_12 (n : ℕ) : R S389_12 n = R S389_9 n :=
  R_eq_of_iso S389_12 S389_9
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ by ext <;> simp) (fun y ↦ by ext <;> simp)
    (fun y ↦ by simp [LatticeCholesky.tf, S389_12, S389_9]) n

/-- `S_19 ≅ S_18`: `S_19 = Uᵀ S_18 U`. -/
theorem R_S389_19 (n : ℕ) : R S389_19 n = R S389_18 n :=
  R_eq_of_iso S389_19 S389_18
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ by ext <;> simp) (fun y ↦ by ext <;> simp)
    (fun y ↦ by simp [LatticeCholesky.tf, S389_19, S389_18]) n

/-- `S_22 ≅ S_15`: `S_22 = Uᵀ S_15 U`. -/
theorem R_S389_22 (n : ℕ) : R S389_22 n = R S389_15 n :=
  R_eq_of_iso S389_22 S389_15
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ (1 * y.1, 1 * y.2.1, -1 * y.2.2))
    (fun y ↦ by ext <;> simp) (fun y ↦ by ext <;> simp)
    (fun y ↦ by simp [LatticeCholesky.tf, S389_22, S389_15]) n

/-- `S_25 ≅ S_24`: `S_25 = Uᵀ S_24 U`. -/
theorem R_S389_25 (n : ℕ) : R S389_25 n = R S389_24 n :=
  R_eq_of_iso S389_25 S389_24
    (fun y ↦ (1 * y.1, -1 * y.2.1, -1 * y.2.2))
    (fun y ↦ (1 * y.1, -1 * y.2.1, -1 * y.2.2))
    (fun y ↦ by ext <;> simp) (fun y ↦ by ext <;> simp)
    (fun y ↦ by simp [LatticeCholesky.tf, S389_25, S389_24]) n

/-- `S_30 ≅ S_27`: `S_30 = Uᵀ S_27 U`. -/
theorem R_S389_30 (n : ℕ) : R S389_30 n = R S389_27 n :=
  R_eq_of_iso S389_30 S389_27
    (fun y ↦ (1 * y.1, -1 * y.2.1, 1 * y.2.2))
    (fun y ↦ (1 * y.1, -1 * y.2.1, 1 * y.2.2))
    (fun y ↦ by ext <;> simp) (fun y ↦ by ext <;> simp)
    (fun y ↦ by simp [LatticeCholesky.tf, S389_30, S389_27]) n

/-- **`S_4 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_4 : EvenQuatGram 3112 where
  G := !![112, -12, 4, 0;
      -12, 168, -56, 0;
      4, -56, 278, 0;
      0, 0, 0, 2]
  A := !![28, 2, 0, 0;
      2, 20, 4, 0;
      0, 4, 12, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (112)) (d1 := (1167/7)) (d2 := (778/3)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-3/28) (1/28) (0) (-1/3) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_4 (a b e d : ℤ) :
    qf quat389_4.G a b e d = 2 * (tf S389_4 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_4, S389_4]
  ring

theorem A_nonneg_quat389_4 : ∀ i, 0 ≤ quat389_4.A i i := by decide

/-- **`S_8 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_8 : EvenQuatGram 3112 where
  G := !![78, -4, 2, 0;
      -4, 80, -40, 0;
      2, -40, 798, 0;
      0, 0, 0, 2]
  A := !![40, 2, 0, 0;
      2, 40, 2, 0;
      0, 2, 4, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (78)) (d1 := (3112/39)) (d2 := (778)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-2/39) (1/39) (0) (-1/2) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_8 (a b e d : ℤ) :
    qf quat389_8.G a b e d = 2 * (tf S389_8 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_8, S389_8]
  ring

theorem A_nonneg_quat389_8 : ∀ i, 0 ≤ quat389_8.A i i := by decide

/-- **`S_13 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_13 : EvenQuatGram 3112 where
  G := !![30, -4, -2, 0;
      -4, 208, 104, 0;
      -2, 104, 830, 0;
      0, 0, 0, 2]
  A := !![104, 2, 0, 0;
      2, 16, -2, 0;
      0, -2, 4, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (30)) (d1 := (3112/15)) (d2 := (778)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-2/15) (-1/15) (0) (1/2) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_13 (a b e d : ℤ) :
    qf quat389_13.G a b e d = 2 * (tf S389_13 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_13, S389_13]
  ring

theorem A_nonneg_quat389_13 : ∀ i, 0 ≤ quat389_13.A i i := by decide

/-- **`S_15 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_15 : EvenQuatGram 3112 where
  G := !![142, -66, 64, 0;
      -66, 206, 36, 0;
      64, 36, 248, 0;
      0, 0, 0, 2]
  A := !![32, 12, -10, 0;
      12, 20, -6, 0;
      -10, -6, 16, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (142)) (d1 := (12448/71)) (d2 := (389/2)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-33/71) (32/71) (0) (3/8) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_15 (a b e d : ℤ) :
    qf quat389_15.G a b e d = 2 * (tf S389_15 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_15, S389_15]
  ring

theorem A_nonneg_quat389_15 : ∀ i, 0 ≤ quat389_15.A i i := by decide

/-- **`S_18 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_18 : EvenQuatGram 3112 where
  G := !![46, -8, -2, 0;
      -8, 272, 68, 0;
      -2, 68, 406, 0;
      0, 0, 0, 2]
  A := !![68, 2, 0, 0;
      2, 12, -2, 0;
      0, -2, 8, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (46)) (d1 := (6224/23)) (d2 := (389)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-4/23) (-1/23) (0) (1/4) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_18 (a b e d : ℤ) :
    qf quat389_18.G a b e d = 2 * (tf S389_18 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_18, S389_18]
  ring

theorem A_nonneg_quat389_18 : ∀ i, 0 ≤ quat389_18.A i i := by decide

/-- **`S_24 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_24 : EvenQuatGram 3112 where
  G := !![94, 38, 22, 0;
      38, 214, 42, 0;
      22, 42, 270, 0;
      0, 0, 0, 2]
  A := !![36, -6, -2, 0;
      -6, 16, -2, 0;
      -2, -2, 12, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (94)) (d1 := (9336/47)) (d2 := (778/3)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (19/47) (11/47) (0) (1/6) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_24 (a b e d : ℤ) :
    qf quat389_24.G a b e d = 2 * (tf S389_24 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_24, S389_24]
  ring

theorem A_nonneg_quat389_24 : ∀ i, 0 ≤ quat389_24.A i i := by decide

/-- **`S_31 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_31 : EvenQuatGram 3112 where
  G := !![62, 10, 26, 0;
      10, 102, -46, 0;
      26, -46, 814, 0;
      0, 0, 0, 2]
  A := !![52, -6, -2, 0;
      -6, 32, 2, 0;
      -2, 2, 4, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (62)) (d1 := (3112/31)) (d2 := (778)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (5/31) (13/31) (0) (-1/2) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_31 (a b e d : ℤ) :
    qf quat389_31.G a b e d = 2 * (tf S389_31 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_31, S389_31]
  ring

theorem A_nonneg_quat389_31 : ∀ i, 0 ≤ quat389_31.A i i := by decide

/-- **`S_3 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_3 : EvenQuatGram 3112 where
  G := !![78, 36, 8, 0;
      36, 256, -116, 0;
      8, -116, 320, 0;
      0, 0, 0, 2]
  A := !![44, -8, -4, 0;
      -8, 16, 6, 0;
      -4, 6, 12, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (78)) (d1 := (3112/13)) (d2 := (778/3)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (6/13) (4/39) (0) (-1/2) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_3 (a b e d : ℤ) :
    qf quat389_3.G a b e d = 2 * (tf S389_3 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_3, S389_3]
  ring

theorem A_nonneg_quat389_3 : ∀ i, 0 ≤ quat389_3.A i i := by decide

/-- **`S_9 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_9 : EvenQuatGram 3112 where
  G := !![142, -70, 12, 0;
      -70, 166, 16, 0;
      12, 16, 264, 0;
      0, 0, 0, 2]
  A := !![28, 12, -2, 0;
      12, 24, -2, 0;
      -2, -2, 12, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (142)) (d1 := (9336/71)) (d2 := (778/3)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-35/71) (6/71) (0) (1/6) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_9 (a b e d : ℤ) :
    qf quat389_9.G a b e d = 2 * (tf S389_9 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_9, S389_9]
  ring

theorem A_nonneg_quat389_9 : ∀ i, 0 ≤ quat389_9.A i i := by decide

/-- **`S_10 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_10 : EvenQuatGram 3112 where
  G := !![112, -44, -52, 0;
      -44, 184, 76, 0;
      -52, 76, 302, 0;
      0, 0, 0, 2]
  A := !![32, 6, 4, 0;
      6, 20, -4, 0;
      4, -4, 12, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (112)) (d1 := (1167/7)) (d2 := (778/3)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-11/28) (-13/28) (0) (1/3) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_10 (a b e d : ℤ) :
    qf quat389_10.G a b e d = 2 * (tf S389_10 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_10, S389_10]
  ring

theorem A_nonneg_quat389_10 : ∀ i, 0 ≤ quat389_10.A i i := by decide

/-- **`S_14 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_14 : EvenQuatGram 3112 where
  G := !![80, 36, 40, 0;
      36, 94, 18, 0;
      40, 18, 798, 0;
      0, 0, 0, 2]
  A := !![48, -18, -2, 0;
      -18, 40, 0, 0;
      -2, 0, 4, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (80)) (d1 := (389/5)) (d2 := (778)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (9/20) (1/2) (0) (0) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_14 (a b e d : ℤ) :
    qf quat389_14.G a b e d = 2 * (tf S389_14 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_14, S389_14]
  ring

theorem A_nonneg_quat389_14 : ∀ i, 0 ≤ quat389_14.A i i := by decide

/-- **`S_23 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_23 : EvenQuatGram 3112 where
  G := !![30, 14, 8, 0;
      14, 214, -100, 0;
      8, -100, 832, 0;
      0, 0, 0, 2]
  A := !![108, -8, -2, 0;
      -8, 16, 2, 0;
      -2, 2, 4, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (30)) (d1 := (3112/15)) (d2 := (778)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (7/15) (4/15) (0) (-1/2) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_23 (a b e d : ℤ) :
    qf quat389_23.G a b e d = 2 * (tf S389_23 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_23, S389_23]
  ring

theorem A_nonneg_quat389_23 : ∀ i, 0 ≤ quat389_23.A i i := by decide

/-- **`S_27 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_27 : EvenQuatGram 3112 where
  G := !![62, 18, 20, 0;
      18, 206, 56, 0;
      20, 56, 408, 0;
      0, 0, 0, 2]
  A := !![52, -4, -2, 0;
      -4, 16, -2, 0;
      -2, -2, 8, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (62)) (d1 := (6224/31)) (d2 := (389)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (9/31) (10/31) (0) (1/4) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_27 (a b e d : ℤ) :
    qf quat389_27.G a b e d = 2 * (tf S389_27 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_27, S389_27]
  ring

theorem A_nonneg_quat389_27 : ∀ i, 0 ≤ quat389_27.A i i := by decide

/-- **`S_29 ⊕ ⟨1⟩` is an even quaternary form of level 3112.** -/
def quat389_29 : EvenQuatGram 3112 where
  G := !![46, -20, 10, 0;
      -20, 144, -72, 0;
      10, -72, 814, 0;
      0, 0, 0, 2]
  A := !![72, 10, 0, 0;
      10, 24, 2, 0;
      0, 2, 4, 0;
      0, 0, 0, 1556]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := (46)) (d1 := (3112/23)) (d2 := (778)) (d3 := (2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-10/23) (5/23) (0) (-1/2) (0) (0)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem qf_quat389_29 (a b e d : ℤ) :
    qf quat389_29.G a b e d = 2 * (tf S389_29 a b e + d ^ 2) := by
  simp [qf, LatticeCholesky.tf, quat389_29, S389_29]
  ring

theorem A_nonneg_quat389_29 : ∀ i, 0 ≤ quat389_29.A i i := by decide

end TauTrack.TernarySplit.Gross389
