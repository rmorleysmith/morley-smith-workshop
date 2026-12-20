module

public import TauTrack.SiegelNoether.NoetherGenusTwo
public import TauTrack.SiegelNoether.NoetherOrbifold
public import TauTrack.Siegel.KaehlerCalculus

/-!
# All-genera Noether charges, the Kähler–Casimir energy, and Siegel's geodesic equation

This file lifts the genus-1 hyperbolic Noether theory (`NoetherOrbifold`) and the abstract
complex-structure geodesic formalism (`NoetherGenusTwo`) to the Siegel upper half-space `ℍ_n` in
arbitrary genus `n`, resolving the open coordinate note in `NoetherGenusTwo`
(`Z̈ = −i Ż Y⁻¹ Ż`) and connecting the symplectic moment map `μ = J_Z V ∈ sp(2n, ℝ)`
directly to the Siegel Kähler metric (`Kaehler`, `KaehlerCalculus`).

## Main results

1. **All-genera Noether block charges & Gauss quadratic locus**:
   * `chargeNSiegel`, `chargeASiegel`, `chargeXSiegel`, `chargeSiegel`, `velocitySiegel`:
     explicit `n × n` block formulas for the symplectic Noether charge `μ ∈ sp(2n, ℝ)`.
   * `J_mul_chargeSiegel`, `chargeSiegel_eq_hamiltonianField`, `chargeSiegel_mem_sp`:
     `μ` is the Hamiltonian vector field of the symmetric `2n × 2n` matrix `(N, Aᵀ; A, X_μ)`.
   * `chargeSiegel_quadratic_eq_zero`: the matrix Gauss quadratic locus
     `X N X + Y N Y − A X − X Aᵀ + X_μ = 0`.
   * `chargeNSiegel_fin1`, `chargeASiegel_fin1`, `chargeXSiegel_fin1`: exact `1 × 1` recovery of
     `NoetherOrbifold.chargeN`, `NoetherOrbifold.chargeA`, `NoetherOrbifold.chargeX`.

2. **Period-basis off-diagonalization & Kähler–Casimir energy**:
   * `periodMatrix_mul_chargeSiegel`, `periodBasis_conj_chargeSiegel_sq`: conjugation by the
     period-splitting basis `(1 Z; 1 Z̄)` off-diagonalizes `μ` and block-diagonalizes `μ²`.
   * `trace_chargeSiegel_sq_eq_metricForm`, `cx_trace_chargeSiegel_sq_eq_hermForm`:
     `tr(μ²) = 2 g_Y(Ż, Ż) = 2 h_Y(Ż, Ż)`.
   * `trace_chargeSiegel_sq_nonneg`, `trace_chargeSiegel_sq_eq_zero_iff`,
     `trace_chargeNSiegel_mul_sq_le`: positive-definiteness and the all-genera cusp-height bound
     `2 tr((N Y)²) ≤ tr(μ²)`.

3. **Calculus of `J_Z` & Siegel's geodesic equation `Z̈ = −i Ż Y⁻¹ Ż`**:
   * `hasDerivAt_complexStructure`, `charge_complexStructure_eq`: differentiating `J_{Z(t)}` yields
     `velocitySiegel` and identifies `NoetherGenusTwo.charge` with `chargeSiegel`.
   * `IsSiegelGeodesic`, `isSiegelGeodesic_complex_accel`,
     `isCSGeodesic_complexStructure_iff_isSiegelGeodesic`: equivalence between `V̇ = J V²` on
     `J_{Z(t)}` and Siegel's equation `Z̈ = −i Ż Y⁻¹ Ż`, yielding conservation of
     `chargeSiegel`, `metricForm`, and `siegel_height_bound`.

4. **Genus-1 specialization**:
   * `isSiegelGeodesic_fin1_iff`: on `1 × 1` matrices `IsSiegelGeodesic` is equivalent to
     `NoetherOrbifold.IsGeodesic`.
-/

@[expose] public section

open Matrix

namespace TauTrack.SiegelNoether.NoetherSiegelCalculus

open scoped Matrix.Norms.Operator

/-! ## Section 1: All-Genera Noether Block Charges, Hamiltonian Form, & Matrix Gauss Locus -/

section BlockCharges

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- All-genera Noether translation charge `N = Y⁻¹ U Y⁻¹`. -/
noncomputable def chargeNSiegel (Y U : Matrix n n ℝ) : Matrix n n ℝ :=
  Y⁻¹ * U * Y⁻¹

/-- All-genera Noether `GL(n)` dilation charge `A = (W + X Y⁻¹ U) Y⁻¹`. -/
noncomputable def chargeASiegel (X Y U W : Matrix n n ℝ) : Matrix n n ℝ :=
  (W + X * Y⁻¹ * U) * Y⁻¹

/-- All-genera Noether Siegel-parabolic charge
`X_μ = X Y⁻¹ U Y⁻¹ X − U + X Y⁻¹ W + W Y⁻¹ X`. -/
noncomputable def chargeXSiegel (X Y U W : Matrix n n ℝ) : Matrix n n ℝ :=
  X * Y⁻¹ * U * Y⁻¹ * X - U + X * Y⁻¹ * W + W * Y⁻¹ * X

/-- The `2n × 2n` symplectic Noether charge `μ = (A, X_μ; −N, −Aᵀ)`. -/
noncomputable def chargeSiegel (X Y U W : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (chargeASiegel X Y U W) (chargeXSiegel X Y U W)
    (-chargeNSiegel Y U) (-(chargeASiegel X Y U W)ᵀ)

/-- The complex-structure velocity matrix `V = −J_Z μ`. -/
noncomputable def velocitySiegel (X Y U W : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  -Siegel.complexStructure X Y * chargeSiegel X Y U W

omit [Fintype n] [DecidableEq n] in
theorem isSymm_of_posDef {Y : Matrix n n ℝ} (hY : Y.PosDef) : Y.IsSymm := by
  have h := hY.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

theorem transpose_chargeASiegel {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) :
    (chargeASiegel X Y U W)ᵀ = Y⁻¹ * (W + U * Y⁻¹ * X) := by
  have hP : (Y⁻¹)ᵀ = Y⁻¹ := by rw [transpose_nonsing_inv, hYs.eq]
  simp only [chargeASiegel, transpose_mul, transpose_add, hXs.eq, hUs.eq, hWs.eq, hP,
    Matrix.mul_assoc]

theorem isSymm_chargeNSiegel {Y U : Matrix n n ℝ} (hYs : Y.IsSymm) (hUs : U.IsSymm) :
    (chargeNSiegel Y U).IsSymm := by
  have hP : (Y⁻¹)ᵀ = Y⁻¹ := by rw [transpose_nonsing_inv, hYs.eq]
  rw [IsSymm, chargeNSiegel, transpose_mul, transpose_mul, hUs.eq, hP, Matrix.mul_assoc]

theorem isSymm_chargeXSiegel {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) :
    (chargeXSiegel X Y U W).IsSymm := by
  have hP : (Y⁻¹)ᵀ = Y⁻¹ := by rw [transpose_nonsing_inv, hYs.eq]
  rw [IsSymm, chargeXSiegel]
  simp only [transpose_add, transpose_sub, transpose_mul, hXs.eq, hUs.eq, hWs.eq, hP,
    Matrix.mul_assoc]
  abel

/-- Multiplication by the standard symplectic matrix `Ĵ` yields the symmetric quadratic-form matrix
`(N, Aᵀ; A, X_μ)` of the Noether charge. -/
theorem J_mul_chargeSiegel (X Y U W : Matrix n n ℝ) :
    Matrix.J n ℝ * chargeSiegel X Y U W =
      fromBlocks (chargeNSiegel Y U) (chargeASiegel X Y U W)ᵀ
        (chargeASiegel X Y U W) (chargeXSiegel X Y U W) := by
  rw [Matrix.J, chargeSiegel, fromBlocks_multiply]
  simp

/-- The Noether charge is the linear Hamiltonian vector field of `(N, Aᵀ; A, X_μ)`. -/
theorem chargeSiegel_eq_hamiltonianField (X Y U W : Matrix n n ℝ) :
    chargeSiegel X Y U W =
      Siegel.hamiltonianField
        (fromBlocks (chargeNSiegel Y U) (chargeASiegel X Y U W)ᵀ
          (chargeASiegel X Y U W) (chargeXSiegel X Y U W)) := by
  rw [← J_mul_chargeSiegel, Siegel.hamiltonianField_J_mul]

/-- When `X, Y, U, W` are symmetric, `chargeSiegel X Y U W` lies in `sp(2n, ℝ)`. -/
theorem chargeSiegel_mem_sp {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) :
    chargeSiegel X Y U W ∈ LieAlgebra.Symplectic.sp n ℝ := by
  rw [Siegel.mem_sp_iff_isSymm, J_mul_chargeSiegel, IsSymm, fromBlocks_transpose,
    (isSymm_chargeNSiegel hYs hUs).eq, (isSymm_chargeXSiegel hXs hYs hUs hWs).eq,
    transpose_transpose]

theorem complexStructure_mul_velocitySiegel {X Y U W : Matrix n n ℝ} (hYu : IsUnit Y.det) :
    Siegel.complexStructure X Y * velocitySiegel X Y U W = chargeSiegel X Y U W := by
  rw [velocitySiegel, ← Matrix.mul_assoc, Matrix.mul_neg,
    Siegel.complexStructure_mul_self hYu, neg_neg, Matrix.one_mul]

/-- **All-genera matrix Gauss quadratic locus**: lifting `N(x² + y²) − 2Ax + X = 0` to `n × n`
matrices, `X N X + Y N Y − A X − X Aᵀ + X_μ = 0`. -/
theorem chargeSiegel_quadratic_eq_zero {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) (hYu : IsUnit Y.det) :
    X * chargeNSiegel Y U * X + Y * chargeNSiegel Y U * Y -
      chargeASiegel X Y U W * X - X * (chargeASiegel X Y U W)ᵀ +
      chargeXSiegel X Y U W = 0 := by
  have hYP : Y * Y⁻¹ = 1 := mul_nonsing_inv Y hYu
  have hPY : Y⁻¹ * Y = 1 := nonsing_inv_mul Y hYu
  have hYNY : Y * chargeNSiegel Y U * Y = U := by
    calc Y * chargeNSiegel Y U * Y
        = (Y * Y⁻¹) * U * (Y⁻¹ * Y) := by simp only [chargeNSiegel, Matrix.mul_assoc]
      _ = U := by rw [hYP, hPY, Matrix.one_mul, Matrix.mul_one]
  rw [hYNY, transpose_chargeASiegel hXs hYs hUs hWs]
  simp only [chargeNSiegel, chargeASiegel, chargeXSiegel]
  noncomm_ring

/-! ### Exact `Fin 1` compatibility with `NoetherOrbifold` -/

theorem fin1_mul (a b : ℝ) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.of ![![b]] =
      Matrix.of ![![a * b]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem fin1_add (a b : ℝ) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ) + Matrix.of ![![b]] =
      Matrix.of ![![a + b]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem fin1_sub (a b : ℝ) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ) - Matrix.of ![![b]] =
      Matrix.of ![![a - b]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem fin1_inv {y : ℝ} (hy : y ≠ 0) :
    (Matrix.of ![![y]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = Matrix.of ![![y⁻¹]] := by
  apply Matrix.inv_eq_right_inv
  rw [fin1_mul, mul_inv_cancel₀ hy]
  ext i j
  fin_cases i
  fin_cases j
  rfl

theorem fin1_eq_of_eq {a b : ℝ} (h : a = b) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of ![![b]] :=
  h ▸ rfl

theorem chargeNSiegel_fin1 (x y u v : ℝ) (hy : y ≠ 0) :
    chargeNSiegel (Matrix.of ![![y]]) (Matrix.of ![![u]]) =
      Matrix.of ![![NoetherOrbifold.chargeN x y u v]] := by
  rw [chargeNSiegel, fin1_inv hy, fin1_mul, fin1_mul, NoetherOrbifold.chargeN]
  apply fin1_eq_of_eq
  field_simp

theorem chargeASiegel_fin1 (x y u v : ℝ) (hy : y ≠ 0) :
    chargeASiegel (Matrix.of ![![x]]) (Matrix.of ![![y]])
        (Matrix.of ![![u]]) (Matrix.of ![![v]]) =
      Matrix.of ![![NoetherOrbifold.chargeA x y u v]] := by
  rw [chargeASiegel, fin1_inv hy, fin1_mul, fin1_mul, fin1_add, fin1_mul, NoetherOrbifold.chargeA]
  apply fin1_eq_of_eq
  field_simp
  ring

theorem chargeXSiegel_fin1 (x y u v : ℝ) (hy : y ≠ 0) :
    chargeXSiegel (Matrix.of ![![x]]) (Matrix.of ![![y]])
        (Matrix.of ![![u]]) (Matrix.of ![![v]]) =
      Matrix.of ![![NoetherOrbifold.chargeX x y u v]] := by
  rw [chargeXSiegel, fin1_inv hy]
  simp only [fin1_mul, fin1_sub, fin1_add, NoetherOrbifold.chargeX]
  apply fin1_eq_of_eq
  field_simp
  ring

end BlockCharges

/-! ## Section 2: Period-Basis Diagonalization & The Kähler–Casimir Energy Theorem -/

section PeriodBasisAndEnergy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The period-splitting basis `(1 Z; 1 Z̄)` on `ℂⁿ ⊕ ℂⁿ`. -/
noncomputable def periodBasis (Z Zbar : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 1 Z 1 Zbar

/-- The explicit two-sided inverse of `periodBasis Z Z̄` when `Z − Z̄ = 2i Y` and `det Y` is a
unit. -/
noncomputable def periodBasisInv (Z : Matrix n n ℂ) (Y : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (1 + (Complex.I / 2) • (Z * Siegel.cx Y⁻¹))
    (-((Complex.I / 2) • (Z * Siegel.cx Y⁻¹)))
    (-((Complex.I / 2) • Siegel.cx Y⁻¹))
    ((Complex.I / 2) • Siegel.cx Y⁻¹)

/-- **Period-matrix action of the Noether charge**:
`φ_Z ∘ μ = −i (Ż Y⁻¹) ∘ φ_{Z̄}`. -/
theorem periodMatrix_mul_chargeSiegel {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) (hYu : IsUnit Y.det) :
    let Z := Siegel.cx X + Complex.I • Siegel.cx Y
    let Zbar := Siegel.cx X - Complex.I • Siegel.cx Y
    let Zdot := Siegel.cx U + Complex.I • Siegel.cx W
    Siegel.periodMatrix Z * Siegel.cx (chargeSiegel X Y U W) =
      (-Complex.I) • (fromBlocks (Zdot * Siegel.cx Y⁻¹) 0 0 0 * Siegel.periodMatrix Zbar) := by
  intro Z Zbar Zdot
  have hYP : Siegel.cx Y * Siegel.cx Y⁻¹ = 1 := by
    rw [← Siegel.cx_mul, mul_nonsing_inv Y hYu, Siegel.cx_one]
  have hPY : Siegel.cx Y⁻¹ * Siegel.cx Y = 1 := by
    rw [← Siegel.cx_mul, nonsing_inv_mul Y hYu, Siegel.cx_one]
  have hYP' : ∀ R : Matrix n n ℂ, Siegel.cx Y * (Siegel.cx Y⁻¹ * R) = R := fun R => by
    rw [← Matrix.mul_assoc, hYP, Matrix.one_mul]
  rw [Siegel.periodMatrix, Siegel.periodMatrix, chargeSiegel, Siegel.cx_fromBlocks,
    transpose_chargeASiegel hXs hYs hUs hWs, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_smul]
  simp only [Z, Zbar, Zdot, chargeASiegel, chargeXSiegel, chargeNSiegel,
    Siegel.cx_neg, Siegel.cx_add, Siegel.cx_sub, Siegel.cx_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, smul_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.smul_mul, smul_add, neg_smul, smul_smul,
      mul_neg, neg_mul, neg_neg, Complex.I_mul_I, one_smul, Matrix.mul_assoc, hYP']
    abel
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_sub, smul_neg, neg_smul, smul_smul,
      mul_neg, neg_mul, neg_neg, Complex.I_mul_I, one_smul, Matrix.mul_assoc,
      hPY, hYP', Matrix.mul_one]
    abel

/-- **Conjugate period-matrix action of the Noether charge**:
`φ_{Z̄} ∘ μ = i (Z̄̇ Y⁻¹) ∘ φ_Z`. -/
theorem periodMatrix_conj_mul_chargeSiegel {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) (hYu : IsUnit Y.det) :
    let Z := Siegel.cx X + Complex.I • Siegel.cx Y
    let Zbar := Siegel.cx X - Complex.I • Siegel.cx Y
    let Zbardot := Siegel.cx U - Complex.I • Siegel.cx W
    Siegel.periodMatrix Zbar * Siegel.cx (chargeSiegel X Y U W) =
      Complex.I • (fromBlocks (Zbardot * Siegel.cx Y⁻¹) 0 0 0 * Siegel.periodMatrix Z) := by
  intro Z Zbar Zbardot
  have hYP : Siegel.cx Y * Siegel.cx Y⁻¹ = 1 := by
    rw [← Siegel.cx_mul, mul_nonsing_inv Y hYu, Siegel.cx_one]
  have hPY : Siegel.cx Y⁻¹ * Siegel.cx Y = 1 := by
    rw [← Siegel.cx_mul, nonsing_inv_mul Y hYu, Siegel.cx_one]
  have hYP' : ∀ R : Matrix n n ℂ, Siegel.cx Y * (Siegel.cx Y⁻¹ * R) = R := fun R => by
    rw [← Matrix.mul_assoc, hYP, Matrix.one_mul]
  rw [Siegel.periodMatrix, Siegel.periodMatrix, chargeSiegel, Siegel.cx_fromBlocks,
    transpose_chargeASiegel hXs hYs hUs hWs, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_smul]
  simp only [Z, Zbar, Zbardot, chargeASiegel, chargeXSiegel, chargeNSiegel,
    Siegel.cx_neg, Siegel.cx_add, Siegel.cx_sub, Siegel.cx_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, smul_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, smul_sub, neg_smul,
      smul_smul, mul_neg, Complex.I_mul_I, one_smul, Matrix.mul_assoc, hYP']
    abel
  · simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_sub, smul_neg, neg_smul, smul_smul, mul_neg, Complex.I_mul_I,
      one_smul, Matrix.mul_assoc, hPY, hYP', Matrix.mul_one]
    abel

/-- `periodBasis Z Z̄ * periodBasisInv Z Y = 1`. -/
theorem periodBasis_mul_inv (X : Matrix n n ℝ) {Y : Matrix n n ℝ} (hYu : IsUnit Y.det) :
    let Z := Siegel.cx X + Complex.I • Siegel.cx Y
    let Zbar := Siegel.cx X - Complex.I • Siegel.cx Y
    periodBasis Z Zbar * periodBasisInv Z Y = 1 := by
  intro Z Zbar
  have hYP : Siegel.cx Y * Siegel.cx Y⁻¹ = 1 := by
    rw [← Siegel.cx_mul, mul_nonsing_inv Y hYu, Siegel.cx_one]
  have hI2 : (Complex.I / 2) * Complex.I = -(1 / 2 : ℂ) := by
    calc (Complex.I / 2) * Complex.I = (Complex.I * Complex.I) / 2 := by ring
      _ = -(1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [periodBasis, periodBasisInv, fromBlocks_multiply, ← fromBlocks_one]
  simp only [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_smul]
  congr 1
  · abel
  · abel
  · simp only [Z, Zbar, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      smul_add, smul_sub, smul_smul, hI2, hYP]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · simp only [Z, Zbar, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      smul_add, smul_sub, smul_smul, hI2, hYP]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    ring

/-- `periodBasisInv Z Y * periodBasis Z Z̄ = 1`. -/
theorem inv_mul_periodBasis (X : Matrix n n ℝ) {Y : Matrix n n ℝ} (hYu : IsUnit Y.det) :
    let Z := Siegel.cx X + Complex.I • Siegel.cx Y
    let Zbar := Siegel.cx X - Complex.I • Siegel.cx Y
    periodBasisInv Z Y * periodBasis Z Zbar = 1 :=
  mul_eq_one_comm.mp (periodBasis_mul_inv X hYu)

theorem periodBasis_eq_add (Z Zbar : Matrix n n ℂ) :
    periodBasis Z Zbar =
      Siegel.periodMatrix Z + fromBlocks 0 0 1 0 * Siegel.periodMatrix Zbar := by
  rw [periodBasis, Siegel.periodMatrix, Siegel.periodMatrix, fromBlocks_multiply, fromBlocks_add]
  simp

/-- In the period-splitting basis, `chargeSiegel` becomes pure off-diagonal
`(0, −i Ż Y⁻¹; i Z̄̇ Y⁻¹, 0)`. -/
theorem periodBasis_conj_chargeSiegel {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) (hYu : IsUnit Y.det) :
    let Z := Siegel.cx X + Complex.I • Siegel.cx Y
    let Zbar := Siegel.cx X - Complex.I • Siegel.cx Y
    let Zdot := Siegel.cx U + Complex.I • Siegel.cx W
    let Zbardot := Siegel.cx U - Complex.I • Siegel.cx W
    periodBasis Z Zbar * Siegel.cx (chargeSiegel X Y U W) * periodBasisInv Z Y =
      fromBlocks 0 ((-Complex.I) • (Zdot * Siegel.cx Y⁻¹))
        (Complex.I • (Zbardot * Siegel.cx Y⁻¹)) 0 := by
  intro Z Zbar Zdot Zbardot
  have h1 :
      Siegel.periodMatrix Z * Siegel.cx (chargeSiegel X Y U W) =
        (-Complex.I) • (fromBlocks (Zdot * Siegel.cx Y⁻¹) 0 0 0 * Siegel.periodMatrix Zbar) :=
    periodMatrix_mul_chargeSiegel hXs hYs hUs hWs hYu
  have h2 :
      Siegel.periodMatrix Zbar * Siegel.cx (chargeSiegel X Y U W) =
        Complex.I • (fromBlocks (Zbardot * Siegel.cx Y⁻¹) 0 0 0 * Siegel.periodMatrix Z) :=
    periodMatrix_conj_mul_chargeSiegel hXs hYs hUs hWs hYu
  have hinter :
      periodBasis Z Zbar * Siegel.cx (chargeSiegel X Y U W) =
        fromBlocks 0 ((-Complex.I) • (Zdot * Siegel.cx Y⁻¹))
          (Complex.I • (Zbardot * Siegel.cx Y⁻¹)) 0 * periodBasis Z Zbar := by
    rw [periodBasis_eq_add, Matrix.add_mul, Matrix.mul_assoc, h1, h2]
    simp only [Siegel.periodMatrix, Matrix.mul_add, fromBlocks_multiply, fromBlocks_smul,
      fromBlocks_add]
    simp
  rw [hinter, Matrix.mul_assoc, periodBasis_mul_inv X hYu, Matrix.mul_one]

/-- Squaring in the period-splitting basis block-diagonalizes `chargeSiegel X Y U W ^ 2`. -/
theorem periodBasis_conj_chargeSiegel_sq {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) (hYu : IsUnit Y.det) :
    let Z := Siegel.cx X + Complex.I • Siegel.cx Y
    let Zbar := Siegel.cx X - Complex.I • Siegel.cx Y
    let Zdot := Siegel.cx U + Complex.I • Siegel.cx W
    let Zbardot := Siegel.cx U - Complex.I • Siegel.cx W
    periodBasis Z Zbar * Siegel.cx (chargeSiegel X Y U W ^ 2) * periodBasisInv Z Y =
      fromBlocks (Zdot * Siegel.cx Y⁻¹ * Zbardot * Siegel.cx Y⁻¹) 0
        0 (Zbardot * Siegel.cx Y⁻¹ * Zdot * Siegel.cx Y⁻¹) := by
  intro Z Zbar Zdot Zbardot
  have hconj :
      periodBasis Z Zbar * Siegel.cx (chargeSiegel X Y U W) * periodBasisInv Z Y =
        fromBlocks 0 ((-Complex.I) • (Zdot * Siegel.cx Y⁻¹))
          (Complex.I • (Zbardot * Siegel.cx Y⁻¹)) 0 :=
    periodBasis_conj_chargeSiegel hXs hYs hUs hWs hYu
  have hsq :
      periodBasis Z Zbar * Siegel.cx (chargeSiegel X Y U W ^ 2) * periodBasisInv Z Y =
        (periodBasis Z Zbar * Siegel.cx (chargeSiegel X Y U W) * periodBasisInv Z Y) *
          (periodBasis Z Zbar * Siegel.cx (chargeSiegel X Y U W) * periodBasisInv Z Y) := by
    rw [sq, Siegel.cx_mul]
    calc periodBasis Z Zbar *
            (Siegel.cx (chargeSiegel X Y U W) * Siegel.cx (chargeSiegel X Y U W)) *
            periodBasisInv Z Y
        = periodBasis Z Zbar * Siegel.cx (chargeSiegel X Y U W) *
            (periodBasisInv Z Y * periodBasis Z Zbar) *
            Siegel.cx (chargeSiegel X Y U W) * periodBasisInv Z Y := by
          rw [inv_mul_periodBasis X hYu, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hsq, hconj, fromBlocks_multiply]
  have hII : (-Complex.I) * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hII' : Complex.I * (-Complex.I) = (1 : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, smul_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hII, hII', one_smul, ← Matrix.mul_assoc]

theorem isSymm_cx_add_I_smul {U W : Matrix n n ℝ} (hUs : U.IsSymm) (hWs : W.IsSymm) :
    (Siegel.cx U + Complex.I • Siegel.cx W).IsSymm := by
  rw [IsSymm, transpose_add, transpose_smul, ← Siegel.cx_transpose, ← Siegel.cx_transpose,
    hUs.eq, hWs.eq]

omit [Fintype n] [DecidableEq n] in
theorem map_re_cx_add_I_smul (U W : Matrix n n ℝ) :
    (Siegel.cx U + Complex.I • Siegel.cx W).map Complex.re = U := by
  ext i j
  simp [Siegel.cx]

omit [Fintype n] [DecidableEq n] in
theorem map_im_cx_add_I_smul (U W : Matrix n n ℝ) :
    (Siegel.cx U + Complex.I • Siegel.cx W).map Complex.im = W := by
  ext i j
  simp [Siegel.cx]

/-- **All-genera Kähler–Casimir energy theorem (Hermitian form)**:
`tr(μ²) = 2 h_Y(Ż, Ż)`. -/
theorem cx_trace_chargeSiegel_sq_eq_hermForm {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) (hYu : IsUnit Y.det) :
    let Zdot : Matrix n n ℂ := Siegel.cx U + Complex.I • Siegel.cx W
    ((chargeSiegel X Y U W ^ 2).trace : ℂ) = 2 * Siegel.hermForm Y Zdot Zdot := by
  intro Zdot
  set Z := Siegel.cx X + Complex.I • Siegel.cx Y
  set Zbar := Siegel.cx X - Complex.I • Siegel.cx Y
  set Zbardot := Siegel.cx U - Complex.I • Siegel.cx W
  have hconj := congrArg Matrix.trace (periodBasis_conj_chargeSiegel_sq hXs hYs hUs hWs hYu)
  have hlhs :
      (periodBasis Z Zbar * Siegel.cx (chargeSiegel X Y U W ^ 2) * periodBasisInv Z Y).trace =
        ((chargeSiegel X Y U W ^ 2).trace : ℂ) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, inv_mul_periodBasis X hYu, Matrix.one_mul,
      Siegel.trace_cx]
  have hZs : Zdot.IsSymm := isSymm_cx_add_I_smul hUs hWs
  have hZstar : Zdotᴴ = Zbardot := by
    rw [Siegel.conjTranspose_eq_of_isSymm hZs, map_re_cx_add_I_smul, map_im_cx_add_I_smul]
  have htr1 :
      (Zdot * Siegel.cx Y⁻¹ * Zbardot * Siegel.cx Y⁻¹).trace =
        Siegel.hermForm Y Zdot Zdot := by
    rw [trace_mul_comm, Siegel.hermForm, hZstar]
    simp only [Matrix.mul_assoc]
  have htr2 :
      (Zbardot * Siegel.cx Y⁻¹ * Zdot * Siegel.cx Y⁻¹).trace =
        Siegel.hermForm Y Zdot Zdot := by
    have hcomm :
        (Zbardot * Siegel.cx Y⁻¹ * Zdot * Siegel.cx Y⁻¹).trace =
          (Zdot * Siegel.cx Y⁻¹ * Zbardot * Siegel.cx Y⁻¹).trace := by
      calc (Zbardot * Siegel.cx Y⁻¹ * Zdot * Siegel.cx Y⁻¹).trace
          = ((Zbardot * Siegel.cx Y⁻¹) * (Zdot * Siegel.cx Y⁻¹)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Zdot * Siegel.cx Y⁻¹) * (Zbardot * Siegel.cx Y⁻¹)).trace := trace_mul_comm _ _
        _ = (Zdot * Siegel.cx Y⁻¹ * Zbardot * Siegel.cx Y⁻¹).trace := by
            simp only [Matrix.mul_assoc]
    rw [hcomm, htr1]
  rw [hlhs, trace_fromBlocks, htr1, htr2] at hconj
  linear_combination hconj

/-- **All-genera Kähler–Casimir energy theorem (Riemannian metric form)**:
`tr(μ²) = 2 g_Y(Ż, Ż)`. -/
theorem trace_chargeSiegel_sq_eq_metricForm {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) (hYu : IsUnit Y.det) :
    let Zdot : Matrix n n ℂ := Siegel.cx U + Complex.I • Siegel.cx W
    (chargeSiegel X Y U W ^ 2).trace = 2 * Siegel.metricForm Y Zdot Zdot := by
  intro Zdot
  have hc : ((chargeSiegel X Y U W ^ 2).trace : ℂ) = 2 * Siegel.hermForm Y Zdot Zdot :=
    cx_trace_chargeSiegel_sq_eq_hermForm hXs hYs hUs hWs hYu
  have hZs : Zdot.IsSymm := isSymm_cx_add_I_smul hUs hWs
  have hk : Siegel.kaehlerForm Y Zdot Zdot = 0 := by
    have := Siegel.kaehlerForm_swap Y Zdot Zdot
    linarith
  rw [Siegel.hermForm_eq Y Zdot hZs, hk, Complex.ofReal_zero, mul_zero, sub_zero] at hc
  exact Complex.ofReal_injective (by simpa using hc)

/-- Real trace expansion of the quadratic Casimir:
`tr(μ²) = 2 (tr(Y⁻¹ U Y⁻¹ U) + tr(Y⁻¹ W Y⁻¹ W))`. -/
theorem trace_chargeSiegel_sq_eq_trace_add {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYs : Y.IsSymm) (hUs : U.IsSymm) (hWs : W.IsSymm) (hYu : IsUnit Y.det) :
    (chargeSiegel X Y U W ^ 2).trace =
      2 * ((Y⁻¹ * U * Y⁻¹ * U).trace + (Y⁻¹ * W * Y⁻¹ * W).trace) := by
  rw [trace_chargeSiegel_sq_eq_metricForm hXs hYs hUs hWs hYu, Siegel.metricForm,
    map_re_cx_add_I_smul, map_im_cx_add_I_smul]

theorem metricForm_self_nonneg {Y : Matrix n n ℝ} (hYpos : Y.PosDef) {V : Matrix n n ℂ}
    (hVs : V.IsSymm) : 0 ≤ Siegel.metricForm Y V V := by
  by_cases hV : V = 0
  · subst hV
    simp [Siegel.metricForm]
  · exact (Siegel.metricForm_self_pos hYpos hVs hV).le

/-- The quadratic Casimir `tr(μ²)` is nonnegative when `Y` is positive definite. -/
theorem trace_chargeSiegel_sq_nonneg {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYpos : Y.PosDef) (hUs : U.IsSymm) (hWs : W.IsSymm) :
    0 ≤ (chargeSiegel X Y U W ^ 2).trace := by
  rw [trace_chargeSiegel_sq_eq_metricForm hXs (isSymm_of_posDef hYpos) hUs hWs
    hYpos.det_pos.ne'.isUnit]
  exact mul_nonneg zero_le_two (metricForm_self_nonneg hYpos (isSymm_cx_add_I_smul hUs hWs))

/-- When `Y` is positive definite, `tr(μ²) = 0` if and only if both velocities `U` and `W`
vanish. -/
theorem trace_chargeSiegel_sq_eq_zero_iff {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYpos : Y.PosDef) (hUs : U.IsSymm) (hWs : W.IsSymm) :
    (chargeSiegel X Y U W ^ 2).trace = 0 ↔ U = 0 ∧ W = 0 := by
  rw [trace_chargeSiegel_sq_eq_metricForm hXs (isSymm_of_posDef hYpos) hUs hWs
    hYpos.det_pos.ne'.isUnit]
  set Zdot : Matrix n n ℂ := Siegel.cx U + Complex.I • Siegel.cx W
  constructor
  · intro h
    have hm : Siegel.metricForm Y Zdot Zdot = 0 := by linarith
    have hZ0 : Zdot = 0 := by
      by_contra hne
      exact (Siegel.metricForm_self_pos hYpos (isSymm_cx_add_I_smul hUs hWs) hne).ne' hm
    exact Siegel.cx_add_I_smul_eq_zero hZ0
  · rintro ⟨rfl, rfl⟩
    have hZ0 : Zdot = 0 := by simp [Zdot]
    rw [hZ0]
    simp [Siegel.metricForm]

/-- **All-genera cusp-height inequality**: generalizing `NoetherOrbifold.height_sq_mul_le`
(`N² y² ≤ A² − NX`), `2 tr((N Y)²) ≤ tr(μ²)`. -/
theorem trace_chargeNSiegel_mul_sq_le {X Y U W : Matrix n n ℝ}
    (hXs : X.IsSymm) (hYpos : Y.PosDef) (hUs : U.IsSymm) (hWs : W.IsSymm) :
    2 * ((chargeNSiegel Y U * Y) ^ 2).trace ≤ (chargeSiegel X Y U W ^ 2).trace := by
  have hYu : IsUnit Y.det := hYpos.det_pos.ne'.isUnit
  have hNY : chargeNSiegel Y U * Y = Y⁻¹ * U := by
    rw [chargeNSiegel, Matrix.mul_assoc (Y⁻¹ * U), nonsing_inv_mul Y hYu, Matrix.mul_one]
  have hNYsq : (chargeNSiegel Y U * Y) ^ 2 = Y⁻¹ * U * Y⁻¹ * U := by
    rw [hNY, sq, ← Matrix.mul_assoc]
  have hW_nonneg : 0 ≤ (Y⁻¹ * W * Y⁻¹ * W).trace := by
    have hWs' : (Siegel.cx W).IsSymm := by
      rw [IsSymm, ← Siegel.cx_transpose, hWs.eq]
    have h1 := metricForm_self_nonneg hYpos hWs'
    have hre : (Siegel.cx W).map Complex.re = W := by ext i j; simp [Siegel.cx]
    have him : (Siegel.cx W).map Complex.im = 0 := by ext i j; simp [Siegel.cx]
    simpa [Siegel.metricForm, hre, him] using h1
  rw [hNYsq, trace_chargeSiegel_sq_eq_trace_add hXs (isSymm_of_posDef hYpos) hUs hWs hYu]
  linarith

end PeriodBasisAndEnergy

/-! ## Section 3: Differentiation of `complexStructure (X t) (Y t)` -/

section ComplexStructureDeriv

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def cxLinearMap (m : Type*) [Fintype m] [DecidableEq m] :
    Matrix m m ℝ →ₗ[ℝ] Matrix m m ℂ where
  toFun := Siegel.cx
  map_add' := Siegel.cx_add
  map_smul' _ _ := by ext i j; simp [Siegel.cx]

theorem hasDerivAt_cx {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℝ → Matrix m m ℝ} {f' : Matrix m m ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => Siegel.cx (f s)) (Siegel.cx f') t :=
  ((cxLinearMap m).toContinuousLinearMap.hasFDerivAt (x := f t)).comp_hasDerivAt t hf

private def blockInl₁₁ (𝕜 : Type*) [RCLike 𝕜] :
    Matrix n n 𝕜 →ₗ[ℝ] Matrix (n ⊕ n) (n ⊕ n) 𝕜 where
  toFun A := fromBlocks A 0 0 0
  map_add' A B := by rw [fromBlocks_add]; simp
  map_smul' c A := by
    have hz : c • (0 : Matrix n n 𝕜) = 0 := smul_zero c
    simpa [hz] using (fromBlocks_smul c A 0 0 0).symm

private def blockInl₁₂ (𝕜 : Type*) [RCLike 𝕜] :
    Matrix n n 𝕜 →ₗ[ℝ] Matrix (n ⊕ n) (n ⊕ n) 𝕜 where
  toFun B := fromBlocks 0 B 0 0
  map_add' A B := by rw [fromBlocks_add]; simp
  map_smul' c B := by
    have hz : c • (0 : Matrix n n 𝕜) = 0 := smul_zero c
    simpa [hz] using (fromBlocks_smul c 0 B 0 0).symm

private def blockInl₂₁ (𝕜 : Type*) [RCLike 𝕜] :
    Matrix n n 𝕜 →ₗ[ℝ] Matrix (n ⊕ n) (n ⊕ n) 𝕜 where
  toFun C := fromBlocks 0 0 C 0
  map_add' A B := by rw [fromBlocks_add]; simp
  map_smul' c C := by
    have hz : c • (0 : Matrix n n 𝕜) = 0 := smul_zero c
    simpa [hz] using (fromBlocks_smul c 0 0 C 0).symm

private def blockInl₂₂ (𝕜 : Type*) [RCLike 𝕜] :
    Matrix n n 𝕜 →ₗ[ℝ] Matrix (n ⊕ n) (n ⊕ n) 𝕜 where
  toFun D := fromBlocks 0 0 0 D
  map_add' A B := by rw [fromBlocks_add]; simp
  map_smul' c D := by
    have hz : c • (0 : Matrix n n 𝕜) = 0 := smul_zero c
    simpa [hz] using (fromBlocks_smul c 0 0 0 D).symm

omit [DecidableEq n] in
theorem hasDerivAt_fromBlocks {𝕜 : Type*} [RCLike 𝕜]
    {A B C D : ℝ → Matrix n n 𝕜} {A' B' C' D' : Matrix n n 𝕜} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t)
    (hC : HasDerivAt C C' t) (hD : HasDerivAt D D' t) :
    HasDerivAt (fun s => fromBlocks (A s) (B s) (C s) (D s))
      (fromBlocks A' B' C' D') t := by
  have h1 := ((blockInl₁₁ (n := n) 𝕜).toContinuousLinearMap.hasFDerivAt
    (x := A t)).comp_hasDerivAt t hA
  have h2 := ((blockInl₁₂ (n := n) 𝕜).toContinuousLinearMap.hasFDerivAt
    (x := B t)).comp_hasDerivAt t hB
  have h3 := ((blockInl₂₁ (n := n) 𝕜).toContinuousLinearMap.hasFDerivAt
    (x := C t)).comp_hasDerivAt t hC
  have h4 := ((blockInl₂₂ (n := n) 𝕜).toContinuousLinearMap.hasFDerivAt
    (x := D t)).comp_hasDerivAt t hD
  refine (((h1.add h2).add h3).add h4).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards with s
    simp [blockInl₁₁, blockInl₁₂, blockInl₂₁, blockInl₂₂, fromBlocks_add]
  · change fromBlocks A' 0 0 0 + fromBlocks 0 B' 0 0 +
        fromBlocks 0 0 C' 0 + fromBlocks 0 0 0 D' = fromBlocks A' B' C' D'
    simp [fromBlocks_add]

/-- The derivative of a curve of symmetric matrices is symmetric. -/
theorem isSymm_of_hasDerivAt {F : ℝ → Matrix n n ℝ} {F' : Matrix n n ℝ} {t : ℝ}
    (hFs : ∀ s, (F s).IsSymm) (hd : HasDerivAt F F' t) : F'.IsSymm := by
  ext i j
  have hji := Siegel.hasDerivAt_matrix_entry hd j i
  have hij := Siegel.hasDerivAt_matrix_entry hd i j
  have heq : (fun s => F s j i) = fun s => F s i j :=
    funext fun s => (hFs s).apply i j
  rw [heq] at hji
  exact hji.unique hij

/-- **Derivative of `Siegel.complexStructure` along a curve `(X(s), Y(s))`**. -/
theorem hasDerivAt_complexStructure {X Y : ℝ → Matrix n n ℝ} {U W : Matrix n n ℝ} {t : ℝ}
    (hXs : ∀ s, (X s).IsSymm) (hYs : ∀ s, (Y s).IsSymm) (hYu : IsUnit (Y t).det)
    (hX' : HasDerivAt X U t) (hY' : HasDerivAt Y W t) :
    HasDerivAt (fun s => Siegel.complexStructure (X s) (Y s))
      (velocitySiegel (X t) (Y t) U W) t := by
  have hUs : U.IsSymm := isSymm_of_hasDerivAt hXs hX'
  have hWs : W.IsSymm := isSymm_of_hasDerivAt hYs hY'
  have hInv : HasDerivAt (fun s => (Y s)⁻¹) (-((Y t)⁻¹ * W * (Y t)⁻¹)) t :=
    Siegel.hasDerivAt_matrix_inv hY' hYu
  have h11 := (hX'.fun_mul hInv).neg
  have h12 := hY'.neg.sub ((hX'.fun_mul hInv).fun_mul hX')
  have h21 := hInv
  have h22 := hInv.fun_mul hX'
  refine (hasDerivAt_fromBlocks h11 h12 h21 h22).congr_deriv ?_
  have hYP : Y t * (Y t)⁻¹ = 1 := mul_nonsing_inv (Y t) hYu
  have hYP' : ∀ R : Matrix n n ℝ, Y t * ((Y t)⁻¹ * R) = R := fun R => by
    rw [← Matrix.mul_assoc, hYP, Matrix.one_mul]
  rw [velocitySiegel, Siegel.complexStructure, chargeSiegel,
    transpose_chargeASiegel (hXs t) (hYs t) hUs hWs, fromBlocks_neg, fromBlocks_multiply]
  simp only [chargeASiegel, chargeXSiegel, chargeNSiegel]
  congr 1
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_neg, neg_add_rev, neg_sub, neg_neg,
      Matrix.mul_assoc, hYP']
    abel
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.neg_mul, Matrix.mul_neg, neg_add_rev, neg_sub, neg_neg,
      Matrix.mul_assoc, hYP']
    abel
  · noncomm_ring
  · noncomm_ring

/-- **Identification of `NoetherGenusTwo.charge` in Siegel coordinates**: along any differentiable
curve `(X(t), Y(t))` in `ℍ_n`, the abstract Noether charge `μ = J V` is `chargeSiegel`. -/
theorem charge_complexStructure_eq {X Y U W : ℝ → Matrix n n ℝ}
    {V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hXs : ∀ t, (X t).IsSymm) (hYs : ∀ t, (Y t).IsSymm) (hYu : ∀ t, IsUnit (Y t).det)
    (hdx : ∀ t, HasDerivAt X (U t) t) (hdy : ∀ t, HasDerivAt Y (W t) t)
    (hV : ∀ t, HasDerivAt (fun s => Siegel.complexStructure (X s) (Y s)) (V t) t) (t : ℝ) :
    NoetherGenusTwo.charge (fun s => Siegel.complexStructure (X s) (Y s)) V t =
      chargeSiegel (X t) (Y t) (U t) (W t) := by
  have hv : V t = velocitySiegel (X t) (Y t) (U t) (W t) :=
    (hV t).unique (hasDerivAt_complexStructure hXs hYs (hYu t) (hdx t) (hdy t))
  rw [NoetherGenusTwo.charge, hv, complexStructure_mul_velocitySiegel (hYu t)]

end ComplexStructureDeriv

/-! ## Section 4: The All-Genera Siegel Geodesic Equation (`Z̈ = −i Ż Y⁻¹ Ż`) -/

section SiegelGeodesic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A geodesic `(X(t), Y(t))` in the Siegel upper half-space `ℍ_n` with real/imaginary velocity
components `(U(t), W(t)) = (Ẋ(t), Ẏ(t))`:
`Ü = U Y⁻¹ W + W Y⁻¹ U` and `Ẅ = W Y⁻¹ W − U Y⁻¹ U`
(equivalently `Z̈ = −i Ż Y⁻¹ Ż`). -/
structure IsSiegelGeodesic (X Y U W : ℝ → Matrix n n ℝ) : Prop where
  isSymm_X : ∀ t, (X t).IsSymm
  posDef_Y : ∀ t, (Y t).PosDef
  dx : ∀ t, HasDerivAt X (U t) t
  dy : ∀ t, HasDerivAt Y (W t) t
  du : ∀ t, HasDerivAt U (U t * (Y t)⁻¹ * W t + W t * (Y t)⁻¹ * U t) t
  dw : ∀ t, HasDerivAt W (W t * (Y t)⁻¹ * W t - U t * (Y t)⁻¹ * U t) t

namespace IsSiegelGeodesic

variable {X Y U W : ℝ → Matrix n n ℝ}

theorem isSymm_Y (hg : IsSiegelGeodesic X Y U W) (t : ℝ) : (Y t).IsSymm :=
  isSymm_of_posDef (hg.posDef_Y t)

theorem isUnit_det_Y (hg : IsSiegelGeodesic X Y U W) (t : ℝ) : IsUnit (Y t).det :=
  (hg.posDef_Y t).det_pos.ne'.isUnit

theorem isSymm_U (hg : IsSiegelGeodesic X Y U W) (t : ℝ) : (U t).IsSymm :=
  isSymm_of_hasDerivAt hg.isSymm_X (hg.dx t)

theorem isSymm_W (hg : IsSiegelGeodesic X Y U W) (t : ℝ) : (W t).IsSymm :=
  isSymm_of_hasDerivAt hg.isSymm_Y (hg.dy t)

end IsSiegelGeodesic

/-- **Complex-matrix reformulation of Siegel's geodesic acceleration**:
the real and imaginary system `U'' = U Y⁻¹ W + W Y⁻¹ U`, `W'' = W Y⁻¹ W − U Y⁻¹ U`
is equivalent to `Z̈ = −i Ż Y⁻¹ Ż`. -/
theorem isSiegelGeodesic_complex_accel (Y U W U'' W'' : Matrix n n ℝ) :
    let Z' := Siegel.cx U + Complex.I • Siegel.cx W
    let Z'' := Siegel.cx U'' + Complex.I • Siegel.cx W''
    (U'' = U * Y⁻¹ * W + W * Y⁻¹ * U ∧ W'' = W * Y⁻¹ * W - U * Y⁻¹ * U) ↔
      Z'' = (-Complex.I) • (Z' * Siegel.cx Y⁻¹ * Z') := by
  intro Z' Z''
  have hrhs :
      (-Complex.I) • (Z' * Siegel.cx Y⁻¹ * Z') =
        Siegel.cx (U * Y⁻¹ * W + W * Y⁻¹ * U) +
          Complex.I • Siegel.cx (W * Y⁻¹ * W - U * Y⁻¹ * U) := by
    simp only [Z', Siegel.cx_add, Siegel.cx_sub, Siegel.cx_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_sub, smul_neg, neg_smul, smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul, Matrix.mul_assoc]
    abel
  rw [hrhs]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Z'', h1, h2]
  · intro h
    have h0 :
        Siegel.cx (U'' - (U * Y⁻¹ * W + W * Y⁻¹ * U)) +
          Complex.I • Siegel.cx (W'' - (W * Y⁻¹ * W - U * Y⁻¹ * U)) = 0 := by
      rw [Siegel.cx_sub, Siegel.cx_sub, smul_sub, sub_add_sub_comm]
      exact sub_eq_zero.mpr h
    obtain ⟨h1, h2⟩ := Siegel.cx_add_I_smul_eq_zero h0
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- Key period-matrix differentiation lemma: along any `C²` curve `(X, Y)` in `ℍ_n`, the
derivative `μ'` of `chargeSiegel` vanishes at `t` iff `Z''(t) = −i Z'(t) Y(t)⁻¹ Z'(t)`,
and `V'(t) = J(t) V(t)²` holds if and only if `μ' = 0`. -/
private theorem hasDerivAt_velocitySiegel_iff_complex_accel
    {X Y U W U'' W'' : ℝ → Matrix n n ℝ}
    (hXs : ∀ t, (X t).IsSymm) (hYp : ∀ t, (Y t).PosDef)
    (hdx : ∀ t, HasDerivAt X (U t) t) (hdy : ∀ t, HasDerivAt Y (W t) t)
    (hdu : ∀ t, HasDerivAt U (U'' t) t) (hdw : ∀ t, HasDerivAt W (W'' t) t) (t : ℝ) :
    HasDerivAt (fun s => velocitySiegel (X s) (Y s) (U s) (W s))
      (Siegel.complexStructure (X t) (Y t) *
        velocitySiegel (X t) (Y t) (U t) (W t) *
        velocitySiegel (X t) (Y t) (U t) (W t)) t ↔
    Siegel.cx (U'' t) + Complex.I • Siegel.cx (W'' t) =
      (-Complex.I) •
        ((Siegel.cx (U t) + Complex.I • Siegel.cx (W t)) * Siegel.cx (Y t)⁻¹ *
          (Siegel.cx (U t) + Complex.I • Siegel.cx (W t))) := by
  have hYs : ∀ s, (Y s).IsSymm := fun s => isSymm_of_posDef (hYp s)
  have hYu : ∀ s, IsUnit (Y s).det := fun s => (hYp s).det_pos.ne'.isUnit
  have hUs : ∀ s, (U s).IsSymm := fun s => isSymm_of_hasDerivAt hXs (hdx s)
  have hWs : ∀ s, (W s).IsSymm := fun s => isSymm_of_hasDerivAt hYs (hdy s)
  set J : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s => Siegel.complexStructure (X s) (Y s)
  set μ : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s => chargeSiegel (X s) (Y s) (U s) (W s)
  set V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun s => velocitySiegel (X s) (Y s) (U s) (W s)
  have hJsq : ∀ s, J s * J s = -1 := fun s => Siegel.complexStructure_mul_self (hYu s)
  have hdJ : ∀ s, HasDerivAt J (V s) s := fun s =>
    hasDerivAt_complexStructure hXs hYs (hYu s) (hdx s) (hdy s)
  -- Differentiate μ = chargeSiegel to obtain some derivative M' at t
  have hdInv : HasDerivAt (fun s => (Y s)⁻¹) (-((Y t)⁻¹ * W t * (Y t)⁻¹)) t :=
    Siegel.hasDerivAt_matrix_inv (hdy t) (hYu t)
  have hdN := ((hdInv.mul (hdu t)).mul hdInv).neg
  have hdA := ((hdw t).add (((hdx t).mul hdInv).mul (hdu t))).mul hdInv
  have hdAt := (hdInv.mul ((hdw t).add (((hdu t).mul hdInv).mul (hdx t)))).neg
  have hdX := ((((((hdx t).mul hdInv).mul (hdu t)).mul hdInv).mul (hdx t)).sub (hdu t)
    |>.add (((hdx t).mul hdInv).mul (hdw t))).add (((hdw t).mul hdInv).mul (hdx t))
  have hdμ_aux := hasDerivAt_fromBlocks hdA hdX hdN hdAt
  obtain ⟨M', hdμ⟩ : ∃ M', HasDerivAt μ M' t := by
    refine ⟨_, hdμ_aux.congr_of_eventuallyEq ?_⟩
    filter_upwards with s
    simp only [μ, chargeSiegel, transpose_chargeASiegel (hXs s) (hYs s) (hUs s) (hWs s)]
    rfl
  -- Step 1: HasDerivAt V (J t * V t * V t) t ↔ M' = 0
  have hanti : V t * J t = -(J t * V t) := by
    have h1 : HasDerivAt (fun s => J s * J s) (V t * J t + J t * V t) t :=
      (hdJ t).fun_mul (hdJ t)
    have hc : (fun s => J s * J s) = fun _ => (-1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := funext hJsq
    rw [hc] at h1
    exact eq_neg_of_add_eq_zero_left (h1.unique (hasDerivAt_const t _))
  have hJV : J t * V t = μ t := complexStructure_mul_velocitySiegel (hYu t)
  have hdV : HasDerivAt V (J t * V t * V t - J t * M') t := by
    refine ((hdJ t).neg.fun_mul hdμ).congr_deriv ?_
    rw [← hJV, Matrix.neg_mul, ← Matrix.mul_assoc (V t), hanti, Matrix.neg_mul, neg_neg,
      sub_eq_add_neg, Pi.neg_apply, Matrix.neg_mul]
  have hV_iff : HasDerivAt V (J t * V t * V t) t ↔ M' = 0 := by
    constructor
    · intro hV'
      have heq : J t * V t * V t - J t * M' = J t * V t * V t := hdV.unique hV'
      have hJM : J t * M' = 0 := by
        simpa using sub_eq_self.mp heq
      calc M' = -((J t * J t) * M') := by rw [hJsq t, neg_one_mul, neg_neg]
        _ = -(J t * (J t * M')) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hJM, Matrix.mul_zero, neg_zero]
    · rintro rfl
      simpa using hdV
  rw [hV_iff]
  -- Step 2: Differentiate the period-matrix identity at t
  set Z : ℝ → Matrix n n ℂ := fun s => Siegel.cx (X s) + Complex.I • Siegel.cx (Y s)
  set Zbar : ℝ → Matrix n n ℂ := fun s => Siegel.cx (X s) - Complex.I • Siegel.cx (Y s)
  set Z' : ℝ → Matrix n n ℂ := fun s => Siegel.cx (U s) + Complex.I • Siegel.cx (W s)
  set Zbar' : ℝ → Matrix n n ℂ := fun s => Siegel.cx (U s) - Complex.I • Siegel.cx (W s)
  set Z'' : Matrix n n ℂ := Siegel.cx (U'' t) + Complex.I • Siegel.cx (W'' t)
  have hdZ : HasDerivAt Z (Z' t) t :=
    (hasDerivAt_cx (hdx t)).add ((hasDerivAt_cx (hdy t)).const_smul Complex.I)
  have hdZbar : HasDerivAt Zbar (Zbar' t) t :=
    (hasDerivAt_cx (hdx t)).sub ((hasDerivAt_cx (hdy t)).const_smul Complex.I)
  have hdZ' : HasDerivAt Z' Z'' t :=
    (hasDerivAt_cx (hdu t)).add ((hasDerivAt_cx (hdw t)).const_smul Complex.I)
  have hdPM : HasDerivAt (fun s => Siegel.periodMatrix (Z s)) (fromBlocks 0 (Z' t) 0 0) t :=
    hasDerivAt_fromBlocks (hasDerivAt_const t 1) hdZ
      (hasDerivAt_const t 0) (hasDerivAt_const t 0)
  have hdPMbar :
      HasDerivAt (fun s => Siegel.periodMatrix (Zbar s)) (fromBlocks 0 (Zbar' t) 0 0) t :=
    hasDerivAt_fromBlocks (hasDerivAt_const t 1) hdZbar
      (hasDerivAt_const t 0) (hasDerivAt_const t 0)
  have hdCxInv :
      HasDerivAt (fun s => Siegel.cx (Y s)⁻¹)
        (-(Siegel.cx (Y t)⁻¹ * Siegel.cx (W t) * Siegel.cx (Y t)⁻¹)) t := by
    refine (hasDerivAt_cx hdInv).congr_deriv ?_
    simp [Siegel.cx_neg, Siegel.cx_mul]
  have hdTop :
      HasDerivAt (fun s => fromBlocks (Z' s * Siegel.cx (Y s)⁻¹) 0 0 0)
        (fromBlocks
          (Z'' * Siegel.cx (Y t)⁻¹ +
            Z' t * -(Siegel.cx (Y t)⁻¹ * Siegel.cx (W t) * Siegel.cx (Y t)⁻¹))
          0 0 0) t :=
    hasDerivAt_fromBlocks (hdZ'.mul hdCxInv) (hasDerivAt_const t 0)
      (hasDerivAt_const t 0) (hasDerivAt_const t 0)
  have hdLHS := hdPM.fun_mul (hasDerivAt_cx hdμ)
  have hdRHS := (hdTop.fun_mul hdPMbar).const_smul (-Complex.I)
  have hId :
      (fun s => Siegel.periodMatrix (Z s) * Siegel.cx (μ s)) =
        fun s =>
          (-Complex.I) •
            (fromBlocks (Z' s * Siegel.cx (Y s)⁻¹) 0 0 0 * Siegel.periodMatrix (Zbar s)) :=
    funext fun s => periodMatrix_mul_chargeSiegel (hXs s) (hYs s) (hUs s) (hWs s) (hYu s)
  rw [hId] at hdLHS
  have hDerivEq := hdLHS.unique hdRHS
  -- Simplify hDerivEq into periodMatrix (Z t) * cx M' = (-I) • (fromBlocks .. * periodMatrix ..)
  set Acc : Matrix n n ℂ := Z'' + Complex.I • (Z' t * Siegel.cx (Y t)⁻¹ * Z' t)
  have hPM_M' :
      Siegel.periodMatrix (Z t) * Siegel.cx M' =
        (-Complex.I) •
          (fromBlocks (Acc * Siegel.cx (Y t)⁻¹) 0 0 0 * Siegel.periodMatrix (Zbar t)) := by
    have hPY : Siegel.cx (Y t)⁻¹ * Siegel.cx (Y t) = 1 := by
      rw [← Siegel.cx_mul, nonsing_inv_mul (Y t) (hYu t), Siegel.cx_one]
    have hSub :
        Siegel.periodMatrix (Z t) * Siegel.cx M' =
          (-Complex.I) •
            (fromBlocks
                (Z'' * Siegel.cx (Y t)⁻¹ +
                  Z' t * -(Siegel.cx (Y t)⁻¹ * Siegel.cx (W t) * Siegel.cx (Y t)⁻¹))
                0 0 0 *
              Siegel.periodMatrix (Zbar t) +
              fromBlocks (Z' t * Siegel.cx (Y t)⁻¹) 0 0 0 * fromBlocks 0 (Zbar' t) 0 0) +
            -(fromBlocks 0 (Z' t) 0 0 * Siegel.cx (μ t)) := by
      rw [← sub_eq_add_neg]
      exact eq_sub_of_add_eq' hDerivEq
    rw [hSub]
    simp only [μ, chargeSiegel, transpose_chargeASiegel (hXs t) (hYs t) (hUs t) (hWs t),
      Siegel.periodMatrix, Siegel.cx_fromBlocks, fromBlocks_multiply, fromBlocks_neg,
      fromBlocks_add, fromBlocks_smul,
      Acc, Zbar, Z', Zbar', chargeNSiegel,
      Siegel.cx_neg, Siegel.cx_add, Siegel.cx_mul,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, smul_zero]
    congr 1
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_neg, neg_smul, smul_smul, neg_add_rev, mul_neg, neg_mul, neg_neg,
        Complex.I_mul_I, one_smul, Matrix.mul_assoc]
      abel
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_neg, neg_smul, smul_smul,
        neg_add_rev, mul_neg, neg_mul, neg_neg, Complex.I_mul_I, one_smul, Matrix.mul_assoc,
        hPY, Matrix.mul_one]
      abel
  have hImZ : (Z t).map Complex.im = Y t := map_im_cx_add_I_smul (X t) (Y t)
  constructor
  · rintro rfl
    rw [Siegel.cx_zero, Matrix.mul_zero] at hPM_M'
    rw [Siegel.periodMatrix, fromBlocks_multiply, fromBlocks_smul, ← fromBlocks_zero] at hPM_M'
    obtain ⟨h11, -, -, -⟩ := fromBlocks_inj.mp hPM_M'.symm
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero] at h11
    have hAccP : Acc * Siegel.cx (Y t)⁻¹ = 0 :=
      (smul_eq_zero.mp h11).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    have hPY : Siegel.cx (Y t)⁻¹ * Siegel.cx (Y t) = 1 := by
      rw [← Siegel.cx_mul, nonsing_inv_mul (Y t) (hYu t), Siegel.cx_one]
    have hAcc0 : Acc = 0 := by
      calc Acc = Acc * (Siegel.cx (Y t)⁻¹ * Siegel.cx (Y t)) := by rw [hPY, Matrix.mul_one]
        _ = (Acc * Siegel.cx (Y t)⁻¹) * Siegel.cx (Y t) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hAccP, Matrix.zero_mul]
    simpa only [Acc, neg_smul, eq_neg_iff_add_eq_zero] using eq_neg_of_add_eq_zero_left hAcc0
  · intro hZ''
    have hAcc0 : Acc = 0 := by
      simp only [Acc, Z'', hZ'', Z', neg_smul, neg_add_cancel]
    rw [hAcc0, Matrix.zero_mul] at hPM_M'
    have h0 : Siegel.periodMatrix (Z t) * Siegel.cx M' =
        Siegel.periodMatrix (Z t) * Siegel.cx 0 := by
      rw [hPM_M', Siegel.cx_zero, Matrix.mul_zero, Siegel.periodMatrix, fromBlocks_multiply,
        fromBlocks_smul]
      simp [fromBlocks_zero]
    exact Siegel.periodMatrix_mul_cx_injective (by rw [hImZ]; exact hYu t) h0

/-- **Main Equivalence Theorem**: for any `C²` curve `(X(t), Y(t))` in `ℍ_n`, the induced curve
`J_{Z(t)}` satisfies the geodesic equation `V̇ = J V²` (`IsCSGeodesic`) if and only if
`(X, Y, U, W)` satisfies Siegel's equation `Z̈ = −i Ż Y⁻¹ Ż` (`IsSiegelGeodesic`). -/
theorem isCSGeodesic_complexStructure_iff_isSiegelGeodesic
    {X Y U W U'' W'' : ℝ → Matrix n n ℝ}
    (hXs : ∀ t, (X t).IsSymm) (hYp : ∀ t, (Y t).PosDef)
    (hdx : ∀ t, HasDerivAt X (U t) t) (hdy : ∀ t, HasDerivAt Y (W t) t)
    (hdu : ∀ t, HasDerivAt U (U'' t) t) (hdw : ∀ t, HasDerivAt W (W'' t) t) :
    NoetherGenusTwo.IsCSGeodesic
      (fun t => Siegel.complexStructure (X t) (Y t))
      (fun t => velocitySiegel (X t) (Y t) (U t) (W t)) ↔
    IsSiegelGeodesic X Y U W := by
  have hYs : ∀ t, (Y t).IsSymm := fun t => isSymm_of_posDef (hYp t)
  have hYu : ∀ t, IsUnit (Y t).det := fun t => (hYp t).det_pos.ne'.isUnit
  constructor
  · intro hcs
    refine ⟨hXs, hYp, hdx, hdy, fun t => ?_, fun t => ?_⟩
    · have hacc := (isSiegelGeodesic_complex_accel (Y t) (U t) (W t) (U'' t) (W'' t)).mpr
        ((hasDerivAt_velocitySiegel_iff_complex_accel hXs hYp hdx hdy hdu hdw t).mp
          (hcs.hasDerivAt_V t))
      exact hacc.1 ▸ hdu t
    · have hacc := (isSiegelGeodesic_complex_accel (Y t) (U t) (W t) (U'' t) (W'' t)).mpr
        ((hasDerivAt_velocitySiegel_iff_complex_accel hXs hYp hdx hdy hdu hdw t).mp
          (hcs.hasDerivAt_V t))
      exact hacc.2 ▸ hdw t
  · intro hsg
    refine ⟨fun t => Siegel.complexStructure_mul_self (hYu t),
      fun t => hasDerivAt_complexStructure hXs hYs (hYu t) (hdx t) (hdy t), fun t => ?_⟩
    have hu_eq : U'' t = U t * (Y t)⁻¹ * W t + W t * (Y t)⁻¹ * U t :=
      (hdu t).unique (hsg.du t)
    have hw_eq : W'' t = W t * (Y t)⁻¹ * W t - U t * (Y t)⁻¹ * U t :=
      (hdw t).unique (hsg.dw t)
    exact (hasDerivAt_velocitySiegel_iff_complex_accel hXs hYp hdx hdy hdu hdw t).mpr
      ((isSiegelGeodesic_complex_accel (Y t) (U t) (W t) (U'' t) (W'' t)).mp ⟨hu_eq, hw_eq⟩)

/-- Every `IsSiegelGeodesic` induces a complex-structure geodesic `IsCSGeodesic`. -/
theorem IsSiegelGeodesic.isCSGeodesic {X Y U W : ℝ → Matrix n n ℝ}
    (hg : IsSiegelGeodesic X Y U W) :
    NoetherGenusTwo.IsCSGeodesic
      (fun t => Siegel.complexStructure (X t) (Y t))
      (fun t => velocitySiegel (X t) (Y t) (U t) (W t)) :=
  (isCSGeodesic_complexStructure_iff_isSiegelGeodesic
    hg.isSymm_X hg.posDef_Y hg.dx hg.dy hg.du hg.dw).mpr hg

/-! ### Conservation laws and all-genera height bound along Siegel geodesics -/

/-- **Conservation of the full symplectic Noether charge** in arbitrary genus `n`. -/
theorem chargeSiegel_const {X Y U W : ℝ → Matrix n n ℝ}
    (hg : IsSiegelGeodesic X Y U W) (t : ℝ) :
    chargeSiegel (X t) (Y t) (U t) (W t) = chargeSiegel (X 0) (Y 0) (U 0) (W 0) := by
  have hc := hg.isCSGeodesic.charge_const t
  simpa only [NoetherGenusTwo.charge,
    complexStructure_mul_velocitySiegel (hg.isUnit_det_Y t),
    complexStructure_mul_velocitySiegel (hg.isUnit_det_Y 0)] using hc

theorem chargeNSiegel_const {X Y U W : ℝ → Matrix n n ℝ}
    (hg : IsSiegelGeodesic X Y U W) (t : ℝ) :
    chargeNSiegel (Y t) (U t) = chargeNSiegel (Y 0) (U 0) := by
  have h := chargeSiegel_const hg t
  rw [chargeSiegel, chargeSiegel] at h
  exact neg_inj.mp (fromBlocks_inj.mp h).2.2.1

theorem chargeASiegel_const {X Y U W : ℝ → Matrix n n ℝ}
    (hg : IsSiegelGeodesic X Y U W) (t : ℝ) :
    chargeASiegel (X t) (Y t) (U t) (W t) = chargeASiegel (X 0) (Y 0) (U 0) (W 0) := by
  have h := chargeSiegel_const hg t
  rw [chargeSiegel, chargeSiegel] at h
  exact (fromBlocks_inj.mp h).1

theorem chargeXSiegel_const {X Y U W : ℝ → Matrix n n ℝ}
    (hg : IsSiegelGeodesic X Y U W) (t : ℝ) :
    chargeXSiegel (X t) (Y t) (U t) (W t) = chargeXSiegel (X 0) (Y 0) (U 0) (W 0) := by
  have h := chargeSiegel_const hg t
  rw [chargeSiegel, chargeSiegel] at h
  exact (fromBlocks_inj.mp h).2.1

/-- **Conservation of Siegel Kähler kinetic energy** `g_{Y(t)}(Ż(t), Ż(t))` along geodesics. -/
theorem metricForm_const {X Y U W : ℝ → Matrix n n ℝ}
    (hg : IsSiegelGeodesic X Y U W) (t : ℝ) :
    let Z' := fun s => Siegel.cx (U s) + Complex.I • Siegel.cx (W s)
    Siegel.metricForm (Y t) (Z' t) (Z' t) = Siegel.metricForm (Y 0) (Z' 0) (Z' 0) := by
  intro Z'
  have ht := trace_chargeSiegel_sq_eq_metricForm (hg.isSymm_X t) (hg.isSymm_Y t)
    (hg.isSymm_U t) (hg.isSymm_W t) (hg.isUnit_det_Y t)
  have h0 := trace_chargeSiegel_sq_eq_metricForm (hg.isSymm_X 0) (hg.isSymm_Y 0)
    (hg.isSymm_U 0) (hg.isSymm_W 0) (hg.isUnit_det_Y 0)
  rw [chargeSiegel_const hg t] at ht
  linarith

/-- **All-genera cusp-avoidance / height bound** along Siegel geodesics:
`2 tr((N₀ Y(t))²) ≤ tr(μ₀²)` for all `t ∈ ℝ`. -/
theorem siegel_height_bound {X Y U W : ℝ → Matrix n n ℝ}
    (hg : IsSiegelGeodesic X Y U W) (t : ℝ) :
    2 * ((chargeNSiegel (Y 0) (U 0) * Y t) ^ 2).trace ≤
      (chargeSiegel (X 0) (Y 0) (U 0) (W 0) ^ 2).trace := by
  rw [← chargeNSiegel_const hg t, ← chargeSiegel_const hg t]
  exact trace_chargeNSiegel_mul_sq_le (hg.isSymm_X t) (hg.posDef_Y t)
    (hg.isSymm_U t) (hg.isSymm_W t)

end SiegelGeodesic

/-! ## Section 5: Genus-1 Specialization Recovering `NoetherOrbifold.IsGeodesic` -/

section GenusOneSpecialization

private def fin1LinearMap : ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ where
  toFun c := Matrix.of ![![c]]
  map_add' a b := (fin1_add a b).symm
  map_smul' c a := by
    ext i j
    fin_cases i
    fin_cases j
    simp

theorem isSymm_fin1 (a : ℝ) : (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

theorem posDef_fin1_iff (a : ℝ) :
    (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ↔ 0 < a := by
  constructor
  · intro h
    have hw : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h0 =>
      one_ne_zero (congrFun h0 0)
    have hpos := h.dotProduct_mulVec_pos hw
    simpa [dotProduct, mulVec] using hpos
  · intro ha
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact isSymm_fin1 a
    · have hw0 : w 0 ≠ 0 := by
        intro h0
        apply hw
        ext i
        fin_cases i
        exact h0
      have hval : star w ⬝ᵥ (Matrix.of ![![a]] *ᵥ w) = a * (w 0) ^ 2 := by
        simp only [star_trivial, dotProduct, mulVec, Fintype.sum_unique, Fin.default_eq_zero,
          Matrix.of_apply, Matrix.cons_val_zero]
        ring
      rw [hval]
      exact mul_pos ha (sq_pos_of_ne_zero hw0)

theorem hasDerivAt_fin1_iff {f : ℝ → ℝ} {f' : ℝ} {t : ℝ} :
    HasDerivAt (fun s => (Matrix.of ![![f s]] : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.of ![![f']]) t ↔ HasDerivAt f f' t := by
  constructor
  · intro h
    simpa using Siegel.hasDerivAt_matrix_entry h 0 0
  · intro h
    exact (fin1LinearMap.toContinuousLinearMap.hasFDerivAt (x := f t)).comp_hasDerivAt t h

private theorem fin1_accel_u {y u v : ℝ} (hy : y ≠ 0) :
    (Matrix.of ![![u]] : Matrix (Fin 1) (Fin 1) ℝ) *
        (Matrix.of ![![y]])⁻¹ * Matrix.of ![![v]] +
      Matrix.of ![![v]] * (Matrix.of ![![y]])⁻¹ * Matrix.of ![![u]] =
      Matrix.of ![![2 * u * v / y]] := by
  rw [fin1_inv hy]
  simp only [fin1_mul, fin1_add]
  apply fin1_eq_of_eq
  field_simp
  ring

private theorem fin1_accel_v {y u v : ℝ} (hy : y ≠ 0) :
    (Matrix.of ![![v]] : Matrix (Fin 1) (Fin 1) ℝ) *
        (Matrix.of ![![y]])⁻¹ * Matrix.of ![![v]] -
      Matrix.of ![![u]] * (Matrix.of ![![y]])⁻¹ * Matrix.of ![![u]] =
      Matrix.of ![![(v ^ 2 - u ^ 2) / y]] := by
  rw [fin1_inv hy]
  simp only [fin1_mul, fin1_sub]
  apply fin1_eq_of_eq
  field_simp

/-- **Genus-1 specialization**: on `1 × 1` matrices, `IsSiegelGeodesic` recovers
`NoetherOrbifold.IsGeodesic` (`ẍ = 2ẋẏ/y`, `ÿ = (ẏ² − ẋ²)/y`). -/
theorem isSiegelGeodesic_fin1_iff (x y u v : ℝ → ℝ) :
    NoetherOrbifold.IsGeodesic x y u v ↔
      IsSiegelGeodesic
        (fun t => Matrix.of ![![x t]])
        (fun t => Matrix.of ![![y t]])
        (fun t => Matrix.of ![![u t]])
        (fun t => Matrix.of ![![v t]]) := by
  constructor
  · intro hg
    refine ⟨fun t => isSymm_fin1 (x t),
      fun t => (posDef_fin1_iff (y t)).mpr (hg.pos t),
      fun t => hasDerivAt_fin1_iff.mpr (hg.dx t),
      fun t => hasDerivAt_fin1_iff.mpr (hg.dy t),
      fun t => ?_, fun t => ?_⟩
    · rw [fin1_accel_u (hg.pos t).ne']
      exact hasDerivAt_fin1_iff.mpr (hg.du t)
    · rw [fin1_accel_v (hg.pos t).ne']
      exact hasDerivAt_fin1_iff.mpr (hg.dv t)
  · intro hg
    have hpos : ∀ t, 0 < y t := fun t => (posDef_fin1_iff (y t)).mp (hg.posDef_Y t)
    refine ⟨hpos,
      fun t => hasDerivAt_fin1_iff.mp (hg.dx t),
      fun t => hasDerivAt_fin1_iff.mp (hg.dy t),
      fun t => ?_, fun t => ?_⟩
    · have hdu := hg.du t
      rw [fin1_accel_u (hpos t).ne'] at hdu
      exact hasDerivAt_fin1_iff.mp hdu
    · have hdw := hg.dw t
      rw [fin1_accel_v (hpos t).ne'] at hdw
      exact hasDerivAt_fin1_iff.mp hdw

end GenusOneSpecialization

end TauTrack.SiegelNoether.NoetherSiegelCalculus
