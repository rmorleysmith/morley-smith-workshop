module

public import TauTrack.SiegelNoether.NoetherGenusTwo
public import TauTrack.Siegel.Equivariance
public import TauTrack.Siegel.BlockRestriction
public import TauTrack.Braiding.SiegelMetaplecticTower
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.Matrix.Block
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.Algebra.Module.ZLattice.Integral
import all TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
import all TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import all TauCeti.Data.Matrix.Block
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.HeckeRing.Basic
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import all TauTrack.Braiding.LatticeTheta
import all TauTrack.Braiding.Parity
import all TauTrack.Braiding.SiegelMetaplecticTower
import all TauTrack.S54.Gauss32
import all TauTrack.Siegel.Basic
import all TauTrack.Siegel.ComplexStructure
import all TauTrack.Siegel.Equivariance
import all TauTrack.Siegel.Form
import all TauTrack.Siegel.SiegelPhiTower
import all TauTrack.Siegel.Theta
import all TauTrack.SiegelNoether.NoetherGenusTwo
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.Surjective
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# All-Genera Noether Transverse Charges, Block-Splitting Walls, and Siegel Theta Factorization

This file lifts the genus-2 June diagonal parity and transverse-charge theory of
`TauTrack/S73/NoetherGenusTwo.lean` (and `TauTrack/Siegel/ParityGenusTwo.lean`) to **all genera**
`ℍ_n = Sp(2n, ℝ) / U(n)`.

## Main results

1. **Universal Symplectic Involution Orbifold Walls & Pythagorean Casimir Splitting** (§1):
   * `transverseChargeOf`, `parallelProj`, `transverseProj`: canonical `±1`-eigenspace
     decomposition `μ = μ_∥ + μ_⊥` in `sp(2n, ℝ)` under any matrix involution `H² = 1`
     (`parallelProj_mem_sp`, `transverseProj_mem_sp`).
   * `trace_parallelProj_mul_transverseProj`, `trace_sq_eq_parallel_add_transverse`: trace
     orthogonality `tr(μ_∥ μ_⊥) = 0` and Pythagorean quadratic Casimir splitting
     `tr(μ²) = tr(μ_∥²) + tr(μ_⊥²)`.
   * `wallConj`, `periodAction_eq_wallConj`, `act_eq_self_iff_commute_wallConj`,
     `stays_on_orbifoldWall_iff`: for every symplectic involution `M ∈ Sp(2n, ℝ)` with `M² = 1`,
     a geodesic starting on the fixed wall `{Z ∈ ℍ_n | M · Z = Z}` remains on it for all time
     if and only if its transverse Noether charge `transverseChargeOf (wallConj M) μ₀` vanishes.

2. **All-Genera Reducible Product Humbert Walls `ℍ_a × ℍ_b ↪ ℍ_{a ⊕ b}`** (§2):
   * `epsBlock`, `PBlock`, `PBlockInt`: the integral symplectic block-parity involution
     cutting out the reducible product locus `Z₁₂ = 0` (`act_PBlock_eq_self_iff`,
     `isSiegel_toBlocks_of_offDiag_zero`).
   * `stays_on_blockDiagonal_iff`, `stays_on_blockDiagonal_re_im_iff`: all-genera generalization
     of `NoetherGenusTwo.stays_on_diagonal_iff` to arbitrary finite index splits `a ⊕ b`.
   * `sympDirectSum`, `isCSGeodesic_sympDirectSum`, `casimir_sympDirectSum_additive`: decoupled
     direct-sum geodesics have zero transverse charge and additive Casimirs `tr(μ^k)` for all `k`.
   * `rotBlock`, `isCSGeodesic_rotatedBlock`, `rotatedBlock_leaves`,
     `transverseChargeOf_rotatedBlock_ne_zero`: explicit `2D`-plane `SO(2)` cross-block escape
     witnesses for any `i₀ : a`, `j₀ : b` and distinct rates `r₁ ≠ r₂`.

3. **Symmetric Swap Humbert Walls (`H₄` Generalization on `ℍ_{a ⊕ a}`)** (§3):
   * `sigmaSwap`, `PSwap`, `PSwapInt`: the block-swap symplectic involution fixing
     `Z₁₁ = Z₂₂ ∧ Z₁₂ = Z₂₁` (`act_PSwap_eq_self_iff`), specializing at `a = Fin 1` to the
     classical Humbert surface `H₄` (`Z₁₁ = Z₂₂`, `act_PSwap_fin_one_eq_self_iff`).
   * `stays_on_swapHumbertWall_iff`, `stays_on_equiDiagonal_iff`: totally geodesic criterion for
     the swap wall and for the equi-diagonal intersection `{diag(Z₁, Z₁)}`.

4. **Bridge to S87's All-Genera Vector-Valued Siegel–Metaplectic `Φ`-Tower** (§4):
   * `siegelThetaVec_factors_along_geodesic`, `siegelTheta_factors_along_geodesic`: along any
     geodesic starting on `ℍ_a × ℍ_b` with vanishing `PBlock a b` transverse charge, the
     vector-valued Siegel theta series `siegelThetaVec` (across all lattice ranks, odd or even,
     and all discriminant cosets) factors for all time `t ∈ ℝ`.
   * `stays_on_towerStep_iff`, `siegelThetaTower_factors_along_geodesic`: step-by-step Noether
     charge criterion on `Siegel.tower (g + 1) = Siegel.tower g ⊕ Fin 1`.
-/

@[expose] public section

open Matrix NormedSpace

namespace TauTrack.SiegelNoether.NoetherBlockSplitting

set_option linter.unusedSectionVars false

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## 1. Universal Symplectic Involution Orbifold Walls & Pythagorean Casimir Splitting -/

section InvolutionProjections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The transverse Noether charge `μ - H μ H` across the fixed wall of an involution `H`. -/
def transverseChargeOf (H μ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  μ - H * μ * H

/-- The parallel (`+1`-eigenspace) projection `½ (μ + H μ H)` under conjugation by `H`. -/
noncomputable def parallelProj (H μ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (μ + H * μ * H)

/-- The transverse (`-1`-eigenspace) projection `½ (μ - H μ H)` under conjugation by `H`. -/
noncomputable def transverseProj (H μ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (μ - H * μ * H)

/-- Decomposition of any matrix `μ` into parallel and transverse parts with respect to `H`. -/
theorem parallelProj_add_transverseProj (H μ : Matrix ι ι ℝ) :
    parallelProj H μ + transverseProj H μ = μ := by
  rw [parallelProj, transverseProj, smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
  norm_num

/-- For an involution `H² = 1`, `H` commutes with the parallel projection `parallelProj H μ`. -/
theorem commute_parallelProj {H : Matrix ι ι ℝ} (hH : H * H = 1) (μ : Matrix ι ι ℝ) :
    Commute H (parallelProj H μ) := by
  show H * parallelProj H μ = parallelProj H μ * H
  rw [parallelProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  have h1 : H * (H * μ * H) = μ * H := by
    calc H * (H * μ * H) = (H * H) * μ * H := by simp only [Matrix.mul_assoc]
      _ = μ * H := by rw [hH, Matrix.one_mul]
  have h2 : H * μ * H * H = H * μ := by
    rw [Matrix.mul_assoc (H * μ) H H, hH, Matrix.mul_one]
  rw [h1, h2, add_comm]

/-- Conjugating `parallelProj H μ` by `H` fixes it when `H² = 1`. -/
theorem conj_parallelProj {H : Matrix ι ι ℝ} (hH : H * H = 1) (μ : Matrix ι ι ℝ) :
    H * parallelProj H μ * H = parallelProj H μ := by
  rw [(commute_parallelProj hH μ).eq, Matrix.mul_assoc, hH, Matrix.mul_one]

/-- For an involution `H² = 1`, `H` anticommutes with `transverseProj H μ`. -/
theorem anticomm_transverseProj {H : Matrix ι ι ℝ} (hH : H * H = 1) (μ : Matrix ι ι ℝ) :
    H * transverseProj H μ = -(transverseProj H μ * H) := by
  rw [transverseProj, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, Matrix.mul_sub,
    Matrix.sub_mul, neg_sub]
  have h1 : H * (H * μ * H) = μ * H := by
    calc H * (H * μ * H) = (H * H) * μ * H := by simp only [Matrix.mul_assoc]
      _ = μ * H := by rw [hH, Matrix.one_mul]
  have h2 : H * μ * H * H = H * μ := by
    rw [Matrix.mul_assoc (H * μ) H H, hH, Matrix.mul_one]
  rw [h1, h2]

/-- Conjugating `transverseProj H μ` by `H` negates it when `H² = 1`. -/
theorem conj_transverseProj {H : Matrix ι ι ℝ} (hH : H * H = 1) (μ : Matrix ι ι ℝ) :
    H * transverseProj H μ * H = -transverseProj H μ := by
  rw [anticomm_transverseProj hH μ, Matrix.neg_mul, Matrix.mul_assoc, hH, Matrix.mul_one]

/-- `transverseChargeOf H μ` is twice the transverse projection `transverseProj H μ`. -/
theorem transverseChargeOf_eq_two_smul (H μ : Matrix ι ι ℝ) :
    transverseChargeOf H μ = (2 : ℝ) • transverseProj H μ := by
  rw [transverseChargeOf, transverseProj, smul_smul]
  norm_num

/-- The transverse charge vanishes if and only if `H` commutes with `μ`. -/
theorem transverseChargeOf_eq_zero_iff {H : Matrix ι ι ℝ} (hH : H * H = 1) (μ : Matrix ι ι ℝ) :
    transverseChargeOf H μ = 0 ↔ Commute H μ := by
  rw [transverseChargeOf, sub_eq_zero]
  constructor
  · intro h
    show H * μ = μ * H
    conv_rhs => rw [h]
    rw [Matrix.mul_assoc (H * μ) H H, hH, Matrix.mul_one]
  · intro h
    rw [h.eq, Matrix.mul_assoc, hH, Matrix.mul_one]

/-- The transverse projection vanishes if and only if `H` commutes with `μ`. -/
theorem transverseProj_eq_zero_iff {H : Matrix ι ι ℝ} (hH : H * H = 1) (μ : Matrix ι ι ℝ) :
    transverseProj H μ = 0 ↔ Commute H μ := by
  rw [← transverseChargeOf_eq_zero_iff hH, transverseChargeOf_eq_two_smul,
    smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Trace orthogonality**: `tr(μ_∥ μ_⊥) = 0` under any involution `H² = 1`. -/
theorem trace_parallelProj_mul_transverseProj {H : Matrix ι ι ℝ} (hH : H * H = 1)
    (μ : Matrix ι ι ℝ) :
    (parallelProj H μ * transverseProj H μ).trace = 0 := by
  set P := parallelProj H μ
  set Q := transverseProj H μ
  have hconj : H * (P * Q) * H = -(P * Q) := by
    calc H * (P * Q) * H
        = (H * P * H) * (H * Q * H) := by
          calc H * (P * Q) * H = H * P * 1 * Q * H := by
                simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = (H * P * H) * (H * Q * H) := by
                rw [← hH]; simp only [Matrix.mul_assoc]
      _ = -(P * Q) := by
          rw [conj_parallelProj hH μ, conj_transverseProj hH μ, Matrix.mul_neg]
  have htr : (H * (P * Q) * H).trace = (P * Q).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hH, Matrix.one_mul]
  rw [hconj, trace_neg] at htr
  linarith

/-- Reversed trace orthogonality: `tr(μ_⊥ μ_∥) = 0`. -/
theorem trace_transverseProj_mul_parallelProj {H : Matrix ι ι ℝ} (hH : H * H = 1)
    (μ : Matrix ι ι ℝ) :
    (transverseProj H μ * parallelProj H μ).trace = 0 := by
  rw [trace_mul_comm, trace_parallelProj_mul_transverseProj hH]

/-- **Pythagorean Casimir decomposition**: `tr(μ²) = tr(μ_∥²) + tr(μ_⊥²)`. -/
theorem trace_sq_eq_parallel_add_transverse {H : Matrix ι ι ℝ} (hH : H * H = 1)
    (μ : Matrix ι ι ℝ) :
    (μ ^ 2).trace = (parallelProj H μ ^ 2).trace + (transverseProj H μ ^ 2).trace := by
  set P := parallelProj H μ
  set Q := transverseProj H μ
  have hsum : μ = P + Q := (parallelProj_add_transverseProj H μ).symm
  have hsq : μ ^ 2 = P ^ 2 + P * Q + Q * P + Q ^ 2 := by
    rw [hsum, sq, sq, sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [hsq, trace_add, trace_add, trace_add,
    trace_parallelProj_mul_transverseProj hH, trace_transverseProj_mul_parallelProj hH]
  ring

end InvolutionProjections

section SymplecticOrbifoldWalls

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation by a symplectic involution preserves the symplectic Lie algebra `sp(2n, ℝ)`. -/
theorem conj_mem_sp {H : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hH : H ∈ symplecticGroup n ℝ)
    (hH2 : H * H = 1) {μ : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hμ : μ ∈ LieAlgebra.Symplectic.sp n ℝ) :
    H * μ * H ∈ LieAlgebra.Symplectic.sp n ℝ := by
  have hHJ : Hᵀ * Matrix.J n ℝ = Matrix.J n ℝ * H := by
    calc Hᵀ * Matrix.J n ℝ
        = Hᵀ * Matrix.J n ℝ * (H * H) := by rw [hH2, Matrix.mul_one]
      _ = (Hᵀ * Matrix.J n ℝ * H) * H := by simp only [Matrix.mul_assoc]
      _ = Matrix.J n ℝ * H := by rw [SymplecticGroup.mem_iff'.mp hH]
  rw [Siegel.mem_sp_iff] at hμ ⊢
  rw [transpose_mul, transpose_mul]
  calc Hᵀ * (μᵀ * Hᵀ) * Matrix.J n ℝ
      = Hᵀ * (μᵀ * (Hᵀ * Matrix.J n ℝ)) := by simp only [Matrix.mul_assoc]
    _ = Hᵀ * ((μᵀ * Matrix.J n ℝ) * H) := by rw [hHJ, Matrix.mul_assoc]
    _ = -((Hᵀ * Matrix.J n ℝ) * μ * H) := by
        rw [hμ]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(Matrix.J n ℝ * (H * μ * H)) := by
        rw [hHJ]; simp only [Matrix.mul_assoc]

/-- The parallel projection `parallelProj H μ` lies in `sp(2n, ℝ)`. -/
theorem parallelProj_mem_sp {H : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hH : H ∈ symplecticGroup n ℝ)
    (hH2 : H * H = 1) {μ : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hμ : μ ∈ LieAlgebra.Symplectic.sp n ℝ) :
    parallelProj H μ ∈ LieAlgebra.Symplectic.sp n ℝ :=
  Submodule.smul_mem _ (1 / 2 : ℝ) (add_mem hμ (conj_mem_sp hH hH2 hμ))

/-- The transverse projection `transverseProj H μ` lies in `sp(2n, ℝ)`. -/
theorem transverseProj_mem_sp {H : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hH : H ∈ symplecticGroup n ℝ)
    (hH2 : H * H = 1) {μ : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hμ : μ ∈ LieAlgebra.Symplectic.sp n ℝ) :
    transverseProj H μ ∈ LieAlgebra.Symplectic.sp n ℝ :=
  Submodule.smul_mem _ (1 / 2 : ℝ) (sub_mem hμ (conj_mem_sp hH hH2 hμ))

/-- The transverse charge `transverseChargeOf H μ` lies in `sp(2n, ℝ)`. -/
theorem transverseChargeOf_mem_sp {H : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hH : H ∈ symplecticGroup n ℝ)
    (hH2 : H * H = 1) {μ : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hμ : μ ∈ LieAlgebra.Symplectic.sp n ℝ) :
    transverseChargeOf H μ ∈ LieAlgebra.Symplectic.sp n ℝ :=
  sub_mem hμ (conj_mem_sp hH hH2 hμ)

/-- The sign-conjugated matrix `ε M ε` (`ε = diag(1, -1)`), through which `M ∈ Sp(2n, ℝ)` acts
on complex structures `J_Z` via `Siegel.complexStructureOf_act`. -/
def wallConj (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Siegel.signMatrix n * M * Siegel.signMatrix n

/-- If `M² = 1`, then `(wallConj M)² = 1`. -/
theorem wallConj_mul_self {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM2 : M * M = 1) :
    wallConj M * wallConj M = 1 := by
  calc wallConj M * wallConj M
      = Siegel.signMatrix n * (M * (Siegel.signMatrix n * Siegel.signMatrix n) * M) *
          Siegel.signMatrix n := by
        simp only [wallConj, Matrix.mul_assoc]
    _ = 1 := by
        rw [Siegel.signMatrix_mul_self, Matrix.mul_one, hM2, Matrix.mul_one,
          Siegel.signMatrix_mul_self]

/-- For a symplectic involution `M ∈ Sp(2n, ℝ)` with `M² = 1`, `periodAction M = wallConj M`. -/
theorem periodAction_eq_wallConj {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) (hM2 : M * M = 1) :
    Siegel.periodAction M = wallConj M := by
  calc Siegel.periodAction M
      = Siegel.periodAction M * (wallConj M * wallConj M) := by
        rw [wallConj_mul_self hM2, Matrix.mul_one]
    _ = (Siegel.periodAction M * wallConj M) * wallConj M := by
        rw [Matrix.mul_assoc]
    _ = wallConj M := by
        rw [wallConj, Siegel.periodAction_mul_signConj hM, Matrix.one_mul]

/-- For a symplectic involution `M ∈ Sp(2n, ℝ)` with `M² = 1`, `wallConj M ∈ Sp(2n, ℝ)`. -/
theorem wallConj_mem_symplecticGroup {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) (hM2 : M * M = 1) :
    wallConj M ∈ symplecticGroup n ℝ := by
  rw [← periodAction_eq_wallConj hM hM2]
  exact Siegel.periodAction_mem_symplecticGroup hM

/-- `Z ↦ complexStructureOf Z` is injective on the Siegel upper half-space `ℍ_n`. -/
theorem complexStructureOf_injective {Z Z' : Matrix n n ℂ}
    (hZ : Siegel.IsSiegel Z) (hZ' : Siegel.IsSiegel Z')
    (h : Siegel.complexStructureOf Z = Siegel.complexStructureOf Z') :
    Z = Z' := by
  have hY : IsUnit (Z.map Complex.im).det := hZ.2.det_pos.ne'.isUnit
  have hY' : IsUnit (Z'.map Complex.im).det := hZ'.2.det_pos.ne'.isUnit
  obtain ⟨hre, him⟩ := NoetherGenusTwo.complexStructure_injective hY hY' h
  rw [← Siegel.cx_re_add_im Z, ← Siegel.cx_re_add_im Z', hre, him]

/-- **Orbifold fixed-locus criterion**: a symplectic involution `M` fixes `Z ∈ ℍ_n` if and only if
`wallConj M` commutes with the complex structure `J_Z`. -/
theorem act_eq_self_iff_commute_wallConj {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) (hM2 : M * M = 1)
    {Z : Matrix n n ℂ} (hZ : Siegel.IsSiegel Z) :
    Siegel.act M Z = Z ↔ Commute (wallConj M) (Siegel.complexStructureOf Z) := by
  have hact : Siegel.complexStructureOf (Siegel.act M Z) =
      wallConj M * Siegel.complexStructureOf Z * wallConj M := by
    rw [Siegel.complexStructureOf_act hM hZ, periodAction_eq_wallConj hM hM2, wallConj]
  constructor
  · intro h
    rw [h] at hact
    show wallConj M * Siegel.complexStructureOf Z = Siegel.complexStructureOf Z * wallConj M
    calc wallConj M * Siegel.complexStructureOf Z
        = (wallConj M * Siegel.complexStructureOf Z * wallConj M) * wallConj M := by
          rw [Matrix.mul_assoc _ (wallConj M) (wallConj M), wallConj_mul_self hM2, Matrix.mul_one]
      _ = Siegel.complexStructureOf Z * wallConj M := by
          rw [← hact]
  · intro hcomm
    apply complexStructureOf_injective (Siegel.isSiegel_act hM hZ) hZ
    rw [hact, hcomm.eq, Matrix.mul_assoc, wallConj_mul_self hM2, Matrix.mul_one]

/-- **Universal Totally Geodesic Orbifold Wall Criterion**: for any symplectic involution
`M ∈ Sp(2n, ℝ)` (`M² = 1`), a geodesic in `ℍ_n` starting on the fixed wall `M · Z(0) = Z(0)`
remains on the wall for all `t ∈ ℝ` if and only if its initial transverse Noether charge
`transverseChargeOf (wallConj M) μ₀` vanishes. -/
theorem stays_on_orbifoldWall_iff {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) (hM2 : M * M = 1)
    {Z : ℝ → Matrix n n ℂ} {V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    (h0 : Siegel.act M (Z 0) = Z 0) :
    (∀ t, Siegel.act M (Z t) = Z t) ↔
      transverseChargeOf (wallConj M)
        (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0 := by
  rw [transverseChargeOf_eq_zero_iff (wallConj_mul_self hM2),
    ← hg.commute_forall_iff ((act_eq_self_iff_commute_wallConj hM hM2 (hZ 0)).mp h0)]
  exact forall_congr' fun t ↦ act_eq_self_iff_commute_wallConj hM hM2 (hZ t)

end SymplecticOrbifoldWalls

/-! ## 2. All-Genera Reducible Product Humbert Walls `ℍ_a × ℍ_b ↪ ℍ_{a ⊕ b}` -/

section BlockDiagonalWalls

/-- The block sign-flip `diag(1_a, -1_b)` on `ℝ^a ⊕ ℝ^b`. -/
def epsBlock (a b : Type*) [DecidableEq a] [DecidableEq b] : Matrix (a ⊕ b) (a ⊕ b) ℝ :=
  fromBlocks 1 0 0 (-1)

/-- The symplectic block-parity involution `diag(epsBlock a b, epsBlock a b)` cutting out the
reducible product locus `ℍ_a × ℍ_b ↪ ℍ_{a ⊕ b}`. -/
def PBlock (a b : Type*) [DecidableEq a] [DecidableEq b] :
    Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ :=
  fromBlocks (epsBlock a b) 0 0 (epsBlock a b)

/-- Integral block sign-flip `diag(1_a, -1_b)` over `ℤ`. -/
def epsBlockInt (a b : Type*) [DecidableEq a] [DecidableEq b] : Matrix (a ⊕ b) (a ⊕ b) ℤ :=
  fromBlocks 1 0 0 (-1)

/-- The integral lift of `PBlock a b` in `Sp(2(a + b), ℤ)`. -/
def PBlockInt (a b : Type*) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    symplecticGroup (a ⊕ b) ℤ :=
  ⟨fromBlocks (epsBlockInt a b) 0 0 (epsBlockInt a b), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    have hs : (epsBlockInt a b)ᵀ = epsBlockInt a b := by
      simp [epsBlockInt, fromBlocks_transpose]
    have h2 : epsBlockInt a b * epsBlockInt a b = 1 := by
      simp [epsBlockInt, fromBlocks_multiply, fromBlocks_one]
    simp [hs, h2]⟩

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- `PBlockInt a b` casts to `PBlock a b` in `Sp(2(a + b), ℝ)`. -/
theorem ofInt_PBlockInt : (Siegel.ofInt (PBlockInt a b)).1 = PBlock a b := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [Siegel.ofInt, PBlockInt, epsBlockInt, PBlock, epsBlock, Matrix.one_apply, apply_ite]

theorem epsBlock_mul_self : epsBlock a b * epsBlock a b = 1 := by
  simp [epsBlock, fromBlocks_multiply, fromBlocks_one]

theorem epsBlock_transpose : (epsBlock a b)ᵀ = epsBlock a b := by
  simp [epsBlock, fromBlocks_transpose]

theorem epsBlock_inv : (epsBlock a b)⁻¹ = epsBlock a b :=
  Matrix.inv_eq_right_inv epsBlock_mul_self

theorem isUnit_det_epsBlock : IsUnit (epsBlock a b).det :=
  isUnit_det_of_right_inverse epsBlock_mul_self

theorem PBlock_mul_self : PBlock a b * PBlock a b = 1 := by
  rw [PBlock, fromBlocks_multiply, epsBlock_mul_self]
  simp [fromBlocks_one]

theorem PBlock_mem_symplecticGroup : PBlock a b ∈ symplecticGroup (a ⊕ b) ℝ := by
  rw [PBlock, SymplecticGroup.fromBlocks_mem_iff]
  simp [epsBlock_transpose, epsBlock_mul_self]

theorem wallConj_PBlock : wallConj (PBlock a b) = PBlock a b := by
  simp [wallConj, Siegel.signMatrix, PBlock, fromBlocks_multiply]

private theorem neg_eq_self_iff_eq_zero {m n : Type*} (A : Matrix m n ℝ) : -A = A ↔ A = 0 := by
  constructor
  · intro h
    have h2 : (2 : ℝ) • A = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel A
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · rintro rfl
    exact neg_zero

/-- Conjugating `X` by `epsBlock a b` fixes `X` iff both off-diagonal blocks vanish. -/
theorem epsBlock_conj_eq_self_iff (X : Matrix (a ⊕ b) (a ⊕ b) ℝ) :
    epsBlock a b * X * epsBlock a b = X ↔ X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  simp only [epsBlock, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [fromBlocks_inj]
  simp only [true_and, and_true, neg_eq_self_iff_eq_zero]

/-- For symmetric `X`, conjugation by `epsBlock a b` fixes `X` iff `X.toBlocks₁₂ = 0`. -/
theorem epsBlock_conj_eq_self_iff_of_isSymm {X : Matrix (a ⊕ b) (a ⊕ b) ℝ} (hX : X.IsSymm) :
    epsBlock a b * X * epsBlock a b = X ↔ X.toBlocks₁₂ = 0 := by
  rw [epsBlock_conj_eq_self_iff]
  refine ⟨fun h ↦ h.1, fun h12 ↦ ⟨h12, ?_⟩⟩
  have h21 : X.toBlocks₂₁ = X.toBlocks₁₂ᵀ := by
    ext i j
    change X (Sum.inr i) (Sum.inl j) = X (Sum.inl j) (Sum.inr i)
    exact (hX.apply (Sum.inr i) (Sum.inl j)).symm
  rw [h21, h12, transpose_zero]

theorem PBlock_conj_complexStructure (X Y : Matrix (a ⊕ b) (a ⊕ b) ℝ) :
    PBlock a b * Siegel.complexStructure X Y * PBlock a b =
      Siegel.complexStructure (epsBlock a b * X * epsBlock a b)
        (epsBlock a b * Y * epsBlock a b) := by
  have h := NoetherGenusTwo.conj_complexStructure (epsBlock a b) X Y isUnit_det_epsBlock
  rw [epsBlock_inv, epsBlock_transpose] at h
  exact h

/-- `PBlock a b` commutes with `complexStructure X Y` iff `X` and `Y` are block-diagonal. -/
theorem commute_PBlock_complexStructure_iff {X Y : Matrix (a ⊕ b) (a ⊕ b) ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (hYu : IsUnit Y.det) :
    Commute (PBlock a b) (Siegel.complexStructure X Y) ↔
      X.toBlocks₁₂ = 0 ∧ Y.toBlocks₁₂ = 0 := by
  have hdet : IsUnit (epsBlock a b * Y * epsBlock a b).det := by
    rw [det_mul, det_mul]
    exact (isUnit_det_epsBlock.mul hYu).mul isUnit_det_epsBlock
  rw [← epsBlock_conj_eq_self_iff_of_isSymm hX, ← epsBlock_conj_eq_self_iff_of_isSymm hY]
  constructor
  · intro h
    have h1 : PBlock a b * Siegel.complexStructure X Y * PBlock a b =
        Siegel.complexStructure X Y := by
      rw [h.eq, Matrix.mul_assoc, PBlock_mul_self, Matrix.mul_one]
    rw [PBlock_conj_complexStructure] at h1
    exact NoetherGenusTwo.complexStructure_injective hdet hYu h1
  · rintro ⟨h1, h2⟩
    have h3 : PBlock a b * Siegel.complexStructure X Y * PBlock a b =
        Siegel.complexStructure X Y := by
      rw [PBlock_conj_complexStructure, h1, h2]
    show PBlock a b * Siegel.complexStructure X Y = Siegel.complexStructure X Y * PBlock a b
    calc PBlock a b * Siegel.complexStructure X Y
        = PBlock a b * Siegel.complexStructure X Y * PBlock a b * PBlock a b := by
          rw [Matrix.mul_assoc _ (PBlock a b) (PBlock a b), PBlock_mul_self, Matrix.mul_one]
      _ = Siegel.complexStructure X Y * PBlock a b := by rw [h3]

private theorem isSymm_map_re {n : Type*} {Z : Matrix n n ℂ} (hZ : Z.IsSymm) :
    (Z.map Complex.re).IsSymm := by
  ext i j
  simpa using congrArg Complex.re (hZ.apply i j)

private theorem isSymm_map_im {n : Type*} {Z : Matrix n n ℂ} (hZ : Z.IsSymm) :
    (Z.map Complex.im).IsSymm := by
  ext i j
  simpa using congrArg Complex.im (hZ.apply i j)

/-- **Block-diagonal fixed locus**: `PBlock a b` fixes `Z ∈ ℍ_{a ⊕ b}` iff `Z.toBlocks₁₂ = 0`. -/
theorem act_PBlock_eq_self_iff {Z : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hZ : Siegel.IsSiegel Z) :
    Siegel.act (PBlock a b) Z = Z ↔ Z.toBlocks₁₂ = 0 := by
  rw [act_eq_self_iff_commute_wallConj PBlock_mem_symplecticGroup PBlock_mul_self hZ,
    wallConj_PBlock, Siegel.complexStructureOf,
    commute_PBlock_complexStructure_iff (isSymm_map_re hZ.1) (isSymm_map_im hZ.1)
      hZ.2.det_pos.ne'.isUnit]
  constructor
  · rintro ⟨hre, him⟩
    ext i j
    apply Complex.ext
    · simpa using congrFun (congrFun hre i) j
    · simpa using congrFun (congrFun him i) j
  · intro h12
    refine ⟨?_, ?_⟩ <;>
    · ext i j
      have hij : Z (Sum.inl i) (Sum.inr j) = 0 := congrFun (congrFun h12 i) j
      simp [toBlocks₁₂, hij]

/-- A symmetric matrix with `Z.toBlocks₁₂ = 0` decomposes as `fromBlocks Z₁₁ 0 0 Z₂₂`. -/
theorem eq_fromBlocks_of_toBlocks₁₂_eq_zero {R : Type*} [Zero R]
    {Z : Matrix (a ⊕ b) (a ⊕ b) R} (hZ : Z.IsSymm) (h12 : Z.toBlocks₁₂ = 0) :
    Z = fromBlocks Z.toBlocks₁₁ 0 0 Z.toBlocks₂₂ := by
  have h21 : Z.toBlocks₂₁ = 0 := by
    ext i j
    have hij : Z (Sum.inr i) (Sum.inl j) = Z (Sum.inl j) (Sum.inr i) :=
      hZ.apply (Sum.inl j) (Sum.inr i)
    change Z (Sum.inr i) (Sum.inl j) = 0
    rw [hij]
    exact congrFun (congrFun h12 j) i
  conv_lhs => rw [← fromBlocks_toBlocks Z]
  rw [h12, h21]

/-- The top-left `a × a` principal block of `Z ∈ ℍ_{a ⊕ b}` lies in `ℍ_a`. -/
theorem isSiegel_toBlocks₁₁ {Z : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hZ : Siegel.IsSiegel Z) :
    Siegel.IsSiegel Z.toBlocks₁₁ := by
  have hsymm : Z.toBlocks₁₁.IsSymm := by
    ext i j
    change Z (Sum.inl j) (Sum.inl i) = Z (Sum.inl i) (Sum.inl j)
    exact hZ.1.apply (Sum.inl i) (Sum.inl j)
  refine ⟨hsymm, ?_⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_map_im hsymm).eq
  · set Y := Z.map Complex.im
    have hne : (Sum.elim x (0 : b → ℝ)) ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact congrFun h0 (Sum.inl i)
    have hpos := hZ.2.dotProduct_mulVec_pos hne
    have hval : star (Sum.elim x (0 : b → ℝ)) ⬝ᵥ (Y *ᵥ Sum.elim x 0) =
        star x ⬝ᵥ (Z.toBlocks₁₁.map Complex.im *ᵥ x) := by
      conv_lhs => rw [← fromBlocks_toBlocks Y]
      rw [star_trivial, star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero, zero_dotProduct]
      rfl
    rwa [hval] at hpos

/-- The bottom-right `b × b` principal block of `Z ∈ ℍ_{a ⊕ b}` lies in `ℍ_b`. -/
theorem isSiegel_toBlocks₂₂ {Z : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hZ : Siegel.IsSiegel Z) :
    Siegel.IsSiegel Z.toBlocks₂₂ := by
  have hsymm : Z.toBlocks₂₂.IsSymm := by
    ext i j
    change Z (Sum.inr j) (Sum.inr i) = Z (Sum.inr i) (Sum.inr j)
    exact hZ.1.apply (Sum.inr i) (Sum.inr j)
  refine ⟨hsymm, ?_⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_map_im hsymm).eq
  · set Y := Z.map Complex.im
    have hne : (Sum.elim (0 : a → ℝ) y) ≠ 0 := by
      intro h0
      apply hy
      ext j
      exact congrFun h0 (Sum.inr j)
    have hpos := hZ.2.dotProduct_mulVec_pos hne
    have hval : star (Sum.elim (0 : a → ℝ) y) ⬝ᵥ (Y *ᵥ Sum.elim 0 y) =
        star y ⬝ᵥ (Z.toBlocks₂₂.map Complex.im *ᵥ y) := by
      conv_lhs => rw [← fromBlocks_toBlocks Y]
      rw [star_trivial, star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add, zero_dotProduct]
      rfl
    rwa [hval] at hpos

/-- Any `Z ∈ ℍ_{a ⊕ b}` with `Z.toBlocks₁₂ = 0` splits as `diag(Z₁₁, Z₂₂) ∈ ℍ_a × ℍ_b`. -/
theorem isSiegel_toBlocks_of_offDiag_zero {Z : Matrix (a ⊕ b) (a ⊕ b) ℂ}
    (hZ : Siegel.IsSiegel Z) (h12 : Z.toBlocks₁₂ = 0) :
    Z = fromBlocks Z.toBlocks₁₁ 0 0 Z.toBlocks₂₂ ∧
      Siegel.IsSiegel Z.toBlocks₁₁ ∧ Siegel.IsSiegel Z.toBlocks₂₂ :=
  ⟨eq_fromBlocks_of_toBlocks₁₂_eq_zero hZ.1 h12, isSiegel_toBlocks₁₁ hZ, isSiegel_toBlocks₂₂ hZ⟩

/-- **All-Genera Block-Diagonal Geodesic Criterion (`ℍ_{a ⊕ b}` form)**: a geodesic starting on
`ℍ_a × ℍ_b` stays block-diagonal for all `t ∈ ℝ` if and only if its initial transverse Noether
charge `transverseChargeOf (PBlock a b) μ₀` vanishes. -/
theorem stays_on_blockDiagonal_iff
    {Z : ℝ → Matrix (a ⊕ b) (a ⊕ b) ℂ}
    {V : ℝ → Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ}
    (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    (h0 : (Z 0).toBlocks₁₂ = 0) :
    (∀ t, (Z t).toBlocks₁₂ = 0) ↔
      transverseChargeOf (PBlock a b)
        (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0 := by
  have hwall := stays_on_orbifoldWall_iff PBlock_mem_symplecticGroup PBlock_mul_self hZ hg
    ((act_PBlock_eq_self_iff (hZ 0)).mpr h0)
  rw [wallConj_PBlock] at hwall
  rw [← hwall]
  exact forall_congr' fun t ↦ (act_PBlock_eq_self_iff (hZ t)).symm

/-- **All-Genera Block-Diagonal Geodesic Criterion (`(X, Y)` real/imaginary form)**: generalizes
`NoetherGenusTwo.stays_on_diagonal_iff` to arbitrary finite index splits `a ⊕ b`. -/
theorem stays_on_blockDiagonal_re_im_iff
    {X Y : ℝ → Matrix (a ⊕ b) (a ⊕ b) ℝ}
    {V : ℝ → Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ}
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructure (X t) (Y t)) V)
    (hX : ∀ t, (X t).IsSymm) (hY : ∀ t, (Y t).IsSymm) (hYu : ∀ t, IsUnit (Y t).det)
    (h0 : (X 0).toBlocks₁₂ = 0 ∧ (Y 0).toBlocks₁₂ = 0) :
    (∀ t, (X t).toBlocks₁₂ = 0 ∧ (Y t).toBlocks₁₂ = 0) ↔
      transverseChargeOf (PBlock a b)
        (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructure (X t) (Y t)) V 0) = 0 := by
  rw [transverseChargeOf_eq_zero_iff PBlock_mul_self,
    ← hg.commute_forall_iff
      ((commute_PBlock_complexStructure_iff (hX 0) (hY 0) (hYu 0)).mpr h0)]
  exact forall_congr' fun t ↦
    (commute_PBlock_complexStructure_iff (hX t) (hY t) (hYu t)).symm

/-! ### Direct-Sum Symplectic Embedding, Decoupled Geodesics & Casimir Additivity -/

/-- Direct-sum embedding of `(a ⊕ a)` and `(b ⊕ b)` phase-space endomorphisms into
`((a ⊕ b) ⊕ (a ⊕ b))`. -/
def sympDirectSum (M₁ : Matrix (a ⊕ a) (a ⊕ a) ℝ) (M₂ : Matrix (b ⊕ b) (b ⊕ b) ℝ) :
    Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ :=
  fromBlocks (fromBlocks M₁.toBlocks₁₁ 0 0 M₂.toBlocks₁₁)
    (fromBlocks M₁.toBlocks₁₂ 0 0 M₂.toBlocks₁₂)
    (fromBlocks M₁.toBlocks₂₁ 0 0 M₂.toBlocks₂₁)
    (fromBlocks M₁.toBlocks₂₂ 0 0 M₂.toBlocks₂₂)

@[simp]
theorem sympDirectSum_zero :
    sympDirectSum (0 : Matrix (a ⊕ a) (a ⊕ a) ℝ) (0 : Matrix (b ⊕ b) (b ⊕ b) ℝ) = 0 := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [sympDirectSum, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

@[simp]
theorem sympDirectSum_one :
    sympDirectSum (1 : Matrix (a ⊕ a) (a ⊕ a) ℝ) (1 : Matrix (b ⊕ b) (b ⊕ b) ℝ) = 1 := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [sympDirectSum, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.one_apply]

theorem sympDirectSum_neg (M₁ : Matrix (a ⊕ a) (a ⊕ a) ℝ) (M₂ : Matrix (b ⊕ b) (b ⊕ b) ℝ) :
    sympDirectSum (-M₁) (-M₂) = -sympDirectSum M₁ M₂ := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [sympDirectSum, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

theorem sympDirectSum_add (M₁ N₁ : Matrix (a ⊕ a) (a ⊕ a) ℝ)
    (M₂ N₂ : Matrix (b ⊕ b) (b ⊕ b) ℝ) :
    sympDirectSum (M₁ + N₁) (M₂ + N₂) = sympDirectSum M₁ M₂ + sympDirectSum N₁ N₂ := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [sympDirectSum, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

theorem sympDirectSum_smul (c : ℝ) (M₁ : Matrix (a ⊕ a) (a ⊕ a) ℝ)
    (M₂ : Matrix (b ⊕ b) (b ⊕ b) ℝ) :
    sympDirectSum (c • M₁) (c • M₂) = c • sympDirectSum M₁ M₂ := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [sympDirectSum, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

theorem sympDirectSum_mul (M₁ N₁ : Matrix (a ⊕ a) (a ⊕ a) ℝ)
    (M₂ N₂ : Matrix (b ⊕ b) (b ⊕ b) ℝ) :
    sympDirectSum (M₁ * N₁) (M₂ * N₂) = sympDirectSum M₁ M₂ * sympDirectSum N₁ N₂ := by
  obtain ⟨a11, a12, a21, a22⟩ := Siegel.toBlocks_mul M₁ N₁
  obtain ⟨b11, b12, b21, b22⟩ := Siegel.toBlocks_mul M₂ N₂
  simp only [sympDirectSum, a11, a12, a21, a22, b11, b12, b21, b22, fromBlocks_multiply,
    fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem sympDirectSum_pow (M₁ : Matrix (a ⊕ a) (a ⊕ a) ℝ) (M₂ : Matrix (b ⊕ b) (b ⊕ b) ℝ)
    (k : ℕ) :
    sympDirectSum M₁ M₂ ^ k = sympDirectSum (M₁ ^ k) (M₂ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, sympDirectSum_mul]

/-- The trace of `sympDirectSum M₁ M₂` is the sum of the traces `M₁.trace + M₂.trace`. -/
theorem trace_sympDirectSum (M₁ : Matrix (a ⊕ a) (a ⊕ a) ℝ) (M₂ : Matrix (b ⊕ b) (b ⊕ b) ℝ) :
    (sympDirectSum M₁ M₂).trace = M₁.trace + M₂.trace := by
  simp only [sympDirectSum, Matrix.trace, Fintype.sum_sum_type, diag_apply, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂, toBlocks₁₁, toBlocks₂₂, of_apply]
  ring

/-- `PBlock a b` commutes with every direct-sum matrix `sympDirectSum M₁ M₂`. -/
theorem commute_PBlock_sympDirectSum (M₁ : Matrix (a ⊕ a) (a ⊕ a) ℝ)
    (M₂ : Matrix (b ⊕ b) (b ⊕ b) ℝ) :
    Commute (PBlock a b) (sympDirectSum M₁ M₂) := by
  show PBlock a b * sympDirectSum M₁ M₂ = sympDirectSum M₁ M₂ * PBlock a b
  simp [PBlock, epsBlock, sympDirectSum, fromBlocks_multiply]

/-- The complex structure of a block-diagonal point `diag(X₁ + i Y₁, X₂ + i Y₂)` is the
direct sum of the block complex structures. -/
theorem complexStructure_fromBlocks_eq_sympDirectSum
    (X₁ Y₁ : Matrix a a ℝ) (X₂ Y₂ : Matrix b b ℝ)
    (hY₁ : IsUnit Y₁.det) (hY₂ : IsUnit Y₂.det) :
    Siegel.complexStructure (fromBlocks X₁ 0 0 X₂) (fromBlocks Y₁ 0 0 Y₂) =
      sympDirectSum (Siegel.complexStructure X₁ Y₁) (Siegel.complexStructure X₂ Y₂) := by
  have hinv : (fromBlocks Y₁ 0 0 Y₂)⁻¹ = fromBlocks Y₁⁻¹ 0 0 Y₂⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [fromBlocks_multiply, mul_nonsing_inv Y₁ hY₁, mul_nonsing_inv Y₂ hY₂]
    simp [fromBlocks_one]
  rw [Siegel.complexStructure, hinv]
  simp only [Siegel.complexStructure, sympDirectSum, sub_eq_add_neg, fromBlocks_multiply,
    fromBlocks_neg, fromBlocks_add, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, neg_zero]

private noncomputable def sympLeftLinear :
    Matrix (a ⊕ a) (a ⊕ a) ℝ →ₗ[ℝ] Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ where
  toFun M₁ := sympDirectSum M₁ 0
  map_add' M₁ N₁ := by simpa using sympDirectSum_add M₁ N₁ (0 : Matrix (b ⊕ b) (b ⊕ b) ℝ) 0
  map_smul' c M₁ := by
    simpa only [smul_zero, RingHom.id_apply] using
      sympDirectSum_smul c M₁ (0 : Matrix (b ⊕ b) (b ⊕ b) ℝ)

private noncomputable def sympRightLinear :
    Matrix (b ⊕ b) (b ⊕ b) ℝ →ₗ[ℝ] Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ where
  toFun M₂ := sympDirectSum 0 M₂
  map_add' M₂ N₂ := by simpa using sympDirectSum_add (0 : Matrix (a ⊕ a) (a ⊕ a) ℝ) 0 M₂ N₂
  map_smul' c M₂ := by
    simpa only [smul_zero, RingHom.id_apply] using
      sympDirectSum_smul c (0 : Matrix (a ⊕ a) (a ⊕ a) ℝ) M₂

private theorem hasDerivAt_sympDirectSum {f₁ : ℝ → Matrix (a ⊕ a) (a ⊕ a) ℝ}
    {f₂ : ℝ → Matrix (b ⊕ b) (b ⊕ b) ℝ} {d₁ : Matrix (a ⊕ a) (a ⊕ a) ℝ}
    {d₂ : Matrix (b ⊕ b) (b ⊕ b) ℝ} {t : ℝ}
    (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ sympDirectSum (f₁ s) (f₂ s)) (sympDirectSum d₁ d₂) t := by
  let L₁ := LinearMap.toContinuousLinearMap (sympLeftLinear (a := a) (b := b))
  let L₂ := LinearMap.toContinuousLinearMap (sympRightLinear (a := a) (b := b))
  have hd₁ : HasDerivAt (fun s ↦ sympDirectSum (f₁ s) 0) (sympDirectSum d₁ 0) t :=
    L₁.hasFDerivAt.comp_hasDerivAt t h₁
  have hd₂ : HasDerivAt (fun s ↦ sympDirectSum 0 (f₂ s)) (sympDirectSum 0 d₂) t :=
    L₂.hasFDerivAt.comp_hasDerivAt t h₂
  have hfun : (fun s ↦ sympDirectSum (f₁ s) (f₂ s)) =
      fun s ↦ sympDirectSum (f₁ s) 0 + sympDirectSum 0 (f₂ s) := by
    funext s
    rw [← sympDirectSum_add, add_zero, zero_add]
  rw [hfun]
  refine (hd₁.add hd₂).congr_deriv ?_
  rw [← sympDirectSum_add, add_zero, zero_add]

/-- **Decoupled direct-sum geodesics**: the direct sum of two complex-structure geodesics is a
complex-structure geodesic on `(a ⊕ b) ⊕ (a ⊕ b)`. -/
theorem isCSGeodesic_sympDirectSum {J₁ V₁ : ℝ → Matrix (a ⊕ a) (a ⊕ a) ℝ}
    {J₂ V₂ : ℝ → Matrix (b ⊕ b) (b ⊕ b) ℝ}
    (h₁ : NoetherGenusTwo.IsCSGeodesic J₁ V₁) (h₂ : NoetherGenusTwo.IsCSGeodesic J₂ V₂) :
    NoetherGenusTwo.IsCSGeodesic (fun t ↦ sympDirectSum (J₁ t) (J₂ t))
      (fun t ↦ sympDirectSum (V₁ t) (V₂ t)) where
  sq t := by
    rw [← sympDirectSum_mul, h₁.sq t, h₂.sq t, sympDirectSum_neg, sympDirectSum_one]
  hasDerivAt_J t := hasDerivAt_sympDirectSum (h₁.hasDerivAt_J t) (h₂.hasDerivAt_J t)
  hasDerivAt_V t := by
    refine (hasDerivAt_sympDirectSum (h₁.hasDerivAt_V t) (h₂.hasDerivAt_V t)).congr_deriv ?_
    rw [sympDirectSum_mul, sympDirectSum_mul]

/-- The Noether charge of a decoupled direct-sum geodesic is the direct sum of the block charges. -/
theorem charge_sympDirectSum (J₁ V₁ : ℝ → Matrix (a ⊕ a) (a ⊕ a) ℝ)
    (J₂ V₂ : ℝ → Matrix (b ⊕ b) (b ⊕ b) ℝ) (t : ℝ) :
    NoetherGenusTwo.charge (fun s ↦ sympDirectSum (J₁ s) (J₂ s))
      (fun s ↦ sympDirectSum (V₁ s) (V₂ s)) t =
      sympDirectSum (NoetherGenusTwo.charge J₁ V₁ t) (NoetherGenusTwo.charge J₂ V₂ t) :=
  (sympDirectSum_mul (J₁ t) (V₁ t) (J₂ t) (V₂ t)).symm

/-- Every decoupled direct-sum geodesic carries **zero** transverse charge across `PBlock a b`. -/
theorem transverseChargeOf_PBlock_sympDirectSum (J₁ V₁ : ℝ → Matrix (a ⊕ a) (a ⊕ a) ℝ)
    (J₂ V₂ : ℝ → Matrix (b ⊕ b) (b ⊕ b) ℝ) (t : ℝ) :
    transverseChargeOf (PBlock a b)
      (NoetherGenusTwo.charge (fun s ↦ sympDirectSum (J₁ s) (J₂ s))
        (fun s ↦ sympDirectSum (V₁ s) (V₂ s)) t) = 0 := by
  rw [charge_sympDirectSum, transverseChargeOf_eq_zero_iff PBlock_mul_self]
  exact commute_PBlock_sympDirectSum _ _

/-- **Casimir additivity**: all Casimir traces `tr(μ^k)` add across decoupled block geodesics. -/
theorem casimir_sympDirectSum_additive (J₁ V₁ : ℝ → Matrix (a ⊕ a) (a ⊕ a) ℝ)
    (J₂ V₂ : ℝ → Matrix (b ⊕ b) (b ⊕ b) ℝ) (t : ℝ) (k : ℕ) :
    (NoetherGenusTwo.charge (fun s ↦ sympDirectSum (J₁ s) (J₂ s))
      (fun s ↦ sympDirectSum (V₁ s) (V₂ s)) t ^ k).trace =
      (NoetherGenusTwo.charge J₁ V₁ t ^ k).trace +
        (NoetherGenusTwo.charge J₂ V₂ t ^ k).trace := by
  rw [charge_sympDirectSum, sympDirectSum_pow, trace_sympDirectSum]

/-! ### Explicit Cross-Block Coupled Escape Witness in Any Non-Empty Split `a ⊕ b` -/

/-- Orthogonal projection onto the 2D coordinate plane spanned by `Sum.inl i₀` and `Sum.inr j₀`. -/
def ePlane (i₀ : a) (j₀ : b) : Matrix (a ⊕ b) (a ⊕ b) ℝ :=
  Matrix.single (Sum.inl i₀) (Sum.inl i₀) 1 + Matrix.single (Sum.inr j₀) (Sum.inr j₀) 1

/-- Skew-symmetric generator `K` (`K² = -ePlane`) on the `(Sum.inl i₀, Sum.inr j₀)` plane. -/
def kPlane (i₀ : a) (j₀ : b) : Matrix (a ⊕ b) (a ⊕ b) ℝ :=
  Matrix.single (Sum.inl i₀) (Sum.inr j₀) (-1) + Matrix.single (Sum.inr j₀) (Sum.inl i₀) 1

/-- Cross-block planar rotation-dilation `1 + K`, acting as `!![1, -1; 1, 1]` on
`(Sum.inl i₀, Sum.inr j₀)` and as `1` on the complementary subspace. -/
def rotBlock (i₀ : a) (j₀ : b) : Matrix (a ⊕ b) (a ⊕ b) ℝ :=
  1 + kPlane i₀ j₀

theorem kPlane_mul_self (i₀ : a) (j₀ : b) :
    kPlane i₀ j₀ * kPlane i₀ j₀ = -ePlane i₀ j₀ := by
  have huv : (Sum.inl i₀ : a ⊕ b) ≠ Sum.inr j₀ := Sum.inl_ne_inr
  have hvu : (Sum.inr j₀ : a ⊕ b) ≠ Sum.inl i₀ := Sum.inr_ne_inl
  rw [kPlane, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ huv, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hvu,
    zero_add, add_zero, ePlane]
  ext i j
  simp [Matrix.single_apply]
  split_ifs <;> ring

theorem kPlane_mul_ePlane (i₀ : a) (j₀ : b) :
    kPlane i₀ j₀ * ePlane i₀ j₀ = kPlane i₀ j₀ := by
  have huv : (Sum.inl i₀ : a ⊕ b) ≠ Sum.inr j₀ := Sum.inl_ne_inr
  have hvu : (Sum.inr j₀ : a ⊕ b) ≠ Sum.inl i₀ := Sum.inr_ne_inl
  rw [kPlane, ePlane, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ hvu, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ huv]
  simp

theorem rotBlock_mul_rightInv (i₀ : a) (j₀ : b) :
    rotBlock i₀ j₀ * (1 - (1 / 2 : ℝ) • ePlane i₀ j₀ - (1 / 2 : ℝ) • kPlane i₀ j₀) = 1 := by
  rw [rotBlock, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_smul, kPlane_mul_ePlane, kPlane_mul_self, smul_neg]
  have hK : kPlane i₀ j₀ = (1 / 2 : ℝ) • kPlane i₀ j₀ + (1 / 2 : ℝ) • kPlane i₀ j₀ := by
    rw [← add_smul]
    norm_num
  nth_rw 2 [hK]
  abel

theorem isUnit_det_rotBlock (i₀ : a) (j₀ : b) : IsUnit (rotBlock i₀ j₀).det :=
  isUnit_det_of_right_inverse (rotBlock_mul_rightInv i₀ j₀)

/-- Symplectic lift `diag(rotBlock i₀ j₀, (rotBlock i₀ j₀)⁻ᵀ) ∈ Sp(2(a + b), ℝ)`. -/
noncomputable def gRotBlock (i₀ : a) (j₀ : b) :
    Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ :=
  fromBlocks (rotBlock i₀ j₀) 0 0 ((rotBlock i₀ j₀)⁻¹)ᵀ

theorem gRotBlock_mul (i₀ : a) (j₀ : b) :
    gRotBlock i₀ j₀ * fromBlocks (rotBlock i₀ j₀)⁻¹ 0 0 (rotBlock i₀ j₀)ᵀ = 1 := by
  rw [gRotBlock, fromBlocks_multiply, ← transpose_mul,
    mul_nonsing_inv (rotBlock i₀ j₀) (isUnit_det_rotBlock i₀ j₀), transpose_one]
  simp [fromBlocks_one]

theorem gRotBlock_inv (i₀ : a) (j₀ : b) :
    (gRotBlock i₀ j₀)⁻¹ = fromBlocks (rotBlock i₀ j₀)⁻¹ 0 0 (rotBlock i₀ j₀)ᵀ :=
  Matrix.inv_eq_right_inv (gRotBlock_mul i₀ j₀)

theorem isUnit_det_gRotBlock (i₀ : a) (j₀ : b) : IsUnit (gRotBlock i₀ j₀).det :=
  isUnit_det_of_right_inverse (gRotBlock_mul i₀ j₀)

/-- Block rate vector assigning `r₁` to `a` and `r₂` to `b`. -/
def rateVec (a b : Type*) (r₁ r₂ : ℝ) : a ⊕ b → ℝ :=
  Sum.elim (fun _ ↦ r₁) (fun _ ↦ r₂)

/-- Cartan flat generator `diag(-r₁·1_a, -r₂·1_b, r₁·1_a, r₂·1_b)` on `(a ⊕ b) ⊕ (a ⊕ b)`. -/
def xiFlatBlock (a b : Type*) [DecidableEq a] [DecidableEq b] (r₁ r₂ : ℝ) :
    Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ :=
  diagonal (Sum.elim (-rateVec a b r₁ r₂) (rateVec a b r₁ r₂))

/-- Block-diagonal imaginary-part Cartan flat `diag(e^{t r₁} 1_a, e^{t r₂} 1_b)`. -/
noncomputable def yFlatBlock (a b : Type*) [DecidableEq a] [DecidableEq b] (r₁ r₂ t : ℝ) :
    Matrix (a ⊕ b) (a ⊕ b) ℝ :=
  fromBlocks (Real.exp (t * r₁) • (1 : Matrix a a ℝ)) 0 0
    (Real.exp (t * r₂) • (1 : Matrix b b ℝ))

theorem yFlatBlock_eq_diagonal (r₁ r₂ t : ℝ) :
    yFlatBlock a b r₁ r₂ t = diagonal fun k ↦ Real.exp (t * rateVec a b r₁ r₂ k) := by
  ext (i | j) (i' | j') <;> simp [yFlatBlock, rateVec, Matrix.one_apply, Matrix.diagonal_apply]

theorem yFlatBlock_mul_invDiag (r₁ r₂ t : ℝ) :
    yFlatBlock a b r₁ r₂ t * (diagonal fun k ↦ Real.exp (-(t * rateVec a b r₁ r₂ k))) = 1 := by
  rw [yFlatBlock_eq_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem yFlatBlock_inv (r₁ r₂ t : ℝ) :
    (yFlatBlock a b r₁ r₂ t)⁻¹ = diagonal fun k ↦ Real.exp (-(t * rateVec a b r₁ r₂ k)) :=
  Matrix.inv_eq_right_inv (yFlatBlock_mul_invDiag r₁ r₂ t)

theorem xiFlatBlock_anticomm (r₁ r₂ : ℝ) :
    xiFlatBlock a b r₁ r₂ * Matrix.J (a ⊕ b) ℝ =
      -(Matrix.J (a ⊕ b) ℝ * xiFlatBlock a b r₁ r₂) := by
  rw [xiFlatBlock, ← fromBlocks_diagonal, Matrix.J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_neg]
  simp [diagonal_neg]

/-- The Cartan block flat `t ↦ J₀ exp(t ξ)` is a geodesic on `(a ⊕ b) ⊕ (a ⊕ b)`. -/
theorem isCSGeodesic_flatBlock (r₁ r₂ : ℝ) :
    NoetherGenusTwo.IsCSGeodesic
      (fun t ↦ Matrix.J (a ⊕ b) ℝ * exp (t • xiFlatBlock a b r₁ r₂))
      (fun t ↦ Matrix.J (a ⊕ b) ℝ * exp (t • xiFlatBlock a b r₁ r₂) * xiFlatBlock a b r₁ r₂) :=
  NoetherGenusTwo.isCSGeodesic_mul_exp (J_squared (a ⊕ b) ℝ) (xiFlatBlock_anticomm r₁ r₂)

/-- The Cartan block flat equals `complexStructure 0 (yFlatBlock a b r₁ r₂ t)`. -/
theorem flatBlock_eq (r₁ r₂ t : ℝ) :
    Matrix.J (a ⊕ b) ℝ * exp (t • xiFlatBlock a b r₁ r₂) =
      Siegel.complexStructure 0 (yFlatBlock a b r₁ r₂ t) := by
  have hv : exp (t • Sum.elim (-rateVec a b r₁ r₂) (rateVec a b r₁ r₂)) =
      Sum.elim (fun k ↦ Real.exp (-(t * rateVec a b r₁ r₂ k)))
        (fun k ↦ Real.exp (t * rateVec a b r₁ r₂ k)) := by
    funext k
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    rcases k with k | k <;> simp
  have he : exp (t • xiFlatBlock a b r₁ r₂) =
      diagonal (exp (t • Sum.elim (-rateVec a b r₁ r₂) (rateVec a b r₁ r₂))) := by
    rw [xiFlatBlock, ← diagonal_smul, Matrix.exp_diagonal]
  rw [he, hv, ← fromBlocks_diagonal, Siegel.complexStructure, yFlatBlock_inv, Matrix.J,
    fromBlocks_multiply, yFlatBlock_eq_diagonal]
  simp

/-- The rotated cross-block geodesic through `(i₀, j₀)` is a complex-structure geodesic. -/
theorem isCSGeodesic_rotatedBlock (i₀ : a) (j₀ : b) (r₁ r₂ : ℝ) :
    NoetherGenusTwo.IsCSGeodesic
      (fun t ↦ gRotBlock i₀ j₀ *
        (Matrix.J (a ⊕ b) ℝ * exp (t • xiFlatBlock a b r₁ r₂)) * (gRotBlock i₀ j₀)⁻¹)
      (fun t ↦ gRotBlock i₀ j₀ *
        (Matrix.J (a ⊕ b) ℝ * exp (t • xiFlatBlock a b r₁ r₂) * xiFlatBlock a b r₁ r₂) *
        (gRotBlock i₀ j₀)⁻¹) :=
  (isCSGeodesic_flatBlock (a := a) (b := b) r₁ r₂).conj (isUnit_det_gRotBlock i₀ j₀)

/-- In Siegel coordinates, the rotated geodesic has `X(t) = 0` and
`Y(t) = rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ`. -/
theorem rotatedBlock_eq (i₀ : a) (j₀ : b) (r₁ r₂ t : ℝ) :
    gRotBlock i₀ j₀ * (Matrix.J (a ⊕ b) ℝ * exp (t • xiFlatBlock a b r₁ r₂)) *
      (gRotBlock i₀ j₀)⁻¹ =
      Siegel.complexStructure 0
        (rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ) := by
  rw [flatBlock_eq, gRotBlock_inv, gRotBlock,
    NoetherGenusTwo.conj_complexStructure (rotBlock i₀ j₀) 0 _ (isUnit_det_rotBlock i₀ j₀)]
  simp

private theorem single_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι) (c : ℝ) (d : ι → ℝ) :
    Matrix.single u v c * diagonal d = Matrix.single u v (c * d v) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [h.2]
  · exact zero_mul _

private theorem diagonal_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (u v : ι) (c : ℝ) :
    diagonal d * Matrix.single u v c = Matrix.single u v (d u * c) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [h.1]
  · exact mul_zero _

private theorem toBlocks₁₂_add_eq (A B : Matrix (a ⊕ b) (a ⊕ b) ℝ) :
    (A + B).toBlocks₁₂ = A.toBlocks₁₂ + B.toBlocks₁₂ := rfl

private theorem toBlocks₁₂_diagonal_eq (d : a ⊕ b → ℝ) :
    (diagonal d).toBlocks₁₂ = 0 := by
  ext i j
  simp [toBlocks₁₂]

private theorem toBlocks₁₂_single_inl_inr (i₀ : a) (j₀ : b) (c : ℝ) :
    (Matrix.single (Sum.inl i₀ : a ⊕ b) (Sum.inr j₀ : a ⊕ b) c).toBlocks₁₂ =
      Matrix.single i₀ j₀ c := by
  ext i j
  simp [toBlocks₁₂, Matrix.single_apply]

private theorem toBlocks₁₂_single_inl_inl (i₀ i₁ : a) (c : ℝ) :
    (Matrix.single (Sum.inl i₀ : a ⊕ b) (Sum.inl i₁ : a ⊕ b) c).toBlocks₁₂ = 0 := by
  ext i j
  simp [toBlocks₁₂]

private theorem toBlocks₁₂_single_inr_inl (j₀ : b) (i₀ : a) (c : ℝ) :
    (Matrix.single (Sum.inr j₀ : a ⊕ b) (Sum.inl i₀ : a ⊕ b) c).toBlocks₁₂ = 0 := by
  ext i j
  simp [toBlocks₁₂]

private theorem toBlocks₁₂_single_inr_inr (j₀ j₁ : b) (c : ℝ) :
    (Matrix.single (Sum.inr j₀ : a ⊕ b) (Sum.inr j₁ : a ⊕ b) c).toBlocks₁₂ = 0 := by
  ext i j
  simp [toBlocks₁₂]

/-- Exact closed form of the off-diagonal block: conjugation by `rotBlock i₀ j₀` concentrates the
entire cross-block coupling at the single `(i₀, j₀)` entry `e^{t r₁} - e^{t r₂}`. -/
theorem rotatedBlock_toBlocks₁₂ (i₀ : a) (j₀ : b) (r₁ r₂ t : ℝ) :
    (rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ).toBlocks₁₂ =
      Matrix.single i₀ j₀ (Real.exp (t * r₁) - Real.exp (t * r₂)) := by
  set u : a ⊕ b := Sum.inl i₀
  set v : a ⊕ b := Sum.inr j₀
  set d : a ⊕ b → ℝ := fun k ↦ Real.exp (t * rateVec a b r₁ r₂ k)
  have huv : u ≠ v := Sum.inl_ne_inr
  have hvu : v ≠ u := Sum.inr_ne_inl
  have hdu : d u = Real.exp (t * r₁) := rfl
  have hdv : d v = Real.exp (t * r₂) := rfl
  have hRT : (rotBlock i₀ j₀)ᵀ = 1 + Matrix.single v u (-1) + Matrix.single u v 1 := by
    simp [rotBlock, kPlane, transpose_add, Matrix.transpose_single, u, v, add_assoc]
  have hL : rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t =
      diagonal d + Matrix.single u v (-d v) + Matrix.single v u (d u) := by
    rw [yFlatBlock_eq_diagonal, rotBlock, kPlane, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
      single_mul_diagonal, single_mul_diagonal]
    simp [u, v, d, add_assoc]
  have hexp : rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ =
      diagonal d + Matrix.single u v (-d v) + Matrix.single v u (d u) +
        (diagonal d * Matrix.single v u (-1) +
          Matrix.single u v (-d v) * Matrix.single v u (-1) +
          Matrix.single v u (d u) * Matrix.single v u (-1)) +
        (diagonal d * Matrix.single u v 1 +
          Matrix.single u v (-d v) * Matrix.single u v 1 +
          Matrix.single v u (d u) * Matrix.single u v 1) := by
    rw [hL, hRT]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, add_assoc]
  rw [diagonal_mul_single, diagonal_mul_single,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ huv, Matrix.single_mul_single_of_ne _ _ _ _ hvu] at hexp
  have h12 := congrArg Matrix.toBlocks₁₂ hexp
  simp only [u, v, toBlocks₁₂_add_eq, toBlocks₁₂_diagonal_eq,
    toBlocks₁₂_single_inl_inr, toBlocks₁₂_single_inl_inl, toBlocks₁₂_single_inr_inl,
    toBlocks₁₂_single_inr_inr, add_zero, zero_add] at h12
  rw [h12, ← Matrix.single_add]
  congr 1
  rw [hdu, hdv]
  ring

/-- At `t = 0`, the rotated cross-block geodesic starts strictly on the product wall
`ℍ_a × ℍ_b` (`toBlocks₁₂ = 0`). -/
theorem rotatedBlock_start (i₀ : a) (j₀ : b) (r₁ r₂ : ℝ) :
    (rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ 0 * (rotBlock i₀ j₀)ᵀ).toBlocks₁₂ = 0 := by
  rw [rotatedBlock_toBlocks₁₂]
  simp

/-- At every time `t`, the `(i₀, j₀)` off-diagonal entry equals `e^{t r₁} - e^{t r₂}`. -/
theorem rotatedBlock_offDiag_entry (i₀ : a) (j₀ : b) (r₁ r₂ t : ℝ) :
    (rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ).toBlocks₁₂ i₀ j₀ =
      Real.exp (t * r₁) - Real.exp (t * r₂) := by
  rw [rotatedBlock_toBlocks₁₂, Matrix.single_apply_same]

/-- **Escape from the product wall**: for `r₁ ≠ r₂` and `t ≠ 0`, the `(i₀, j₀)` cross-block entry
is non-zero, so the geodesic immediately leaves `ℍ_a × ℍ_b`. -/
theorem rotatedBlock_leaves (i₀ : a) (j₀ : b) {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) {t : ℝ} (ht : t ≠ 0) :
    (rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ).toBlocks₁₂ i₀ j₀ ≠ 0 := by
  rw [rotatedBlock_offDiag_entry, sub_ne_zero, Ne, Real.exp_eq_exp]
  intro h
  exact hr (mul_left_cancel₀ ht h)

/-- **Non-vanishing transverse charge**: whenever `r₁ ≠ r₂` and `a, b` are inhabited (`i₀ : a`,
`j₀ : b`), the rotated cross-block geodesic carries non-zero `PBlock a b` transverse charge. -/
theorem transverseChargeOf_rotatedBlock_ne_zero (i₀ : a) (j₀ : b) {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) :
    transverseChargeOf (PBlock a b)
      (NoetherGenusTwo.charge
        (fun t ↦ gRotBlock i₀ j₀ *
          (Matrix.J (a ⊕ b) ℝ * exp (t • xiFlatBlock a b r₁ r₂)) * (gRotBlock i₀ j₀)⁻¹)
        (fun t ↦ gRotBlock i₀ j₀ *
          (Matrix.J (a ⊕ b) ℝ * exp (t • xiFlatBlock a b r₁ r₂) * xiFlatBlock a b r₁ r₂) *
          (gRotBlock i₀ j₀)⁻¹)
        0) ≠ 0 := by
  have hfun :
      (fun t ↦ gRotBlock i₀ j₀ *
        (Matrix.J (a ⊕ b) ℝ * exp (t • xiFlatBlock a b r₁ r₂)) * (gRotBlock i₀ j₀)⁻¹) =
      fun t ↦ Siegel.complexStructure ((fun _ : ℝ ↦ (0 : Matrix (a ⊕ b) (a ⊕ b) ℝ)) t)
        ((fun t ↦ rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ) t) :=
    funext fun t ↦ rotatedBlock_eq i₀ j₀ r₁ r₂ t
  have hg := isCSGeodesic_rotatedBlock i₀ j₀ r₁ r₂
  rw [hfun] at hg ⊢
  have hYs : ∀ t, (rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ).IsSymm :=
    fun t ↦ by
      show (rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ)ᵀ = _
      rw [transpose_mul, transpose_mul, transpose_transpose, yFlatBlock_eq_diagonal,
        diagonal_transpose, Matrix.mul_assoc]
  have hYu : ∀ t, IsUnit (rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ).det :=
    fun t ↦ by
      rw [det_mul, det_mul, det_transpose]
      exact ((isUnit_det_rotBlock i₀ j₀).mul
        (isUnit_det_of_right_inverse (yFlatBlock_mul_invDiag r₁ r₂ t))).mul
        (isUnit_det_rotBlock i₀ j₀)
  intro h0
  have h1 := (stays_on_blockDiagonal_re_im_iff (X := fun _ ↦ 0)
    (Y := fun t ↦ rotBlock i₀ j₀ * yFlatBlock a b r₁ r₂ t * (rotBlock i₀ j₀)ᵀ) hg
    (fun _ ↦ isSymm_zero) hYs hYu ⟨rfl, rotatedBlock_start i₀ j₀ r₁ r₂⟩).mpr h0 1
  exact rotatedBlock_leaves i₀ j₀ hr one_ne_zero (congrFun (congrFun h1.2 i₀) j₀)

end BlockDiagonalWalls

/-! ## 3. Symmetric Swap Humbert Walls (`H₄` Generalization on `ℍ_{a ⊕ a}`) -/

section SwapHumbertWalls

/-- The block-swap involution `(0, 1_a; 1_a, 0)` on `ℝ^a ⊕ ℝ^a`. -/
def sigmaSwap (a : Type*) [DecidableEq a] : Matrix (a ⊕ a) (a ⊕ a) ℝ :=
  fromBlocks 0 1 1 0

/-- The symplectic block-swap involution `diag(sigmaSwap a, sigmaSwap a)` cutting out the
generalized Humbert swap locus `{Z ∈ ℍ_{a ⊕ a} | Z₁₁ = Z₂₂ ∧ Z₁₂ = Z₂₁}`. -/
def PSwap (a : Type*) [DecidableEq a] :
    Matrix ((a ⊕ a) ⊕ (a ⊕ a)) ((a ⊕ a) ⊕ (a ⊕ a)) ℝ :=
  fromBlocks (sigmaSwap a) 0 0 (sigmaSwap a)

/-- Integral block-swap `(0, 1_a; 1_a, 0)` over `ℤ`. -/
def sigmaSwapInt (a : Type*) [DecidableEq a] : Matrix (a ⊕ a) (a ⊕ a) ℤ :=
  fromBlocks 0 1 1 0

/-- The integral lift of `PSwap a` in `Sp(4a, ℤ)`. -/
def PSwapInt (a : Type*) [Fintype a] [DecidableEq a] : symplecticGroup (a ⊕ a) ℤ :=
  ⟨fromBlocks (sigmaSwapInt a) 0 0 (sigmaSwapInt a), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    have hs : (sigmaSwapInt a)ᵀ = sigmaSwapInt a := by
      simp [sigmaSwapInt, fromBlocks_transpose]
    have h2 : sigmaSwapInt a * sigmaSwapInt a = 1 := by
      simp [sigmaSwapInt, fromBlocks_multiply, fromBlocks_one]
    simp [hs, h2]⟩

variable {a : Type*} [Fintype a] [DecidableEq a]

theorem ofInt_PSwapInt : (Siegel.ofInt (PSwapInt a)).1 = PSwap a := by
  ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [Siegel.ofInt, PSwapInt, sigmaSwapInt, PSwap, sigmaSwap, Matrix.one_apply, apply_ite]

theorem sigmaSwap_mul_self : sigmaSwap a * sigmaSwap a = 1 := by
  simp [sigmaSwap, fromBlocks_multiply, fromBlocks_one]

theorem sigmaSwap_transpose : (sigmaSwap a)ᵀ = sigmaSwap a := by
  simp [sigmaSwap, fromBlocks_transpose]

theorem sigmaSwap_inv : (sigmaSwap a)⁻¹ = sigmaSwap a :=
  Matrix.inv_eq_right_inv sigmaSwap_mul_self

theorem isUnit_det_sigmaSwap : IsUnit (sigmaSwap a).det :=
  isUnit_det_of_right_inverse sigmaSwap_mul_self

theorem PSwap_mul_self : PSwap a * PSwap a = 1 := by
  rw [PSwap, fromBlocks_multiply, sigmaSwap_mul_self]
  simp [fromBlocks_one]

theorem PSwap_mem_symplecticGroup : PSwap a ∈ symplecticGroup (a ⊕ a) ℝ := by
  rw [PSwap, SymplecticGroup.fromBlocks_mem_iff]
  simp [sigmaSwap_transpose, sigmaSwap_mul_self]

theorem wallConj_PSwap : wallConj (PSwap a) = PSwap a := by
  simp [wallConj, Siegel.signMatrix, PSwap, fromBlocks_multiply]

/-- Conjugating `X` by `sigmaSwap a` swaps `(X₁₁, X₂₂)` and `(X₁₂, X₂₁)`. -/
theorem sigmaSwap_conj_eq_self_iff (X : Matrix (a ⊕ a) (a ⊕ a) ℝ) :
    sigmaSwap a * X * sigmaSwap a = X ↔
      X.toBlocks₁₁ = X.toBlocks₂₂ ∧ X.toBlocks₁₂ = X.toBlocks₂₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  simp only [sigmaSwap, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]
  rw [fromBlocks_inj]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm, h2, h1⟩

theorem PSwap_conj_complexStructure (X Y : Matrix (a ⊕ a) (a ⊕ a) ℝ) :
    PSwap a * Siegel.complexStructure X Y * PSwap a =
      Siegel.complexStructure (sigmaSwap a * X * sigmaSwap a)
        (sigmaSwap a * Y * sigmaSwap a) := by
  have h := NoetherGenusTwo.conj_complexStructure (sigmaSwap a) X Y isUnit_det_sigmaSwap
  rw [sigmaSwap_inv, sigmaSwap_transpose] at h
  exact h

theorem commute_PSwap_complexStructure_iff {X Y : Matrix (a ⊕ a) (a ⊕ a) ℝ}
    (hYu : IsUnit Y.det) :
    Commute (PSwap a) (Siegel.complexStructure X Y) ↔
      (X.toBlocks₁₁ = X.toBlocks₂₂ ∧ X.toBlocks₁₂ = X.toBlocks₂₁) ∧
        (Y.toBlocks₁₁ = Y.toBlocks₂₂ ∧ Y.toBlocks₁₂ = Y.toBlocks₂₁) := by
  have hdet : IsUnit (sigmaSwap a * Y * sigmaSwap a).det := by
    rw [det_mul, det_mul]
    exact (isUnit_det_sigmaSwap.mul hYu).mul isUnit_det_sigmaSwap
  rw [← sigmaSwap_conj_eq_self_iff X, ← sigmaSwap_conj_eq_self_iff Y]
  constructor
  · intro h
    have h1 : PSwap a * Siegel.complexStructure X Y * PSwap a =
        Siegel.complexStructure X Y := by
      rw [h.eq, Matrix.mul_assoc, PSwap_mul_self, Matrix.mul_one]
    rw [PSwap_conj_complexStructure] at h1
    exact NoetherGenusTwo.complexStructure_injective hdet hYu h1
  · rintro ⟨h1, h2⟩
    have h3 : PSwap a * Siegel.complexStructure X Y * PSwap a =
        Siegel.complexStructure X Y := by
      rw [PSwap_conj_complexStructure, h1, h2]
    show PSwap a * Siegel.complexStructure X Y = Siegel.complexStructure X Y * PSwap a
    calc PSwap a * Siegel.complexStructure X Y
        = PSwap a * Siegel.complexStructure X Y * PSwap a * PSwap a := by
          rw [Matrix.mul_assoc _ (PSwap a) (PSwap a), PSwap_mul_self, Matrix.mul_one]
      _ = Siegel.complexStructure X Y * PSwap a := by rw [h3]

/-- **Swap Humbert fixed locus**: `PSwap a` fixes `Z ∈ ℍ_{a ⊕ a}` iff
`Z.toBlocks₁₁ = Z.toBlocks₂₂ ∧ Z.toBlocks₁₂ = Z.toBlocks₂₁`. -/
theorem act_PSwap_eq_self_iff {Z : Matrix (a ⊕ a) (a ⊕ a) ℂ} (hZ : Siegel.IsSiegel Z) :
    Siegel.act (PSwap a) Z = Z ↔
      Z.toBlocks₁₁ = Z.toBlocks₂₂ ∧ Z.toBlocks₁₂ = Z.toBlocks₂₁ := by
  rw [act_eq_self_iff_commute_wallConj PSwap_mem_symplecticGroup PSwap_mul_self hZ,
    wallConj_PSwap, Siegel.complexStructureOf,
    commute_PSwap_complexStructure_iff hZ.2.det_pos.ne'.isUnit]
  constructor
  · rintro ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩
    refine ⟨?_, ?_⟩
    · ext i j
      exact Complex.ext (by simpa using congrFun (congrFun hre1 i) j)
        (by simpa using congrFun (congrFun him1 i) j)
    · ext i j
      exact Complex.ext (by simpa using congrFun (congrFun hre2 i) j)
        (by simpa using congrFun (congrFun him2 i) j)
  · rintro ⟨h11, h12⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · ext i j
      simpa using congrArg Complex.re (congrFun (congrFun h11 i) j)
    · ext i j
      simpa using congrArg Complex.re (congrFun (congrFun h12 i) j)
    · ext i j
      simpa using congrArg Complex.im (congrFun (congrFun h11 i) j)
    · ext i j
      simpa using congrArg Complex.im (congrFun (congrFun h12 i) j)

/-- **Genus-2 classical Humbert surface `H₄` (`a = Fin 1`)**: for `Z ∈ ℍ_{Fin 1 ⊕ Fin 1}`,
symmetry forces `Z₁₂ = Z₂₁` automatically, so `PSwap (Fin 1)` fixes `Z` iff `Z₁₁ = Z₂₂`. -/
theorem act_PSwap_fin_one_eq_self_iff {Z : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ}
    (hZ : Siegel.IsSiegel Z) :
    Siegel.act (PSwap (Fin 1)) Z = Z ↔ Z.toBlocks₁₁ = Z.toBlocks₂₂ := by
  rw [act_PSwap_eq_self_iff hZ, and_iff_left_iff_imp]
  intro _
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact (hZ.1.apply (Sum.inl 0) (Sum.inr 0)).symm

/-- **Swap Humbert Geodesic Criterion**: a geodesic starting on the swap locus
`Z₁₁ = Z₂₂ ∧ Z₁₂ = Z₂₁` stays on it for all `t ∈ ℝ` iff `transverseChargeOf (PSwap a) μ₀ = 0`. -/
theorem stays_on_swapHumbertWall_iff
    {Z : ℝ → Matrix (a ⊕ a) (a ⊕ a) ℂ}
    {V : ℝ → Matrix ((a ⊕ a) ⊕ (a ⊕ a)) ((a ⊕ a) ⊕ (a ⊕ a)) ℝ}
    (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    (h0 : (Z 0).toBlocks₁₁ = (Z 0).toBlocks₂₂ ∧ (Z 0).toBlocks₁₂ = (Z 0).toBlocks₂₁) :
    (∀ t, (Z t).toBlocks₁₁ = (Z t).toBlocks₂₂ ∧ (Z t).toBlocks₁₂ = (Z t).toBlocks₂₁) ↔
      transverseChargeOf (PSwap a)
        (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0 := by
  have hwall := stays_on_orbifoldWall_iff PSwap_mem_symplecticGroup PSwap_mul_self hZ hg
    ((act_PSwap_eq_self_iff (hZ 0)).mpr h0)
  rw [wallConj_PSwap] at hwall
  rw [← hwall]
  exact forall_congr' fun t ↦ (act_PSwap_eq_self_iff (hZ t)).symm

private theorem eq_equiDiagonal_iff {Z : Matrix (a ⊕ a) (a ⊕ a) ℂ} (hZ : Z.IsSymm) :
    Z = fromBlocks Z.toBlocks₁₁ 0 0 Z.toBlocks₁₁ ↔
      Z.toBlocks₁₂ = 0 ∧ (Z.toBlocks₁₁ = Z.toBlocks₂₂ ∧ Z.toBlocks₁₂ = Z.toBlocks₂₁) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => rw [h]
      simp
    · conv_rhs => rw [h]
      simp
    · conv_lhs => rw [h]
      conv_rhs => rw [h]
      simp
  · rintro ⟨h12, h11, -⟩
    have hsplit := eq_fromBlocks_of_toBlocks₁₂_eq_zero hZ h12
    rwa [← h11] at hsplit

/-- **Equi-Diagonal Intersection Criterion (`H₁ ∩ H₄` generalization)**: a geodesic starting on
the equi-diagonal locus `{diag(Z₁, Z₁)}` remains equi-diagonal for all `t ∈ ℝ` if and only if
**both** transverse charges `transverseChargeOf (PBlock a a) μ₀` and
`transverseChargeOf (PSwap a) μ₀` vanish. -/
theorem stays_on_equiDiagonal_iff
    {Z : ℝ → Matrix (a ⊕ a) (a ⊕ a) ℂ}
    {V : ℝ → Matrix ((a ⊕ a) ⊕ (a ⊕ a)) ((a ⊕ a) ⊕ (a ⊕ a)) ℝ}
    (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    (h0 : Z 0 = fromBlocks (Z 0).toBlocks₁₁ 0 0 (Z 0).toBlocks₁₁) :
    (∀ t, Z t = fromBlocks (Z t).toBlocks₁₁ 0 0 (Z t).toBlocks₁₁) ↔
      transverseChargeOf (PBlock a a)
        (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0 ∧
      transverseChargeOf (PSwap a)
        (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0 := by
  obtain ⟨h0_block, h0_swap⟩ := (eq_equiDiagonal_iff (hZ 0).1).mp h0
  rw [← stays_on_blockDiagonal_iff hZ hg h0_block,
    ← stays_on_swapHumbertWall_iff hZ hg h0_swap, ← forall_and]
  exact forall_congr' fun t ↦ eq_equiDiagonal_iff (hZ t).1

/-- Existential presentation of `stays_on_equiDiagonal_iff`: `∃ Z₁, ∀ t, Z t = diag(Z₁ t, Z₁ t)`
iff both `PBlock a a` and `PSwap a` transverse charges vanish. -/
theorem stays_on_equiDiagonal_exists_iff
    {Z : ℝ → Matrix (a ⊕ a) (a ⊕ a) ℂ}
    {V : ℝ → Matrix ((a ⊕ a) ⊕ (a ⊕ a)) ((a ⊕ a) ⊕ (a ⊕ a)) ℝ}
    (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    (h0 : Z 0 = fromBlocks (Z 0).toBlocks₁₁ 0 0 (Z 0).toBlocks₁₁) :
    (∃ Z₁ : ℝ → Matrix a a ℂ, ∀ t, Z t = fromBlocks (Z₁ t) 0 0 (Z₁ t)) ↔
      transverseChargeOf (PBlock a a)
        (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0 ∧
      transverseChargeOf (PSwap a)
        (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0 := by
  rw [← stays_on_equiDiagonal_iff hZ hg h0]
  refine ⟨fun ⟨Z₁, hZ₁⟩ t ↦ ?_, fun h ↦ ⟨fun t ↦ (Z t).toBlocks₁₁, h⟩⟩
  have h11 : (Z t).toBlocks₁₁ = Z₁ t := by
    rw [hZ₁ t, toBlocks_fromBlocks₁₁]
  rw [h11]
  exact hZ₁ t

end SwapHumbertWalls

/-! ## 4. Bridge to S87's All-Genera Vector-Valued Siegel Theta Series & `Siegel.tower` -/

section SiegelMetaplecticBridge

open TauCeti FiniteQuadraticModule
open TauTrack.Braiding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All-time vector-valued Siegel theta factorization along zero-transverse-charge geodesics**:
for *any* even Euclidean full lattice `L` (of *any* rank, odd or even) and *any* geodesic on
`ℍ_{a ⊕ b}` starting on `ℍ_a × ℍ_b` (`(Z 0).toBlocks₁₂ = 0`) with vanishing `PBlock a b`
transverse Noether charge, `siegelThetaVec` factors across all coset tuples `(c₁, c₂)` for every
`t ∈ ℝ`. -/
theorem siegelThetaVec_factors_along_geodesic
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L)
    {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Z : ℝ → Matrix (a ⊕ b) (a ⊕ b) ℂ}
    {V : ℝ → Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ}
    (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    (h0 : (Z 0).toBlocks₁₂ = 0)
    (hμ : transverseChargeOf (PBlock a b)
      (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0)
    (t : ℝ) (c₁ : a → latticeModule hEven)
    (c₂ : b → latticeModule hEven) :
    SiegelMetaplecticTower.siegelThetaVec hEven (Z t) (Sum.elim c₁ c₂) =
      SiegelMetaplecticTower.siegelThetaVec hEven (Z t).toBlocks₁₁ c₁ *
        SiegelMetaplecticTower.siegelThetaVec hEven (Z t).toBlocks₂₂ c₂ := by
  have ht : (Z t).toBlocks₁₂ = 0 := (stays_on_blockDiagonal_iff hZ hg h0).mpr hμ t
  obtain ⟨hZeq, h₁, h₂⟩ := isSiegel_toBlocks_of_offDiag_zero (hZ t) ht
  conv_lhs => rw [hZeq]
  exact SiegelMetaplecticTower.siegelThetaVec_fromBlocks hEven h₁.2 h₂.2 c₁ c₂

/-- **Scalar Siegel theta factorization along zero-transverse-charge geodesics** (`c₁ = 0`,
`c₂ = 0`, valid for every discrete Euclidean lattice `L`): vanishing `PBlock a b` transverse
charge guarantees all-time factorization of `Siegel.siegelTheta`. -/
theorem siegelTheta_factors_along_geodesic
    (L : Submodule ℤ E) [DiscreteTopology L]
    {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {Z : ℝ → Matrix (a ⊕ b) (a ⊕ b) ℂ}
    {V : ℝ → Matrix ((a ⊕ b) ⊕ (a ⊕ b)) ((a ⊕ b) ⊕ (a ⊕ b)) ℝ}
    (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    (h0 : (Z 0).toBlocks₁₂ = 0)
    (hμ : transverseChargeOf (PBlock a b)
      (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0)
    (t : ℝ) :
    Siegel.siegelTheta L (Z t) =
      Siegel.siegelTheta L (Z t).toBlocks₁₁ * Siegel.siegelTheta L (Z t).toBlocks₂₂ := by
  have ht : (Z t).toBlocks₁₂ = 0 := (stays_on_blockDiagonal_iff hZ hg h0).mpr hμ t
  obtain ⟨hZeq, h₁, h₂⟩ := isSiegel_toBlocks_of_offDiag_zero (hZ t) ht
  conv_lhs => rw [hZeq]
  exact Siegel.siegelTheta_fromBlocks L h₁.2 h₂.2

/-- **Step-by-step Noether boundary criterion on `Siegel.tower`**: a geodesic on
`ℍ_{tower (g + 1)} = ℍ_{tower g ⊕ Fin 1}` starting on the boundary product locus
`ℍ_{tower g} × ℍ₁` stays decoupled at step `g + 1` for all `t ∈ ℝ` if and only if its
`PBlock (Siegel.tower g) (Fin 1)` transverse Noether charge vanishes. -/
theorem stays_on_towerStep_iff (g : ℕ)
    {Z : ℝ → Matrix (Siegel.tower (g + 1)) (Siegel.tower (g + 1)) ℂ}
    {V : ℝ → Matrix (Siegel.tower (g + 1) ⊕ Siegel.tower (g + 1))
      (Siegel.tower (g + 1) ⊕ Siegel.tower (g + 1)) ℝ}
    (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    (h0 : (Z 0).toBlocks₁₂ = 0) :
    (∀ t, (Z t).toBlocks₁₂ = 0) ↔
      transverseChargeOf (PBlock (Siegel.tower g) (Fin 1))
        (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0 :=
  stays_on_blockDiagonal_iff (a := Siegel.tower g) (b := Fin 1) hZ hg h0

/-- **Tower-step factorization of `siegelThetaTower`** along any geodesic on `ℍ_{tower (g + 1)}`
with vanishing `PBlock (Siegel.tower g) (Fin 1)` transverse charge. -/
theorem siegelThetaTower_factors_along_geodesic
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L) (g : ℕ)
    {Z : ℝ → Matrix (Siegel.tower (g + 1)) (Siegel.tower (g + 1)) ℂ}
    {V : ℝ → Matrix (Siegel.tower (g + 1) ⊕ Siegel.tower (g + 1))
      (Siegel.tower (g + 1) ⊕ Siegel.tower (g + 1)) ℝ}
    (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : NoetherGenusTwo.IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    (h0 : (Z 0).toBlocks₁₂ = 0)
    (hμ : transverseChargeOf (PBlock (Siegel.tower g) (Fin 1))
      (NoetherGenusTwo.charge (fun t ↦ Siegel.complexStructureOf (Z t)) V 0) = 0)
    (t : ℝ) (c : Siegel.tower g → latticeModule hEven)
    (b : latticeModule hEven) :
    SiegelMetaplecticTower.siegelThetaTower hEven (g + 1) ⟨Z t, hZ t⟩
        (Sum.elim c (fun _ ↦ b)) =
      SiegelMetaplecticTower.siegelThetaTower hEven g
          ⟨(Z t).toBlocks₁₁, isSiegel_toBlocks₁₁ (hZ t)⟩ c *
        SiegelMetaplecticTower.siegelThetaVec (n := Fin 1) hEven (Z t).toBlocks₂₂
          (fun _ ↦ b) :=
  siegelThetaVec_factors_along_geodesic hEven hZ hg h0 hμ t c (fun _ ↦ b)

end SiegelMetaplecticBridge

end TauTrack.SiegelNoether.NoetherBlockSplitting
