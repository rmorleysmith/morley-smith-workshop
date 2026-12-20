module

public import TauTrack.Siegel.SiegelPhiTower
public import TauTrack.Siegel.ThetaInversionLattice
public import TauTrack.Siegel.ThetaOrthogonal
public import TauTrack.Braiding.MetaplecticHoweBridge
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic

/-!
# S87 Bridge 3a: All-Genera Vector-Valued Siegel–Metaplectic Tower & Howe Dual Pairs

This file bridges the degree-`n` scalar Siegel modular forms and `Φ`-operator tower
(`TauTrack.Siegel.*`) with the all-rank metaplectic Weil representation on finite quadratic
modules and `(O(V), Mp₂(ℤ))` Howe dual pair (`TauTrack.Braiding.*`).

## Main results

1. **All-Rank Tuple-Lattice Covolume**:
   * `gaussSum_eq_covolume_inv_mul_allRank`: for every Euclidean full lattice `L` of *any* rank
     (odd or even), `gaussSum L = (covolume L)⁻¹ * gaussSum (dual L)` via
     `Metaplectic.thetaCoset_S_smul_cpow` at `τ = i`.
   * `covolume_piLattice_allRank`: discharges the even-rank caveat in
     `Siegel.covolume_piLattice`, proving `covolume (piLattice L) = covolume L ^ card n` in
     every rank.

2. **Degree-`n` Shifted & Vector-Valued Siegel Theta Series on `ℂ[(L^∨ / L)^n]`**:
   * `gramShift`, `thetaShiftTerm`, `siegelThetaShift`: shifted degree-`n` theta series with
     absolute convergence (`summable_norm_thetaShiftTerm`), uniform majorant bound
     (`norm_siegelThetaShift_le`), complex differentiability (`differentiableOn_siegelThetaShift`),
     and lattice-shift invariance (`siegelThetaShift_add_lattice`).
   * `siegelThetaCosetTuple`, `siegelThetaVec`: descent to `(n → DiscriminantGroup L)` and
     `(n → latticeModule hEven)`, with exact specializations `siegelThetaVec_zero`,
     `siegelThetaVec_of_isEmpty`, and `siegelThetaVec_m1` (recovering S86's genus-1 `thetaVec`).

3. **Block-Diagonal Factorization, Vector-Valued `Φ`-Tower, Boundary Vanishing & Genus of Birth**:
   * `siegelThetaVec_fromBlocks`: factorization on `fromBlocks Z₁ 0 0 Z₂`.
   * `tendsto_siegelThetaVec_itPt`, `tendsto_siegelThetaVec_pinch`,
     `tendsto_siegelThetaVec_pinch_zero`, `tendsto_siegelThetaVec_pinch_ne_zero`: all-rank
     Siegel `Φ`-degeneration lowering `0` boundary cosets and annihilating every non-zero
     boundary coset `b ≠ 0` as `t → ∞`.
   * `siegelThetaTower`, `tendsto_siegelThetaTower_pinch`, and universal all-rank, all-level
     genus-of-birth theorems `siegelTheta_eq_of_eq_succ`, `siegelTheta_tower_eq_of_le`, and
     `tendsto_siegelThetaDiff_pinch_zero_iff`.

4. **All-Genera Cauchy Direct-Sum Orthogonality on Vector-Valued Theta Series**:
   * `isEven_orthSum`, `orthSumLatticeIsometry`: canonical quadratic-module isometry
     `(latticeModule hEven₁).prod (latticeModule hEven₂) ≃ latticeModule (isEven_orthSum _ _)`.
   * `siegelThetaShift_orthSum`, `siegelThetaCosetTuple_orthSum`, `siegelThetaVec_orthSum`:
     exact factorization across orthogonal direct sums in every genus and rank.

5. **All-Genera Symplectic Metaplectic Generator Laws & `(O(V), Sp(2n, ℤ))` Howe Dual Pair**:
   * `weilTSiegel`, `weilTSiegel_add`, `siegelThetaVec_add_int`: symplectic translation law (`gT`).
   * `tupleAct`, `weilUSiegel`, `siegelThetaVec_conj_int`: `GL(n, ℤ)` basis-change law (`gU`).
   * `weilFSiegel`, `weilFSiegel_comp_weilFSiegel`, `siegelThetaVec_inversion_imag_allRank`
     (all ranks, odd or even, on `i Y`), and `siegelThetaVec_inversion_evenRank` (full holomorphic
     `ℍ_n` inversion for rank `2k`).
   * `howePiEquivN`, `howePiEquivN_siegelThetaVec`, and intertwining of `weilTSiegel`,
     `weilUSiegel`, `weilFSiegel`, and Siegel pinching across all genera `n`.
-/

@[expose] public section

open Matrix Complex Module Filter Topology Function
open UpperHalfPlane hiding I
open scoped Real RealInnerProductSpace ComplexOrder MatrixOrder UpperHalfPlane Kronecker

namespace TauTrack.Braiding.SiegelMetaplecticTower

set_option linter.unusedSectionVars false

open TauCeti FiniteQuadraticModule ZLattice
open TauTrack.Braiding
open TauTrack.Braiding.WeilOwn
open TauTrack.Braiding.Metaplectic
open TauTrack.Braiding.MetaplecticHoweBridge

/-! ## 1. All-Rank Tuple-Lattice Covolume -/

section AllRankCovolume

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Gaussian sum of the tuple lattice `Lⁿ` is the `|n|`-th power of the Gaussian sum of `L`. -/
theorem gaussSum_piLattice (M : Submodule ℤ E) [DiscreteTopology M] :
    Siegel.gaussSum (Siegel.piLattice (n := n) M) = Siegel.gaussSum M ^ Fintype.card n := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have h1 : (1 : Matrix n n ℝ) * 1 = 1 := Matrix.mul_one 1
  have hcomap : ZLattice.comap ℝ (Siegel.piLattice (n := n) M)
      (Siegel.mixEquiv (E := E) h1 h1).toLinearMap = Siegel.piLattice (n := n) M := by
    refine Submodule.ext fun x ↦ ?_
    change Siegel.mix 1 x ∈ Siegel.piLattice (n := n) M ↔ x ∈ Siegel.piLattice (n := n) M
    rw [Siegel.mix_one, LinearMap.id_apply]
  have h := Siegel.thetaSeries_comap_mix (n := n) M h1 h1 UpperHalfPlane.I
  rw [hcomap, Siegel.thetaSeries_I, UpperHalfPlane.coe_I, Matrix.transpose_one,
    Matrix.mul_one, Siegel.cx_one, Siegel.siegelTheta_I_smul_one] at h
  exact h

/-- **All-rank Gaussian sum inversion at `τ = i`**: for every full lattice `L` in a
finite-dimensional Euclidean space `E` of *any* dimension (odd or even),
`gaussSum L = (covolume L)⁻¹ * gaussSum (dual L)`. -/
theorem gaussSum_eq_covolume_inv_mul_allRank (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] [MeasurableSpace E] [BorelSpace E] :
    Siegel.gaussSum L = (ZLattice.covolume L : ℂ)⁻¹ * Siegel.gaussSum (ZLattice.dual L) := by
  have h := Metaplectic.thetaCoset_S_smul_cpow L 0 UpperHalfPlane.I
  have hSI : (ModularGroup.S • UpperHalfPlane.I : ℍ) = UpperHalfPlane.I := by
    ext
    rw [UpperHalfPlane.modular_S_smul]
    simp [UpperHalfPlane.coe_I]
  have hI : (-I * (UpperHalfPlane.I : ℂ)) ^ ((finrank ℝ E : ℂ) / 2) = 1 := by
    rw [UpperHalfPlane.coe_I, neg_mul, I_mul_I, neg_neg, Complex.one_cpow]
  have hdual : (∑' m : ZLattice.dual L,
      cexp (2 * π * I * (⟪(0 : E), (m : E)⟫ : ℝ)) *
        cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * UpperHalfPlane.I)) =
      Siegel.gaussSum (ZLattice.dual L) := by
    rw [← Siegel.thetaSeries_I, ZLattice.thetaSeries_apply]
    refine tsum_congr fun m ↦ ?_
    simp
  rw [hSI, ZLattice.thetaCoset_zero, Siegel.thetaSeries_I, hI, mul_one, hdual] at h
  exact h

/-- **All-rank covolume of `Lⁿ`** (discharging the even-rank hypothesis of
`Siegel.covolume_piLattice`): for *every* full Euclidean lattice `L` of *any* rank (odd or even),
`covolume (piLattice L) = covolume L ^ Fintype.card n`. -/
theorem covolume_piLattice_allRank (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [MeasurableSpace E] [BorelSpace E] :
    ZLattice.covolume (Siegel.piLattice (n := n) L) = ZLattice.covolume L ^ Fintype.card n := by
  have hpi := gaussSum_eq_covolume_inv_mul_allRank (Siegel.piLattice (n := n) L)
  rw [Siegel.dual_piLattice, gaussSum_piLattice, gaussSum_piLattice,
    gaussSum_eq_covolume_inv_mul_allRank L, mul_pow] at hpi
  have hg : Siegel.gaussSum (ZLattice.dual L) ^ Fintype.card n ≠ 0 :=
    pow_ne_zero _ (Siegel.gaussSum_ne_zero _)
  have h2 := mul_right_cancel₀ hg hpi
  rw [inv_pow, _root_.inv_inj] at h2
  exact_mod_cast h2.symm

end AllRankCovolume

/-! ## 2. Degree-`n` Shifted & Vector-Valued Siegel Theta Series on `ℂ[(L^∨ / L)^n]` -/

section ShiftedTheta

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The shifted Gram matrix `(⟪v_i + x_i, v_j + x_j⟫)_{i, j}` of a shift tuple `v : n → E` and a
lattice tuple `x : n → L`. -/
noncomputable def gramShift {L : Submodule ℤ E} (v : n → E) (x : n → L) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ⟪v i + (x i : E), v j + (x j : E)⟫

@[simp]
theorem gramShift_apply {L : Submodule ℤ E} (v : n → E) (x : n → L) (i j : n) :
    gramShift v x i j = ⟪v i + (x i : E), v j + (x j : E)⟫ := rfl

theorem gramShift_eq_gram {L : Submodule ℤ E} (v : n → E) (x : n → L) :
    gramShift v x = Matrix.gram ℝ fun i ↦ v i + (x i : E) := rfl

theorem gramShift_isSymm {L : Submodule ℤ E} (v : n → E) (x : n → L) :
    (gramShift v x).IsSymm := by
  ext i j
  simp [gramShift, real_inner_comm]

theorem posSemidef_gramShift {L : Submodule ℤ E} (v : n → E) (x : n → L) :
    (gramShift v x).PosSemidef :=
  Matrix.posSemidef_gram ℝ fun i ↦ v i + (x i : E)

theorem trace_gramShift {L : Submodule ℤ E} (v : n → E) (x : n → L) :
    (gramShift v x).trace = ∑ i, ‖v i + (x i : E)‖ ^ 2 := by
  simp [gramShift, Matrix.trace]

@[simp]
theorem gramShift_zero {L : Submodule ℤ E} (x : n → L) :
    gramShift (0 : n → E) x = Siegel.gramL x := by
  ext i j
  simp [gramShift]

/-- The shifted degree-`n` theta term `exp(π i · tr(G(v + x) Z))`. -/
noncomputable def thetaShiftTerm {L : Submodule ℤ E} (v : n → E) (x : n → L)
    (Z : Matrix n n ℂ) : ℂ :=
  cexp (π * I * (Siegel.cx (gramShift v x) * Z).trace)

/-- The shifted degree-`n` Siegel theta series
`Θ_{v + L}^{(n)}(Z) = ∑_{x ∈ Lⁿ} exp(π i · tr(G(v + x) Z))`. -/
noncomputable def siegelThetaShift (L : Submodule ℤ E) (v : n → E) (Z : Matrix n n ℂ) : ℂ :=
  ∑' x : n → L, thetaShiftTerm v x Z

@[simp]
theorem thetaShiftTerm_zero {L : Submodule ℤ E} (x : n → L) (Z : Matrix n n ℂ) :
    thetaShiftTerm (0 : n → E) x Z = Siegel.thetaTerm x Z := by
  simp [thetaShiftTerm, Siegel.thetaTerm]

@[simp]
theorem siegelThetaShift_zero (L : Submodule ℤ E) (Z : Matrix n n ℂ) :
    siegelThetaShift L (0 : n → E) Z = Siegel.siegelTheta L Z := by
  simp [siegelThetaShift, Siegel.siegelTheta]

theorem norm_thetaShiftTerm {L : Submodule ℤ E} (v : n → E) (x : n → L) (Z : Matrix n n ℂ) :
    ‖thetaShiftTerm v x Z‖ = Real.exp (-π * (gramShift v x * Z.map Complex.im).trace) := by
  rw [thetaShiftTerm, Complex.norm_exp, ← Siegel.im_trace_cx_mul]
  congr 1
  simp [mul_assoc]

theorem le_trace_gramShift_mul {L : Submodule ℤ E} (v : n → E) (x : n → L) {Y : Matrix n n ℝ}
    {c : ℝ} (hY : (Y - c • (1 : Matrix n n ℝ)).PosSemidef) :
    c * ∑ i, ‖v i + (x i : E)‖ ^ 2 ≤ (gramShift v x * Y).trace := by
  have h := Siegel.trace_mul_nonneg_of_posSemidef (posSemidef_gramShift v x) hY
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    trace_gramShift, smul_eq_mul] at h
  linarith

/-- Gaussian majorant of `thetaShiftTerm` on the region `Im Z ≥ c · 1`. -/
theorem norm_thetaShiftTerm_le {L : Submodule ℤ E} (v : n → E) (x : n → L)
    {Z : Matrix n n ℂ} {c : ℝ} (hZ : (Z.map Complex.im - c • (1 : Matrix n n ℝ)).PosSemidef) :
    ‖thetaShiftTerm v x Z‖ ≤ ∏ i, Real.exp (-(π * c) * ‖v i + (x i : E)‖ ^ 2) := by
  rw [norm_thetaShiftTerm, ← Real.exp_sum, Real.exp_le_exp]
  have h := le_trace_gramShift_mul v x hZ
  simp only [← Finset.mul_sum]
  nlinarith [Real.pi_pos]

/-- Lattice-shift invariance: translating `v` by `ℓ : n → L` leaves `siegelThetaShift` unchanged. -/
theorem siegelThetaShift_add_lattice (L : Submodule ℤ E) (v : n → E) (ℓ : n → L)
    (Z : Matrix n n ℂ) :
    siegelThetaShift L (v + fun i ↦ (ℓ i : E)) Z = siegelThetaShift L v Z := by
  unfold siegelThetaShift
  rw [← (Equiv.addLeft ℓ).tsum_eq fun y : n → L ↦ thetaShiftTerm v y Z]
  refine tsum_congr fun x ↦ ?_
  have hG : gramShift (v + fun i ↦ (ℓ i : E)) x = gramShift v (ℓ + x) := by
    ext i j
    simp [gramShift, add_assoc]
  rw [thetaShiftTerm, thetaShiftTerm, hG]
  rfl

/-- `siegelThetaShift L v Z` depends on `v : n → E` only modulo `Lⁿ`. -/
theorem siegelThetaShift_eq_of_sub_mem (L : Submodule ℤ E) (v w : n → E) (Z : Matrix n n ℂ)
    (h : ∀ i, v i - w i ∈ L) :
    siegelThetaShift L v Z = siegelThetaShift L w Z := by
  let ℓ : n → L := fun i ↦ ⟨v i - w i, h i⟩
  have hv : v = w + fun i ↦ (ℓ i : E) := by
    funext i
    simp [ℓ]
  rw [hv, siegelThetaShift_add_lattice]

/-- Negation symmetry: `Θ_{-v + L}^{(n)}(Z) = Θ_{v + L}^{(n)}(Z)`. -/
theorem siegelThetaShift_neg (L : Submodule ℤ E) (v : n → E) (Z : Matrix n n ℂ) :
    siegelThetaShift L (-v) Z = siegelThetaShift L v Z := by
  unfold siegelThetaShift
  rw [← (Equiv.neg (n → L)).tsum_eq fun x : n → L ↦ thetaShiftTerm (-v) x Z]
  refine tsum_congr fun x ↦ ?_
  have hG : gramShift (-v) (-x) = gramShift v x := by
    ext i j
    simp only [gramShift_apply, Pi.neg_apply, Submodule.coe_neg, ← neg_add, inner_neg_neg]
  rw [Equiv.neg_apply, thetaShiftTerm, thetaShiftTerm, hG]

theorem siegelThetaShift_of_isEmpty [IsEmpty n] (L : Submodule ℤ E) (v : n → E)
    (Z : Matrix n n ℂ) :
    siegelThetaShift L v Z = 1 := by
  unfold siegelThetaShift
  rw [tsum_eq_single (default : n → L) fun x hx ↦ (hx (Subsingleton.elim x default)).elim]
  simp [thetaShiftTerm, Matrix.trace]

/-- In genus `1`, `siegelThetaShift` recovers `ZLattice.thetaCoset`. -/
theorem siegelThetaShift_m1 (L : Submodule ℤ E) (v : E) (τ : ℍ) :
    siegelThetaShift (n := Fin 1) L (fun _ ↦ v) (Siegel.DegreeOne.m1 (τ : ℂ)) =
      ZLattice.thetaCoset L v τ := by
  unfold siegelThetaShift
  rw [ZLattice.thetaCoset_apply, ← (Equiv.funUnique (Fin 1) L).symm.tsum_eq]
  refine tsum_congr fun ℓ ↦ ?_
  simp only [thetaShiftTerm, Matrix.trace, Matrix.mul_apply, Siegel.cx, Matrix.diag_apply,
    Matrix.map_apply, gramShift_apply, Siegel.DegreeOne.m1_apply, Finset.univ_unique,
    Finset.sum_singleton, real_inner_self_eq_norm_sq, Equiv.funUnique_symm_apply]
  congr 1
  simp [mul_assoc]

/-! ### Absolute convergence, uniform bounds & holomorphy -/

section Convergence

variable [FiniteDimensional ℝ E]

/-- The shifted Gaussian majorant is summable over `Lⁿ` for `c > 0`. -/
theorem summable_shiftMajorant (L : Submodule ℤ E) [DiscreteTopology L] (v : n → E)
    {c : ℝ} (hc : 0 < c) :
    Summable fun x : n → L ↦ ∏ i, Real.exp (-(π * c) * ‖v i + (x i : E)‖ ^ 2) :=
  Siegel.summable_pi_prod (f := fun i (w : L) ↦ Real.exp (-(π * c) * ‖v i + (w : E)‖ ^ 2))
    (fun _ _ ↦ (Real.exp_pos _).le) fun i ↦
      ZLattice.summable_exp_neg_mul_norm_add_sq L (mul_pos Real.pi_pos hc) (v i)

/-- **Absolute convergence** of `siegelThetaShift` whenever `Im Z` is positive definite. -/
theorem summable_norm_thetaShiftTerm (L : Submodule ℤ E) [DiscreteTopology L] (v : n → E)
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    Summable fun x : n → L ↦ ‖thetaShiftTerm v x Z‖ := by
  obtain ⟨c, hc, hP⟩ := Siegel.exists_pos_posSemidef_sub hZ
  exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ norm_thetaShiftTerm_le v x hP)
    (summable_shiftMajorant L v hc)

theorem summable_thetaShiftTerm (L : Submodule ℤ E) [DiscreteTopology L] (v : n → E)
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    Summable fun x : n → L ↦ thetaShiftTerm v x Z :=
  (summable_norm_thetaShiftTerm L v hZ).of_norm

/-- **Uniform bound** of `siegelThetaShift` on the region `Im Z ≥ c · 1` (`c > 0`). -/
theorem norm_siegelThetaShift_le (L : Submodule ℤ E) [DiscreteTopology L] (v : n → E)
    {Z : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (hZ : (Z.map Complex.im - c • (1 : Matrix n n ℝ)).PosSemidef) :
    ‖siegelThetaShift L v Z‖ ≤
      ∑' x : n → L, ∏ i, Real.exp (-(π * c) * ‖v i + (x i : E)‖ ^ 2) :=
  tsum_of_norm_bounded (summable_shiftMajorant L v hc).hasSum fun x ↦
    norm_thetaShiftTerm_le v x hZ

private theorem thetaShiftTerm_symPart {L : Submodule ℤ E} (v : n → E) (x : n → L)
    (X : Matrix n n ℂ) :
    thetaShiftTerm v x (Siegel.symPart X) = thetaShiftTerm v x X := by
  have h : (Siegel.cx (gramShift v x) * Xᵀ).trace = (Siegel.cx (gramShift v x) * X).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Siegel.cx_transpose, (gramShift_isSymm v x).eq, Matrix.trace_mul_comm]
  rw [thetaShiftTerm, thetaShiftTerm, Siegel.symPart, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_add, Matrix.trace_add, h, smul_eq_mul]
  congr 1
  ring

private theorem sum_abs_gramShift_le {L : Submodule ℤ E} (v : n → E) (x : n → L) :
    ∑ i, ∑ j, |gramShift v x i j| ≤ Fintype.card n * ∑ i, ‖v i + (x i : E)‖ ^ 2 := by
  have h : ∀ i j, |gramShift v x i j| ≤ (‖v i + (x i : E)‖ ^ 2 + ‖v j + (x j : E)‖ ^ 2) / 2 :=
    fun i j ↦ by
      have h1 := abs_real_inner_le_norm (v i + (x i : E)) (v j + (x j : E))
      rw [gramShift_apply]
      nlinarith [sq_nonneg (‖v i + (x i : E)‖ - ‖v j + (x j : E)‖)]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j).trans (le_of_eq ?_)
  simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

private noncomputable def tfShift {L : Submodule ℤ E} (v : n → E) (x : n → L)
    (X : n → n → ℂ) : ℂ :=
  cexp (π * I * Siegel.trL (gramShift v x) X)

private theorem tfShift_eq {L : Submodule ℤ E} (v : n → E) (x : n → L) (X : n → n → ℂ) :
    tfShift v x X = thetaShiftTerm v x (Matrix.of X) := by
  rw [tfShift, Siegel.trL_apply, thetaShiftTerm]

private theorem hasFDerivAt_tfShift {L : Submodule ℤ E} (v : n → E) (x : n → L)
    (X : n → n → ℂ) :
    HasFDerivAt (tfShift v x) (tfShift v x X • ((π * I : ℂ) • Siegel.trL (gramShift v x))) X :=
  (((Siegel.trL (gramShift v x)).hasFDerivAt).const_mul (π * I : ℂ)).cexp

private theorem norm_fderiv_tfShift_le {L : Submodule ℤ E} (v : n → E) (x : n → L)
    {X : n → n → ℂ} {c : ℝ} (hc : 0 < c)
    (hX : ((Siegel.symPart (Matrix.of X)).map Complex.im - c • (1 : Matrix n n ℝ)).PosSemidef) :
    ‖tfShift v x X • ((π * I : ℂ) • Siegel.trL (gramShift v x))‖ ≤
      (π * Fintype.card n * (π * (c / 2))⁻¹) *
        ∏ i, Real.exp (-(π * (c / 2)) * ‖v i + (x i : E)‖ ^ 2) := by
  set t := ∑ i, ‖v i + (x i : E)‖ ^ 2
  have hprod : ∀ a : ℝ, ∏ i, Real.exp (-a * ‖v i + (x i : E)‖ ^ 2) = Real.exp (-a * t) :=
    fun a ↦ by rw [← Real.exp_sum, Finset.mul_sum]
  have h1 : ‖tfShift v x X‖ ≤ Real.exp (-(π * c) * t) := by
    rw [tfShift_eq, ← thetaShiftTerm_symPart, ← hprod]
    exact norm_thetaShiftTerm_le v x hX
  have h2 : ‖Siegel.trL (gramShift v x)‖ ≤ Fintype.card n * t :=
    (Siegel.norm_trL_le _).trans (sum_abs_gramShift_le v x)
  have h3 := Siegel.mul_exp_neg_le (b := π * (c / 2)) (by positivity) t
  have h4 : -(2 * (π * (c / 2))) * t = -(π * c) * t := by ring
  rw [h4] at h3
  rw [hprod, norm_smul, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc ‖tfShift v x X‖ * (π * ‖Siegel.trL (gramShift v x)‖)
      ≤ Real.exp (-(π * c) * t) * (π * (Fintype.card n * t)) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le) (by positivity)
          (Real.exp_pos _).le
    _ = π * Fintype.card n * (t * Real.exp (-(π * c) * t)) := by ring
    _ ≤ π * Fintype.card n * ((π * (c / 2))⁻¹ * Real.exp (-(π * (c / 2)) * t)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- Complex differentiability of `X ↦ siegelThetaShift L v (Matrix.of X)` on `Siegel.domain n`. -/
theorem differentiableOn_siegelThetaShift (L : Submodule ℤ E) [DiscreteTopology L] (v : n → E) :
    DifferentiableOn ℂ (fun X : n → n → ℂ ↦ siegelThetaShift L v (Matrix.of X))
      (Siegel.domain n) := by
  intro X₀ hX₀
  obtain ⟨c, hc, hP⟩ := Siegel.exists_pos_posDef_sub hX₀.2
  let g : (n → n → ℂ) → selfAdjoint (Matrix n n ℝ) := fun X ↦ Siegel.imSym X - c • 1
  have hg : Continuous g := Siegel.continuous_imSym.sub continuous_const
  have ho : IsOpen (g ⁻¹' {A : selfAdjoint (Matrix n n ℝ) | (A : Matrix n n ℝ).PosDef}) :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hg
  have hmem : ∀ X, X ∈ g ⁻¹' {A : selfAdjoint (Matrix n n ℝ) | (A : Matrix n n ℝ).PosDef} ↔
      ((Siegel.symPart (Matrix.of X)).map Complex.im - c • (1 : Matrix n n ℝ)).PosDef :=
    fun X ↦ by simp [g, Siegel.imSym]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho X₀ ((hmem X₀).mpr hP)
  have hfun : (fun X : n → n → ℂ ↦ siegelThetaShift L v (Matrix.of X)) =
      fun X ↦ ∑' x : n → L, tfShift v x X := by
    funext X
    exact tsum_congr fun x ↦ (tfShift_eq v x X).symm
  rw [hfun]
  have hf0 : Summable fun x : n → L ↦ tfShift v x X₀ := by
    refine (summable_thetaShiftTerm L v hX₀.2).congr fun x ↦ ?_
    rw [tfShift_eq, thetaShiftTerm_symPart]
  exact (hasFDerivAt_tsum_of_isPreconnected
    ((summable_shiftMajorant L v (half_pos hc)).mul_left (π * Fintype.card n * (π * (c / 2))⁻¹))
    Metric.isOpen_ball (convex_ball X₀ r).isPreconnected
    (fun x X _ ↦ hasFDerivAt_tfShift v x X)
    (fun x X hX ↦ norm_fderiv_tfShift_le v x hc ((hmem X).mp (hball hX)).posSemidef)
    (Metric.mem_ball_self hr) hf0 (Metric.mem_ball_self hr)).differentiableAt.differentiableWithinAt

end Convergence

/-! ### Descent to `DiscriminantGroup L` and `latticeModule hEven` -/

/-- Degree-`n` coset Siegel theta series indexed by tuples `γ : n → DiscriminantGroup L`. -/
noncomputable def siegelThetaCosetTuple (L : Submodule ℤ E)
    (γ : n → ZLattice.DiscriminantGroup L) (Z : Matrix n n ℂ) : ℂ :=
  siegelThetaShift L (fun i ↦ ((Quotient.out (γ i) : ZLattice.dual L) : E)) Z

@[simp]
theorem siegelThetaCosetTuple_mk (L : Submodule ℤ E) (x : n → ZLattice.dual L)
    (Z : Matrix n n ℂ) :
    siegelThetaCosetTuple L (fun i ↦ Submodule.Quotient.mk (x i)) Z =
      siegelThetaShift L (fun i ↦ (x i : E)) Z := by
  refine siegelThetaShift_eq_of_sub_mem L _ _ Z fun i ↦ ?_
  rw [← ZLattice.discriminantGroup_mk_eq_mk_iff]
  exact Submodule.Quotient.mk_out _

@[simp]
theorem siegelThetaCosetTuple_zero (L : Submodule ℤ E) (Z : Matrix n n ℂ) :
    siegelThetaCosetTuple L (0 : n → ZLattice.DiscriminantGroup L) Z = Siegel.siegelTheta L Z := by
  have h0 : (0 : n → ZLattice.DiscriminantGroup L) =
      fun _ ↦ Submodule.Quotient.mk (0 : ZLattice.dual L) := by
    funext _
    simp
  rw [h0, siegelThetaCosetTuple_mk]
  exact siegelThetaShift_zero L Z

theorem siegelThetaCosetTuple_neg (L : Submodule ℤ E) (γ : n → ZLattice.DiscriminantGroup L)
    (Z : Matrix n n ℂ) :
    siegelThetaCosetTuple L (-γ) Z = siegelThetaCosetTuple L γ Z := by
  let x : n → ZLattice.dual L := fun i ↦ Quotient.out (γ i)
  have hγ : γ = fun i ↦ Submodule.Quotient.mk (x i) :=
    funext fun i ↦ (Submodule.Quotient.mk_out (γ i)).symm
  have hneg : -γ = fun i ↦ Submodule.Quotient.mk (-x i) := by
    funext i
    rw [Pi.neg_apply, hγ, ← Submodule.Quotient.mk_neg]
  rw [hneg, hγ, siegelThetaCosetTuple_mk, siegelThetaCosetTuple_mk]
  exact siegelThetaShift_neg L (fun i ↦ (x i : E)) Z

theorem siegelThetaCosetTuple_of_isEmpty [IsEmpty n] (L : Submodule ℤ E)
    (γ : n → ZLattice.DiscriminantGroup L) (Z : Matrix n n ℂ) :
    siegelThetaCosetTuple L γ Z = 1 :=
  siegelThetaShift_of_isEmpty L _ Z

theorem siegelThetaCosetTuple_m1 (L : Submodule ℤ E) (γ : ZLattice.DiscriminantGroup L) (τ : ℍ) :
    siegelThetaCosetTuple (n := Fin 1) L (fun _ ↦ γ) (Siegel.DegreeOne.m1 (τ : ℂ)) =
      ZLattice.thetaCosetClass L γ τ := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  rw [siegelThetaCosetTuple_mk, ZLattice.thetaCosetClass_mk, siegelThetaShift_m1]

section LatticeModuleVec

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Degree-`n` vector-valued Siegel theta series** on `ℂ[(L^∨ / L)^n]`, valued in functions
`(n → latticeModule hEven) → ℂ`, for any even Euclidean lattice `L` of *any* rank (odd or even)
and *any* discriminant module. -/
noncomputable def siegelThetaVec (hEven : ZLattice.IsEven L) (Z : Matrix n n ℂ) :
    (n → latticeModule hEven) → ℂ :=
  fun a ↦ siegelThetaCosetTuple L (fun i ↦ (latticeEquiv hEven).symm (a i)) Z

/-- At the zero coset tuple `0 : n → latticeModule hEven`, `siegelThetaVec` recovers the scalar
degree-`n` Siegel theta series `Siegel.siegelTheta L Z`. -/
@[simp]
theorem siegelThetaVec_zero (hEven : ZLattice.IsEven L) (Z : Matrix n n ℂ) :
    siegelThetaVec (n := n) hEven Z 0 = Siegel.siegelTheta L Z := by
  have h0 : (fun i : n ↦ (latticeEquiv hEven).symm ((0 : n → latticeModule hEven) i)) = 0 := by
    funext _
    simp
  rw [siegelThetaVec, h0, siegelThetaCosetTuple_zero]

/-- Negation symmetry on `latticeModule hEven`: `Θ_L^{(n)}(Z)(-a) = Θ_L^{(n)}(Z)(a)`. -/
@[simp]
theorem siegelThetaVec_neg (hEven : ZLattice.IsEven L) (Z : Matrix n n ℂ)
    (a : n → latticeModule hEven) :
    siegelThetaVec hEven Z (-a) = siegelThetaVec hEven Z a := by
  have h : (fun i ↦ (latticeEquiv hEven).symm ((-a) i)) =
      -(fun i ↦ (latticeEquiv hEven).symm (a i)) := by
    funext i
    simp
  rw [siegelThetaVec, siegelThetaVec, h, siegelThetaCosetTuple_neg]

/-- In genus `0` (`[IsEmpty n]`), `siegelThetaVec` evaluates identically to `1`. -/
@[simp]
theorem siegelThetaVec_of_isEmpty [IsEmpty n] (hEven : ZLattice.IsEven L) (Z : Matrix n n ℂ)
    (a : n → latticeModule hEven) :
    siegelThetaVec hEven Z a = 1 :=
  siegelThetaCosetTuple_of_isEmpty L _ Z

/-- In genus `1` (`n = Fin 1`), `siegelThetaVec` at `DegreeOne.m1 τ` recovers S86's genus-1
metaplectic theta vector `thetaVec hEven τ`. -/
theorem siegelThetaVec_m1 (hEven : ZLattice.IsEven L) (τ : ℍ) (a : latticeModule hEven) :
    siegelThetaVec (n := Fin 1) hEven (Siegel.DegreeOne.m1 (τ : ℂ)) (fun _ ↦ a) =
      thetaVec hEven τ a :=
  siegelThetaCosetTuple_m1 L ((latticeEquiv hEven).symm a) τ

theorem differentiableOn_siegelThetaVec (hEven : ZLattice.IsEven L)
    (a : n → latticeModule hEven) :
    DifferentiableOn ℂ (fun X : n → n → ℂ ↦ siegelThetaVec hEven (Matrix.of X) a)
      (Siegel.domain n) :=
  differentiableOn_siegelThetaShift L _

end LatticeModuleVec

end ShiftedTheta

/-! ## 3. Block-Diagonal Factorization, Vector-Valued `Φ`-Tower, Boundary Vanishing & Genus of Birth -/

section PhiTowerAndGenusOfBirth

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem thetaShiftTerm_fromBlocks {L : Submodule ℤ E} (v₁ : n → E) (v₂ : m → E)
    (x₁ : n → L) (x₂ : m → L) (Z₁ : Matrix n n ℂ) (Z₂ : Matrix m m ℂ) :
    thetaShiftTerm (Sum.elim v₁ v₂) (Sum.elim x₁ x₂) (Matrix.fromBlocks Z₁ 0 0 Z₂) =
      thetaShiftTerm v₁ x₁ Z₁ * thetaShiftTerm v₂ x₂ Z₂ := by
  rw [thetaShiftTerm, thetaShiftTerm, thetaShiftTerm, ← Complex.exp_add, ← mul_add]
  congr 2
  simp [gramShift, Matrix.trace, Matrix.mul_apply, Siegel.cx, Fintype.sum_sum_type]

/-- Block-diagonal factorization of `siegelThetaShift`. -/
theorem siegelThetaShift_fromBlocks (L : Submodule ℤ E) [DiscreteTopology L]
    (v₁ : n → E) (v₂ : m → E) {Z₁ : Matrix n n ℂ} {Z₂ : Matrix m m ℂ}
    (h₁ : (Z₁.map Complex.im).PosDef) (h₂ : (Z₂.map Complex.im).PosDef) :
    siegelThetaShift L (Sum.elim v₁ v₂) (Matrix.fromBlocks Z₁ 0 0 Z₂) =
      siegelThetaShift L v₁ Z₁ * siegelThetaShift L v₂ Z₂ := by
  unfold siegelThetaShift
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_thetaShiftTerm L v₁ h₁)
      (summable_norm_thetaShiftTerm L v₂ h₂),
    ← (Equiv.sumArrowEquivProdArrow n m L).symm.tsum_eq]
  exact tsum_congr fun p ↦ thetaShiftTerm_fromBlocks v₁ v₂ p.1 p.2 Z₁ Z₂

/-- Block-diagonal factorization of `siegelThetaCosetTuple`. -/
theorem siegelThetaCosetTuple_fromBlocks (L : Submodule ℤ E) [DiscreteTopology L]
    {Z₁ : Matrix n n ℂ} {Z₂ : Matrix m m ℂ}
    (h₁ : (Z₁.map Complex.im).PosDef) (h₂ : (Z₂.map Complex.im).PosDef)
    (γ₁ : n → ZLattice.DiscriminantGroup L) (γ₂ : m → ZLattice.DiscriminantGroup L) :
    siegelThetaCosetTuple L (Sum.elim γ₁ γ₂) (Matrix.fromBlocks Z₁ 0 0 Z₂) =
      siegelThetaCosetTuple L γ₁ Z₁ * siegelThetaCosetTuple L γ₂ Z₂ := by
  have hsum : (fun i : n ⊕ m ↦ ((Quotient.out (Sum.elim γ₁ γ₂ i) : ZLattice.dual L) : E)) =
      Sum.elim (fun i ↦ ((Quotient.out (γ₁ i) : ZLattice.dual L) : E))
        (fun j ↦ ((Quotient.out (γ₂ j) : ZLattice.dual L) : E)) := by
    funext k
    cases k <;> rfl
  rw [siegelThetaCosetTuple, hsum, siegelThetaShift_fromBlocks L _ _ h₁ h₂]
  rfl

/-- **Block-diagonal factorization of `siegelThetaVec`**:
`Θ_L^{(n ⊕ m)}(diag(Z₁, Z₂))(a₁ ⊕ a₂) = Θ_L^{(n)}(Z₁)(a₁) · Θ_L^{(m)}(Z₂)(a₂)`. -/
theorem siegelThetaVec_fromBlocks {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L) {Z₁ : Matrix n n ℂ} {Z₂ : Matrix m m ℂ}
    (h₁ : (Z₁.map Complex.im).PosDef) (h₂ : (Z₂.map Complex.im).PosDef)
    (a₁ : n → latticeModule hEven) (a₂ : m → latticeModule hEven) :
    siegelThetaVec hEven (Matrix.fromBlocks Z₁ 0 0 Z₂) (Sum.elim a₁ a₂) =
      siegelThetaVec hEven Z₁ a₁ * siegelThetaVec hEven Z₂ a₂ := by
  have hsum : (fun i : n ⊕ m ↦ (latticeEquiv hEven).symm (Sum.elim a₁ a₂ i)) =
      Sum.elim (fun i ↦ (latticeEquiv hEven).symm (a₁ i))
        (fun j ↦ (latticeEquiv hEven).symm (a₂ j)) := by
    funext k
    cases k <;> rfl
  rw [siegelThetaVec, hsum, siegelThetaCosetTuple_fromBlocks L h₁ h₂]
  rfl

/-- In genus `1` at `Siegel.itPt t`, the shifted theta term of `x` is
`exp(-π t ‖v 0 + x 0‖²)`. -/
theorem thetaShiftTerm_itPt {L : Submodule ℤ E} (v : Fin 1 → E) (x : Fin 1 → L) (t : ℝ) :
    thetaShiftTerm v x (Siegel.itPt t) =
      (Real.exp (-(π * t * ‖v 0 + ((x 0 : L) : E)‖ ^ 2)) : ℂ) := by
  rw [thetaShiftTerm, Complex.ofReal_exp]
  congr 1
  simp only [Matrix.trace, Matrix.mul_apply, Matrix.diag_apply, Siegel.itPt, Siegel.cx,
    Matrix.map_apply, Matrix.smul_apply, Finset.univ_unique, Finset.sum_singleton,
    gramShift_apply, real_inner_self_eq_norm_sq, Matrix.one_apply_eq, smul_eq_mul,
    Fin.default_eq_zero]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- For any `v ∉ L`, `Θ_{v + L}^{(1)}(i · max(t, 1)) → 0` as `t → ∞`: every lattice shift
`v + x 0` is non-zero, so every term decays exponentially. -/
theorem tendsto_siegelThetaShift_itPt_of_not_mem (L : Submodule ℤ E) [DiscreteTopology L]
    {v : E} (hv : v ∉ L) :
    Tendsto (fun t : ℝ ↦ siegelThetaShift (n := Fin 1) L (fun _ ↦ v) (Siegel.itPt (max t 1)))
      atTop (𝓝 0) := by
  have hzero : (0 : ℂ) = ∑' _ : Fin 1 → L, (0 : ℂ) := tsum_zero.symm
  rw [hzero]
  refine tendsto_tsum_of_dominated_convergence
    (summable_norm_thetaShiftTerm L (fun _ : Fin 1 ↦ v) (Siegel.isSiegel_itPt one_pos).2)
    (fun x ↦ ?_) ?_
  · simp_rw [thetaShiftTerm_itPt]
    have hx0 : v + ((x 0 : L) : E) ≠ 0 := by
      intro h
      have hv_eq : v = -((x 0 : L) : E) := eq_neg_of_add_eq_zero_left h
      exact hv (hv_eq ▸ L.neg_mem (x 0).2)
    have hpos : 0 < ‖v + ((x 0 : L) : E)‖ ^ 2 := by positivity
    have hmax : Tendsto (fun t : ℝ ↦ max t 1) atTop atTop :=
      tendsto_atTop_mono (fun t ↦ le_max_left t 1) tendsto_id
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(π * max t 1 * ‖v + ((x 0 : L) : E)‖ ^ 2)))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      have := (hmax.const_mul_atTop Real.pi_pos).atTop_mul_const hpos
      simpa [mul_assoc] using this
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hexp
    rw [Complex.ofReal_zero] at hc
    exact hc
  · filter_upwards [eventually_ge_atTop 1] with t ht x
    rw [thetaShiftTerm_itPt, thetaShiftTerm_itPt, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      max_eq_left ht]
    refine Real.exp_le_exp.2 ?_
    have hsq : 0 ≤ ‖v + ((x 0 : L) : E)‖ ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 ht)) hsq]

open Classical in
/-- **Boundary limit of genus-1 coset theta series at `i t`**: for any discrete lattice `L` and
`γ : DiscriminantGroup L`, `Θ_γ^{(1)}(i · max(t, 1)) → (if γ = 0 then 1 else 0)` as `t → ∞`. -/
theorem tendsto_siegelThetaCosetTuple_itPt (L : Submodule ℤ E) [DiscreteTopology L]
    (γ : ZLattice.DiscriminantGroup L) :
    Tendsto (fun t : ℝ ↦ siegelThetaCosetTuple (n := Fin 1) L (fun _ ↦ γ) (Siegel.itPt (max t 1)))
      atTop (𝓝 (if γ = 0 then 1 else 0)) := by
  by_cases hγ : γ = 0
  · subst hγ
    simp only [↓reduceIte]
    have heq : (fun t : ℝ ↦ siegelThetaCosetTuple (n := Fin 1) L 0 (Siegel.itPt (max t 1))) =
        fun t : ℝ ↦ Siegel.siegelTheta L (Siegel.itPt (max t 1)) :=
      funext fun _ ↦ siegelThetaCosetTuple_zero L _
    change Tendsto (fun t : ℝ ↦ siegelThetaCosetTuple (n := Fin 1) L 0 (Siegel.itPt (max t 1)))
      atTop (𝓝 1)
    rw [heq]
    exact Siegel.tendsto_siegelTheta_itPt L
  · simp only [hγ, ↓reduceIte]
    have hv : ((Quotient.out γ : ZLattice.dual L) : E) ∉ L := by
      rw [← ZLattice.discriminantGroup_mk_eq_zero_iff, Submodule.Quotient.mk_out]
      exact hγ
    exact tendsto_siegelThetaShift_itPt_of_not_mem L hv

open Classical in
/-- **All-rank genus-1 cusp limit of `siegelThetaVec`**: for *any* even Euclidean lattice `L`
(any rank, odd or even, and any discriminant) and *any* `b : latticeModule hEven`,
`Θ_L^{(1)}(i · max(t, 1))(b) → (if b = 0 then 1 else 0)` as `t → ∞`. -/
theorem tendsto_siegelThetaVec_itPt {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L) (b : latticeModule hEven) :
    Tendsto (fun t : ℝ ↦ siegelThetaVec (n := Fin 1) hEven (Siegel.itPt (max t 1)) (fun _ ↦ b))
      atTop (𝓝 (if b = 0 then 1 else 0)) := by
  have hb : ((latticeEquiv hEven).symm b = 0) ↔ (b = 0) :=
    AddEquiv.map_eq_zero_iff (latticeEquiv hEven).symm
  simpa only [siegelThetaVec, hb] using
    tendsto_siegelThetaCosetTuple_itPt L ((latticeEquiv hEven).symm b)

open Classical in
/-- **Vector-valued Siegel `Φ`-pinching theorem**: for *any* even Euclidean lattice `L` of *any*
rank (odd or even), `Z ∈ ℍ_n`, `a : n → latticeModule hEven`, and boundary coset
`b : latticeModule hEven`,
`Θ_L^{(n ⊕ Fin 1)}(pinch Z t)(a ⊕ b) → (if b = 0 then Θ_L^{(n)}(Z)(a) else 0)` as `t → ∞`. -/
theorem tendsto_siegelThetaVec_pinch {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L) (Z : Siegel.SiegelUpperHalfSpace n)
    (a : n → latticeModule hEven) (b : latticeModule hEven) :
    Tendsto
      (fun t : ℝ ↦ siegelThetaVec (n := n ⊕ Fin 1) hEven (Siegel.pinch Z t).1
        (Sum.elim a (fun _ ↦ b)))
      atTop (𝓝 (if b = 0 then siegelThetaVec hEven Z.1 a else 0)) := by
  have hsplit : ∀ t : ℝ,
      siegelThetaVec (n := n ⊕ Fin 1) hEven (Siegel.pinch Z t).1 (Sum.elim a (fun _ ↦ b)) =
        siegelThetaVec hEven Z.1 a *
          siegelThetaVec (n := Fin 1) hEven (Siegel.itPt (max t 1)) (fun _ ↦ b) :=
    fun t ↦ siegelThetaVec_fromBlocks hEven Z.2.2
      (Siegel.isSiegel_itPt (lt_of_lt_of_le one_pos (le_max_right t 1))).2 a (fun _ ↦ b)
  simp_rw [hsplit]
  have hlim := (tendsto_siegelThetaVec_itPt hEven b).const_mul (siegelThetaVec hEven Z.1 a)
  have hval : siegelThetaVec hEven Z.1 a * (if b = 0 then (1 : ℂ) else 0) =
      if b = 0 then siegelThetaVec hEven Z.1 a else 0 := by
    split_ifs <;> simp
  rwa [hval] at hlim

/-- **Corollary (`b = 0`)**: Siegel's `Φ`-operator lowers `Θ_L^{(n ⊕ Fin 1)}` to `Θ_L^{(n)}` on
every coset tuple `a : n → latticeModule hEven`. -/
theorem tendsto_siegelThetaVec_pinch_zero {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L) (Z : Siegel.SiegelUpperHalfSpace n)
    (a : n → latticeModule hEven) :
    Tendsto
      (fun t : ℝ ↦ siegelThetaVec (n := n ⊕ Fin 1) hEven (Siegel.pinch Z t).1 (Sum.elim a 0))
      atTop (𝓝 (siegelThetaVec hEven Z.1 a)) := by
  have h0 : (0 : Fin 1 → latticeModule hEven) = fun _ ↦ 0 := rfl
  rw [h0]
  simpa using tendsto_siegelThetaVec_pinch hEven Z a 0

/-- **Corollary (`b ≠ 0`)**: every non-zero boundary coset `b ≠ 0` vanishes at the Siegel cusp
`t → ∞`. -/
theorem tendsto_siegelThetaVec_pinch_ne_zero {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (hEven : ZLattice.IsEven L) (Z : Siegel.SiegelUpperHalfSpace n)
    (a : n → latticeModule hEven) {b : latticeModule hEven} (hb : b ≠ 0) :
    Tendsto
      (fun t : ℝ ↦ siegelThetaVec (n := n ⊕ Fin 1) hEven (Siegel.pinch Z t).1
        (Sum.elim a (fun _ ↦ b)))
      atTop (𝓝 0) := by
  simpa [hb] using tendsto_siegelThetaVec_pinch hEven Z a b

/-- **The `ℕ`-indexed vector-valued Siegel theta tower** across `Siegel.tower g` (`g : ℕ`). -/
noncomputable def siegelThetaTower {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L) (g : ℕ) (Z : Siegel.SiegelUpperHalfSpace (Siegel.tower g)) :
    (Siegel.tower g → latticeModule hEven) → ℂ :=
  siegelThetaVec hEven Z.1

open Classical in
/-- **Tower compatibility under Siegel pinching** for all genera `g : ℕ`. -/
theorem tendsto_siegelThetaTower_pinch {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hEven : ZLattice.IsEven L) (g : ℕ) (Z : Siegel.SiegelUpperHalfSpace (Siegel.tower g))
    (a : Siegel.tower g → latticeModule hEven) (b : latticeModule hEven) :
    Tendsto
      (fun t : ℝ ↦ siegelThetaTower hEven (g + 1) (Siegel.pinch Z t) (Sum.elim a (fun _ ↦ b)))
      atTop (𝓝 (if b = 0 then siegelThetaTower hEven g Z a else 0)) :=
  tendsto_siegelThetaVec_pinch hEven Z a b

/-! ### Universal All-Rank, All-Level Genus-of-Birth Theorems -/

/-- All-rank, all-level pinching limit of the scalar Siegel theta series (`a = 0`): for *any*
discrete lattice `L` (no unimodularity or even-rank hypothesis),
`Θ_L^{(n ⊕ Fin 1)}(pinch Z t) → Θ_L^{(n)}(Z)` as `t → ∞`. -/
theorem tendsto_siegelTheta_pinch (L : Submodule ℤ E) [DiscreteTopology L]
    (Z : Siegel.SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ Siegel.siegelTheta L (Siegel.pinch Z t).1)
      atTop (𝓝 (Siegel.siegelTheta L Z.1)) := by
  have hsplit : ∀ t : ℝ,
      Siegel.siegelTheta L (Siegel.pinch Z t).1 =
        Siegel.siegelTheta L Z.1 * Siegel.siegelTheta L (Siegel.itPt (max t 1)) :=
    fun t ↦ Siegel.siegelTheta_fromBlocks L Z.2.2
      (Siegel.isSiegel_itPt (lt_of_lt_of_le one_pos (le_max_right t 1))).2
  simp_rw [hsplit]
  simpa using (Siegel.tendsto_siegelTheta_itPt L).const_mul (Siegel.siegelTheta L Z.1)

section TwoLattices

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- **Universal descent of theta agreement (`n ⊕ Fin 1 ⟹ n`)**: for *any* two discrete Euclidean
lattices `L₁, L₂` (of any ranks, odd or even, and any discriminants/levels), agreement of
`siegelTheta` on `ℍ_{n ⊕ Fin 1}` implies agreement on `ℍ_n`. -/
theorem siegelTheta_eq_of_eq_succ (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂]
    (h : ∀ W : Siegel.SiegelUpperHalfSpace (n ⊕ Fin 1),
      Siegel.siegelTheta L₁ W.1 = Siegel.siegelTheta L₂ W.1) :
    ∀ Z : Siegel.SiegelUpperHalfSpace n,
      Siegel.siegelTheta L₁ Z.1 = Siegel.siegelTheta L₂ Z.1 := by
  intro Z
  have h₁ := tendsto_siegelTheta_pinch L₁ Z
  have h₂ := tendsto_siegelTheta_pinch L₂ Z
  have hfun : (fun t : ℝ ↦ Siegel.siegelTheta L₁ (Siegel.pinch Z t).1) =
      fun t : ℝ ↦ Siegel.siegelTheta L₂ (Siegel.pinch Z t).1 :=
    funext fun t ↦ h (Siegel.pinch Z t)
  rw [hfun] at h₁
  exact tendsto_nhds_unique h₁ h₂

/-- **Universal tower initial-segment theorem (`g ≤ g'`)**: if `siegelTheta L₁` and
`siegelTheta L₂` agree at genus `g'`, they agree at every genus `g ≤ g'`. -/
theorem siegelTheta_tower_eq_of_le (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] {g g' : ℕ} (hgg' : g ≤ g')
    (h : ∀ Z : Siegel.SiegelUpperHalfSpace (Siegel.tower g'),
      Siegel.siegelTheta L₁ Z.1 = Siegel.siegelTheta L₂ Z.1) :
    ∀ Z : Siegel.SiegelUpperHalfSpace (Siegel.tower g),
      Siegel.siegelTheta L₁ Z.1 = Siegel.siegelTheta L₂ Z.1 := by
  induction hgg' with
  | refl => exact h
  | @step m _ ih => exact ih (siegelTheta_eq_of_eq_succ (n := Siegel.tower m) L₁ L₂ h)

/-- **Universal genus-of-birth cusp criterion**: for *any* two discrete Euclidean lattices `L₁, L₂`
(any ranks, odd or even, any levels/discriminants), the theta difference in degree `n ⊕ Fin 1`
vanishes along every Siegel pinch `t → ∞` if and only if `siegelTheta L₁` and `siegelTheta L₂`
agree identically on `ℍ_n`. -/
theorem tendsto_siegelThetaDiff_pinch_zero_iff (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] :
    (∀ Z : Siegel.SiegelUpperHalfSpace n,
      Tendsto (fun t : ℝ ↦ Siegel.siegelTheta L₁ (Siegel.pinch Z t).1 -
        Siegel.siegelTheta L₂ (Siegel.pinch Z t).1) atTop (𝓝 0)) ↔
      ∀ Z : Siegel.SiegelUpperHalfSpace n,
        Siegel.siegelTheta L₁ Z.1 = Siegel.siegelTheta L₂ Z.1 := by
  constructor
  · intro h Z
    have hdiff := (tendsto_siegelTheta_pinch L₁ Z).sub (tendsto_siegelTheta_pinch L₂ Z)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff (h Z))
  · intro h Z
    have hdiff := (tendsto_siegelTheta_pinch L₁ Z).sub (tendsto_siegelTheta_pinch L₂ Z)
    simpa only [h Z, sub_self] using hdiff

end TwoLattices

end PhiTowerAndGenusOfBirth

/-! ## 4. All-Genera Cauchy Direct-Sum Orthogonality on Vector-Valued Theta Series -/

section CauchyOrthSum

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- The orthogonal direct sum of two even lattices is even. -/
theorem isEven_orthSum {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    (hEven₁ : ZLattice.IsEven L₁) (hEven₂ : ZLattice.IsEven L₂) :
    ZLattice.IsEven (ZLattice.orthSum L₁ L₂) :=
  ZLattice.isEven_orthSum_iff.mpr ⟨hEven₁, hEven₂⟩

/-- **Canonical quadratic-module isometry of an orthogonal direct sum**:
`(latticeModule hEven₁).prod (latticeModule hEven₂) ≃ latticeModule (isEven_orthSum hEven₁ hEven₂)`
for any two even Euclidean lattices `L₁, L₂` of arbitrary ranks and discriminants. -/
noncomputable def orthSumLatticeIsometry
    {L₁ : Submodule ℤ E₁} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    {L₂ : Submodule ℤ E₂} [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hEven₁ : ZLattice.IsEven L₁) (hEven₂ : ZLattice.IsEven L₂) :
    FiniteQuadraticModule.Isometry
      ((latticeModule hEven₁).prod (latticeModule hEven₂))
      (latticeModule (isEven_orthSum hEven₁ hEven₂)) where
  toLinearEquiv :=
    (((latticeEquiv hEven₁).symm.toIntLinearEquiv.prodCongr
        (latticeEquiv hEven₂).symm.toIntLinearEquiv).trans
      (ZLattice.discriminantGroupOrthSumEquiv L₁ L₂).symm).trans
      (latticeEquiv (isEven_orthSum hEven₁ hEven₂)).toIntLinearEquiv
  map_app' p := by
    have hinj : Function.Injective TauCeti.expCircle :=
      AddChar.injective_iff.mpr fun _ ↦ TauCeti.expCircle_eq_one_iff.mp
    apply hinj
    change TauCeti.expCircle ((latticeModule (isEven_orthSum hEven₁ hEven₂)).quadratic
        (latticeEquiv (isEven_orthSum hEven₁ hEven₂)
          ((ZLattice.discriminantGroupOrthSumEquiv L₁ L₂).symm
            ((latticeEquiv hEven₁).symm p.1, (latticeEquiv hEven₂).symm p.2)))) =
      TauCeti.expCircle ((latticeModule hEven₁).quadratic p.1 +
        (latticeModule hEven₂).quadratic p.2)
    rw [← discriminantQuadraticChar_eq,
      ZLattice.IsEven.discriminantQuadraticChar_orthSum (isEven_orthSum hEven₁ hEven₂),
      LinearEquiv.apply_symm_apply, AddChar.map_add_eq_mul,
      discriminantQuadraticChar_eq hEven₁, discriminantQuadraticChar_eq hEven₂,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- **All-genera shifted Siegel theta factorization on `ZLattice.orthSum`**. -/
theorem siegelThetaShift_orthSum (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂]
    (v₁ : n → E₁) (v₂ : n → E₂) {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    siegelThetaShift (ZLattice.orthSum L₁ L₂) (fun i ↦ WithLp.toLp 2 (v₁ i, v₂ i)) Z =
      siegelThetaShift L₁ v₁ Z * siegelThetaShift L₂ v₂ Z := by
  unfold siegelThetaShift
  let e : (n → L₁) × (n → L₂) ≃ (n → ZLattice.orthSum L₁ L₂) :=
    (Equiv.arrowProdEquivProdArrow n (fun _ ↦ L₁) (fun _ ↦ L₂)).symm.trans
      (Equiv.piCongrRight fun _ ↦ (ZLattice.orthSumEquivProd L₁ L₂).symm.toEquiv)
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_thetaShiftTerm L₁ v₁ hZ)
      (summable_norm_thetaShiftTerm L₂ v₂ hZ), ← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hG : gramShift (fun i ↦ WithLp.toLp 2 (v₁ i, v₂ i)) (e p) =
      gramShift v₁ p.1 + gramShift v₂ p.2 := by
    ext i j
    simp [gramShift, e, WithLp.prod_inner_apply]
  rw [thetaShiftTerm, thetaShiftTerm, thetaShiftTerm, hG, Siegel.cx_add, Matrix.add_mul,
    Matrix.trace_add, mul_add, Complex.exp_add]

/-- **All-genera discriminant-coset Siegel theta factorization on `ZLattice.orthSum`**. -/
theorem siegelThetaCosetTuple_orthSum (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂]
    (γ₁ : n → ZLattice.DiscriminantGroup L₁) (γ₂ : n → ZLattice.DiscriminantGroup L₂)
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    siegelThetaCosetTuple (ZLattice.orthSum L₁ L₂)
        (fun i ↦ (ZLattice.discriminantGroupOrthSumEquiv L₁ L₂).symm (γ₁ i, γ₂ i)) Z =
      siegelThetaCosetTuple L₁ γ₁ Z * siegelThetaCosetTuple L₂ γ₂ Z := by
  let x₁ : n → ZLattice.dual L₁ := fun i ↦ Quotient.out (γ₁ i)
  let x₂ : n → ZLattice.dual L₂ := fun i ↦ Quotient.out (γ₂ i)
  let x₁₂ : n → ZLattice.dual (ZLattice.orthSum L₁ L₂) :=
    fun i ↦ (ZLattice.dualOrthSumEquiv L₁ L₂).symm (x₁ i, x₂ i)
  have hmk : (fun i ↦ (ZLattice.discriminantGroupOrthSumEquiv L₁ L₂).symm (γ₁ i, γ₂ i)) =
      fun i ↦ Submodule.Quotient.mk (x₁₂ i) := by
    funext i
    apply (ZLattice.discriminantGroupOrthSumEquiv L₁ L₂).injective
    rw [LinearEquiv.apply_symm_apply, ZLattice.discriminantGroupOrthSumEquiv_mk,
      LinearEquiv.apply_symm_apply]
    exact Prod.ext (Submodule.Quotient.mk_out (γ₁ i)).symm
      (Submodule.Quotient.mk_out (γ₂ i)).symm
  rw [hmk, siegelThetaCosetTuple_mk]
  have hcoe : (fun i ↦ (x₁₂ i : WithLp 2 (E₁ × E₂))) =
      fun i ↦ WithLp.toLp 2 ((x₁ i : E₁), (x₂ i : E₂)) := by
    funext i
    exact ZLattice.coe_dualOrthSumEquiv_symm_apply L₁ L₂ (x₁ i, x₂ i)
  rw [hcoe, siegelThetaShift_orthSum L₁ L₂ _ _ hZ]
  rfl

/-- **All-genera Cauchy direct-sum orthogonality on vector-valued Siegel theta series**:
`Θ_{L₁ ⊕ L₂}^{(n)}(Z)(a₁ ⊕ a₂) = Θ_{L₁}^{(n)}(Z)(a₁) · Θ_{L₂}^{(n)}(Z)(a₂)`
for every `(Z.map Complex.im).PosDef`, every genus `n`, and any two even Euclidean lattices
`L₁, L₂` of arbitrary ranks (odd or even) and arbitrary discriminants. -/
theorem siegelThetaVec_orthSum
    {L₁ : Submodule ℤ E₁} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    {L₂ : Submodule ℤ E₂} [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hEven₁ : ZLattice.IsEven L₁) (hEven₂ : ZLattice.IsEven L₂)
    (a₁ : n → latticeModule hEven₁) (a₂ : n → latticeModule hEven₂)
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    siegelThetaVec (isEven_orthSum hEven₁ hEven₂) Z
        (fun i ↦ orthSumLatticeIsometry hEven₁ hEven₂ (a₁ i, a₂ i)) =
      siegelThetaVec hEven₁ Z a₁ * siegelThetaVec hEven₂ Z a₂ := by
  have hsymm : (fun i ↦ (latticeEquiv (isEven_orthSum hEven₁ hEven₂)).symm
        (orthSumLatticeIsometry hEven₁ hEven₂ (a₁ i, a₂ i))) =
      fun i ↦ (ZLattice.discriminantGroupOrthSumEquiv L₁ L₂).symm
        ((latticeEquiv hEven₁).symm (a₁ i), (latticeEquiv hEven₂).symm (a₂ i)) := by
    funext i
    change (latticeEquiv (isEven_orthSum hEven₁ hEven₂)).symm
        (latticeEquiv (isEven_orthSum hEven₁ hEven₂) _) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  rw [siegelThetaVec, hsymm, siegelThetaCosetTuple_orthSum L₁ L₂ _ _ hZ]
  rfl

end CauchyOrthSum

/-! ## 5. All-Genera Symplectic Metaplectic Generator Laws (`gT`, `gU`, `gJ`) & Howe Dual Pair -/

section SymplecticGeneratorsAndHowe

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem addChar_zsmul {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) (m : ℤ) (x : G) :
    ψ (m • x) = ψ x ^ m := by
  have hinv (y : G) : ψ (-y) = (ψ y)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one])
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [natCast_zsmul, AddChar.map_nsmul_eq_pow, zpow_natCast]
  · rw [neg_zsmul, hinv, natCast_zsmul, AddChar.map_nsmul_eq_pow, _root_.zpow_neg, zpow_natCast]

private theorem addChar_sum {G ι : Type*} [AddCommGroup G] (ψ : AddChar G ℂ)
    (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

/-! ### 5A. Symplectic Translation `weilTSiegel` (`gT`) -/

/-- The `ℚ/ℤ`-valued quadratic phase of a tuple `a : n → A` weighted by an integral matrix `S`:
`∑_i S_{ii} q(a_i) + ∑_{e(i) < e(j)} S_{ij} b(a_i, a_j)`. For symmetric `S`, its exponential
`e(weilTPhase A S a)` is `exp(π i · ∑_{i, j} S_{ij} ⟪γ_i, γ_j⟫)` independently of any ordering. -/
noncomputable def weilTPhase (A : FiniteQuadraticModule) (S : Matrix n n ℤ) (a : n → A) :
    AddCircle (1 : ℚ) :=
  let e := Fintype.equivFin n
  (∑ i : n, S i i • A.quadratic (a i)) +
    ∑ i : n, ∑ j : n with e i < e j,
      S i j • A.toFiniteBilinearModule.pairing (a i) (a j)

/-- **Genus-`n` symplectic translation operator `weilTSiegel A S`** on `ℂ[Aⁿ]`. -/
noncomputable def weilTSiegel (A : FiniteQuadraticModule) (S : Matrix n n ℤ) :
    ((n → A) → ℂ) →ₗ[ℂ] ((n → A) → ℂ) :=
  LinearMap.pi fun a ↦ TauCeti.expCircle (weilTPhase A S a) • LinearMap.proj a

@[simp]
theorem weilTSiegel_apply (A : FiniteQuadraticModule) (S : Matrix n n ℤ)
    (f : (n → A) → ℂ) (a : n → A) :
    weilTSiegel A S f a = TauCeti.expCircle (weilTPhase A S a) * f a := rfl

theorem weilTPhase_zero (A : FiniteQuadraticModule) (a : n → A) :
    weilTPhase A (0 : Matrix n n ℤ) a = 0 := by
  simp [weilTPhase]

@[simp]
theorem weilTSiegel_zero (A : FiniteQuadraticModule) :
    weilTSiegel A (0 : Matrix n n ℤ) = LinearMap.id := by
  ext f a
  simp [weilTPhase_zero]

theorem weilTPhase_add (A : FiniteQuadraticModule) (S₁ S₂ : Matrix n n ℤ) (a : n → A) :
    weilTPhase A (S₁ + S₂) a = weilTPhase A S₁ a + weilTPhase A S₂ a := by
  simp only [weilTPhase, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- **Additivity of symplectic translation**:
`weilTSiegel A (S₁ + S₂) = weilTSiegel A S₁ ∘ₗ weilTSiegel A S₂`. -/
theorem weilTSiegel_add (A : FiniteQuadraticModule) (S₁ S₂ : Matrix n n ℤ) :
    weilTSiegel A (S₁ + S₂) = weilTSiegel A S₁ ∘ₗ weilTSiegel A S₂ := by
  ext f a
  simp only [LinearMap.comp_apply, weilTSiegel_apply, weilTPhase_add, AddChar.map_add_eq_mul,
    mul_assoc]

/-- In genus `1` at `S = 1`, `weilTSiegel` recovers `WeilOwn.weilT`. -/
theorem weilTSiegel_m1_one (A : FiniteQuadraticModule) (f : (Fin 1 → A) → ℂ) (a : A) :
    weilTSiegel (n := Fin 1) A 1 f (fun _ ↦ a) =
      WeilOwn.weilT A (fun b ↦ f (fun _ ↦ b)) a := by
  rw [weilTSiegel_apply, WeilOwn.weilT_apply]
  congr 1
  simp [weilTPhase, Finset.filter_singleton]

private theorem sum_symm_eq_diag_add_two_mul_lt (F : n → n → ℂ) (hF : ∀ i j, F i j = F j i) :
    (∑ i : n, ∑ j : n, F i j) =
      (∑ i : n, F i i) +
        2 * ∑ i : n, ∑ j : n with Fintype.equivFin n i < Fintype.equivFin n j, F i j := by
  let e := Fintype.equivFin n
  have hpt (i j : n) :
      F i j = (if i = j then F i j else 0) +
        (if e i < e j then F i j else 0) +
        (if e j < e i then F i j else 0) := by
    rcases lt_trichotomy (e i) (e j) with hlt | heq | hgt
    · have hij : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hlt)
      simp [hij, hlt, lt_asymm hlt]
    · have hij : i = j := e.injective heq
      subst hij
      simp
    · have hij : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hgt)
      simp [hij, hgt, lt_asymm hgt]
  conv_lhs => enter [2, i, 2, j]; rw [hpt i j]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ i : n, ∑ j : n, if i = j then F i j else 0) = ∑ i : n, F i i := by simp
  have hlt1 : (∑ i : n, ∑ j : n, if e i < e j then F i j else 0) =
      ∑ i : n, ∑ j : n with e i < e j, F i j := by
    simp [Finset.sum_filter]
  have hlt2 : (∑ i : n, ∑ j : n, if e j < e i then F i j else 0) =
      ∑ i : n, ∑ j : n with e i < e j, F i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ hF i j
  rw [hdiag, hlt1, hlt2, add_assoc, ← two_mul]

section TranslationTheta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **All-genera, all-rank symplectic translation law (`gT`)**: for *every* even Euclidean lattice
`L` of *any* rank (odd or even), *every* complex matrix `Z : Matrix n n ℂ`, and *every* symmetric
integral matrix `S : Matrix n n ℤ`,
`Θ_L^{(n)}(Z + S) = weilTSiegel (latticeModule hEven) S (Θ_L^{(n)}(Z))`. -/
theorem siegelThetaVec_add_int (hEven : ZLattice.IsEven L) (Z : Matrix n n ℂ)
    {S : Matrix n n ℤ} (hS : S.IsSymm) :
    siegelThetaVec hEven (Z + Siegel.ci S) =
      weilTSiegel (latticeModule hEven) S (siegelThetaVec hEven Z) := by
  funext a
  rw [weilTSiegel_apply]
  unfold siegelThetaVec siegelThetaCosetTuple siegelThetaShift
  rw [← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  let γ : n → ZLattice.dual L := fun i ↦ Quotient.out ((latticeEquiv hEven).symm (a i))
  have hle : L ≤ ZLattice.dual L := ZLattice.isIntegral_iff_le_dual.mp hEven.isIntegral
  let δ : n → ZLattice.dual L := fun i ↦ γ i + ⟨(x i : E), hle (x i).2⟩
  have hδ_coe (i : n) : (δ i : E) = (γ i : E) + (x i : E) := rfl
  have hδ_class (i : n) : latticeEquiv hEven (Submodule.Quotient.mk (δ i)) = a i := by
    have hx0 : (Submodule.Quotient.mk (⟨(x i : E), hle (x i).2⟩ : ZLattice.dual L) :
        ZLattice.DiscriminantGroup L) = 0 :=
      (ZLattice.discriminantGroup_mk_eq_zero_iff _).mpr (x i).2
    rw [Submodule.Quotient.mk_add, hx0, add_zero, Submodule.Quotient.mk_out,
      AddEquiv.apply_symm_apply]
  rw [thetaShiftTerm, thetaShiftTerm, Matrix.mul_add, Matrix.trace_add, mul_add, Complex.exp_add,
    mul_comm]
  congr 1
  have htr : (Siegel.cx (gramShift (fun i ↦ (γ i : E)) x) * Siegel.ci S).trace =
      ∑ i : n, ∑ j : n, (S i j : ℂ) * (⟪(δ i : E), (δ j : E)⟫ : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Siegel.cx, Siegel.ci,
      Matrix.map_apply, gramShift_apply, ← hδ_coe]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS.apply j i, mul_comm]
  have hsym : ∀ i j : n,
      (S i j : ℂ) * (⟪(δ i : E), (δ j : E)⟫ : ℂ) =
        (S j i : ℂ) * (⟪(δ j : E), (δ i : E)⟫ : ℂ) :=
    fun i j ↦ by rw [hS.apply i j, real_inner_comm]
  rw [htr, sum_symm_eq_diag_add_two_mul_lt _ hsym, mul_add, Complex.exp_add]
  rw [weilTPhase, AddChar.map_add_eq_mul]
  congr 1
  · rw [Finset.mul_sum, Complex.exp_sum, addChar_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [real_inner_self_eq_norm_sq,
      show π * I * ((S i i : ℂ) * ((‖(δ i : E)‖ ^ 2 : ℝ) : ℂ)) =
        (S i i : ℤ) * (π * I * (‖(δ i : E)‖ ^ 2 : ℝ)) by ring,
      Complex.exp_intCast_mul, ← hEven.discriminantQuadraticChar_mk (δ i),
      discriminantQuadraticChar_eq, hδ_class, addChar_zsmul]
  · rw [← mul_assoc, Finset.mul_sum, Complex.exp_sum, addChar_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.exp_sum, addChar_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show π * I * 2 * ((S i j : ℂ) * (⟪(δ i : E), (δ j : E)⟫ : ℂ)) =
        (S i j : ℤ) * (2 * π * I * (⟪(δ i : E), (δ j : E)⟫ : ℝ)) by ring,
      Complex.exp_intCast_mul, ← hEven.isIntegral.discriminantPairingChar_mk_mk (δ i) (δ j),
      discriminantPairingChar_eq, hδ_class, hδ_class, addChar_zsmul]

/-- Symplectic generator `Siegel.gT` action on `siegelThetaVec` on `ℍ_n`. -/
theorem siegelThetaVec_gT (hEven : ZLattice.IsEven L) (S : Matrix n n ℤ) (hS : S.IsSymm)
    (Z : Siegel.SiegelUpperHalfSpace n) :
    siegelThetaVec hEven (Siegel.ofInt (Siegel.gT S hS) • Z).1 =
      weilTSiegel (latticeModule hEven) S (siegelThetaVec hEven Z.1) := by
  have hden : Siegel.den (Siegel.ofInt (Siegel.gT S hS)).1 Z.1 = 1 := by
    rw [Siegel.gT, Siegel.den_ofInt_fromBlocks]; simp
  have hnum : Siegel.num (Siegel.ofInt (Siegel.gT S hS)).1 Z.1 = Z.1 + Siegel.ci S := by
    rw [Siegel.gT, Siegel.num_ofInt_fromBlocks]; simp
  rw [Siegel.smul_val, Siegel.act, hden, hnum, inv_one, Matrix.mul_one]
  exact siegelThetaVec_add_int hEven Z.1 hS

end TranslationTheta

/-! ### 5B. `GL(n, ℤ)` Basis Change `weilUSiegel` (`gU`) -/

/-- Right-action of an integral matrix `U : Matrix n n ℤ` on `n`-tuples `a : n → M`:
`(tupleAct a U)_j = ∑_i U_{ij} • a_i`. -/
def tupleAct {M : Type*} [AddCommMonoid M] [Module ℤ M] (a : n → M) (U : Matrix n n ℤ) : n → M :=
  fun j ↦ ∑ i, U i j • a i

theorem tupleAct_mul {M : Type*} [AddCommGroup M] (a : n → M) (U V : Matrix n n ℤ) :
    tupleAct (tupleAct a U) V = tupleAct a (U * V) := by
  funext j
  simp only [tupleAct, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

theorem tupleAct_one {M : Type*} [AddCommMonoid M] [Module ℤ M] (a : n → M) :
    tupleAct a 1 = a := by
  funext j
  simp [tupleAct, Matrix.one_apply, ite_smul]

/-- **Genus-`n` `GL(n, ℤ)` basis-change operator `weilUSiegel A U`** on `ℂ[Aⁿ]`:
`(weilUSiegel A U f)(a) = f(tupleAct a U)`. -/
def weilUSiegel (A : FiniteQuadraticModule) (U : Matrix n n ℤ) :
    ((n → A) → ℂ) →ₗ[ℂ] ((n → A) → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun a ↦ tupleAct a U

@[simp]
theorem weilUSiegel_apply (A : FiniteQuadraticModule) (U : Matrix n n ℤ)
    (f : (n → A) → ℂ) (a : n → A) :
    weilUSiegel A U f a = f (tupleAct a U) := rfl

@[simp]
theorem weilUSiegel_one (A : FiniteQuadraticModule) :
    weilUSiegel A (1 : Matrix n n ℤ) = LinearMap.id := by
  ext f a
  simp [tupleAct_one]

/-- Covariant composition law: `weilUSiegel A (U * V) = weilUSiegel A U ∘ₗ weilUSiegel A V`. -/
theorem weilUSiegel_mul (A : FiniteQuadraticModule) (U V : Matrix n n ℤ) :
    weilUSiegel A (U * V) = weilUSiegel A U ∘ₗ weilUSiegel A V := by
  ext f a
  simp [tupleAct_mul]

section BasisChangeTheta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem gramShift_tupleAct {L : Submodule ℤ E} (v : n → E) (x : n → L) (U : Matrix n n ℤ) :
    gramShift (tupleAct v U) (Siegel.tupleMul x U) =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * gramShift v x * U.map (Int.cast : ℤ → ℝ) := by
  ext j l
  have hsum (k : n) :
      tupleAct v U k + ((Siegel.tupleMul x U k : L) : E) =
        ∑ i, (U i k : ℝ) • (v i + (x i : E)) := by
    simp only [tupleAct, Siegel.tupleMul, Submodule.coe_sum, Submodule.coe_smul,
      ← Finset.sum_add_distrib, ← Int.cast_smul_eq_zsmul ℝ, smul_add]
  simp only [gramShift_apply, hsum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem thetaShiftTerm_tupleAct {L : Submodule ℤ E} (v : n → E) (x : n → L)
    (U : Matrix n n ℤ) (Z : Matrix n n ℂ) :
    thetaShiftTerm (tupleAct v U) (Siegel.tupleMul x U) Z =
      thetaShiftTerm v x (Siegel.ci U * Z * (Siegel.ci U)ᵀ) := by
  rw [thetaShiftTerm, thetaShiftTerm, gramShift_tupleAct, Siegel.cx_mul, Siegel.cx_mul,
    Siegel.cx_transpose, Siegel.cx_map_intCast]
  congr 2
  rw [Siegel.ci, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Shifted degree-`n` theta series under `GL(n, ℤ)` change of basis. -/
theorem siegelThetaShift_conj_int (L : Submodule ℤ E) (v : n → E) {U V : Matrix n n ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) (Z : Matrix n n ℂ) :
    siegelThetaShift L v (Siegel.ci U * Z * (Siegel.ci U)ᵀ) =
      siegelThetaShift L (tupleAct v U) Z := by
  unfold siegelThetaShift
  have heq := (Siegel.tupleEquiv L hUV hVU).tsum_eq (fun x ↦ thetaShiftTerm (tupleAct v U) x Z)
  rw [← heq]
  exact tsum_congr fun x ↦ (thetaShiftTerm_tupleAct v x U Z).symm

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **All-genera, all-rank `GL(n, ℤ)` basis-change law (`gU`)** (pointwise form):
`Θ_L^{(n)}(U Z Uᵀ)(a) = Θ_L^{(n)}(Z)(tupleAct a U)`. -/
theorem siegelThetaVec_conj_int_apply (hEven : ZLattice.IsEven L) {U V : Matrix n n ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) (Z : Matrix n n ℂ) (a : n → latticeModule hEven) :
    siegelThetaVec hEven (Siegel.ci U * Z * (Siegel.ci U)ᵀ) a =
      siegelThetaVec hEven Z (tupleAct a U) := by
  let x : n → ZLattice.dual L := fun i ↦ Quotient.out ((latticeEquiv hEven).symm (a i))
  have hx (i : n) : Submodule.Quotient.mk (x i) = (latticeEquiv hEven).symm (a i) :=
    Submodule.Quotient.mk_out _
  have hact : (fun j ↦ (latticeEquiv hEven).symm (tupleAct a U j)) =
      fun j ↦ Submodule.Quotient.mk (tupleAct x U j) := by
    funext j
    change (latticeEquiv hEven).symm (tupleAct a U j) =
      (L.submoduleOf (ZLattice.dual L)).mkQ (tupleAct x U j)
    simp only [tupleAct, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hx i]
    rfl
  have hcoe : (fun j ↦ ((tupleAct x U j : ZLattice.dual L) : E)) =
      tupleAct (fun i ↦ (x i : E)) U := by
    funext j
    simp [tupleAct]
  rw [siegelThetaVec, siegelThetaVec, show (fun i ↦ (latticeEquiv hEven).symm (a i)) =
      fun i ↦ Submodule.Quotient.mk (x i) from funext fun i ↦ (hx i).symm,
    hact, siegelThetaCosetTuple_mk, siegelThetaCosetTuple_mk, hcoe,
    siegelThetaShift_conj_int L _ hUV hVU Z]

/-- **All-genera, all-rank `GL(n, ℤ)` basis-change law (`gU`)** (operator form):
`Θ_L^{(n)}(U Z Uᵀ) = weilUSiegel (latticeModule hEven) U (Θ_L^{(n)}(Z))`. -/
theorem siegelThetaVec_conj_int (hEven : ZLattice.IsEven L) {U V : Matrix n n ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) (Z : Matrix n n ℂ) :
    siegelThetaVec hEven (Siegel.ci U * Z * (Siegel.ci U)ᵀ) =
      weilUSiegel (latticeModule hEven) U (siegelThetaVec hEven Z) :=
  funext (siegelThetaVec_conj_int_apply hEven hUV hVU Z)

/-- Symplectic generator `Siegel.gU` action on `siegelThetaVec` on `ℍ_n`. -/
theorem siegelThetaVec_gU (hEven : ZLattice.IsEven L) {U V : Matrix n n ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) (Z : Siegel.SiegelUpperHalfSpace n) :
    siegelThetaVec hEven (Siegel.ofInt (Siegel.gU U V hVU) • Z).1 =
      weilUSiegel (latticeModule hEven) U (siegelThetaVec hEven Z.1) := by
  have hden : Siegel.den (Siegel.ofInt (Siegel.gU U V hVU)).1 Z.1 = (Siegel.ci V)ᵀ := by
    rw [Siegel.gU, Siegel.den_ofInt_fromBlocks]; simp [Siegel.ci_transpose]
  have hnum : Siegel.num (Siegel.ofInt (Siegel.gU U V hVU)).1 Z.1 = Siegel.ci U * Z.1 := by
    rw [Siegel.gU, Siegel.num_ofInt_fromBlocks]; simp
  have hinv : ((Siegel.ci V)ᵀ)⁻¹ = (Siegel.ci U)ᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.transpose_mul, ← Siegel.ci_mul, hVU, Siegel.ci_one, transpose_one]
  rw [Siegel.smul_val, Siegel.act, hden, hnum, hinv]
  exact siegelThetaVec_conj_int hEven hUV hVU Z.1

end BasisChangeTheta

/-! ### 5C. Genus-`n` Symplectic Finite Fourier Transform `weilFSiegel` & Poisson Inversion (`gJ`) -/

/-- **Genus-`n` normalized symplectic finite Fourier operator `weilFSiegel`** on `ℂ[Aⁿ]`:
`weilFSiegel A f a = |A|^{-|n|/2} • ∑_{b : n → A} (∏_{i : n} e(-b_A(a_i, b_i))) * f b`. -/
noncomputable def weilFSiegel (A : FiniteQuadraticModule) :
    ((n → A) → ℂ) →ₗ[ℂ] ((n → A) → ℂ) :=
  letI : Fintype A := Fintype.ofFinite A
  { toFun := fun f a ↦
      ((Nat.card A : ℝ) ^ (-(Fintype.card n : ℝ) / 2)) •
        ∑ b : n → A,
          (∏ i : n, TauCeti.expCircle (-A.toFiniteBilinearModule.pairing (a i) (b i))) * f b
    map_add' := fun f g ↦ by
      funext a
      simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c f ↦ by
      funext a
      simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring }

theorem weilFSiegel_apply (A : FiniteQuadraticModule) [inst : Fintype A]
    (f : (n → A) → ℂ) (a : n → A) :
    weilFSiegel A f a =
      ((Nat.card A : ℝ) ^ (-(Fintype.card n : ℝ) / 2)) •
        ∑ b : n → A,
          (∏ i : n, TauCeti.expCircle (-A.toFiniteBilinearModule.pairing (a i) (b i))) * f b := by
  have h : inst = Fintype.ofFinite A := Subsingleton.elim _ _
  subst h
  rfl

theorem rpow_neg_card_div_two_eq (A : FiniteQuadraticModule) :
    (((Nat.card A : ℝ) ^ (-(Fintype.card n : ℝ) / 2) : ℝ) : ℂ) =
      ((√(Nat.card A : ℝ) : ℂ) ^ Fintype.card n)⁻¹ := by
  have hpos : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have hexp : -(Fintype.card n : ℝ) / 2 = -((1 / 2 : ℝ) * (Fintype.card n : ℝ)) := by ring
  rw [hexp, Real.rpow_neg hpos.le, Real.rpow_mul hpos.le, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  push_cast
  rfl

/-- In genus `1` (`n = Fin 1`), `weilFSiegel A` matches `WeilOwn.weilS A`. -/
theorem weilFSiegel_m1 (A : FiniteQuadraticModule) (f : (Fin 1 → A) → ℂ) (a : A) :
    weilFSiegel (n := Fin 1) A f (fun _ ↦ a) =
      WeilOwn.weilS A (fun b ↦ f (fun _ ↦ b)) a := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [weilFSiegel_apply, Complex.real_smul, rpow_neg_card_div_two_eq, Fintype.card_fin, pow_one,
    WeilOwn.weilS_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    WeilOwn.weilFourier_apply_eq_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) A) _ _ fun b ↦ ?_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    Equiv.funUnique_apply]
  congr 1
  congr 1
  funext i
  rw [Subsingleton.elim i 0]

/-- Genus-`n` charge conjugation `(C f)(a) = f(-a)` on `ℂ[Aⁿ]`. -/
def chargeConjSiegel (A : FiniteQuadraticModule) : ((n → A) → ℂ) →ₗ[ℂ] ((n → A) → ℂ) :=
  LinearMap.funLeft ℂ ℂ (Neg.neg : (n → A) → (n → A))

/-- **Fourier inversion of `weilFSiegel`**: for nondegenerate `A`,
`(weilFSiegel A ∘ₗ weilFSiegel A) f a = f (-a)`. -/
theorem weilFSiegel_comp_weilFSiegel_apply {A : FiniteQuadraticModule} (hA : A.IsNondegenerate)
    (f : (n → A) → ℂ) (a : n → A) :
    (weilFSiegel A ∘ₗ weilFSiegel A) f a = f (-a) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  simp only [LinearMap.comp_apply, weilFSiegel_apply, Complex.real_smul, rpow_neg_card_div_two_eq]
  set c : ℂ := ((√(Nat.card A : ℝ) : ℂ) ^ Fintype.card n)⁻¹
  have hc_sq : c * c = ((Nat.card A : ℂ) ^ Fintype.card n)⁻¹ := by
    have hsq : (√(Nat.card A : ℝ) : ℂ) * √(Nat.card A : ℝ) = (Nat.card A : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    simp only [c, ← mul_inv, ← mul_pow, hsq]
  have hinner :
      (∑ b : n → A,
          (∏ i : n, TauCeti.expCircle (-A.toFiniteBilinearModule.pairing (a i) (b i))) *
            (c * ∑ d : n → A,
              (∏ i : n, TauCeti.expCircle (-A.toFiniteBilinearModule.pairing (b i) (d i))) *
                f d)) =
        c * ∑ d : n → A,
          (∑ b : n → A, ∏ i : n,
            (TauCeti.expCircle (-A.toFiniteBilinearModule.pairing (a i) (b i)) *
              TauCeti.expCircle (-A.toFiniteBilinearModule.pairing (b i) (d i)))) * f d := by
    simp_rw [← mul_assoc _ c _, mul_comm _ c, mul_assoc c _ _, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  rw [hinner, ← mul_assoc, hc_sq]
  have h1d (x z : A) :
      (∑ y : A, TauCeti.expCircle (-A.toFiniteBilinearModule.pairing x y) *
          TauCeti.expCircle (-A.toFiniteBilinearModule.pairing y z)) =
        (Nat.card A : ℂ) * (if z = -x then 1 else 0) := by
    have hmat := congrFun (congrFun (WeilOwn.fourierMatrix_mul_self A hA) x) z
    simpa [Matrix.mul_apply, WeilOwn.fourierMatrix, WeilOwn.negMatrix] using hmat
  have hprod (d : n → A) :
      (∑ b : n → A, ∏ i : n,
          (TauCeti.expCircle (-A.toFiniteBilinearModule.pairing (a i) (b i)) *
            TauCeti.expCircle (-A.toFiniteBilinearModule.pairing (b i) (d i)))) =
        (Nat.card A : ℂ) ^ Fintype.card n * (if d = -a then 1 else 0) := by
    have hpus := (Finset.prod_univ_sum (fun _ : n ↦ (Finset.univ : Finset A))
      (fun (i : n) (y : A) ↦ TauCeti.expCircle (-A.toFiniteBilinearModule.pairing (a i) y) *
        TauCeti.expCircle (-A.toFiniteBilinearModule.pairing y (d i)))).symm
    rw [Fintype.piFinset_univ] at hpus
    rw [hpus]
    simp_rw [h1d]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    by_cases hda : d = -a
    · subst hda
      simp
    · simp only [hda, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, d i ≠ -a i := by
        by_contra hall
        push Not at hall
        exact hda (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum]
  have hcard_ne : ((Nat.card A : ℂ) ^ Fintype.card n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Nat.card_pos.ne')
  rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  simp

theorem weilFSiegel_comp_weilFSiegel {A : FiniteQuadraticModule} (hA : A.IsNondegenerate) :
    weilFSiegel (n := n) A ∘ₗ weilFSiegel (n := n) A = chargeConjSiegel A :=
  LinearMap.ext fun f ↦ funext (weilFSiegel_comp_weilFSiegel_apply hA f)

section PoissonInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `‖mix R (v + x)‖² = tr(gramShift v x · Rᵀ R)`. -/
theorem norm_mix_shift_sq {L : Submodule ℤ E} (R : Matrix n n ℝ) (v : n → E) (x : n → L) :
    ‖Siegel.mix R (WithLp.toLp 2 fun i ↦ v i + (x i : E))‖ ^ 2 =
      (gramShift v x * (Rᵀ * R)).trace := by
  set w : PiLp 2 fun _ : n ↦ E := WithLp.toLp 2 fun i ↦ v i + (x i : E)
  rw [← real_inner_self_eq_norm_sq, Siegel.inner_mix, ← LinearMap.comp_apply, ← Siegel.mix_mul]
  simp only [PiLp.inner_apply, Siegel.mix_apply, inner_sum, inner_smul_right, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, gramShift_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : (w i : E) = v i + (x i : E) := rfl
  have hj : (w j : E) = v j + (x j : E) := rfl
  rw [hi, hj, Finset.mul_sum]
  have hsym : ∑ l, R l i * R l j = ∑ l, R l j * R l i :=
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  simp only [Matrix.transpose_apply]
  rw [← Finset.mul_sum, hsym, mul_comm]

/-- **Shifted degree-`n` theta series as a genus-1 coset theta series on `Eⁿ`**:
`θ_{mix R v + mix R (Lⁿ)}(τ) = Θ_{v + L}^{(n)}(τ · Rᵀ R)`. -/
theorem thetaCoset_comap_mix (L : Submodule ℤ E) (v : n → E) {R S : Matrix n n ℝ}
    (hRS : R * S = 1) (hSR : S * R = 1) (τ : ℍ) :
    ZLattice.thetaCoset
        (ZLattice.comap ℝ (Siegel.piLattice (n := n) L)
          (Siegel.mixEquiv (E := E) hSR hRS).toLinearMap)
        (Siegel.mix R (WithLp.toLp 2 v)) τ =
      siegelThetaShift L v ((τ : ℂ) • Siegel.cx (Rᵀ * R)) := by
  let e : (n → L) ≃ ZLattice.comap ℝ (Siegel.piLattice (n := n) L)
      (Siegel.mixEquiv (E := E) hSR hRS).toLinearMap :=
    (Siegel.piLatticeEquiv L).trans
      (ZLattice.comap_equiv ℝ (Siegel.piLattice (n := n) L)
        (Siegel.mixEquiv (E := E) hSR hRS).toLinearEquiv).toEquiv
  rw [ZLattice.thetaCoset_apply, siegelThetaShift, ← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have he : Siegel.mix R (WithLp.toLp 2 v) + ((e x : PiLp 2 fun _ : n ↦ E)) =
      Siegel.mix R (WithLp.toLp 2 fun i ↦ v i + (x i : E)) := by
    have hadd : (WithLp.toLp 2 fun i ↦ v i + (x i : E)) =
        WithLp.toLp 2 v + (Siegel.piLatticeEquiv L x : PiLp 2 fun _ : n ↦ E) := by
      ext i
      rfl
    rw [hadd, map_add]
    rfl
  rw [he, norm_mix_shift_sq, thetaShiftTerm, Siegel.trace_cx_mul_smul]
  congr 1
  ring

/-- Splitting the character-weighted dual tuple sum over `(n → dual L)` modulo `(n → L)` into
the finite Fourier sum of `siegelThetaCosetTuple` over `n → DiscriminantGroup L`. -/
theorem tsum_dualTuple_exp_inner_mul_thetaTerm
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.IsIntegral L) [Fintype (ZLattice.DiscriminantGroup L)]
    (γ : n → ZLattice.dual L) {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    (∑' y : n → ZLattice.dual L,
        (∏ i : n, cexp (2 * π * I * (⟪(γ i : E), (y i : E)⟫ : ℝ))) * Siegel.thetaTerm y Z) =
      ∑ δ : n → ZLattice.DiscriminantGroup L,
        (∏ i : n, hL.discriminantPairingChar (Submodule.Quotient.mk (γ i)) (δ i)) *
          siegelThetaCosetTuple L δ Z := by
  let q : (n → ZLattice.dual L) → (n → ZLattice.DiscriminantGroup L) :=
    fun y i ↦ Submodule.Quotient.mk (y i)
  let F : (n → ZLattice.dual L) → ℂ := fun y ↦
    (∏ i : n, cexp (2 * π * I * (⟪(γ i : E), (y i : E)⟫ : ℝ))) * Siegel.thetaTerm y Z
  have hnorm_one (y : n → ZLattice.dual L) :
      ‖∏ i : n, cexp (2 * π * I * (⟪(γ i : E), (y i : E)⟫ : ℝ))‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← hL.discriminantPairingChar_mk_mk (γ i) (y i), hL.norm_discriminantPairingChar]
  have hsum : Summable F := by
    refine Summable.of_norm ?_
    simpa only [F, norm_mul, hnorm_one, one_mul] using
      Siegel.summable_norm_thetaTerm (ZLattice.dual L) hZ
  have hle : L ≤ ZLattice.dual L := ZLattice.isIntegral_iff_le_dual.mp hL
  have hfiber (δ : n → ZLattice.DiscriminantGroup L) :
      (∑' y : (q ⁻¹' {δ} : Set (n → ZLattice.dual L)), F y) =
        (∏ i : n, hL.discriminantPairingChar (Submodule.Quotient.mk (γ i)) (δ i)) *
          siegelThetaCosetTuple L δ Z := by
    let w : n → ZLattice.dual L := fun i ↦ Quotient.out (δ i)
    have hchar (y : (q ⁻¹' {δ} : Set (n → ZLattice.dual L))) :
        (∏ i : n, cexp (2 * π * I * (⟪(γ i : E), (y.1 i : E)⟫ : ℝ))) =
          ∏ i : n, hL.discriminantPairingChar (Submodule.Quotient.mk (γ i)) (δ i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hyi : Submodule.Quotient.mk (y.1 i) = δ i := congrFun y.2 i
      rw [← hL.discriminantPairingChar_mk_mk (γ i) (y.1 i), hyi]
    simp_rw [F, hchar]
    rw [tsum_mul_left]
    congr 1
    let eδ : (n → L) ≃ (q ⁻¹' {δ} : Set (n → ZLattice.dual L)) :=
      { toFun := fun x ↦ ⟨fun i ↦ w i + ⟨(x i : E), hle (x i).2⟩, by
          funext i
          change Submodule.Quotient.mk (w i + ⟨(x i : E), hle (x i).2⟩) = δ i
          have hx0 : (Submodule.Quotient.mk (⟨(x i : E), hle (x i).2⟩ : ZLattice.dual L) :
              ZLattice.DiscriminantGroup L) = 0 :=
            (ZLattice.discriminantGroup_mk_eq_zero_iff _).mpr (x i).2
          rw [Submodule.Quotient.mk_add, hx0, add_zero, Submodule.Quotient.mk_out]⟩
        invFun := fun y i ↦ ⟨(y.1 i : E) - (w i : E), by
          rw [← ZLattice.discriminantGroup_mk_eq_mk_iff, Submodule.Quotient.mk_out]
          exact congrFun y.2 i⟩
        left_inv := fun x ↦ by
          funext i
          apply Subtype.ext
          change ((w i : E) + (x i : E)) - (w i : E) = (x i : E)
          abel
        right_inv := fun y ↦ by
          apply Subtype.ext
          funext i
          apply Subtype.ext
          change (w i : E) + ((y.1 i : E) - (w i : E)) = (y.1 i : E)
          abel }
    rw [siegelThetaCosetTuple, siegelThetaShift, ← eδ.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    have hG : Siegel.gramL (eδ x).1 = gramShift (fun i ↦ (w i : E)) x := by
      ext i j
      rfl
    rw [Siegel.thetaTerm, thetaShiftTerm, hG]
  have h := hsum.hasSum.tsum_fiberwise q
  rw [funext hfiber] at h
  simpa only [tsum_fintype] using h.tsum_eq.symm

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **All-rank imaginary-cone Siegel–Poisson inversion**: for *every* even Euclidean lattice `L`
of *any* rank `finrank ℝ E` (**odd or even**, including rank-3 ternary lattices!) and *every*
positive definite real matrix `Y : Matrix n n ℝ`,
`Θ_L^{(n)}(i Y⁻¹) = (det Y)^{dim E / 2} • weilFSiegel (latticeModule hEven) (Θ_L^{(n)}(i Y))`. -/
theorem siegelThetaVec_inversion_imag_allRank (hEven : ZLattice.IsEven L)
    {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    siegelThetaVec hEven (I • Siegel.cx Y⁻¹) =
      (((Y.det ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ)) •
        weilFSiegel (latticeModule hEven) (siegelThetaVec hEven (I • Siegel.cx Y)) := by
  classical
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have := hEven.isIntegral.finite_discriminantGroup
  let _ : Fintype (ZLattice.DiscriminantGroup L) := Fintype.ofFinite _
  let _ : Fintype (latticeModule hEven) := Fintype.ofFinite _
  obtain ⟨S, R, hRS, hSR, hSY⟩ := Siegel.exists_mul_transpose_of_posDef hY
  have hRSt : Rᵀ * Sᵀ = 1 := by rw [← Matrix.transpose_mul, hSR, Matrix.transpose_one]
  have hSRt : Sᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, hRS, Matrix.transpose_one]
  have hinv : Y⁻¹ = Rᵀ * R := by
    apply Matrix.inv_eq_left_inv
    rw [← hSY, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRS, Matrix.one_mul,
      ← Matrix.transpose_mul, hSR, transpose_one]
  have hdet : |S.det| ^ finrank ℝ E = Y.det ^ ((finrank ℝ E : ℝ) / 2) := by
    have hYdet : Y.det = |S.det| ^ (2 : ℝ) := by
      rw [← hSY, det_mul, det_transpose, ← sq, ← sq_abs, ← Real.rpow_natCast]
      norm_num
    rw [hYdet, ← Real.rpow_mul (abs_nonneg S.det),
      show (2 : ℝ) * ((finrank ℝ E : ℝ) / 2) = (finrank ℝ E : ℝ) by ring, Real.rpow_natCast]
  set M := ZLattice.comap ℝ (Siegel.piLattice (n := n) L)
    (Siegel.mixEquiv (E := E) hSR hRS).toLinearMap
  have hdual : ZLattice.dual M =
      ZLattice.comap ℝ (Siegel.piLattice (n := n) (ZLattice.dual L))
        (Siegel.mixEquiv (E := E) hRSt hSRt).toLinearMap := by
    rw [ZLattice.dual_comap_continuousLinearEquiv, Siegel.dual_piLattice]
    ext y
    have hadj : ContinuousLinearMap.adjoint
        (((Siegel.mixEquiv (E := E) hSR hRS).symm : (PiLp 2 fun _ : n ↦ E) ≃L[ℝ] _) :
          (PiLp 2 fun _ : n ↦ E) →L[ℝ] _) y = Siegel.mix Rᵀ y := by
      refine ext_inner_left ℝ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ← Siegel.inner_mix]
      rfl
    simp only [ZLattice.comap, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      ContinuousLinearMap.coe_coe, hadj]
    rfl
  have hcov : ZLattice.covolume M =
      (Y.det ^ ((finrank ℝ E : ℝ) / 2))⁻¹ *
        √(Nat.card (latticeModule hEven) : ℝ) ^ Fintype.card n := by
    have hc := ZLattice.covolume_comap_continuousLinearEquiv (Siegel.piLattice (n := n) L)
      (Siegel.mixEquiv (E := E) hSR hRS) MeasureTheory.volume
    rw [hc, covolume_piLattice_allRank L,
      hEven.isIntegral.covolume_eq_sqrt_card_discriminantGroup, natCard_latticeModule]
    congr 2
    have hlin : (Siegel.mixEquiv (E := E) hSR hRS).toLinearMap = Siegel.mix S := rfl
    rw [hlin, Siegel.det_mix, abs_pow, hdet]
  have hSI : (ModularGroup.S • UpperHalfPlane.I : ℍ) = UpperHalfPlane.I := by
    ext
    rw [UpperHalfPlane.modular_S_smul]
    simp [UpperHalfPlane.coe_I]
  have hIm : (((I : ℂ) • Siegel.cx Y).map Complex.im).PosDef := by
    have him : ((I : ℂ) • Siegel.cx Y).map Complex.im = Y := by
      ext i j
      simp [Siegel.cx]
    rwa [him]
  funext a
  let γ : n → ZLattice.dual L := fun i ↦ Quotient.out ((latticeEquiv hEven).symm (a i))
  have hγ (i : n) : Submodule.Quotient.mk (γ i) = (latticeEquiv hEven).symm (a i) :=
    Submodule.Quotient.mk_out _
  have hLHS : siegelThetaVec hEven (I • Siegel.cx Y⁻¹) a =
      ZLattice.thetaCoset M (Siegel.mix R (WithLp.toLp 2 fun i ↦ (γ i : E)))
        UpperHalfPlane.I := by
    rw [siegelThetaVec,
      show (fun i ↦ (latticeEquiv hEven).symm (a i)) = fun i ↦ Submodule.Quotient.mk (γ i) from
        funext fun i ↦ (hγ i).symm,
      siegelThetaCosetTuple_mk, hinv, ← UpperHalfPlane.coe_I,
      ← thetaCoset_comap_mix L (fun i ↦ (γ i : E)) hRS hSR]
  rw [hLHS, ← hSI, Metaplectic.thetaCoset_S_smul_cpow]
  have hIpow : (-I * (UpperHalfPlane.I : ℂ)) ^
      ((finrank ℝ (PiLp 2 fun _ : n ↦ E) : ℂ) / 2) = 1 := by
    rw [UpperHalfPlane.coe_I, neg_mul, I_mul_I, neg_neg, Complex.one_cpow]
  rw [hIpow, mul_one, hcov]
  let edual : (n → ZLattice.dual L) ≃
      ZLattice.comap ℝ (Siegel.piLattice (n := n) (ZLattice.dual L))
        (Siegel.mixEquiv (E := E) hRSt hSRt).toLinearMap :=
    (Siegel.piLatticeEquiv (ZLattice.dual L)).trans
      (ZLattice.comap_equiv ℝ (Siegel.piLattice (n := n) (ZLattice.dual L))
        (Siegel.mixEquiv (E := E) hRSt hSRt).toLinearEquiv).toEquiv
  have hdualsum :
      (∑' m : ZLattice.dual M,
          cexp (2 * π * I * (⟪Siegel.mix R (WithLp.toLp 2 fun i ↦ (γ i : E)),
            (m : PiLp 2 fun _ : n ↦ E)⟫ : ℝ)) *
            cexp (π * I * (‖(m : PiLp 2 fun _ : n ↦ E)‖ ^ 2 : ℝ) * UpperHalfPlane.I)) =
        ∑' y : n → ZLattice.dual L,
          (∏ i : n, cexp (2 * π * I * (⟪(γ i : E), (y i : E)⟫ : ℝ))) *
            Siegel.thetaTerm y (I • Siegel.cx Y) := by
    rw [hdual, ← edual.tsum_eq]
    refine tsum_congr fun y ↦ ?_
    have hm : ((edual y : ZLattice.comap ℝ (Siegel.piLattice (n := n) (ZLattice.dual L))
          (Siegel.mixEquiv (E := E) hRSt hSRt).toLinearMap) : PiLp 2 fun _ : n ↦ E) =
        Siegel.mix Sᵀ (Siegel.piLatticeEquiv (ZLattice.dual L) y : PiLp 2 fun _ : n ↦ E) := rfl
    rw [hm]
    congr 1
    · have hin : ⟪Siegel.mix R (WithLp.toLp 2 fun i ↦ (γ i : E)),
          Siegel.mix Sᵀ (Siegel.piLatticeEquiv (ZLattice.dual L) y : PiLp 2 fun _ : n ↦ E)⟫ =
          ∑ i : n, ⟪(γ i : E), (y i : E)⟫ := by
        rw [real_inner_comm, Siegel.inner_mix, Matrix.transpose_transpose, ← LinearMap.comp_apply,
          ← Siegel.mix_mul, hSR, Siegel.mix_one, LinearMap.id_apply, real_inner_comm]
        rfl
      rw [hin, ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum]
    · rw [Siegel.norm_mix_sq, Matrix.transpose_transpose, hSY, Siegel.thetaTerm,
        Siegel.trace_cx_mul_smul, UpperHalfPlane.coe_I]
      congr 1
      ring
  rw [hdualsum, tsum_dualTuple_exp_inner_mul_thetaTerm hEven.isIntegral γ hIm, Pi.smul_apply,
    weilFSiegel_apply, Complex.real_smul, smul_eq_mul, rpow_neg_card_div_two_eq]
  push_cast
  rw [mul_inv, inv_inv, mul_assoc]
  congr 1
  congr 1
  let ebij : (n → ZLattice.DiscriminantGroup L) ≃ (n → latticeModule hEven) :=
    (Equiv.piCongrRight fun _ ↦ (latticeEquiv hEven).toEquiv).trans (Equiv.neg _)
  refine Fintype.sum_equiv ebij _ _ fun δ ↦ ?_
  have hvec : siegelThetaVec hEven (I • Siegel.cx Y) (ebij δ) =
      siegelThetaCosetTuple L δ (I • Siegel.cx Y) := by
    rw [show ebij δ = -(fun i ↦ latticeEquiv hEven (δ i)) from rfl, siegelThetaVec_neg,
      siegelThetaVec]
    simp
  rw [hvec]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change hEven.isIntegral.discriminantPairingChar (Submodule.Quotient.mk (γ i)) (δ i) =
    TauCeti.expCircle (-(latticeModule hEven).toFiniteBilinearModule.pairing (a i)
      (-(latticeEquiv hEven (δ i))))
  rw [discriminantPairingChar_eq, hγ, AddEquiv.apply_symm_apply,
    FiniteBilinearModule.pairing_neg_right, neg_neg]

/-- **Full holomorphic `ℍ_n` Siegel–Poisson inversion for even rank `2k`**: for an even Euclidean
lattice `L` of rank `finrank ℝ E = 2 * k` and *every* `Z` in the Siegel upper half-space `ℍ_n`,
`Θ_L^{(n)}(-Z⁻¹) = ((-i)^{|n| k} · det(Z)^k) • weilFSiegel (latticeModule hEven) (Θ_L^{(n)}(Z))`.
-/
theorem siegelThetaVec_inversion_evenRank (hEven : ZLattice.IsEven L)
    {k : ℕ} (hk : finrank ℝ E = 2 * k) {Z : Matrix n n ℂ} (hZ : Siegel.IsSiegel Z) :
    siegelThetaVec hEven (-Z⁻¹) =
      ((-I) ^ (Fintype.card n * k) * Z.det ^ k) •
        weilFSiegel (latticeModule hEven) (siegelThetaVec hEven Z) := by
  classical
  let _ : Fintype (latticeModule hEven) := Fintype.ofFinite _
  funext a
  let f : ℂ → ℂ := fun s ↦ siegelThetaVec hEven (-(Siegel.pathM Z s)⁻¹) a
  let g : ℂ → ℂ := fun s ↦
    (-I) ^ (Fintype.card n * k) * (Siegel.pathM Z s).det ^ k *
      weilFSiegel (latticeModule hEven) (siegelThetaVec hEven (Siegel.pathM Z s)) a
  have hopen := Siegel.isOpen_pathSet hZ.1
  have hθ (b : n → latticeModule hEven) (W : Matrix n n ℂ) (hW : Siegel.IsSiegel W) :
      DifferentiableAt ℂ (fun X : n → n → ℂ ↦ siegelThetaVec hEven (Matrix.of X) b)
        (fun i j ↦ W i j) :=
    (differentiableOn_siegelThetaVec hEven b).differentiableAt
      (Siegel.isOpen_domain.mem_nhds (Siegel.mem_domain_of_isSiegel hW))
  have hf : DifferentiableOn ℂ f (Siegel.pathSet Z) := by
    intro s hs
    have h1 : DifferentiableAt ℂ
        (fun s ↦ (fun i j ↦ (-(Siegel.pathM Z s)⁻¹) i j : n → n → ℂ)) s := by
      refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
      simp only [Matrix.neg_apply]
      exact (Siegel.differentiableAt_inv_apply
        (fun i' j' ↦ Siegel.differentiableAt_pathM_apply Z s i' j')
        (Siegel.IsSiegel.det_ne_zero hs) i j).neg
    have h2 : DifferentiableAt ℂ
        ((fun X : n → n → ℂ ↦ siegelThetaVec hEven (Matrix.of X) a) ∘
          fun s ↦ (fun i j ↦ (-(Siegel.pathM Z s)⁻¹) i j : n → n → ℂ)) s :=
      DifferentiableAt.comp s (hθ a _ (Siegel.IsSiegel.neg_inv hs)) h1
    exact h2.differentiableWithinAt
  have hg : DifferentiableOn ℂ g (Siegel.pathSet Z) := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun s ↦ (fun i j ↦ Siegel.pathM Z s i j : n → n → ℂ)) s :=
      (Siegel.differentiable_pathM Z).differentiableAt
    have h2 : DifferentiableAt ℂ
        (fun s ↦ weilFSiegel (latticeModule hEven)
          (siegelThetaVec hEven (Siegel.pathM Z s)) a) s := by
      simp only [weilFSiegel_apply, Complex.real_smul]
      refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun b _ ↦ ?_) _
      refine DifferentiableAt.const_mul ?_ _
      change DifferentiableAt ℂ
        ((fun X : n → n → ℂ ↦ siegelThetaVec hEven (Matrix.of X) b) ∘
          fun s ↦ (fun i j ↦ Siegel.pathM Z s i j : n → n → ℂ)) s
      exact DifferentiableAt.comp s (hθ b _ hs) h1
    exact (((differentiableAt_const _).mul
      ((Siegel.differentiableAt_det
        fun i' j' ↦ Siegel.differentiableAt_pathM_apply Z s i' j').pow k)).mul
      h2).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ Siegel.pathSet Z := by
    rw [Siegel.mem_pathSet_iff hZ.1]
    simpa using hZ.2
  have h1 : (1 : ℂ) ∈ Siegel.pathSet Z := by
    change Siegel.IsSiegel (Siegel.pathM Z 1)
    rw [Siegel.pathM_one]
    exact hZ
  have haxis : ∀ t : ℝ, (t * I : ℂ) ∈ Siegel.pathSet Z → f (t * I) = g (t * I) := by
    intro t ht
    have hY : (t • Z.map Complex.re + Z.map Complex.im).PosDef := by
      simpa using (Siegel.mem_pathSet_iff hZ.1).mp ht
    simp only [f, g]
    rw [Siegel.pathM_mul_I, Siegel.neg_inv_I_smul_cx hY.det_pos.ne'.isUnit,
      congrFun (siegelThetaVec_inversion_imag_allRank hEven hY) a, Pi.smul_apply, smul_eq_mul,
      hk, show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast,
      Matrix.det_smul, Siegel.det_cx, mul_pow, ← pow_mul]
    have hI : (-I) ^ (Fintype.card n * k) * I ^ (Fintype.card n * k) = 1 := by
      rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
    push_cast
    linear_combination (-((((t • Z.map Complex.re + Z.map Complex.im).det : ℂ) ^ k) *
      weilFSiegel (latticeModule hEven)
        (siegelThetaVec hEven (I • Siegel.cx (t • Z.map Complex.re + Z.map Complex.im))) a)) * hI
  have hfreq : ∃ᶠ s in 𝓝[≠] (0 : ℂ), f s = g s := by
    have hcont : Continuous fun t : ℝ ↦ (t * I : ℂ) := by fun_prop
    have htend0 : Tendsto (fun t : ℝ ↦ (t * I : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      have h := hcont.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ ↦ (t * I : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, f (t * I) = g (t * I) :=
      (htend0.eventually (hopen.mem_nhds h0)).mono fun t ht ↦ haxis t ht
    exact htend.frequently hev.frequently
  have key := (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hopen) (Siegel.convex_pathSet hZ.1).isPreconnected h0 hfreq
  simpa only [f, g, Siegel.pathM_one, Pi.smul_apply, smul_eq_mul] using key h1

/-- Symplectic generator `Siegel.gJ` action on `siegelThetaVec` on `ℍ_n` in even rank `2k`. -/
theorem siegelThetaVec_gJ (hEven : ZLattice.IsEven L) {k : ℕ} (hk : finrank ℝ E = 2 * k)
    (Z : Siegel.SiegelUpperHalfSpace n) :
    siegelThetaVec hEven (Siegel.ofInt (Siegel.gJ (n := n)) • Z).1 =
      ((-I) ^ (Fintype.card n * k) * Siegel.j (Siegel.ofInt (Siegel.gJ (n := n))).1 Z.1 ^ k) •
        weilFSiegel (latticeModule hEven) (siegelThetaVec hEven Z.1) := by
  have hval : (Siegel.ofInt (Siegel.gJ (n := n))).1 = Matrix.J n ℝ :=
    Matrix.map_J (l := n) (R := ℤ) (Int.castRingHom ℝ)
  rw [Siegel.smul_val, Siegel.j, hval, Siegel.act_J, Siegel.den_J]
  exact siegelThetaVec_inversion_evenRank hEven hk Z.2

end PoissonInversion

/-! ### 5D. All-Genera `(O(V), Sp(2n, ℤ))` Howe Dual Pair Intertwining -/

/-- **All-genera algebraic Howe dual pair `(O(S), Sp(2n, ℤ))`**: for any symmetric Gram matrix
`S : Matrix ι ι ℝ`, any `S`-orthogonal matrix `g` (`gᵀ S g = S`), and any integral symplectic
matrix `γ ∈ Sp(2n, ℤ)`, `g ⊗ ofInt γ` preserves `S ⊗ J_n` and `g ⊗ 1` commutes with
`1 ⊗ ofInt γ`. -/
theorem howeDualPair_allGenera {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S g : Matrix ι ι ℝ} (hg : gᵀ * S * g = S) (γ : symplecticGroup n ℤ) :
    (g ⊗ₖ (Siegel.ofInt γ).1)ᵀ * (S ⊗ₖ Matrix.J n ℝ) * (g ⊗ₖ (Siegel.ofInt γ).1) =
        S ⊗ₖ Matrix.J n ℝ ∧
      (g ⊗ₖ (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * ((1 : Matrix ι ι ℝ) ⊗ₖ (Siegel.ofInt γ).1) =
        g ⊗ₖ (Siegel.ofInt γ).1 ∧
      ((1 : Matrix ι ι ℝ) ⊗ₖ (Siegel.ofInt γ).1) * (g ⊗ₖ (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) =
        g ⊗ₖ (Siegel.ofInt γ).1 :=
  ⟨Siegel.kronecker_preserves hg (Siegel.ofInt γ).2,
    Siegel.kronecker_one_commute g (Siegel.ofInt γ).1⟩

/-- Tuple bijection `(n → A₁) ≃ (n → A₂)` induced by a quadratic-module isometry `e : A₁ ≃ A₂`. -/
def tupleIsometryEquiv {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) : (n → A₁) ≃ (n → A₂) :=
  Equiv.piCongrRight fun _ ↦ e.toLinearEquiv.toEquiv

/-- **Degree-`n` pushforward linear equivalence `ℂ[A₁ⁿ] ≃ₗ[ℂ] ℂ[A₂ⁿ]`** induced by a
quadratic-module isometry `e : A₁ ≃ A₂`, generalizing `MetaplecticHoweBridge.isometryPiEquiv`
to every genus `n`. -/
def howePiEquivN {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) :
    ((n → A₁) → ℂ) ≃ₗ[ℂ] ((n → A₂) → ℂ) where
  toFun f b := f (fun i ↦ e.symm (b i))
  invFun g a := g (fun i ↦ e (a i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun a ↦ by simp
  right_inv g := funext fun b ↦ by simp

@[simp]
theorem howePiEquivN_apply {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) (f : (n → A₁) → ℂ) (b : n → A₂) :
    howePiEquivN e f b = f (fun i ↦ e.symm (b i)) := rfl

@[simp]
theorem howePiEquivN_symm_apply {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) (g : (n → A₂) → ℂ) (a : n → A₁) :
    (howePiEquivN e).symm g a = g (fun i ↦ e (a i)) := rfl

/-- **`howePiEquivN` intertwines symplectic translations `weilTSiegel`.** -/
theorem howePiEquivN_intertwines_weilTSiegel {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) (S : Matrix n n ℤ) :
    (howePiEquivN (n := n) e).toLinearMap ∘ₗ weilTSiegel A₁ S =
      weilTSiegel A₂ S ∘ₗ (howePiEquivN (n := n) e).toLinearMap := by
  ext f b
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, howePiEquivN_apply, weilTSiegel_apply]
  congr 2
  simp only [weilTPhase]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e.symm.map_app]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [← e.toHom.map_pairing (e.symm (b i)) (e.symm (b j)), e.toHom_apply, e.toHom_apply,
      e.apply_symm_apply, e.apply_symm_apply]

/-- **`howePiEquivN` intertwines `GL(n, ℤ)` basis changes `weilUSiegel`.** -/
theorem howePiEquivN_intertwines_weilUSiegel {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) (M : Matrix n n ℤ) :
    (howePiEquivN (n := n) e).toLinearMap ∘ₗ weilUSiegel A₁ M =
      weilUSiegel A₂ M ∘ₗ (howePiEquivN (n := n) e).toLinearMap := by
  ext f b
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, howePiEquivN_apply, weilUSiegel_apply]
  congr 1
  funext j
  simp [tupleAct, map_sum]

/-- **`howePiEquivN` intertwines the genus-`n` symplectic Fourier transform `weilFSiegel`.** -/
theorem howePiEquivN_intertwines_weilFSiegel {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) :
    (howePiEquivN (n := n) e).toLinearMap ∘ₗ weilFSiegel A₁ =
      weilFSiegel A₂ ∘ₗ (howePiEquivN (n := n) e).toLinearMap := by
  let _ : Fintype A₁ := Fintype.ofFinite A₁
  let _ : Fintype A₂ := Fintype.ofFinite A₂
  ext f b
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, howePiEquivN_apply, weilFSiegel_apply]
  have hcard : Nat.card A₁ = Nat.card A₂ := Nat.card_congr e.toLinearEquiv.toEquiv
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv (tupleIsometryEquiv (n := n) e) _ _ fun a' ↦ ?_
  have hinv : (fun i ↦ e.symm (tupleIsometryEquiv e a' i)) = a' := by
    funext i
    exact e.symm_apply_apply (a' i)
  rw [hinv]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hp : A₂.toFiniteBilinearModule.pairing (b i) (e (a' i)) =
      A₁.toFiniteBilinearModule.pairing (e.symm (b i)) (a' i) := by
    conv_lhs => rw [← e.apply_symm_apply (b i)]
    exact e.toHom.map_pairing (e.symm (b i)) (a' i)
  rw [show tupleIsometryEquiv e a' i = e (a' i) from rfl, hp]

/-- **`howePiEquivN` intertwines Siegel boundary pinching limits.** -/
theorem howePiEquivN_intertwines_tendsto {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂)
    (F : ℝ → (n ⊕ Fin 1 → A₁) → ℂ) (b₂ : A₂) (c : ℂ) (a₂ : n → A₂)
    (hF : Tendsto (fun t : ℝ ↦ F t (Sum.elim (fun i ↦ e.symm (a₂ i)) (fun _ ↦ e.symm b₂)))
      atTop (𝓝 c)) :
    Tendsto
      (fun t : ℝ ↦ howePiEquivN (n := n ⊕ Fin 1) e (F t) (Sum.elim a₂ (fun _ ↦ b₂)))
      atTop (𝓝 c) := by
  have heq : (fun t : ℝ ↦ howePiEquivN (n := n ⊕ Fin 1) e (F t) (Sum.elim a₂ (fun _ ↦ b₂))) =
      fun t : ℝ ↦ F t (Sum.elim (fun i ↦ e.symm (a₂ i)) (fun _ ↦ e.symm b₂)) := by
    funext t
    rw [howePiEquivN_apply]
    congr 1
    funext k
    cases k <;> rfl
  rwa [heq]

section HoweLatticeAllGenera

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {L₁ : Submodule ℤ E₁} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
  {L₂ : Submodule ℤ E₂} [DiscreteTopology L₂] [IsZLattice ℝ L₂]

/-- Orthogonal ambient isometries preserve `siegelThetaShift` in every genus `n`. -/
theorem siegelThetaShift_isometry (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂)
    (v : n → E₁) (Z : Matrix n n ℂ) :
    siegelThetaShift L₂ (fun i ↦ U (v i)) Z = siegelThetaShift L₁ v Z := by
  let eL : L₁ ≃ L₂ :=
    { toFun := fun x ↦ ⟨U x.1, (hU x.1).mp x.2⟩
      invFun := fun y ↦ ⟨U.symm y.1, (hU _).mpr (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (U.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (U.apply_symm_apply y.1) }
  let e : (n → L₁) ≃ (n → L₂) := Equiv.piCongrRight fun _ ↦ eL
  unfold siegelThetaShift
  rw [← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have hG : gramShift (fun i ↦ U (v i)) (e x) = gramShift v x := by
    ext i j
    simp only [gramShift_apply]
    have hcoe (k : n) : U (v k) + ((e x k : L₂) : E₂) = U (v k + (x k : E₁)) := by
      change U (v k) + U (x k : E₁) = U (v k + (x k : E₁))
      exact (map_add U _ _).symm
    rw [hcoe, hcoe, U.inner_map_map]
  rw [thetaShiftTerm, thetaShiftTerm, hG]

/-- Componentwise invariance of `siegelThetaVec` along `howeLatticeIsometry` in every genus `n`. -/
theorem siegelThetaVec_howeLatticeIsometry (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂)
    (hEven₁ : ZLattice.IsEven L₁) (hEven₂ : ZLattice.IsEven L₂) (Z : Matrix n n ℂ)
    (a : n → latticeModule hEven₁) :
    siegelThetaVec (n := n) hEven₂ Z
        (fun i ↦ howeLatticeIsometry U hU hEven₁ hEven₂ (a i)) =
      siegelThetaVec (n := n) hEven₁ Z a := by
  let x : n → ZLattice.dual L₁ := fun i ↦ Quotient.out ((latticeEquiv hEven₁).symm (a i))
  have hx (i : n) : Submodule.Quotient.mk (x i) = (latticeEquiv hEven₁).symm (a i) :=
    Submodule.Quotient.mk_out _
  have h2 : (fun i ↦ (latticeEquiv hEven₂).symm
        (howeLatticeIsometry U hU hEven₁ hEven₂ (a i))) =
      fun i ↦ Submodule.Quotient.mk (howeDualEquiv U hU (x i)) := by
    funext i
    change (latticeEquiv hEven₂).symm
        (latticeEquiv hEven₂ (howeDiscriminantEquiv U hU ((latticeEquiv hEven₁).symm (a i)))) = _
    rw [AddEquiv.symm_apply_apply, ← hx i, howeDiscriminantEquiv_mk]
  rw [siegelThetaVec, siegelThetaVec, h2,
    show (fun i ↦ (latticeEquiv hEven₁).symm (a i)) = fun i ↦ Submodule.Quotient.mk (x i) from
      funext fun i ↦ (hx i).symm,
    siegelThetaCosetTuple_mk, siegelThetaCosetTuple_mk]
  exact siegelThetaShift_isometry U hU (fun i ↦ (x i : E₁)) Z

/-- **All-genera Howe dual-pair equivariance on `siegelThetaVec`**: pushing
`siegelThetaVec hEven₁ Z` forward by `howePiEquivN (howeLatticeIsometry U hU hEven₁ hEven₂)` yields
`siegelThetaVec hEven₂ Z` in *every* genus `n` and *every* rank (odd or even). -/
theorem howePiEquivN_siegelThetaVec (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂)
    (hEven₁ : ZLattice.IsEven L₁) (hEven₂ : ZLattice.IsEven L₂) (Z : Matrix n n ℂ) :
    howePiEquivN (howeLatticeIsometry U hU hEven₁ hEven₂)
        (siegelThetaVec (n := n) hEven₁ Z) =
      siegelThetaVec (n := n) hEven₂ Z := by
  set e := howeLatticeIsometry U hU hEven₁ hEven₂
  funext b
  rw [howePiEquivN_apply,
    ← siegelThetaVec_howeLatticeIsometry U hU hEven₁ hEven₂ Z (fun i ↦ e.symm (b i))]
  congr 1
  funext i
  exact e.apply_symm_apply (b i)

open Classical in
/-- **Howe intertwining with `weilTSiegel`, `weilUSiegel`, `weilFSiegel`, and Siegel pinching**:
complete all-genera `(O(V), Sp(2n, ℤ))` equivariance package for an ambient isometry
`U : E₁ ≃ₗᵢ[ℝ] E₂` carrying `L₁` onto `L₂`. -/
theorem howeLatticeAllGeneraBridge (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂)
    (hEven₁ : ZLattice.IsEven L₁) (hEven₂ : ZLattice.IsEven L₂) :
    let e := howeLatticeIsometry U hU hEven₁ hEven₂
    (∀ S : Matrix n n ℤ,
      (howePiEquivN (n := n) e).toLinearMap ∘ₗ weilTSiegel (latticeModule hEven₁) S =
        weilTSiegel (latticeModule hEven₂) S ∘ₗ (howePiEquivN (n := n) e).toLinearMap) ∧
    (∀ M : Matrix n n ℤ,
      (howePiEquivN (n := n) e).toLinearMap ∘ₗ weilUSiegel (latticeModule hEven₁) M =
        weilUSiegel (latticeModule hEven₂) M ∘ₗ (howePiEquivN (n := n) e).toLinearMap) ∧
    ((howePiEquivN (n := n) e).toLinearMap ∘ₗ weilFSiegel (latticeModule hEven₁) =
      weilFSiegel (latticeModule hEven₂) ∘ₗ (howePiEquivN (n := n) e).toLinearMap) ∧
    (∀ (Z : Siegel.SiegelUpperHalfSpace n) (a₂ : n → latticeModule hEven₂)
        (b₂ : latticeModule hEven₂),
      Tendsto
        (fun t : ℝ ↦ howePiEquivN (n := n ⊕ Fin 1) e
          (siegelThetaVec hEven₁ (Siegel.pinch Z t).1) (Sum.elim a₂ (fun _ ↦ b₂)))
        atTop
        (𝓝 (if b₂ = 0 then
          howePiEquivN (n := n) e (siegelThetaVec hEven₁ Z.1) a₂ else 0))) ∧
    (∀ Z : Matrix n n ℂ,
      howePiEquivN (n := n) e (siegelThetaVec hEven₁ Z) = siegelThetaVec hEven₂ Z) := by
  set e := howeLatticeIsometry U hU hEven₁ hEven₂
  refine ⟨howePiEquivN_intertwines_weilTSiegel e,
    howePiEquivN_intertwines_weilUSiegel e,
    howePiEquivN_intertwines_weilFSiegel e,
    fun Z a₂ b₂ ↦ ?_,
    howePiEquivN_siegelThetaVec U hU hEven₁ hEven₂⟩
  have hb0 : (e.symm b₂ = 0) ↔ (b₂ = 0) :=
    AddEquiv.map_eq_zero_iff e.symm.toLinearEquiv.toAddEquiv
  have hlim := tendsto_siegelThetaVec_pinch hEven₁ Z (fun i ↦ e.symm (a₂ i)) (e.symm b₂)
  rw [hb0] at hlim
  exact howePiEquivN_intertwines_tendsto e _ b₂ _ a₂ hlim

end HoweLatticeAllGenera

end SymplecticGeneratorsAndHowe

end TauTrack.Braiding.SiegelMetaplecticTower
