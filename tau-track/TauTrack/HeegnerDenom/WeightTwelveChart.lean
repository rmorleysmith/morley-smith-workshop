/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.BridgeOfAFricke
public import TauTrack.HeegnerDenom.HeckeBezout
public import TauTrack.HeegnerDenom.DeltaFormN
public import TauTrack.Siegel.EvenQuatGram
import all Mathlib.Basic.Complex.Basic
import all Mathlib.ModelTheory.Syntax
import all TauCeti.Algebra.Module.ZLattice.Dual
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.Geometry.Hodge.Morphism
import all TauCeti.Geometry.Symplectic.AlmostComplex
import all TauCeti.LinearAlgebra.IntegralLattice.Dual.Basic
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import all TauCeti.Topology.PathComponent
import all TauTrack.BSDLadder.X0ThreeEightyNineShells
import all TauTrack.Heegner.CMPoints
import all TauTrack.HeegnerBridge.Instances.BaseOneModularCert
import all TauTrack.HeegnerBridge.Instances.GenusOneFricke
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.HeegnerDenom.BoxSlicePure
import all TauTrack.HeegnerDenom.Bridge
import all TauTrack.HeegnerDenom.BridgeOfA
import all TauTrack.HeegnerDenom.BridgeOfAFricke
import all TauTrack.HeegnerDenom.DeltaFormN
import all TauTrack.HeegnerDenom.HeckeBezout
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.PeriodBridge.Basic
import all TauTrack.PeriodBridge.EichlerFricke
import all TauTrack.S42.WeightTwoPlucker
import all TauTrack.S54.Gauss32
import all TauTrack.S73.RayEuler
import all TauTrack.Siegel.EvenQuatGram
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.HeegnerDenom.BaseOneCoord

/-!
# Universal weight-12 `F`-charts and Fricke / Hecke `ℓ = 2` Bézout constructors

Eliminates per-level `M_A`, `M_C`, `Φ₂`, and `t_N` Sturm certificates by working directly with
the denominator `d = F^{24/k} / E₀²` (`E₀ = η(τ)¹² η(Nτ)¹² ∈ M₁₂(Γ₀(N))`, `E₀² = Δ · Δ_N`) and
weighted `x`-coordinate `A = G · F^{48/k - 1} / E₀⁴` (so `F · A = G · d²` identically on `ℍ`):

1. **Quaternary theta Fricke duality (`EvenQuatGram.dual`)**: every `c : EvenQuatGram N` has an
   exact Fricke partner `c.dual` with Gram matrix `c.A = N · c.G⁻¹`, satisfying
   `c.thetaForm (fricke N τ) = -N · τ² · c.dual.thetaForm τ`, plus `thetaForm_eq_of_isometry`
   for any unimodular equivalence `Pᵀ c₁.G P = c₂.G`.
2. **Symmetric weight-12 eta form (`etaSymFormN N`)**: `E₀(τ) = η(τ)¹² η(Nτ)¹² ∈ M₁₂(Γ₀(N))`
   for every odd prime `N`, with `E₀(τ)² = Δ(τ) · Δ(Nτ)`, `E₀(w_N τ) = N⁶ τ¹² E₀(τ)`, and
   integral `q`-expansion `etaSymZ N = q^{(N+1)/2} · pent¹² · pent_N¹²`.
3. **Fricke-dual modular forms (`FrickeDualMF N k`)**: closed under `+`, `-`, `ℚ`-scaling, `*`,
   powers, ratios `div_isGamma0Fn` into `IsGamma0Fn N ℚ`, and the `T₂`-product operator
   `heckeProdTwo` (`M₂(Γ₀(N)) → M₆(Γ₀(N))`).
4. **Weight-12 `T₂`-product identity (`prod_primitiveReps_two_etaSymSq`)**: for odd `N`,
   `∏_{A ∈ primitiveReps 2} (Δ · Δ_N)(A • τ) = (Δ · Δ_N)(τ)³` (proved via weight-36 Sturm on
   `SL₂(ℤ)` in 4 coefficients).
5. **Universal chart constructors**:
   * `DenomBridge.ofWeightFourFricke` (`k = 4`, `89b1 / 113a1 / 233a1`): builds both
     `DenomBridge N W` and `FrickeBezout fr` (`m = 1`) from ONE weight-12 identity
     `U · F + V · F' = E₀`.
   * `DenomBridge.ofWeightTwoHeckeTwo` (`k = 2`, `139a1 / 179a1`): builds both
     `DenomBridge N W` and `HeckeBezout 2` (`m = 1`) from ONE weight-12 identity
     `U · F + V · F_{T₂} = E₀`.
6. **CM base-point helpers**: exact `E₄(τ₁)/E₄(Nτ₁) = π⁴`, `E₆(τ₁)/E₆(Nτ₁) = π⁶`, and `d(τ₁)`
   in `Kˣ` with zero `η(τ₁)` evaluations.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open ModularGroup WeierstrassCurve PowerSeries ModularForm
open TauCeti TauCeti.ModularForm FixedDetMatrices
open scoped MatrixGroups Manifold PeriodPair LaurentSeries Real

noncomputable section

namespace TauTrack.Siegel

open TauTrack TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.BoxSlicePure
open TauTrack.HeegnerDenom.BoxSliceBridge TauTrack.PeriodBridge TauTrack.EichlerFricke

/-! ## 1. Quaternary theta Fricke duality (`EvenQuatGram.dual`) and lattice isometries -/

section EvenQuatDual

variable {N : ℕ} [NeZero N]

theorem mul_comm_diag_of_evenQuat (c : EvenQuatGram N) :
    c.A * c.G = Matrix.diagonal fun _ ↦ (N : ℤ) := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : c.G.adjugate * (c.G * c.A) = c.G.adjugate * Matrix.diagonal fun _ ↦ (N : ℤ) :=
    congrArg (c.G.adjugate * ·) c.mul
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, c.det, Matrix.smul_mul, Matrix.one_mul] at h1
  have hN_A : (N : ℤ) • c.A = c.G.adjugate := by
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal] at hij
    have hsq : (N : ℤ) ^ 2 * c.A i j = (N : ℤ) * ((N : ℤ) * c.A i j) := by ring
    rw [hsq, mul_comm (c.G.adjugate i j) (N : ℤ)] at hij
    exact mul_left_cancel₀ hN0 hij
  have h2 : (N : ℤ) • (c.A * c.G) = (N : ℤ) • Matrix.diagonal fun _ ↦ (N : ℤ) := by
    rw [← Matrix.smul_mul, hN_A, Matrix.adjugate_mul, c.det]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  ext i j
  have hij := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hN0 hij

theorem isSymm_A_of_evenQuat (c : EvenQuatGram N) : c.A.IsSymm := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have ht : c.Aᵀ * c.G = Matrix.diagonal fun _ ↦ (N : ℤ) := by
    have h := congrArg Matrix.transpose c.mul
    rw [Matrix.transpose_mul, c.symm.eq, Matrix.diagonal_transpose] at h
    exact h
  have hmul : c.Aᵀ * (c.G * c.A) = (c.Aᵀ * c.G) * c.A := (Matrix.mul_assoc _ _ _).symm
  rw [c.mul, ht] at hmul
  ext i j
  have hij := congrFun (congrFun hmul i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  exact mul_right_cancel₀ hN0 (by simpa [mul_comm] using hij)

theorem det_A_of_evenQuat (c : EvenQuatGram N) : c.A.det = (N : ℤ) ^ 2 := by
  have hN2 : (N : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast NeZero.ne N)
  have h := congrArg Matrix.det c.mul
  rw [Matrix.det_mul, c.det, Matrix.det_diagonal] at h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have h4 : (N : ℤ) ^ 4 = (N : ℤ) ^ 2 * (N : ℤ) ^ 2 := by ring
  rw [h4] at h
  exact mul_left_cancel₀ hN2 h

theorem pos_A_of_evenQuat (c : EvenQuatGram N) :
    ∀ x : Fin 4 → ℚ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, ((c.A i j : ℤ) : ℚ) * x j := by
  intro x hx
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (NeZero.pos N)
  let AQ : Matrix (Fin 4) (Fin 4) ℚ := c.A.map Int.cast
  let GQ : Matrix (Fin 4) (Fin 4) ℚ := c.G.map Int.cast
  let y : Fin 4 → ℚ := AQ.mulVec x
  have hGA : GQ * AQ = Matrix.diagonal fun _ ↦ (N : ℚ) := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) c.mul
    simp only [Matrix.map_mul_intCast] at h
    rw [h]
    ext i j
    simp [Matrix.diagonal_apply]
  have hGy : GQ.mulVec y = fun i ↦ (N : ℚ) * x i := by
    change GQ.mulVec (AQ.mulVec x) = _
    rw [Matrix.mulVec_mulVec, hGA]
    ext i
    simp [Matrix.mulVec_diagonal]
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hx
    ext i
    have hi := congrFun hGy i
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hNpos.ne'
  have hpos := c.pos y hy_ne
  have hEq : ∑ i, y i * ∑ j, ((c.G i j : ℤ) : ℚ) * y j =
      (N : ℚ) * ∑ i, x i * ∑ j, ((c.A i j : ℤ) : ℚ) * x j := by
    have h1 : ∀ i, ∑ j, ((c.G i j : ℤ) : ℚ) * y j = (N : ℚ) * x i := fun i ↦ by
      simpa [GQ, Matrix.mulVec, dotProduct] using congrFun hGy i
    simp_rw [h1]
    have h2 : ∑ i, y i * ((N : ℚ) * x i) = (N : ℚ) * ∑ i, x i * y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2]
    congr 1
  rw [hEq] at hpos
  exact pos_of_mul_pos_right hpos hNpos.le

/-- **The Fricke-dual `EvenQuatGram N`**, swapping `G` and `A = N · G⁻¹`. -/
def EvenQuatGram.dual (c : EvenQuatGram N) : EvenQuatGram N where
  G := c.A
  A := c.G
  symm := isSymm_A_of_evenQuat c
  even := c.evenA
  evenA := c.even
  mul := mul_comm_diag_of_evenQuat c
  det := det_A_of_evenQuat c
  pos := pos_A_of_evenQuat c

omit [NeZero N] in
private theorem mem_dualCarrier_iff_evenQuat (c : EvenQuatGram N) (x : Fin 4 → ℚ) :
    x ∈ c.lattice.dualCarrier ↔ ∀ i : Fin 4, ∃ m : ℤ, ∑ j : Fin 4, ((c.G i j : ℤ) : ℚ) * x j = (m : ℚ) := by
  rw [IntegralLattice.dualCarrier, LinearMap.BilinForm.mem_dualSubmodule]
  have hsym : ∀ a b : Fin 4, ((c.G a b : ℤ) : ℚ) = ((c.G b a : ℤ) : ℚ) := fun a b ↦ by
    have := congrFun (congrFun c.symm.eq b) a
    exact_mod_cast this
  constructor
  · intro hx i
    let ei : Fin 4 → ℤ := Pi.single i (1 : ℤ)
    have hi := Submodule.mem_one.mp (hx (c.coordEquiv ei) (c.coordEquiv ei).2)
    obtain ⟨m, hm⟩ := hi
    refine ⟨m, ?_⟩
    rw [c.form_lattice, c.coe_coordEquiv] at hm
    have hs : ∑ a : Fin 4, x a * ∑ j : Fin 4, ((c.G a j : ℤ) : ℚ) * (ei j : ℚ) =
        ∑ j : Fin 4, ((c.G i j : ℤ) : ℚ) * x j := by
      have h1 : ∀ a : Fin 4, ∑ j : Fin 4, ((c.G a j : ℤ) : ℚ) * (ei j : ℚ) =
          ((c.G a i : ℤ) : ℚ) := fun a ↦ by
        rw [Finset.sum_eq_single i]
        · simp [ei]
        · intro j _ hj; simp [ei, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [h1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hsym a i, mul_comm]
    rw [hs] at hm
    exact hm.symm
  · intro hx y hy
    let y' : c.lattice.carrier := ⟨y, hy⟩
    let v : Fin 4 → ℤ := c.coordEquiv.symm y'
    have hy' : y = fun a ↦ (v a : ℚ) := by
      have := c.coe_coordEquiv v
      simpa [v, y'] using this
    rw [Submodule.mem_one, c.form_lattice, hy']
    choose m hm using hx
    refine ⟨∑ i : Fin 4, v i * m i, ?_⟩
    push_cast
    have hflip : ∑ i : Fin 4, (v i : ℚ) * (m i : ℚ) =
        ∑ a : Fin 4, x a * ∑ i : Fin 4, ((c.G a i : ℤ) : ℚ) * (v i : ℚ) := by
      simp_rw [← hm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsym i a]; ring
    exact hflip

private def dualVec (c : EvenQuatGram N) (v : Fin 4 → ℤ) : Fin 4 → ℚ :=
  fun i ↦ (∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (v j : ℚ)) / (N : ℚ)

private theorem dualVec_inner (c : EvenQuatGram N) (v : Fin 4 → ℤ) (i : Fin 4) :
    ∑ j : Fin 4, ((c.G i j : ℤ) : ℚ) * dualVec c v j = (v i : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [dualVec, mul_div_assoc']
  rw [← Finset.sum_div]
  have hsum : ∑ j : Fin 4, ((c.G i j : ℤ) : ℚ) * ∑ k : Fin 4, ((c.A j k : ℤ) : ℚ) * (v k : ℚ) =
      ∑ k : Fin 4, (∑ j : Fin 4, ((c.G i j : ℤ) : ℚ) * ((c.A j k : ℤ) : ℚ)) * (v k : ℚ) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hsum]
  simp only [c.row_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp [hN0]

private theorem dualVec_mem (c : EvenQuatGram N) (v : Fin 4 → ℤ) :
    dualVec c v ∈ c.lattice.dualCarrier := by
  rw [mem_dualCarrier_iff_evenQuat]
  exact fun i ↦ ⟨v i, dualVec_inner c v i⟩

private theorem dualVec_form (c : EvenQuatGram N) (v : Fin 4 → ℤ) :
    (N : ℚ) * c.lattice.form (dualVec c v) (dualVec c v) =
      c.dual.lattice.form (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ)) := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [c.form_lattice, c.dual.form_lattice]
  simp_rw [dualVec_inner c v]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (N : ℚ) * (((∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (v j : ℚ)) / (N : ℚ)) * (v i : ℚ)) =
    (v i : ℚ) * ∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (v j : ℚ)
  field_simp [hN0]

private noncomputable def dualCarrierEquivInt (c : EvenQuatGram N) :
    (Fin 4 → ℤ) ≃ c.lattice.dualCarrier :=
  Equiv.ofBijective (fun v ↦ ⟨dualVec c v, dualVec_mem c v⟩) ⟨by
    intro v w hvw
    have hval : dualVec c v = dualVec c w := congrArg Subtype.val hvw
    ext i
    apply Int.cast_injective (α := ℚ)
    rw [← dualVec_inner c v i, ← dualVec_inner c w i, hval], by
    have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
    intro ⟨x, hx⟩
    rw [mem_dualCarrier_iff_evenQuat] at hx
    choose v hv using hx
    refine ⟨v, Subtype.ext ?_⟩
    ext i
    change (∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (v j : ℚ)) / (N : ℚ) = x i
    have hAG : ∀ k : Fin 4, ∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * ((c.G j k : ℤ) : ℚ) =
        if i = k then (N : ℚ) else 0 := fun k ↦ by
      have h := congrFun (congrFun (mul_comm_diag_of_evenQuat c) i) k
      rw [Matrix.mul_apply, Matrix.diagonal_apply] at h
      have h' := congrArg (Int.cast : ℤ → ℚ) h
      push_cast at h'
      exact h'
    have hsum : ∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (v j : ℚ) = (N : ℚ) * x i := by
      simp_rw [← hv]
      have hcomm : ∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * ∑ k : Fin 4, ((c.G j k : ℤ) : ℚ) * x k =
          ∑ k : Fin 4, (∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * ((c.G j k : ℤ) : ℚ)) * x k := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      rw [hcomm]
      simp only [hAG, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    field_simp [hN0]⟩

private theorem dualCarrierEquivInt_val (c : EvenQuatGram N) (v : Fin 4 → ℤ) :
    ((dualCarrierEquivInt c v : c.lattice.dualCarrier) : Fin 4 → ℚ) = dualVec c v := rfl

/-- **`c.dualTheta (N τ) = c.dual.thetaForm τ`**: the rescaled dual theta series equals the
theta series of `c.dual`. -/
theorem EvenQuatGram.dualTheta_scaleGL (c : EvenQuatGram N) (τ : ℍ) :
    c.dualTheta (scaleGL N • τ) = c.dual.thetaForm τ := by
  rw [EvenQuatGram.dualTheta, congrFun c.dual.coe_thetaForm τ,
    ZLattice.thetaSeries_apply, ZLattice.thetaSeries_apply]
  let eL : (Fin 4 → ℤ) ≃ ZLattice.dual (c.lattice.realModel c.isPosDef_lattice) :=
    (dualCarrierEquivInt c).trans (c.lattice.realModelDualEquiv c.isPosDef_lattice).toEquiv
  let eR : (Fin 4 → ℤ) ≃ c.dual.lattice.realModel c.dual.isPosDef_lattice :=
    c.dual.coordEquiv.toEquiv.trans (c.dual.lattice.realModelCarrierEquiv c.dual.isPosDef_lattice).toEquiv
  rw [← eL.tsum_eq, ← eR.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  congr 1
  have hnormL : ‖((eL v : ZLattice.dual (c.lattice.realModel c.isPosDef_lattice)) :
      c.lattice.RealModelSpace c.isPosDef_lattice)‖ ^ 2 =
      ((c.lattice.form (dualVec c v) (dualVec c v) : ℚ) : ℝ) := by
    have hcoe : ((eL v : ZLattice.dual (c.lattice.realModel c.isPosDef_lattice)) :
        c.lattice.RealModelSpace c.isPosDef_lattice) =
        c.lattice.realModelMap c.isPosDef_lattice (dualVec c v) := by
      simp only [eL, Equiv.trans_apply, LinearEquiv.coe_toEquiv, IntegralLattice.coe_realModelDualEquiv,
        dualCarrierEquivInt_val]
    rw [hcoe, ← real_inner_self_eq_norm_sq, IntegralLattice.inner_realModelMap]
  have hnormR : ‖((eR v : c.dual.lattice.realModel c.dual.isPosDef_lattice) :
      c.dual.lattice.RealModelSpace c.dual.isPosDef_lattice)‖ ^ 2 =
      ((c.dual.lattice.form (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ)) : ℚ) : ℝ) := by
    have hcoe : ((eR v : c.dual.lattice.realModel c.dual.isPosDef_lattice) :
        c.dual.lattice.RealModelSpace c.dual.isPosDef_lattice) =
        c.dual.lattice.realModelMap c.dual.isPosDef_lattice (fun i ↦ (v i : ℚ)) := by
      simp [eR, c.dual.coe_coordEquiv]
    rw [hcoe, ← real_inner_self_eq_norm_sq, IntegralLattice.inner_realModelMap]
  have hformR : ((N : ℚ) : ℝ) * ((c.lattice.form (dualVec c v) (dualVec c v) : ℚ) : ℝ) =
      ((c.dual.lattice.form (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ)) : ℚ) : ℝ) := by
    exact_mod_cast dualVec_form c v
  rw [hnormL, hnormR, coe_scaleGL_smul]
  have hformC : (N : ℂ) * ((c.lattice.form (dualVec c v) (dualVec c v) : ℚ) : ℂ) =
      ((c.dual.lattice.form (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ)) : ℚ) : ℂ) := by
    exact_mod_cast dualVec_form c v
  push_cast
  linear_combination (↑π * Complex.I * (τ : ℂ)) * hformC

/-- **Exact Fricke inversion for any `EvenQuatGram N`**:
`θ_c(w_N τ) = −N · τ² · θ_{c.dual}(τ)`. -/
theorem EvenQuatGram.thetaForm_fricke (c : EvenQuatGram N) (τ : ℍ) :
    c.thetaForm (fricke N τ) = -(N : ℂ) * (τ : ℂ) ^ 2 * c.dual.thetaForm τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfr : fricke N τ = ModularGroup.S • (scaleGL N • τ) := by
    apply UpperHalfPlane.ext
    rw [coe_fricke, UpperHalfPlane.modular_S_smul]
    change -1 / ((N : ℂ) * (τ : ℂ)) = (-((scaleGL N • τ : ℍ) : ℂ))⁻¹
    rw [coe_scaleGL_smul]
    simp [div_eq_mul_inv]
  rw [hfr, c.thetaForm_S_smul (scaleGL N • τ), c.dualTheta_scaleGL τ, coe_scaleGL_smul]
  field_simp [hN0]

/-- **Unimodular lattice isometry implies equal theta series**: if `P ∈ GL₄(ℤ)` (`det P = ±1`)
satisfies `Pᵀ * c₁.G * P = c₂.G`, then `c₁.thetaForm = c₂.thetaForm` on all of `ℍ`. -/
theorem EvenQuatGram.thetaForm_eq_of_isometry (c₁ c₂ : EvenQuatGram N)
    (P : Matrix (Fin 4) (Fin 4) ℤ) (hdet : P.det = 1 ∨ P.det = -1)
    (hG : Pᵀ * c₁.G * P = c₂.G) :
    c₁.thetaForm = c₂.thetaForm := by
  ext τ
  rw [congrFun c₁.coe_thetaForm τ, congrFun c₂.coe_thetaForm τ,
    ZLattice.thetaSeries_apply, ZLattice.thetaSeries_apply]
  let e₁ : (Fin 4 → ℤ) ≃ c₁.lattice.realModel c₁.isPosDef_lattice :=
    c₁.coordEquiv.toEquiv.trans (c₁.lattice.realModelCarrierEquiv c₁.isPosDef_lattice).toEquiv
  let e₂ : (Fin 4 → ℤ) ≃ c₂.lattice.realModel c₂.isPosDef_lattice :=
    c₂.coordEquiv.toEquiv.trans (c₂.lattice.realModelCarrierEquiv c₂.isPosDef_lattice).toEquiv
  have hs_sq : P.det * P.det = 1 := by rcases hdet with h | h <;> simp [h]
  let Q : Matrix (Fin 4) (Fin 4) ℤ := P.det • P.adjugate
  have hPQ : P * Q = 1 := by
    change P * (P.det • P.adjugate) = 1
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hs_sq, one_smul]
  have hQP : Q * P = 1 := by
    change (P.det • P.adjugate) * P = 1
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hs_sq, one_smul]
  let eP : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) :=
    { toFun := P.mulVec
      invFun := Q.mulVec
      left_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
      right_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec] }
  rw [← (eP.trans e₁).tsum_eq, ← e₂.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  congr 1
  have hnorm₁ : ‖(((eP.trans e₁) v : c₁.lattice.realModel c₁.isPosDef_lattice) :
      c₁.lattice.RealModelSpace c₁.isPosDef_lattice)‖ ^ 2 =
      ((c₁.lattice.form (fun i ↦ ((P.mulVec v) i : ℚ)) (fun i ↦ ((P.mulVec v) i : ℚ)) : ℚ) : ℝ) := by
    have hcoe : (((eP.trans e₁) v : c₁.lattice.realModel c₁.isPosDef_lattice) :
        c₁.lattice.RealModelSpace c₁.isPosDef_lattice) =
        c₁.lattice.realModelMap c₁.isPosDef_lattice (fun i ↦ ((P.mulVec v) i : ℚ)) := by
      simp [e₁, eP, c₁.coe_coordEquiv]
    rw [hcoe, ← real_inner_self_eq_norm_sq, IntegralLattice.inner_realModelMap]
  have hnorm₂ : ‖((e₂ v : c₂.lattice.realModel c₂.isPosDef_lattice) :
      c₂.lattice.RealModelSpace c₂.isPosDef_lattice)‖ ^ 2 =
      ((c₂.lattice.form (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ)) : ℚ) : ℝ) := by
    have hcoe : ((e₂ v : c₂.lattice.realModel c₂.isPosDef_lattice) :
        c₂.lattice.RealModelSpace c₂.isPosDef_lattice) =
        c₂.lattice.realModelMap c₂.isPosDef_lattice (fun i ↦ (v i : ℚ)) := by
      simp [e₂, c₂.coe_coordEquiv]
    rw [hcoe, ← real_inner_self_eq_norm_sq, IntegralLattice.inner_realModelMap]
  have hform_eq : c₁.lattice.form (fun i ↦ ((P.mulVec v) i : ℚ)) (fun i ↦ ((P.mulVec v) i : ℚ)) =
      c₂.lattice.form (fun i ↦ (v i : ℚ)) (fun i ↦ (v i : ℚ)) := by
    rw [c₁.form_lattice, c₂.form_lattice]
    let PQ : Matrix (Fin 4) (Fin 4) ℚ := P.map Int.cast
    let G1Q : Matrix (Fin 4) (Fin 4) ℚ := c₁.G.map Int.cast
    let G2Q : Matrix (Fin 4) (Fin 4) ℚ := c₂.G.map Int.cast
    let vQ : Fin 4 → ℚ := fun i ↦ (v i : ℚ)
    have hGQ : PQᵀ * G1Q * PQ = G2Q := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) hG
      simp only [Matrix.map_mul_intCast, Matrix.transpose_map] at h
      exact h
    have hPv : (fun i ↦ ((P.mulVec v) i : ℚ)) = PQ.mulVec vQ := by
      ext i; simp [PQ, vQ, Matrix.mulVec, dotProduct]
    have hLHS : ∑ i : Fin 4, ((P.mulVec v) i : ℚ) * ∑ j : Fin 4, ((c₁.G i j : ℤ) : ℚ) * ((P.mulVec v) j : ℚ) =
        dotProduct (PQ.mulVec vQ) (G1Q.mulVec (PQ.mulVec vQ)) := by
      rw [← hPv]
      simp only [dotProduct, Matrix.mulVec, G1Q, Matrix.map_apply]
    have hRHS : ∑ i : Fin 4, (v i : ℚ) * ∑ j : Fin 4, ((c₂.G i j : ℤ) : ℚ) * (v j : ℚ) =
        dotProduct vQ (G2Q.mulVec vQ) := by
      simp only [dotProduct, Matrix.mulVec, G2Q, vQ, Matrix.map_apply]
    rw [hLHS, hRHS]
    symm
    rw [← hGQ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec vQ PQᵀ (G1Q * PQ),
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec vQ G1Q PQ]
  rw [hnorm₁, hnorm₂, hform_eq]

end EvenQuatDual

end TauTrack.Siegel

namespace TauTrack.HeegnerDenom.WeightTwelve

open TauTrack TauTrack.Siegel TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.BoxSlicePure
open TauTrack.HeegnerDenom.BoxSliceBridge TauTrack.PeriodBridge TauTrack.EichlerFricke
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.BSDLadder.X0ThirtySeven (zT)
open TauTrack.BSDLadder.Kronecker (Cert)

abbrev Γ0N (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)

instance instHasDetOneΓ0N (N : ℕ) : (Γ0N N).HasDetOne where
  det_eq := by rintro _ ⟨γ, _, rfl⟩; simp

/-! ## 2. The symmetric weight-12 eta form `E₀(τ) = η(τ)¹² η(Nτ)¹²` -/

section EtaSym

theorem dvd_24_twelve_add_mul {N : ℕ} (hN : N.Prime) (hN2 : N ≠ 2) :
    24 ∣ 12 + N * 12 := by
  have hodd : N % 2 = 1 := Nat.odd_iff.mp (hN.odd_of_ne_two hN2)
  refine ⟨(N + 1) / 2, ?_⟩
  omega

theorem dvd_24_mul_twelve_add {N : ℕ} (hN : N.Prime) (hN2 : N ≠ 2) :
    24 ∣ N * 12 + 12 := by
  rw [add_comm]; exact dvd_24_twelve_add_mul hN hN2

/-- **`E₀(τ) = η(τ)¹² η(Nτ)¹² ∈ M₁₂(Γ₀(N))`** for every odd prime `N`. -/
def etaSymFormN (N : ℕ) [hp : Fact N.Prime] (hN2 : N ≠ 2) : ModularForm (Γ0N N) 12 :=
  etaTwoForm N 12 12 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (dvd_24_twelve_add_mul hp.out hN2) (dvd_24_mul_twelve_add hp.out hN2)

theorem etaSymFormN_apply (N : ℕ) [hp : Fact N.Prime] (hN2 : N ≠ 2) (τ : ℍ) :
    etaSymFormN N hN2 τ = η (τ : ℂ) ^ 12 * η ((N : ℂ) * (τ : ℂ)) ^ 12 :=
  etaTwoForm_apply N 12 12 _ _ _ _ _ _ _ τ

theorem etaSymFormN_ne_zero (N : ℕ) [hp : Fact N.Prime] (hN2 : N ≠ 2) (τ : ℍ) :
    etaSymFormN N hN2 τ ≠ 0 :=
  etaTwoForm_ne_zero N 12 12 _ _ _ _ _ _ _ τ

/-- **`E₀(τ)² = Δ(τ) · Δ(Nτ)`** on all of `ℍ`. -/
theorem etaSymFormN_sq (N : ℕ) [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (τ : ℍ) :
    etaSymFormN N hN2 τ ^ 2 = deltaFormN N τ * deltaNFormN N τ := by
  rw [etaSymFormN_apply, deltaFormN_eq_eta_pow, deltaNFormN_apply, ModularForm.discriminant,
    coe_scaleGL_smul]
  ring

/-- **Fricke law for `E₀`**: `E₀(w_N τ) = N⁶ · τ¹² · E₀(τ)`. -/
theorem etaSymFormN_fricke (N : ℕ) [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (τ : ℍ) :
    etaSymFormN N hN2 (fricke N τ) = ((N : ℂ) ^ 6) * (τ : ℂ) ^ 12 * etaSymFormN N hN2 τ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hNτ_im : 0 < ((N : ℂ) * (τ : ℂ)).im := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul]
    exact mul_pos hNpos τ.im_pos
  have hfr_pt : ((fricke N τ : ℍ) : ℂ) = -1 / ((N : ℂ) * (τ : ℂ)) := coe_fricke N τ
  have hNfr_pt : (N : ℂ) * ((fricke N τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [hfr_pt]; field_simp [hN0, hτ0]
  have hη1 : η ((fricke N τ : ℍ) : ℂ) =
      Complex.sqrt (-Complex.I * ((N : ℂ) * (τ : ℂ))) * η ((N : ℂ) * (τ : ℂ)) := by
    rw [hfr_pt, eta_neg_one_div hNτ_im]
  have hη2 : η ((N : ℂ) * ((fricke N τ : ℍ) : ℂ)) =
      Complex.sqrt (-Complex.I * (τ : ℂ)) * η (τ : ℂ) := by
    rw [hNfr_pt, eta_neg_one_div τ.im_pos]
  have h12 : ∀ z : ℂ, Complex.sqrt z ^ 12 = z ^ 6 := fun z ↦ by
    rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Complex.sq_sqrt]
  rw [etaSymFormN_apply, etaSymFormN_apply, hη1, hη2, mul_pow, mul_pow, h12, h12]
  have hI6 : (-Complex.I) ^ 6 * (-Complex.I) ^ 6 = 1 := by
    rw [← pow_add, show (6 + 6 : ℕ) = 2 * 6 by norm_num, pow_mul]
    simp only [neg_sq, Complex.I_sq]
    norm_num
  linear_combination ((N : ℂ) ^ 6 * (τ : ℂ) ^ 12 * η (τ : ℂ) ^ 12 * η ((N : ℂ) * (τ : ℂ)) ^ 12) * hI6

/-- Integral `q`-expansion `q^{(N+1)/2} · pent¹² · pent_N¹²` of `E₀`. -/
def etaSymZ (N : ℕ) [NeZero N] : ℤ⟦X⟧ := etaTwoZ N 12 12 ((N + 1) / 2)

theorem map_etaSymZ (N : ℕ) [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) :
    PowerSeries.map (Int.castRingHom ℂ) (etaSymZ N) = qExpansion 1 (etaSymFormN N hN2) := by
  have hv : (12 + N * 12) / 24 = (N + 1) / 2 := by
    have hodd : N % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hN2)
    omega
  rw [etaSymZ, ← hv]
  exact map_etaTwoZ N 12 12 _ _ _ _ _ _ _

theorem cert_etaSymZ_pure {N : ℕ} [NeZero N] {B : ℤ} {K : ℕ} {eP mP ePN mPN : ℤ}
    (hP : Cert B K (PowerSeries.pentagonalSeries ℤ) eP mP)
    (hPN : Cert B K (PowerSeries.expand N (NeZero.ne N) (PowerSeries.pentagonalSeries ℤ)) ePN mPN) :
    Cert B K (etaSymZ N)
      (mulModP (B ^ (K + 1)) (powModP (B ^ (K + 1)) B ((N + 1) / 2))
        (mulModP (B ^ (K + 1)) (powModP (B ^ (K + 1)) eP 12) (powModP (B ^ (K + 1)) ePN 12)))
      (1 * (mP ^ 12 * mPN ^ 12)) :=
  cert_etaTwoZ_pure 12 12 ((N + 1) / 2) hP hPN

end EtaSym

/-! ## 3. Fricke-dual modular forms (`FrickeDualMF`) and `IsGamma0Fn` ratios -/

/-- A modular form `form ∈ M_k(Γ₀(N))` with rational `q`-expansion at `∞` together with a Fricke
partner `dual ∈ M_k(Γ₀(N))` with rational `q`-expansion at `∞` satisfying
`form (w_N τ) = τ^k · dual τ` on all of `ℍ`. -/
structure FrickeDualMF (N : ℕ) [NeZero N] (k : ℕ) where
  form : ModularForm (Γ0N N) (k : ℤ)
  dual : ModularForm (Γ0N N) (k : ℤ)
  mer : MeromorphicAt (cuspFunction 1 form) 0
  qRat : TauCeti.UpperHalfPlane.laurentQExpansion 1 form ∈ coeffSeries ℚ
  merDual : MeromorphicAt (cuspFunction 1 dual) 0
  qRatDual : TauCeti.UpperHalfPlane.laurentQExpansion 1 dual ∈ coeffSeries ℚ
  fricke_eq : ∀ τ : ℍ, form (fricke N τ) = (τ : ℂ) ^ k * dual τ

namespace FrickeDualMF

variable {N : ℕ} [NeZero N]

/-- Build a `FrickeDualMF` from integral `q`-expansions of `form` and `dual`. -/
def ofIntQExp {k : ℕ} (form dual : ModularForm (Γ0N N) (k : ℤ)) (MZ MZ' : ℤ⟦X⟧)
    (hM : PowerSeries.map (Int.castRingHom ℂ) MZ = qExpansion 1 form)
    (hM' : PowerSeries.map (Int.castRingHom ℂ) MZ' = qExpansion 1 dual)
    (hfr : ∀ τ : ℍ, form (fricke N τ) = (τ : ℂ) ^ k * dual τ) : FrickeDualMF N k where
  form := form
  dual := dual
  mer := (mer_and_coeff_rat_of_mf form MZ hM).1
  qRat := (mer_and_coeff_rat_of_mf form MZ hM).2
  merDual := (mer_and_coeff_rat_of_mf dual MZ' hM').1
  qRatDual := (mer_and_coeff_rat_of_mf dual MZ' hM').2
  fricke_eq := hfr

def add {k : ℕ} (A B : FrickeDualMF N k) : FrickeDualMF N k where
  form := A.form + B.form
  dual := A.dual + B.dual
  mer := (mer_and_coeff_rat_add ⟨A.mer, A.qRat⟩ ⟨B.mer, B.qRat⟩).1
  qRat := (mer_and_coeff_rat_add ⟨A.mer, A.qRat⟩ ⟨B.mer, B.qRat⟩).2
  merDual := (mer_and_coeff_rat_add ⟨A.merDual, A.qRatDual⟩ ⟨B.merDual, B.qRatDual⟩).1
  qRatDual := (mer_and_coeff_rat_add ⟨A.merDual, A.qRatDual⟩ ⟨B.merDual, B.qRatDual⟩).2
  fricke_eq τ := by
    change A.form (fricke N τ) + B.form (fricke N τ) = (τ : ℂ) ^ k * (A.dual τ + B.dual τ)
    rw [A.fricke_eq, B.fricke_eq]; ring

def sub {k : ℕ} (A B : FrickeDualMF N k) : FrickeDualMF N k where
  form := A.form - B.form
  dual := A.dual - B.dual
  mer := (mer_and_coeff_rat_sub ⟨A.mer, A.qRat⟩ ⟨B.mer, B.qRat⟩).1
  qRat := (mer_and_coeff_rat_sub ⟨A.mer, A.qRat⟩ ⟨B.mer, B.qRat⟩).2
  merDual := (mer_and_coeff_rat_sub ⟨A.merDual, A.qRatDual⟩ ⟨B.merDual, B.qRatDual⟩).1
  qRatDual := (mer_and_coeff_rat_sub ⟨A.merDual, A.qRatDual⟩ ⟨B.merDual, B.qRatDual⟩).2
  fricke_eq τ := by
    change A.form (fricke N τ) - B.form (fricke N τ) = (τ : ℂ) ^ k * (A.dual τ - B.dual τ)
    rw [A.fricke_eq, B.fricke_eq]; ring

def smul {k : ℕ} (c : ℚ) (A : FrickeDualMF N k) : FrickeDualMF N k where
  form := (c : ℂ) • A.form
  dual := (c : ℂ) • A.dual
  mer := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const c) ⟨A.mer, A.qRat⟩).1
  qRat := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const c) ⟨A.mer, A.qRat⟩).2
  merDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const c) ⟨A.merDual, A.qRatDual⟩).1
  qRatDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const c) ⟨A.merDual, A.qRatDual⟩).2
  fricke_eq τ := by
    change (c : ℂ) * A.form (fricke N τ) = (τ : ℂ) ^ k * ((c : ℂ) * A.dual τ)
    rw [A.fricke_eq]; ring

@[no_expose] def zero (k : ℕ) : FrickeDualMF N k where
  form := 0
  dual := 0
  mer := (mer_and_coeff_rat_const 0).1
  qRat := (mer_and_coeff_rat_const 0).2
  merDual := (mer_and_coeff_rat_const 0).1
  qRatDual := (mer_and_coeff_rat_const 0).2
  fricke_eq τ := by simp

def mul {k₁ k₂ : ℕ} (A : FrickeDualMF N k₁) (B : FrickeDualMF N k₂) :
    FrickeDualMF N (k₁ + k₂) where
  form := ModularForm.mcast (by push_cast; ring) (A.form.mul B.form)
  dual := ModularForm.mcast (by push_cast; ring) (A.dual.mul B.dual)
  mer := (mer_and_coeff_rat_mul ⟨A.mer, A.qRat⟩ ⟨B.mer, B.qRat⟩).1
  qRat := (mer_and_coeff_rat_mul ⟨A.mer, A.qRat⟩ ⟨B.mer, B.qRat⟩).2
  merDual := (mer_and_coeff_rat_mul ⟨A.merDual, A.qRatDual⟩ ⟨B.merDual, B.qRatDual⟩).1
  qRatDual := (mer_and_coeff_rat_mul ⟨A.merDual, A.qRatDual⟩ ⟨B.merDual, B.qRatDual⟩).2
  fricke_eq τ := by
    change A.form (fricke N τ) * B.form (fricke N τ) =
      (τ : ℂ) ^ (k₁ + k₂) * (A.dual τ * B.dual τ)
    rw [A.fricke_eq, B.fricke_eq, pow_add]; ring

@[no_expose] def one : FrickeDualMF N 0 where
  form := ModularForm.const (1 : ℂ)
  dual := ModularForm.const (1 : ℂ)
  mer := (mer_and_coeff_rat_const 1).1
  qRat := (mer_and_coeff_rat_const 1).2
  merDual := (mer_and_coeff_rat_const 1).1
  qRatDual := (mer_and_coeff_rat_const 1).2
  fricke_eq _ := by simp

theorem mer_and_coeff_rat_pow {F : ℍ → ℂ}
    (hF : MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ) :
    ∀ n : ℕ, MeromorphicAt (cuspFunction 1 (fun τ ↦ F τ ^ n)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ F τ ^ n) ∈ coeffSeries ℚ
  | 0 => by
      simpa only [pow_zero, Rat.cast_one] using mer_and_coeff_rat_const (1 : ℚ)
  | n + 1 => by
      have ih := mer_and_coeff_rat_pow hF n
      have hmul := mer_and_coeff_rat_mul ih hF
      refine mer_and_coeff_rat_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_) hmul
      simp only [Pi.mul_apply, pow_succ]

def pow {k : ℕ} (A : FrickeDualMF N k) (n : ℕ) : FrickeDualMF N (n * k) :=
  let Fpow : ModularForm (Γ0N N) ((n * k : ℕ) : ℤ) :=
    ModularForm.mcast (by push_cast; rfl) (mfPowN A.form n)
  let Dpow : ModularForm (Γ0N N) ((n * k : ℕ) : ℤ) :=
    ModularForm.mcast (by push_cast; rfl) (mfPowN A.dual n)
  have hF_eq : ∀ τ : ℍ, Fpow τ = A.form τ ^ n := mfPowN_apply A.form n
  have hD_eq : ∀ τ : ℍ, Dpow τ = A.dual τ ^ n := mfPowN_apply A.dual n
  let hF := mer_and_coeff_rat_of_eventuallyEq (F := ⇑Fpow) (G := fun τ ↦ A.form τ ^ n)
    (Filter.Eventually.of_forall hF_eq) (mer_and_coeff_rat_pow ⟨A.mer, A.qRat⟩ n)
  let hD := mer_and_coeff_rat_of_eventuallyEq (F := ⇑Dpow) (G := fun τ ↦ A.dual τ ^ n)
    (Filter.Eventually.of_forall hD_eq) (mer_and_coeff_rat_pow ⟨A.merDual, A.qRatDual⟩ n)
  { form := Fpow
    dual := Dpow
    mer := hF.1
    qRat := hF.2
    merDual := hD.1
    qRatDual := hD.2
    fricke_eq := fun τ ↦ by
      rw [hF_eq (fricke N τ), hD_eq τ, A.fricke_eq, mul_pow, ← pow_mul, mul_comm k n] }

@[simp] theorem pow_form_apply {k : ℕ} (A : FrickeDualMF N k) (n : ℕ) (τ : ℍ) :
    (A.pow n).form τ = A.form τ ^ n := mfPowN_apply A.form n τ

@[simp] theorem pow_dual_apply {k : ℕ} (A : FrickeDualMF N k) (n : ℕ) (τ : ℍ) :
    (A.pow n).dual τ = A.dual τ ^ n := mfPowN_apply A.dual n τ

/-- **Direct `IsGamma0Fn` for `M^n / D^m`** whenever `n * k₁ = m * k₂` and `D ≠ 0` on `ℍ`
(opaque `Prop`, zero `mfPowN`/`mcast` unfolding!). -/
theorem pow_div_pow_isGamma0Fn {k₁ k₂ : ℕ} (M : FrickeDualMF N k₁) (D : FrickeDualMF N k₂)
    (n m : ℕ) (hwt : n * k₁ = m * k₂) (hD : ∀ τ : ℍ, D.form τ ≠ 0) :
    IsGamma0Fn N ℚ (fun τ : ℍ ↦ M.form τ ^ n / D.form τ ^ m) := by
  have hinv : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ,
      M.form (γ • τ) ^ n / D.form (γ • τ) ^ m = M.form τ ^ n / D.form τ ^ m := by
    intro γ hγ τ
    have hM := congrFun (M.form.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) τ
    have hD' := congrFun (D.form.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) τ
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply] at hM hD'
    have hd := denom_ne_zero γ τ
    have hM' : M.form (γ • τ) = denom γ τ ^ k₁ * M.form τ := by
      have h1 : M.form (γ • τ) * denom γ τ ^ (-(k₁ : ℤ)) = M.form τ := hM
      rw [← h1, _root_.zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k₁ hd]
    have hD'' : D.form (γ • τ) = denom γ τ ^ k₂ * D.form τ := by
      have h1 : D.form (γ • τ) * denom γ τ ^ (-(k₂ : ℤ)) = D.form τ := hD'
      rw [← h1, _root_.zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k₂ hd]
    rw [hM', hD'', mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k₁ n, mul_comm k₂ m, hwt]
    exact mul_div_mul_left _ _ (pow_ne_zero (m * k₂) hd)
  have hmc := mer_and_coeff_rat_div
    (mer_and_coeff_rat_pow ⟨M.mer, M.qRat⟩ n) (mer_and_coeff_rat_pow ⟨D.mer, D.qRat⟩ m)
  have hmc_fr : MeromorphicAt (cuspFunction 1 ((fun τ ↦ M.form τ ^ n / D.form τ ^ m) ∘ fricke N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1
        ((fun τ ↦ M.form τ ^ n / D.form τ ^ m) ∘ fricke N) ∈ coeffSeries ℚ := by
    refine mer_and_coeff_rat_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
      (mer_and_coeff_rat_div (mer_and_coeff_rat_pow ⟨M.merDual, M.qRatDual⟩ n)
        (mer_and_coeff_rat_pow ⟨D.merDual, D.qRatDual⟩ m))
    simp only [Function.comp_apply, Pi.div_apply, M.fricke_eq, D.fricke_eq, mul_pow, ← pow_mul,
      mul_comm k₁ n, mul_comm k₂ m, hwt]
    exact mul_div_mul_left _ _ (pow_ne_zero (m * k₂) τ.ne_zero)
  exact
    { mdiff := (M.form.holo'.pow n).div (D.form.holo'.pow m) (fun τ ↦ pow_ne_zero m (hD τ))
      inv := hinv
      mer := hmc.1
      coeff := hmc.2
      mer_fricke := hmc_fr.1
      coeff_fricke := hmc_fr.2 }

/-- **Direct `IsGamma0Fn` for `(G · F^n) / D^m`** whenever `kG + n * kF = m * kD` and `D ≠ 0` on `ℍ`. -/
theorem mul_pow_div_pow_isGamma0Fn {kG kF kD : ℕ}
    (G : FrickeDualMF N kG) (F : FrickeDualMF N kF) (D : FrickeDualMF N kD)
    (n m : ℕ) (hwt : kG + n * kF = m * kD) (hD : ∀ τ : ℍ, D.form τ ≠ 0) :
    IsGamma0Fn N ℚ (fun τ : ℍ ↦ G.form τ * F.form τ ^ n / D.form τ ^ m) := by
  have hinv : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ,
      G.form (γ • τ) * F.form (γ • τ) ^ n / D.form (γ • τ) ^ m =
        G.form τ * F.form τ ^ n / D.form τ ^ m := by
    intro γ hγ τ
    have hG := congrFun (G.form.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) τ
    have hF := congrFun (F.form.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) τ
    have hD' := congrFun (D.form.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) τ
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply] at hG hF hD'
    have hd := denom_ne_zero γ τ
    have hG' : G.form (γ • τ) = denom γ τ ^ kG * G.form τ := by
      have h1 : G.form (γ • τ) * denom γ τ ^ (-(kG : ℤ)) = G.form τ := hG
      rw [← h1, _root_.zpow_neg, zpow_natCast]; field_simp [pow_ne_zero kG hd]
    have hF' : F.form (γ • τ) = denom γ τ ^ kF * F.form τ := by
      have h1 : F.form (γ • τ) * denom γ τ ^ (-(kF : ℤ)) = F.form τ := hF
      rw [← h1, _root_.zpow_neg, zpow_natCast]; field_simp [pow_ne_zero kF hd]
    have hD'' : D.form (γ • τ) = denom γ τ ^ kD * D.form τ := by
      have h1 : D.form (γ • τ) * denom γ τ ^ (-(kD : ℤ)) = D.form τ := hD'
      rw [← h1, _root_.zpow_neg, zpow_natCast]; field_simp [pow_ne_zero kD hd]
    rw [hG', hF', hD'', mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm kF n, mul_comm kD m]
    have hnum : denom γ τ ^ kG * G.form τ * (denom γ τ ^ (n * kF) * F.form τ ^ n) =
        denom γ τ ^ (m * kD) * (G.form τ * F.form τ ^ n) := by
      rw [← hwt, pow_add]; ring
    rw [hnum]
    exact mul_div_mul_left _ _ (pow_ne_zero (m * kD) hd)
  have hmc := mer_and_coeff_rat_div
    (mer_and_coeff_rat_mul ⟨G.mer, G.qRat⟩ (mer_and_coeff_rat_pow ⟨F.mer, F.qRat⟩ n))
    (mer_and_coeff_rat_pow ⟨D.mer, D.qRat⟩ m)
  have hmc_fr : MeromorphicAt
      (cuspFunction 1 ((fun τ ↦ G.form τ * F.form τ ^ n / D.form τ ^ m) ∘ fricke N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1
        ((fun τ ↦ G.form τ * F.form τ ^ n / D.form τ ^ m) ∘ fricke N) ∈ coeffSeries ℚ := by
    refine mer_and_coeff_rat_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
      (mer_and_coeff_rat_div
        (mer_and_coeff_rat_mul ⟨G.merDual, G.qRatDual⟩ (mer_and_coeff_rat_pow ⟨F.merDual, F.qRatDual⟩ n))
        (mer_and_coeff_rat_pow ⟨D.merDual, D.qRatDual⟩ m))
    simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, G.fricke_eq, F.fricke_eq, D.fricke_eq,
      mul_pow, ← pow_mul, mul_comm kF n, mul_comm kD m]
    have hnum : (τ : ℂ) ^ kG * G.dual τ * ((τ : ℂ) ^ (n * kF) * F.dual τ ^ n) =
        (τ : ℂ) ^ (m * kD) * (G.dual τ * F.dual τ ^ n) := by
      rw [← hwt, pow_add]; ring
    rw [hnum]
    exact mul_div_mul_left _ _ (pow_ne_zero (m * kD) τ.ne_zero)
  exact
    { mdiff := (G.form.holo'.mul (F.form.holo'.pow n)).div (D.form.holo'.pow m)
        (fun τ ↦ pow_ne_zero m (hD τ))
      inv := hinv
      mer := hmc.1
      coeff := hmc.2
      mer_fricke := hmc_fr.1
      coeff_fricke := hmc_fr.2 }

/-- **Every ratio `M / D` of same-weight `FrickeDualMF`s with nonvanishing denominator lies in
`IsGamma0Fn N ℚ`.** -/
theorem div_isGamma0Fn {k : ℕ} (M D : FrickeDualMF N k) (hD : ∀ τ : ℍ, D.form τ ≠ 0) :
    IsGamma0Fn N ℚ (fun τ : ℍ ↦ M.form τ / D.form τ) := by
  have h := pow_div_pow_isGamma0Fn M D 1 1 (by ring) hD
  simpa only [pow_one] using h

/-- **`FrickeDualMF` for `E₀(τ) = η(τ)¹² η(Nτ)¹²`**. -/
def etaSym (N : ℕ) [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) : FrickeDualMF N 12 :=
  let E0 := etaSymFormN N hN2
  let hE0 := mer_and_coeff_rat_of_mf E0 (etaSymZ N) (map_etaSymZ N hN2)
  { form := E0
    dual := (((N : ℚ) ^ 6 : ℚ) : ℂ) • E0
    mer := hE0.1
    qRat := hE0.2
    merDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const ((N : ℚ) ^ 6)) hE0).1
    qRatDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const ((N : ℚ) ^ 6)) hE0).2
    fricke_eq := fun τ ↦ by
      change E0 (fricke N τ) = (τ : ℂ) ^ 12 * (((((N : ℚ) ^ 6 : ℚ) : ℂ)) * E0 τ)
      rw [etaSymFormN_fricke N hN2 τ]; push_cast; ring }

@[simp] theorem etaSym_form (N : ℕ) [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) :
    (FrickeDualMF.etaSym N hN2).form = etaSymFormN N hN2 := rfl

/-- **`FrickeDualMF` for `E₄(τ)`** (`E₄(w_N τ) = N⁴ τ⁴ E₄(Nτ)`). -/
def E4 (N : ℕ) [NeZero N] : FrickeDualMF N 4 :=
  let h4 := mer_and_coeff_rat_of_mf (e4Form N) e4Z (map_e4Z N)
  let h4N := mer_and_coeff_rat_of_mf (e4NForm N) (e4NZ N) (map_e4NZ N)
  { form := e4Form N
    dual := (((N : ℚ) ^ 4 : ℚ) : ℂ) • e4NForm N
    mer := h4.1
    qRat := h4.2
    merDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const ((N : ℚ) ^ 4)) h4N).1
    qRatDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const ((N : ℚ) ^ 4)) h4N).2
    fricke_eq := fun τ ↦ by
      have hfr : fricke N τ = ModularGroup.S • (scaleGL N • τ) := by
        apply UpperHalfPlane.ext
        rw [coe_fricke, UpperHalfPlane.modular_S_smul]
        change -1 / ((N : ℂ) * (τ : ℂ)) = (-((scaleGL N • τ : ℍ) : ℂ))⁻¹
        rw [coe_scaleGL_smul]; simp [div_eq_mul_inv]
      change ModularForm.E₄ (fricke N τ) =
        (τ : ℂ) ^ 4 * (((((N : ℚ) ^ 4 : ℚ) : ℂ)) * e4NForm N τ)
      rw [hfr, E₄_smul, ModularGroup.denom_S, coe_scaleGL_smul, e4NForm_apply]
      push_cast; ring }

/-- **`FrickeDualMF` for `E₄(Nτ)`** (`E₄(N · w_N τ) = τ⁴ E₄(τ)`). -/
def E4N (N : ℕ) [NeZero N] : FrickeDualMF N 4 :=
  let h4 := mer_and_coeff_rat_of_mf (e4Form N) e4Z (map_e4Z N)
  let h4N := mer_and_coeff_rat_of_mf (e4NForm N) (e4NZ N) (map_e4NZ N)
  { form := e4NForm N
    dual := e4Form N
    mer := h4N.1
    qRat := h4N.2
    merDual := h4.1
    qRatDual := h4.2
    fricke_eq := fun τ ↦ by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hsc : scaleGL N • fricke N τ = ModularGroup.S • τ := by
        apply UpperHalfPlane.ext
        rw [coe_scaleGL_smul, coe_fricke, UpperHalfPlane.modular_S_smul]
        field_simp [hN0, τ.ne_zero]
      change e4NForm N (fricke N τ) = (τ : ℂ) ^ 4 * e4Form N τ
      rw [e4NForm_apply, hsc, E₄_smul, ModularGroup.denom_S, e4Form_apply] }

/-- **`FrickeDualMF` for `E₆(τ)`** (`E₆(w_N τ) = N⁶ τ⁶ E₆(Nτ)`). -/
def E6 (N : ℕ) [NeZero N] : FrickeDualMF N 6 :=
  let h6 := mer_and_coeff_rat_of_mf (e6Form N) e6Z (map_e6Z N)
  let h6N := mer_and_coeff_rat_of_mf (e6NForm N) (e6NZ N) (map_e6NZ N)
  { form := e6Form N
    dual := (((N : ℚ) ^ 6 : ℚ) : ℂ) • e6NForm N
    mer := h6.1
    qRat := h6.2
    merDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const ((N : ℚ) ^ 6)) h6N).1
    qRatDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const ((N : ℚ) ^ 6)) h6N).2
    fricke_eq := fun τ ↦ by
      have hfr : fricke N τ = ModularGroup.S • (scaleGL N • τ) := by
        apply UpperHalfPlane.ext
        rw [coe_fricke, UpperHalfPlane.modular_S_smul]
        change -1 / ((N : ℂ) * (τ : ℂ)) = (-((scaleGL N • τ : ℍ) : ℂ))⁻¹
        rw [coe_scaleGL_smul]; simp [div_eq_mul_inv]
      change ModularForm.E₆ (fricke N τ) =
        (τ : ℂ) ^ 6 * (((((N : ℚ) ^ 6 : ℚ) : ℂ)) * e6NForm N τ)
      rw [hfr, E₆_smul, ModularGroup.denom_S, coe_scaleGL_smul, e6NForm_apply]
      push_cast; ring }

/-- **`FrickeDualMF` for `E₆(Nτ)`** (`E₆(N · w_N τ) = τ⁶ E₆(τ)`). -/
def E6N (N : ℕ) [NeZero N] : FrickeDualMF N 6 :=
  let h6 := mer_and_coeff_rat_of_mf (e6Form N) e6Z (map_e6Z N)
  let h6N := mer_and_coeff_rat_of_mf (e6NForm N) (e6NZ N) (map_e6NZ N)
  { form := e6NForm N
    dual := e6Form N
    mer := h6N.1
    qRat := h6N.2
    merDual := h6.1
    qRatDual := h6.2
    fricke_eq := fun τ ↦ by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hsc : scaleGL N • fricke N τ = ModularGroup.S • τ := by
        apply UpperHalfPlane.ext
        rw [coe_scaleGL_smul, coe_fricke, UpperHalfPlane.modular_S_smul]
        field_simp [hN0, τ.ne_zero]
      change e6NForm N (fricke N τ) = (τ : ℂ) ^ 6 * e6Form N τ
      rw [e6NForm_apply, hsc, E₆_smul, ModularGroup.denom_S, e6Form_apply] }

noncomputable def quatThetaZ (c : EvenQuatGram N) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m ↦ (c.lattice.representationNumber (2 * m) : ℤ)

theorem map_quatThetaZ (c : EvenQuatGram N) :
    PowerSeries.map (Int.castRingHom ℂ) (quatThetaZ c) = qExpansion 1 c.thetaForm := by
  ext m
  rw [PowerSeries.coeff_map, quatThetaZ, PowerSeries.coeff_mk, c.qExpansion_thetaForm_coeff]
  simp

/-- **`FrickeDualMF` for any `EvenQuatGram N` theta series**:
`θ_c(w_N τ) = τ² · (−N · θ_{c.dual}(τ))`. -/
def thetaOfEvenQuat (c : EvenQuatGram N) : FrickeDualMF N 2 :=
  let hc := mer_and_coeff_rat_of_mf c.thetaForm (quatThetaZ c) (map_quatThetaZ c)
  let hd := mer_and_coeff_rat_of_mf c.dual.thetaForm (quatThetaZ c.dual) (map_quatThetaZ c.dual)
  { form := c.thetaForm
    dual := ((-(N : ℚ) : ℚ) : ℂ) • c.dual.thetaForm
    mer := hc.1
    qRat := hc.2
    merDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const (-(N : ℚ))) hd).1
    qRatDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const (-(N : ℚ))) hd).2
    fricke_eq := fun τ ↦ by
      change c.thetaForm (fricke N τ) = (τ : ℂ) ^ 2 * (((-(N : ℚ) : ℚ) : ℂ) * c.dual.thetaForm τ)
      rw [c.thetaForm_fricke τ]; push_cast; ring }

/-- Fricke-dual partner of an even-weight `FrickeDualMF`: swaps `form` and `dual` (multiplying
the second dual by `N^k`, since `w_N(w_N τ) = τ` and `(-1)^k = 1`). -/
def frickeDualEven {k : ℕ} (hk : Even k) (A : FrickeDualMF N k) : FrickeDualMF N k where
  form := A.dual
  dual := (((N : ℚ) ^ k : ℚ) : ℂ) • A.form
  mer := A.merDual
  qRat := A.qRatDual
  merDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const ((N : ℚ) ^ k)) ⟨A.mer, A.qRat⟩).1
  qRatDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const ((N : ℚ) ^ k)) ⟨A.mer, A.qRat⟩).2
  fricke_eq τ := by
    have h := A.fricke_eq (fricke N τ)
    rw [fricke_fricke, coe_fricke] at h
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    have hneg1 : (-1 : ℂ) ^ k = 1 := Even.neg_one_pow hk
    have hpow : (-1 / ((N : ℂ) * (τ : ℂ))) ^ k = 1 / ((N : ℂ) ^ k * (τ : ℂ) ^ k) := by
      rw [div_pow, hneg1, mul_pow]
    rw [hpow] at h
    change A.dual (fricke N τ) = (τ : ℂ) ^ k * (((((N : ℚ) ^ k : ℚ) : ℂ)) * A.form τ)
    have hNk : (N : ℂ) ^ k ≠ 0 := pow_ne_zero k hN0
    have hτk : (τ : ℂ) ^ k ≠ 0 := pow_ne_zero k hτ0
    push_cast
    have h' := congrArg (· * ((N : ℂ) ^ k * (τ : ℂ) ^ k)) h
    field_simp [hNk, hτk] at h' ⊢
    linear_combination -h'

end FrickeDualMF

/-! ## 4. The `T₂`-product operator on `M_k(Γ₀(N))` and `∏_{T₂} (Δ · Δ_N) = (Δ · Δ_N)³` -/

section HeckeProdTwo

/-- The three matrices `[[2,0],[0,1]]`, `[[1,0],[0,2]]`, `[[1,1],[0,2]]` of `primitiveReps 2`. -/
def mat2A0 : FixedDetMatrix (Fin 2) ℤ 2 := ⟨!![(2 : ℤ), 0; 0, 1], by simp⟩
def mat2A1 : FixedDetMatrix (Fin 2) ℤ 2 := ⟨!![(1 : ℤ), 0; 0, 2], by simp⟩
def mat2A2 : FixedDetMatrix (Fin 2) ℤ 2 := ⟨!![(1 : ℤ), 1; 0, 2], by simp⟩

/-- Exact membership `A ∈ primitiveReps 2 ↔ A = mat2A0 ∨ A = mat2A1 ∨ A = mat2A2`. -/
theorem mem_primitiveReps_two (A : FixedDetMatrix (Fin 2) ℤ 2) :
    A ∈ primitiveReps (2 : ℤ) ↔ A = mat2A0 ∨ A = mat2A1 ∨ A = mat2A2 := by
  rw [mem_primitiveReps]
  constructor
  · rintro ⟨⟨h10, h00, h01_lo, h01_hi⟩, _⟩
    have hdet : A.val 0 0 * A.val 1 1 = 2 := by
      have hd := A.prop
      rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
      exact hd
    have h11_pos : 0 < A.val 1 1 := by nlinarith
    have h00_le : A.val 0 0 ≤ 2 := by nlinarith
    have hcases : (A.val 0 0 = 2 ∧ A.val 1 1 = 1) ∨ (A.val 0 0 = 1 ∧ A.val 1 1 = 2) := by
      have h00_cases : A.val 0 0 = 1 ∨ A.val 0 0 = 2 := by omega
      rcases h00_cases with h | h
      · exact Or.inr ⟨h, by nlinarith⟩
      · exact Or.inl ⟨h, by nlinarith⟩
    rcases hcases with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · left
      have hb_abs : |A.val 0 1| < 1 := by simpa [hd] using h01_hi
      have hb : A.val 0 1 = 0 := by rw [abs_of_nonneg h01_lo] at hb_abs; omega
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mat2A0, ha, hb, h10, hd]
    · have hb_abs : |A.val 0 1| < 2 := by simpa [hd] using h01_hi
      have hb_le : A.val 0 1 < 2 := by rwa [abs_of_nonneg h01_lo] at hb_abs
      rcases (by omega : A.val 0 1 = 0 ∨ A.val 0 1 = 1) with hb | hb
      · right; left
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mat2A1, ha, hb, h10, hd]
      · right; right
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mat2A2, ha, hb, h10, hd]
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨by simp [mat2A0], by simp [mat2A0], by simp [mat2A0], by simp [mat2A0]⟩,
        ⟨(Matrix.entryAddMonoidHom ℤ 1 1).toIntLinearMap, by simp [mat2A0]⟩⟩
    · exact ⟨⟨by simp [mat2A1], by simp [mat2A1], by simp [mat2A1], by simp [mat2A1]⟩,
        ⟨(Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap, rfl⟩⟩
    · exact ⟨⟨by simp [mat2A2], by simp [mat2A2], by simp [mat2A2], by simp [mat2A2]⟩,
        ⟨(Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap, rfl⟩⟩

theorem mat2_ne_01 : mat2A0 ≠ mat2A1 := fun h ↦ by
  have := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ 2 ↦ M.val 0 0) h; simp [mat2A0, mat2A1] at this

theorem mat2_ne_02 : mat2A0 ≠ mat2A2 := fun h ↦ by
  have := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ 2 ↦ M.val 0 0) h; simp [mat2A0, mat2A2] at this

theorem mat2_ne_12 : mat2A1 ≠ mat2A2 := fun h ↦ by
  have := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ 2 ↦ M.val 0 1) h; simp [mat2A1, mat2A2] at this

/-- The three `T₂` upper-half-plane translates: `2 τ`, `τ / 2`, `(τ + 1) / 2`. -/
def tauA0 (τ : ℍ) : ℍ := toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A0 • τ
def tauA1 (τ : ℍ) : ℍ := toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A1 • τ
def tauA2 (τ : ℍ) : ℍ := toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A2 • τ

theorem coe_tauA0 (τ : ℍ) : (tauA0 τ : ℂ) = 2 * (τ : ℂ) := by
  rw [tauA0, UpperHalfPlane.coe_smul_of_det_pos (by rw [det_toGLReal]; norm_num)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
  simp [mat2A0]

theorem coe_tauA1 (τ : ℍ) : (tauA1 τ : ℂ) = (τ : ℂ) / 2 := by
  rw [tauA1, UpperHalfPlane.coe_smul_of_det_pos (by rw [det_toGLReal]; norm_num)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
  simp [mat2A1]

theorem coe_tauA2 (τ : ℍ) : (tauA2 τ : ℂ) = ((τ : ℂ) + 1) / 2 := by
  rw [tauA2, UpperHalfPlane.coe_smul_of_det_pos (by rw [det_toGLReal]; norm_num)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
  simp [mat2A2]

/-- Pointwise `T₂`-product `F(2τ) · F(τ/2) · F((τ+1)/2)`. -/
def heckeProdTwoFun (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  F (tauA0 τ) * F (tauA1 τ) * F (tauA2 τ)

theorem prod_primitiveReps_two (F : ℍ → ℂ) (τ : ℍ) :
    ∏ A ∈ primitiveReps (2 : ℤ), F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ) =
      heckeProdTwoFun F τ := by
  classical
  have hset : primitiveReps (2 : ℤ) = {mat2A0, mat2A1, mat2A2} := by
    ext A; rw [mem_primitiveReps_two]; simp
  rw [hset, Finset.prod_insert (by simp [mat2_ne_01, mat2_ne_02]),
    Finset.prod_pair mat2_ne_12, heckeProdTwoFun, tauA0, tauA1, tauA2]
  ring

/-- Helper: build an `SL(2, ℤ)` element in `Gamma0 N` from 4 entries. -/
private def mkGamma0 {N : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) (hN : (N : ℤ) ∣ c) :
    {γ : SL(2, ℤ) // γ ∈ Gamma0 N} :=
  ⟨⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact hdet⟩,
    mem_Gamma0_iff_dvd.mpr hN⟩

private theorem apply_smul_mf {N : ℕ} {k : ℤ} (F : ModularForm (Γ0N N) k)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (w : ℍ) :
    F (γ • w) = denom γ w ^ k * F w := by
  have h := congrFun (F.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) w
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_slash_apply] at h
  have hd := denom_ne_zero γ w
  have h' : F (γ • w) * denom γ w ^ (-k) = F w := h
  rw [← h', _root_.zpow_neg]
  field_simp [hd]

private theorem smul_tau_eq_of_mat_eq (g : SL(2, ℤ)) (A B : FixedDetMatrix (Fin 2) ℤ 2)
    (γ : SL(2, ℤ))
    (h : A.val * γ.1 = g.1 * B.val) (τ : ℍ) :
    toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • (γ • τ) =
      g • (toGLReal (by norm_num : (2 : ℤ) ≠ 0) B • τ) := by
  have hGL : toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ =
      mapGL ℝ g * toGLReal (by norm_num : (2 : ℤ) ≠ 0) B := by
    apply Units.ext; ext i j
    have hij := congrFun (congrFun h i) j
    have hijR := congrArg (Int.cast : ℤ → ℝ) hij
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul] at hijR
    simpa [FixedDetMatrices.toGLReal_apply, Matrix.mul_apply, SpecialLinearGroup.mapGL_coe_matrix]
      using hijR
  change toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • (mapGL ℝ γ • τ) =
    mapGL ℝ g • (toGLReal (by norm_num : (2 : ℤ) ≠ 0) B • τ)
  rw [← mul_smul, ← mul_smul, hGL]

/-- **Slash invariance of `heckeProdTwoFun F` in weight `3k` on `Γ₀(N)`** for any odd `N`
(`Odd N`) and any modular form `F ∈ M_k(Γ₀(N))`. -/
theorem heckeProdTwoFun_slash {N : ℕ} (hN_odd : Odd N) {k : ℤ}
    (F : ModularForm (Γ0N N) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    heckeProdTwoFun F (γ • τ) = denom γ τ ^ (3 * k) * heckeProdTwoFun F τ := by
  set a : ℤ := γ 0 0
  set b : ℤ := γ 0 1
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  have hdet : a * d - b * c = 1 := by
    have := γ.prop; rw [Matrix.det_fin_two] at this; exact this
  have hdet2 : ((a % 2) * (d % 2) - (b % 2) * (c % 2)) % 2 = 1 := by
    have h := congrArg (· % 2) hdet
    rw [Int.sub_emod, Int.mul_emod, Int.mul_emod] at h
    exact (Int.sub_emod _ _ _).trans (by
      rw [Int.mul_emod, Int.mul_emod, Int.emod_emod, Int.emod_emod, Int.emod_emod, Int.emod_emod]
      simpa [Int.mul_emod] using h)
  have hNc : (N : ℤ) ∣ c := mem_Gamma0_iff_dvd.mp hγ
  have hN_cop2 : IsCoprime (N : ℤ) 2 := by
    obtain ⟨m, rfl⟩ := hN_odd
    exact ⟨1, -(m : ℤ), by push_cast; ring⟩
  have hden_γ : denom γ τ = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
    simp [denom, c, d]
  -- Step for a single right-coset identity `A_i · γ = g · A_j` where `g ∈ Γ₀(N)`.
  have step : ∀ (A B : FixedDetMatrix (Fin 2) ℤ 2) (g00 g01 g10 g11 : ℤ)
      (hgN : (N : ℤ) ∣ g10)
      (hmat : A.val * γ.1 = !![g00, g01; g10, g11] * B.val),
      F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • (γ • τ)) =
        (((g10 : ℂ) * ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) B • τ : ℍ) : ℂ) + (g11 : ℂ)) ^ k) *
          F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) B • τ) := by
    intro A B g00 g01 g10 g11 hgN hmat
    have hgdet : g00 * g11 - g01 * g10 = 1 := by
      have hd := congrArg Matrix.det hmat
      rw [Matrix.det_mul, Matrix.det_mul, A.prop, γ.prop, B.prop, Matrix.det_fin_two] at hd
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hd
      linarith
    let g := mkGamma0 g00 g01 g10 g11 hgdet hgN
    rw [smul_tau_eq_of_mat_eq g.1 A B γ hmat τ, apply_smul_mf F g.2]
    congr 2
  have hdiv2_N : ∀ x : ℤ, (2 : ℤ) ∣ x → (N : ℤ) ∣ x → (N : ℤ) ∣ x / 2 := fun x h2 hNx ↦ by
    obtain ⟨t, ht⟩ := h2
    have hmul : (N : ℤ) ∣ 2 * t := ht ▸ hNx
    have hNt : (N : ℤ) ∣ t := hN_cop2.dvd_of_dvd_mul_left hmul
    have hdiv : x / 2 = t := by omega
    rwa [hdiv]
  have hparity : (a % 2 = 0 ∨ a % 2 = 1) ∧ (b % 2 = 0 ∨ b % 2 = 1) ∧
      (c % 2 = 0 ∨ c % 2 = 1) ∧ (d % 2 = 0 ∨ d % 2 = 1) := by omega
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have finish : ∀ (X₀ X₁ X₂ : ℂ) (f0 f1 f2 : ℂ),
      X₀ * X₁ * X₂ = ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ 3 →
      (X₀ ^ k * f0) * (X₁ ^ k * f1) * (X₂ ^ k * f2) =
        ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ (3 * k) * (f0 * f1 * f2) := by
    intro X₀ X₁ X₂ f0 f1 f2 hprod
    have hzp : X₀ ^ k * X₁ ^ k * X₂ ^ k = ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ^ (3 * k) := by
      rw [← mul_zpow, ← mul_zpow, hprod, ← _root_.zpow_ofNat, ← _root_.zpow_mul]
    linear_combination (f0 * f1 * f2) * hzp
  rcases hparity with ⟨ha | ha, hb | hb, hc | hc, hd | hd⟩
  · simp [ha, hb, hc, hd] at hdet2
  · simp [ha, hb, hc, hd] at hdet2
  · simp [ha, hb, hc, hd] at hdet2
  · simp [ha, hb, hc, hd] at hdet2
  · simp [ha, hb, hc, hd] at hdet2
  · simp [ha, hb, hc, hd] at hdet2
  · -- Case 1: (a, b, c, d) ≡ (0, 1, 1, 0) mod 2; permutation (0 1)
    have h0 := step mat2A0 mat2A1 (2 * a) b c (d / 2) hNc
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, mat2A1, a, b, c, d] <;> omega)
    have h1 := step mat2A1 mat2A0 (a / 2) b c (2 * d) hNc
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, mat2A1, a, b, c, d] <;> omega)
    have h2 := step mat2A2 mat2A2 (a + c) ((b + d - a - c) / 2) (2 * c) (d - c)
      (dvd_mul_of_dvd_right hNc 2)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A2, a, b, c, d] <;> omega)
    have e0 : ((c : ℂ) * (tauA1 τ : ℂ) + ((d / 2 : ℤ) : ℂ)) = ((c : ℂ) * (τ : ℂ) + (d : ℂ)) / 2 := by
      rw [coe_tauA1]; have hd2 : (2 : ℤ) * (d / 2) = d := by omega
      have hd2C : (2 : ℂ) * ((d / 2 : ℤ) : ℂ) = (d : ℂ) := by exact_mod_cast hd2
      rw [← hd2C]; ring
    have e1 : ((c : ℂ) * (tauA0 τ : ℂ) + ((2 * d : ℤ) : ℂ)) = 2 * ((c : ℂ) * (τ : ℂ) + (d : ℂ)) := by
      rw [coe_tauA0]; push_cast; ring
    have e2 : (((2 * c : ℤ) : ℂ) * (tauA2 τ : ℂ) + ((d - c : ℤ) : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA2]; push_cast; field_simp [h2ne]; ring
    rw [heckeProdTwoFun, heckeProdTwoFun, hden_γ]
    change F (toGLReal _ mat2A0 • (γ • τ)) * F (toGLReal _ mat2A1 • (γ • τ)) *
      F (toGLReal _ mat2A2 • (γ • τ)) = _
    rw [h0, h1, h2]
    change (((c : ℂ) * (tauA1 τ : ℂ) + ((d / 2 : ℤ) : ℂ)) ^ k * F (tauA1 τ)) *
        (((c : ℂ) * (tauA0 τ : ℂ) + ((2 * d : ℤ) : ℂ)) ^ k * F (tauA0 τ)) *
        ((((2 * c : ℤ) : ℂ) * (tauA2 τ : ℂ) + ((d - c : ℤ) : ℂ)) ^ k * F (tauA2 τ)) = _
    rw [e0, e1, e2]
    have hf := finish (((c : ℂ) * (τ : ℂ) + (d : ℂ)) / 2) (2 * ((c : ℂ) * (τ : ℂ) + (d : ℂ)))
      ((c : ℂ) * (τ : ℂ) + (d : ℂ)) (F (tauA1 τ)) (F (tauA0 τ)) (F (tauA2 τ)) (by ring)
    linear_combination hf
  · -- Case 2: (a, b, c, d) ≡ (0, 1, 1, 1) mod 2; permutation (0 2 1)
    have h0 := step mat2A0 mat2A2 (2 * a) (b - a) c ((d - c) / 2) hNc
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, mat2A2, a, b, c, d] <;> omega)
    have h1 := step mat2A1 mat2A0 (a / 2) b c (2 * d) hNc
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, mat2A1, a, b, c, d] <;> omega)
    have h2 := step mat2A2 mat2A1 (a + c) ((b + d) / 2) (2 * c) d
      (dvd_mul_of_dvd_right hNc 2)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A1, mat2A2, a, b, c, d] <;> omega)
    have e0 : ((c : ℂ) * (tauA2 τ : ℂ) + (((d - c) / 2 : ℤ) : ℂ)) = ((c : ℂ) * (τ : ℂ) + (d : ℂ)) / 2 := by
      rw [coe_tauA2]; have hdc : (2 : ℤ) * ((d - c) / 2) = d - c := by omega
      have hdcC : (2 : ℂ) * (((d - c) / 2 : ℤ) : ℂ) = (d : ℂ) - (c : ℂ) := by exact_mod_cast hdc
      field_simp [h2ne]; linear_combination hdcC
    have e1 : ((c : ℂ) * (tauA0 τ : ℂ) + ((2 * d : ℤ) : ℂ)) = 2 * ((c : ℂ) * (τ : ℂ) + (d : ℂ)) := by
      rw [coe_tauA0]; push_cast; ring
    have e2 : (((2 * c : ℤ) : ℂ) * (tauA1 τ : ℂ) + (d : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA1]; push_cast; field_simp [h2ne]
    rw [heckeProdTwoFun, heckeProdTwoFun, hden_γ]
    change F (toGLReal _ mat2A0 • (γ • τ)) * F (toGLReal _ mat2A1 • (γ • τ)) *
      F (toGLReal _ mat2A2 • (γ • τ)) = _
    rw [h0, h1, h2]
    change (((c : ℂ) * (tauA2 τ : ℂ) + (((d - c) / 2 : ℤ) : ℂ)) ^ k * F (tauA2 τ)) *
        (((c : ℂ) * (tauA0 τ : ℂ) + ((2 * d : ℤ) : ℂ)) ^ k * F (tauA0 τ)) *
        ((((2 * c : ℤ) : ℂ) * (tauA1 τ : ℂ) + (d : ℂ)) ^ k * F (tauA1 τ)) = _
    rw [e0, e1, e2]
    have hf := finish (((c : ℂ) * (τ : ℂ) + (d : ℂ)) / 2) (2 * ((c : ℂ) * (τ : ℂ) + (d : ℂ)))
      ((c : ℂ) * (τ : ℂ) + (d : ℂ)) (F (tauA2 τ)) (F (tauA0 τ)) (F (tauA1 τ)) (by ring)
    linear_combination hf
  · simp [ha, hb, hc, hd] at hdet2
  · -- Case 3: (a, b, c, d) ≡ (1, 0, 0, 1) mod 2; identity permutation
    have h0 := step mat2A0 mat2A0 a (2 * b) (c / 2) d
      (hdiv2_N c (by omega) hNc)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, a, b, c, d] <;> omega)
    have h1 := step mat2A1 mat2A1 a (b / 2) (2 * c) d
      (dvd_mul_of_dvd_right hNc 2)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A1, a, b, c, d] <;> omega)
    have h2 := step mat2A2 mat2A2 (a + c) ((b + d - a - c) / 2) (2 * c) (d - c)
      (dvd_mul_of_dvd_right hNc 2)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A2, a, b, c, d] <;> omega)
    have e0 : (((c / 2 : ℤ) : ℂ) * (tauA0 τ : ℂ) + (d : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA0]; have hc2 : (2 : ℤ) * (c / 2) = c := by omega
      have hc2C : (2 : ℂ) * ((c / 2 : ℤ) : ℂ) = (c : ℂ) := by exact_mod_cast hc2
      rw [← hc2C]; ring
    have e1 : (((2 * c : ℤ) : ℂ) * (tauA1 τ : ℂ) + (d : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA1]; push_cast; field_simp [h2ne]
    have e2 : (((2 * c : ℤ) : ℂ) * (tauA2 τ : ℂ) + ((d - c : ℤ) : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA2]; push_cast; field_simp [h2ne]; ring
    rw [heckeProdTwoFun, heckeProdTwoFun, hden_γ]
    change F (toGLReal _ mat2A0 • (γ • τ)) * F (toGLReal _ mat2A1 • (γ • τ)) *
      F (toGLReal _ mat2A2 • (γ • τ)) = _
    rw [h0, h1, h2]
    change ((((c / 2 : ℤ) : ℂ) * (tauA0 τ : ℂ) + (d : ℂ)) ^ k * F (tauA0 τ)) *
        ((((2 * c : ℤ) : ℂ) * (tauA1 τ : ℂ) + (d : ℂ)) ^ k * F (tauA1 τ)) *
        ((((2 * c : ℤ) : ℂ) * (tauA2 τ : ℂ) + ((d - c : ℤ) : ℂ)) ^ k * F (tauA2 τ)) = _
    rw [e0, e1, e2]
    have hf := finish ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ((c : ℂ) * (τ : ℂ) + (d : ℂ))
      ((c : ℂ) * (τ : ℂ) + (d : ℂ)) (F (tauA0 τ)) (F (tauA1 τ)) (F (tauA2 τ)) (by ring)
    linear_combination hf
  · simp [ha, hb, hc, hd] at hdet2
  · -- Case 4: (a, b, c, d) ≡ (1, 0, 1, 1) mod 2; permutation (0 2)
    have h0 := step mat2A0 mat2A2 (2 * a) (b - a) c ((d - c) / 2) hNc
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, mat2A2, a, b, c, d] <;> omega)
    have h1 := step mat2A1 mat2A1 a (b / 2) (2 * c) d
      (dvd_mul_of_dvd_right hNc 2)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A1, a, b, c, d] <;> omega)
    have h2 := step mat2A2 mat2A0 ((a + c) / 2) (b + d) c (2 * d) hNc
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, mat2A2, a, b, c, d] <;> omega)
    have e0 : ((c : ℂ) * (tauA2 τ : ℂ) + (((d - c) / 2 : ℤ) : ℂ)) = ((c : ℂ) * (τ : ℂ) + (d : ℂ)) / 2 := by
      rw [coe_tauA2]; have hdc : (2 : ℤ) * ((d - c) / 2) = d - c := by omega
      have hdcC : (2 : ℂ) * (((d - c) / 2 : ℤ) : ℂ) = (d : ℂ) - (c : ℂ) := by exact_mod_cast hdc
      field_simp [h2ne]; linear_combination hdcC
    have e1 : (((2 * c : ℤ) : ℂ) * (tauA1 τ : ℂ) + (d : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA1]; push_cast; field_simp [h2ne]
    have e2 : ((c : ℂ) * (tauA0 τ : ℂ) + ((2 * d : ℤ) : ℂ)) = 2 * ((c : ℂ) * (τ : ℂ) + (d : ℂ)) := by
      rw [coe_tauA0]; push_cast; ring
    rw [heckeProdTwoFun, heckeProdTwoFun, hden_γ]
    change F (toGLReal _ mat2A0 • (γ • τ)) * F (toGLReal _ mat2A1 • (γ • τ)) *
      F (toGLReal _ mat2A2 • (γ • τ)) = _
    rw [h0, h1, h2]
    change (((c : ℂ) * (tauA2 τ : ℂ) + (((d - c) / 2 : ℤ) : ℂ)) ^ k * F (tauA2 τ)) *
        ((((2 * c : ℤ) : ℂ) * (tauA1 τ : ℂ) + (d : ℂ)) ^ k * F (tauA1 τ)) *
        (((c : ℂ) * (tauA0 τ : ℂ) + ((2 * d : ℤ) : ℂ)) ^ k * F (tauA0 τ)) = _
    rw [e0, e1, e2]
    have hf := finish (((c : ℂ) * (τ : ℂ) + (d : ℂ)) / 2) ((c : ℂ) * (τ : ℂ) + (d : ℂ))
      (2 * ((c : ℂ) * (τ : ℂ) + (d : ℂ))) (F (tauA2 τ)) (F (tauA1 τ)) (F (tauA0 τ)) (by ring)
    linear_combination hf
  · simp [ha, hb, hc, hd] at hdet2
  · -- Case 5: (a, b, c, d) ≡ (1, 1, 0, 1) mod 2; permutation (1 2)
    have h0 := step mat2A0 mat2A0 a (2 * b) (c / 2) d
      (hdiv2_N c (by omega) hNc)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, a, b, c, d] <;> omega)
    have h1 := step mat2A1 mat2A2 a ((b - a) / 2) (2 * c) (d - c)
      (dvd_mul_of_dvd_right hNc 2)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A1, mat2A2, a, b, c, d] <;> omega)
    have h2 := step mat2A2 mat2A1 (a + c) ((b + d) / 2) (2 * c) d
      (dvd_mul_of_dvd_right hNc 2)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A1, mat2A2, a, b, c, d] <;> omega)
    have e0 : (((c / 2 : ℤ) : ℂ) * (tauA0 τ : ℂ) + (d : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA0]; have hc2 : (2 : ℤ) * (c / 2) = c := by omega
      have hc2C : (2 : ℂ) * ((c / 2 : ℤ) : ℂ) = (c : ℂ) := by exact_mod_cast hc2
      rw [← hc2C]; ring
    have e1 : (((2 * c : ℤ) : ℂ) * (tauA2 τ : ℂ) + ((d - c : ℤ) : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA2]; push_cast; field_simp [h2ne]; ring
    have e2 : (((2 * c : ℤ) : ℂ) * (tauA1 τ : ℂ) + (d : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA1]; push_cast; field_simp [h2ne]
    rw [heckeProdTwoFun, heckeProdTwoFun, hden_γ]
    change F (toGLReal _ mat2A0 • (γ • τ)) * F (toGLReal _ mat2A1 • (γ • τ)) *
      F (toGLReal _ mat2A2 • (γ • τ)) = _
    rw [h0, h1, h2]
    change ((((c / 2 : ℤ) : ℂ) * (tauA0 τ : ℂ) + (d : ℂ)) ^ k * F (tauA0 τ)) *
        ((((2 * c : ℤ) : ℂ) * (tauA2 τ : ℂ) + ((d - c : ℤ) : ℂ)) ^ k * F (tauA2 τ)) *
        ((((2 * c : ℤ) : ℂ) * (tauA1 τ : ℂ) + (d : ℂ)) ^ k * F (tauA1 τ)) = _
    rw [e0, e1, e2]
    have hf := finish ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ((c : ℂ) * (τ : ℂ) + (d : ℂ))
      ((c : ℂ) * (τ : ℂ) + (d : ℂ)) (F (tauA0 τ)) (F (tauA2 τ)) (F (tauA1 τ)) (by ring)
    linear_combination hf
  · -- Case 6: (a, b, c, d) ≡ (1, 1, 1, 0) mod 2; permutation (0 1 2)
    have h0 := step mat2A0 mat2A1 (2 * a) b c (d / 2) hNc
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, mat2A1, a, b, c, d] <;> omega)
    have h1 := step mat2A1 mat2A2 a ((b - a) / 2) (2 * c) (d - c)
      (dvd_mul_of_dvd_right hNc 2)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A1, mat2A2, a, b, c, d] <;> omega)
    have h2 := step mat2A2 mat2A0 ((a + c) / 2) (b + d) c (2 * d) hNc
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2A0, mat2A2, a, b, c, d] <;> omega)
    have e0 : ((c : ℂ) * (tauA1 τ : ℂ) + ((d / 2 : ℤ) : ℂ)) = ((c : ℂ) * (τ : ℂ) + (d : ℂ)) / 2 := by
      rw [coe_tauA1]; have hd2 : (2 : ℤ) * (d / 2) = d := by omega
      have hd2C : (2 : ℂ) * ((d / 2 : ℤ) : ℂ) = (d : ℂ) := by exact_mod_cast hd2
      rw [← hd2C]; ring
    have e1 : (((2 * c : ℤ) : ℂ) * (tauA2 τ : ℂ) + ((d - c : ℤ) : ℂ)) = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
      rw [coe_tauA2]; push_cast; field_simp [h2ne]; ring
    have e2 : ((c : ℂ) * (tauA0 τ : ℂ) + ((2 * d : ℤ) : ℂ)) = 2 * ((c : ℂ) * (τ : ℂ) + (d : ℂ)) := by
      rw [coe_tauA0]; push_cast; ring
    rw [heckeProdTwoFun, heckeProdTwoFun, hden_γ]
    change F (toGLReal _ mat2A0 • (γ • τ)) * F (toGLReal _ mat2A1 • (γ • τ)) *
      F (toGLReal _ mat2A2 • (γ • τ)) = _
    rw [h0, h1, h2]
    change (((c : ℂ) * (tauA1 τ : ℂ) + ((d / 2 : ℤ) : ℂ)) ^ k * F (tauA1 τ)) *
        ((((2 * c : ℤ) : ℂ) * (tauA2 τ : ℂ) + ((d - c : ℤ) : ℂ)) ^ k * F (tauA2 τ)) *
        (((c : ℂ) * (tauA0 τ : ℂ) + ((2 * d : ℤ) : ℂ)) ^ k * F (tauA0 τ)) = _
    rw [e0, e1, e2]
    have hf := finish (((c : ℂ) * (τ : ℂ) + (d : ℂ)) / 2) ((c : ℂ) * (τ : ℂ) + (d : ℂ))
      (2 * ((c : ℂ) * (τ : ℂ) + (d : ℂ))) (F (tauA1 τ)) (F (tauA2 τ)) (F (tauA0 τ)) (by ring)
    linear_combination hf
  · simp [ha, hb, hc, hd] at hdet2

private theorem isCusp_Gamma0N_of_SL2Z {N : ℕ} [NeZero N] {c : OnePoint ℝ}
    (hc : IsCusp c (𝒮ℒ : Subgroup (GL (Fin 2) ℝ))) :
    IsCusp c (Γ0N N) :=
  (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ0N N)).mpr hc

/-- **The `T₂`-product modular form `F(2τ) · F(τ/2) · F((τ+1)/2) ∈ M_{3k}(Γ₀(N))`** for any
odd `N` and `F ∈ M_k(Γ₀(N))`. -/
def heckeProdTwoMF {N : ℕ} [NeZero N] (hN_odd : Odd N) {k : ℤ} (F : ModularForm (Γ0N N) k) :
    ModularForm (Γ0N N) (3 * k) :=
  let hA_mdiff : ∀ A : FixedDetMatrix (Fin 2) ℤ 2,
      MDiff (fun τ : ℍ ↦ F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ)) := fun A ↦ by
    have hdet : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) A).det : ℝ) := by
      rw [det_toGLReal]; norm_num
    exact F.holo'.comp (UpperHalfPlane.mdifferentiable_smul hdet)
  { toFun := heckeProdTwoFun F
    slash_action_eq' := by
      rintro _ ⟨γ, hγ, rfl⟩
      ext τ
      rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
        ModularForm.SL_slash_apply, heckeProdTwoFun_slash hN_odd F hγ τ, _root_.zpow_neg]
      have hd : denom γ τ ^ (3 * k) ≠ 0 := zpow_ne_zero _ (denom_ne_zero γ τ)
      field_simp [hd]
    holo' := ((hA_mdiff mat2A0).mul (hA_mdiff mat2A1)).mul (hA_mdiff mat2A2)
    bdd_at_cusps' := by
      intro c hc
      have hcSL : IsCusp c (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) :=
        (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ0N N)).mp hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hcSL]
      intro γ _
      have hbdd_each : ∀ A : FixedDetMatrix (Fin 2) ℤ 2,
          IsBoundedAtImInfty (⇑F ∣[k] (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ)) := by
        intro A
        let M : FixedDetMatrix (Fin 2) ℤ 2 :=
          ⟨A.val * γ.1, by rw [Matrix.det_mul, A.prop, γ.prop, mul_one]⟩
        obtain ⟨g', hg'⟩ := FixedDetMatrices.exists_smul_mem_reps (by norm_num : (2 : ℤ) ≠ 0) M
        let U : FixedDetMatrix (Fin 2) ℤ 2 := g' • M
        have hM_eq : toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ =
            mapGL ℝ g'⁻¹ * toGLReal (by norm_num : (2 : ℤ) ≠ 0) U := by
          have h1 : toGLReal (by norm_num : (2 : ℤ) ≠ 0) U =
              mapGL ℝ g' * toGLReal (by norm_num : (2 : ℤ) ≠ 0) M := toGLReal_smul _ g' M
          have h2 : toGLReal (by norm_num : (2 : ℤ) ≠ 0) M =
              toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ := by
            apply Units.ext; ext i j
            have hij : M.val i j = ∑ x : Fin 2, A.val i x * γ.1 x j := rfl
            change (toGLReal _ M : Matrix (Fin 2) (Fin 2) ℝ) i j =
              ∑ x : Fin 2, (toGLReal _ A : Matrix (Fin 2) (Fin 2) ℝ) i x *
                (mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) x j
            rw [FixedDetMatrices.toGLReal_apply, hij, Int.cast_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Int.cast_mul, FixedDetMatrices.toGLReal_apply, SpecialLinearGroup.mapGL_coe_matrix]
            simp
          rw [h1, h2, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
        have hU_infty : toGLReal (by norm_num : (2 : ℤ) ≠ 0) U • (.infty : OnePoint ℝ) = .infty := by
          rw [OnePoint.smul_infty_eq_self_iff]
          have h10 : U.val 1 0 = 0 := hg'.1
          change (toGLReal (by norm_num : (2 : ℤ) ≠ 0) U : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
          rw [FixedDetMatrices.toGLReal_apply, h10, Int.cast_zero]
        have hc' : (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ) • (.infty : OnePoint ℝ) =
            mapGL ℝ g'⁻¹ • .infty := by
          rw [hM_eq, mul_smul, hU_infty]
        have hc'_cusp : IsCusp (mapGL ℝ g'⁻¹ • (.infty : OnePoint ℝ)) (Γ0N N) :=
          isCusp_Gamma0N_of_SL2Z (isCusp_SL2Z_iff'.mpr ⟨g'⁻¹, rfl⟩)
        exact (OnePoint.isBoundedAt_iff hc').mp (F.bdd_at_cusps' hc'_cusp)
      have hprod : (heckeProdTwoFun F ∣[3 * k] γ) =
          (((2 : ℂ) ^ (3 - k : ℤ))) •
          (((⇑F ∣[k] (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A0 * mapGL ℝ γ)) *
            (⇑F ∣[k] (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A1 * mapGL ℝ γ))) *
           (⇑F ∣[k] (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A2 * mapGL ℝ γ))) := by
        ext τ
        have hγ1 : ((mapGL ℝ γ).det : ℝ) = 1 := by
          rw [Matrix.GeneralLinearGroup.val_det_apply, SpecialLinearGroup.mapGL_coe_matrix]
          exact ((SpecialLinearGroup.map (algebraMap ℤ ℝ)) γ).prop
        have hdetA : ∀ A : FixedDetMatrix (Fin 2) ℤ 2,
            ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ).det : ℝ) = 2 := fun A ↦ by
          rw [map_mul, Units.val_mul, det_toGLReal, hγ1, mul_one]; norm_num
        have hσA : ∀ A : FixedDetMatrix (Fin 2) ℤ 2,
            UpperHalfPlane.σ (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ) =
              ContinuousAlgEquiv.refl ℝ ℂ := fun A ↦ by
          have hp : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ).det : ℝ) := by
            rw [hdetA A]; norm_num
          simp only [UpperHalfPlane.σ, hp, ↓reduceIte]
        have hσγ : UpperHalfPlane.σ (mapGL ℝ γ) = ContinuousAlgEquiv.refl ℝ ℂ := by
          have hp : 0 < ((mapGL ℝ γ).det : ℝ) := by rw [hγ1]; norm_num
          simp only [UpperHalfPlane.σ, hp, ↓reduceIte]
        have hden_mul : ∀ A : FixedDetMatrix (Fin 2) ℤ 2,
            UpperHalfPlane.denom (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ) τ =
              UpperHalfPlane.denom (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A) ((γ • τ : ℍ) : ℂ) *
                UpperHalfPlane.denom γ τ := fun A ↦ by
          have h := UpperHalfPlane.denom_cocycle' (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A)
            (mapGL ℝ γ) τ
          have hsm : (UpperHalfPlane.smulAux (mapGL ℝ γ) τ : ℂ) = ((γ • τ : ℍ) : ℂ) := rfl
          rw [hσγ, ContinuousAlgEquiv.refl_apply, hsm,
            ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] at h
          exact h
        have hden0 : UpperHalfPlane.denom (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A0) ((γ • τ : ℍ) : ℂ) = 1 := by
          simp only [UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]; simp [mat2A0]
        have hden1 : UpperHalfPlane.denom (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A1) ((γ • τ : ℍ) : ℂ) = 2 := by
          simp only [UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]; simp [mat2A1]
        have hden2 : UpperHalfPlane.denom (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A2) ((γ • τ : ℍ) : ℂ) = 2 := by
          simp only [UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]; simp [mat2A2]
        have hact : ∀ A : FixedDetMatrix (Fin 2) ℤ 2,
            (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A * mapGL ℝ γ) • τ =
              toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • (γ • τ) := fun A ↦ by
          rw [mul_smul]; rfl
        simp only [ModularForm.SL_slash_apply, ModularForm.slash_apply, Pi.smul_apply, Pi.mul_apply,
          smul_eq_mul, heckeProdTwoFun, tauA0, tauA1, tauA2, hσA, ContinuousAlgEquiv.refl_apply,
          hdetA, abs_of_pos (by norm_num : (0 : ℝ) < 2), hden_mul, hden0, hden1, hden2, hact]
        have h2ne : (2 : ℂ) ≠ 0 := by norm_num
        have hdne : denom γ τ ≠ 0 := denom_ne_zero γ τ
        have h1 : ((2 : ℝ) : ℂ) = 2 := by norm_num
        rw [h1, one_mul, mul_zpow]
        have hz2 : (2 : ℂ) ^ (3 - k : ℤ) * (2 : ℂ) ^ (k - 1) * (2 : ℂ) ^ (k - 1) *
            (2 : ℂ) ^ (-k) * (2 : ℂ) ^ (k - 1) * (2 : ℂ) ^ (-k) = 1 := by
          rw [← zpow_add₀ h2ne, ← zpow_add₀ h2ne, ← zpow_add₀ h2ne, ← zpow_add₀ h2ne,
            ← zpow_add₀ h2ne]
          have he : (3 - k : ℤ) + (k - 1) + (k - 1) + -k + (k - 1) + -k = 0 := by ring
          rw [he, zpow_zero]
        have hzd : denom γ τ ^ (-k) * denom γ τ ^ (-k) * denom γ τ ^ (-k) =
            denom γ τ ^ (-(3 * k)) := by
          rw [← zpow_add₀ hdne, ← zpow_add₀ hdne]
          congr 1; ring
        have hrhs : (2 : ℂ) ^ (3 - k : ℤ) *
            (F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A0 • (γ • τ)) * (2 : ℂ) ^ (k - 1) *
              denom γ τ ^ (-k) *
            (F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A1 • (γ • τ)) * (2 : ℂ) ^ (k - 1) *
              ((2 : ℂ) ^ (-k) * denom γ τ ^ (-k))) *
            (F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A2 • (γ • τ)) * (2 : ℂ) ^ (k - 1) *
              ((2 : ℂ) ^ (-k) * denom γ τ ^ (-k)))) =
            (F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A0 • (γ • τ)) *
              F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A1 • (γ • τ)) *
              F (toGLReal (by norm_num : (2 : ℤ) ≠ 0) mat2A2 • (γ • τ))) *
            ((2 : ℂ) ^ (3 - k : ℤ) * (2 : ℂ) ^ (k - 1) * (2 : ℂ) ^ (k - 1) *
              (2 : ℂ) ^ (-k) * (2 : ℂ) ^ (k - 1) * (2 : ℂ) ^ (-k)) *
            (denom γ τ ^ (-k) * denom γ τ ^ (-k) * denom γ τ ^ (-k)) := by ring
        rw [hrhs, hz2, mul_one, hzd]
      rw [hprod]
      exact (((hbdd_each mat2A0).mul (hbdd_each mat2A1)).mul (hbdd_each mat2A2)).const_smul_left _ }

@[simp] theorem heckeProdTwoMF_apply {N : ℕ} [NeZero N] (hN_odd : Odd N) {k : ℤ}
    (F : ModularForm (Γ0N N) k) (τ : ℍ) :
    heckeProdTwoMF hN_odd F τ = F (tauA0 τ) * F (tauA1 τ) * F (tauA2 τ) := rfl

/-- Even-indexed part `∑ a_{2n} X^n` of a power series. -/
def evenPart (A : ℤ⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ A.coeff (2 * n)

/-- Odd-indexed part `∑ a_{2n+1} X^n` of a power series. -/
def oddPart (A : ℤ⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ A.coeff (2 * n + 1)

/-- Integral `q`-expansion of `heckeProdTwoMF F`: `F(q²) · (F_even(q)² − q · F_odd(q)²)`. -/
def heckeProdTwoZ (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.expand 2 (by norm_num) A * (evenPart A ^ 2 - PowerSeries.X * oddPart A ^ 2)

private theorem hasSum_even_odd_of_abs {a : ℕ → ℂ} {z q v1 v2 : ℂ}
    (hz_sq : z ^ 2 = q) (hz_ne : z ≠ 0)
    (h1 : HasSum (fun n ↦ a n * z ^ n) v1)
    (h2 : HasSum (fun n ↦ a n * (-z) ^ n) v2)
    (habs : Summable (fun n ↦ ‖a n * z ^ n‖)) :
    HasSum (fun n ↦ a (2 * n) * q ^ n) ((v1 + v2) / 2) ∧
    HasSum (fun n ↦ a (2 * n + 1) * q ^ n) ((v1 - v2) / (2 * z)) := by
  have hev_n : Summable (fun n ↦ a (2 * n) * z ^ (2 * n)) :=
    (habs.comp_injective (fun x y (h : 2 * x = 2 * y) ↦ by omega)).of_norm
  have hodd_n : Summable (fun n ↦ a (2 * n + 1) * z ^ (2 * n + 1)) :=
    (habs.comp_injective (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega)).of_norm
  have hev_q : Summable (fun n ↦ a (2 * n) * q ^ n) :=
    hev_n.congr fun n ↦ by rw [pow_mul, hz_sq]
  have hodd_q : Summable (fun n ↦ a (2 * n + 1) * q ^ n) :=
    (hodd_n.mul_left z⁻¹).congr fun n ↦ by
      rw [pow_succ, pow_mul, hz_sq]; field_simp [hz_ne]
  have hv1 : v1 = (∑' n, a (2 * n) * q ^ n) + z * (∑' n, a (2 * n + 1) * q ^ n) := by
    rw [← h1.tsum_eq, ← tsum_even_add_odd (f := fun n ↦ a n * z ^ n) hev_n hodd_n]
    congr 1
    · exact tsum_congr fun n ↦ by rw [pow_mul, hz_sq]
    · rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ, pow_mul, hz_sq]; ring
  have hev_neg : Summable (fun n ↦ a (2 * n) * (-z) ^ (2 * n)) :=
    hev_n.congr fun n ↦ by rw [pow_mul, pow_mul, neg_sq]
  have hodd_neg : Summable (fun n ↦ a (2 * n + 1) * (-z) ^ (2 * n + 1)) :=
    (hodd_n.neg).congr fun n ↦ by simp only [pow_succ, pow_mul]; ring
  have hv2 : v2 = (∑' n, a (2 * n) * q ^ n) - z * (∑' n, a (2 * n + 1) * q ^ n) := by
    rw [← h2.tsum_eq, ← tsum_even_add_odd (f := fun n ↦ a n * (-z) ^ n) hev_neg hodd_neg]
    have hE : (∑' n, a (2 * n) * (-z) ^ (2 * n)) = ∑' n, a (2 * n) * q ^ n :=
      tsum_congr fun n ↦ by rw [pow_mul, neg_sq, hz_sq]
    have hO : (∑' n, a (2 * n + 1) * (-z) ^ (2 * n + 1)) = -(z * ∑' n, a (2 * n + 1) * q ^ n) := by
      rw [← tsum_mul_left, ← tsum_neg]
      exact tsum_congr fun n ↦ by rw [pow_succ, pow_mul, neg_sq, hz_sq]; ring
    rw [hE, hO]; ring
  constructor
  · have hval : (v1 + v2) / 2 = ∑' n, a (2 * n) * q ^ n := by rw [hv1, hv2]; ring
    rw [hval]; exact hev_q.hasSum
  · have hval : (v1 - v2) / (2 * z) = ∑' n, a (2 * n + 1) * q ^ n := by
      rw [hv1, hv2]; field_simp [hz_ne]; ring
    rw [hval]; exact hodd_q.hasSum

/-- **The `q`-expansion of `heckeProdTwoMF F` is `heckeProdTwoZ FZ`** whenever `F` has integral
`q`-expansion `FZ`. -/
theorem map_heckeProdTwoZ {N : ℕ} [NeZero N] (hN_odd : Odd N) {k : ℤ}
    (F : ModularForm (Γ0N N) k) (FZ : ℤ⟦X⟧)
    (hF : PowerSeries.map (Int.castRingHom ℂ) FZ = qExpansion 1 F) :
    PowerSeries.map (Int.castRingHom ℂ) (heckeProdTwoZ FZ) =
      qExpansion 1 (heckeProdTwoMF hN_odd F) := by
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map N
  have hF_eval : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ ((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (w : ℂ) ^ n) (F w) := by
    intro w
    have hs := ModularForm.hasSum_qExpansion (f := F) one_pos h1 w
    refine hs.congr_fun fun n ↦ ?_
    have hc := congrArg (PowerSeries.coeff n) hF
    rw [PowerSeries.coeff_map, Int.coe_castRingHom] at hc
    rw [← hc]
  have hF_abs : ∀ w : ℍ,
      Summable (fun n : ℕ ↦ ‖((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (w : ℂ) ^ n‖) := by
    intro w
    let w' : ℍ := ⟨(w : ℂ) / 2, by
      rw [Complex.div_ofNat_im]; exact half_pos w.im_pos⟩
    have hs' := (hF_eval w').summable.tendsto_cofinite_zero
    have hbd : ∀ᶠ n : ℕ in Filter.atTop,
        ‖((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (w' : ℂ) ^ n‖ ≤ 1 := by
      have hs_norm : Filter.Tendsto (fun n ↦ ‖((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (w' : ℂ) ^ n‖)
          Filter.cofinite (𝓝 0) := by
        simpa only [norm_zero] using hs'.norm
      have h1' := hs_norm.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      rw [Nat.cofinite_eq_atTop] at h1'
      filter_upwards [h1'] with n hn
      simpa [Metric.mem_ball, dist_zero_right] using hn.le
    have hq_sq : Function.Periodic.qParam 1 (w' : ℂ) ^ 2 = Function.Periodic.qParam 1 (w : ℂ) := by
      simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
      congr 1; simp [w']; ring
    have hq'_lt : ‖Function.Periodic.qParam 1 (w' : ℂ)‖ < 1 :=
      Function.Periodic.norm_qParam_lt_one one_pos w'.im_pos
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg _) hq'_lt) ?_
    filter_upwards [hbd] with n hn
    rw [norm_norm, ← hq_sq, ← pow_mul, mul_comm 2 n, pow_mul, norm_mul, norm_pow,
      show ‖Function.Periodic.qParam 1 (w' : ℂ) ^ n‖ ^ 2 = ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n *
        ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n by rw [sq, norm_pow]]
    have hrewrite : ‖((FZ.coeff n : ℤ) : ℂ)‖ *
        (‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n * ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n) =
        ‖((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (w' : ℂ) ^ n‖ *
          ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n := by
      rw [norm_mul, norm_pow]; ring
    rw [hrewrite]
    calc _ ≤ 1 * ‖Function.Periodic.qParam 1 (w' : ℂ)‖ ^ n :=
          mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg _) _)
      _ = _ := one_mul _
  ext n
  rw [PowerSeries.coeff_map, Int.coe_castRingHom]
  refine ModularFormClass.qExpansion_coeff_unique (f := heckeProdTwoMF hN_odd F)
    (c := fun m ↦ ((heckeProdTwoZ FZ).coeff m : ℂ)) zero_lt_one h1 (fun w ↦ ?_) n
  set z := Function.Periodic.qParam 1 (tauA1 w : ℂ)
  set q := Function.Periodic.qParam 1 (w : ℂ)
  have hz_sq : z ^ 2 = q := by
    simp only [z, q, Function.Periodic.qParam, coe_tauA1, ← Complex.exp_natCast_mul]
    congr 1; ring
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hq0 : Function.Periodic.qParam 1 (tauA0 w : ℂ) = q ^ 2 := by
    simp only [q, Function.Periodic.qParam, coe_tauA0, ← Complex.exp_natCast_mul]
    congr 1; ring
  have hq2 : Function.Periodic.qParam 1 (tauA2 w : ℂ) = -z := by
    simp only [z, Function.Periodic.qParam, coe_tauA2, coe_tauA1, Complex.ofReal_one, div_one]
    have harg : 2 * ↑π * Complex.I * (((w : ℂ) + 1) / 2) =
        2 * ↑π * Complex.I * ((w : ℂ) / 2) + ↑π * Complex.I := by ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hEO := hasSum_even_odd_of_abs (a := fun m ↦ ((FZ.coeff m : ℤ) : ℂ)) hz_sq hz_ne
    (hF_eval (tauA1 w))
    (by simpa only [hq2] using hF_eval (tauA2 w))
    (hF_abs (tauA1 w))
  have hE_has : HasSum (fun m : ℕ ↦ ((evenPart FZ).coeff m : ℂ) * q ^ m)
      ((F (tauA1 w) + F (tauA2 w)) / 2) := by
    simpa [evenPart] using hEO.1
  have hO_has : HasSum (fun m : ℕ ↦ ((oddPart FZ).coeff m : ℂ) * q ^ m)
      ((F (tauA1 w) - F (tauA2 w)) / (2 * z)) := by
    simpa [oddPart] using hEO.2
  have hrep_eval : ∀ (A : ℤ⟦X⟧) (v : ℂ),
      HasSum (fun m : ℕ ↦ (A.coeff m : ℂ) * q ^ m) v →
      Summable (fun m : ℕ ↦ ‖(A.coeff m : ℂ) * q ^ m‖) →
      ∀ (B : ℤ⟦X⟧) (u : ℂ),
      HasSum (fun m : ℕ ↦ (B.coeff m : ℂ) * q ^ m) u →
      Summable (fun m : ℕ ↦ ‖(B.coeff m : ℂ) * q ^ m‖) →
      HasSum (fun m : ℕ ↦ ((A * B).coeff m : ℂ) * q ^ m) (v * u) ∧
      Summable (fun m : ℕ ↦ ‖((A * B).coeff m : ℂ) * q ^ m‖) := by
    intro A v hA hAn B u hB hBn
    have hterm : ∀ m : ℕ, (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((A.coeff kl.1 : ℂ) * q ^ kl.1) * ((B.coeff kl.2 : ℂ) * q ^ kl.2)) =
        (((A * B).coeff m : ℤ) : ℂ) * q ^ m := fun m ↦ by
      rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hkl' := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
      rw [Int.cast_mul, ← hkl', pow_add]; ring
    have hnorm : Summable (fun m : ℕ ↦ ‖(((A * B).coeff m : ℤ) : ℂ) * q ^ m‖) := by
      have hnorm' := summable_norm_sum_mul_antidiagonal_of_summable_norm hAn hBn
      exact hnorm'.congr fun m ↦ by rw [hterm m]
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hAn hBn
    have hhs : HasSum (fun m : ℕ ↦ (((A * B).coeff m : ℤ) : ℂ) * q ^ m) (v * u) := by
      have hEq : v * u = ∑' m : ℕ, (((A * B).coeff m : ℤ) : ℂ) * q ^ m := by
        rw [← hA.tsum_eq, ← hB.tsum_eq, htsum]
        exact tsum_congr hterm
      rw [hEq]
      exact hnorm.of_norm.hasSum
    exact ⟨hhs, hnorm⟩
  have hE_abs : Summable (fun m : ℕ ↦ ‖(((evenPart FZ).coeff m : ℤ) : ℂ) * q ^ m‖) := by
    have hcomp := (hF_abs (tauA1 w)).comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)
    refine hcomp.congr fun m ↦ ?_
    simp only [Function.comp_apply, evenPart, PowerSeries.coeff_mk]
    rw [pow_mul, hz_sq]
  have hO_abs : Summable (fun m : ℕ ↦ ‖(((oddPart FZ).coeff m : ℤ) : ℂ) * q ^ m‖) := by
    have hcomp := ((hF_abs (tauA1 w)).comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)).mul_left ‖z‖⁻¹
    refine hcomp.congr fun m ↦ ?_
    simp only [Function.comp_apply, oddPart, PowerSeries.coeff_mk]
    change ‖z‖⁻¹ * ‖((FZ.coeff (2 * m + 1) : ℤ) : ℂ) * z ^ (2 * m + 1)‖ =
      ‖((FZ.coeff (2 * m + 1) : ℤ) : ℂ) * q ^ m‖
    rw [pow_succ, pow_mul, hz_sq, norm_mul, norm_mul, norm_mul]
    have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
    field_simp [hz0]
  have hExp_has : HasSum (fun m : ℕ ↦ (((PowerSeries.expand 2 (by norm_num) FZ).coeff m : ℤ) : ℂ) * q ^ m)
      (F (tauA0 w)) := by
    have h0 := hF_eval (tauA0 w)
    have hcomp : HasSum (fun n : ℕ ↦ (((PowerSeries.expand 2 (by norm_num) FZ).coeff (2 * n) : ℤ) : ℂ) * q ^ (2 * n))
        (F (tauA0 w)) := by
      refine h0.congr_fun fun n ↦ ?_
      rw [PowerSeries.coeff_expand_mul, hq0, pow_mul]
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun n : ℕ ↦ 2 * n))]
    · let e : ℕ ≃ Set.range (fun n : ℕ ↦ 2 * n) :=
        Equiv.ofInjective (fun n : ℕ ↦ 2 * n) (fun a b (h : 2 * a = 2 * b) ↦ by omega)
      exact (e.hasSum_iff).mp hcomp
    · intro m hm
      rw [Function.mem_support] at hm
      by_contra hnot
      apply hm
      have hndvd : ¬ 2 ∣ m := fun ⟨k, hk⟩ ↦ hnot ⟨k, hk.symm⟩
      rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd, Int.cast_zero, zero_mul]
  have hExp_abs : Summable (fun m : ℕ ↦ ‖(((PowerSeries.expand 2 (by norm_num) FZ).coeff m : ℤ) : ℂ) * q ^ m‖) := by
    have h0 := (hF_abs (tauA0 w)).hasSum
    have hcomp : HasSum (fun n : ℕ ↦ ‖(((PowerSeries.expand 2 (by norm_num) FZ).coeff (2 * n) : ℤ) : ℂ) * q ^ (2 * n)‖)
        (∑' n : ℕ, ‖((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (tauA0 w : ℂ) ^ n‖) := by
      refine h0.congr_fun fun n ↦ ?_
      rw [PowerSeries.coeff_expand_mul, hq0, pow_mul]
    have hs_all : HasSum (fun m : ℕ ↦ ‖(((PowerSeries.expand 2 (by norm_num) FZ).coeff m : ℤ) : ℂ) * q ^ m‖)
        (∑' n : ℕ, ‖((FZ.coeff n : ℤ) : ℂ) * Function.Periodic.qParam 1 (tauA0 w : ℂ) ^ n‖) := by
      rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun n : ℕ ↦ 2 * n))]
      · let e : ℕ ≃ Set.range (fun n : ℕ ↦ 2 * n) :=
          Equiv.ofInjective (fun n : ℕ ↦ 2 * n) (fun a b (h : 2 * a = 2 * b) ↦ by omega)
        exact (e.hasSum_iff).mp hcomp
      · intro m hm
        rw [Function.mem_support] at hm
        by_contra hnot
        apply hm
        have hndvd : ¬ 2 ∣ m := fun ⟨k, hk⟩ ↦ hnot ⟨k, hk.symm⟩
        rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd, Int.cast_zero, zero_mul, norm_zero]
    exact hs_all.summable
  have hX_has : HasSum (fun m : ℕ ↦ (((PowerSeries.X : ℤ⟦X⟧).coeff m : ℤ) : ℂ) * q ^ m) q := by
    refine (hasSum_ite_eq 1 q).congr_fun fun m ↦ ?_
    by_cases hm : m = 1
    · subst hm; simp
    · simp [PowerSeries.coeff_X, hm]
  have hX_abs : Summable (fun m : ℕ ↦ ‖(((PowerSeries.X : ℤ⟦X⟧).coeff m : ℤ) : ℂ) * q ^ m‖) := by
    refine (summable_of_ne_finset_zero (s := {1}) fun m hm ↦ ?_)
    have hm1 : m ≠ 1 := Finset.notMem_singleton.mp hm
    simp [PowerSeries.coeff_X, hm1]
  obtain ⟨hE2_has, hE2_abs⟩ := hrep_eval _ _ hE_has hE_abs _ _ hE_has hE_abs
  obtain ⟨hO2_has, hO2_abs⟩ := hrep_eval _ _ hO_has hO_abs _ _ hO_has hO_abs
  obtain ⟨hXO2_has, hXO2_abs⟩ := hrep_eval _ _ hX_has hX_abs _ _ hO2_has hO2_abs
  have hsub_has : HasSum (fun m : ℕ ↦ (((evenPart FZ ^ 2 - PowerSeries.X * oddPart FZ ^ 2).coeff m : ℤ) : ℂ) * q ^ m)
      (((F (tauA1 w) + F (tauA2 w)) / 2) * ((F (tauA1 w) + F (tauA2 w)) / 2) -
        q * (((F (tauA1 w) - F (tauA2 w)) / (2 * z)) * ((F (tauA1 w) - F (tauA2 w)) / (2 * z)))) := by
    have h := hE2_has.sub hXO2_has
    refine h.congr_fun fun m ↦ ?_
    simp only [map_sub, sq, Int.cast_sub, sub_mul]
  have hsub_abs : Summable (fun m : ℕ ↦ ‖(((evenPart FZ ^ 2 - PowerSeries.X * oddPart FZ ^ 2).coeff m : ℤ) : ℂ) * q ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hE2_abs.add hXO2_abs)
    simp only [map_sub, sq, Int.cast_sub, sub_mul]
    exact norm_sub_le _ _
  obtain ⟨hfin_has, _⟩ := hrep_eval _ _ hExp_has hExp_abs _ _ hsub_has hsub_abs
  have hval : F (tauA0 w) *
      (((F (tauA1 w) + F (tauA2 w)) / 2) * ((F (tauA1 w) + F (tauA2 w)) / 2) -
        q * (((F (tauA1 w) - F (tauA2 w)) / (2 * z)) * ((F (tauA1 w) - F (tauA2 w)) / (2 * z)))) =
      heckeProdTwoMF hN_odd F w := by
    rw [heckeProdTwoMF_apply, ← hz_sq]
    field_simp [hz_ne]
    ring
  rw [hval] at hfin_has
  simpa only [heckeProdTwoZ, smul_eq_mul] using hfin_has

/-- **Fricke law for `heckeProdTwoMF`**: if `F(w_N τ) = τ² · F'(τ)` (`F, F' ∈ M₂(Γ₀(N))`, `N` odd),
then `(heckeProdTwoMF F)(w_N τ) = τ⁶ · (heckeProdTwoMF F')(τ)`. -/
theorem heckeProdTwoMF_fricke {N : ℕ} [NeZero N] (hN_odd : Odd N)
    (F F' : ModularForm (Γ0N N) 2)
    (hfr : ∀ τ : ℍ, F (fricke N τ) = (τ : ℂ) ^ 2 * F' τ) (τ : ℍ) :
    heckeProdTwoMF hN_odd F (fricke N τ) = (τ : ℂ) ^ 6 * heckeProdTwoMF hN_odd F' τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h0 : tauA0 (fricke N τ) = fricke N (tauA1 τ) := by
    apply UpperHalfPlane.ext
    rw [coe_tauA0, coe_fricke, coe_fricke, coe_tauA1]
    field_simp [hN0, hτ0, h2ne]
  have h1 : tauA1 (fricke N τ) = fricke N (tauA0 τ) := by
    apply UpperHalfPlane.ext
    rw [coe_tauA1, coe_fricke, coe_fricke, coe_tauA0]
    field_simp [hN0, hτ0, h2ne]
  let m : ℕ := hN_odd.choose
  have hm : N = 2 * m + 1 := hN_odd.choose_spec
  let γ₂ : SL(2, ℤ) := ⟨!![(m : ℤ) + 1, 1; (N : ℤ), 2], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    omega⟩
  have hγ₂ : γ₂ ∈ Gamma0 N := mem_Gamma0_iff_dvd.mpr (by simp [γ₂])
  have hτ1 : (τ : ℂ) + 1 ≠ 0 := by
    intro h0'
    have him := congrArg Complex.im h0'
    simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at him
    exact τ.im_pos.ne' him
  have h2 : tauA2 (fricke N τ) = γ₂ • fricke N (tauA2 τ) := by
    apply UpperHalfPlane.ext
    rw [coe_tauA2, coe_fricke, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [coe_fricke, coe_tauA2]
    have hγ00 : ((γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) = (m : ℂ) + 1 := by
      simp [γ₂]
    have hγ01 : ((γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) = 1 := by simp [γ₂]
    have hγ10 : ((γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) = (N : ℂ) := by simp [γ₂]
    have hγ11 : ((γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) = 2 := by simp [γ₂]
    have hmC : (2 : ℂ) * (m : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hm.symm
    have hden : (N : ℂ) * (-1 / ((N : ℂ) * (((τ : ℂ) + 1) / 2))) + 2 =
        2 * (τ : ℂ) / ((τ : ℂ) + 1) := by
      field_simp [hN0, hτ1, h2ne]; ring
    have hnum : ((m : ℂ) + 1) * (-1 / ((N : ℂ) * (((τ : ℂ) + 1) / 2))) + 1 =
        ((N : ℂ) * (τ : ℂ) - 1) / ((N : ℂ) * ((τ : ℂ) + 1)) := by
      field_simp [hN0, hτ1, h2ne]
      linear_combination -hmC
    simp only [eq_intCast, Complex.ofReal_intCast]
    rw [hγ00, hγ01, hγ10, hγ11, hnum, hden]
    field_simp [hN0, hτ0, hτ1, h2ne]
    ring
  have hden_γ₂ : denom γ₂ (fricke N (tauA2 τ)) = 2 * (τ : ℂ) / ((τ : ℂ) + 1) := by
    rw [ModularGroup.denom_apply, coe_fricke, coe_tauA2]
    have hγ10 : ((γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) = (N : ℂ) := by simp [γ₂]
    have hγ11 : ((γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) = 2 := by simp [γ₂]
    rw [hγ10, hγ11]
    field_simp [hN0, hτ1, h2ne]; ring
  rw [heckeProdTwoMF_apply, heckeProdTwoMF_apply, h0, h1, h2, apply_smul_mf F hγ₂,
    hfr, hfr, hfr, hden_γ₂, coe_tauA0, coe_tauA1, coe_tauA2]
  field_simp [hτ1, h2ne]

/-- **`FrickeDualMF.heckeProdTwo`**: lifts a weight-2 `FrickeDualMF` to a weight-6 `FrickeDualMF`
via `heckeProdTwoMF`! -/
def FrickeDualMF.heckeProdTwo {N : ℕ} [NeZero N] (hN_odd : Odd N)
    (F : FrickeDualMF N 2) (FZ FZ' : ℤ⟦X⟧)
    (hFZ : PowerSeries.map (Int.castRingHom ℂ) FZ = qExpansion 1 F.form)
    (hFZ' : PowerSeries.map (Int.castRingHom ℂ) FZ' = qExpansion 1 F.dual) :
    FrickeDualMF N 6 :=
  FrickeDualMF.ofIntQExp (heckeProdTwoMF hN_odd F.form) (heckeProdTwoMF hN_odd F.dual)
    (heckeProdTwoZ FZ) (heckeProdTwoZ FZ')
    (map_heckeProdTwoZ hN_odd F.form FZ hFZ)
    (map_heckeProdTwoZ hN_odd F.dual FZ' hFZ')
    (heckeProdTwoMF_fricke hN_odd F.form F.dual F.fricke_eq)

/-- **`Δ(2τ) · Δ(τ/2) · Δ((τ+1)/2) = −Δ(τ)³`** on all of `ℍ`, proved by Sturm's theorem in
`M₃₆(SL₂(ℤ))` (checking only 4 coefficients `q⁰..q³`!). -/
theorem heckeProdTwo_discriminant (τ : ℍ) :
    heckeProdTwoFun (fun w ↦ ModularForm.discriminant w) τ =
      -(ModularForm.discriminant τ ^ 3) := by
  let lhs : ModularForm (Γ0N 1) 36 :=
    ModularForm.mcast (by norm_num) (heckeProdTwoMF (N := 1) odd_one (deltaFormN 1))
  let rhs : ModularForm (Γ0N 1) 36 :=
    ModularForm.mcast (by norm_num) (-(mfPowN (deltaFormN 1) 3))
  have hlhs_q : PowerSeries.map (Int.castRingHom ℂ) (heckeProdTwoZ deltaZ) = qExpansion 1 lhs := by
    have hq : qExpansion 1 lhs = qExpansion 1 (heckeProdTwoMF (N := 1) odd_one (deltaFormN 1)) := rfl
    rw [hq]
    exact map_heckeProdTwoZ odd_one (deltaFormN 1) deltaZ (map_deltaZ 1)
  have hrhs_q : PowerSeries.map (Int.castRingHom ℂ) (-(deltaZ ^ 3)) = qExpansion 1 rhs := by
    have hq : qExpansion 1 rhs = qExpansion 1 (-(mfPowN (deltaFormN 1) 3)) := rfl
    have hneg : qExpansion 1 (-⇑(mfPowN (deltaFormN 1) 3)) = -qExpansion 1 (mfPowN (deltaFormN 1) 3) := by
      have hsm := qExpansion_smulN (-1 : ℂ) (mfPowN (deltaFormN 1) 3)
      have heq : (-⇑(mfPowN (deltaFormN 1) 3) : ℍ → ℂ) = ⇑((-1 : ℂ) • mfPowN (deltaFormN 1) 3) := by
        funext w; simp
      rw [heq, hsm]; simp
    rw [hq, hneg, qExpansion_mfPowN, map_neg, map_pow, map_deltaZ 1]
  have hsturm : lhs = rhs := by
    have hidx1 : (Gamma0 1).index = 1 := by
      have htop : (Gamma0 1 : Subgroup SL(2, ℤ)) = ⊤ := by
        ext γ; simp
      rw [htop, Subgroup.index_top]
    have hw1 : (Γ0N 1).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 1
    refine ModularForm.eq_of_sturm_bound lhs rhs fun n hn ↦ ?_
    rw [Subgroup.card_quotient_mapGL_eq_index, hidx1] at hn
    have hn3 : n ≤ 3 := by omega
    rw [hw1, ← hlhs_q, ← hrhs_q, PowerSeries.coeff_map, PowerSeries.coeff_map]
    congr 1
    have hpent6 : AgreeTo 6 (PowerSeries.pentagonalSeries ℤ) (zT [1, -1, -1, 0, 0, 1, 0]) := by
      intro m hm
      rw [agreeZ_pent46 m (by omega)]
      have h : ∀ j ≤ 6, zT pent46 j = zT [1, -1, -1, 0, 0, 1, 0] j := by decide
      exact h m hm
    have hcertP := cert_of_agree_zT_pure (10 ^ 16) hpent6 (by decide)
    have hcertD := cert_deltaZ_pure hcertP
    let targetS : ℤ⟦X⟧ := PowerSeries.mk (zT [0, 1, -24, 252, -1472, 4830, -6048])
    have hcertTarget := cert_of_agree_zT_pure (10 ^ 16) (N := 6)
      (A := targetS) (l := [0, 1, -24, 252, -1472, 4830, -6048])
      (fun m _ ↦ PowerSeries.coeff_mk m _) (by decide)
    have hdiff := hcertD.sub hcertTarget
    have hdel : ∀ k ≤ 6, deltaZ.coeff k = ([0, 1, -24, 252, -1472, 4830, -6048] : List ℤ).getD k 0 := by
      intro k hk
      have h0 := hdiff.coeff_eq_zero (by decide) (by decide) k hk
      rw [map_sub, sub_eq_zero] at h0
      simpa [targetS, zT] using h0
    have hmul : ∀ (A B : ℤ⟦X⟧) (m : ℕ),
        (A * B).coeff m = ∑ i ∈ Finset.range (m + 1), A.coeff i * B.coeff (m - i) := fun A B m ↦ by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.coeff i * B.coeff j)]
    have hdel0 : deltaZ.coeff 0 = 0 := hdel 0 (by norm_num)
    have hdel1 : deltaZ.coeff 1 = 1 := hdel 1 (by norm_num)
    have hex0 : (PowerSeries.expand 2 (by norm_num : (2 : ℕ) ≠ 0) deltaZ).coeff 0 = 0 := by
      rw [PowerSeries.coeff_expand]; simp [hdel0]
    have hex1 : (PowerSeries.expand 2 (by norm_num : (2 : ℕ) ≠ 0) deltaZ).coeff 1 = 0 := by
      rw [PowerSeries.coeff_expand]; norm_num
    have hex2 : (PowerSeries.expand 2 (by norm_num : (2 : ℕ) ≠ 0) deltaZ).coeff 2 = 1 := by
      rw [PowerSeries.coeff_expand]; simp [hdel1]
    have hex3 : (PowerSeries.expand 2 (by norm_num : (2 : ℕ) ≠ 0) deltaZ).coeff 3 = 0 := by
      rw [PowerSeries.coeff_expand]; norm_num
    have hev0 : (evenPart deltaZ).coeff 0 = 0 := by simp [evenPart, hdel0]
    have hod0 : (oddPart deltaZ).coeff 0 = 1 := by simp [oddPart, hdel1]
    have hB0 : (evenPart deltaZ ^ 2 - PowerSeries.X * oddPart deltaZ ^ 2).coeff 0 = 0 := by
      rw [map_sub, sq, sq, hmul, hmul]
      simp [hev0]
    have hB1 : (evenPart deltaZ ^ 2 - PowerSeries.X * oddPart deltaZ ^ 2).coeff 1 = -1 := by
      rw [map_sub, sq, sq]
      simp_rw [hmul]
      simp [Finset.sum_range_succ, hev0, hod0]
    have hD3 : ∀ m ≤ 3, (deltaZ ^ 3).coeff m = if m = 3 then 1 else 0 := fun m hm ↦ by
      rw [show deltaZ ^ 3 = deltaZ * (deltaZ * deltaZ) by ring]
      interval_cases m
      · simp [hmul, hdel0]
      · simp [hmul, Finset.sum_range_succ, hdel0]
      · simp [hmul, Finset.sum_range_succ, hdel0]
      · simp [hmul, Finset.sum_range_succ, hdel0, hdel1]
    have hcoeff_hecke : ∀ m ≤ 3, (heckeProdTwoZ deltaZ).coeff m = (-(deltaZ ^ 3)).coeff m := by
      intro m hm
      rw [heckeProdTwoZ, map_neg, hmul, hD3 m hm]
      interval_cases m
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hex0, zero_mul]
        norm_num
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hex0, hex1, zero_mul, add_zero]
        norm_num
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, hex0, hex1, hex2,
          hB0, zero_mul, one_mul, add_zero]
        norm_num
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, hex0, hex1, hex2,
          hex3, hB1, zero_mul, one_mul, add_zero]
        norm_num
    exact hcoeff_hecke n hn3
  have hτ := congrArg (fun M : ModularForm (Γ0N 1) 36 ↦ M τ) hsturm
  change heckeProdTwoFun (fun w ↦ ModularForm.discriminant w) τ = -(ModularForm.discriminant τ ^ 3)
  exact hτ

/-- **The universal weight-12 `T₂`-product identity for `Δ(τ) · Δ(Nτ)` (`E₀²`)**:
for any odd `N`, `∏_{A ∈ primitiveReps 2} (Δ(A•τ) · Δ(N(A•τ))) = (Δ(τ) · Δ(Nτ))³`. -/
theorem prod_primitiveReps_two_etaSymSq {N : ℕ} [NeZero N] (hN_odd : Odd N) (τ : ℍ) :
    ∏ A ∈ primitiveReps (2 : ℤ),
      (deltaFormN N (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ) *
       deltaNFormN N (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ)) =
      (deltaFormN N τ * deltaNFormN N τ) ^ 3 := by
  rw [Finset.prod_mul_distrib, prod_primitiveReps_two, prod_primitiveReps_two]
  have h1 : heckeProdTwoFun (fun w ↦ deltaFormN N w) τ = -(ModularForm.discriminant τ ^ 3) :=
    heckeProdTwo_discriminant τ
  have h2 : heckeProdTwoFun (fun w ↦ deltaNFormN N w) τ =
      -(ModularForm.discriminant (scaleGL N • τ) ^ 3) := by
    obtain ⟨m, hm⟩ := hN_odd
    have hs0 : scaleGL N • tauA0 τ = tauA0 (scaleGL N • τ) := by
      apply UpperHalfPlane.ext; simp [coe_scaleGL_smul, coe_tauA0]; ring
    have hs1 : scaleGL N • tauA1 τ = tauA1 (scaleGL N • τ) := by
      apply UpperHalfPlane.ext; simp [coe_scaleGL_smul, coe_tauA1]; ring
    have hs2 : scaleGL N • tauA2 τ = (ModularGroup.T ^ (m : ℤ)) • tauA2 (scaleGL N • τ) := by
      apply UpperHalfPlane.ext
      rw [coe_scaleGL_smul, coe_tauA2, UpperHalfPlane.modular_T_zpow_smul,
        UpperHalfPlane.coe_vadd, coe_tauA2, coe_scaleGL_smul]
      have hmC : (N : ℂ) = 2 * (m : ℂ) + 1 := by exact_mod_cast hm
      push_cast; rw [hmC]; ring
    have hT_inv : ModularForm.discriminant ((ModularGroup.T ^ (m : ℤ)) • tauA2 (scaleGL N • τ)) =
        ModularForm.discriminant (tauA2 (scaleGL N • τ)) := by
      have h := congrFun (CuspForm.discriminant.slash_action_eq'
        (mapGL ℝ (ModularGroup.T ^ (m : ℤ))) ⟨ModularGroup.T ^ (m : ℤ), rfl⟩)
        (tauA2 (scaleGL N • τ))
      rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
        ModularForm.SL_slash_apply] at h
      have hden : denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ))
          (ModularGroup.T ^ (m : ℤ)))) (tauA2 (scaleGL N • τ)) = 1 := by
        rw [ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
        simp
      rw [hden] at h
      simpa using h
    simp only [heckeProdTwoFun, deltaNFormN_apply, hs0, hs1, hs2, hT_inv]
    exact heckeProdTwo_discriminant (scaleGL N • τ)
  rw [h1, h2, deltaFormN_apply, deltaNFormN_apply]
  ring

end HeckeProdTwo

/-! ## 5. Binomial split & universal weight-12 `Fricke` and `Hecke ℓ = 2` chart constructors -/

section ChartConstructors

/-- Binomial partition of `(a + b)^{2n - 1} = 1`: splits cleanly into a multiple of `a^n` plus a
multiple of `b^n`. -/
theorem binom_split_pow {n : ℕ} (hn : 0 < n) {a b : ℂ} (hab : a + b = 1) :
    a ^ n * (∑ k ∈ Finset.range n,
        (((2 * n - 1).choose k : ℕ) : ℂ) * a ^ (n - 1 - k) * b ^ k) +
      b ^ n * (∑ k ∈ Finset.range n,
        (((2 * n - 1).choose (k + n) : ℕ) : ℂ) * a ^ (n - 1 - k) * b ^ k) = 1 := by
  have h2n : 2 * n - 1 + 1 = n + n := by omega
  have hbin : (a + b) ^ (2 * n - 1) =
      ∑ i ∈ Finset.range (n + n), a ^ i * b ^ (2 * n - 1 - i) * (((2 * n - 1).choose i : ℕ) : ℂ) := by
    rw [add_pow, h2n]
  rw [hab, one_pow] at hbin
  rw [Finset.sum_range_add] at hbin
  -- Reindex the first half `i ∈ [0, n)` via `k = i` (gives `b^n` terms) and second half `i = n + k` (gives `a^n` terms):
  have hfirst : (∑ k ∈ Finset.range n,
        a ^ k * b ^ (2 * n - 1 - k) * (((2 * n - 1).choose k : ℕ) : ℂ)) =
      b ^ n * ∑ k ∈ Finset.range n,
        (((2 * n - 1).choose (k + n) : ℕ) : ℂ) * a ^ (n - 1 - k) * b ^ k := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun k ↦
      b ^ n * ((((2 * n - 1).choose (k + n) : ℕ) : ℂ) * a ^ (n - 1 - k) * b ^ k)) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hch : (2 * n - 1).choose (n - 1 - k + n) = (2 * n - 1).choose k := by
      have h1 : n - 1 - k + n = 2 * n - 1 - k := by omega
      rw [h1, Nat.choose_symm (by omega)]
    have ha_exp : n - 1 - (n - 1 - k) = k := by omega
    have hb_exp : n + (n - 1 - k) = 2 * n - 1 - k := by omega
    rw [hch, ha_exp, ← hb_exp, pow_add]
    ring
  have hsecond : (∑ k ∈ Finset.range n,
        a ^ (n + k) * b ^ (2 * n - 1 - (n + k)) * (((2 * n - 1).choose (n + k) : ℕ) : ℂ)) =
      a ^ n * ∑ k ∈ Finset.range n,
        (((2 * n - 1).choose k : ℕ) : ℂ) * a ^ (n - 1 - k) * b ^ k := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun k ↦
      a ^ n * ((((2 * n - 1).choose k : ℕ) : ℂ) * a ^ (n - 1 - k) * b ^ k)) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hch : (2 * n - 1).choose (n - 1 - k) = (2 * n - 1).choose (n + k) := by
      have h1 : n - 1 - k = 2 * n - 1 - (n + k) := by omega
      rw [h1, Nat.choose_symm (by omega)]
    have ha_exp : n + (n - 1 - (n - 1 - k)) = n + k := by omega
    have hb_exp : 2 * n - 1 - (n + k) = n - 1 - k := by omega
    rw [hch, hb_exp, pow_add]
    have ha2 : n - 1 - (n - 1 - k) = k := by omega
    rw [ha2]; ring
  rw [hfirst, hsecond] at hbin
  linear_combination -hbin

private theorem isGamma0Fn_binom_sum {N : ℕ} [NeZero N] {α β : ℍ → ℂ}
    (hα : IsGamma0Fn N ℚ α) (hβ : IsGamma0Fn N ℚ β) (m : ℕ) (f : ℕ → ℕ) :
    IsGamma0Fn N ℚ (fun τ : ℍ ↦
      ∑ k ∈ Finset.range (m + 1), ((f k : ℕ) : ℂ) * α τ ^ (m - k) * β τ ^ k) := by
  suffices ∀ s : Finset ℕ, IsGamma0Fn N ℚ (fun τ : ℍ ↦
      ∑ k ∈ s, ((f k : ℕ) : ℂ) * α τ ^ (m - k) * β τ ^ k) from this (Finset.range (m + 1))
  intro s
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun _ : ℍ ↦ (0 : ℂ)) = fun _ : ℍ ↦ ((0 : ℚ) : ℂ) := by funext _; simp
    simpa [h0] using IsGamma0Fn.const (N := N) (0 : ℚ)
  | @insert k s hk ih =>
    have heq : (fun τ : ℍ ↦ ∑ j ∈ insert k s, ((f j : ℕ) : ℂ) * α τ ^ (m - j) * β τ ^ j) =
        (fun τ ↦ (((f k : ℚ) : ℂ) * α τ ^ (m - k)) * β τ ^ k) +
          fun τ ↦ ∑ j ∈ s, ((f j : ℕ) : ℂ) * α τ ^ (m - j) * β τ ^ j := by
      funext τ; simp [Finset.sum_insert hk]
    rw [heq]
    exact (((IsGamma0Fn.const (N := N) (f k : ℚ)).mul (hα.pow (m - k))).mul (hβ.pow k)).add ih

def wt4D {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (τ : ℍ) : ℂ :=
  F.form τ ^ 6 / etaSymFormN N hN2 τ ^ 2

def wt4A {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F G : FrickeDualMF N 4) (τ : ℍ) : ℂ :=
  G.form τ * F.form τ ^ 11 / etaSymFormN N hN2 τ ^ 4

theorem wt4_hd_g0 {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) : IsGamma0Fn N ℚ (wt4D hN2 F) :=
  FrickeDualMF.pow_div_pow_isGamma0Fn F (FrickeDualMF.etaSym N hN2) 6 2
    (by norm_num) (etaSymFormN_ne_zero N hN2)

theorem wt4_hA_g0 {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F G : FrickeDualMF N 4) : IsGamma0Fn N ℚ (wt4A hN2 F G) :=
  FrickeDualMF.mul_pow_div_pow_isGamma0Fn G F (FrickeDualMF.etaSym N hN2) 11 4
    (by norm_num) (etaSymFormN_ne_zero N hN2)

theorem wt4_hd_ev {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (hF_ne : ∀ᶠ τ : ℍ in atImInfty, F.form τ ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, wt4D hN2 F τ ≠ 0 := by
  filter_upwards [hF_ne] with τ hτ
  exact div_ne_zero (pow_ne_zero 6 hτ) (pow_ne_zero 2 (etaSymFormN_ne_zero N hN2 τ))

theorem wt4_hdf_ev {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (hFd_ne : ∀ᶠ τ : ℍ in atImInfty, F.dual τ ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, wt4D hN2 F (fricke N τ) ≠ 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  filter_upwards [hFd_ne] with τ hτ
  change F.form (fricke N τ) ^ 6 / etaSymFormN N hN2 (fricke N τ) ^ 2 ≠ 0
  rw [F.fricke_eq, etaSymFormN_fricke N hN2]
  exact div_ne_zero (pow_ne_zero 6 (mul_ne_zero (pow_ne_zero 4 τ.ne_zero) hτ))
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hN0) (pow_ne_zero 12 τ.ne_zero))
      (etaSymFormN_ne_zero N hN2 τ)))

theorem wt4_hx_ne {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {base : PeriodBridge N W}
    (fr : base.FrickeRelation (-1)) (F G : FrickeDualMF N 4)
    (hF_ne : ∀ᶠ τ : ℍ in atImInfty, F.form τ ≠ 0)
    (hx_ne : ∀ x₀ y₀ hns, fr.T₀ = .some x₀ y₀ hns →
      ∀ᶠ τ : ℍ in atImInfty, G.form τ ≠ (x₀ : ℂ) * F.form τ) :
    ∀ x₀ y₀ hns, fr.T₀ = .some x₀ y₀ hns →
      ∀ᶠ τ : ℍ in atImInfty, wt4A hN2 F G τ ≠ (x₀ : ℂ) * wt4D hN2 F τ ^ 2 := by
  intro x₀ y₀ hns hT₀
  filter_upwards [hF_ne, hx_ne x₀ y₀ hns hT₀] with τ hFτ hGτ hEq
  apply hGτ
  have hE4 := pow_ne_zero 4 (etaSymFormN_ne_zero N hN2 τ)
  have hF11 := pow_ne_zero 11 hFτ
  have h1 : G.form τ * F.form τ ^ 11 = (x₀ : ℂ) * F.form τ ^ 12 := by
    dsimp only [wt4A, wt4D] at hEq
    have hd2 : (F.form τ ^ 6 / etaSymFormN N hN2 τ ^ 2) ^ 2 =
        F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 4 := by ring
    rw [hd2, mul_div_assoc'] at hEq
    exact (div_left_inj₀ hE4).mp hEq
  have h2 : (G.form τ - (x₀ : ℂ) * F.form τ) * F.form τ ^ 11 = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hF11)

theorem wt4_hA_U {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (base : PeriodBridge N W)
    (F G : FrickeDualMF N 4) (U_dom : Set ℂ)
    (hFG_U : ∀ z ∈ U_dom,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      F.form (ofComplex z) ≠ 0 ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * F.form (ofComplex z) =
        G.form (ofComplex z)) :
    ∀ z ∈ U_dom,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) *
          wt4D hN2 F (ofComplex z) ^ 2 =
        wt4A hN2 F G (ofComplex z) := by
  intro z hz
  obtain ⟨hnot, _, hwp⟩ := hFG_U z hz
  refine ⟨hnot, ?_⟩
  dsimp only [wt4D, wt4A]
  have hd2 : (F.form (ofComplex z) ^ 6 / etaSymFormN N hN2 (ofComplex z) ^ 2) ^ 2 =
      F.form (ofComplex z) ^ 12 / etaSymFormN N hN2 (ofComplex z) ^ 4 := by ring
  rw [hd2, mul_div_assoc']
  exact congrArg (· / etaSymFormN N hN2 (ofComplex z) ^ 4)
    (by linear_combination F.form (ofComplex z) ^ 11 * hwp)

/-- **Universal Weight-4 Fricke `DenomBridge` constructor** (`89b1 / 113a1 / 233a1`):
from `F, G ∈ M₄(Γ₀(N))`, builds `D : DenomBridge N W` with `D.base = base`,
`D.d τ = F.form τ ^ 6 / E₀ τ ^ 2`, and `D.A τ = G.form τ * F.form τ ^ 11 / E₀ τ ^ 4`
(ZERO `M_A`, ZERO `M_C` Sturm certificates!). -/
def ofWeightFourFrickeBridge
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1))
    (F G : FrickeDualMF N 4)
    (hF_ne : ∀ᶠ τ : ℍ in atImInfty, F.form τ ≠ 0)
    (hFd_ne : ∀ᶠ τ : ℍ in atImInfty, F.dual τ ≠ 0)
    (hx_ne : ∀ x₀ y₀ hns, fr.T₀ = .some x₀ y₀ hns →
      ∀ᶠ τ : ℍ in atImInfty, G.form τ ≠ (x₀ : ℂ) * F.form τ)
    (U_dom : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hFG_U : ∀ z ∈ U_dom,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      F.form (ofComplex z) ≠ 0 ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * F.form (ofComplex z) =
        G.form (ofComplex z))
    (C₀ : ℍ → ℂ)
    (hC₀_mer : MeromorphicAt (cuspFunction 1 C₀) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C₀ ∈ coeffSeries ℚ)
    (hC₀_ev : ∀ᶠ τ : ℍ in atImInfty,
      eichler base.f τ ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler base.f τ) * (F.form τ ^ 6 / etaSymFormN N hN2 τ ^ 2) ^ 3 =
        2 * C₀ τ + (W.a₁ : ℂ) * (G.form τ * F.form τ ^ 11 / etaSymFormN N hN2 τ ^ 4) *
          (F.form τ ^ 6 / etaSymFormN N hN2 τ ^ 2) +
        (W.a₃ : ℂ) * (F.form τ ^ 6 / etaSymFormN N hN2 τ ^ 2) ^ 3) :
    DenomBridge N W :=
  DenomBridge.ofA_of_rat_T0 base fr (wt4D hN2 F) (wt4A hN2 F G)
    (wt4_hd_g0 hN2 F) (wt4_hA_g0 hN2 F G).mdiff (wt4_hA_g0 hN2 F G).inv
    (wt4_hA_g0 hN2 F G).mer (wt4_hA_g0 hN2 F G).coeff
    (wt4_hd_ev hN2 F hF_ne) (wt4_hdf_ev hN2 F hFd_ne)
    (wt4_hx_ne hN2 fr F G hF_ne hx_ne) U_dom hU_closure (wt4_hA_U hN2 base F G U_dom hFG_U)
    C₀ hC₀_mer hC₀_ev

@[simp] theorem ofWeightFourFrickeBridge_base
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (F G : FrickeDualMF N 4)
    (hF_ne hFd_ne hx_ne U_dom hU_closure hFG_U C₀ hC₀_mer hC₀_ev) :
    (ofWeightFourFrickeBridge hN2 base fr F G hF_ne hFd_ne hx_ne U_dom hU_closure hFG_U
      C₀ hC₀_mer hC₀_ev).base = base := by rfl

@[simp] theorem ofWeightFourFrickeBridge_d
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (F G : FrickeDualMF N 4)
    (hF_ne hFd_ne hx_ne U_dom hU_closure hFG_U C₀ hC₀_mer hC₀_ev) (τ : ℍ) :
    (ofWeightFourFrickeBridge hN2 base fr F G hF_ne hFd_ne hx_ne U_dom hU_closure hFG_U
      C₀ hC₀_mer hC₀_ev).d τ = F.form τ ^ 6 / etaSymFormN N hN2 τ ^ 2 := by rfl

@[simp] theorem ofWeightFourFrickeBridge_A
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (F G : FrickeDualMF N 4)
    (hF_ne hFd_ne hx_ne U_dom hU_closure hFG_U C₀ hC₀_mer hC₀_ev) (τ : ℍ) :
    (ofWeightFourFrickeBridge hN2 base fr F G hF_ne hFd_ne hx_ne U_dom hU_closure hFG_U
      C₀ hC₀_mer hC₀_ev).A τ = G.form τ * F.form τ ^ 11 / etaSymFormN N hN2 τ ^ 4 := by rfl

private def wt4F' {N : ℕ} [NeZero N] (F : FrickeDualMF N 4) : FrickeDualMF N 4 :=
  FrickeDualMF.smul ((N : ℚ)⁻¹ ^ 2) (FrickeDualMF.frickeDualEven (by decide) F)

private theorem wt4F'_form_apply {N : ℕ} [NeZero N] (F : FrickeDualMF N 4) (τ : ℍ) :
    (wt4F' F).form τ = (N : ℂ) ^ (-2 : ℤ) * F.dual τ := by
  change ((((N : ℚ)⁻¹ ^ 2 : ℚ) : ℂ)) * F.dual τ = _
  push_cast
  rw [_root_.zpow_neg, _root_.zpow_ofNat, inv_pow]

def wt4Alpha {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (U : FrickeDualMF N 8) (τ : ℍ) : ℂ :=
  U.form τ * F.form τ / etaSymFormN N hN2 τ

def wt4Beta {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (V : FrickeDualMF N 8) (τ : ℍ) : ℂ :=
  V.form τ * ((N : ℂ) ^ (-2 : ℤ) * F.dual τ) / etaSymFormN N hN2 τ

private theorem wt4Alpha_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (U : FrickeDualMF N 8) :
    IsGamma0Fn N ℚ (wt4Alpha hN2 F U) := by
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn U F (FrickeDualMF.etaSym N hN2) 1 1
    (by norm_num) (etaSymFormN_ne_zero N hN2)
  have heq : (fun τ : ℍ ↦ U.form τ * F.form τ ^ 1 / (FrickeDualMF.etaSym N hN2).form τ ^ 1) =
      wt4Alpha hN2 F U := funext fun τ ↦ by simp only [pow_one, FrickeDualMF.etaSym_form, wt4Alpha]
  rwa [heq] at h

private theorem wt4Beta_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (V : FrickeDualMF N 8) :
    IsGamma0Fn N ℚ (wt4Beta hN2 F V) := by
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn V (wt4F' F) (FrickeDualMF.etaSym N hN2) 1 1
    (by norm_num) (etaSymFormN_ne_zero N hN2)
  have heq : (fun τ : ℍ ↦ V.form τ * (wt4F' F).form τ ^ 1 / (FrickeDualMF.etaSym N hN2).form τ ^ 1) =
      wt4Beta hN2 F V := by
    funext τ
    simp only [pow_one, wt4Beta, wt4F'_form_apply]
    rfl
  rwa [heq] at h

def wt4UFun {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (U V : FrickeDualMF N 8) : ℍ → ℂ :=
  (fun τ ↦ U.form τ ^ 6 / etaSymFormN N hN2 τ ^ 4) *
    (fun τ ↦ ∑ k ∈ Finset.range 6,
      (((11).choose k : ℕ) : ℂ) * wt4Alpha hN2 F U τ ^ (5 - k) * wt4Beta hN2 F V τ ^ k)

def wt4VFun {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (U V : FrickeDualMF N 8) : ℍ → ℂ :=
  (fun τ ↦ V.form τ ^ 6 / etaSymFormN N hN2 τ ^ 4) *
    (fun τ ↦ ∑ k ∈ Finset.range 6,
      (((11).choose (k + 6) : ℕ) : ℂ) * wt4Alpha hN2 F U τ ^ (5 - k) * wt4Beta hN2 F V τ ^ k)

theorem wt4UFun_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (U V : FrickeDualMF N 8) :
    IsGamma0Fn N ℚ (wt4UFun hN2 F U V) := by
  have hU := FrickeDualMF.pow_div_pow_isGamma0Fn U (FrickeDualMF.etaSym N hN2) 6 4
    (by norm_num) (etaSymFormN_ne_zero N hN2)
  have hP := isGamma0Fn_binom_sum (wt4Alpha_g0 hN2 F U) (wt4Beta_g0 hN2 F V) 5
    (fun k ↦ (11).choose k)
  have hM := hU.mul hP
  have heq : ((fun τ : ℍ ↦ U.form τ ^ 6 / (FrickeDualMF.etaSym N hN2).form τ ^ 4) *
      (fun τ : ℍ ↦ ∑ k ∈ Finset.range (5 + 1),
        (((11).choose k : ℕ) : ℂ) * wt4Alpha hN2 F U τ ^ (5 - k) * wt4Beta hN2 F V τ ^ k)) =
      wt4UFun hN2 F U V := by
    funext τ
    simp only [wt4UFun, Pi.mul_apply, FrickeDualMF.etaSym_form]
  rwa [heq] at hM

theorem wt4VFun_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 4) (U V : FrickeDualMF N 8) :
    IsGamma0Fn N ℚ (wt4VFun hN2 F U V) := by
  have hV := FrickeDualMF.pow_div_pow_isGamma0Fn V (FrickeDualMF.etaSym N hN2) 6 4
    (by norm_num) (etaSymFormN_ne_zero N hN2)
  have hP := isGamma0Fn_binom_sum (wt4Alpha_g0 hN2 F U) (wt4Beta_g0 hN2 F V) 5
    (fun k ↦ (11).choose (k + 6))
  have hM := hV.mul hP
  have heq : ((fun τ : ℍ ↦ V.form τ ^ 6 / (FrickeDualMF.etaSym N hN2).form τ ^ 4) *
      (fun τ : ℍ ↦ ∑ k ∈ Finset.range (5 + 1),
        (((11).choose (k + 6) : ℕ) : ℂ) * wt4Alpha hN2 F U τ ^ (5 - k) * wt4Beta hN2 F V τ ^ k)) =
      wt4VFun hN2 F U V := by
    funext τ
    simp only [wt4VFun, Pi.mul_apply, FrickeDualMF.etaSym_form]
  rwa [heq] at hM

theorem wt4_bezout_eq {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    (F : FrickeDualMF N 4) (U V : FrickeDualMF N 8)
    (hd : ∀ τ : ℍ, D.d τ = F.form τ ^ 6 / etaSymFormN N hN2 τ ^ 2)
    (hbez : ∀ τ : ℍ,
      U.form τ * F.form τ + V.form τ * ((N : ℂ) ^ (-2 : ℤ) * F.dual τ) = etaSymFormN N hN2 τ)
    (τ : ℍ) :
    wt4UFun hN2 F U V τ * D.d τ + wt4VFun hN2 F U V τ * D.d (fricke N τ) = ((1 : ℤ) : ℂ) := by
  have hE := etaSymFormN_ne_zero N hN2 τ
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hab : wt4Alpha hN2 F U τ + wt4Beta hN2 F V τ = 1 := by
    rw [wt4Alpha, wt4Beta, ← add_div, hbez τ, div_self hE]
  have hdf : D.d (fricke N τ) =
      ((N : ℂ) ^ (-2 : ℤ) * F.dual τ) ^ 6 / etaSymFormN N hN2 τ ^ 2 := by
    rw [hd (fricke N τ), F.fricke_eq, etaSymFormN_fricke N hN2]
    have hτ24 : (τ : ℂ) ^ 24 ≠ 0 := pow_ne_zero 24 τ.ne_zero
    have hN12 : (N : ℂ) ^ 12 ≠ 0 := pow_ne_zero 12 hN0
    have hE2 : etaSymFormN N hN2 τ ^ 2 ≠ 0 := pow_ne_zero 2 hE
    rw [_root_.zpow_neg, _root_.zpow_ofNat]
    field_simp [hN0, τ.ne_zero, hτ24, hN12, hE2]
  have hsp := binom_split_pow (n := 6) (by norm_num) hab
  have hα6 : wt4Alpha hN2 F U τ ^ 6 = (U.form τ ^ 6 / etaSymFormN N hN2 τ ^ 4) * D.d τ := by
    rw [wt4Alpha, hd τ]; field_simp [hE]
  have hβ6 : wt4Beta hN2 F V τ ^ 6 =
      (V.form τ ^ 6 / etaSymFormN N hN2 τ ^ 4) * D.d (fricke N τ) := by
    rw [wt4Beta, hdf]; field_simp [hE]
  simp only [wt4UFun, wt4VFun, Pi.mul_apply, Int.cast_one]
  rw [← hsp, hα6, hβ6]
  ring

/-- **Universal Weight-4 Fricke `FrickeBezout` constructor (`m = 1`)**: from ONE weight-12 Bézout
identity `U · F + V · (N⁻² · F.dual) = E₀`, produces `D.FrickeBezout fr` for any `D` with
`D.d τ = F.form τ ^ 6 / E₀ τ ^ 2`! -/
def ofWeightFourFrickeBezout
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} (fr : D.base.FrickeRelation (-1))
    (F : FrickeDualMF N 4) (U V : FrickeDualMF N 8)
    (hd : ∀ τ : ℍ, D.d τ = F.form τ ^ 6 / etaSymFormN N hN2 τ ^ 2)
    (hbez : ∀ τ : ℍ,
      U.form τ * F.form τ + V.form τ * ((N : ℂ) ^ (-2 : ℤ) * F.dual τ) = etaSymFormN N hN2 τ) :
    D.FrickeBezout fr where
  hε := Or.inr rfl
  u := wt4UFun hN2 F U V
  v := wt4VFun hN2 F U V
  m := 1
  hu := wt4UFun_g0 hN2 F U V
  hv := wt4VFun_g0 hN2 F U V
  hm := one_ne_zero
  bezout := wt4_bezout_eq hN2 F U V hd hbez

def wt2D {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) (τ : ℍ) : ℂ :=
  F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2

def wt2A {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F G : FrickeDualMF N 2) (τ : ℍ) : ℂ :=
  G.form τ * F.form τ ^ 23 / etaSymFormN N hN2 τ ^ 4

theorem wt2_hd_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) : IsGamma0Fn N ℚ (wt2D hN2 F) :=
  FrickeDualMF.pow_div_pow_isGamma0Fn F (FrickeDualMF.etaSym N hN2) 12 2
    (by norm_num) (etaSymFormN_ne_zero N hN2)

theorem wt2_hA_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F G : FrickeDualMF N 2) : IsGamma0Fn N ℚ (wt2A hN2 F G) :=
  FrickeDualMF.mul_pow_div_pow_isGamma0Fn G F (FrickeDualMF.etaSym N hN2) 23 4
    (by norm_num) (etaSymFormN_ne_zero N hN2)

theorem wt2_hd_ev {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) (hF_ne : ∀ᶠ τ : ℍ in atImInfty, F.form τ ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, wt2D hN2 F τ ≠ 0 := by
  filter_upwards [hF_ne] with τ hτ
  exact div_ne_zero (pow_ne_zero 12 hτ) (pow_ne_zero 2 (etaSymFormN_ne_zero N hN2 τ))

theorem wt2_hdf_ev {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) (hFd_ne : ∀ᶠ τ : ℍ in atImInfty, F.dual τ ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, wt2D hN2 F (fricke N τ) ≠ 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  filter_upwards [hFd_ne] with τ hτ
  change F.form (fricke N τ) ^ 12 / etaSymFormN N hN2 (fricke N τ) ^ 2 ≠ 0
  rw [F.fricke_eq, etaSymFormN_fricke N hN2]
  exact div_ne_zero (pow_ne_zero 12 (mul_ne_zero (pow_ne_zero 2 τ.ne_zero) hτ))
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hN0) (pow_ne_zero 12 τ.ne_zero))
      (etaSymFormN_ne_zero N hN2 τ)))

theorem wt2_hA_U {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (base : PeriodBridge N W)
    (F G : FrickeDualMF N 2) (U_dom : Set ℂ)
    (hFG_U : ∀ z ∈ U_dom,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      F.form (ofComplex z) ≠ 0 ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * F.form (ofComplex z) =
        G.form (ofComplex z)) :
    ∀ z ∈ U_dom,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) *
          wt2D hN2 F (ofComplex z) ^ 2 =
        wt2A hN2 F G (ofComplex z) := by
  intro z hz
  obtain ⟨hnot, _, hwp⟩ := hFG_U z hz
  refine ⟨hnot, ?_⟩
  dsimp only [wt2D, wt2A]
  have hd2 : (F.form (ofComplex z) ^ 12 / etaSymFormN N hN2 (ofComplex z) ^ 2) ^ 2 =
      F.form (ofComplex z) ^ 24 / etaSymFormN N hN2 (ofComplex z) ^ 4 := by ring
  rw [hd2, mul_div_assoc']
  exact congrArg (· / etaSymFormN N hN2 (ofComplex z) ^ 4)
    (by linear_combination F.form (ofComplex z) ^ 23 * hwp)

/-- **Universal Weight-2 Hecke `ℓ = 2` `DenomBridge` constructor** (`139a1 / 179a1`):
from `F, G ∈ M₂(Γ₀(N))` (`T₀ = 0`), builds `D : DenomBridge N W` with `D.base = base`,
`D.d τ = F.form τ ^ 12 / E₀ τ ^ 2`, and `D.A τ = G.form τ * F.form τ ^ 23 / E₀ τ ^ 4`
(ZERO `M_A`, ZERO `M_C` Sturm certificates!). -/
def ofWeightTwoHeckeTwoBridge
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (F G : FrickeDualMF N 2)
    (hF_ne : ∀ᶠ τ : ℍ in atImInfty, F.form τ ≠ 0)
    (hFd_ne : ∀ᶠ τ : ℍ in atImInfty, F.dual τ ≠ 0)
    (U_dom : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hFG_U : ∀ z ∈ U_dom,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      F.form (ofComplex z) ≠ 0 ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * F.form (ofComplex z) =
        G.form (ofComplex z))
    (C₀ : ℍ → ℂ)
    (hC₀_mer : MeromorphicAt (cuspFunction 1 C₀) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C₀ ∈ coeffSeries ℚ)
    (hC₀_ev : ∀ᶠ τ : ℍ in atImInfty,
      eichler base.f τ ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler base.f τ) * (F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2) ^ 3 =
        2 * C₀ τ + (W.a₁ : ℂ) * (G.form τ * F.form τ ^ 23 / etaSymFormN N hN2 τ ^ 4) *
          (F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2) +
        (W.a₃ : ℂ) * (F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2) ^ 3) :
    DenomBridge N W :=
  DenomBridge.ofA_of_T0_zero base fr hT₀ (wt2D hN2 F) (wt2A hN2 F G)
    (wt2_hd_g0 hN2 F) (wt2_hA_g0 hN2 F G).mdiff (wt2_hA_g0 hN2 F G).inv
    (wt2_hA_g0 hN2 F G).mer (wt2_hA_g0 hN2 F G).coeff
    (wt2_hd_ev hN2 F hF_ne) (wt2_hdf_ev hN2 F hFd_ne)
    U_dom hU_closure (wt2_hA_U hN2 base F G U_dom hFG_U) C₀ hC₀_mer hC₀_ev

@[simp] theorem ofWeightTwoHeckeTwoBridge_base
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (F G : FrickeDualMF N 2)
    (hF_ne hFd_ne U_dom hU_closure hFG_U C₀ hC₀_mer hC₀_ev) :
    (ofWeightTwoHeckeTwoBridge hN2 base fr hT₀ F G hF_ne hFd_ne U_dom hU_closure hFG_U
      C₀ hC₀_mer hC₀_ev).base = base := by rfl

@[simp] theorem ofWeightTwoHeckeTwoBridge_d
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (F G : FrickeDualMF N 2)
    (hF_ne hFd_ne U_dom hU_closure hFG_U C₀ hC₀_mer hC₀_ev) (τ : ℍ) :
    (ofWeightTwoHeckeTwoBridge hN2 base fr hT₀ F G hF_ne hFd_ne U_dom hU_closure hFG_U
      C₀ hC₀_mer hC₀_ev).d τ = F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2 := by rfl

@[simp] theorem ofWeightTwoHeckeTwoBridge_A
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (F G : FrickeDualMF N 2)
    (hF_ne hFd_ne U_dom hU_closure hFG_U C₀ hC₀_mer hC₀_ev) (τ : ℍ) :
    (ofWeightTwoHeckeTwoBridge hN2 base fr hT₀ F G hF_ne hFd_ne U_dom hU_closure hFG_U
      C₀ hC₀_mer hC₀_ev).A τ = G.form τ * F.form τ ^ 23 / etaSymFormN N hN2 τ ^ 4 := by rfl

def wt2Alpha {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) (U : FrickeDualMF N 10) (τ : ℍ) : ℂ :=
  U.form τ * F.form τ / etaSymFormN N hN2 τ

def wt2Beta {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (FT2 V : FrickeDualMF N 6) (τ : ℍ) : ℂ :=
  V.form τ * FT2.form τ / etaSymFormN N hN2 τ

private theorem wt2Alpha_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) (U : FrickeDualMF N 10) :
    IsGamma0Fn N ℚ (wt2Alpha hN2 F U) := by
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn U F (FrickeDualMF.etaSym N hN2) 1 1
    (by norm_num) (etaSymFormN_ne_zero N hN2)
  have heq : (fun τ : ℍ ↦ U.form τ * F.form τ ^ 1 / (FrickeDualMF.etaSym N hN2).form τ ^ 1) =
      wt2Alpha hN2 F U := funext fun τ ↦ by simp only [pow_one, FrickeDualMF.etaSym_form, wt2Alpha]
  rwa [heq] at h

private theorem wt2Beta_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (FT2 V : FrickeDualMF N 6) :
    IsGamma0Fn N ℚ (wt2Beta hN2 FT2 V) := by
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn V FT2 (FrickeDualMF.etaSym N hN2) 1 1
    (by norm_num) (etaSymFormN_ne_zero N hN2)
  have heq : (fun τ : ℍ ↦ V.form τ * FT2.form τ ^ 1 / (FrickeDualMF.etaSym N hN2).form τ ^ 1) =
      wt2Beta hN2 FT2 V := funext fun τ ↦ by simp only [pow_one, FrickeDualMF.etaSym_form, wt2Beta]
  rwa [heq] at h

def wt2UFun {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) (FT2 : FrickeDualMF N 6) (U : FrickeDualMF N 10)
    (V : FrickeDualMF N 6) : ℍ → ℂ :=
  (fun τ ↦ U.form τ ^ 12 / etaSymFormN N hN2 τ ^ 10) *
    (fun τ ↦ ∑ k ∈ Finset.range 12,
      (((23).choose k : ℕ) : ℂ) * wt2Alpha hN2 F U τ ^ (11 - k) * wt2Beta hN2 FT2 V τ ^ k)

def wt2VFun {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) (FT2 : FrickeDualMF N 6) (U : FrickeDualMF N 10)
    (V : FrickeDualMF N 6) : ℍ → ℂ :=
  (fun τ ↦ V.form τ ^ 12 / etaSymFormN N hN2 τ ^ 6) *
    (fun τ ↦ ∑ k ∈ Finset.range 12,
      (((23).choose (k + 12) : ℕ) : ℂ) * wt2Alpha hN2 F U τ ^ (11 - k) * wt2Beta hN2 FT2 V τ ^ k)

theorem wt2UFun_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) (FT2 : FrickeDualMF N 6) (U : FrickeDualMF N 10)
    (V : FrickeDualMF N 6) :
    IsGamma0Fn N ℚ (wt2UFun hN2 F FT2 U V) := by
  have hU := FrickeDualMF.pow_div_pow_isGamma0Fn U (FrickeDualMF.etaSym N hN2) 12 10
    (by norm_num) (etaSymFormN_ne_zero N hN2)
  have hP := isGamma0Fn_binom_sum (wt2Alpha_g0 hN2 F U) (wt2Beta_g0 hN2 FT2 V) 11
    (fun k ↦ (23).choose k)
  have hM := hU.mul hP
  have heq : ((fun τ : ℍ ↦ U.form τ ^ 12 / (FrickeDualMF.etaSym N hN2).form τ ^ 10) *
      (fun τ : ℍ ↦ ∑ k ∈ Finset.range (11 + 1),
        (((23).choose k : ℕ) : ℂ) * wt2Alpha hN2 F U τ ^ (11 - k) * wt2Beta hN2 FT2 V τ ^ k)) =
      wt2UFun hN2 F FT2 U V := by
    funext τ
    simp only [wt2UFun, Pi.mul_apply, FrickeDualMF.etaSym_form]
  rwa [heq] at hM

theorem wt2VFun_g0 {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (F : FrickeDualMF N 2) (FT2 : FrickeDualMF N 6) (U : FrickeDualMF N 10)
    (V : FrickeDualMF N 6) :
    IsGamma0Fn N ℚ (wt2VFun hN2 F FT2 U V) := by
  have hV := FrickeDualMF.pow_div_pow_isGamma0Fn V (FrickeDualMF.etaSym N hN2) 12 6
    (by norm_num) (etaSymFormN_ne_zero N hN2)
  have hP := isGamma0Fn_binom_sum (wt2Alpha_g0 hN2 F U) (wt2Beta_g0 hN2 FT2 V) 11
    (fun k ↦ (23).choose (k + 12))
  have hM := hV.mul hP
  have heq : ((fun τ : ℍ ↦ V.form τ ^ 12 / (FrickeDualMF.etaSym N hN2).form τ ^ 6) *
      (fun τ : ℍ ↦ ∑ k ∈ Finset.range (11 + 1),
        (((23).choose (k + 12) : ℕ) : ℂ) * wt2Alpha hN2 F U τ ^ (11 - k) * wt2Beta hN2 FT2 V τ ^ k)) =
      wt2VFun hN2 F FT2 U V := by
    funext τ
    simp only [wt2VFun, Pi.mul_apply, FrickeDualMF.etaSym_form]
  rwa [heq] at hM

private theorem wt2_hprod_d {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    (F : FrickeDualMF N 2) (FT2 : FrickeDualMF N 6)
    (hFT2 : ∀ τ : ℍ, FT2.form τ = heckeProdTwoFun F.form τ)
    (hd : ∀ τ : ℍ, D.d τ = F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2) (τ : ℍ) :
    (∏ A ∈ primitiveReps (2 : ℤ),
        D.d (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ)) =
      FT2.form τ ^ 12 / etaSymFormN N hN2 τ ^ 6 := by
  have hN_odd : Odd N := hp.out.odd_of_ne_two hN2
  have hnum : (∏ A ∈ primitiveReps (2 : ℤ),
      F.form (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ) ^ 12) = FT2.form τ ^ 12 := by
    rw [Finset.prod_pow, prod_primitiveReps_two, hFT2]
  have hden : (∏ A ∈ primitiveReps (2 : ℤ),
      etaSymFormN N hN2 (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ) ^ 2) =
      etaSymFormN N hN2 τ ^ 6 := by
    simp_rw [etaSymFormN_sq N hN2]
    rw [prod_primitiveReps_two_etaSymSq hN_odd τ, ← etaSymFormN_sq N hN2 τ, ← pow_mul]
  simp_rw [hd]
  rw [Finset.prod_div_distrib, hnum, hden]

theorem wt2_bezout_eq {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    (F : FrickeDualMF N 2) (FT2 : FrickeDualMF N 6)
    (hFT2 : ∀ τ : ℍ, FT2.form τ = heckeProdTwoFun F.form τ)
    (U : FrickeDualMF N 10) (V : FrickeDualMF N 6)
    (hd : ∀ τ : ℍ, D.d τ = F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2)
    (hbez : ∀ τ : ℍ, U.form τ * F.form τ + V.form τ * FT2.form τ = etaSymFormN N hN2 τ)
    (τ : ℍ) :
    wt2UFun hN2 F FT2 U V τ * D.d τ +
      wt2VFun hN2 F FT2 U V τ *
        (∏ A ∈ primitiveReps (2 : ℤ), D.d (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ)) =
      ((1 : ℤ) : ℂ) := by
  have hE := etaSymFormN_ne_zero N hN2 τ
  have hab : wt2Alpha hN2 F U τ + wt2Beta hN2 FT2 V τ = 1 := by
    rw [wt2Alpha, wt2Beta, ← add_div, hbez τ, div_self hE]
  have hsp := binom_split_pow (n := 12) (by norm_num) hab
  have hα12 : wt2Alpha hN2 F U τ ^ 12 =
      (U.form τ ^ 12 / etaSymFormN N hN2 τ ^ 10) * D.d τ := by
    rw [wt2Alpha, hd τ]; field_simp [hE]
  have hβ12 : wt2Beta hN2 FT2 V τ ^ 12 =
      (V.form τ ^ 12 / etaSymFormN N hN2 τ ^ 6) *
        (∏ A ∈ primitiveReps (2 : ℤ), D.d (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ)) := by
    rw [wt2Beta, wt2_hprod_d hN2 F FT2 hFT2 hd τ]; field_simp [hE]
  simp only [wt2UFun, wt2VFun, Pi.mul_apply, Int.cast_one]
  rw [← hsp, hα12, hβ12]
  ring

/-- **Universal Weight-2 Hecke `ℓ = 2` `HeckeBezout 2` constructor (`m = 1`)**: from ONE weight-12
Bézout identity `U · F + V · F_{T₂} = E₀` (`U ∈ M₁₀, V ∈ M₆`), produces `D.HeckeBezout 2` for any
`D` with `D.d τ = F.form τ ^ 12 / E₀ τ ^ 2`! -/
def ofWeightTwoHeckeTwoBezout
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W}
    (F : FrickeDualMF N 2) (FT2 : FrickeDualMF N 6)
    (hFT2 : ∀ τ : ℍ, FT2.form τ = heckeProdTwoFun F.form τ)
    (U : FrickeDualMF N 10) (V : FrickeDualMF N 6)
    (hd : ∀ τ : ℍ, D.d τ = F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2)
    (hbez : ∀ τ : ℍ, U.form τ * F.form τ + V.form τ * FT2.form τ = etaSymFormN N hN2 τ)
    (a₂ : ℤ)
    (hHecke2 : ∀ τ : ℍ,
      ∑ A ∈ primitiveReps (2 : ℤ),
          D.base.param (toGLReal (by norm_num : (2 : ℤ) ≠ 0) A • τ) =
        a₂ • D.base.param τ) :
    D.HeckeBezout 2 where
  hℓ := Nat.prime_two
  hℓN := fun h ↦ hN2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm
  a_ℓ := a₂
  hHecke := hHecke2
  u := wt2UFun hN2 F FT2 U V
  v := wt2VFun hN2 F FT2 U V
  m := 1
  hu := wt2UFun_g0 hN2 F FT2 U V
  hv := wt2VFun_g0 hN2 F FT2 U V
  hm := one_ne_zero
  bezout := wt2_bezout_eq hN2 F FT2 hFT2 U V hd hbez

end ChartConstructors

/-! ## 6. Exact CM base-point helpers (ZERO `η(τ₁)` evaluation!) -/

section CMBaseHelpers

/-- **Exact `E₄` ratio at a CM point `τ₁`** with `τ₁ = γ₁ • τ₀`, `N τ₁ = γ_N • τ₀`, and
`denom γ₁ τ₀ / denom γ_N τ₀ = π`: `E₄(τ₁) = π⁴ · E₄(N τ₁)`. -/
theorem E4_div_E4N_of_smul {N : ℕ} [NeZero N] {τ₀ τ₁ : ℍ} {γ₁ γ_N : SL(2, ℤ)}
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    {πC : ℂ} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀) :
    ModularForm.E₄ τ₁ = πC ^ 4 * ModularForm.E₄ (scaleGL N • τ₁) := by
  rw [hN, h1, E₄_smul, E₄_smul, hπ, mul_pow]
  ring

/-- **Exact `E₆` ratio at a CM point `τ₁`**: `E₆(τ₁) = π⁶ · E₆(N τ₁)`. -/
theorem E6_div_E6N_of_smul {N : ℕ} [NeZero N] {τ₀ τ₁ : ℍ} {γ₁ γ_N : SL(2, ℤ)}
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    {πC : ℂ} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀) :
    ModularForm.E₆ τ₁ = πC ^ 6 * ModularForm.E₆ (scaleGL N • τ₁) := by
  rw [hN, h1, E₆_smul, E₆_smul, hπ, mul_pow]
  ring

/-- **Exact `E₀(τ₁)² = Δ(τ₁) · Δ(N τ₁)` formula in terms of `E₄(τ₁)`, `j(τ₁)`, and `π`**:
`E₀(τ₁)² = E₄(τ₁)⁶ / (π¹² · j(τ₁)²)` — completely avoiding any `η(τ₁)` evaluation! -/
theorem etaSymFormN_sq_cm {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {τ₀ τ₁ : ℍ} {γ₁ γ_N : SL(2, ℤ)}
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    {πC : ℂ} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀) (hπ_ne : πC ≠ 0)
    (hj_ne : j τ₁ ≠ 0) :
    etaSymFormN N hN2 τ₁ ^ 2 = ModularForm.E₄ τ₁ ^ 6 / (πC ^ 12 * j τ₁ ^ 2) := by
  have hΔ_smul : ∀ (γ : SL(2, ℤ)) (w : ℍ),
      ModularForm.discriminant (γ • w) = denom γ w ^ 12 * ModularForm.discriminant w := by
    intro γ w
    have h := congrFun (CuspForm.discriminant.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩) w
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply] at h
    have hd := denom_ne_zero γ w
    have h' : ModularForm.discriminant (γ • w) * denom γ w ^ (-12 : ℤ) = ModularForm.discriminant w := h
    rw [← h', _root_.zpow_neg]
    field_simp [hd]
  have hΔ_rel : ModularForm.discriminant τ₁ = πC ^ 12 * ModularForm.discriminant (scaleGL N • τ₁) := by
    rw [hN, h1, hΔ_smul, hΔ_smul, hπ, mul_pow]; ring
  have hj : j τ₁ = ModularForm.E₄ τ₁ ^ 3 / ModularForm.discriminant τ₁ :=
    TauCeti.ModularForm.j_apply τ₁
  have hΔ1_ne : ModularForm.discriminant τ₁ ≠ 0 := deltaFormN_ne_zero N τ₁
  have hΔ1 : ModularForm.discriminant τ₁ = ModularForm.E₄ τ₁ ^ 3 / j τ₁ := by
    have hE4_ne : ModularForm.E₄ τ₁ ≠ 0 := by
      intro h0; apply hj_ne; rw [hj, h0, zero_pow (by norm_num), zero_div]
    rw [hj]; field_simp [hΔ1_ne, hE4_ne]
  rw [etaSymFormN_sq N hN2, deltaFormN_apply, deltaNFormN_apply]
  have hΔN : ModularForm.discriminant (scaleGL N • τ₁) = ModularForm.discriminant τ₁ / πC ^ 12 := by
    rw [hΔ_rel]; field_simp [pow_ne_zero 12 hπ_ne]
  rw [hΔN, hΔ1]
  field_simp [pow_ne_zero 12 hπ_ne, hj_ne]

/-- **Exact `d(τ₁)` for weight-4 Fricke charts (`d = F⁶ / E₀²`)**:
if `F(τ₁) = f₀ · E₄(τ₁)`, then `d(τ₁) = f₀⁶ · j(τ₁)² · π¹²`! -/
theorem d_weightFour_cm {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {τ₀ τ₁ : ℍ} {γ₁ γ_N : SL(2, ℤ)}
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    {πC f₀ : ℂ} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀) (hπ_ne : πC ≠ 0)
    (hj_ne : j τ₁ ≠ 0) (hE4_ne : ModularForm.E₄ τ₁ ≠ 0)
    {F : ℍ → ℂ} (hF : F τ₁ = f₀ * ModularForm.E₄ τ₁) :
    F τ₁ ^ 6 / etaSymFormN N hN2 τ₁ ^ 2 = f₀ ^ 6 * j τ₁ ^ 2 * πC ^ 12 := by
  rw [etaSymFormN_sq_cm hN2 h1 hN hπ hπ_ne hj_ne, hF, mul_pow]
  field_simp [pow_ne_zero 6 hE4_ne, pow_ne_zero 12 hπ_ne, hj_ne]

/-- **`E₆(τ)² / E₄(τ)³ = (j(τ) − 1728) / j(τ)`** whenever `E₄(τ) ≠ 0`. -/
theorem E6_sq_div_E4_cube (τ : ℍ) (hE4 : ModularForm.E₄ τ ≠ 0) :
    ModularForm.E₆ τ ^ 2 / ModularForm.E₄ τ ^ 3 = (j τ - 1728) / j τ := by
  have hrel : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 = 1728 * ModularForm.discriminant τ := by
    have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
    linear_combination -1728 * h
  have hj_eq : j τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ :=
    TauCeti.ModularForm.j_apply τ
  have hΔ : ModularForm.discriminant τ ≠ 0 := deltaFormN_ne_zero 1 τ
  rw [hj_eq]
  field_simp [pow_ne_zero 3 hE4, hΔ]
  linear_combination -hrel

/-- **Exact `d(τ₁)` for weight-2 Hecke charts (`d = F¹² / E₀²`)**:
if `F(τ₁) · E₄(τ₁) = f₀ · E₆(τ₁)`, then `d(τ₁) = f₀¹² · (j(τ₁) − 1728)⁶ / j(τ₁)⁴ · π¹²`! -/
theorem d_weightTwo_cm {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {τ₀ τ₁ : ℍ} {γ₁ γ_N : SL(2, ℤ)}
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    {πC f₀ : ℂ} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀) (hπ_ne : πC ≠ 0)
    (hj_ne : j τ₁ ≠ 0) (hE4_ne : ModularForm.E₄ τ₁ ≠ 0)
    {F : ℍ → ℂ} (hF : F τ₁ * ModularForm.E₄ τ₁ = f₀ * ModularForm.E₆ τ₁) :
    F τ₁ ^ 12 / etaSymFormN N hN2 τ₁ ^ 2 = f₀ ^ 12 * (j τ₁ - 1728) ^ 6 / j τ₁ ^ 4 * πC ^ 12 := by
  have hF1 : F τ₁ = f₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁ :=
    eq_div_of_mul_eq hE4_ne hF
  have h6 : ModularForm.E₆ τ₁ ^ 2 = ((j τ₁ - 1728) / j τ₁) * ModularForm.E₄ τ₁ ^ 3 := by
    have h := E6_sq_div_E4_cube τ₁ hE4_ne
    have h43 : ModularForm.E₄ τ₁ ^ 3 ≠ 0 := pow_ne_zero 3 hE4_ne
    exact (div_eq_iff h43).mp h
  have hF12 : F τ₁ ^ 12 = f₀ ^ 12 * ((j τ₁ - 1728) / j τ₁) ^ 6 * ModularForm.E₄ τ₁ ^ 6 := by
    have hE6_12 : ModularForm.E₆ τ₁ ^ 12 = (ModularForm.E₆ τ₁ ^ 2) ^ 6 := by ring
    rw [hF1, div_pow, mul_pow, hE6_12, h6, mul_pow]
    field_simp [hE4_ne]
  rw [etaSymFormN_sq_cm hN2 h1 hN hπ hπ_ne hj_ne, hF12, div_pow]
  field_simp [pow_ne_zero 6 hE4_ne, pow_ne_zero 12 hπ_ne, hj_ne]

end CMBaseHelpers

end TauTrack.HeegnerDenom.WeightTwelve

