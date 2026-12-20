/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDLadder.GenusOneHonda
public import TauTrack.HeegnerBridge.SystemConj
public import TauTrack.HeegnerBridge.Congruence.AwayInt
public import TauTrack.Szpiro.CurveLift
public import TauTrack.Szpiro.RealPeriodLattice

/-!
# Fricke transformation, Eichler integral, and Laurent-series helpers for genus-one theta curves

This module establishes the Fricke transformation laws for `EvenQuatGram` theta series and
`GenusOne` modular forms under an integral Gram isometry `Pᵀ * c.G * P = c.A`, together with the
Eichler integral `eich D`, the complex uniformization `expCurve (WZ⁄ℚ)`, and `AwayInt 2`
Laurent-series quotient helpers used by `GenusOneBridge`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Filter Topology Set Matrix PowerSeries ModularForm WeierstrassCurve
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup
open TauCeti TauCeti.ModularForm TauCeti.IntegralLattice FixedDetMatrices
open TauTrack.Siegel TauTrack.BSDLadder TauTrack.BSDLadder.GenusOne
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence
open TauTrack.Szpiro
open scoped MatrixGroups Manifold PeriodPair LaurentSeries

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.HeegnerBridge.Instances

/-- Coercion of `ofComplex z : ℍ` back to `ℂ` when `0 < z.im`. -/
theorem coe_ofComplex_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos hz]

/-- Eventually `R < τ.im` along `atImInfty`. -/
theorem eventually_im_gt (R : ℝ) : ∀ᶠ τ : ℍ in atImInfty, R < τ.im :=
  Filter.eventually_comap.mpr <| (Filter.eventually_gt_atTop R).mono fun _ h _ hx ↦ hx ▸ h

/-! ## Section 1: Fricke transformation of `EvenQuatGram` theta series -/

section FrickeIsometry

variable {N : ℕ} [NeZero N]

/-- If `c : EvenQuatGram N` admits an integral unimodular matrix `P` (`P * Q = 1`, `Q * P = 1`)
satisfying `Pᵀ * c.G * P = c.A`, then `c.dualTheta (scaleGL N • τ) = c.thetaForm τ`. -/
theorem dualTheta_scaleGL_of_isometry (c : EvenQuatGram N)
    {P Q : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hiso : Pᵀ * c.G * P = c.A) (τ : ℍ) :
    c.dualTheta (scaleGL N • τ) = c.thetaForm τ := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hA_mul_G : c.A * c.G = Matrix.diagonal fun _ ↦ (N : ℤ) := by
    have h1 : c.G.map (Int.cast : ℤ → ℚ) * ((N : ℚ)⁻¹ • c.A.map (Int.cast : ℤ → ℚ)) = 1 := by
      have hm := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) c.mul
      simp only [Matrix.map_mul_intCast] at hm
      rw [Matrix.mul_smul, hm]
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      split_ifs <;> simp [hN0]
    have h2 : ((N : ℚ)⁻¹ • c.A.map (Int.cast : ℤ → ℚ)) * c.G.map (Int.cast : ℤ → ℚ) = 1 :=
      mul_eq_one_comm.mp h1
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ (N : ℚ) * M i j) h2
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij
    rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul] at hij
    have h3 : (c.A.map (Int.cast : ℤ → ℚ) * c.G.map (Int.cast : ℤ → ℚ)) i j =
        (((c.A * c.G) i j : ℤ) : ℚ) := by
      rw [← Matrix.map_mul_intCast]; rfl
    rw [h3] at hij
    rw [Matrix.diagonal_apply]
    split_ifs at hij ⊢
    · exact_mod_cast hij.trans (mul_one _)
    · exact_mod_cast hij.trans (mul_zero _)
  -- Map `v : Fin 4 → ℤ` to `w(v) = (1/N) * c.A * v` in `c.lattice.dualCarrier`.
  let toDualVec : (Fin 4 → ℤ) → (Fin 4 → ℚ) :=
    fun v i ↦ (∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (v j : ℚ)) / (N : ℚ)
  have hG_toDualVec : ∀ (v : Fin 4 → ℤ) (k : Fin 4),
      ∑ i : Fin 4, ((c.G k i : ℤ) : ℚ) * toDualVec v i = (v k : ℚ) := by
    intro v k
    simp only [toDualVec, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin 4,
        ∑ i : Fin 4, ((c.G k i : ℤ) : ℚ) * (((c.A i j : ℤ) : ℚ) * (v j : ℚ)) =
          (if k = j then (N : ℚ) else 0) * (v j : ℚ) := fun j ↦ by
      rw [← c.row_mul k j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [hinner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact mul_div_cancel_left₀ _ hN0
  have htoDualVec_mem : ∀ v : Fin 4 → ℤ, toDualVec v ∈ c.lattice.dualCarrier := by
    intro v
    rw [IntegralLattice.dualCarrier, LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    rw [Submodule.mem_one]
    let u := c.coordEquiv.symm ⟨y, hy⟩
    have hy_eq : y = fun k ↦ (u k : ℚ) := by
      have h1 : (c.coordEquiv u : Fin 4 → ℚ) = y :=
        congrArg Subtype.val (c.coordEquiv.apply_symm_apply ⟨y, hy⟩)
      rw [← h1, c.coe_coordEquiv]
    refine ⟨∑ k : Fin 4, u k * v k, ?_⟩
    rw [c.lattice.isSymm.eq, c.form_lattice, hy_eq]
    simp only [eq_intCast]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hG_toDualVec v k]
  have hfromDual : ∀ y : c.lattice.dualCarrier,
      ∃ v : Fin 4 → ℤ, toDualVec v = (y : Fin 4 → ℚ) := by
    intro y
    have hmem : ∀ w ∈ c.lattice.carrier, c.lattice.form (y : Fin 4 → ℚ) w ∈ (1 : Submodule ℤ ℚ) := by
      have hy' := y.property
      rwa [LinearMap.BilinForm.mem_dualSubmodule] at hy'
    have hex : ∀ k : Fin 4, ∃ m : ℤ,
        ∑ i : Fin 4, ((c.G k i : ℤ) : ℚ) * (y : Fin 4 → ℚ) i = (m : ℚ) := by
      intro k
      let ek : c.lattice := c.coordEquiv (Pi.single k 1)
      obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hmem ek ek.property)
      refine ⟨m, ?_⟩
      rw [c.lattice.isSymm.eq, c.form_lattice, c.coe_coordEquiv] at hm
      simp only [eq_intCast] at hm
      have hsing : ∀ r : Fin 4, (((Pi.single k (1 : ℤ) : Fin 4 → ℤ) r : ℤ) : ℚ) =
          if r = k then 1 else 0 := by
        intro r
        by_cases hr : r = k <;> simp [hr]
      simp only [hsing, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hm
      exact hm.symm
    choose v hv using hex
    refine ⟨v, funext fun i ↦ ?_⟩
    simp only [toDualVec]
    have hsum : ∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (v j : ℚ) = (N : ℚ) * (y : Fin 4 → ℚ) i := by
      simp_rw [← hv, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hAG : ∀ l : Fin 4,
          ∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (((c.G j l : ℤ) : ℚ) * (y : Fin 4 → ℚ) l) =
            (if i = l then (N : ℚ) else 0) * (y : Fin 4 → ℚ) l := fun l ↦ by
        have hentry := congrFun (congrFun hA_mul_G i) l
        rw [Matrix.mul_apply, Matrix.diagonal_apply] at hentry
        have hq : ∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * ((c.G j l : ℤ) : ℚ) =
            if i = l then (N : ℚ) else 0 := by
          have := congrArg (Int.cast : ℤ → ℚ) hentry
          push_cast at this
          split_ifs at this ⊢ <;> simpa using this
        rw [← hq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp only [hAG, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum, mul_div_cancel_left₀ _ hN0]
  have htoDualVec_inj : Function.Injective toDualVec := by
    intro v₁ v₂ h
    funext k
    have h1 := hG_toDualVec v₁ k
    have h2 := hG_toDualVec v₂ k
    rw [h] at h1
    exact_mod_cast h1.symm.trans h2
  let eDual : (Fin 4 → ℤ) ≃ c.lattice.dualCarrier :=
    Equiv.ofBijective (fun v ↦ ⟨toDualVec v, htoDualVec_mem v⟩)
      ⟨fun v₁ v₂ h ↦ htoDualVec_inj (congrArg Subtype.val h),
       fun y ↦ let ⟨v, hv⟩ := hfromDual y; ⟨v, Subtype.ext hv⟩⟩
  let eP : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) :=
    { toFun := fun v ↦ Q.mulVec v
      invFun := fun v ↦ P.mulVec v
      left_inv := fun v ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      right_inv := fun v ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec] }
  let eReal : c.lattice.realModel c.isPosDef_lattice ≃
      ZLattice.dual (c.lattice.realModel c.isPosDef_lattice) :=
    (c.lattice.realModelCarrierEquiv c.isPosDef_lattice).symm.toEquiv.trans
      (c.coordEquiv.symm.toEquiv.trans
        (eP.trans
          (eDual.trans (c.lattice.realModelDualEquiv c.isPosDef_lattice).toEquiv)))
  -- Norm identity: `‖eReal x‖² = ‖x‖² / N`.
  have hnorm : ∀ x : c.lattice.realModel c.isPosDef_lattice,
      ‖(eReal x : c.lattice.RealModelSpace c.isPosDef_lattice)‖ ^ 2 =
        ‖(x : c.lattice.RealModelSpace c.isPosDef_lattice)‖ ^ 2 / (N : ℝ) := by
    intro x
    set u : Fin 4 → ℤ :=
      c.coordEquiv.symm ((c.lattice.realModelCarrierEquiv c.isPosDef_lattice).symm x)
    set v : Fin 4 → ℤ := Q.mulVec u
    have hu_eq : P.mulVec v = u := by
      simp only [v, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    have hx_coe : (x : c.lattice.RealModelSpace c.isPosDef_lattice) =
        c.lattice.realModelMap c.isPosDef_lattice (c.coordEquiv u : Fin 4 → ℚ) := by
      have h1 := (c.lattice.realModelCarrierEquiv c.isPosDef_lattice).apply_symm_apply x
      have h2 : c.coordEquiv u = (c.lattice.realModelCarrierEquiv c.isPosDef_lattice).symm x :=
        c.coordEquiv.apply_symm_apply _
      rw [h2, ← IntegralLattice.coe_realModelCarrierEquiv, h1]
    have hey_coe : (eReal x : c.lattice.RealModelSpace c.isPosDef_lattice) =
        c.lattice.realModelMap c.isPosDef_lattice (toDualVec v) := by
      have he : eReal x = c.lattice.realModelDualEquiv c.isPosDef_lattice (eDual (eP u)) := rfl
      rw [he, IntegralLattice.coe_realModelDualEquiv]
      rfl
    rw [hx_coe, hey_coe, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      IntegralLattice.inner_realModelMap, IntegralLattice.inner_realModelMap]
    suffices hq : c.lattice.form (toDualVec v) (toDualVec v) =
        c.lattice.form (c.coordEquiv u : Fin 4 → ℚ) (c.coordEquiv u : Fin 4 → ℚ) / (N : ℚ) by
      rw [hq]; push_cast; rfl
    have hL : c.lattice.form (toDualVec v) (toDualVec v) =
        (∑ i : Fin 4, ∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (v i : ℚ) * (v j : ℚ)) / (N : ℚ) := by
      rw [c.form_lattice]
      simp_rw [hG_toDualVec v, toDualVec, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hR : c.lattice.form (c.coordEquiv u : Fin 4 → ℚ) (c.coordEquiv u : Fin 4 → ℚ) =
        ∑ i : Fin 4, ∑ j : Fin 4, ((c.A i j : ℤ) : ℚ) * (v i : ℚ) * (v j : ℚ) := by
      rw [c.coe_coordEquiv, c.form_lattice]
      have hZ : (∑ k : Fin 4, u k * ∑ l : Fin 4, c.G k l * u l) =
          ∑ i : Fin 4, ∑ j : Fin 4, c.A i j * v i * v j := by
        have h1 : ∀ k, u k = ∑ i : Fin 4, P k i * v i := fun k ↦ by
          rw [← hu_eq]; rfl
        have hA_eq : ∀ i j, c.A i j = ∑ k : Fin 4, ∑ l : Fin 4, P k i * c.G k l * P l j := by
          intro i j
          have := congrFun (congrFun hiso i) j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at this
          rw [← this, Finset.sum_comm]
        calc ∑ k : Fin 4, u k * ∑ l : Fin 4, c.G k l * u l
            = ∑ k : Fin 4, ∑ l : Fin 4, (∑ i : Fin 4, P k i * v i) *
                (c.G k l * ∑ j : Fin 4, P l j * v j) := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun l _ ↦ ?_
                  rw [h1 k, h1 l]
          _ = ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
                (P k i * c.G k l * P l j) * v i * v j := by
                  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  ring
          _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, ∑ j : Fin 4,
                (P k i * c.G k l * P l j) * v i * v j := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.sum_comm]
          _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
                (P k i * c.G k l * P l j) * v i * v j := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.sum_comm]
          _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
                (P k i * c.G k l * P l j) * v i * v j := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.sum_comm]
          _ = ∑ i : Fin 4, ∑ j : Fin 4, c.A i j * v i * v j := by
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [hA_eq i j, Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.sum_mul, Finset.sum_mul]
      have hQ := congrArg (Int.cast : ℤ → ℚ) hZ
      push_cast at hQ
      exact hQ
    rw [hL, hR]
  rw [EvenQuatGram.dualTheta, ZLattice.thetaSeries_apply, c.coe_thetaForm, ZLattice.thetaSeries_apply,
    ← eReal.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  rw [hnorm x, coe_scaleGL_smul]
  congr 1
  push_cast
  field_simp [hNC]

/-- **Fricke transformation of `c.thetaForm`** from an integral Gram isometry `Pᵀ G P = A`:
`θ_c(w_N τ) = -N τ² θ_c(τ)`. -/
theorem thetaForm_fricke_of_isometry (c : EvenQuatGram N)
    {P Q : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hiso : Pᵀ * c.G * P = c.A) (τ : ℍ) :
    c.thetaForm (fricke N τ) = -((N : ℂ) * (τ : ℂ) ^ 2) * c.thetaForm τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hw : fricke N τ = ModularGroup.S • (scaleGL N • τ) := by
    apply UpperHalfPlane.ext
    rw [coe_fricke, UpperHalfPlane.modular_S_smul]
    change -1 / ((N : ℂ) * (τ : ℂ)) = (-((scaleGL N • τ : ℍ) : ℂ))⁻¹
    rw [coe_scaleGL_smul]
    ring
  rw [hw, c.thetaForm_S_smul, dualTheta_scaleGL_of_isometry c hPQ hQP hiso τ, coe_scaleGL_smul]
  field_simp [hN0]

end FrickeIsometry

/-! ## Section 2: Fricke transformation of `HalfDiffData` and `GenusOne` forms -/

section HalfDiffFricke

variable {N : ℕ} [NeZero N] (D : HalfDiffData N) (P : Params)

/-- `gFrickeZ = gZ - 2δ wZ`, the numerator of `x ∘ w_N = gFricke / f`. -/
def gFrickeZ : ℤ⟦X⟧ := gZ D.a D.b P - PowerSeries.C (2 * P.δ) * wZ D.a D.b

/-- `hFrickeZ = fZ · ϑ(gFrickeZ) - gFrickeZ · ϑ(fZ)`. -/
def hFrickeZ : ℤ⟦X⟧ :=
  fZ D.a D.b * Szpiro.Cartier.theta (gFrickeZ D P) -
    gFrickeZ D P * Szpiro.Cartier.theta (fZ D.a D.b)

/-- `gFrickeMF = gMF - 2δ wMF` in `M₆(Γ₀(N))`. -/
def gFrickeMF : ModularForm (Γ0 N) 6 :=
  gMF D.a D.b P - (2 * P.δ : ℂ) • wMF D.a D.b

/-- `hFrickeMF = bracket 14 fMF gFrickeMF` in `M₁₄(Γ₀(N))`. -/
def hFrickeMF : ModularForm (Γ0 N) 14 :=
  bracket 14 (by norm_num) (fMF D.a D.b) (gFrickeMF D P)

theorem map_gFrickeZ :
    PowerSeries.map (Int.castRingHom ℂ) (gFrickeZ D P) = qExpansion 1 (gFrickeMF D P) := by
  rw [gFrickeZ, gFrickeMF, map_sub, map_mul, PowerSeries.map_C, qExpansion_subN, qExpansion_smulN,
    map_gZ, map_wZ]
  simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat]

theorem map_hFrickeZ :
    PowerSeries.map (Int.castRingHom ℂ) (hFrickeZ D P) = qExpansion 1 (hFrickeMF D P) :=
  map_bracket 14 (by norm_num) (map_fZ D.a D.b) (map_gFrickeZ D P)

theorem cusp_fricke (τ : ℍ) :
    D.cusp (fricke N τ) = -((N : ℂ) * (τ : ℂ) ^ 2) * D.cusp τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h := congrFun D.slash_fricke_cusp τ
  rw [Pi.neg_apply, ModularForm.slash_apply] at h
  have hdet : ((frickeGL ℝ N).det : ℝ) = (N : ℝ) := val_det_frickeGL
  have hdet_pos : 0 < ((frickeGL ℝ N).det : ℝ) := by
    rw [hdet]; exact_mod_cast NeZero.pos N
  have hσ : UpperHalfPlane.σ (frickeGL ℝ N) = ContinuousAlgEquiv.refl ℝ ℂ := by
    change (if 0 < ((frickeGL ℝ N).det : ℝ) then _ else _) = _
    exact ite_eq_left_iff.mpr fun h ↦ absurd hdet_pos h
  have hden : denom (frickeGL ℝ N) τ = (N : ℂ) * (τ : ℂ) := by
    simp [UpperHalfPlane.denom, coe_frickeGL]
  have hact : frickeGL ℝ N • τ = fricke N τ := rfl
  rw [hσ, ContinuousAlgEquiv.refl_apply, hact, hdet, hden,
    abs_of_pos (Nat.cast_pos.mpr (NeZero.pos N)),
    Complex.ofReal_natCast, _root_.zpow_neg, zpow_ofNat,
    show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] at h
  calc D.cusp (fricke N τ)
      = (D.cusp (fricke N τ) * (N : ℂ) * (((N : ℂ) * (τ : ℂ)) ^ 2)⁻¹) *
          ((N : ℂ) * (τ : ℂ) ^ 2) := by
          field_simp [hN0, hτ0]
    _ = -D.cusp τ * ((N : ℂ) * (τ : ℂ) ^ 2) := by rw [h]
    _ = -((N : ℂ) * (τ : ℂ) ^ 2) * D.cusp τ := by ring

theorem phiMF_eq_two_mul_cusp (τ : ℍ) : phiMF D.a D.b τ = 2 * D.cusp τ := by
  change D.a.thetaForm τ - D.b.thetaForm τ = 2 * ((1 / 2 : ℂ) * (D.a.thetaForm τ - D.b.thetaForm τ))
  ring

theorem phiMF_fricke (τ : ℍ) :
    phiMF D.a D.b (fricke N τ) = -((N : ℂ) * (τ : ℂ) ^ 2) * phiMF D.a D.b τ := by
  rw [phiMF_eq_two_mul_cusp, phiMF_eq_two_mul_cusp, cusp_fricke]
  ring

theorem thetaA_fricke_of_b {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ}
    (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1) (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (τ : ℍ) :
    D.a.thetaForm (fricke N τ) = -((N : ℂ) * (τ : ℂ) ^ 2) * D.a.thetaForm τ := by
  have hb := thetaForm_fricke_of_isometry D.b hPQ hQP hiso τ
  have hφ := phiMF_fricke D τ
  have ha : ∀ w : ℍ, D.a.thetaForm w = phiMF D.a D.b w + D.b.thetaForm w := fun w ↦ by
    change D.a.thetaForm w = (D.a.thetaForm w - D.b.thetaForm w) + D.b.thetaForm w
    ring
  rw [ha, ha, hφ, hb]
  ring

theorem deriv_comp_ofComplex_eq (F : ℍ → ℂ) (τ : ℍ) :
    deriv (F ∘ ofComplex) (τ : ℂ) = 2 * Real.pi * Complex.I * 𝒟 F τ := by
  simp only [Derivative.normalizedDerivOfComplex]
  field_simp

private lemma hasDerivAt_neg_one_div_mul (N : ℕ) [NeZero N] {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ -1 / ((N : ℂ) * s)) (1 / ((N : ℂ) * z ^ 2)) z := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : HasDerivAt (fun s : ℂ ↦ (N : ℂ) * s) (N : ℂ) z :=
    ((hasDerivAt_id z).const_mul (N : ℂ)).congr_deriv (mul_one _)
  refine ((hasDerivAt_const z (-1 : ℂ)).div hmul (mul_ne_zero hN0 hz)).congr_deriv ?_
  field_simp [hN0, hz]
  ring

theorem D_fricke_of_weight_two {F : ℍ → ℂ} (hF : MDiff F)
    (hfr : ∀ τ : ℍ, F (fricke N τ) = -((N : ℂ) * (τ : ℂ) ^ 2) * F τ) (τ : ℍ) :
    𝒟 F (fricke N τ) =
      -((N : ℂ) ^ 2 * (τ : ℂ) ^ 3) * (2 * (2 * Real.pi * Complex.I)⁻¹ * F τ + (τ : ℂ) * 𝒟 F τ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hFo : DifferentiableOn ℂ (F ∘ ofComplex) U := UpperHalfPlane.mdifferentiable_iff.mp hF
  have hFr_eq : ∀ z ∈ U, (F ∘ ofComplex) (-1 / ((N : ℂ) * z)) =
      -((N : ℂ) * z ^ 2) * (F ∘ ofComplex) z := by
    intro z hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have h2 : ((fricke N (ofComplex z) : ℍ) : ℂ) = -1 / ((N : ℂ) * z) := by
      rw [coe_fricke, h1]
    have h3 : (F ∘ ofComplex) (-1 / ((N : ℂ) * z)) = F (fricke N (ofComplex z)) := by
      simp only [Function.comp_apply, ← h2, ofComplex_apply]
    rw [h3, hfr (ofComplex z), h1]
    rfl
  have hinv := hasDerivAt_neg_one_div_mul N hτ0
  have hw_coe : ((fricke N τ : ℍ) : ℂ) = -1 / ((N : ℂ) * (τ : ℂ)) := coe_fricke N τ
  have hw_im : 0 < (-1 / ((N : ℂ) * (τ : ℂ))).im := by
    rw [← hw_coe]; exact (fricke N τ).im_pos
  have hFw : HasDerivAt (F ∘ ofComplex) (2 * Real.pi * Complex.I * 𝒟 F (fricke N τ))
      (-1 / ((N : ℂ) * (τ : ℂ))) := by
    have hd := (hFo.differentiableAt (hUo.mem_nhds hw_im)).hasDerivAt
    have he := deriv_comp_ofComplex_eq F (fricke N τ)
    rw [hw_coe] at he
    rwa [he] at hd
  have hFτ : HasDerivAt (F ∘ ofComplex) (2 * Real.pi * Complex.I * 𝒟 F τ) (τ : ℂ) := by
    have hd := (hFo.differentiableAt (hUo.mem_nhds τ.im_pos)).hasDerivAt
    rwa [deriv_comp_ofComplex_eq F τ] at hd
  have hLHS := HasDerivAt.comp (h₂ := F ∘ ofComplex) (h := fun s : ℂ ↦ -1 / ((N : ℂ) * s))
    (τ : ℂ) hFw hinv
  have hRHS : HasDerivAt (fun s : ℂ ↦ -((N : ℂ) * s ^ 2) * (F ∘ ofComplex) s)
      (-(2 * (N : ℂ) * (τ : ℂ)) * F τ +
        -((N : ℂ) * (τ : ℂ) ^ 2) * (2 * Real.pi * Complex.I * 𝒟 F τ)) (τ : ℂ) := by
    have hpoly : HasDerivAt (fun s : ℂ ↦ -((N : ℂ) * s ^ 2)) (-(2 * (N : ℂ) * (τ : ℂ))) (τ : ℂ) := by
      have hp := ((hasDerivAt_pow 2 (τ : ℂ)).const_mul (N : ℂ)).neg
      refine hp.congr_deriv ?_
      ring
    refine (hpoly.fun_mul hFτ).congr_deriv ?_
    simp only [Function.comp_apply, ofComplex_apply]
  have hev : (fun s : ℂ ↦ (F ∘ ofComplex) (-1 / ((N : ℂ) * s))) =ᶠ[𝓝 (τ : ℂ)]
      fun s : ℂ ↦ -((N : ℂ) * s ^ 2) * (F ∘ ofComplex) s :=
    Filter.eventually_of_mem (hUo.mem_nhds τ.im_pos) hFr_eq
  have heq := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
  have hmul : (2 * Real.pi * Complex.I : ℂ) * (𝒟 F (fricke N τ)) =
      -((N : ℂ) ^ 2 * (τ : ℂ) ^ 3) * (2 * F τ + (τ : ℂ) * (2 * Real.pi * Complex.I * 𝒟 F τ)) := by
    have h1 := congrArg (fun z : ℂ ↦ z * ((N : ℂ) * (τ : ℂ) ^ 2)) heq
    rw [mul_assoc, one_div_mul_cancel (mul_ne_zero hN0 (pow_ne_zero 2 hτ0)), mul_one] at h1
    linear_combination h1
  apply mul_left_cancel₀ h2pi
  rw [hmul]
  have hinv2pi : (2 * Real.pi * Complex.I : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ h2pi
  symm
  calc (2 * Real.pi * Complex.I : ℂ) * (-((N : ℂ) ^ 2 * (τ : ℂ) ^ 3) *
        (2 * (2 * Real.pi * Complex.I)⁻¹ * F τ + (τ : ℂ) * 𝒟 F τ))
      = -((N : ℂ) ^ 2 * (τ : ℂ) ^ 3) *
          (2 * ((2 * Real.pi * Complex.I : ℂ) * (2 * Real.pi * Complex.I)⁻¹) * F τ +
            (τ : ℂ) * ((2 * Real.pi * Complex.I) * 𝒟 F τ)) := by ring
    _ = -((N : ℂ) ^ 2 * (τ : ℂ) ^ 3) *
          (2 * F τ + (τ : ℂ) * (2 * Real.pi * Complex.I * 𝒟 F τ)) := by rw [hinv2pi, mul_one]

theorem wMF_fricke_of_b {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ}
    (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1) (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (τ : ℍ) :
    wMF D.a D.b (fricke N τ) = ((N : ℂ) ^ 3 * (τ : ℂ) ^ 6) * wMF D.a D.b τ := by
  have ha := thetaA_fricke_of_b D hPQ hQP hiso
  have hb := thetaForm_fricke_of_isometry D.b hPQ hQP hiso
  have hDa := D_fricke_of_weight_two (F := ⇑D.a.thetaForm) D.a.thetaForm.holo' ha τ
  have hDb := D_fricke_of_weight_two (F := ⇑D.b.thetaForm) D.b.thetaForm.holo' hb τ
  have hw : ∀ w : ℍ, wMF D.a D.b w =
      D.a.thetaForm w * 𝒟 (⇑D.b.thetaForm) w - D.b.thetaForm w * 𝒟 (⇑D.a.thetaForm) w := fun w ↦
    congrFun (coe_bracket 6 (by norm_num) D.a.thetaForm D.b.thetaForm) w
  rw [hw, hw, ha τ, hb τ, hDa, hDb]
  ring

theorem fMF_fricke (τ : ℍ) :
    fMF D.a D.b (fricke N τ) = -((N : ℂ) ^ 3 * (τ : ℂ) ^ 6) * fMF D.a D.b τ := by
  have hf : ∀ w : ℍ, fMF D.a D.b w = phiMF D.a D.b w * (phiMF D.a D.b w * phiMF D.a D.b w) :=
    fun _ ↦ rfl
  rw [hf, hf, phiMF_fricke D]
  ring

theorem gMF_fricke_of_b {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ}
    (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1) (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (τ : ℍ) :
    gMF D.a D.b P (fricke N τ) = -((N : ℂ) ^ 3 * (τ : ℂ) ^ 6) * gFrickeMF D P τ := by
  have ha := thetaA_fricke_of_b D hPQ hQP hiso τ
  have hφ := phiMF_fricke D τ
  have hf := fMF_fricke D τ
  have hw := wMF_fricke_of_b D hPQ hQP hiso τ
  have ht1 : ∀ w : ℍ, t1MF D.a D.b w = D.a.thetaForm w * (phiMF D.a D.b w * phiMF D.a D.b w) :=
    fun _ ↦ rfl
  have ht2 : ∀ w : ℍ, t2MF D.a D.b w = (D.a.thetaForm w * D.a.thetaForm w) * phiMF D.a D.b w :=
    fun _ ↦ rfl
  have hg : ∀ w : ℍ, gMF D.a D.b P w =
      (P.α : ℂ) * fMF D.a D.b w + (P.β : ℂ) * t1MF D.a D.b w +
        (P.γ : ℂ) * t2MF D.a D.b w + (P.δ : ℂ) * wMF D.a D.b w := fun _ ↦ rfl
  have hgFr : gFrickeMF D P τ = gMF D.a D.b P τ - (2 * P.δ : ℂ) * wMF D.a D.b τ := rfl
  rw [hg, hgFr, hg, ht1, ht1, ht2, ht2, ha, hφ, hf, hw]
  ring

end HalfDiffFricke

/-! ## Section 3: Eichler integral, complex uniformization, and Laurent-series helpers -/

section EichlerPeriodAndLaurent

variable {N : ℕ} [NeZero N]

/-- The rational elliptic curve `W = WZ⁄ℚ`. -/
abbrev curveQ (WZ : WeierstrassCurve ℤ) : WeierstrassCurve ℚ := WZ.baseChange ℚ

/-- The Eichler integral `𝓔(τ) = 2πi ∫_{i∞}^τ f(z) dz` of `D.cusp`. -/
def eich (D : HalfDiffData N) : ℍ → ℂ := eichlerIntegral 1 1 D.cusp

theorem mdiff_eich (D : HalfDiffData N) : MDiff (eich D) :=
  mdifferentiable_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex D.cusp (one_mem_strictPeriods_Gamma0_map N))
    (ModularFormClass.holo D.cusp) (ModularFormClass.bdd_at_infty D.cusp) 1

theorem D_eich (D : HalfDiffData N) (τ : ℍ) : 𝒟 (eich D) τ = D.cusp τ := by
  have h := congrFun (TauCeti.CuspFormClass.iterate_normalizedDerivOfComplex_eichlerIntegral
    D.cusp one_pos (one_mem_strictPeriods_Gamma0_map N) 0) τ
  unfold eich
  simpa only [zero_add, Function.iterate_one] using h

theorem tendsto_eich (D : HalfDiffData N) : Tendsto (eich D) atImInfty (𝓝 0) :=
  isZeroAtImInfty_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex D.cusp (one_mem_strictPeriods_Gamma0_map N))
    (ModularFormClass.holo D.cusp) (ModularFormClass.bdd_at_infty D.cusp) 0

/-- `eich D (fricke N τ) + eich D τ` is constant on `ℍ` (from `D.cusp ∣₂ W_N = -D.cusp`). -/
theorem exists_eich_fricke_add_eq (D : HalfDiffData N) :
    ∃ κ₀ : ℂ, ∀ τ : ℍ, eich D (fricke N τ) + eich D τ = κ₀ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let φ : ℂ → ℂ := fun z ↦ (eich D ∘ ofComplex) (-1 / ((N : ℂ) * z)) + (eich D ∘ ofComplex) z
  have hφ_of : ∀ z ∈ U, φ z = eich D (fricke N (ofComplex z)) + eich D (ofComplex z) := by
    intro z hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have h2 : ((fricke N (ofComplex z) : ℍ) : ℂ) = -1 / ((N : ℂ) * z) := by rw [coe_fricke, h1]
    simp only [φ, Function.comp_apply, ← h2, ofComplex_apply]
  have hE := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eich D)
  have hφ_deriv : ∀ z ∈ U, HasDerivAt φ 0 z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [U, h] at hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have hw_coe : ((fricke N (ofComplex z) : ℍ) : ℂ) = -1 / ((N : ℂ) * z) := by rw [coe_fricke, h1]
    have hw_im : 0 < (-1 / ((N : ℂ) * z)).im := by
      rw [← hw_coe]; exact (fricke N (ofComplex z)).im_pos
    have hinv := hasDerivAt_neg_one_div_mul N hz0
    have hEw : HasDerivAt (eich D ∘ ofComplex)
        (2 * Real.pi * Complex.I * D.cusp (fricke N (ofComplex z))) (-1 / ((N : ℂ) * z)) := by
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hw_im)).hasDerivAt
      have he1 := deriv_comp_ofComplex_eq (eich D) (fricke N (ofComplex z))
      rw [hw_coe, D_eich] at he1
      rwa [he1] at hdiff
    have hEz : HasDerivAt (eich D ∘ ofComplex)
        (2 * Real.pi * Complex.I * D.cusp (ofComplex z)) z := by
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
      have he1 := deriv_comp_ofComplex_eq (eich D) (ofComplex z)
      rw [h1, D_eich] at he1
      rwa [he1] at hdiff
    have hcomp := HasDerivAt.comp (h₂ := eich D ∘ ofComplex)
      (h := fun s : ℂ ↦ -1 / ((N : ℂ) * s)) z hEw hinv
    refine (hcomp.fun_add hEz).congr_deriv ?_
    have hfr := cusp_fricke D (ofComplex z)
    rw [h1] at hfr
    rw [hfr]
    field_simp [hN0, hz0]
    ring
  obtain ⟨c, hc⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz ↦ (hφ_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hφ_deriv z hz).deriv)
  refine ⟨c, fun τ ↦ ?_⟩
  have h := hc (τ : ℂ) τ.im_pos
  rw [hφ_of (τ : ℂ) τ.im_pos, ofComplex_apply] at h
  exact h

/-- The chosen `PeriodPair` for `W⁄ℂ`, with `g₂ = c₄/12` and `g₃ = c₆/216`. -/
def periodPair (W : WeierstrassCurve ℚ) [W.IsElliptic] : PeriodPair :=
  (Szpiro.RealPeriod.exists_periodPair_baseChange W).choose

theorem periodPair_g₂ (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (periodPair W).g₂ = (W.c₄ : ℂ) / 12 := by
  have h : (periodPair W).g₂ = (((W.baseChange ℝ).c₄ / 12 : ℝ) : ℂ) :=
    (Szpiro.RealPeriod.exists_periodPair_baseChange W).choose_spec.2.1
  have hr4 : (W.baseChange ℝ).c₄ = (W.c₄ : ℝ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  rw [h, hr4]
  push_cast
  rfl

theorem periodPair_g₃ (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (periodPair W).g₃ = (W.c₆ : ℂ) / 216 := by
  have h : (periodPair W).g₃ = (((W.baseChange ℝ).c₆ / 216 : ℝ) : ℂ) :=
    (Szpiro.RealPeriod.exists_periodPair_baseChange W).choose_spec.2.2
  have hr6 : (W.baseChange ℝ).c₆ = (W.c₆ : ℝ) := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
  rw [h, hr6]
  push_cast
  rfl

/-- Variable change carrying `(periodPair W).weierstrassCurve` to `W⁄ℂ`:
`(x, y) ↦ (x + b₂/12, y + (a₁/2) x + a₃/2)`. -/
def varChangeC (W : WeierstrassCurve ℚ) : WeierstrassCurve.VariableChange ℂ :=
  ⟨1, (W.b₂ : ℂ) / 12, (W.a₁ : ℂ) / 2, (W.a₃ : ℂ) / 2⟩

theorem varChangeC_smul (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    varChangeC W • (periodPair W).weierstrassCurve = W⁄ℂ := by
  have hg₂ := periodPair_g₂ W
  have hg₃ := periodPair_g₃ W
  ext <;>
    simp only [varChangeC, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, PeriodPair.weierstrassCurve_a₁,
      PeriodPair.weierstrassCurve_a₂, PeriodPair.weierstrassCurve_a₃,
      PeriodPair.weierstrassCurve_a₄, PeriodPair.weierstrassCurve_a₆,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, hg₂, hg₃, eq_ratCast] <;>
    push_cast <;> ring

open scoped Classical in
/-- The complex uniformization homomorphism `ℂ →+ (W⁄ℂ).toAffine.Point` with kernel
`(periodPair W).lattice`. -/
def expCurve (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℂ →+ (W⁄ℂ).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
    (varChangeC_smul W)).toAddMonoidHom.comp
    ((Affine.Point.addEquivVariableChange (periodPair W).weierstrassCurve
      (varChangeC W)).symm.toAddMonoidHom.comp (periodPair W).weierstrassPointHom)

open scoped Classical in
theorem expCurve_eq_some_iff (W : WeierstrassCurve ℚ) [W.IsElliptic] {z x y : ℂ}
    (hns : (W⁄ℂ).toAffine.Nonsingular x y) :
    expCurve W z = .some x y hns ↔
      z ∉ (periodPair W).lattice ∧
        ℘[periodPair W] z = x + (W.b₂ : ℂ) / 12 ∧
        ℘'[periodPair W] z = 2 * y + (W.a₁ : ℂ) * x + (W.a₃ : ℂ) := by
  have heq : expCurve W z = .some x y hns ↔
      (periodPair W).weierstrassPoint z =
        Affine.Point.addEquivVariableChange (periodPair W).weierstrassCurve (varChangeC W)
          ((AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
            (varChangeC_smul W)).symm (.some x y hns)) := by
    simp only [expCurve, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      PeriodPair.weierstrassPointHom_apply]
    constructor
    · intro h; rw [← h, AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
    · intro h; rw [h, AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
  rw [heq]
  have hcast :
      (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
        (varChangeC_smul W)).symm (.some x y hns) =
        .some x y ((varChangeC_smul W).symm ▸ hns) := by
    rw [AddEquiv.cast_symm_apply]
    exact Affine.Point.cast_some (varChangeC_smul W).symm hns
  rw [hcast, Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]
  by_cases hz : z ∈ (periodPair W).lattice
  · rw [(periodPair W).weierstrassPoint_of_mem hz]
    exact ⟨fun h ↦ absurd h.symm (Affine.Point.some_ne_zero _), fun h ↦ absurd hz h.1⟩
  · rw [(periodPair W).weierstrassPoint_of_notMem hz, Affine.Point.some.injEq]
    simp only [varChangeC, Units.val_one, one_pow, one_mul]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hz, by linear_combination h1, by linear_combination 2 * h2⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2 / 2⟩

/-! ### Weight-28 identity on `ℍ` and Laurent-series helpers -/

/-- `lhs28 D.a D.b P = rhs28 D.a D.b P` as modular forms in `M₂₈(Γ₀(N))`, directly from `H.rel`. -/
theorem lhs28_eq_rhs28 [Fact N.Prime] {D : HalfDiffData N} {P : Params} {WZ : WeierstrassCurve ℤ}
    (H : GenusOneCurve D P WZ) :
    lhs28 D.a D.b P = rhs28 D.a D.b P :=
  sturm28 D.prime (K := 28 * (N + 1) / 12) le_rfl fun n _ ↦ congrArg (PowerSeries.coeff n) H.rel

theorem weight28_apply [Fact N.Prime] {D : HalfDiffData N} {P : Params} {WZ : WeierstrassCurve ℤ}
    (H : GenusOneCurve D P WZ) (τ : ℍ) :
    4 * hMF D.a D.b P τ ^ 2 =
      phiMF D.a D.b τ ^ 2 * (fMF D.a D.b τ *
        (4 * gMF D.a D.b P τ ^ 3 + (P.c2 : ℂ) * gMF D.a D.b P τ ^ 2 * fMF D.a D.b τ +
          (P.c4 : ℂ) * gMF D.a D.b P τ * fMF D.a D.b τ ^ 2 +
          (P.c6 : ℂ) * fMF D.a D.b τ ^ 3)) := by
  have h := congrArg (fun F : ModularForm (Γ0 N) 28 ↦ F τ) (lhs28_eq_rhs28 H)
  change (4 : ℂ) * (hMF D.a D.b P τ * hMF D.a D.b P τ) =
    (phiMF D.a D.b τ * phiMF D.a D.b τ) * (fMF D.a D.b τ *
      ((4 : ℂ) * ((gMF D.a D.b P τ * gMF D.a D.b P τ) * gMF D.a D.b P τ) +
        (P.c2 : ℂ) * ((gMF D.a D.b P τ * gMF D.a D.b P τ) * fMF D.a D.b τ) +
        (P.c4 : ℂ) * (gMF D.a D.b P τ * (fMF D.a D.b τ * fMF D.a D.b τ)) +
        (P.c6 : ℂ) * ((fMF D.a D.b τ * fMF D.a D.b τ) * fMF D.a D.b τ))) at h
  linear_combination h

/-- `phiMF D.a D.b` is nonzero sufficiently high in `ℍ` (`φ = 2q + ⋯`). -/
theorem exists_im_phiMF_ne_zero (D : HalfDiffData N) :
    ∃ R : ℝ, 0 < R ∧ ∀ τ : ℍ, R < τ.im → phiMF D.a D.b τ ≠ 0 := by
  have hper : Function.Periodic ((phiMF D.a D.b : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (phiMF D.a D.b)
      (one_mem_strictPeriods_Gamma0_map N)
  have han : AnalyticAt ℂ (cuspFunction 1 (phiMF D.a D.b)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (phiMF D.a D.b) one_pos
      (one_mem_strictPeriods_Gamma0_map N)
  have hne : TauCeti.UpperHalfPlane.laurentQExpansion 1 (phiMF D.a D.b) ≠ 0 := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han]
    intro h0
    have h1 := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff 1) h0
    simp only [HahnSeries.coeff_zero, PowerSeries.coeff_coe, show ¬ ((1 : ℤ) < 0) by norm_num,
      ↓reduceIte, Int.natAbs_one, ← map_phiZ, PowerSeries.coeff_map, D.coeff_one_phiZ] at h1
    norm_num at h1
  have hne_ev : ∀ᶠ q in 𝓝[≠] (0 : ℂ), cuspFunction 1 (phiMF D.a D.b) q ≠ 0 := by
    have hmer := han.meromorphicAt
    have hord : meromorphicOrderAt (cuspFunction 1 (phiMF D.a D.b)) 0 ≠ ⊤ := by
      rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmer]
      exact HahnSeries.orderTop_ne_top.mpr hne
    exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmer).mp hord
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
       Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
  have hev : ∀ᶠ τ : ℍ in atImInfty, phiMF D.a D.b τ ≠ 0 := by
    filter_upwards [hq.eventually hne_ev] with τ hτ
    rw [UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper] at hτ
    exact hτ
  rw [atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun τ hτ ↦ ?_⟩
  exact hR₀ τ.im (le_trans (le_max_left _ _) hτ.le) τ rfl

/-- Helper: `orderTop` of a power series `A ∈ R⟦X⟧` coerced to `LaurentSeries R` whose first `d`
coefficients vanish and whose `d`-th coefficient is nonzero. -/
theorem orderTop_powerSeries_coe_eq {R : Type*} [CommRing R] {A : PowerSeries R} {d : ℕ}
    (h0 : ∀ k < d, PowerSeries.coeff k A = 0) (hd : PowerSeries.coeff d A ≠ 0) :
    (A : LaurentSeries R).orderTop = ((d : ℤ) : WithTop ℤ) := by
  refine HahnSeries.orderTop_eq_of_le ?_ ?_
  · rw [HahnSeries.mem_support, PowerSeries.coeff_coe]
    simpa using hd
  · intro g hg
    rw [HahnSeries.mem_support, PowerSeries.coeff_coe] at hg
    by_contra hlt
    push Not at hlt
    by_cases h0g : g < 0
    · simp [h0g] at hg
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h0g)
      have hmd : m < d := by exact_mod_cast hlt
      simp [h0 m hmd] at hg

/-- Helper: a power series `A ∈ ℤ⟦X⟧` whose first `d` coefficients vanish and whose `d`-th
coefficient is a unit in `AwayInt 2` maps to a unit in `LaurentSeries (AwayInt 2)`. -/
theorem isUnit_ofPowerSeries_away2 {A : ℤ⟦X⟧} {d : ℕ}
    (h0 : ∀ k < d, PowerSeries.coeff k A = 0)
    (hd : IsUnit ((PowerSeries.coeff d A : ℤ) : AwayInt 2)) :
    IsUnit ((PowerSeries.map (Int.castRingHom (AwayInt 2)) A : PowerSeries (AwayInt 2)) :
      LaurentSeries (AwayInt 2)) := by
  set L : LaurentSeries (AwayInt 2) :=
    ((PowerSeries.map (Int.castRingHom (AwayInt 2)) A : PowerSeries (AwayInt 2)) :
      LaurentSeries (AwayInt 2))
  have hcoeff : ∀ n : ℤ, L.coeff n =
      if n < 0 then 0 else ((PowerSeries.coeff n.natAbs A : ℤ) : AwayInt 2) := by
    intro n
    simp only [L, PowerSeries.coeff_coe]
    split_ifs with hn
    · rfl
    · simp [PowerSeries.coeff_map]
  have hne : L.coeff (d : ℤ) ≠ 0 := by
    rw [hcoeff (d : ℤ)]
    simp only [show ¬ ((d : ℤ) < 0) by omega, ↓reduceIte, Int.natAbs_natCast]
    exact hd.ne_zero
  have htop : L.orderTop = ((d : ℤ) : WithTop ℤ) :=
    orderTop_powerSeries_coe_eq
      (fun k hk ↦ by simp [PowerSeries.coeff_map, h0 k hk])
      (by simpa [PowerSeries.coeff_map] using hd.ne_zero)
  have hord : L.order = (d : ℤ) := by
    have hL0 : L ≠ 0 := fun h ↦ hne (by rw [h]; simp)
    exact WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hL0).trans htop)
  apply laurentSeries_isUnit_of_isUnit_leadingCoeff
  rw [HahnSeries.leadingCoeff_eq, hord, hcoeff (d : ℤ)]
  simp only [show ¬ ((d : ℤ) < 0) by omega, ↓reduceIte, Int.natAbs_natCast]
  exact hd

theorem isUnit_two_pow_away2 (k : ℕ) : IsUnit (((2 ^ k : ℤ) : AwayInt 2)) := by
  have h2 : IsUnit ((2 : ℤ) : AwayInt 2) := AwayInt.isUnit_intCast (by norm_num : (2 : ℤ) ≠ 0)
  simpa using h2.pow k

omit [NeZero N] in
/-- If `F : ℍ → ℂ` agrees at `i∞` with `num / den` for modular forms `num, den` on `Γ₀(N)` with
integral `q`-expansions `numZ, denZ`, and `denZ` has lowest term `c * X^d` with `c` a unit in
`AwayInt 2`, then `cuspFunction 1 F` is meromorphic at `0` and `laurentQExpansion 1 F` lies in
`coeffSeries (AwayInt 2)`. -/
theorem mer_and_coeff_away2_of_div {k : ℤ} {num den : ModularForm (Γ0 N) k}
    {numZ denZ : ℤ⟦X⟧} {d : ℕ}
    (hnum : PowerSeries.map (Int.castRingHom ℂ) numZ = qExpansion 1 num)
    (hden : PowerSeries.map (Int.castRingHom ℂ) denZ = qExpansion 1 den)
    (hden0 : ∀ j < d, PowerSeries.coeff j denZ = 0)
    (hdend : IsUnit ((PowerSeries.coeff d denZ : ℤ) : AwayInt 2))
    {F : ℍ → ℂ} (hF : F =ᶠ[atImInfty] (fun τ ↦ num τ / den τ)) :
    MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries (AwayInt 2) ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F =
        (PowerSeries.map (Int.castRingHom ℂ) numZ : LaurentSeries ℂ) /
          (PowerSeries.map (Int.castRingHom ℂ) denZ : LaurentSeries ℂ) := by
  have han_num : AnalyticAt ℂ (cuspFunction 1 num) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero num one_pos (one_mem_strictPeriods_Gamma0_map N)
  have han_den : AnalyticAt ℂ (cuspFunction 1 den) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero den one_pos (one_mem_strictPeriods_Gamma0_map N)
  have hcf_div : cuspFunction 1 (fun τ ↦ num τ / den τ) =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction 1 num q / cuspFunction 1 den q := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq,
      UpperHalfPlane.cuspFunction_of_ne_zero hq]
  have hcf_F : cuspFunction 1 F =ᶠ[𝓝[≠] 0] cuspFunction 1 (fun τ ↦ num τ / den τ) := by
    filter_upwards [self_mem_nhdsWithin,
      (UpperHalfPlane.tendsto_comap_im_ofComplex.comp
        (Function.Periodic.invQParam_tendsto one_pos)).eventually hF] with q hq hq'
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq]
    exact hq'
  have hmer : MeromorphicAt (cuspFunction 1 F) 0 :=
    (han_num.meromorphicAt.div han_den.meromorphicAt).congr (hcf_F.trans hcf_div).symm
  have hlq : TauCeti.UpperHalfPlane.laurentQExpansion 1 F =
      (PowerSeries.map (Int.castRingHom ℂ) numZ : LaurentSeries ℂ) /
        (PowerSeries.map (Int.castRingHom ℂ) denZ : LaurentSeries ℂ) := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq one_pos hF,
      show (fun τ ↦ num τ / den τ) = (⇑num) / (⇑den) from rfl,
      TauCeti.UpperHalfPlane.laurentQExpansion_div han_num.meromorphicAt han_den.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_num,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_den, hnum, hden]
  let numA : LaurentSeries (AwayInt 2) :=
    (PowerSeries.map (Int.castRingHom (AwayInt 2)) numZ : _)
  let denA : LaurentSeries (AwayInt 2) :=
    (PowerSeries.map (Int.castRingHom (AwayInt 2)) denZ : _)
  have hdenU : IsUnit denA := isUnit_ofPowerSeries_away2 hden0 hdend
  let qA : LaurentSeries (AwayInt 2) := numA * (hdenU.unit⁻¹ : (LaurentSeries (AwayInt 2))ˣ)
  have hmap_ps : ∀ A : ℤ⟦X⟧,
      HahnSeries.mapRingHom (algebraMap (AwayInt 2) ℂ)
        ((PowerSeries.map (Int.castRingHom (AwayInt 2)) A : PowerSeries (AwayInt 2)) :
          LaurentSeries (AwayInt 2)) =
      (PowerSeries.map (Int.castRingHom ℂ) A : LaurentSeries ℂ) := by
    intro A
    ext n
    simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, PowerSeries.coeff_coe]
    split_ifs with hn
    · simp
    · simp [PowerSeries.coeff_map]
  have hqA_map : HahnSeries.mapRingHom (algebraMap (AwayInt 2) ℂ) qA =
      (PowerSeries.map (Int.castRingHom ℂ) numZ : LaurentSeries ℂ) /
        (PowerSeries.map (Int.castRingHom ℂ) denZ : LaurentSeries ℂ) := by
    have hmul1 : qA * denA = numA := by
      calc qA * denA
          = numA * ((hdenU.unit⁻¹ : (LaurentSeries (AwayInt 2))ˣ) *
              (hdenU.unit : (LaurentSeries (AwayInt 2))ˣ)) := by
                dsimp only [qA]
                rw [mul_assoc, hdenU.unit_spec]
        _ = numA := by rw [Units.inv_mul, mul_one]
    have hmulC := congrArg (HahnSeries.mapRingHom (algebraMap (AwayInt 2) ℂ)) hmul1
    rw [map_mul, hmap_ps numZ, hmap_ps denZ] at hmulC
    have hdenC_ne : (PowerSeries.map (Int.castRingHom ℂ) denZ : LaurentSeries ℂ) ≠ 0 := by
      intro h0
      have hd := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (d : ℤ)) h0
      simp only [HahnSeries.coeff_zero, PowerSeries.coeff_coe,
        show ¬ ((d : ℤ) < 0) by omega, ↓reduceIte, Int.natAbs_natCast, PowerSeries.coeff_map] at hd
      have hne : ((PowerSeries.coeff d denZ : ℤ) : AwayInt 2) ≠ 0 := hdend.ne_zero
      apply hne
      apply AwayInt.algebraMap_complex_injective
      simpa using hd
    exact eq_div_of_mul_eq hdenC_ne hmulC
  exact ⟨hmer, ⟨qA, hqA_map.trans hlq.symm⟩, hlq⟩

omit [NeZero N] in
/-- Auxiliary lemma: if `F =ᶠ[atImInfty] num / den` with `q`-expansions `numZ`, `denZ` satisfying
`denZ = c_d X^d + ⋯` (`c_d ≠ 0`) and `numZ = (c_d * val) X^d + ⋯`, then `F → val` at `i∞`. -/
theorem tendsto_atImInfty_of_div_leading {k : ℤ} {num den : ModularForm (Γ0 N) k}
    {numZ denZ : ℤ⟦X⟧} {d : ℕ} {val : ℤ}
    (hnum : PowerSeries.map (Int.castRingHom ℂ) numZ = qExpansion 1 num)
    (hden : PowerSeries.map (Int.castRingHom ℂ) denZ = qExpansion 1 den)
    (hnum0 : ∀ j < d, PowerSeries.coeff j numZ = 0)
    (hden0 : ∀ j < d, PowerSeries.coeff j denZ = 0)
    (hdend : PowerSeries.coeff d denZ ≠ 0)
    (hlead : PowerSeries.coeff d numZ = PowerSeries.coeff d denZ * val)
    {F : ℍ → ℂ} (hFper : Function.Periodic (F ∘ ofComplex) 1)
    (hF : F =ᶠ[atImInfty] fun τ ↦ num τ / den τ) :
    Tendsto F atImInfty (𝓝 (val : ℂ)) := by
  have han_num := ModularFormClass.analyticAt_cuspFunction_zero num one_pos
    (one_mem_strictPeriods_Gamma0_map N)
  have han_den := ModularFormClass.analyticAt_cuspFunction_zero den one_pos
    (one_mem_strictPeriods_Gamma0_map N)
  have hcf_div : cuspFunction 1 (fun τ ↦ num τ / den τ) =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction 1 num q / cuspFunction 1 den q := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq,
      UpperHalfPlane.cuspFunction_of_ne_zero hq]
  have hcf_F : cuspFunction 1 F =ᶠ[𝓝[≠] 0] cuspFunction 1 (fun τ ↦ num τ / den τ) := by
    filter_upwards [self_mem_nhdsWithin,
      (UpperHalfPlane.tendsto_comap_im_ofComplex.comp
        (Function.Periodic.invQParam_tendsto one_pos)).eventually hF] with q hq hq'
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq]
    exact hq'
  have hmer : MeromorphicAt (cuspFunction 1 F) 0 :=
    (han_num.meromorphicAt.div han_den.meromorphicAt).congr (hcf_F.trans hcf_div).symm
  set numC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) numZ
  set denC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) denZ
  have hlq : TauCeti.UpperHalfPlane.laurentQExpansion 1 F =
      (numC : LaurentSeries ℂ) / (denC : LaurentSeries ℂ) := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq one_pos hF,
      show (fun τ ↦ num τ / den τ) = (⇑num) / (⇑den) from rfl,
      TauCeti.UpperHalfPlane.laurentQExpansion_div han_num.meromorphicAt han_den.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_num,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_den, hnum, hden]
  have hord_den : (denC : LaurentSeries ℂ).orderTop = ((d : ℤ) : WithTop ℤ) :=
    orderTop_powerSeries_coe_eq
      (fun k hk ↦ by simp [denC, PowerSeries.coeff_map, hden0 k hk])
      (by simp only [denC, PowerSeries.coeff_map, eq_intCast]; exact_mod_cast hdend)
  have hord_num : ((d : ℤ) : WithTop ℤ) ≤ (numC : LaurentSeries ℂ).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    simp only [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h0)
      have hmd : m < d := by exact_mod_cast hn
      simp [numC, PowerSeries.coeff_map, hnum0 m hmd]
  have hden_ne : (denC : LaurentSeries ℂ) ≠ 0 :=
    HahnSeries.orderTop_ne_top.mp (by rw [hord_den]; exact WithTop.coe_ne_top)
  have hmulL : TauCeti.UpperHalfPlane.laurentQExpansion 1 F * (denC : LaurentSeries ℂ) =
      (numC : LaurentSeries ℂ) := by
    rw [hlq, div_mul_cancel₀ _ hden_ne]
  have hord_nonneg : (0 : WithTop ℤ) ≤ (TauCeti.UpperHalfPlane.laurentQExpansion 1 F).orderTop := by
    have hmul_ord := congrArg HahnSeries.orderTop hmulL
    rw [HahnSeries.orderTop_mul, hord_den] at hmul_ord
    cases hL : (TauCeti.UpperHalfPlane.laurentQExpansion 1 F).orderTop with
    | top => exact le_top
    | coe m =>
      rw [hL] at hmul_ord
      rw [← hmul_ord] at hord_num
      have hdm : (d : ℤ) ≤ m + (d : ℤ) := WithTop.coe_le_coe.mp hord_num
      exact WithTop.coe_le_coe.mpr (by omega)
  have hanF : AnalyticAt ℂ (cuspFunction 1 F) 0 :=
    (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg hmer).mpr
      hord_nonneg
  have hc0 : cuspFunction 1 F 0 = (val : ℂ) := by
    have hps_mul : qExpansion 1 F * denC = numC := by
      have hL_eq : ((qExpansion 1 F * denC : PowerSeries ℂ) : LaurentSeries ℂ) =
          (numC : LaurentSeries ℂ) := by
        rw [PowerSeries.coe_mul, ← TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hanF]
        exact hmulL
      ext n
      have hn := congrArg (fun S : LaurentSeries ℂ ↦ S.coeff (n : ℤ)) hL_eq
      simp only [PowerSeries.coeff_coe, show ¬ ((n : ℤ) < 0) by omega, ↓reduceIte,
        Int.natAbs_natCast] at hn
      exact hn
    have hcd := congrArg (PowerSeries.coeff d) hps_mul
    rw [PowerSeries.coeff_mul] at hcd
    have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
        PowerSeries.coeff x.1 (qExpansion 1 F) * PowerSeries.coeff x.2 denC =
        PowerSeries.coeff 0 (qExpansion 1 F) * PowerSeries.coeff d denC := by
      rw [Finset.sum_eq_single (0, d)]
      · intro x hx hne
        have hsumd : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx2 : x.2 < d := by
          by_contra hge
          push Not at hge
          exact hne (Prod.ext (by omega) (by omega))
        simp [denC, PowerSeries.coeff_map, hden0 x.2 hx2]
      · intro hnot
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)) hnot
    rw [hsum] at hcd
    have hcoeff0 : PowerSeries.coeff 0 (qExpansion 1 F) = cuspFunction 1 F 0 := by
      have h1 := TauCeti.UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt hanF
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hanF, PowerSeries.coeff_coe] at h1
      simpa using h1
    rw [hcoeff0] at hcd
    simp only [numC, denC, PowerSeries.coeff_map, eq_intCast] at hcd
    have hdC : ((PowerSeries.coeff d denZ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hdend
    rw [hlead, Int.cast_mul] at hcd
    exact mul_left_cancel₀ hdC (by linear_combination hcd)
  have hcont := hanF.continuousAt.tendsto
  rw [hc0] at hcont
  exact (hcont.comp (_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos)).congr fun τ ↦
    UpperHalfPlane.eq_cuspFunction τ one_ne_zero hFper

end EichlerPeriodAndLaurent

end TauTrack.HeegnerBridge.Instances
