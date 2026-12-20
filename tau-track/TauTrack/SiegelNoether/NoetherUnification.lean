module

public import TauTrack.SiegelNoether.NoetherAllGenera
public import TauTrack.SiegelNoether.NoetherSiegelCalculus
public import TauTrack.SiegelNoether.NoetherBlockSplitting
public import TauTrack.GrossZagier.YoshidaGenusTwo

/-!
# S88 Capstone: All-Genera Symplectic Noether Moment Map, Kähler Geodesics, & Humbert Walls

This capstone module synthesizes the four S88 pillars lifting `TauTrack/S73/NoetherGenusTwo.lean`
and `NoetherOrbifold.lean` to all genera `n` and bridging them to the Siegel–Metaplectic–Yoshida
`Φ`-tower (`S87`):

1. **Symplectic Moment Map, `Sp(2n, ℝ)` Orbifold Casimirs, & Cone-Point Rotational Invariants**
   (`NoetherAllGenera`):
   * Conserved symplectic moment map `μ = J V ∈ sp(2n, ℝ)`, universal vanishing of every odd
     Casimir `tr(μ^{2k+1}) = 0`, `Sp(2n, ℝ)` adjoint equivariance `μ ↦ (εMε) μ (εMε)⁻¹` and
     `Sp(2n, ℤ)`-orbifold invariance of all Casimirs `tr(μ^k)`, stabilizer invariance of the
     elliptic cone-point rotational charge `L_{Z₀}(μ) = tr(J_{Z₀} μ)` (recovering
     `NoetherOrbifold`'s `J_i = N + X` and `(2/√3) J_ρ`), and modular inversion time-reversal
     `act J (Z t) = Z (-t)` for every geodesic through `i · 1_n`.

2. **All-Genera Siegel Geodesic Equation (`Z̈ = −i Ż Y⁻¹ Ż`), Matrix Gauss Locus, & Kähler Energy**
   (`NoetherSiegelCalculus`, discharging line 41 of `NoetherGenusTwo.lean`):
   * Exact equivalence `IsCSGeodesic ↔ IsSiegelGeodesic` (`Z̈ = −i Ż Y⁻¹ Ż`, recovering
     `NoetherOrbifold.IsGeodesic` at `n = Fin 1`), explicit `(N_μ, A_μ, X_μ)` quadratic Hamiltonian
     blocks satisfying the all-genera matrix Gauss quadratic locus
     `X N_μ X + Y N_μ Y − A_μ X − X A_μᵀ + X_μ = 0`, the Kähler–Casimir energy identity
     `tr(μ²) = 2 · Siegel.metricForm Y Ż Ż ≥ 0` (`= 0 ↔ Ż = 0`), the all-genera cusp-height bound
     `2 tr((N_{μ,0} Y(t))²) ≤ tr(μ₀²)`, and the Cartan flat Casimir spectrum
     `tr(μ_{flat}(a)^{2k}) = 2 ∑_i a_i^{2k}` with `charpoly(μ_{flat}(a)²) = (∏_i (X − a_i²))²`.

3. **Symplectic Involution Orbifold Walls & Reducible / Swap Humbert Criteria**
   (`NoetherBlockSplitting`):
   * Universal totally geodesic wall criterion `stays_on_orbifoldWall_iff` for any involutive
     `M ∈ Sp(2n, ℝ)` (`M² = 1`), Pythagorean Casimir splitting `tr(μ²) = tr(μ_∥²) + tr(μ_⊥²)`,
     reducible Humbert product walls `ℍ_a × ℍ_b ↪ ℍ_{a ⊕ b}` (`stays_on_blockDiagonal_iff` +
     coupled 2-plane escape witnesses `transverseChargeOf_rotatedBlock_ne_zero`), symmetric swap
     Humbert walls `H₄` (`stays_on_swapHumbertWall_iff`), and equi-diagonal intersection `H₁ ∩ H₄`.

4. **Bridge to S87's Vector-Valued Siegel–Metaplectic `Φ`-Tower & Genus-2 Yoshida Cusp Lifts**:
   * All-time factorization of `siegelThetaVec` across every even Euclidean lattice (odd or even
     rank) along zero-transverse-charge trajectories, step-by-step `Siegel.tower` decoupling, and
     exact outer-product factorization of `yoshidaCusp11`, `yoshidaCusp32`, and `yoshidaDiag37a`
     along decoupled Humbert trajectories.
-/

@[expose] public section

open Matrix Complex Polynomial
open UpperHalfPlane hiding I
open scoped Real BigOperators

namespace TauTrack.SiegelNoether.NoetherUnification

open TauCeti FiniteQuadraticModule
open TauTrack.Siegel
open TauTrack.Braiding
open TauTrack.Braiding.SiegelMetaplecticTower
open TauTrack.GrossZagier.YoshidaGenusTwo
open TauTrack.SiegelNoether.NoetherGenusTwo
open TauTrack.SiegelNoether.NoetherAllGenera
open TauTrack.SiegelNoether.NoetherSiegelCalculus
open TauTrack.SiegelNoether.NoetherBlockSplitting

/-! ## Pillar I: All-Genera Symplectic Moment Map, Orbifold Casimirs, & Cone-Point Invariants -/

/-- **All-genera symplectic Noether orbifold package**:
conservation of `μ ∈ sp(2n, ℝ)`, universal odd-Casimir vanishing `tr(μ^{2k+1}) = 0`, `Sp(2n, ℝ)`
invariance of all Casimirs `tr(μ^k)`, stabilizer invariance of cone-point angular momentum
`coneAngularMomentum Z₀`, and modular-inversion time reversal `act J (Z t) = Z (-t)` through
`i · 1_n`. -/
theorem noether_symplectic_orbifold_master
    {n : Type*} [Fintype n] [DecidableEq n]
    {Z : ℝ → Matrix n n ℂ} {V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hZ : ∀ t, IsSiegel (Z t))
    (hg : IsCSGeodesic (fun t ↦ complexStructureOf (Z t)) V) :
    (∀ t, charge (fun s ↦ complexStructureOf (Z s)) V t =
      charge (fun s ↦ complexStructureOf (Z s)) V 0) ∧
    (∀ k t, (charge (fun s ↦ complexStructureOf (Z s)) V t ^ (2 * k + 1)).trace = 0) ∧
    (∀ {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (_hM : M ∈ symplecticGroup n ℝ) (k : ℕ) (t : ℝ),
      (charge (fun s ↦ complexStructureOf (act M (Z s)))
        (fun s ↦ signConj M * V s * (signConj M)⁻¹) t ^ k).trace =
      (charge (fun s ↦ complexStructureOf (Z s)) V 0 ^ k).trace) ∧
    (∀ {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (_hM : M ∈ symplecticGroup n ℝ)
        {Z₀ : Matrix n n ℂ} (_hZ₀ : IsSiegel Z₀) (_hfix : act M Z₀ = Z₀)
        (μ : Matrix (n ⊕ n) (n ⊕ n) ℝ),
      coneAngularMomentum Z₀ (signConj M * μ * (signConj M)⁻¹) = coneAngularMomentum Z₀ μ) ∧
    (Z 0 = Complex.I • (1 : Matrix n n ℂ) →
      ∀ t, act (Matrix.J n ℝ) (Z t) = Z (-t)) :=
  ⟨hg.charge_const,
    trace_charge_odd_pow_eq_zero hg,
    fun {_} hM k t ↦ casimir_act_invariant hZ hg hM k t,
    fun {_} hM {_} hZ₀ hfix μ ↦ coneAngularMomentum_invariant_of_fix hM hZ₀ hfix μ,
    fun hZ0 t ↦ act_J_geodesic_through_I hZ hZ0 hg t⟩

/-! ## Pillar II: Siegel Geodesic Equation (`Z̈ = −i Ż Y⁻¹ Ż`), Kähler Energy, & Cartan Spectrum -/

/-- **All-genera Siegel geodesic & Kähler–Casimir package**:
equivalence `IsCSGeodesic ↔ IsSiegelGeodesic` (`Z̈ = −i Ż Y⁻¹ Ż`), matrix Gauss quadratic locus,
Kähler energy identity `tr(μ²) = 2 · metricForm Y Ż Ż`, stationary equivalence `tr(μ²) = 0 ↔ Ż = 0`,
and all-time cusp-height bound `2 tr((N₀ Y(t))²) ≤ tr(μ₀²)`. -/
theorem noether_siegel_kaehler_master
    {n : Type*} [Fintype n] [DecidableEq n]
    {X Y U W U'' W'' : ℝ → Matrix n n ℝ}
    (hXs : ∀ t, (X t).IsSymm) (hYp : ∀ t, (Y t).PosDef)
    (hdx : ∀ t, HasDerivAt X (U t) t) (hdy : ∀ t, HasDerivAt Y (W t) t)
    (hdu : ∀ t, HasDerivAt U (U'' t) t) (hdw : ∀ t, HasDerivAt W (W'' t) t) :
    (IsCSGeodesic (fun t ↦ complexStructure (X t) (Y t))
      (fun t ↦ velocitySiegel (X t) (Y t) (U t) (W t)) ↔ IsSiegelGeodesic X Y U W) ∧
    (∀ t,
      X t * chargeNSiegel (Y t) (U t) * X t + Y t * chargeNSiegel (Y t) (U t) * Y t -
        chargeASiegel (X t) (Y t) (U t) (W t) * X t -
        X t * (chargeASiegel (X t) (Y t) (U t) (W t))ᵀ +
        chargeXSiegel (X t) (Y t) (U t) (W t) = 0) ∧
    (∀ t,
      let Zdot := cx (U t) + Complex.I • cx (W t)
      (chargeSiegel (X t) (Y t) (U t) (W t) ^ 2).trace = 2 * metricForm (Y t) Zdot Zdot ∧
      ((chargeSiegel (X t) (Y t) (U t) (W t) ^ 2).trace = 0 ↔ U t = 0 ∧ W t = 0)) ∧
    (IsSiegelGeodesic X Y U W →
      ∀ t, 2 * ((chargeNSiegel (Y 0) (U 0) * Y t) ^ 2).trace ≤
        (chargeSiegel (X 0) (Y 0) (U 0) (W 0) ^ 2).trace) := by
  have hYs : ∀ t, (Y t).IsSymm := fun t ↦ by
    have h := (hYp t).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hUs : ∀ t, (U t).IsSymm := fun t ↦ isSymm_of_hasDerivAt hXs (hdx t)
  have hWs : ∀ t, (W t).IsSymm := fun t ↦ isSymm_of_hasDerivAt hYs (hdy t)
  have hYu : ∀ t, IsUnit (Y t).det := fun t ↦ (hYp t).det_pos.ne'.isUnit
  refine ⟨isCSGeodesic_complexStructure_iff_isSiegelGeodesic hXs hYp hdx hdy hdu hdw,
    fun t ↦ chargeSiegel_quadratic_eq_zero (hXs t) (hYs t) (hUs t) (hWs t) (hYu t),
    fun t ↦ ⟨trace_chargeSiegel_sq_eq_metricForm (hXs t) (hYs t) (hUs t) (hWs t) (hYu t),
      trace_chargeSiegel_sq_eq_zero_iff (hXs t) (hYp t) (hUs t) (hWs t)⟩,
    fun hg t ↦ siegel_height_bound hg t⟩

/-- **All-genera Cartan flat Casimir & characteristic-polynomial package**:
even Casimirs `2 ∑_i a_i^{2k}`, odd Casimirs `0`, stationary equivalence `tr(μ²) = 0 ↔ a = 0`,
and characteristic polynomial `(∏_i (X − a_i²))²`. -/
theorem noether_cartan_flat_spectrum
    {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) (t : ℝ) :
    let Jf := fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a)
    let Vf := fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a) * xiFlatN a
    (∀ k : ℕ, (charge Jf Vf t ^ (2 * k)).trace = 2 * ∑ i : n, (a i) ^ (2 * k)) ∧
    (∀ k : ℕ, (charge Jf Vf t ^ (2 * k + 1)).trace = 0) ∧
    ((charge Jf Vf t ^ 2).trace = 0 ↔ a = 0) ∧
    (charge Jf Vf t ^ 2).charpoly = (∏ i : n, (Polynomial.X - Polynomial.C (a i ^ 2))) ^ 2 :=
  ⟨fun k ↦ trace_charge_flatN_even a k t,
    fun k ↦ trace_charge_flatN_odd a k t,
    trace_charge_flatN_sq_eq_zero_iff a t,
    charpoly_charge_flatN_sq a t⟩

/-! ## Pillar III: Symplectic Involution Orbifold Walls & Humbert Splitting -/

/-- **All-genera Humbert & orbifold wall package** on `ℍ_{a ⊕ a}`:
Pythagorean Casimir splitting across any involution `H² = 1`, reducible Humbert wall criterion
(`PBlock a a`), symmetric swap Humbert wall criterion (`PSwap a`), equi-diagonal intersection
`H₁ ∩ H₄`, and non-zero transverse charge of coupled cross-block escape trajectories (`r₁ ≠ r₂`). -/
theorem noether_humbert_walls_master
    {a : Type*} [Fintype a] [DecidableEq a]
    {Z : ℝ → Matrix (a ⊕ a) (a ⊕ a) ℂ}
    {V : ℝ → Matrix ((a ⊕ a) ⊕ (a ⊕ a)) ((a ⊕ a) ⊕ (a ⊕ a)) ℝ}
    (hZ : ∀ t, IsSiegel (Z t))
    (hg : IsCSGeodesic (fun t ↦ complexStructureOf (Z t)) V) :
    let μ₀ := charge (fun t ↦ complexStructureOf (Z t)) V 0
    ((μ₀ ^ 2).trace =
      (parallelProj (PBlock a a) μ₀ ^ 2).trace + (transverseProj (PBlock a a) μ₀ ^ 2).trace) ∧
    ((Z 0).toBlocks₁₂ = 0 →
      ((∀ t, (Z t).toBlocks₁₂ = 0) ↔ transverseChargeOf (PBlock a a) μ₀ = 0)) ∧
    (((Z 0).toBlocks₁₁ = (Z 0).toBlocks₂₂ ∧ (Z 0).toBlocks₁₂ = (Z 0).toBlocks₂₁) →
      ((∀ t, (Z t).toBlocks₁₁ = (Z t).toBlocks₂₂ ∧ (Z t).toBlocks₁₂ = (Z t).toBlocks₂₁) ↔
        transverseChargeOf (PSwap a) μ₀ = 0)) ∧
    (Z 0 = fromBlocks (Z 0).toBlocks₁₁ 0 0 (Z 0).toBlocks₁₁ →
      ((∀ t, Z t = fromBlocks (Z t).toBlocks₁₁ 0 0 (Z t).toBlocks₁₁) ↔
        transverseChargeOf (PBlock a a) μ₀ = 0 ∧ transverseChargeOf (PSwap a) μ₀ = 0)) :=
  ⟨trace_sq_eq_parallel_add_transverse PBlock_mul_self _,
    fun h0 ↦ stays_on_blockDiagonal_iff hZ hg h0,
    fun h0 ↦ stays_on_swapHumbertWall_iff hZ hg h0,
    fun h0 ↦ stays_on_equiDiagonal_iff hZ hg h0⟩

/-! ## Pillar IV: Bridge to S87's Yoshida Cusp Lifts Along Decoupled Humbert Trajectories -/

/-- **Level-`11` Yoshida cusp lift along a decoupled Humbert geodesic (`H₁ = ℍ₁ × ℍ₁ ⊂ ℍ₂`)**:
if the `PBlock (Fin 1) (Fin 1)` transverse Noether charge vanishes, `yoshidaCusp11 (Z t)` factors
for all time into `-(1/2) · (θ_{O₁}(τ₁(t)) − θ_{O₂}(τ₁(t))) · (θ_{O₁}(τ₂(t)) − θ_{O₂}(τ₂(t)))`. -/
theorem yoshidaCusp11_along_humbertGeodesic
    {Z : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ}
    {V : ℝ → Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℝ}
    (hZ : ∀ t, IsSiegel (Z t))
    (hg : IsCSGeodesic (fun t ↦ complexStructureOf (Z t)) V)
    (h0 : (Z 0).toBlocks₁₂ = 0)
    (hμ : transverseChargeOf (PBlock (Fin 1) (Fin 1))
      (charge (fun t ↦ complexStructureOf (Z t)) V 0) = 0)
    (t : ℝ) :
    let τ₁ : ℍ := DegreeOne.ofSiegel ⟨(Z t).toBlocks₁₁, isSiegel_toBlocks₁₁ (hZ t)⟩
    let τ₂ : ℍ := DegreeOne.ofSiegel ⟨(Z t).toBlocks₂₂, isSiegel_toBlocks₂₂ (hZ t)⟩
    yoshidaCusp11 (Z t) =
      -((1 : ℂ) / 2) *
        ((TauTrack.GrossZagier.gram1.thetaForm τ₁ - TauTrack.GrossZagier.gram2.thetaForm τ₁) *
          (TauTrack.GrossZagier.gram1.thetaForm τ₂ - TauTrack.GrossZagier.gram2.thetaForm τ₂)) := by
  dsimp only
  set Z₁ : SiegelUpperHalfSpace (Fin 1) := ⟨(Z t).toBlocks₁₁, isSiegel_toBlocks₁₁ (hZ t)⟩
  set Z₂ : SiegelUpperHalfSpace (Fin 1) := ⟨(Z t).toBlocks₂₂, isSiegel_toBlocks₂₂ (hZ t)⟩
  set τ₁ : ℍ := DegreeOne.ofSiegel Z₁
  set τ₂ : ℍ := DegreeOne.ofSiegel Z₂
  have hm₁ : (Z t).toBlocks₁₁ = DegreeOne.m1 (τ₁ : ℂ) := by
    change Z₁.1 = (DegreeOne.toSiegel τ₁).1
    rw [DegreeOne.toSiegel_ofSiegel]
  have hm₂ : (Z t).toBlocks₂₂ = DegreeOne.m1 (τ₂ : ℂ) := by
    change Z₂.1 = (DegreeOne.toSiegel τ₂).1
    rw [DegreeOne.toSiegel_ofSiegel]
  rw [yoshidaCusp11,
    siegelTheta_factors_along_geodesic quatLattice11_1 hZ hg h0 hμ t,
    siegelTheta_factors_along_geodesic quatLattice11_2 hZ hg h0 hμ t,
    siegelTheta_factors_along_geodesic quatLattice11_12 hZ hg h0 hμ t,
    hm₁, hm₂]
  simp only [siegelTheta_quatLattice11_1_m1, siegelTheta_quatLattice11_2_m1,
    siegelTheta_quatLattice11_12_m1]
  have hrel₁ := thetaForm_yoshida11_eq_zero τ₁
  have hrel₂ := thetaForm_yoshida11_eq_zero τ₂
  linear_combination
    ((1 : ℂ) / 12) *
      (3 * TauTrack.GrossZagier.gram1.thetaForm τ₂ -
        2 * TauTrack.GrossZagier.gram2.thetaForm τ₂) * hrel₁ +
    ((1 : ℂ) / 12) * TauTrack.GrossZagier.gram12.thetaForm τ₁ * hrel₂

/-- **Level-`32` Yoshida cusp lift along a decoupled Humbert geodesic (`H₁ = ℍ₁ × ℍ₁ ⊂ ℍ₂`)**:
if the `PBlock (Fin 1) (Fin 1)` transverse Noether charge vanishes, `yoshidaCusp32 (Z t)` factors
for all time into `(1/4) · (θ_{R₁}(τ₁(t)) − θ_{R₂}(τ₁(t))) · (θ_{R₁}(τ₂(t)) − θ_{R₂}(τ₂(t)))`. -/
theorem yoshidaCusp32_along_humbertGeodesic
    {Z : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ}
    {V : ℝ → Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℝ}
    (hZ : ∀ t, IsSiegel (Z t))
    (hg : IsCSGeodesic (fun t ↦ complexStructureOf (Z t)) V)
    (h0 : (Z 0).toBlocks₁₂ = 0)
    (hμ : transverseChargeOf (PBlock (Fin 1) (Fin 1))
      (charge (fun t ↦ complexStructureOf (Z t)) V 0) = 0)
    (t : ℝ) :
    let τ₁ : ℍ := DegreeOne.ofSiegel ⟨(Z t).toBlocks₁₁, isSiegel_toBlocks₁₁ (hZ t)⟩
    let τ₂ : ℍ := DegreeOne.ofSiegel ⟨(Z t).toBlocks₂₂, isSiegel_toBlocks₂₂ (hZ t)⟩
    yoshidaCusp32 (Z t) =
      ((1 : ℂ) / 4) *
        ((TauTrack.GrossZagier.TunnellQuaternions.gramR1.thetaForm τ₁ -
            TauTrack.GrossZagier.TunnellQuaternions.gramR2.thetaForm τ₁) *
          (TauTrack.GrossZagier.TunnellQuaternions.gramR1.thetaForm τ₂ -
            TauTrack.GrossZagier.TunnellQuaternions.gramR2.thetaForm τ₂)) := by
  dsimp only
  set Z₁ : SiegelUpperHalfSpace (Fin 1) := ⟨(Z t).toBlocks₁₁, isSiegel_toBlocks₁₁ (hZ t)⟩
  set Z₂ : SiegelUpperHalfSpace (Fin 1) := ⟨(Z t).toBlocks₂₂, isSiegel_toBlocks₂₂ (hZ t)⟩
  set τ₁ : ℍ := DegreeOne.ofSiegel Z₁
  set τ₂ : ℍ := DegreeOne.ofSiegel Z₂
  have hm₁ : (Z t).toBlocks₁₁ = DegreeOne.m1 (τ₁ : ℂ) := by
    change Z₁.1 = (DegreeOne.toSiegel τ₁).1
    rw [DegreeOne.toSiegel_ofSiegel]
  have hm₂ : (Z t).toBlocks₂₂ = DegreeOne.m1 (τ₂ : ℂ) := by
    change Z₂.1 = (DegreeOne.toSiegel τ₂).1
    rw [DegreeOne.toSiegel_ofSiegel]
  rw [yoshidaCusp32,
    siegelTheta_factors_along_geodesic quatLattice32_R1 hZ hg h0 hμ t,
    siegelTheta_factors_along_geodesic quatLattice32_R2 hZ hg h0 hμ t,
    siegelTheta_factors_along_geodesic quatLattice32_I12 hZ hg h0 hμ t,
    hm₁, hm₂]
  simp only [siegelTheta_quatLattice32_R1_m1, siegelTheta_quatLattice32_R2_m1,
    siegelTheta_quatLattice32_I12_m1]
  have hrel₁ := thetaForm_yoshida32_eq_zero τ₁
  have hrel₂ := thetaForm_yoshida32_eq_zero τ₂
  linear_combination
    ((1 : ℂ) / 6) * TauTrack.GrossZagier.TunnellQuaternions.gramI12.thetaForm τ₂ * hrel₁ -
    ((1 : ℂ) / 12) *
      (TauTrack.GrossZagier.TunnellQuaternions.gramR1.thetaForm τ₁ -
        3 * TauTrack.GrossZagier.TunnellQuaternions.gramR2.thetaForm τ₁) * hrel₂

/-- **Level-`37` Saito–Kurokawa `(1, 37b1)` Yoshida cusp lift along a decoupled Humbert geodesic
(`H₁ = ℍ₁ × ℍ₁ ⊂ ℍ₂`)**: if the `PBlock (Fin 1) (Fin 1)` transverse Noether charge vanishes,
`yoshidaCusp37b (Z t)` factors for all time into
`cusp37b(τ₁(t)) · cusp37b(τ₂(t)) − cusp37a(τ₁(t)) · cusp37a(τ₂(t))`. -/
theorem yoshidaCusp37b_along_humbertGeodesic
    {Z : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ}
    {V : ℝ → Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℝ}
    (hZ : ∀ t, IsSiegel (Z t))
    (hg : IsCSGeodesic (fun t ↦ complexStructureOf (Z t)) V)
    (h0 : (Z 0).toBlocks₁₂ = 0)
    (hμ : transverseChargeOf (PBlock (Fin 1) (Fin 1))
      (charge (fun t ↦ complexStructureOf (Z t)) V 0) = 0)
    (t : ℝ) :
    let τ₁ : ℍ := DegreeOne.ofSiegel ⟨(Z t).toBlocks₁₁, isSiegel_toBlocks₁₁ (hZ t)⟩
    let τ₂ : ℍ := DegreeOne.ofSiegel ⟨(Z t).toBlocks₂₂, isSiegel_toBlocks₂₂ (hZ t)⟩
    yoshidaCusp37b (Z t) =
      TauTrack.S52.cusp37b τ₁ * TauTrack.S52.cusp37b τ₂ -
        TauTrack.S52.cusp37a τ₁ * TauTrack.S52.cusp37a τ₂ := by
  dsimp only
  set Z₁ : SiegelUpperHalfSpace (Fin 1) := ⟨(Z t).toBlocks₁₁, isSiegel_toBlocks₁₁ (hZ t)⟩
  set Z₂ : SiegelUpperHalfSpace (Fin 1) := ⟨(Z t).toBlocks₂₂, isSiegel_toBlocks₂₂ (hZ t)⟩
  set τ₁ : ℍ := DegreeOne.ofSiegel Z₁
  set τ₂ : ℍ := DegreeOne.ofSiegel Z₂
  have hm₁ : (Z t).toBlocks₁₁ = DegreeOne.m1 (τ₁ : ℂ) := by
    change Z₁.1 = (DegreeOne.toSiegel τ₁).1
    rw [DegreeOne.toSiegel_ofSiegel]
  have hm₂ : (Z t).toBlocks₂₂ = DegreeOne.m1 (τ₂ : ℂ) := by
    change Z₂.1 = (DegreeOne.toSiegel τ₂).1
    rw [DegreeOne.toSiegel_ofSiegel]
  have hc37a : ∀ τ : ℍ, TauTrack.S52.cusp37a τ =
      ((1 : ℂ) / 2) * (TauTrack.S52.gramC.thetaForm τ - TauTrack.S52.gramD.thetaForm τ) :=
    fun _ ↦ rfl
  have hc37b : ∀ τ : ℍ, TauTrack.S52.cusp37b τ =
      ((1 : ℂ) / 2) * (TauTrack.S52.gramA.thetaForm τ - TauTrack.S52.gramB.thetaForm τ) :=
    fun _ ↦ rfl
  rw [yoshidaCusp37b_eq,
    siegelTheta_factors_along_geodesic quatLattice37_A hZ hg h0 hμ t,
    siegelTheta_factors_along_geodesic quatLattice37_B hZ hg h0 hμ t,
    siegelTheta_factors_along_geodesic quatLattice37_C hZ hg h0 hμ t,
    siegelTheta_factors_along_geodesic quatLattice37_D hZ hg h0 hμ t,
    hm₁, hm₂]
  simp only [siegelTheta_quatLattice37_A_m1, siegelTheta_quatLattice37_B_m1,
    siegelTheta_quatLattice37_C_m1, siegelTheta_quatLattice37_D_m1, hc37a, hc37b]
  have hrel₁ := TauTrack.S52.thetaForm_add_eq τ₁
  have hrel₂ := TauTrack.S52.thetaForm_add_eq τ₂
  linear_combination
    ((1 : ℂ) / 4) * (TauTrack.S52.gramA.thetaForm τ₂ + TauTrack.S52.gramB.thetaForm τ₂) * hrel₁ +
    ((1 : ℂ) / 4) * (TauTrack.S52.gramC.thetaForm τ₁ + TauTrack.S52.gramD.thetaForm τ₁) * hrel₂

/-- **Level-`37` diagonal `37a1` Yoshida lift along an equi-diagonal Humbert geodesic (`H₁ ∩ H₄`)**:
if both `PBlock (Fin 1) (Fin 1)` and `PSwap (Fin 1)` transverse charges vanish, then
`yoshidaDiag37a (Z t) = (θ_C(τ(t)) + θ_D(τ(t))) · cusp37a(τ(t))` for all `t ∈ ℝ`. -/
theorem yoshidaDiag37a_along_equiDiagonalGeodesic
    {Z : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ}
    {V : ℝ → Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℝ}
    (hZ : ∀ t, IsSiegel (Z t))
    (hg : IsCSGeodesic (fun t ↦ complexStructureOf (Z t)) V)
    (h0 : Z 0 = fromBlocks (Z 0).toBlocks₁₁ 0 0 (Z 0).toBlocks₁₁)
    (hμB : transverseChargeOf (PBlock (Fin 1) (Fin 1))
      (charge (fun t ↦ complexStructureOf (Z t)) V 0) = 0)
    (hμS : transverseChargeOf (PSwap (Fin 1))
      (charge (fun t ↦ complexStructureOf (Z t)) V 0) = 0)
    (t : ℝ) :
    let τ : ℍ := DegreeOne.ofSiegel ⟨(Z t).toBlocks₁₁, isSiegel_toBlocks₁₁ (hZ t)⟩
    yoshidaDiag37a (Z t) =
      (TauTrack.S52.gramC.thetaForm τ + TauTrack.S52.gramD.thetaForm τ) *
        TauTrack.S52.cusp37a τ := by
  dsimp only
  have heq : Z t = fromBlocks (Z t).toBlocks₁₁ 0 0 (Z t).toBlocks₁₁ :=
    (stays_on_equiDiagonal_iff hZ hg h0).mpr ⟨hμB, hμS⟩ t
  have h0_12 : (Z 0).toBlocks₁₂ = 0 := by
    conv_lhs => rw [h0]
    simp
  have h22 : (Z t).toBlocks₂₂ = (Z t).toBlocks₁₁ := by
    conv_lhs => rw [heq]
    simp
  set Z₁ : SiegelUpperHalfSpace (Fin 1) := ⟨(Z t).toBlocks₁₁, isSiegel_toBlocks₁₁ (hZ t)⟩
  set τ : ℍ := DegreeOne.ofSiegel Z₁
  have hm₁ : (Z t).toBlocks₁₁ = DegreeOne.m1 (τ : ℂ) := by
    change Z₁.1 = (DegreeOne.toSiegel τ).1
    rw [DegreeOne.toSiegel_ofSiegel]
  have hcusp : TauTrack.S52.cusp37a τ =
      ((1 : ℂ) / 2) * (TauTrack.S52.gramC.thetaForm τ - TauTrack.S52.gramD.thetaForm τ) := by
    rw [← yoshidaDiag37a_genus1 τ, yoshidaDiag37a_eq,
      siegelTheta_quatLattice37_C_m1, siegelTheta_quatLattice37_D_m1]
  rw [yoshidaDiag37a_eq,
    siegelTheta_factors_along_geodesic quatLattice37_C hZ hg h0_12 hμB t,
    siegelTheta_factors_along_geodesic quatLattice37_D hZ hg h0_12 hμB t,
    h22, hm₁]
  simp only [siegelTheta_quatLattice37_C_m1, siegelTheta_quatLattice37_D_m1, hcusp]
  ring

end TauTrack.SiegelNoether.NoetherUnification
