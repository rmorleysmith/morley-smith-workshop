module

public import TauTrack.MassFormula.Completeness
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Minkowski's bound for left ideal classes

Let `O = latt Q.b` be an order of the definite algebra `B = ℍ[ℚ, c₁, 0, c₃]` given by a gluing `Q`
with `Q.n = 1` (the Gram matrix of `2 nrd` on `O` has determinant `q²`, e.g. a maximal order of
`B_{q,∞}`).

* `exists_mem_sq_le`: **Minkowski's convex body theorem** for a sublattice `J ⊆ O` of index `N`:
  there is `y ∈ J`, `y ≠ 0`, with `nrd(y)² ≤ (8/π²) q N`. In the coordinates `(re, imI, imJ, imK)`,
  `nrd` is the diagonal form `x₀² − c₁x₁² − c₃x₂² + c₁c₃x₃²`; the ellipsoid `nrd ≤ r²` has volume
  `π² r⁴ / (2 |c₁c₃|)` (`EuclideanSpace.volume_closedBall`, `addHaar_preimage_linearEquiv`), and the
  covolume of `J` is `N |det| = N q / (4 |c₁c₃|)` (`ZLattice.covolume_div_covolume_eq_relIndex`,
  `gramOf_eq`, `det_gramOf_glue`); Mathlib's
  `exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure` applies when
  `π² r⁴ / 2 ≥ 4 q N`.
* `exists_small_overModule`: **every left `O`-lattice class has a co-integral representative
  `K ⊇ O` with `[K : O] ≤ 8q/π²`**: for an integral `J` of index `N` in the class and `y` as above,
  `K = J y⁻¹` has `[K : O] = [J : O y] = nrd(y)² / N`.

Classical (recalled): H. Minkowski, *Geometrie der Zahlen* (1896); for quaternion orders, Voight,
*Quaternion Algebras*, §17.5 (the class set is finite) and §25.3. No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix MeasureTheory Module

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem

variable {c₁ c₃ : ℚ}

/-! ## Real coordinates -/

/-- The real coordinates `(re, imI, imJ, imK)`. -/
noncomputable def toR : ℍ[ℚ, c₁, 0, c₃] →+ (Fin 4 → ℝ) where
  toFun x := ![(x.re : ℝ), (x.imI : ℝ), (x.imJ : ℝ), (x.imK : ℝ)]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp

theorem toR_apply (x : ℍ[ℚ, c₁, 0, c₃]) :
    toR x = ![(x.re : ℝ), (x.imI : ℝ), (x.imJ : ℝ), (x.imK : ℝ)] := rfl

theorem toR_injective : Function.Injective (toR : ℍ[ℚ, c₁, 0, c₃] →+ (Fin 4 → ℝ)) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [toR_apply] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  exact QuaternionAlgebra.ext h0 h1 h2 h3

/-- The weights of `nrd` in the coordinates. -/
noncomputable def wt (c₁ c₃ : ℚ) : Fin 4 → ℝ := ![1, -(c₁ : ℝ), -(c₃ : ℝ), (c₁ : ℝ) * c₃]

theorem wt_pos (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (i : Fin 4) : 0 < wt c₁ c₃ i := by
  have h1 : (c₁ : ℝ) < 0 := by exact_mod_cast hc₁
  have h3 : (c₃ : ℝ) < 0 := by exact_mod_cast hc₃
  fin_cases i <;> simp [wt] <;> nlinarith

theorem qnrd_toR (x : ℍ[ℚ, c₁, 0, c₃]) :
    ((qnrd x : ℚ) : ℝ) = ∑ i, wt c₁ c₃ i * toR x i ^ 2 := by
  simp only [qnrd, Fin.sum_univ_four, wt, toR_apply]
  push_cast
  simp
  ring

/-- The coordinate matrix of `b`, over `ℝ`. -/
theorem of_toR (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) :
    Matrix.of (fun r ↦ toR (b r)) = (coordMat b).map (Rat.cast : ℚ → ℝ) := by
  ext i r
  fin_cases r <;> simp [toR_apply, coordMat]

theorem det_gramStd (c₁ c₃ : ℚ) : (gramStd c₁ c₃).det = c₁ ^ 2 * c₃ ^ 2 := by
  simp [gramStd, Matrix.det_diagonal, Fin.prod_univ_four]
  ring

/-- **`det(coord)² c₁² c₃² = q²/16`** for a gluing with `n = 1`. -/
theorem det_coordMat_sq {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1) :
    (coordMat Q.b).det ^ 2 * (c₁ ^ 2 * c₃ ^ 2) = (q : ℚ) ^ 2 / 16 := by
  have h := det_gramOf_glue Q
  rw [gramOf_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_gramStd, hn] at h
  linear_combination h

theorem det_toR {q : ℕ} (Q : QuatGlue q c₁ c₃) :
    (Matrix.of fun r ↦ toR (Q.b r)).det = ((coordMat Q.b).det : ℝ) := by
  have h := (Rat.castHom ℝ).map_det (coordMat Q.b)
  rw [RingHom.mapMatrix_apply] at h
  rw [of_toR]
  exact h.symm

/-- **`|det| · |c₁ c₃| = q/4`**: the covolume of `O` in the coordinates. -/
theorem abs_det_toR {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1) :
    |(Matrix.of fun r ↦ toR (Q.b r)).det| * |(c₁ : ℝ) * c₃| = q / 4 := by
  have h := det_coordMat_sq Q hn
  have h' : (|(coordMat Q.b).det| * |c₁ * c₃|) ^ 2 = ((q : ℚ) / 4) ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs, mul_pow]
    linear_combination h
  have h'' := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h'
  rw [det_toR]
  have := congrArg (Rat.cast : ℚ → ℝ) h''
  simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at this
  exact this

theorem det_toR_ne {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1) :
    (Matrix.of fun r ↦ toR (Q.b r)).det ≠ 0 := by
  intro h0
  have h := abs_det_toR Q hn
  rw [h0, abs_zero, zero_mul] at h
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast Q.hq.ne_zero
  exact hq (by linarith)

/-- **The real basis** `toR ∘ Q.b`. -/
noncomputable def realBasis {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1) :
    Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (Matrix.linearIndependent_rows_of_det_ne_zero (det_toR_ne Q hn)) (by simp)

theorem realBasis_apply {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1) (r : Fin 4) :
    realBasis Q hn r = toR (Q.b r) := by
  rw [realBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- **The lattice of `O`** in the coordinates. -/
noncomputable abbrev latR {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1) :
    Submodule ℤ (Fin 4 → ℝ) :=
  Submodule.span ℤ (Set.range (realBasis Q hn))

theorem latR_toAddSubgroup {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1) :
    (latR Q hn).toAddSubgroup = (latt Q.b).map toR := by
  ext v
  simp only [Submodule.mem_toAddSubgroup, latR, Submodule.mem_span_range_iff_exists_fun,
    AddSubgroup.mem_map, realBasis_apply]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨ofCoord Q.b c, ⟨c, rfl⟩, ?_⟩
    rw [ofCoord, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ext i
    fin_cases i <;> simp [toR_apply, zsmul_eq_mul]
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨c, ?_⟩
    rw [ofCoord, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ext i
    fin_cases i <;> simp [toR_apply, zsmul_eq_mul]

theorem covolume_latR {q : ℕ} (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1) :
    ZLattice.covolume (latR Q hn) * |(c₁ : ℝ) * c₃| = q / 4 := by
  rw [ZLattice.covolume_eq_det (latR Q hn) ((realBasis Q hn).restrictScalars ℤ)]
  have e : (Matrix.of ((↑) ∘ ((realBasis Q hn).restrictScalars ℤ))) =
      Matrix.of fun r ↦ toR (Q.b r) := by
    ext r i
    simp [Basis.restrictScalars_apply, realBasis_apply]
  rw [e, abs_det_toR Q hn]

/-! ## The ellipsoid `nrd ≤ r²` -/

/-- The diagonal map `v ↦ (d_i v_i)`. -/
noncomputable def scaleL (d : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  Matrix.toLin' (Matrix.diagonal d)

theorem scaleL_apply (d v : Fin 4 → ℝ) : scaleL d v = fun i ↦ d i * v i := by
  ext i
  simp [scaleL, Matrix.mulVec_diagonal]

/-- `√wt`. -/
noncomputable def sqw (c₁ c₃ : ℚ) : Fin 4 → ℝ := fun i ↦ √(wt c₁ c₃ i)

theorem sqw_pos (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (i : Fin 4) : 0 < sqw c₁ c₃ i :=
  Real.sqrt_pos.mpr (wt_pos hc₁ hc₃ i)

/-- The scaling `v ↦ (√wt_i v_i)` as a linear equivalence. -/
noncomputable def scaleE (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.ofLinearMap (scaleL (sqw c₁ c₃)) (scaleL (sqw c₁ c₃)⁻¹)
    (LinearMap.ext fun v ↦ by
      ext i
      simp only [LinearMap.comp_apply, scaleL_apply, Pi.inv_apply, LinearMap.id_apply]
      rw [← mul_assoc, mul_inv_cancel₀ (sqw_pos hc₁ hc₃ i).ne', one_mul])
    (LinearMap.ext fun v ↦ by
      ext i
      simp only [LinearMap.comp_apply, scaleL_apply, Pi.inv_apply, LinearMap.id_apply]
      rw [← mul_assoc, inv_mul_cancel₀ (sqw_pos hc₁ hc₃ i).ne', one_mul])

/-- `Ψ v = (√wt_i v_i)` in Euclidean space. -/
noncomputable def ellE (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) :
    (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (scaleE hc₁ hc₃).toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 4) ℝ).symm

theorem ellE_apply (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (v : Fin 4 → ℝ) (i : Fin 4) :
    ellE hc₁ hc₃ v i = sqw c₁ c₃ i * v i := by
  simp [ellE, scaleE, scaleL_apply]

theorem norm_ellE_sq (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (v : Fin 4 → ℝ) :
    ‖ellE hc₁ hc₃ v‖ ^ 2 = ∑ i, wt c₁ c₃ i * v i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ellE_apply, Real.norm_eq_abs, sq_abs, mul_pow, sqw, Real.sq_sqrt (wt_pos hc₁ hc₃ i).le]

/-- **The ellipsoid** `{v : Σ wt_i v_i² ≤ r²}`. -/
noncomputable def ellipsoid (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (r : ℝ) : Set (Fin 4 → ℝ) :=
  ellE hc₁ hc₃ ⁻¹' Metric.closedBall 0 r

theorem ellipsoid_symm (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (r : ℝ) :
    ∀ v ∈ ellipsoid hc₁ hc₃ r, -v ∈ ellipsoid hc₁ hc₃ r := by
  intro v hv
  simpa [ellipsoid] using hv

theorem ellipsoid_convex (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (r : ℝ) :
    Convex ℝ (ellipsoid hc₁ hc₃ r) :=
  (convex_closedBall 0 r).linear_preimage (ellE hc₁ hc₃).toLinearEquiv.toLinearMap

theorem ellipsoid_compact (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (r : ℝ) :
    IsCompact (ellipsoid hc₁ hc₃ r) :=
  ((ellE hc₁ hc₃).toHomeomorph.isCompact_preimage).mpr (isCompact_closedBall 0 r)

theorem det_scaleE_symm (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) :
    LinearMap.det ((scaleE hc₁ hc₃).symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      ((c₁ : ℝ) * c₃)⁻¹ := by
  have e : ((scaleE hc₁ hc₃).symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      scaleL (sqw c₁ c₃)⁻¹ := rfl
  have hA : (0 : ℝ) < c₁ * c₃ := by
    have h1 : (c₁ : ℝ) < 0 := by exact_mod_cast hc₁
    have h3 : (c₃ : ℝ) < 0 := by exact_mod_cast hc₃
    nlinarith
  have h1 : (0 : ℝ) ≤ -(c₁ : ℝ) := by
    have : (c₁ : ℝ) < 0 := by exact_mod_cast hc₁
    linarith
  have s0 : sqw c₁ c₃ 0 = 1 := by simp [sqw, wt]
  have s1 : sqw c₁ c₃ 1 = √(-(c₁ : ℝ)) := by simp [sqw, wt]
  have s2 : sqw c₁ c₃ 2 = √(-(c₃ : ℝ)) := by simp [sqw, wt]
  have s3 : sqw c₁ c₃ 3 = √((c₁ : ℝ) * c₃) := by simp [sqw, wt]
  rw [e, scaleL, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Pi.inv_apply]
  rw [s0, s1, s2, s3, inv_one, one_mul, ← mul_inv, ← mul_inv, ← Real.sqrt_mul h1,
    show -(c₁ : ℝ) * -c₃ = c₁ * c₃ by ring, Real.mul_self_sqrt hA.le]

/-- **The volume of the ellipsoid**: `π² r⁴ / (2 c₁ c₃)`. -/
theorem volume_ellipsoid (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {r : ℝ} (hr : 0 ≤ r) :
    volume (ellipsoid hc₁ hc₃ r) = ENNReal.ofReal (Real.pi ^ 2 * r ^ 4 / (2 * (c₁ * c₃))) := by
  have hA : (0 : ℝ) < c₁ * c₃ := by
    have h1 : (c₁ : ℝ) < 0 := by exact_mod_cast hc₁
    have h3 : (c₃ : ℝ) < 0 := by exact_mod_cast hc₃
    nlinarith
  have e : ellipsoid hc₁ hc₃ r =
      (scaleE hc₁ hc₃) ⁻¹' ((WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) ⁻¹'
        Metric.closedBall 0 r) := rfl
  rw [e, MeasureTheory.Measure.addHaar_preimage_linearEquiv, det_scaleE_symm,
    (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hG : Real.Gamma ((4 : ℕ) / 2 + 1) = 2 := by
    rw [show ((4 : ℕ) : ℝ) / 2 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG, abs_of_pos (inv_pos.mpr hA), ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hπ : √Real.pi ^ 4 = Real.pi ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [hπ]
  field_simp

/-! ## Minkowski's theorem for a sublattice of `O` -/

/-- **Minkowski's bound**: a sublattice `J ⊆ O` of index `N` contains `y ≠ 0` with
`nrd(y)² ≤ (8/π²) q N`. -/
theorem exists_mem_sq_le (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hn : Q.n = 1) {J : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hJ : J ≤ latt Q.b)
    (hN : J.relIndex (latt Q.b) ≠ 0) :
    ∃ y ∈ J, y ≠ 0 ∧
      ((qnrd y : ℚ) : ℝ) ^ 2 ≤ 8 * q / Real.pi ^ 2 * J.relIndex (latt Q.b) := by
  classical
  set N := J.relIndex (latt Q.b)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hA : (0 : ℝ) < c₁ * c₃ := by
    have h1 : (c₁ : ℝ) < 0 := by exact_mod_cast hc₁
    have h3 : (c₃ : ℝ) < 0 := by exact_mod_cast hc₃
    nlinarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Q.hq.pos
  -- the lattice `J` in the coordinates
  set LJ : Submodule ℤ (Fin 4 → ℝ) := (J.map toR).toIntSubmodule
  have hle : LJ ≤ latR Q hn := by
    intro v hv
    have : v ∈ (latR Q hn).toAddSubgroup := by
      rw [latR_toAddSubgroup]
      exact AddSubgroup.map_mono hJ hv
    exact this
  have hdO : DiscreteTopology (latR Q hn) := inferInstance
  have : DiscreteTopology LJ :=
    DiscreteTopology.of_subset (s := (latR Q hn : Set (Fin 4 → ℝ))) hdO hle
  have : IsZLattice ℝ LJ := by
    refine ⟨eq_top_iff.mpr ?_⟩
    rw [← (realBasis Q hn).span_eq, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    have hmem : N • Q.b r ∈ J :=
      AddSubgroup.nsmul_relIndex_mem J (basis_mem_latt Q.b r)
    have hv : (N : ℝ) • realBasis Q hn r ∈ (LJ : Set (Fin 4 → ℝ)) := by
      refine ⟨N • Q.b r, hmem, ?_⟩
      rw [map_nsmul, realBasis_apply, Nat.cast_smul_eq_nsmul]
    have : realBasis Q hn r = (N : ℝ)⁻¹ • ((N : ℝ) • realBasis Q hn r) := by
      rw [smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
  -- covolumes
  have hcov : ZLattice.covolume LJ = N * (q / (4 * (c₁ * c₃))) := by
    have h := ZLattice.covolume_div_covolume_eq_relIndex LJ (latR Q hn) hle
    have hrel : LJ.toAddSubgroup.relIndex (latR Q hn).toAddSubgroup = N := by
      rw [latR_toAddSubgroup]
      exact AddSubgroup.relIndex_map_map_of_injective J (latt Q.b) toR_injective
    rw [hrel] at h
    have hO := covolume_latR Q hn
    rw [abs_of_pos hA] at hO
    have hO' : ZLattice.covolume (latR Q hn) = q / (4 * (c₁ * c₃)) := by
      rw [eq_div_iff (by positivity)]
      linarith
    rw [div_eq_iff (ZLattice.covolume_ne_zero _ _)] at h
    rw [h, hO']
  -- a fundamental domain of `J`
  set bJ := Module.Free.chooseBasis ℤ LJ
  set F := ZSpan.fundamentalDomain (bJ.ofZLatticeBasis ℝ LJ)
  have fund : IsAddFundamentalDomain LJ F volume := ZLattice.isAddFundamentalDomain bJ volume
  have hF : volume F = ENNReal.ofReal (N * (q / (4 * (c₁ * c₃)))) := by
    rw [← hcov, ZLattice.covolume_eq_measure_fundamentalDomain LJ volume fund, measureReal_def,
      ENNReal.ofReal_toReal]
    exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  -- the ellipsoid
  set r : ℝ := √(√(8 * q * N / Real.pi ^ 2))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr4 : r ^ 4 = 8 * q * N / Real.pi ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hvol : volume F * 2 ^ finrank ℝ (Fin 4 → ℝ) ≤ volume (ellipsoid hc₁ hc₃ r) := by
    rw [hF, volume_ellipsoid hc₁ hc₃ hr, Module.finrank_fin_fun, hr4]
    have h16 : (2 : ENNReal) ^ 4 = ENNReal.ofReal (2 ^ 4) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [h16, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    field_simp
    ring
  have : DiscreteTopology LJ.toAddSubgroup := inferInstanceAs (DiscreteTopology LJ)
  have : Countable LJ.toAddSubgroup := inferInstanceAs (Countable LJ)
  obtain ⟨x, hx0, hxS⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (L := LJ.toAddSubgroup) fund (ellipsoid_symm hc₁ hc₃ r) (ellipsoid_convex hc₁ hc₃ r)
    (ellipsoid_compact hc₁ hc₃ r) hvol
  obtain ⟨y, hy, hyx⟩ := AddSubgroup.mem_map.mp x.2
  refine ⟨y, hy, ?_, ?_⟩
  · rintro rfl
    apply hx0
    ext1
    rw [← hyx, map_zero]
    rfl
  · have hn2 : ((qnrd y : ℚ) : ℝ) = ‖ellE hc₁ hc₃ (toR y)‖ ^ 2 := by
      rw [norm_ellE_sq, qnrd_toR]
    have hle' : ‖ellE hc₁ hc₃ (toR y)‖ ≤ r := by
      have : (x : Fin 4 → ℝ) ∈ ellipsoid hc₁ hc₃ r := hxS
      rw [← hyx] at this
      simpa [ellipsoid] using this
    have h0 : 0 ≤ ‖ellE hc₁ hc₃ (toR y)‖ := norm_nonneg _
    rw [hn2, ← pow_mul]
    calc ‖ellE hc₁ hc₃ (toR y)‖ ^ (2 * 2) ≤ r ^ 4 := pow_le_pow_left₀ h0 hle' 4
      _ = 8 * q / Real.pi ^ 2 * N := by rw [hr4]; ring

/-! ## Small co-integral representatives -/

theorem qnrd_natCast (t : ℕ) :
    qnrd ((((t : ℚ)) : ℍ[ℚ, c₁, 0, c₃])) = (t : ℚ) ^ 2 := by
  simp [qnrd]

/-- **Every left `O`-lattice class has a co-integral representative of index `≤ 8q/π²`.** -/
theorem exists_small_overModule (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hn : Q.n = 1) {O : Subring ℍ[ℚ, c₁, 0, c₃]} (hQ : latt Q.b = O.toAddSubgroup)
    {I : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hI : IsLeftLattice O I) :
    ∃ α, qnrd α ≠ 0 ∧ ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ 8 * q / Real.pi ^ 2 ∧
      rmul I α ∈ overModules O T := by
  obtain ⟨α₀, hα₀, T₀, hT₀, hK₀, hK₀O, hK₀T⟩ := exists_overModule hc₁ hc₃ ⟨Q, hQ⟩ hI
  set K₀ := rmul I α₀
  set t : ℍ[ℚ, c₁, 0, c₃] := (((T₀ : ℚ)) : ℍ[ℚ, c₁, 0, c₃])
  have ht : qnrd t ≠ 0 := by
    rw [qnrd_natCast]
    exact pow_ne_zero 2 (by exact_mod_cast hT₀.ne')
  have ht0 : t ≠ 0 := fun h0 ↦ ht (by rw [h0]; simp [qnrd])
  have htmul : ∀ x : ℍ[ℚ, c₁, 0, c₃], x * t = T₀ • x := fun x ↦ by
    rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
  set J := rmul K₀ t
  have hJO : J ≤ O.toAddSubgroup := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := mem_rmul.mp hz
    have := AddSubgroup.nsmul_relIndex_mem O.toAddSubgroup hk
    rw [hK₀T] at this
    rw [htmul]
    exact this
  have hJmod : ∀ o ∈ O, ∀ y ∈ J, o * y ∈ J := rmul_left_mul hK₀O t
  have htO : rmul O.toAddSubgroup t ≤ J := AddSubgroup.map_mono hK₀
  have hidx := relIndex_rmul_glue hc₁ hc₃ Q Q ht0 (by
    rw [hQ]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
    exact hJO (htO (mul_mem_rmul hx t)))
  rw [hQ] at hidx
  have hN : J.relIndex O.toAddSubgroup ≠ 0 := by
    intro h0
    have := AddSubgroup.relIndex_mul_relIndex _ _ _ htO hJO
    rw [h0, mul_zero] at this
    have h1 : (((O.toAddSubgroup.map (AddMonoidHom.mulRight t)).relIndex O.toAddSubgroup : ℕ) :
        ℚ) = 0 := by
      norm_cast
      exact this.symm
    rw [h1] at hidx
    exact (div_ne_zero (mul_ne_zero ht Q.n_pos.ne') Q.n_pos.ne') (pow_eq_zero_iff two_ne_zero |>.mp
      hidx.symm)
  obtain ⟨y, hyJ, hy0, hyle⟩ := exists_mem_sq_le hc₁ hc₃ Q hn (J := J) (by rw [hQ]; exact hJO)
    (by rw [hQ]; exact hN)
  rw [hQ] at hyle
  have hy : qnrd y ≠ 0 := qnrd_ne_zero hc₁ hc₃ hy0
  have hyO : y ∈ O := hJO hyJ
  set K := rmul J (qinv y)
  have hKI : rmul I (α₀ * t * qinv y) = K := by
    rw [← rmul_rmul, ← rmul_rmul]
  have hOK : O.toAddSubgroup ≤ K := by
    intro o ho
    refine mem_rmul.mpr ⟨o * y, hJmod o ho y hyJ, ?_⟩
    rw [mul_assoc, mul_qinv hy, mul_one]
  have hKy : rmul K y = J := by
    rw [rmul_rmul, qinv_mul hy, rmul_one]
  -- `[K : O] = [J : O y]`
  have hmap := AddSubgroup.relIndex_map_map_of_injective O.toAddSubgroup K (mulRight_injective hy)
  rw [← rmul, ← rmul, hKy] at hmap
  have hOy : rmul O.toAddSubgroup y ≤ J := by
    intro z hz
    obtain ⟨o, ho, rfl⟩ := mem_rmul.mp hz
    exact hJmod o ho y hyJ
  have hidy := relIndex_rmul_glue hc₁ hc₃ Q Q hy0 (by
    rw [hQ]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
    exact O.mul_mem hx hyO)
  rw [hQ, mul_div_assoc, div_self Q.n_pos.ne', mul_one] at hidy
  have hprod := AddSubgroup.relIndex_mul_relIndex _ _ _ hOy hJO
  set T := O.toAddSubgroup.relIndex K
  have hTN : (T : ℚ) * J.relIndex O.toAddSubgroup = qnrd y ^ 2 := by
    rw [← hidy]
    norm_cast
    rw [← hmap]
    exact hprod
  have hTpos : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hTN
      exact absurd hTN.symm (pow_ne_zero 2 hy)
    · exact h0
  refine ⟨α₀ * t * qinv y, ?_, T, hTpos, ?_, ?_⟩
  · rw [qnrd_mul, qnrd_mul, qnrd_qinv]
    exact mul_ne_zero (mul_ne_zero hα₀ ht) (inv_ne_zero hy)
  · have hNr : (0 : ℝ) < J.relIndex O.toAddSubgroup := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hTN' : (T : ℝ) * J.relIndex O.toAddSubgroup = ((qnrd y : ℚ) : ℝ) ^ 2 := by
      exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) hTN
    rw [← hTN'] at hyle
    exact le_of_mul_le_mul_right hyle hNr
  · rw [hKI]
    exact ⟨hOK, rmul_left_mul hJmod (qinv y), rfl⟩

namespace ClassList

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- **Completeness from the local count at indices `T ≤ 8p/π²`** (Minkowski). -/
theorem classOf_surjective_minkowski
    (hloc : ∀ T : ℕ, 0 < T → (T : ℝ) ≤ 8 * p / Real.pi ^ 2 →
      (overModules (C.O 0) T).encard ≤ localBound p T) :
    Function.Surjective C.classOf := by
  have hQ : latt (C.glue 0 0).b = (C.O 0).toAddSubgroup := C.latt_glue_diag 0
  refine C.classOf_surjective_of_bounded ⌊8 * (p : ℝ) / Real.pi ^ 2⌋₊ (fun I hI ↦ ?_)
    (fun T hT hTM ↦ hloc T hT ?_)
  · obtain ⟨α, hα, T, hT, hTM, hK⟩ :=
      exists_small_overModule C.hc₁ C.hc₃ (C.glue 0 0) (C.n_glue_diag 0) hQ hI
    exact ⟨α, hα, T, hT, Nat.le_floor hTM, hK⟩
  · have h0 : (0 : ℝ) ≤ 8 * p / Real.pi ^ 2 := by positivity
    exact (Nat.le_floor_iff h0).mp hTM

end ClassList

end TauTrack.MassFormula
