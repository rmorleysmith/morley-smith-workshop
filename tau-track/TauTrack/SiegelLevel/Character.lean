import TauTrack.SiegelLevel.Generation
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel

/-!
# The multiplier of the degree-`n` theta series is `χ_L(det D)`

For an even lattice `L` of rank `2k` whose level divides `N`, the character
`thetaMultiplier hL hk hN : Γ₀⁽ⁿ⁾(N) →* ℂ` of `Gamma0.lean` is identified:

`thetaMultiplier_eq_nebentypus`: `χ(γ) = χ_L(det D)` for `γ = (A B; C D) ∈ Γ₀⁽ⁿ⁾(N)`, where
`χ_L` is the quadratic nebentypus of `L` (TauCeti's `ZLattice.IsEven.nebentypus`), and hence

`siegelTheta_smul_eq_nebentypus`:
**`Θ_L(γ·Z) = χ_L(det D) · det(CZ + D)^k · Θ_L(Z)` for every `γ ∈ Γ₀⁽ⁿ⁾(N)` and `Z ∈ ℍ_n`.**

## Proof

Both sides are homomorphisms `Γ₀⁽ⁿ⁾(N) → ℂ` (`det D` is multiplicative modulo `N` on
`Γ₀⁽ⁿ⁾(N)`, `detDHom`), so it is enough to compare them on the generators of
`Gamma0_eq_genSubgroup`:

* `gT S`: the Weil operator multiplies by a phase that is `1` at `0`; both sides are `1`.
* `gU U V`: the Weil operator is `det(V)^k` times a substitution; `χ_L(±1) = (±1)^k`.
* `gL (N S)`: the Weil operator is `F ∘ T(−N S) ∘ F⁻¹`, and `T(−N S)` is the identity because
  `N` kills the quadratic form of the discriminant module; both sides are `1`.
* `dEmb σ`, `σ ∈ Γ₀(N)ⁿ`: on diagonal matrices `Z = diag(τ)` the theta series is the product
  `∏ ϑ_L(τ_i)`, and the degree-one law (Hecke–Schoeneberg, TauCeti's
  `ZLattice.IsEven.thetaSeries_slash_of_mem_Gamma0`) gives `∏ χ_L(d_i)`; the multiplier is read
  off at `Z = i·1`, where the theta series does not vanish.

The degree-one law is the only input on Gauss sums.
-/

open Matrix Complex Module
open scoped Real RealInnerProductSpace MatrixGroups ModularForm UpperHalfPlane

namespace TauTrack.SiegelLevel

open TauCeti FiniteQuadraticModule ZLattice
open TauTrack.Braiding TauTrack.Braiding.SiegelMetaplecticTower
open TauTrack.Siegel TauTrack.Siegel.Generation

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## `det D` modulo `N` -/

theorem toBlocks₂₂_mul (X Y : Matrix (n ⊕ n) (n ⊕ n) ℤ) :
    (X * Y).toBlocks₂₂ = X.toBlocks₂₁ * Y.toBlocks₁₂ + X.toBlocks₂₂ * Y.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₂, toBlocks₂₁, toBlocks₁₂, Matrix.mul_apply, Fintype.sum_sum_type]

/-- The determinant of the lower-right block. -/
def dDet (γ : symplecticGroup n ℤ) : ℤ := γ.1.toBlocks₂₂.det

theorem dDet_gT (S : Matrix n n ℤ) (hS : S.IsSymm) : dDet (gT S hS) = 1 := by
  change (fromBlocks 1 S 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℤ).toBlocks₂₂.det = 1
  rw [toBlocks_fromBlocks₂₂, det_one]

theorem dDet_gU {U V : Matrix n n ℤ} (hVU : V * U = 1) : dDet (gU U V hVU) = V.det := by
  change (fromBlocks U 0 0 Vᵀ : Matrix (n ⊕ n) (n ⊕ n) ℤ).toBlocks₂₂.det = _
  rw [toBlocks_fromBlocks₂₂, det_transpose]

theorem dDet_gL (S : Matrix n n ℤ) (hS : S.IsSymm) : dDet (gL S hS) = 1 := by
  change (fromBlocks 1 0 S 1 : Matrix (n ⊕ n) (n ⊕ n) ℤ).toBlocks₂₂.det = 1
  rw [toBlocks_fromBlocks₂₂, det_one]

theorem dDet_dEmb (σ : n → SL(2, ℤ)) : dDet (dEmb σ) = ∏ i, σ i 1 1 := by
  rw [dDet, dEmb_val, toBlocks_fromBlocks₂₂, det_diagonal]

/-- **`det D` is multiplicative modulo `M` on `Γ₀⁽ⁿ⁾(M)`.** -/
def detDHom (n : Type*) [Fintype n] [DecidableEq n] (M : ℕ) : Gamma0 n M →* ZMod M where
  toFun γ := (dDet (γ : symplecticGroup n ℤ) : ℤ)
  map_one' := by
    have h : dDet (1 : symplecticGroup n ℤ) = 1 := by
      change (1 : Matrix (n ⊕ n) (n ⊕ n) ℤ).toBlocks₂₂.det = 1
      rw [← fromBlocks_one, toBlocks_fromBlocks₂₂, det_one]
    rw [Subgroup.coe_one, h, Int.cast_one]
  map_mul' γ δ := by
    have hC : (Int.castRingHom (ZMod M)).mapMatrix (γ : symplecticGroup n ℤ).1.toBlocks₂₁ = 0 := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, eq_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (γ.2 i j)
    change (Int.castRingHom (ZMod M)) ((γ * δ : Gamma0 n M) : symplecticGroup n ℤ).1.toBlocks₂₂.det =
      (Int.castRingHom (ZMod M)) (γ : symplecticGroup n ℤ).1.toBlocks₂₂.det *
        (Int.castRingHom (ZMod M)) (δ : symplecticGroup n ℤ).1.toBlocks₂₂.det
    rw [RingHom.map_det, RingHom.map_det, RingHom.map_det, ← det_mul, Subgroup.coe_mul,
      Submonoid.coe_mul, toBlocks₂₂_mul, map_add, map_mul, map_mul, hC, zero_mul, zero_add]

theorem detDHom_apply (M : ℕ) (γ : Gamma0 n M) :
    detDHom n M γ = (dDet (γ : symplecticGroup n ℤ) : ℤ) := rfl

/-! ## Diagonal points -/

/-- The diagonal point `diag(τ_1, …, τ_n)` of the Siegel upper half-space. -/
noncomputable def dPoint (τ : n → ℍ) : SiegelUpperHalfSpace n :=
  ⟨diagonal fun i ↦ (τ i : ℂ), isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im, posDef_diagonal_iff]
    exact fun i ↦ (τ i).im_pos⟩

theorem dPoint_val (τ : n → ℍ) : (dPoint τ).1 = diagonal fun i ↦ (τ i : ℂ) := rfl

theorem dPoint_I :
    (dPoint fun _ : n ↦ UpperHalfPlane.I).1 = (Complex.I : ℂ) • (1 : Matrix n n ℂ) := by
  rw [dPoint_val, ← diagonal_one, ← diagonal_smul]
  congr 1
  funext i
  simp [UpperHalfPlane.coe_I]

theorem ci_diagonal (d : n → ℤ) : ci (diagonal d) = diagonal fun i ↦ (d i : ℂ) := by
  rw [ci, diagonal_map Int.cast_zero]

theorem den_ofInt (γ : symplecticGroup n ℤ) (Z : Matrix n n ℂ) :
    den (ofInt γ).1 Z = ci γ.1.toBlocks₂₁ * Z + ci γ.1.toBlocks₂₂ := by
  rw [den, ← cx_map_castRingHom, ← cx_map_castRingHom]
  rfl

theorem num_ofInt (γ : symplecticGroup n ℤ) (Z : Matrix n n ℂ) :
    Siegel.num (ofInt γ).1 Z = ci γ.1.toBlocks₁₁ * Z + ci γ.1.toBlocks₁₂ := by
  rw [Siegel.num, ← cx_map_castRingHom, ← cx_map_castRingHom]
  rfl

theorem j_dEmb (σ : n → SL(2, ℤ)) (τ : n → ℍ) :
    j (ofInt (dEmb σ)).1 (dPoint τ).1 = ∏ i, ((σ i 1 0 : ℂ) * τ i + (σ i 1 1 : ℂ)) := by
  rw [j, den_ofInt, dPoint_val, dEmb_val, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    ci_diagonal, ci_diagonal, diagonal_mul_diagonal, diagonal_add, det_diagonal]

theorem dEmb_smul_dPoint (σ : n → SL(2, ℤ)) (τ : n → ℍ) :
    ofInt (dEmb σ) • dPoint τ = dPoint fun i ↦ σ i • τ i := by
  apply Subtype.ext
  rw [smul_val, dPoint_val, dPoint_val]
  have hd : ∀ i, (σ i 1 0 : ℂ) * τ i + (σ i 1 1 : ℂ) ≠ 0 := fun i ↦ by
    have h := UpperHalfPlane.denom_ne_zero (σ i : GL (Fin 2) ℝ) (τ i)
    rwa [ModularGroup.denom_apply] at h
  have hinv : (diagonal fun i ↦ (σ i 1 0 : ℂ) * τ i + (σ i 1 1 : ℂ))⁻¹ =
      diagonal fun i ↦ ((σ i 1 0 : ℂ) * τ i + (σ i 1 1 : ℂ))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i)
  rw [act, num_ofInt, den_ofInt, dEmb_val, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp only [ci_diagonal, diagonal_mul_diagonal, diagonal_add]
  rw [hinv, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [div_eq_mul_inv]

/-! ## The theta series on diagonal points -/

section Theta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem thetaTerm_diagonal {L : Submodule ℤ E} (x : n → L) (d : n → ℂ) :
    thetaTerm x (diagonal d) = ∏ i, cexp (π * Complex.I * (‖(x i : E)‖ ^ 2 : ℝ) * d i) := by
  rw [thetaTerm, ← Complex.exp_sum]
  congr 1
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, cx, Matrix.map_apply, gramL_apply,
    real_inner_self_eq_norm_sq]
  ring

/-- **The theta series of degree `n` at a diagonal point is the product of the theta series of
degree one**: `Θ_L(diag(τ)) = ∏ ϑ_L(τ_i)`. -/
theorem siegelTheta_dPoint (L : Submodule ℤ E) [DiscreteTopology L] (τ : n → ℍ) :
    siegelTheta L (dPoint τ).1 = ∏ i, thetaSeries L (τ i) := by
  rw [dPoint_val, siegelTheta]
  simp only [thetaTerm_diagonal, thetaSeries_apply]
  have h := TauCeti.prod_tsum_of_summable_norm (R := ℂ)
    (f := fun (i : n) (v : L) ↦ cexp (π * Complex.I * (‖(v : E)‖ ^ 2 : ℝ) * (τ i : ℂ)))
    (fun i ↦ by simpa using summable_norm_thetaCoset L 0 (τ i))
  exact h.symm

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- The degree-one law on `Γ₀(level L)` (Hecke–Schoeneberg, from TauCeti), pointwise. -/
theorem thetaSeries_smul_of_dvd (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {σ : SL(2, ℤ)}
    (hσ : (level L : ℤ) ∣ σ 1 0) (τ : ℍ) :
    thetaSeries L (σ • τ) =
      hL.nebentypus ℂ ⟨k, by omega⟩ ((σ 1 1 : ℤ) : ZMod (level L)) *
        ((σ 1 0 : ℂ) * τ + (σ 1 1 : ℂ)) ^ k * thetaSeries L τ := by
  have hA : σ ∈ CongruenceSubgroup.Gamma0 (level L) :=
    CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr hσ
  have h := congrFun (hL.thetaSeries_slash_of_mem_Gamma0 hk hA) τ
  have hd : UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg, zpow_natCast,
    mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hd), ModularGroup.denom_apply] at h
  rw [h]
  ring

/-- **The law of the theta series under `Γ₀(N)ⁿ` on diagonal points.** -/
theorem siegelTheta_dEmb_dPoint (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    {σ : n → SL(2, ℤ)} (hσ : ∀ i, (level L : ℤ) ∣ σ i 1 0) (τ : n → ℍ) :
    siegelTheta L (ofInt (dEmb σ) • dPoint τ).1 =
      (∏ i, hL.nebentypus ℂ ⟨k, by omega⟩ ((σ i 1 1 : ℤ) : ZMod (level L))) *
        j (ofInt (dEmb σ)).1 (dPoint τ).1 ^ k * siegelTheta L (dPoint τ).1 := by
  rw [dEmb_smul_dPoint, siegelTheta_dPoint, siegelTheta_dPoint, j_dEmb, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ thetaSeries_smul_of_dvd hL hk (hσ i) (τ i)

/-! ## The multiplier on the generators -/

/-- The multiplier is read off from a Weil operator at the evaluation at `0`. -/
theorem thetaMultiplier_eq_of_isWeilOperator (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    {N : ℕ} (hN : level L ∣ N) (γ : Gamma0 n N)
    {R : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ)}
    (hR : IsWeilOperator hL k (γ : symplecticGroup n ℤ) R) {c : ℂ}
    (hc : ∀ f : (n → latticeModule hL) → ℂ, R f 0 = c * f 0) :
    thetaMultiplier hL hk hN γ = c :=
  thetaMultiplier_eq hL hk hN γ fun Z ↦ by
    have h := congrFun (hR.theta Z) 0
    rw [siegelThetaVec_zero, Pi.smul_apply, smul_eq_mul, hc, siegelThetaVec_zero] at h
    rw [h]
    ring

/-- The multiplier is read off at `Z = i·1`. -/
theorem thetaMultiplier_eq_of_I (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    {N : ℕ} (hN : level L ∣ N) (γ : Gamma0 n N) {c : ℂ}
    (h : siegelTheta L (ofInt (γ : symplecticGroup n ℤ) • iPoint n).1 =
      c * j (ofInt (γ : symplecticGroup n ℤ)).1 (iPoint n).1 ^ k * siegelTheta L (iPoint n).1) :
    thetaMultiplier hL hk hN γ = c := by
  have h1 := (siegelTheta_smul_of_mem_Gamma0 hL hk hN γ (iPoint n)).symm.trans h
  have hj : j (ofInt (γ : symplecticGroup n ℤ)).1 (iPoint n).1 ^ k ≠ 0 :=
    pow_ne_zero _ (j_ne_zero (ofInt (γ : symplecticGroup n ℤ)).2 (iPoint n).2)
  exact mul_right_cancel₀ hj (mul_right_cancel₀ (siegelTheta_iPoint_ne_zero L) h1)

theorem thetaMultiplier_gT (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (S : Matrix n n ℤ) (hS : S.IsSymm) :
    thetaMultiplier hL hk hN ⟨gT S hS, gT_mem_Gamma0 N S hS⟩ = 1 :=
  thetaMultiplier_eq_of_isWeilOperator hL hk hN ⟨gT S hS, gT_mem_Gamma0 N S hS⟩
    (isWeilOperator_gT hL k S hS) fun f ↦ by
    have h := expCircle_weilTPhase_clsT hL hS (0 : n → dual L)
    rw [clsT_zero, ip_zero_left] at h
    rw [weilTSiegel_apply, h]
    simp

theorem thetaMultiplier_gU (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) {U V : Matrix n n ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    thetaMultiplier hL hk hN ⟨gU U V hVU, gU_mem_Gamma0 N hVU⟩ = (V.det : ℂ) ^ k :=
  thetaMultiplier_eq_of_isWeilOperator hL hk hN ⟨gU U V hVU, gU_mem_Gamma0 N hVU⟩
    (isWeilOperator_gU hL k hUV hVU) fun f ↦ by
    have h0 : tupleAct (0 : n → latticeModule hL) U = 0 := by
      funext j
      simp [tupleAct]
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, weilUSiegel_apply, h0]

/-- **`T(S)` is the identity on `ℂ[Aⁿ]` when the entries of `S` are divisible by a multiple of
the level.** -/
theorem weilTSiegel_eq_id_of_dvd (hL : IsEven L) {N : ℕ} (hN : level L ∣ N)
    {S : Matrix n n ℤ} (hS : S.IsSymm) (hdvd : ∀ i j, (N : ℤ) ∣ S i j) :
    weilTSiegel (latticeModule hL) S = LinearMap.id := by
  refine LinearMap.ext fun f ↦ funext fun a ↦ ?_
  obtain ⟨w, rfl⟩ := clsT_surjective hL a
  obtain ⟨r, hr⟩ := exists_ip_mv_eq_two_mul hN hS hdvd w
  have h : (π : ℂ) * I * ((2 * r : ℝ) : ℂ) = (r : ℤ) * (2 * π * I) := by
    push_cast
    ring
  rw [weilTSiegel_apply, expCircle_weilTPhase_clsT hL hS w, hr, h,
    Complex.exp_int_mul_two_pi_mul_I, one_mul, LinearMap.id_apply]

theorem gL_eq (S : Matrix n n ℤ) (hS : S.IsSymm) :
    gL S hS = gJ * gT (-S) hS.neg * gJ⁻¹ := by
  have h : gJ * gT (-S) hS.neg = gL S hS * gJ := by
    apply Subtype.ext
    simp [gJ, gT, gL, fromBlocks_multiply]
  exact eq_mul_inv_of_mul_eq h.symm

/-- The identity is a Weil operator of `gL (N S)`. -/
theorem isWeilOperator_gL (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (S : Matrix n n ℤ) (hS : S.IsSymm) :
    IsWeilOperator hL k (gL ((N : ℤ) • S) (hS.smul _)) LinearMap.id := by
  have hJ := isWeilOperator_gJ (n := n) hL hk
  obtain ⟨R', h1, h2⟩ := hJ.inv
  have hT := isWeilOperator_gT hL k (-((N : ℤ) • S)) (hS.smul _).neg
  rw [weilTSiegel_eq_id_of_dvd hL hN (hS.smul _).neg fun i j ↦ by
    rw [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    exact (dvd_neg).mpr (dvd_mul_right _ _)] at hT
  have h := (hJ.mul hT).mul (hJ.inv_mem h1 h2)
  rw [LinearMap.comp_id, h1, ← gL_eq] at h
  exact h

theorem thetaMultiplier_gL (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (S : Matrix n n ℤ) (hS : S.IsSymm) :
    thetaMultiplier hL hk hN ⟨gL ((N : ℤ) • S) (hS.smul _), gL_mem_Gamma0 N S hS⟩ = 1 :=
  thetaMultiplier_eq_of_isWeilOperator hL hk hN ⟨_, gL_mem_Gamma0 N S hS⟩
    (isWeilOperator_gL hL hk hN S hS) fun f ↦ by
    rw [LinearMap.id_apply, one_mul]

theorem thetaMultiplier_dEmb (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) {σ : n → SL(2, ℤ)} (hσ : ∀ i, (N : ℤ) ∣ σ i 1 0) :
    thetaMultiplier hL hk hN ⟨dEmb σ, dEmb_mem_Gamma0 hσ⟩ =
      ∏ i, hL.nebentypus ℂ ⟨k, by omega⟩ ((σ i 1 1 : ℤ) : ZMod (level L)) := by
  refine thetaMultiplier_eq_of_I hL hk hN ⟨dEmb σ, dEmb_mem_Gamma0 hσ⟩ ?_
  have hI : iPoint n = dPoint fun _ ↦ UpperHalfPlane.I := Subtype.ext dPoint_I.symm
  rw [hI]
  exact siegelTheta_dEmb_dPoint hL hk
    (fun i ↦ (Int.natCast_dvd_natCast.mpr hN).trans (hσ i)) _

/-! ## The multiplier is `χ_L(det D)` -/

/-- The character `γ ↦ χ_L(det D)` of `Γ₀⁽ⁿ⁾(N)`, for `N` a multiple of the level. -/
noncomputable def nebentypusChar (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) : Gamma0 n N →* ℂ :=
  (hL.nebentypus ℂ ⟨k, by omega⟩).toMonoidHom.comp
    ((detDHom n (level L)).comp (Subgroup.inclusion (Gamma0_mono hN)))

theorem nebentypusChar_apply (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (γ : Gamma0 n N) :
    nebentypusChar hL hk hN γ =
      hL.nebentypus ℂ ⟨k, by omega⟩ ((dDet (γ : symplecticGroup n ℤ) : ℤ) : ZMod (level L)) :=
  rfl

theorem map_inv_of_hom {G : Type*} [Group G] (f : G →* ℂ) (g : G) : f g⁻¹ = (f g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])

/-- **The multiplier of the degree-`n` theta series is `χ_L(det D)`.** -/
theorem thetaMultiplier_eq_nebentypusChar (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) :
    thetaMultiplier (n := n) hL hk hN = nebentypusChar hL hk hN := by
  have key : ∀ γ : symplecticGroup n ℤ, γ ∈ genSubgroup n N → ∀ h : γ ∈ Gamma0 n N,
      thetaMultiplier hL hk hN ⟨γ, h⟩ = nebentypusChar hL hk hN ⟨γ, h⟩ := by
    intro γ hγ
    induction hγ using Subgroup.closure_induction with
    | mem γ hγ =>
      intro h
      rw [nebentypusChar_apply]
      rcases hγ with ⟨S, hS, rfl⟩ | ⟨U, V, hVU, hUV, rfl⟩ | ⟨S, hS, rfl⟩ | ⟨σ, hσ, rfl⟩
      · rw [thetaMultiplier_gT hL hk hN S hS, dDet_gT, Int.cast_one, map_one]
      · rw [thetaMultiplier_gU hL hk hN hUV hVU, dDet_gU]
        have hu : IsUnit V.det := IsUnit.of_mul_eq_one _ (by rw [← det_mul, hVU, det_one])
        rcases Int.isUnit_iff.mp hu with h1 | h1
        · rw [h1, Int.cast_one, Int.cast_one, one_pow, map_one]
        · rw [h1, Int.cast_neg, Int.cast_one, Int.cast_neg, Int.cast_one]
          exact (hL.nebentypus_neg_one (R := ℂ) _ hk).symm
      · rw [thetaMultiplier_gL hL hk hN S hS, dDet_gL, Int.cast_one, map_one]
      · rw [thetaMultiplier_dEmb hL hk hN hσ, dDet_dEmb, Int.cast_prod, map_prod]
    | one =>
      intro h
      exact (map_one _).trans (map_one _).symm
    | mul x y hx hy ihx ihy =>
      intro h
      have hx' := genSubgroup_le_Gamma0 N hx
      have hy' := genSubgroup_le_Gamma0 N hy
      have e : (⟨x * y, h⟩ : Gamma0 n N) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [e, map_mul, map_mul, ihx hx', ihy hy']
    | inv x hx ih =>
      intro h
      have hx' := genSubgroup_le_Gamma0 N hx
      have e : (⟨x⁻¹, h⟩ : Gamma0 n N) = (⟨x, hx'⟩ : Gamma0 n N)⁻¹ := rfl
      rw [e, map_inv_of_hom, map_inv_of_hom, ih hx']
  refine MonoidHom.ext fun γ ↦ ?_
  exact key γ.1 (Gamma0_eq_genSubgroup n N ▸ γ.2) γ.2

theorem thetaMultiplier_eq_nebentypus (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (γ : Gamma0 n N) :
    thetaMultiplier hL hk hN γ =
      hL.nebentypus ℂ ⟨k, by omega⟩ ((dDet (γ : symplecticGroup n ℤ) : ℤ) : ZMod (level L)) := by
  rw [thetaMultiplier_eq_nebentypusChar, nebentypusChar_apply]

/-- **Modularity of the theta series of degree `n` on `Γ₀⁽ⁿ⁾(N)` with nebentypus.** For an even
lattice `L` of rank `2k` and level dividing `N`, and `γ = (A B; C D) ∈ Γ₀⁽ⁿ⁾(N)`,

`Θ_L(γ·Z) = χ_L(det D) · det(CZ + D)^k · Θ_L(Z)` for every `Z ∈ ℍ_n`,

with `χ_L` the quadratic nebentypus of `L` modulo its level. -/
theorem siegelTheta_smul_eq_nebentypus (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (γ : Gamma0 n N) (Z : SiegelUpperHalfSpace n) :
    siegelTheta L (ofInt (γ : symplecticGroup n ℤ) • Z).1 =
      hL.nebentypus ℂ ⟨k, by omega⟩ ((dDet (γ : symplecticGroup n ℤ) : ℤ) : ZMod (level L)) *
        j (ofInt (γ : symplecticGroup n ℤ)).1 Z.1 ^ k * siegelTheta L Z.1 := by
  rw [← thetaMultiplier_eq_nebentypus hL hk hN γ]
  exact siegelTheta_smul_of_mem_Gamma0 hL hk hN γ Z

end Theta

end TauTrack.SiegelLevel
