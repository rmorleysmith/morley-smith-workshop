import TauTrack.Braiding.HalfIntegralBridge
import TauTrack.Siegel.DualPair
import TauTrack.Siegel.TunnellSeries
import TauTrack.GrossZagier.GrossPoints11
import TauTrack.GrossZagier.GrossPoints37

/-!
# S86 Bridge 2: Metaplectic-to-Shimura Factorization, Howe Dual Pairs, and Ternary Realizations

`HalfIntegralBridge` descended the weight-`k/2` metaplectic slash action on `Mp₂(ℤ)` to Shimura's
`HalfIntegralLaw 4` only when `(2 : ℤ) • x = 0` on the discriminant module `A = L^∨ / L`. Here we
upgrade the descent to **every even Euclidean lattice `L` of arbitrary rank `m` (odd or even) and
arbitrary discriminant module `A = latticeModule hEven` across all of `Γ₀(4)`**, intertwine it with
the orthogonal partner of the `(O(V), Mp₂(ℤ))` Howe dual pair, and realize Tunnell's (`N = 32`)
and Gross's (`N = 11, 37`) ternary quadratic forms as genuine metaplectic weight-`3/2` (`σ = 3`)
theta vectors.

## Main results

1. **Canonical `Mp₂(ℤ) → Γ₀(4)` Weil-to-Shimura factorization (`rhoShimura`)**:
   * `mAut_pow_eight`, `mAut_s_pow_four`: `(mAut 1 g τ)⁸ = (c τ + d)⁻⁴` for all `g ∈ Mp₂(ℤ)` with
     `γ = toSL g = (a b; c d)`, and `mAut 1 (s⁴) τ = -1`.
   * `thetaAutomorphy_mul_mAut_pow_eight`, `shimuraPhase`: for `g ∈ toSL⁻¹(Γ₀(4))`, the product
     `thetaAutomorphy (toSL g) τ * mAut 1 g τ` is an 8th root of unity independent of `τ ∈ ℍ`,
     giving a character `shimuraPhase : (Gamma0 4).comap toSL →* ℂˣ` with
     `shimuraPhase ⟨s⁴, _⟩ = -1`.
   * `shimuraPhase_pow_smul_weilRep_s_pow_four`: parity cancellation `(-1)^m • (-1)^m = 1` on the
     kernel `{1, s⁴}` of `toSL : Mp₂(ℤ) → SL(2, ℤ)` for every even lattice of any rank `m`.
   * `rhoShimura`, `thetaVec_smul_gamma0`: canonical descent to a genuine representation
     `Γ₀(4) →* (End_ℂ ℂ[L^∨/L])ˣ` satisfying
     `Θ_L(γ • τ) = j(γ, τ)^m • ρ_Shimura(γ)(Θ_L(τ))` for all `γ ∈ Γ₀(4)`, plus scalar
     `HalfIntegralLaw` descent and explicit evaluations at `-1`, `T`, and `U_{4N} = (1 0; 4N 1)`.

2. **Howe dual pair `(O(V), Mp₂(ℤ))` intertwining**:
   * `howeDualPair_genus1`: genus-`1` symplectic embedding connecting `Siegel.kronecker_preserves`
     and `Siegel.kronecker_one_commute` to `Mp₂(ℤ)` via `toSL`.
   * `howeLatticeIsometry`, `howeLatticeIsometry_intertwines_weilRep`,
     `howeLatticeIsometry_intertwines_rhoShimura`, `thetaVec_howeLatticeIsometry`: any orthogonal
     isometry `U : E₁ ≃ₗᵢ[ℝ] E₂` carrying `L₁` onto `L₂` induces a quadratic-module isometry
     `latticeModule hEven₁ ≃ latticeModule hEven₂` intertwining `weilRep` on `Mp₂(ℤ)`,
     `rhoShimura` on `Γ₀(4)`, and `thetaVec`.

3. **Weight-`3/2` (`σ = 3 ∈ ZMod 8`) metaplectic realizations of Tunnell and Gross ternary forms**:
   * Explicit rank-3 even lattices in `EuclideanSpace ℝ (Fin 3)` for Tunnell's forms
     `2(x² + 2y² + 8z²)`, `2(x² + 2y² + 32z²)`, Gross's level-`11` forms `2 · S1`, `2 · S2`, and
     Gross's level-`37` forms `2 · SA`, `2 · SC`, each proved genuinely metaplectic with central
     charge `gaussSign = 3 : ZMod 8`, exact `0`-component `q`-series, and weight-`3/2`
     transformation on `Γ₀(4)` via `rhoShimura`.
-/

open Complex Module Function
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Real UpperHalfPlane Kronecker Pointwise RealInnerProductSpace

namespace TauTrack.Braiding.MetaplecticHoweBridge

open TauCeti FiniteQuadraticModule ZLattice CongruenceSubgroup
open TauTrack.Braiding.WeilOwn
open TauTrack.Braiding.Metaplectic
open TauTrack.Braiding.HalfIntegralBridge

/-! ## 1. Canonical `Mp₂(ℤ) → Γ₀(4)` Metaplectic-to-Shimura Factorization -/

section ShimuraFactorization

/-- For `γ₁, γ₂ ∈ SL(2, ℤ)` and `τ ∈ ℍ`, the linear automorphy factor `c τ + d` satisfies the
cocycle identity. -/
private theorem sl_denom_mul (γ₁ γ₂ : SL(2, ℤ)) (τ : ℍ) :
    (((γ₁ * γ₂) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((γ₁ * γ₂) 1 1 : ℤ) : ℂ) =
      (((γ₁ 1 0 : ℤ) : ℂ) * ((γ₂ • τ : ℍ) : ℂ) + ((γ₁ 1 1 : ℤ) : ℂ)) *
        (((γ₂ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ₂ 1 1 : ℤ) : ℂ)) := by
  have h := Matrix.SpecialLinearGroup.denom_mapGL_mul γ₁ γ₂ τ
  simpa only [ModularGroup.denom_mapGL] using h

/-- For every `γ ∈ SL(2, ℤ)` and `τ ∈ ℍ`, `c τ + d ≠ 0`. -/
private theorem sl_denom_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ≠ 0 := by
  simpa only [ModularGroup.denom_mapGL] using
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ

/-- **Eighth-power law of the metaplectic automorphy factor**: for every `g ∈ Mp₂(ℤ)` with
`γ = toSL g`, `(mAut 1 g τ)⁸ = (c τ + d)⁻⁴` on `ℍ`. -/
theorem mAut_pow_eight (g : Mp2Z) (τ : ℍ) :
    mAut 1 g τ ^ 8 = ((((toSL g 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((toSL g 1 1 : ℤ) : ℂ))⁻¹) ^ 4 := by
  refine mp_induction
    (P := fun g ↦ ∀ τ : ℍ,
      mAut 1 g τ ^ 8 = ((((toSL g 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((toSL g 1 1 : ℤ) : ℂ))⁻¹) ^ 4)
    ?_ ?_ ?_ ?_ g τ
  · intro τ
    simp [mAut_one]
  · intro τ
    rw [mAut_s, pow_one, inv_pow, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, halfPow_sq, toSL_s]
    simp [ModularGroup.coe_S, inv_pow]
  · intro τ
    rw [mAut_r, pow_one, inv_pow, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, halfPow_sq, toSL_r]
    simp [TauCeti.ModularGroup.coe_R, inv_pow]
  · intro a b ha hb τ
    rw [mAut_mul, mul_pow, hb τ, ha (toSL b • τ), map_mul, sl_denom_mul, mul_inv, mul_pow,
      mul_comm]

/-- On `s²` (lifting `-1 ∈ SL(2, ℤ)`), the weight-`1/2` metaplectic automorphy factor is `-i`. -/
theorem mAut_s_sq (τ : ℍ) : mAut 1 (s ^ 2) τ = -I := by
  rw [sq, mAut_mul, mAut_s, mAut_s, pow_one, pow_one, toSL_s, ← mul_inv, halfPow_mul_halfPow_S,
    inv_I]

/-- **On the nontrivial central kernel element `s⁴`, `mAut 1 (s⁴) τ = -1`.** -/
theorem mAut_s_pow_four (τ : ℍ) : mAut 1 (s ^ 4) τ = -1 := by
  have hs2 : toSL (s ^ 2) = -1 := by
    rw [map_pow, toSL_s, sq, ModularGroup.S_mul_S_eq]
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, mAut_mul, hs2, ModularGroup.SL_neg_smul, one_smul,
    mAut_s_sq, mul_neg, neg_mul, neg_neg, I_mul_I]

/-- On the translation generator `t = s⁻¹ r` (lifting `T`), `mAut 1 t τ = 1`. -/
theorem mAut_t (τ : ℍ) : mAut 1 t τ = 1 := by
  have hr : mAut 1 r τ = mAut 1 t τ * mAut 1 s (toSL t • τ) := by
    rw [← mAut_mul, ← r_eq_s_mul_t]
  rw [toSL_t, UpperHalfPlane.modular_T_smul, mAut_r, mAut_s, pow_one, pow_one,
    UpperHalfPlane.coe_vadd] at hr
  have h1 : ((1 : ℝ) : ℂ) + (τ : ℂ) = (τ : ℂ) + 1 := by push_cast; ring
  rw [h1] at hr
  have hne : (halfPow ((τ : ℂ) + 1))⁻¹ ≠ 0 := inv_ne_zero (halfPow_ne_zero (im_add_one_pos τ))
  exact mul_right_cancel₀ hne (by rw [one_mul]; exact hr.symm)

/-- The Shimura theta multiplier square law on `Γ₀(4)` written with `kroneckerSym (-4)`. -/
theorem thetaAutomorphy_sq_kroneckerSym_neg_four {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    thetaAutomorphy γ τ ^ 2 =
      (kroneckerSym (-4) (γ 1 1) : ℂ) * (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) := by
  have hd : Odd (γ 1 1) := CongruenceSubgroup.odd_apply_one_one_of_mem_Gamma0 (by decide) hγ
  have hcop : (2 : ℤ).gcd (γ 1 1) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_two_left.mpr hd)
  have hk : kroneckerSym (-4) (γ 1 1) = kroneckerSym (-1) (γ 1 1) := by
    rw [show (-4 : ℤ) = (-1) * 2 ^ 2 by norm_num, kroneckerSym_mul_sq two_ne_zero hcop]
  rw [hk, thetaAutomorphy_sq_eq_kroneckerSym_mul hγ τ]

/-- **Product eighth-power law on `toSL⁻¹(Γ₀(4))`**: for every `g ∈ Mp₂(ℤ)` projecting into
`Γ₀(4)`, `thetaAutomorphy (toSL g) τ * mAut 1 g τ` is an 8th root of unity. -/
theorem thetaAutomorphy_mul_mAut_pow_eight {g : Mp2Z} (hg : toSL g ∈ Gamma0 4) (τ : ℍ) :
    (thetaAutomorphy (toSL g) τ * mAut 1 g τ) ^ 8 = 1 := by
  set γ := toSL g
  have hκ : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one (by simp)
  have hj4 : thetaAutomorphy γ τ ^ 4 =
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, thetaAutomorphy_sq_eq_kroneckerSym_mul hg τ,
      mul_pow, hκ, one_mul]
  have hj8 : thetaAutomorphy γ τ ^ 8 =
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 4 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, hj4, ← pow_mul]
  rw [mul_pow, hj8, mAut_pow_eight, ← mul_pow, mul_inv_cancel₀ (sl_denom_ne_zero γ τ), one_pow]

/-- Continuity of `mAut 1 g : ℍ → ℂ` for every `g ∈ Mp₂(ℤ)`. -/
theorem continuous_mAut_one (g : Mp2Z) : Continuous (mAut 1 g) := by
  refine mp_induction (P := fun g ↦ Continuous (mAut 1 g)) ?_ ?_ ?_ ?_ g
  · have hfun : mAut 1 1 = fun _ : ℍ ↦ (1 : ℂ) := funext (mAut_one 1)
    rw [hfun]
    exact continuous_const
  · have hs : Continuous fun τ : ℍ ↦ halfPow (τ : ℂ) := by
      have h := UpperHalfPlane.continuous_sqrt_ofReal_mul_add (1 : ℝ) (0 : ℝ)
      simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero,
        Metaplectic.sqrt_eq_halfPow] using h
    have hfun : mAut 1 s = fun τ : ℍ ↦ (halfPow (τ : ℂ))⁻¹ := by
      funext τ; rw [mAut_s, pow_one]
    rw [hfun]
    exact hs.inv₀ fun τ ↦ halfPow_ne_zero τ.im_pos
  · have hr : Continuous fun τ : ℍ ↦ halfPow ((τ : ℂ) + 1) := by
      have h := UpperHalfPlane.continuous_sqrt_ofReal_mul_add (1 : ℝ) (1 : ℝ)
      simpa only [Complex.ofReal_one, one_mul, Metaplectic.sqrt_eq_halfPow] using h
    have hfun : mAut 1 r = fun τ : ℍ ↦ (halfPow ((τ : ℂ) + 1))⁻¹ := by
      funext τ; rw [mAut_r, pow_one]
    rw [hfun]
    exact hr.inv₀ fun τ ↦ halfPow_ne_zero (im_add_one_pos τ)
  · intro a b ha hb
    have hsmul : Continuous fun τ : ℍ ↦ toSL b • τ := by
      simp_rw [MulAction.compHom_smul_def]
      exact continuous_const_smul _
    have hfun : mAut 1 (a * b) = fun τ : ℍ ↦ mAut 1 b τ * mAut 1 a (toSL b • τ) :=
      funext (mAut_mul 1 a b)
    rw [hfun]
    exact hb.mul (ha.comp hsmul)

/-- **Constancy on `ℍ`**: for `g ∈ toSL⁻¹(Γ₀(4))`, `thetaAutomorphy (toSL g) τ * mAut 1 g τ` is
independent of `τ ∈ ℍ`, being a continuous map from connected `ℍ` to the finite discrete set of
8th roots of unity. -/
theorem thetaAutomorphy_mul_mAut_eq {g : Mp2Z} (hg : toSL g ∈ Gamma0 4) (τ τ' : ℍ) :
    thetaAutomorphy (toSL g) τ * mAut 1 g τ = thetaAutomorphy (toSL g) τ' * mAut 1 g τ' := by
  let R : Set ℂ := ((Polynomial.nthRoots 8 (1 : ℂ)).toFinset : Set ℂ)
  have hcont : Continuous fun σ : ℍ ↦ thetaAutomorphy (toSL g) σ * mAut 1 g σ :=
    (mdifferentiable_thetaAutomorphy (toSL g)).continuous.mul (continuous_mAut_one g)
  refine isPreconnected_univ.constant_of_mapsTo (Finset.finite_toSet _).isDiscrete
    hcont.continuousOn (T := R) (fun σ _ ↦ ?_) (Set.mem_univ τ) (Set.mem_univ τ')
  simpa [R, Polynomial.mem_nthRoots] using thetaAutomorphy_mul_mAut_pow_eight hg σ

/-- The metaplectic preimage `toSL⁻¹(Γ₀(4)) ≤ Mp₂(ℤ)`. -/
abbrev MpGamma0Four : Subgroup Mp2Z := (Gamma0 4).comap toSL

private theorem thetaAutomorphy_mul_mAut_ne_zero {g : Mp2Z} (hg : toSL g ∈ Gamma0 4) (τ : ℍ) :
    thetaAutomorphy (toSL g) τ * mAut 1 g τ ≠ 0 := by
  intro h
  have h8 := thetaAutomorphy_mul_mAut_pow_eight hg τ
  rw [h, zero_pow (by norm_num)] at h8
  exact zero_ne_one h8

/-- **The Shimura phase character `shimuraPhase : toSL⁻¹(Γ₀(4)) →* ℂˣ`**, whose value on `g` is
`thetaAutomorphy (toSL g) τ * mAut 1 g τ` for every `τ ∈ ℍ`. -/
noncomputable def shimuraPhase : (Gamma0 4).comap toSL →* ℂˣ where
  toFun g := Units.mk0 (thetaAutomorphy (toSL g.1) UpperHalfPlane.I * mAut 1 g.1 UpperHalfPlane.I)
    (thetaAutomorphy_mul_mAut_ne_zero g.2 UpperHalfPlane.I)
  map_one' := by
    ext
    simp [mAut_one]
  map_mul' g₁ g₂ := by
    ext
    simp only [Subgroup.coe_mul, Units.val_mul, Units.val_mk0, map_mul, thetaAutomorphy_mul,
      mAut_mul]
    calc (thetaAutomorphy (toSL g₁.1) (toSL g₂.1 • UpperHalfPlane.I) *
            thetaAutomorphy (toSL g₂.1) UpperHalfPlane.I) *
          (mAut 1 g₂.1 UpperHalfPlane.I * mAut 1 g₁.1 (toSL g₂.1 • UpperHalfPlane.I))
        = (thetaAutomorphy (toSL g₁.1) (toSL g₂.1 • UpperHalfPlane.I) *
            mAut 1 g₁.1 (toSL g₂.1 • UpperHalfPlane.I)) *
          (thetaAutomorphy (toSL g₂.1) UpperHalfPlane.I * mAut 1 g₂.1 UpperHalfPlane.I) := by ring
      _ = (thetaAutomorphy (toSL g₁.1) UpperHalfPlane.I * mAut 1 g₁.1 UpperHalfPlane.I) *
          (thetaAutomorphy (toSL g₂.1) UpperHalfPlane.I * mAut 1 g₂.1 UpperHalfPlane.I) := by
          rw [thetaAutomorphy_mul_mAut_eq g₁.2 (toSL g₂.1 • UpperHalfPlane.I) UpperHalfPlane.I]

/-- For every `g ∈ toSL⁻¹(Γ₀(4))` and every `τ ∈ ℍ`,
`(shimuraPhase g : ℂ) = thetaAutomorphy (toSL g) τ * mAut 1 g τ`. -/
theorem shimuraPhase_coe (g : (Gamma0 4).comap toSL) (τ : ℍ) :
    (shimuraPhase g : ℂ) = thetaAutomorphy (toSL g.1) τ * mAut 1 g.1 τ :=
  thetaAutomorphy_mul_mAut_eq g.2 UpperHalfPlane.I τ

/-- `shimuraPhase g` has order dividing `8`. -/
theorem shimuraPhase_pow_eight (g : (Gamma0 4).comap toSL) : shimuraPhase g ^ 8 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, shimuraPhase_coe g UpperHalfPlane.I]
  exact thetaAutomorphy_mul_mAut_pow_eight g.2 UpperHalfPlane.I

theorem neg_one_mem_gamma0_four : (-1 : SL(2, ℤ)) ∈ Gamma0 4 :=
  mem_Gamma0_iff_dvd.mpr (by decide)

theorem T_mem_gamma0_four : ModularGroup.T ∈ Gamma0 4 :=
  mem_Gamma0_iff_dvd.mpr (by decide)

theorem u4Mat_mem_gamma0_four : u4Mat ∈ Gamma0 4 :=
  mem_Gamma0_iff_dvd.mpr (by decide)

theorem s_sq_mem_comap_gamma0 : s ^ 2 ∈ (Gamma0 4).comap toSL := by
  rw [Subgroup.mem_comap, map_pow, toSL_s, sq, ModularGroup.S_mul_S_eq]
  exact neg_one_mem_gamma0_four

theorem s_pow_four_mem_comap_gamma0 : s ^ 4 ∈ (Gamma0 4).comap toSL := by
  rw [Subgroup.mem_comap, map_pow, toSL_s, TauCeti.ModularGroup.S_pow_four]
  exact one_mem _

theorem t_mem_comap_gamma0 : t ∈ (Gamma0 4).comap toSL := by
  rw [Subgroup.mem_comap, toSL_t]
  exact T_mem_gamma0_four

theorem u4_mem_comap_gamma0 : u4 ∈ (Gamma0 4).comap toSL := by
  rw [Subgroup.mem_comap, toSL_u4]
  exact u4Mat_mem_gamma0_four

/-- **`shimuraPhase` sends the central kernel element `s⁴` to `-1`.** -/
@[simp]
theorem shimuraPhase_s_pow_four :
    shimuraPhase ⟨s ^ 4, s_pow_four_mem_comap_gamma0⟩ = -1 := by
  ext
  rw [shimuraPhase_coe _ UpperHalfPlane.I, map_pow, toSL_s, TauCeti.ModularGroup.S_pow_four,
    thetaAutomorphy_one, one_mul, mAut_s_pow_four, Units.val_neg, Units.val_one]

/-- `shimuraPhase` sends `s²` (lifting `-1`) to `-i`. -/
theorem shimuraPhase_s_sq :
    (shimuraPhase ⟨s ^ 2, s_sq_mem_comap_gamma0⟩ : ℂ) = -I := by
  rw [shimuraPhase_coe _ UpperHalfPlane.I, map_pow, toSL_s, sq, ModularGroup.S_mul_S_eq,
    thetaAutomorphy_neg, thetaAutomorphy_one, one_mul, mAut_s_sq]

/-- `shimuraPhase` sends `t` (lifting `T`) to `1`. -/
@[simp]
theorem shimuraPhase_t : shimuraPhase ⟨t, t_mem_comap_gamma0⟩ = 1 := by
  ext
  rw [shimuraPhase_coe _ UpperHalfPlane.I, toSL_t, thetaAutomorphy_T, mAut_t, one_mul,
    Units.val_one]

/-- `shimuraPhase` sends `u₄ = s t⁻⁴ s⁻¹` (lifting `U₄ = (1 0; 4 1)`) to `1`. -/
@[simp]
theorem shimuraPhase_u4 : shimuraPhase ⟨u4, u4_mem_comap_gamma0⟩ = 1 := by
  ext
  rw [shimuraPhase_coe _ UpperHalfPlane.I, toSL_u4, thetaAutomorphy_u4_mul_mAut, Units.val_one]

/-! ### All-rank parity cancellation and canonical descent `rhoShimura` -/

section LatticeDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- For an even lattice `L` of **any** rank `m = finrank ℝ E` (odd or even), `s⁴` acts in the Weil
representation by `(-1)^m`. -/
theorem weilRep_latticeModule_s_pow_four_all (hEven : IsEven L) :
    (weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) (s ^ 4) :
      Module.End ℂ (latticeModule hEven → ℂ)) = (-1 : ℂ) ^ finrank ℝ E • 1 := by
  rcases Nat.even_or_odd (finrank ℝ E) with hev | hodd
  · rw [hev.neg_one_pow, one_smul, weilRep_s_pow_four, phase_latticeModule,
      ← Complex.exp_natCast_mul]
    obtain ⟨k, hk⟩ := hev
    rw [show ((4 : ℕ) : ℂ) * (2 * π * I * (((finrank ℝ E : ℝ) : ℂ) / 8)) =
        (k : ℕ) * (2 * π * I) by rw [hk]; push_cast; ring,
      Complex.exp_nat_mul_two_pi_mul_I, inv_one, one_smul]
  · rw [hodd.neg_one_pow, neg_one_smul ℂ (1 : Module.End ℂ (latticeModule hEven → ℂ)),
      weilRep_latticeModule_s_pow_four hEven hodd]

/-- **Key parity cancellation**: for any even Euclidean lattice `L` of rank `m`,
`(shimuraPhase ⟨s⁴, _⟩)^m • weilRep (s⁴) = (-1)^m • (-1)^m = 1`. -/
theorem shimuraPhase_pow_smul_weilRep_s_pow_four (hEven : IsEven L) :
    (shimuraPhase ⟨s ^ 4, s_pow_four_mem_comap_gamma0⟩ : ℂ) ^ finrank ℝ E •
      (weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) (s ^ 4) :
        Module.End ℂ (latticeModule hEven → ℂ)) = 1 := by
  rw [shimuraPhase_s_pow_four, Units.val_neg, Units.val_one,
    weilRep_latticeModule_s_pow_four_all hEven, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul]

/-- Inverse-phase form of parity cancellation on `s⁴`. -/
theorem shimuraPhase_inv_pow_smul_weilRep_s_pow_four (hEven : IsEven L) :
    ((shimuraPhase ⟨s ^ 4, s_pow_four_mem_comap_gamma0⟩ : ℂ)⁻¹) ^ finrank ℝ E •
      (weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) (s ^ 4) :
        Module.End ℂ (latticeModule hEven → ℂ)) = 1 := by
  rw [shimuraPhase_s_pow_four, Units.val_neg, Units.val_one, inv_neg, inv_one,
    weilRep_latticeModule_s_pow_four_all hEven, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul]

/-- Central scalar embedding `ℂˣ →* (Module.End ℂ V)ˣ`. -/
private noncomputable def scalarEndUnits (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ℂˣ →* (Module.End ℂ V)ˣ :=
  Units.map (algebraMap ℂ (Module.End ℂ V)).toMonoidHom

private theorem scalarEndUnits_comm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (z : ℂˣ) (u : (Module.End ℂ V)ˣ) :
    scalarEndUnits V z * u = u * scalarEndUnits V z := by
  ext1
  simp only [scalarEndUnits, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]
  exact Algebra.commutes (z : ℂ) (u : Module.End ℂ V)

/-- The twisted metaplectic Weil representation on `toSL⁻¹(Γ₀(4))`:
`g ↦ (shimuraPhase g)⁻ᵐ • weilRep g`, trivial on `{1, s⁴}`. -/
noncomputable def rhoShimuraLift (hEven : IsEven L) :
    (Gamma0 4).comap toSL →* (Module.End ℂ (latticeModule hEven → ℂ))ˣ where
  toFun g :=
    scalarEndUnits _ ((shimuraPhase g)⁻¹ ^ finrank ℝ E) *
      weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) g.1
  map_one' := by simp
  map_mul' g₁ g₂ := by
    change scalarEndUnits _ ((shimuraPhase (g₁ * g₂))⁻¹ ^ finrank ℝ E) *
        weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) (g₁.1 * g₂.1) = _
    rw [map_mul shimuraPhase, mul_inv, mul_pow, map_mul (scalarEndUnits _), map_mul (weilRep _ _)]
    set c₁ := scalarEndUnits (latticeModule hEven → ℂ) ((shimuraPhase g₁)⁻¹ ^ finrank ℝ E)
    set c₂ := scalarEndUnits (latticeModule hEven → ℂ) ((shimuraPhase g₂)⁻¹ ^ finrank ℝ E)
    set w₁ := weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) g₁.1
    set w₂ := weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) g₂.1
    rw [mul_assoc c₁ c₂ (w₁ * w₂), ← mul_assoc c₂ w₁ w₂,
      scalarEndUnits_comm ((shimuraPhase g₂)⁻¹ ^ finrank ℝ E) w₁,
      mul_assoc w₁ c₂ w₂, ← mul_assoc c₁ w₁ (c₂ * w₂)]

theorem rhoShimuraLift_coe (hEven : IsEven L) (g : (Gamma0 4).comap toSL) :
    (rhoShimuraLift hEven g : Module.End ℂ (latticeModule hEven → ℂ)) =
      ((shimuraPhase g : ℂ)⁻¹) ^ finrank ℝ E •
        (weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) g.1 :
          Module.End ℂ (latticeModule hEven → ℂ)) := by
  simp only [rhoShimuraLift, MonoidHom.coe_mk, OneHom.coe_mk, scalarEndUnits, Units.val_mul,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val]
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem rhoShimuraLift_s_pow_four (hEven : IsEven L) :
    rhoShimuraLift hEven ⟨s ^ 4, s_pow_four_mem_comap_gamma0⟩ = 1 := by
  ext1
  rw [rhoShimuraLift_coe, Units.val_one]
  exact shimuraPhase_inv_pow_smul_weilRep_s_pow_four hEven

/-- `rhoShimuraLift` depends on `g ∈ toSL⁻¹(Γ₀(4))` only through `toSL g ∈ Γ₀(4)`. -/
theorem rhoShimuraLift_eq_of_toSL_eq (hEven : IsEven L)
    {g₁ g₂ : (Gamma0 4).comap toSL} (h : toSL g₁.1 = toSL g₂.1) :
    rhoShimuraLift hEven g₁ = rhoShimuraLift hEven g₂ := by
  have hker : toSL (g₁.1⁻¹ * g₂.1) = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  rcases toSL_eq_one_iff.mp hker with h1 | hs4
  · have hg : g₁ = g₂ := Subtype.ext (inv_mul_eq_one.mp h1)
    rw [hg]
  · have hg : g₂ = g₁ * ⟨s ^ 4, s_pow_four_mem_comap_gamma0⟩ :=
      Subtype.ext (eq_mul_of_inv_mul_eq hs4)
    rw [hg, map_mul, rhoShimuraLift_s_pow_four, mul_one]

private noncomputable def chooseMpLift (γ : Gamma0 4) : (Gamma0 4).comap toSL :=
  ⟨Classical.choose (toSL_surjective γ.1), by
    rw [Subgroup.mem_comap, Classical.choose_spec (toSL_surjective γ.1)]
    exact γ.2⟩

private theorem toSL_chooseMpLift (γ : Gamma0 4) : toSL (chooseMpLift γ).1 = γ.1 :=
  Classical.choose_spec (toSL_surjective γ.1)

/-- **The canonical Shimura representation `rhoShimura` of `Γ₀(4)` on `ℂ[L^∨ / L]`** for any even
Euclidean lattice `L` of arbitrary rank (odd or even). -/
noncomputable def rhoShimura (hEven : IsEven L) :
    Gamma0 4 →* (Module.End ℂ (latticeModule hEven → ℂ))ˣ where
  toFun γ := rhoShimuraLift hEven (chooseMpLift γ)
  map_one' := by
    rw [rhoShimuraLift_eq_of_toSL_eq hEven
      (g₂ := 1) (by rw [toSL_chooseMpLift]; rfl), map_one]
  map_mul' γ₁ γ₂ := by
    rw [rhoShimuraLift_eq_of_toSL_eq hEven (g₂ := chooseMpLift γ₁ * chooseMpLift γ₂)
      (by rw [toSL_chooseMpLift, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, toSL_chooseMpLift,
            toSL_chooseMpLift]),
      map_mul]

/-- Explicit formula for `rhoShimura` on the projection `toSL g ∈ Γ₀(4)` of any `g ∈ Mp₂(ℤ)`. -/
theorem rhoShimura_toSL (hEven : IsEven L) (g : Mp2Z) (hg : toSL g ∈ Gamma0 4) :
    (rhoShimura hEven ⟨toSL g, hg⟩ : Module.End ℂ (latticeModule hEven → ℂ)) =
      ((shimuraPhase ⟨g, hg⟩ : ℂ)⁻¹) ^ finrank ℝ E •
        (weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) g :
          Module.End ℂ (latticeModule hEven → ℂ)) := by
  have heq : rhoShimura hEven ⟨toSL g, hg⟩ = rhoShimuraLift hEven ⟨g, hg⟩ :=
    rhoShimuraLift_eq_of_toSL_eq hEven (toSL_chooseMpLift ⟨toSL g, hg⟩)
  rw [heq, rhoShimuraLift_coe]

/-- **All-rank vector-valued Shimura transformation law on `Γ₀(4)`**: for every even full lattice
`L` in a finite-dimensional real inner product space `E` of rank `m = finrank ℝ E` (odd or even),
every `γ ∈ Γ₀(4)`, and every `τ ∈ ℍ`,
`Θ_L(γ • τ) = j(γ, τ)^m • ρ_Shimura(γ)(Θ_L(τ))`. -/
theorem thetaVec_smul_gamma0 (hEven : IsEven L) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    thetaVec hEven (γ • τ) =
      thetaAutomorphy γ τ ^ finrank ℝ E •
        (rhoShimura hEven ⟨γ, hγ⟩ : Module.End ℂ (latticeModule hEven → ℂ))
          (thetaVec hEven τ) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have := hEven.isIntegral.finite_discriminantGroup
  let _ : Fintype (DiscriminantGroup L) := Fintype.ofFinite _
  obtain ⟨g, rfl⟩ := toSL_surjective γ
  have hms := congrFun (thetaVec_mslash hEven g) τ
  rw [mslash_apply, mAut_pow] at hms
  have hm_ne : mAut 1 g τ ≠ 0 := by
    intro h0
    have hne := thetaAutomorphy_mul_mAut_ne_zero hγ τ
    rw [h0, mul_zero] at hne
    exact hne rfl
  have hphase : (mAut 1 g τ)⁻¹ = thetaAutomorphy (toSL g) τ * (shimuraPhase ⟨g, hγ⟩ : ℂ)⁻¹ := by
    have hc := shimuraPhase_coe ⟨g, hγ⟩ τ
    have hsp_ne : (shimuraPhase ⟨g, hγ⟩ : ℂ) ≠ 0 := Units.ne_zero _
    field_simp [hm_ne, hsp_ne] at hc ⊢
    linear_combination hc
  set ρg := weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) g
  have happly := congrArg (fun v ↦ ((mAut 1 g τ)⁻¹ ^ finrank ℝ E) • (ρg : Module.End ℂ _) v) hms
  simp only [map_smul, smul_smul] at happly
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hm_ne), one_smul,
    ← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_apply_eq_self] at happly
  rw [happly, rhoShimura_toSL hEven g hγ, LinearMap.smul_apply, smul_smul, ← mul_pow, ← hphase,
    inv_pow]

/-- Subgroup-element version of `thetaVec_smul_gamma0`. -/
theorem thetaVec_gamma0_smul (hEven : IsEven L) (γ : Gamma0 4) (τ : ℍ) :
    thetaVec hEven (γ.1 • τ) =
      thetaAutomorphy γ.1 τ ^ finrank ℝ E •
        (rhoShimura hEven γ : Module.End ℂ (latticeModule hEven → ℂ)) (thetaVec hEven τ) :=
  thetaVec_smul_gamma0 hEven γ.2 τ

/-! ### Immediate corollaries: scalar `HalfIntegralLaw` descent & explicit values on `-1, T, U_{4N}` -/

/-- **Corollary (i-a)**: On any subgroup `Γ ≤ Γ₀(4)` fixing a linear functional `ℓ` on `ℂ[L^∨ / L]`
up to a scalar multiplier `χ(γ)` on `thetaVec`, `ℓ ∘ thetaVec hEven` transforms with weight
`(finrank ℝ E)/2` and multiplier `χ(γ) * thetaAutomorphy γ τ ^ finrank ℝ E`. -/
theorem linear_thetaVec_smul_of_mem (hEven : IsEven L) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ ≤ Gamma0 4) (ℓ : (latticeModule hEven → ℂ) →ₗ[ℂ] ℂ) (χ : SL(2, ℤ) → ℂ)
    (hℓ : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) (τ : ℍ),
      ℓ ((rhoShimura hEven ⟨γ, hΓ hγ⟩ : Module.End ℂ _) (thetaVec hEven τ)) =
        χ γ * ℓ (thetaVec hEven τ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) :
    ℓ (thetaVec hEven (γ • τ)) =
      χ γ * thetaAutomorphy γ τ ^ finrank ℝ E * ℓ (thetaVec hEven τ) := by
  rw [thetaVec_smul_gamma0 hEven (hΓ hγ) τ, map_smul, smul_eq_mul, hℓ γ hγ τ]
  ring

/-- **Corollary (i-b)**: If `4 ∣ M` and `ℓ : (latticeModule hEven → ℂ) →ₗ[ℂ] ℂ` is an
eigenfunctional of `rhoShimura` on `Γ₀(M)` with character `χ(γ 1 1)`, then any `f : ℂ → ℂ`
extending `τ ↦ ℓ (thetaVec hEven τ)` satisfies `Siegel.PlusSpace.HalfIntegralLaw M (finrank ℝ E) χ f`. -/
theorem halfIntegralLaw_of_rhoShimura (hEven : IsEven L) {M : ℕ} (h4 : 4 ∣ M)
    (ℓ : (latticeModule hEven → ℂ) →ₗ[ℂ] ℂ) (χ : ℤ → ℂ) {f : ℂ → ℂ}
    (hf : ∀ τ : ℍ, f τ = ℓ (thetaVec hEven τ))
    (hℓ : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) (τ : ℍ),
      ℓ ((rhoShimura hEven ⟨γ, mem_Gamma0_iff_dvd.mpr
        (dvd_trans (Int.natCast_dvd_natCast.mpr h4) (mem_Gamma0_iff_dvd.mp hγ))⟩ :
          Module.End ℂ _) (thetaVec hEven τ)) = χ (γ 1 1) * ℓ (thetaVec hEven τ)) :
    Siegel.PlusSpace.HalfIntegralLaw M (finrank ℝ E) χ f := by
  intro γ hγ z
  have hγ4 : γ ∈ Gamma0 4 := mem_Gamma0_iff_dvd.mpr
    (dvd_trans (Int.natCast_dvd_natCast.mpr h4) (mem_Gamma0_iff_dvd.mp hγ))
  rw [hf (γ • z), hf z, thetaVec_smul_gamma0 hEven hγ4 z, map_smul, smul_eq_mul, hℓ γ hγ z,
    zpow_natCast]
  ring

/-- **Explicit evaluation of `rhoShimura` at `-1`**: `rhoShimura(-1) = chargeConj`. -/
theorem rhoShimura_neg_one (hEven : IsEven L) :
    (rhoShimura hEven ⟨-1, neg_one_mem_gamma0_four⟩ :
      Module.End ℂ (latticeModule hEven → ℂ)) = chargeConj (latticeModule hEven) := by
  have hs2 : toSL (s ^ 2) = -1 := by
    rw [map_pow, toSL_s, sq, ModularGroup.S_mul_S_eq]
  have hsub : (⟨-1, neg_one_mem_gamma0_four⟩ : Gamma0 4) =
      ⟨toSL (s ^ 2), hs2 ▸ neg_one_mem_gamma0_four⟩ := Subtype.ext hs2.symm
  rw [hsub, rhoShimura_toSL, show (⟨s ^ 2, _⟩ : (Gamma0 4).comap toSL) =
      ⟨s ^ 2, s_sq_mem_comap_gamma0⟩ from rfl, shimuraPhase_s_sq, inv_neg, inv_I, neg_neg,
    map_pow, Units.val_pow_eq_pow_val, weilRep_s,
    weilSMp_sq _ (isNondegenerate_latticeModule hEven), smul_smul]
  have hph : phase (latticeModule hEven) ^ 2 = I ^ finrank ℝ E := by
    rw [phase_latticeModule, ← Complex.exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (2 * π * I * (((finrank ℝ E : ℝ) : ℂ) / 8)) =
        (finrank ℝ E : ℕ) * (π / 2 * I) by push_cast; ring,
      Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]
  rw [hph, mul_inv_cancel₀ (pow_ne_zero _ I_ne_zero), one_smul]

/-- **Explicit evaluation of `rhoShimura` at `T = (1 1; 0 1)`**: `rhoShimura(T) = weilT`. -/
@[simp]
theorem rhoShimura_T (hEven : IsEven L) :
    (rhoShimura hEven ⟨ModularGroup.T, T_mem_gamma0_four⟩ :
      Module.End ℂ (latticeModule hEven → ℂ)) = weilT (latticeModule hEven) := by
  have hsub : (⟨ModularGroup.T, T_mem_gamma0_four⟩ : Gamma0 4) =
      ⟨toSL t, toSL_t.symm ▸ T_mem_gamma0_four⟩ := Subtype.ext toSL_t.symm
  rw [hsub, rhoShimura_toSL, show (⟨t, _⟩ : (Gamma0 4).comap toSL) = ⟨t, t_mem_comap_gamma0⟩ from rfl,
    shimuraPhase_t, Units.val_one, inv_one, one_pow, one_smul, weilRep_t]

/-- The lower-triangular congruence generator `U_{4N} = (1 0; 4N 1) ∈ Γ₀(4)`. -/
def u4NMat (N : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; 4 * (N : ℤ), 1], by simp⟩

theorem u4NMat_mem_gamma0_four (N : ℕ) : u4NMat N ∈ Gamma0 4 :=
  mem_Gamma0_iff_dvd.mpr ⟨N, rfl⟩

/-- `U_{4N} = U₄^N`. -/
theorem u4NMat_eq_pow (N : ℕ) : u4NMat N = u4Mat ^ N := by
  induction N with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u4NMat]
  | succ N ih =>
    rw [pow_succ, ← ih]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u4NMat, u4Mat]
    ring

/-- The metaplectic lift `u₄^N = s t^{-4N} s⁻¹` of `U_{4N}`. -/
theorem u4_pow_eq (N : ℕ) : u4 ^ N = s * (t ^ (4 * N))⁻¹ * s⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ih, u4]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc s⁻¹, inv_mul_cancel, one_mul, ← mul_assoc ((t ^ (4 * N))⁻¹), ← mul_inv_rev,
      ← pow_add, show 4 + 4 * N = 4 * (N + 1) by ring]

/-- **`weilT^(4N) = 1` whenever `(2N) • x = 0` on a finite quadratic module `A`**, because
`2 • q(x) = b(x, x)` is additive in `x`, so `(4N) • q(x) = b((2N) • x, x) = 0`. -/
theorem weilT_pow_four_mul {A : FiniteQuadraticModule} (N : ℕ)
    (h : ∀ x : A, (2 * (N : ℤ)) • x = 0) :
    weilT A ^ (4 * N) = 1 := by
  have hpow (f : A → ℂ) (x : A) (n : ℕ) :
      (weilT A ^ n) f x = expCircle (A.quadratic x) ^ n * f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, weilT_apply, ih, pow_succ', mul_assoc]
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  have hnsmul : (2 * N) • x = 0 := by
    have hx := h x
    rwa [show (2 * (N : ℤ)) = ((2 * N : ℕ) : ℤ) by push_cast; ring, natCast_zsmul] at hx
  have hq : (4 * N) • A.quadratic x = 0 := by
    simpa only [show 2 * (2 * N) = 4 * N by ring] using
      A.two_mul_nsmul_quadratic_of_nsmul_eq_zero x hnsmul
  rw [hpow, ← AddChar.map_nsmul_eq_pow, hq, AddChar.map_zero_eq_one, one_mul, one_apply_eq_self]

/-- **Corollary (ii-a)**: When `(2N) • x = 0` on `L^∨ / L`, `rhoShimura(T)` has order dividing
`4N`. -/
theorem rhoShimura_T_pow_four_mul (hEven : IsEven L) (N : ℕ)
    (h : ∀ x : latticeModule hEven, (2 * (N : ℤ)) • x = 0) :
    rhoShimura hEven ⟨ModularGroup.T, T_mem_gamma0_four⟩ ^ (4 * N) = 1 := by
  ext1
  rw [Units.val_pow_eq_pow_val, rhoShimura_T, weilT_pow_four_mul N h, Units.val_one]

/-- General formula for `rhoShimura` on `U_{4N} = (1 0; 4N 1)` for any even lattice (no torsion
assumption): `rhoShimura(U_{4N}) = ρ_Weil(s) · ρ_Weil(t)^{-4N} · ρ_Weil(s)⁻¹`. -/
theorem rhoShimura_u4NMat (hEven : IsEven L) (N : ℕ) :
    rhoShimura hEven ⟨u4NMat N, u4NMat_mem_gamma0_four N⟩ =
      weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) s *
        (weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) t ^ (4 * N))⁻¹ *
        (weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) s)⁻¹ := by
  have hsub : (⟨u4NMat N, u4NMat_mem_gamma0_four N⟩ : Gamma0 4) =
      ⟨u4Mat, u4Mat_mem_gamma0_four⟩ ^ N :=
    Subtype.ext (u4NMat_eq_pow N)
  have hu4 : rhoShimura hEven ⟨u4Mat, u4Mat_mem_gamma0_four⟩ =
      weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) u4 := by
    ext1
    have he : (⟨u4Mat, u4Mat_mem_gamma0_four⟩ : Gamma0 4) =
        ⟨toSL u4, toSL_u4.symm ▸ u4Mat_mem_gamma0_four⟩ := Subtype.ext toSL_u4.symm
    rw [he, rhoShimura_toSL,
      show (⟨u4, _⟩ : (Gamma0 4).comap toSL) = ⟨u4, u4_mem_comap_gamma0⟩ from rfl,
      shimuraPhase_u4, Units.val_one, inv_one, one_pow, one_smul]
  rw [hsub, map_pow, hu4, ← map_pow, u4_pow_eq, map_mul, map_mul, map_inv, map_inv, map_pow]

/-- **Corollary (ii-b)**: When `(2N) • x = 0` on `L^∨ / L`, `rhoShimura` acts trivially on
`U_{4N} = (1 0; 4N 1)`. -/
theorem rhoShimura_u4NMat_of_two_mul_zsmul (hEven : IsEven L) (N : ℕ)
    (h : ∀ x : latticeModule hEven, (2 * (N : ℤ)) • x = 0) :
    rhoShimura hEven ⟨u4NMat N, u4NMat_mem_gamma0_four N⟩ = 1 := by
  have ht : weilRep (latticeModule hEven) (isNondegenerate_latticeModule hEven) t ^ (4 * N) = 1 := by
    ext1
    rw [Units.val_pow_eq_pow_val, weilRep_t, weilT_pow_four_mul N h, Units.val_one]
  rw [rhoShimura_u4NMat, ht, inv_one, mul_one, mul_inv_cancel]

end LatticeDescent

end ShimuraFactorization

/-! ## 2. Howe Dual Pair `(O(V), Mp₂(ℤ))` Intertwining on `thetaVec` -/

section HoweDualPair

/-! ### Genus-`1` symplectic embedding via `Siegel.DualPair` -/

/-- The canonical index equivalence `Fin 2 ≃ Fin 1 ⊕ Fin 1` identifying `ℝ²` with `ℝ¹ ⊕ ℝ¹`. -/
def fin2EquivSum : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun i := if i = 0 then Sum.inl 0 else Sum.inr 0
  invFun s := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) s
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by rcases s with i | i <;> fin_cases i <;> rfl

/-- Embedding of `SL(2, ℤ)` into the genus-`1` real symplectic group `Sp(2, ℝ)` indexed by
`Fin 1 ⊕ Fin 1`. -/
def sl2ToSymplectic1 (γ : SL(2, ℤ)) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.reindex fin2EquivSum fin2EquivSum (γ.1.map Int.cast)

theorem sl2ToSymplectic1_mem (γ : SL(2, ℤ)) :
    sl2ToSymplectic1 γ ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
  rw [SymplecticGroup.mem_iff']
  have hdet : ((γ 0 0 : ℝ) * (γ 1 1 : ℝ) - (γ 0 1 : ℝ) * (γ 1 0 : ℝ)) = 1 := by
    have hd := γ.prop
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  ext i j
  rcases i with i | i <;> fin_cases i <;> rcases j with j | j <;> fin_cases j <;>
    simp [sl2ToSymplectic1, fin2EquivSum, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    linarith

/-- **Genus-`1` algebraic Howe dual pair `(O(S), Mp₂(ℤ))`**: for any Gram matrix `S : Matrix ι ι ℝ`,
any `S`-orthogonal matrix `g` (`gᵀ S g = S`), and any `m ∈ Mp₂(ℤ)`, the tensor product
`g ⊗ sl2ToSymplectic1 (toSL m)` preserves `S ⊗ J₁` and the two factors `g ⊗ 1` and
`1 ⊗ sl2ToSymplectic1 (toSL m)` commute inside the ambient symplectic space. -/
theorem howeDualPair_genus1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S g : Matrix ι ι ℝ} (hg : gᵀ * S * g = S) (m : Mp2Z) :
    (g ⊗ₖ sl2ToSymplectic1 (toSL m))ᵀ * (S ⊗ₖ Matrix.J (Fin 1) ℝ) *
        (g ⊗ₖ sl2ToSymplectic1 (toSL m)) = S ⊗ₖ Matrix.J (Fin 1) ℝ ∧
      (g ⊗ₖ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) *
        ((1 : Matrix ι ι ℝ) ⊗ₖ sl2ToSymplectic1 (toSL m)) = g ⊗ₖ sl2ToSymplectic1 (toSL m) ∧
      ((1 : Matrix ι ι ℝ) ⊗ₖ sl2ToSymplectic1 (toSL m)) *
        (g ⊗ₖ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) = g ⊗ₖ sl2ToSymplectic1 (toSL m) :=
  ⟨TauTrack.Siegel.kronecker_preserves hg (sl2ToSymplectic1_mem (toSL m)),
    TauTrack.Siegel.kronecker_one_commute g (sl2ToSymplectic1 (toSL m))⟩

/-! ### Intertwining of `weilRep` and `rhoShimura` along quadratic-module and lattice isometries -/

/-- Pushforward linear equivalence `ℂ[A₁] ≃ₗ[ℂ] ℂ[A₂]` induced by a quadratic-module isometry
`e : A₁ ≃ A₂`, defined by `(isometryPiEquiv e f) b = f (e.symm b)`. -/
def isometryPiEquiv {A₁ A₂ : FiniteQuadraticModule} (e : FiniteQuadraticModule.Isometry A₁ A₂) :
    (A₁ → ℂ) ≃ₗ[ℂ] (A₂ → ℂ) where
  toFun f b := f (e.symm b)
  invFun g a := g (e a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun a ↦ by simp
  right_inv g := funext fun b ↦ by simp

@[simp]
theorem isometryPiEquiv_apply {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) (f : A₁ → ℂ) (b : A₂) :
    isometryPiEquiv e f b = f (e.symm b) := rfl

@[simp]
theorem isometryPiEquiv_symm_apply {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) (g : A₂ → ℂ) (a : A₁) :
    (isometryPiEquiv e).symm g a = g (e a) := rfl

/-- Any quadratic-module isometry `e : A₁ ≃ A₂` preserves the metaplectic Gauss-sum phase. -/
theorem phase_eq_of_isometry {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) :
    phase A₁ = phase A₂ := by
  rw [phase, phase, e.gaussSign_eq]

/-- **Every quadratic-module isometry intertwines `weilRep` on all of `Mp₂(ℤ)`.** -/
theorem weilRep_intertwine_isometry {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) (hA₁ : A₁.IsNondegenerate)
    (hA₂ : A₂.IsNondegenerate) (g : Mp2Z) :
    (isometryPiEquiv e).toLinearMap ∘ₗ (weilRep A₁ hA₁ g : Module.End ℂ (A₁ → ℂ)) =
      (weilRep A₂ hA₂ g : Module.End ℂ (A₂ → ℂ)) ∘ₗ (isometryPiEquiv e).toLinearMap := by
  let _ : Fintype A₁ := Fintype.ofFinite A₁
  let _ : Fintype A₂ := Fintype.ofFinite A₂
  set Φ := (isometryPiEquiv e).toLinearMap
  have hcomp (f : A₁ → ℂ) : isometryPiEquiv e f ∘ e = f :=
    funext fun x ↦ by simp
  have hS : Φ ∘ₗ weilSMp A₁ = weilSMp A₂ ∘ₗ Φ := by
    ext f b
    simp only [LinearMap.comp_apply, Φ, LinearEquiv.coe_coe, isometryPiEquiv_apply, weilSMp,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, phase_eq_of_isometry e]
    conv_rhs => rw [← e.apply_symm_apply b]
    rw [weilS_isometry_apply e (isometryPiEquiv e f) (e.symm b), hcomp]
  have hT : Φ ∘ₗ weilT A₁ = weilT A₂ ∘ₗ Φ := by
    ext f b
    simp only [LinearMap.comp_apply, Φ, LinearEquiv.coe_coe, isometryPiEquiv_apply]
    conv_rhs => rw [← e.apply_symm_apply b]
    rw [weilT_isometry_apply e (isometryPiEquiv e f) (e.symm b), hcomp]
  refine mp_induction
    (P := fun g ↦ Φ ∘ₗ (weilRep A₁ hA₁ g : Module.End ℂ (A₁ → ℂ)) =
      (weilRep A₂ hA₂ g : Module.End ℂ (A₂ → ℂ)) ∘ₗ Φ) ?_ ?_ ?_ ?_ g
  · simp [Module.End.one_eq_id]
  · rw [weilRep_s, weilRep_s]
    exact hS
  · rw [weilRep_r, weilRep_r, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hS, LinearMap.comp_assoc, hT, LinearMap.comp_assoc]
  · intro g₁ g₂ hg₁ hg₂
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hg₁, LinearMap.comp_assoc, hg₂,
      LinearMap.comp_assoc]

theorem weilRep_intertwine_isometry_apply {A₁ A₂ : FiniteQuadraticModule}
    (e : FiniteQuadraticModule.Isometry A₁ A₂) (hA₁ : A₁.IsNondegenerate)
    (hA₂ : A₂.IsNondegenerate) (g : Mp2Z) (f : A₁ → ℂ) :
    isometryPiEquiv e ((weilRep A₁ hA₁ g : Module.End ℂ (A₁ → ℂ)) f) =
      (weilRep A₂ hA₂ g : Module.End ℂ (A₂ → ℂ)) (isometryPiEquiv e f) :=
  LinearMap.congr_fun (weilRep_intertwine_isometry e hA₁ hA₂ g) f

section OrthogonalLatticeIntertwining

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {L₁ : Submodule ℤ E₁} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
  {L₂ : Submodule ℤ E₂} [DiscreteTopology L₂] [IsZLattice ℝ L₂]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] in
/-- Equivalence of `Submodule.map` equality and elementwise membership for an orthogonal linear
isometry `U : E₁ ≃ₗᵢ[ℝ] E₂`. -/
theorem map_lattice_eq_iff (U : E₁ ≃ₗᵢ[ℝ] E₂) :
    L₁.map (U.toLinearEquiv.restrictScalars ℤ).toLinearMap = L₂ ↔ ∀ x, x ∈ L₁ ↔ U x ∈ L₂ := by
  constructor
  · intro h x
    rw [← h, Submodule.mem_map]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have : y = x := U.injective hyx
    rwa [← this]
  · intro h
    ext y
    rw [Submodule.mem_map]
    refine ⟨?_, fun hy ↦ ⟨U.symm y, (h _).mpr (by simpa using hy), U.apply_symm_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact (h x).mp hx

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] in
private theorem comap_eq_of_forall_mem_iff (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂) :
    ZLattice.comap ℝ L₂ U.toLinearEquiv.toLinearMap = L₁ := by
  ext x
  exact (hU x).symm

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] in
/-- The `ℤ`-linear equivalence `dual L₁ ≃ₗ[ℤ] dual L₂` induced by an orthogonal linear isometry
`U : E₁ ≃ₗᵢ[ℝ] E₂` carrying `L₁` onto `L₂`. -/
noncomputable def howeDualEquiv (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂) :
    dual L₁ ≃ₗ[ℤ] dual L₂ where
  toFun x := ⟨U (x : E₁), mem_dual.mpr fun y hy ↦ by
    have hz : U.symm y ∈ L₁ := (hU _).mpr (by simpa using hy)
    rw [← U.apply_symm_apply y, U.inner_map_map]
    exact mem_dual.mp x.2 (U.symm y) hz⟩
  invFun y := ⟨U.symm (y : E₂), mem_dual.mpr fun x hx ↦ by
    have hz : U x ∈ L₂ := (hU x).mp hx
    rw [← U.symm_apply_apply x, U.symm.inner_map_map]
    exact mem_dual.mp y.2 (U x) hz⟩
  map_add' x y := Subtype.ext (map_add U _ _)
  map_smul' m x := Subtype.ext (map_zsmul U m _)
  left_inv x := Subtype.ext (U.symm_apply_apply _)
  right_inv y := Subtype.ext (U.apply_symm_apply _)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] in
/-- The `ℤ`-linear equivalence `DiscriminantGroup L₁ ≃ₗ[ℤ] DiscriminantGroup L₂` induced by an
orthogonal linear isometry `U : E₁ ≃ₗᵢ[ℝ] E₂` carrying `L₁` onto `L₂`. -/
noncomputable def howeDiscriminantEquiv (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂) :
    DiscriminantGroup L₁ ≃ₗ[ℤ] DiscriminantGroup L₂ :=
  Submodule.Quotient.equiv _ _ (howeDualEquiv U hU) <| by
    ext y
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hU (x : E₁)).mp hx
    · intro hy
      refine ⟨(howeDualEquiv U hU).symm y, ?_, (howeDualEquiv U hU).apply_symm_apply y⟩
      change U.symm (y : E₂) ∈ L₁
      rw [hU, U.apply_symm_apply]
      exact hy

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] in
@[simp]
theorem howeDiscriminantEquiv_mk (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂)
    (x : dual L₁) :
    howeDiscriminantEquiv U hU (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (howeDualEquiv U hU x) := rfl

/-- **Howe dual-pair quadratic-module isometry**: an orthogonal linear isometry
`U : E₁ ≃ₗᵢ[ℝ] E₂` carrying an even lattice `L₁` onto `L₂` induces a canonical isometry of
finite quadratic modules `latticeModule hEven₁ ≃ latticeModule hEven₂`. -/
noncomputable def howeLatticeIsometry (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂)
    (hEven₁ : IsEven L₁) (hEven₂ : IsEven L₂) :
    FiniteQuadraticModule.Isometry (latticeModule hEven₁) (latticeModule hEven₂) where
  toLinearEquiv :=
    (latticeEquiv hEven₁).symm.toIntLinearEquiv.trans
      ((howeDiscriminantEquiv U hU).trans (latticeEquiv hEven₂).toIntLinearEquiv)
  map_app' a := by
    have hinj : Function.Injective TauCeti.expCircle :=
      AddChar.injective_iff.mpr fun _ ↦ TauCeti.expCircle_eq_one_iff.mp
    apply hinj
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((latticeEquiv hEven₁).symm a)
    have ha : a = latticeEquiv hEven₁ (Submodule.Quotient.mk x) := by
      rw [hx, AddEquiv.apply_symm_apply]
    subst ha
    change TauCeti.expCircle ((latticeModule hEven₂).quadratic
        (latticeEquiv hEven₂ (howeDiscriminantEquiv U hU
          ((latticeEquiv hEven₁).symm (latticeEquiv hEven₁ (Submodule.Quotient.mk x)))))) =
      TauCeti.expCircle ((latticeModule hEven₁).quadratic
        (latticeEquiv hEven₁ (Submodule.Quotient.mk x)))
    rw [AddEquiv.symm_apply_apply, ← discriminantQuadraticChar_eq, ← discriminantQuadraticChar_eq,
      howeDiscriminantEquiv_mk, IsEven.discriminantQuadraticChar_mk,
      IsEven.discriminantQuadraticChar_mk]
    have hcoe : ((howeDualEquiv U hU x : dual L₂) : E₂) = U (x : E₁) := rfl
    rw [hcoe, U.norm_map]

/-- **`howeLatticeIsometry` intertwines `weilRep` on `Mp₂(ℤ)`.** -/
theorem howeLatticeIsometry_intertwines_weilRep (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂)
    (hEven₁ : IsEven L₁) (hEven₂ : IsEven L₂) (g : Mp2Z) :
    (isometryPiEquiv (howeLatticeIsometry U hU hEven₁ hEven₂)).toLinearMap ∘ₗ
        (weilRep (latticeModule hEven₁) (isNondegenerate_latticeModule hEven₁) g :
          Module.End ℂ (latticeModule hEven₁ → ℂ)) =
      (weilRep (latticeModule hEven₂) (isNondegenerate_latticeModule hEven₂) g :
        Module.End ℂ (latticeModule hEven₂ → ℂ)) ∘ₗ
        (isometryPiEquiv (howeLatticeIsometry U hU hEven₁ hEven₂)).toLinearMap :=
  weilRep_intertwine_isometry (howeLatticeIsometry U hU hEven₁ hEven₂)
    (isNondegenerate_latticeModule hEven₁) (isNondegenerate_latticeModule hEven₂) g

/-- **`howeLatticeIsometry` intertwines `rhoShimura` on `Γ₀(4)`.** -/
theorem howeLatticeIsometry_intertwines_rhoShimura (U : E₁ ≃ₗᵢ[ℝ] E₂)
    (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂) (hEven₁ : IsEven L₁) (hEven₂ : IsEven L₂) (γ : Gamma0 4) :
    (isometryPiEquiv (howeLatticeIsometry U hU hEven₁ hEven₂)).toLinearMap ∘ₗ
        (rhoShimura hEven₁ γ : Module.End ℂ (latticeModule hEven₁ → ℂ)) =
      (rhoShimura hEven₂ γ : Module.End ℂ (latticeModule hEven₂ → ℂ)) ∘ₗ
        (isometryPiEquiv (howeLatticeIsometry U hU hEven₁ hEven₂)).toLinearMap := by
  obtain ⟨g, hg⟩ := toSL_surjective γ.1
  have hγ : γ = ⟨toSL g, hg.symm ▸ γ.2⟩ := Subtype.ext hg.symm
  rw [hγ, rhoShimura_toSL, rhoShimura_toSL, U.toLinearEquiv.finrank_eq, LinearMap.comp_smul,
    LinearMap.smul_comp, howeLatticeIsometry_intertwines_weilRep]

/-- **`howeLatticeIsometry` identifies `thetaVec hEven₁` with `thetaVec hEven₂` componentwise.** -/
theorem thetaVec_howeLatticeIsometry (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂)
    (hEven₁ : IsEven L₁) (hEven₂ : IsEven L₂) (τ : ℍ) (a : latticeModule hEven₁) :
    thetaVec hEven₂ τ (howeLatticeIsometry U hU hEven₁ hEven₂ a) = thetaVec hEven₁ τ a := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((latticeEquiv hEven₁).symm a)
  have h1 : (latticeEquiv hEven₂).symm (howeLatticeIsometry U hU hEven₁ hEven₂ a) =
      howeDiscriminantEquiv U hU (Submodule.Quotient.mk x) := by
    change (latticeEquiv hEven₂).symm
        (latticeEquiv hEven₂ (howeDiscriminantEquiv U hU ((latticeEquiv hEven₁).symm a))) = _
    rw [AddEquiv.symm_apply_apply, ← hx]
  rw [thetaVec, thetaVec, h1, ← hx, howeDiscriminantEquiv_mk, thetaCosetClass_mk,
    thetaCosetClass_mk]
  have hcoe : ((howeDualEquiv U hU x : dual L₂) : E₂) = U (x : E₁) := rfl
  rw [hcoe, ← ZLattice.thetaCoset_comap L₂ U (x : E₁) τ, comap_eq_of_forall_mem_iff U hU]

/-- Equivariant vector-valued identity: pushing `thetaVec hEven₁ τ` forward by
`howeLatticeIsometry` yields `thetaVec hEven₂ τ`. -/
theorem isometryPiEquiv_thetaVec (U : E₁ ≃ₗᵢ[ℝ] E₂) (hU : ∀ x, x ∈ L₁ ↔ U x ∈ L₂)
    (hEven₁ : IsEven L₁) (hEven₂ : IsEven L₂) (τ : ℍ) :
    isometryPiEquiv (howeLatticeIsometry U hU hEven₁ hEven₂) (thetaVec hEven₁ τ) =
      thetaVec hEven₂ τ := by
  set e := howeLatticeIsometry U hU hEven₁ hEven₂
  funext b
  rw [isometryPiEquiv_apply, ← thetaVec_howeLatticeIsometry U hU hEven₁ hEven₂ τ (e.symm b),
    e.apply_symm_apply]

/-- Specialized `(O(V), Mp₂(ℤ))` package on `EuclideanSpace ℝ ι₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι₂`. -/
theorem howeEuclideanBridge {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {M₁ : Submodule ℤ (EuclideanSpace ℝ ι₁)} [DiscreteTopology M₁] [IsZLattice ℝ M₁]
    {M₂ : Submodule ℤ (EuclideanSpace ℝ ι₂)} [DiscreteTopology M₂] [IsZLattice ℝ M₂]
    (U : EuclideanSpace ℝ ι₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι₂)
    (hU : M₁.map (U.toLinearEquiv.restrictScalars ℤ).toLinearMap = M₂)
    (hEven₁ : IsEven M₁) (hEven₂ : IsEven M₂) :
    let e := howeLatticeIsometry U ((map_lattice_eq_iff U).mp hU) hEven₁ hEven₂
    (∀ g : Mp2Z, (isometryPiEquiv e).toLinearMap ∘ₗ
        (weilRep (latticeModule hEven₁) (isNondegenerate_latticeModule hEven₁) g :
          Module.End ℂ _) =
      (weilRep (latticeModule hEven₂) (isNondegenerate_latticeModule hEven₂) g :
        Module.End ℂ _) ∘ₗ (isometryPiEquiv e).toLinearMap) ∧
    (∀ γ : Gamma0 4, (isometryPiEquiv e).toLinearMap ∘ₗ
        (rhoShimura hEven₁ γ : Module.End ℂ _) =
      (rhoShimura hEven₂ γ : Module.End ℂ _) ∘ₗ (isometryPiEquiv e).toLinearMap) ∧
    (∀ τ : ℍ, isometryPiEquiv e (thetaVec hEven₁ τ) = thetaVec hEven₂ τ) := by
  have hU' := (map_lattice_eq_iff U).mp hU
  exact ⟨howeLatticeIsometry_intertwines_weilRep U hU' hEven₁ hEven₂,
    howeLatticeIsometry_intertwines_rhoShimura U hU' hEven₁ hEven₂,
    isometryPiEquiv_thetaVec U hU' hEven₁ hEven₂⟩

end OrthogonalLatticeIntertwining

end HoweDualPair

/-! ## 3. Weight-`3/2` (`σ = 3 ∈ ZMod 8`) Metaplectic Realizations of Ternary Lattices -/

section TernaryRealizations

open TauTrack.GrossZagier

/-- Sylvester positivity class for a symmetric `3 × 3` integer matrix `S` representing a
positive-definite ternary quadratic form `tf S` (whose even lattice has Gram matrix `2 • S`). -/
class PosDefTernary (S : Matrix (Fin 3) (Fin 3) ℤ) : Prop where
  symm : S.IsSymm
  pos₁ : 0 < S 0 0
  pos₂ : 0 < S 0 0 * S 1 1 - S 0 1 ^ 2
  pos₃ : 0 < S.det

/-- Explicit Cholesky basis vectors in `EuclideanSpace ℝ (Fin 3)` realizing the even Gram matrix
`2 • S` (`⟪b_i, b_j⟫ = 2 S_{ij}`). -/
noncomputable def ternaryCholeskyVec (S : Matrix (Fin 3) (Fin 3) ℤ) :
    Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![√(2 * (S 0 0 : ℝ)), 0, 0]
  | 1 => WithLp.toLp 2
      ![√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ),
        √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)), 0]
  | 2 => WithLp.toLp 2
      ![√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ),
        √2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ)),
        √(2 * (S.det : ℝ) / ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))]

/-- **Gram matrix identity of the Cholesky embedding**:
`⟪ternaryCholeskyVec S i, ternaryCholeskyVec S j⟫ = 2 * S i j`. -/
theorem inner_ternaryCholeskyVec {S : Matrix (Fin 3) (Fin 3) ℤ} [hS : PosDefTernary S]
    (i j : Fin 3) :
    ⟪ternaryCholeskyVec S i, ternaryCholeskyVec S j⟫ = 2 * (S i j : ℝ) := by
  have hm₁ : (0 : ℝ) < (S 0 0 : ℝ) := Int.cast_pos.mpr hS.pos₁
  have hm₂ : (0 : ℝ) < ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) := Int.cast_pos.mpr hS.pos₂
  have hm₂_ne : (S 0 0 : ℝ) * (S 1 1 : ℝ) - (S 0 1 : ℝ) ^ 2 ≠ 0 := by
    exact_mod_cast hS.pos₂.ne'
  have hm₃ : (0 : ℝ) < (S.det : ℝ) := Int.cast_pos.mpr hS.pos₃
  have hs10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.symm.eq 0) 1
  have hs20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS.symm.eq 0) 2
  have hs21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS.symm.eq 1) 2
  have hsqrt₁ : √(S 0 0 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm₁
  have hdet_eq : (S.det : ℝ) =
      (S 0 0 : ℝ) * ((S 1 1 : ℝ) * (S 2 2 : ℝ) - (S 1 2 : ℝ) ^ 2) -
        (S 0 1 : ℝ) * ((S 0 1 : ℝ) * (S 2 2 : ℝ) - (S 1 2 : ℝ) * (S 0 2 : ℝ)) +
        (S 0 2 : ℝ) * ((S 0 1 : ℝ) * (S 1 2 : ℝ) - (S 1 1 : ℝ) * (S 0 2 : ℝ)) := by
    rw [Matrix.det_fin_three, hs10, hs20, hs21]
    push_cast
    ring
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  fin_cases i <;> fin_cases j <;>
    simp only [ternaryCholeskyVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, Fin.zero_eta,
      Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
  · exact Real.mul_self_sqrt (by positivity)
  · rw [Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 1 : ℝ) * hsq2
  · rw [Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 2 : ℝ) * hsq2
  · rw [hs10, Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 1 : ℝ) * hsq2
  · have h1 : (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 1 : ℝ) ^ 2 / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 1 : ℝ) ^ 2 * hsq2
    rw [h1, Real.mul_self_sqrt (by positivity)]
    push_cast
    field_simp [hm₁.ne']
    ring
  · have h1 : (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 1 : ℝ) * (S 0 2 : ℝ) / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 1 : ℝ) * (S 0 2 : ℝ) * hsq2
    have h2 : (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) *
        √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)) =
        2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) / (S 0 0 : ℝ) := by
      rw [Real.sqrt_mul hm₁.le, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
      have hm2_sqrt : √((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm₂
      have hsq1 : √(S 0 0 : ℝ) ^ 2 = (S 0 0 : ℝ) := Real.sq_sqrt hm₁.le
      have hsq2' : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
      field_simp [hsqrt₁, hm2_sqrt]
      rw [hsq2', hsq1]
      ring
    rw [h1, h2]
    push_cast
    field_simp [hm₁.ne']
    ring
  · rw [hs20, Real.sqrt_mul zero_le_two]
    field_simp [hsqrt₁]
    linear_combination (S 0 2 : ℝ) * hsq2
  · rw [hs21]
    have h1 : (√2 * (S 0 1 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 1 : ℝ) * (S 0 2 : ℝ) / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 1 : ℝ) * (S 0 2 : ℝ) * hsq2
    have h2 : √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)) *
        (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) =
        2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) / (S 0 0 : ℝ) := by
      rw [Real.sqrt_mul hm₁.le, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
      have hm2_sqrt : √((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm₂
      have hsq1 : √(S 0 0 : ℝ) ^ 2 = (S 0 0 : ℝ) := Real.sq_sqrt hm₁.le
      have hsq2' : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
      field_simp [hsqrt₁, hm2_sqrt]
      rw [hsq2', hsq1]
      ring
    rw [h1, h2]
    push_cast
    field_simp [hm₁.ne']
    ring
  · have h1 : (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) * (√2 * (S 0 2 : ℝ) / √(S 0 0 : ℝ)) =
        2 * (S 0 2 : ℝ) ^ 2 / (S 0 0 : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hm₁.le]
      congr 1
      linear_combination (S 0 2 : ℝ) ^ 2 * hsq2
    have h2 : (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) *
        (√2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) /
          √((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ))) =
        2 * ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) ^ 2 /
          ((S 0 0 : ℝ) * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ)) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (mul_pos hm₁ hm₂).le]
      congr 1
      linear_combination ((S 0 0 * S 1 2 - S 0 1 * S 0 2 : ℤ) : ℝ) ^ 2 * hsq2
    rw [h1, h2, Real.mul_self_sqrt (by positivity), hdet_eq]
    push_cast
    field_simp [hm₁.ne', hm₂_ne]
    ring

/-- The `ℤ`-linear combination `a • b₀ + b • b₁ + c • b₂` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ternaryLatticeVec (S : Matrix (Fin 3) (Fin 3) ℤ) (v : ℤ × ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  v.1 • ternaryCholeskyVec S 0 + v.2.1 • ternaryCholeskyVec S 1 +
    v.2.2 • ternaryCholeskyVec S 2

/-- **Norm-square formula**: `‖ternaryLatticeVec S (a, b, c)‖² = 2 · tf S a b c`. -/
theorem norm_sq_ternaryLatticeVec {S : Matrix (Fin 3) (Fin 3) ℤ} [hS : PosDefTernary S]
    (v : ℤ × ℤ × ℤ) :
    ‖ternaryLatticeVec S v‖ ^ 2 = 2 * (tf S v.1 v.2.1 v.2.2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  have hz (m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : m • x = (m : ℝ) • x :=
    (Int.cast_smul_eq_zsmul ℝ m x).symm
  simp only [ternaryLatticeVec, hz, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_ternaryCholeskyVec]
  have hs10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.symm.eq 0) 1
  have hs20 : S 2 0 = S 0 2 := by simpa using congrFun (congrFun hS.symm.eq 0) 2
  have hs21 : S 2 1 = S 1 2 := by simpa using congrFun (congrFun hS.symm.eq 1) 2
  simp only [tf, hs10, hs20, hs21]
  push_cast
  ring

/-- The even rank-3 Euclidean lattice `L(2S) ⊂ ℝ³` spanned over `ℤ` by `ternaryCholeskyVec S`. -/
noncomputable def evenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℤ (Set.range (ternaryCholeskyVec S))

theorem ternaryLatticeVec_mem (S : Matrix (Fin 3) (Fin 3) ℤ) (v : ℤ × ℤ × ℤ) :
    ternaryLatticeVec S v ∈ evenTernaryLattice S := by
  refine add_mem (add_mem ?_ ?_) ?_ <;>
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self _)) _

theorem mem_evenTernaryLattice_iff (S : Matrix (Fin 3) (Fin 3) ℤ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ evenTernaryLattice S ↔ ∃ v : ℤ × ℤ × ℤ, ternaryLatticeVec S v = x := by
  rw [evenTernaryLattice, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(c 0, c 1, c 2), ?_⟩
    simp [ternaryLatticeVec, Fin.sum_univ_three]
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    refine ⟨![a, b, c], ?_⟩
    simp [ternaryLatticeVec, Fin.sum_univ_three]

/-- **`evenTernaryLattice S` is an even `ℤ`-lattice (`‖x‖² ∈ 2ℤ`).** -/
theorem isEven_evenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    IsEven (evenTernaryLattice S) := by
  rw [isEven_iff]
  intro x hx
  obtain ⟨v, rfl⟩ := (mem_evenTernaryLattice_iff S x).mp hx
  exact ⟨tf S v.1 v.2.1 v.2.2, norm_sq_ternaryLatticeVec v⟩

noncomputable instance instDiscreteTopologyEvenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ)
    [PosDefTernary S] : DiscreteTopology (evenTernaryLattice S) :=
  (isEven_evenTernaryLattice S).discreteTopology

/-- Real linear independence of the triangular Cholesky vectors `ternaryCholeskyVec S`. -/
theorem linearIndependent_ternaryCholeskyVec (S : Matrix (Fin 3) (Fin 3) ℤ)
    [hS : PosDefTernary S] :
    LinearIndependent ℝ (ternaryCholeskyVec S) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm₁ : (0 : ℝ) < (S 0 0 : ℝ) := Int.cast_pos.mpr hS.pos₁
  have hm₂ : (0 : ℝ) < ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) := Int.cast_pos.mpr hS.pos₂
  have hm₃ : (0 : ℝ) < (S.det : ℝ) := Int.cast_pos.mpr hS.pos₃
  have hd₀ : √(2 * (S 0 0 : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hd₁ : √(2 * ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ) / (S 0 0 : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hd₂ : √(2 * (S.det : ℝ) / ((S 0 0 * S 1 1 - S 0 1 ^ 2 : ℤ) : ℝ)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    ternaryCholeskyVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add] at h0 h1 h2
  have hc2 : c 2 = 0 := (mul_eq_zero.mp h2).resolve_right hd₂
  rw [hc2, zero_mul, add_zero] at h1 h0
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hd₁
  rw [hc1, zero_mul, add_zero] at h0
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hd₀
  intro i
  fin_cases i
  exacts [hc0, hc1, hc2]

/-- `ternaryCholeskyVec S` forms an `ℝ`-basis of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def ternaryCholeskyBasis (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_ternaryCholeskyVec S) (by simp)

theorem ternaryLatticeVec_injective (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    Function.Injective (ternaryLatticeVec S) := by
  intro v w h
  have hz (m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : m • x = (m : ℝ) • x :=
    (Int.cast_smul_eq_zsmul ℝ m x).symm
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_ternaryCholeskyVec S)
    ![((v.1 - w.1 : ℤ) : ℝ), ((v.2.1 - w.2.1 : ℤ) : ℝ), ((v.2.2 - w.2.2 : ℤ) : ℝ)] <| by
      ext j
      have hj := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) (sub_eq_zero.mpr h)
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ternaryLatticeVec, hz,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        Int.cast_sub] at hj ⊢
      linarith
  have h0' : ((v.1 - w.1 : ℤ) : ℝ) = 0 := by simpa using hlin 0
  have h1' : ((v.2.1 - w.2.1 : ℤ) : ℝ) = 0 := by simpa using hlin 1
  have h2' : ((v.2.2 - w.2.2 : ℤ) : ℝ) = 0 := by simpa using hlin 2
  have h0 : v.1 = w.1 := sub_eq_zero.mp (by exact_mod_cast h0')
  have h1 : v.2.1 = w.2.1 := sub_eq_zero.mp (by exact_mod_cast h1')
  have h2 : v.2.2 = w.2.2 := sub_eq_zero.mp (by exact_mod_cast h2')
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- `ℤ³ ≃ evenTernaryLattice S` via `ternaryLatticeVec S`. -/
noncomputable def ternaryLatticeEquiv (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    ℤ × ℤ × ℤ ≃ evenTernaryLattice S :=
  Equiv.ofBijective (fun v ↦ ⟨ternaryLatticeVec S v, ternaryLatticeVec_mem S v⟩)
    ⟨fun v w h ↦ ternaryLatticeVec_injective S (Subtype.ext_iff.mp h),
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨v, rfl⟩ := (mem_evenTernaryLattice_iff S x).mp hx
        exact ⟨v, rfl⟩⟩

/-- `evenTernaryLattice S` spans `EuclideanSpace ℝ (Fin 3)` over `ℝ`, hence is a full
`ℤ`-lattice. -/
instance instIsZLatticeEvenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    IsZLattice ℝ (evenTernaryLattice S) where
  span_top := by
    rw [evenTernaryLattice, Submodule.span_span_of_tower]
    have hrange : Set.range (ternaryCholeskyVec S) = Set.range (ternaryCholeskyBasis S) := by
      simp [ternaryCholeskyBasis]
    rw [hrange]
    exact (ternaryCholeskyBasis S).span_eq

/-- **General metaplectic weight-`3/2` properties for `evenTernaryLattice S`**:
1. Central charge `gaussSign = 3 : ZMod 8`;
2. Genuinely metaplectic: `weilRep (s⁴) = -1` and `weilRep` does NOT factor through `SL(2, ℤ)`;
3. `0`-component equals `∑' v : ℤ³, exp(2πi · tf S v · τ)` and has `q`-series
   `∑_{n ≥ 0} #(ternSet S n) qⁿ`;
4. Transforms on `Γ₀(4)` with weight `3/2` (`thetaAutomorphy γ τ ^ 3`) under `rhoShimura`. -/
theorem gaussSign_evenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    (latticeModule (isEven_evenTernaryLattice S)).gaussSign = (3 : ZMod 8) := by
  rw [gaussSign_latticeModule, finrank_euclideanSpace_fin]
  rfl

theorem weilRep_evenTernaryLattice_s_pow_four (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    (weilRep (latticeModule (isEven_evenTernaryLattice S))
      (isNondegenerate_latticeModule (isEven_evenTernaryLattice S)) (s ^ 4) :
        Module.End ℂ (latticeModule (isEven_evenTernaryLattice S) → ℂ)) = -1 :=
  weilRep_latticeModule_s_pow_four (isEven_evenTernaryLattice S)
    (by rw [finrank_euclideanSpace_fin]; exact ⟨1, rfl⟩)

theorem not_exists_weilRep_evenTernaryLattice_comp_toSL (S : Matrix (Fin 3) (Fin 3) ℤ)
    [PosDefTernary S] :
    ¬ ∃ ρ : SL(2, ℤ) →* (Module.End ℂ (latticeModule (isEven_evenTernaryLattice S) → ℂ))ˣ,
      weilRep (latticeModule (isEven_evenTernaryLattice S))
        (isNondegenerate_latticeModule (isEven_evenTernaryLattice S)) = ρ.comp toSL := by
  rw [exists_weilRep_eq_comp_toSL_iff, gaussSign_evenTernaryLattice S]
  decide

theorem thetaVec_evenTernaryLattice_zero_eq_tsum (S : Matrix (Fin 3) (Fin 3) ℤ)
    [PosDefTernary S] (τ : ℍ) :
    thetaVec (isEven_evenTernaryLattice S) τ 0 =
      ∑' v : ℤ × ℤ × ℤ, cexp (2 * π * I * (tf S v.1 v.2.1 v.2.2 : ℂ) * τ) := by
  rw [thetaVec_zero, ← thetaCoset_zero, thetaCoset_apply, ← (ternaryLatticeEquiv S).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have hv : ((ternaryLatticeEquiv S v : evenTernaryLattice S) : EuclideanSpace ℝ (Fin 3)) =
      ternaryLatticeVec S v := rfl
  rw [zero_add, hv, norm_sq_ternaryLatticeVec v]
  congr 1
  push_cast
  ring

theorem representationNumber_evenTernaryLattice (S : Matrix (Fin 3) (Fin 3) ℤ)
    [PosDefTernary S] (n : ℕ) :
    ZLattice.representationNumber (evenTernaryLattice S) (2 * (n : ℝ)) =
      (ternSet S n).ncard := by
  rw [ZLattice.representationNumber_def]
  have himg : ternaryLatticeVec S '' ternSet S n =
      ZLattice.shell (evenTernaryLattice S) (2 * (n : ℝ)) := by
    ext x
    simp only [Set.mem_image, ternSet, Set.mem_ofPred_eq, ZLattice.mem_shell,
      mem_evenTernaryLattice_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨v, rfl⟩, ?_⟩
      rw [norm_sq_ternaryLatticeVec v, hv]
      norm_cast
    · rintro ⟨⟨v, rfl⟩, hnorm⟩
      refine ⟨v, ?_, rfl⟩
      rw [norm_sq_ternaryLatticeVec v] at hnorm
      have : (tf S v.1 v.2.1 v.2.2 : ℝ) = ((n : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
  rw [← himg, Set.ncard_image_of_injective _ (ternaryLatticeVec_injective S)]

theorem hasSum_thetaVec_evenTernaryLattice_zero (S : Matrix (Fin 3) (Fin 3) ℤ)
    [PosDefTernary S] (τ : ℍ) :
    HasSum (fun n : ℕ ↦ ((ternSet S n).ncard : ℂ) * Periodic.qParam 1 (τ : ℂ) ^ n)
      (thetaVec (isEven_evenTernaryLattice S) τ 0) := by
  rw [thetaVec_zero]
  refine ((isEven_evenTernaryLattice S).hasSum_thetaSeries_qParam τ).congr_fun fun n ↦ ?_
  rw [representationNumber_evenTernaryLattice S n, smul_eq_mul]

theorem thetaVec_evenTernaryLattice_smul_gamma0 (S : Matrix (Fin 3) (Fin 3) ℤ)
    [PosDefTernary S] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    thetaVec (isEven_evenTernaryLattice S) (γ • τ) =
      thetaAutomorphy γ τ ^ 3 •
        (rhoShimura (isEven_evenTernaryLattice S) ⟨γ, hγ⟩ :
          Module.End ℂ (latticeModule (isEven_evenTernaryLattice S) → ℂ))
            (thetaVec (isEven_evenTernaryLattice S) τ) := by
  simpa only [finrank_euclideanSpace_fin] using
    thetaVec_smul_gamma0 (isEven_evenTernaryLattice S) hγ τ

/-- Discriminant torsion bound: if `M * S = N • 1` for an integer matrix `M`, then `(2N)` kills the
discriminant module of `evenTernaryLattice S`, so `rhoShimura` acts trivially on `U_{4N}`. -/
theorem two_mul_zsmul_evenTernaryLatticeModule (S : Matrix (Fin 3) (Fin 3) ℤ)
    [PosDefTernary S] {M : Matrix (Fin 3) (Fin 3) ℤ} {N : ℕ}
    (hMS : M * S = (N : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ))
    (x : latticeModule (isEven_evenTernaryLattice S)) :
    (2 * (N : ℤ)) • x = 0 := by
  obtain ⟨y, rfl⟩ := (latticeEquiv (isEven_evenTernaryLattice S)).surjective x
  obtain ⟨γ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← map_zsmul, ← Submodule.Quotient.mk_smul,
    ← map_zero (latticeEquiv (isEven_evenTernaryLattice S)), ← Submodule.Quotient.mk_zero]
  congr 1
  rw [discriminantGroup_mk_eq_mk_iff, ZeroMemClass.coe_zero, sub_zero]
  have hw (i : Fin 3) : ∃ m : ℤ, ⟪(γ : EuclideanSpace ℝ (Fin 3)), ternaryCholeskyVec S i⟫ = m :=
    mem_dual.mp γ.2 _ (Submodule.subset_span (Set.mem_range_self i))
  choose w hw using hw
  set c : Fin 3 → ℤ := fun j ↦ ∑ k, M k j * w k
  have hmem : ternaryLatticeVec S (c 0, c 1, c 2) ∈ evenTernaryLattice S :=
    ternaryLatticeVec_mem S _
  suffices heq : ((2 * (N : ℤ)) • (γ : EuclideanSpace ℝ (Fin 3))) =
      ternaryLatticeVec S (c 0, c 1, c 2) by
    simpa [heq] using hmem
  apply ext_inner_right ℝ
  intro v
  have hv : v ∈ Submodule.span ℝ (Set.range (ternaryCholeskyVec S)) := by
    have hrange : Set.range (ternaryCholeskyVec S) = Set.range (ternaryCholeskyBasis S) := by
      simp [ternaryCholeskyBasis]
    rw [hrange, (ternaryCholeskyBasis S).span_eq]
    trivial
  refine Submodule.span_induction (p := fun v _ ↦
      ⟪(2 * (N : ℤ)) • (γ : EuclideanSpace ℝ (Fin 3)), v⟫ =
        ⟪ternaryLatticeVec S (c 0, c 1, c 2), v⟫) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    have hz (m : ℤ) (u : EuclideanSpace ℝ (Fin 3)) : m • u = (m : ℝ) • u :=
      (Int.cast_smul_eq_zsmul ℝ m u).symm
    rw [hz (2 * (N : ℤ)), real_inner_smul_left, hw i]
    simp only [ternaryLatticeVec, hz, inner_add_left, real_inner_smul_left,
      inner_ternaryCholeskyVec]
    have hcol (k : Fin 3) : ∑ j : Fin 3, (M k j : ℝ) * (S j i : ℝ) =
        if k = i then (N : ℝ) else 0 := by
      have hentry := congrFun (congrFun hMS k) i
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero] at hentry
      exact_mod_cast hentry
    have hsum : (c 0 : ℝ) * (2 * (S 0 i : ℝ)) + (c 1 : ℝ) * (2 * (S 1 i : ℝ)) +
          (c 2 : ℝ) * (2 * (S 2 i : ℝ)) =
        2 * ∑ k : Fin 3, (w k : ℝ) * ∑ j : Fin 3, (M k j : ℝ) * (S j i : ℝ) := by
      simp only [c, Fin.sum_univ_three]
      push_cast
      ring
    rw [hsum]
    simp only [hcol, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    ring
  · simp
  · intro u₁ u₂ _ _ h₁ h₂
    rw [inner_add_right, inner_add_right, h₁, h₂]
  · intro r u _ hu
    rw [real_inner_smul_right, real_inner_smul_right, hu]

/-! ### 3A. Tunnell's Ternary Lattices (`N = 32` and `N = 128`) -/

/-- Half-Gram matrix `diag(1, 2, 8)` for Tunnell's first ternary form `x² + 2y² + 8z²` (even Gram
matrix `2 • tunnellMat8 = diag(2, 4, 16)`). -/
def tunnellMat8 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 2, 0; 0, 0, 8]

/-- Half-Gram matrix `diag(1, 2, 32)` for Tunnell's second ternary form `x² + 2y² + 32z²` (even Gram
matrix `2 • tunnellMat32 = diag(2, 4, 64)`). -/
def tunnellMat32 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 2, 0; 0, 0, 32]

theorem two_smul_tunnellMat8 :
    (2 : ℤ) • tunnellMat8 = !![2, 0, 0; 0, 4, 0; 0, 0, 16] := by decide

theorem two_smul_tunnellMat32 :
    (2 : ℤ) • tunnellMat32 = !![2, 0, 0; 0, 4, 0; 0, 0, 64] := by decide

instance instPosDefTunnellMat8 : PosDefTernary tunnellMat8 where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  pos₁ := by decide
  pos₂ := by decide
  pos₃ := by decide

instance instPosDefTunnellMat32 : PosDefTernary tunnellMat32 where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  pos₁ := by decide
  pos₂ := by decide
  pos₃ := by decide

/-- Tunnell's first rank-3 even lattice in `EuclideanSpace ℝ (Fin 3)`, generated by the orthogonal
diagonal vectors `!(√2, 0, 0)`, `!(0, 2, 0)`, `!(0, 0, 4)`. -/
noncomputable abbrev tunnellLattice8 : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  evenTernaryLattice tunnellMat8

/-- Tunnell's second rank-3 even lattice in `EuclideanSpace ℝ (Fin 3)`, generated by the orthogonal
diagonal vectors `!(√2, 0, 0)`, `!(0, 2, 0)`, `!(0, 0, 8)`. -/
noncomputable abbrev tunnellLattice32 : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  evenTernaryLattice tunnellMat32

/-- Explicit diagonal verification of the generators `!(√2, 2, 4)` of `tunnellLattice8`. -/
theorem ternaryCholeskyVec_tunnellMat8 :
    ternaryCholeskyVec tunnellMat8 0 = WithLp.toLp 2 ![√2, 0, 0] ∧
      ternaryCholeskyVec tunnellMat8 1 = WithLp.toLp 2 ![0, 2, 0] ∧
      ternaryCholeskyVec tunnellMat8 2 = WithLp.toLp 2 ![0, 0, 4] := by
  have h16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [ternaryCholeskyVec, tunnellMat8]
  · ext j; fin_cases j <;> simp [ternaryCholeskyVec, tunnellMat8]
  · ext j; fin_cases j <;> simp [ternaryCholeskyVec, tunnellMat8, Matrix.det_fin_three, h16]

/-- Explicit diagonal verification of the generators `!(√2, 2, 8)` of `tunnellLattice32`. -/
theorem ternaryCholeskyVec_tunnellMat32 :
    ternaryCholeskyVec tunnellMat32 0 = WithLp.toLp 2 ![√2, 0, 0] ∧
      ternaryCholeskyVec tunnellMat32 1 = WithLp.toLp 2 ![0, 2, 0] ∧
      ternaryCholeskyVec tunnellMat32 2 = WithLp.toLp 2 ![0, 0, 8] := by
  have h64 : √(64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [ternaryCholeskyVec, tunnellMat32]
  · ext j; fin_cases j <;> simp [ternaryCholeskyVec, tunnellMat32]
  · ext j; fin_cases j <;> simp [ternaryCholeskyVec, tunnellMat32, Matrix.det_fin_three, h64]

theorem isEven_tunnellLattice8 : IsEven tunnellLattice8 :=
  isEven_evenTernaryLattice tunnellMat8

theorem isEven_tunnellLattice32 : IsEven tunnellLattice32 :=
  isEven_evenTernaryLattice tunnellMat32

theorem gaussSign_tunnellLattice8 :
    (latticeModule isEven_tunnellLattice8).gaussSign = (3 : ZMod 8) :=
  gaussSign_evenTernaryLattice tunnellMat8

theorem gaussSign_tunnellLattice32 :
    (latticeModule isEven_tunnellLattice32).gaussSign = (3 : ZMod 8) :=
  gaussSign_evenTernaryLattice tunnellMat32

theorem weilRep_tunnellLattice8_s_pow_four :
    (weilRep (latticeModule isEven_tunnellLattice8)
      (isNondegenerate_latticeModule isEven_tunnellLattice8) (s ^ 4) :
        Module.End ℂ (latticeModule isEven_tunnellLattice8 → ℂ)) = -1 :=
  weilRep_evenTernaryLattice_s_pow_four tunnellMat8

theorem weilRep_tunnellLattice32_s_pow_four :
    (weilRep (latticeModule isEven_tunnellLattice32)
      (isNondegenerate_latticeModule isEven_tunnellLattice32) (s ^ 4) :
        Module.End ℂ (latticeModule isEven_tunnellLattice32 → ℂ)) = -1 :=
  weilRep_evenTernaryLattice_s_pow_four tunnellMat32

theorem not_exists_weilRep_tunnellLattice8_comp_toSL :
    ¬ ∃ ρ : SL(2, ℤ) →* (Module.End ℂ (latticeModule isEven_tunnellLattice8 → ℂ))ˣ,
      weilRep (latticeModule isEven_tunnellLattice8)
        (isNondegenerate_latticeModule isEven_tunnellLattice8) = ρ.comp toSL :=
  not_exists_weilRep_evenTernaryLattice_comp_toSL tunnellMat8

theorem not_exists_weilRep_tunnellLattice32_comp_toSL :
    ¬ ∃ ρ : SL(2, ℤ) →* (Module.End ℂ (latticeModule isEven_tunnellLattice32 → ℂ))ˣ,
      weilRep (latticeModule isEven_tunnellLattice32)
        (isNondegenerate_latticeModule isEven_tunnellLattice32) = ρ.comp toSL :=
  not_exists_weilRep_evenTernaryLattice_comp_toSL tunnellMat32

private noncomputable def scaledThetaTerm (m : ℕ) (τ : ℂ) (k : ℤ) : ℂ :=
  cexp (2 * π * I * ((m : ℂ) * (k : ℂ) ^ 2) * τ)

private theorem summable_norm_scaledThetaTerm (m : ℕ) [NeZero m] (τ : ℍ) :
    Summable fun k : ℤ ↦ ‖scaledThetaTerm m (τ : ℂ) k‖ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have him : 0 < ((m : ℂ) * (τ : ℂ)).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hm) τ.im_pos
  let τm : ℍ := ⟨(m : ℂ) * (τ : ℂ), him⟩
  refine (TauTrack.Hub.CodeTheta.summable_norm_halfTerm τm).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  simp only [scaledThetaTerm, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hk_cast : (k : ℂ) ^ 2 = (((k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hre_mul (r : ℝ) : ((r : ℂ) * I * (τ : ℂ)).re = -r * τ.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have hre1 : (2 * π * I * ((m : ℂ) * (k : ℂ) ^ 2) * (τ : ℂ)).re =
      -2 * Real.pi * (m : ℝ) * (k : ℝ) ^ 2 * τ.im := by
    have : 2 * π * I * ((m : ℂ) * (k : ℂ) ^ 2) * (τ : ℂ) =
        ((2 * Real.pi * (m : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ) * I * (τ : ℂ) := by
      rw [hk_cast]; push_cast; ring
    rw [this, hre_mul]
    ring
  have hre2 : (π * I * ((k : ℂ) ^ 2 / 2) * (τm : ℂ)).re =
      -(Real.pi / 2) * (m : ℝ) * (k : ℝ) ^ 2 * τ.im := by
    have : π * I * ((k : ℂ) ^ 2 / 2) * (τm : ℂ) =
        (((Real.pi / 2) * (m : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ) * I * (τ : ℂ) := by
      simp only [τm]
      rw [hk_cast]
      push_cast
      ring
    rw [this, hre_mul]
    ring
  rw [hre1, hre2]
  have hpos : 0 ≤ Real.pi * (m : ℝ) * (k : ℝ) ^ 2 * τ.im := by positivity
  linarith

private theorem thetaScaled_eq_tsum (m : ℕ) (τ : ℂ) :
    Siegel.PlusSpace.thetaScaled m τ = ∑' k : ℤ, scaledThetaTerm m τ k := by
  rw [Siegel.PlusSpace.thetaScaled, jacobiTheta]
  refine tsum_congr fun k ↦ ?_
  simp only [scaledThetaTerm]
  congr 1
  ring

/-- **The `0`-component of `thetaVec isEven_tunnellLattice8` is the exact Tunnell generating series
`∑_{v ∈ ℤ³} q^{x² + 2y² + 8z²} = tunnellTheta₈ τ`.** -/
theorem thetaVec_tunnellLattice8_zero (τ : ℍ) :
    thetaVec isEven_tunnellLattice8 τ 0 =
      (∑' v : ℤ × ℤ × ℤ,
        cexp (2 * π * I * ((v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 : ℤ) : ℂ) * τ)) ∧
    thetaVec isEven_tunnellLattice8 τ 0 = Siegel.PlusSpace.tunnellTheta₈ τ := by
  have htsum : thetaVec isEven_tunnellLattice8 τ 0 =
      ∑' v : ℤ × ℤ × ℤ,
        cexp (2 * π * I * ((v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 : ℤ) : ℂ) * τ) := by
    rw [thetaVec_evenTernaryLattice_zero_eq_tsum tunnellMat8 τ]
    refine tsum_congr fun v ↦ ?_
    have htf : tf tunnellMat8 v.1 v.2.1 v.2.2 = v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 := by
      simp [tf, tunnellMat8]; ring
    rw [htf]
  refine ⟨htsum, htsum.trans ?_⟩
  rw [Siegel.PlusSpace.tunnellTheta₈, Pi.mul_apply, Pi.mul_apply, thetaScaled_eq_tsum 1,
    thetaScaled_eq_tsum 2, thetaScaled_eq_tsum 8]
  have hs1 := summable_norm_scaledThetaTerm 1 τ
  have hs2 := summable_norm_scaledThetaTerm 2 τ
  have hs8 := summable_norm_scaledThetaTerm 8 τ
  have hs28 : Summable fun yz : ℤ × ℤ ↦
      ‖scaledThetaTerm 2 (τ : ℂ) yz.1 * scaledThetaTerm 8 (τ : ℂ) yz.2‖ := by
    simp_rw [norm_mul]
    exact hs2.mul_of_nonneg hs8 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  rw [mul_assoc (∑' k : ℤ, scaledThetaTerm 1 (τ : ℂ) k),
    tsum_mul_tsum_of_summable_norm hs2 hs8,
    tsum_mul_tsum_of_summable_norm hs1 hs28]
  refine tsum_congr fun v ↦ ?_
  simp only [scaledThetaTerm, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The `0`-component of `thetaVec isEven_tunnellLattice32` is the exact Tunnell generating series
`∑_{v ∈ ℤ³} q^{x² + 2y² + 32z²} = tunnellTheta₃₂ τ`.** -/
theorem thetaVec_tunnellLattice32_zero (τ : ℍ) :
    thetaVec isEven_tunnellLattice32 τ 0 =
      (∑' v : ℤ × ℤ × ℤ,
        cexp (2 * π * I * ((v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 : ℤ) : ℂ) * τ)) ∧
    thetaVec isEven_tunnellLattice32 τ 0 = Siegel.PlusSpace.tunnellTheta₃₂ τ := by
  have htsum : thetaVec isEven_tunnellLattice32 τ 0 =
      ∑' v : ℤ × ℤ × ℤ,
        cexp (2 * π * I * ((v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 : ℤ) : ℂ) * τ) := by
    rw [thetaVec_evenTernaryLattice_zero_eq_tsum tunnellMat32 τ]
    refine tsum_congr fun v ↦ ?_
    have htf : tf tunnellMat32 v.1 v.2.1 v.2.2 = v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 := by
      simp [tf, tunnellMat32]; ring
    rw [htf]
  refine ⟨htsum, htsum.trans ?_⟩
  rw [Siegel.PlusSpace.tunnellTheta₃₂, Pi.mul_apply, Pi.mul_apply, thetaScaled_eq_tsum 1,
    thetaScaled_eq_tsum 2, thetaScaled_eq_tsum 32]
  have hs1 := summable_norm_scaledThetaTerm 1 τ
  have hs2 := summable_norm_scaledThetaTerm 2 τ
  have hs32 := summable_norm_scaledThetaTerm 32 τ
  have hs232 : Summable fun yz : ℤ × ℤ ↦
      ‖scaledThetaTerm 2 (τ : ℂ) yz.1 * scaledThetaTerm 32 (τ : ℂ) yz.2‖ := by
    simp_rw [norm_mul]
    exact hs2.mul_of_nonneg hs32 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  rw [mul_assoc (∑' k : ℤ, scaledThetaTerm 1 (τ : ℂ) k),
    tsum_mul_tsum_of_summable_norm hs2 hs32,
    tsum_mul_tsum_of_summable_norm hs1 hs232]
  refine tsum_congr fun v ↦ ?_
  simp only [scaledThetaTerm, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Weight-`3/2` vector-valued `Γ₀(4)` transformation law for `tunnellLattice8` via `rhoShimura`. -/
theorem thetaVec_tunnellLattice8_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    thetaVec isEven_tunnellLattice8 (γ • τ) =
      thetaAutomorphy γ τ ^ 3 •
        (rhoShimura isEven_tunnellLattice8 ⟨γ, hγ⟩ :
          Module.End ℂ (latticeModule isEven_tunnellLattice8 → ℂ))
            (thetaVec isEven_tunnellLattice8 τ) :=
  thetaVec_evenTernaryLattice_smul_gamma0 tunnellMat8 hγ τ

/-- Weight-`3/2` vector-valued `Γ₀(4)` transformation law for `tunnellLattice32` via `rhoShimura`. -/
theorem thetaVec_tunnellLattice32_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    thetaVec isEven_tunnellLattice32 (γ • τ) =
      thetaAutomorphy γ τ ^ 3 •
        (rhoShimura isEven_tunnellLattice32 ⟨γ, hγ⟩ :
          Module.End ℂ (latticeModule isEven_tunnellLattice32 → ℂ))
            (thetaVec isEven_tunnellLattice32 τ) :=
  thetaVec_evenTernaryLattice_smul_gamma0 tunnellMat32 hγ τ

/-- Discriminant torsion `(16 : ℤ) • x = 0` on `tunnellLattice8` and triviality of `rhoShimura`
on `U₃₂ = (1 0; 32 1)`. -/
theorem rhoShimura_tunnellLattice8_u32 :
    rhoShimura isEven_tunnellLattice8 ⟨u4NMat 8, u4NMat_mem_gamma0_four 8⟩ = 1 :=
  rhoShimura_u4NMat_of_two_mul_zsmul isEven_tunnellLattice8 8
    (two_mul_zsmul_evenTernaryLatticeModule tunnellMat8
      (M := !![8, 0, 0; 0, 4, 0; 0, 0, 1]) (by decide))

/-- Discriminant torsion `(64 : ℤ) • x = 0` on `tunnellLattice32` and triviality of `rhoShimura`
on `U₁₂₈ = (1 0; 128 1)`. -/
theorem rhoShimura_tunnellLattice32_u128 :
    rhoShimura isEven_tunnellLattice32 ⟨u4NMat 32, u4NMat_mem_gamma0_four 32⟩ = 1 :=
  rhoShimura_u4NMat_of_two_mul_zsmul isEven_tunnellLattice32 32
    (two_mul_zsmul_evenTernaryLatticeModule tunnellMat32
      (M := !![32, 0, 0; 0, 16, 0; 0, 0, 1]) (by decide))

/-- **Tunnell's weight-`3/2` difference `2 θ_{32} - θ_8`** realized as the `0`-component difference
of our rank-3 metaplectic lattices, transforming by `HalfIntegralLaw 128 3 1` and encoding the odd
Fourier coefficients of `tunnellSeries 1`. -/
theorem tunnell_metaplectic_difference_law :
    Siegel.PlusSpace.HalfIntegralLaw 128 3 1
      (fun z ↦ 2 * Siegel.PlusSpace.tunnellTheta₃₂ z - Siegel.PlusSpace.tunnellTheta₈ z) ∧
    ∀ τ : ℍ,
      2 * thetaVec isEven_tunnellLattice32 τ 0 - thetaVec isEven_tunnellLattice8 τ 0 =
        2 * Siegel.PlusSpace.tunnellTheta₃₂ τ - Siegel.PlusSpace.tunnellTheta₈ τ :=
  ⟨(Siegel.PlusSpace.halfIntegralLaw_tunnellTheta₃₂.const_mul 2).sub
      (Siegel.PlusSpace.halfIntegralLaw_tunnellTheta₈.of_dvd (by norm_num)),
    fun τ ↦ by
      rw [(thetaVec_tunnellLattice32_zero τ).2, (thetaVec_tunnellLattice8_zero τ).2]⟩

/-! ### 3B. Gross's Level-`11` Ternary Lattices (`2 · S1` and `2 · S2`) -/

theorem two_smul_S1 : (2 : ℤ) • S1 = !![8, 0, 4; 0, 22, 0; 4, 0, 24] := by decide

theorem two_smul_S2 : (2 : ℤ) • S2 = !![6, 2, 4; 2, 30, 16; 4, 16, 32] := by decide

instance instPosDefS1 : PosDefTernary S1 where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  pos₁ := by decide
  pos₂ := by decide
  pos₃ := by decide

instance instPosDefS2 : PosDefTernary S2 where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  pos₁ := by decide
  pos₂ := by decide
  pos₃ := by decide

/-- Gross's first level-`11` rank-3 even lattice in `EuclideanSpace ℝ (Fin 3)` (`2 · S1`). -/
noncomputable abbrev grossLattice11_1 : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  evenTernaryLattice S1

/-- Gross's second level-`11` rank-3 even lattice in `EuclideanSpace ℝ (Fin 3)` (`2 · S2`). -/
noncomputable abbrev grossLattice11_2 : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  evenTernaryLattice S2

theorem isEven_grossLattice11_1 : IsEven grossLattice11_1 := isEven_evenTernaryLattice S1

theorem isEven_grossLattice11_2 : IsEven grossLattice11_2 := isEven_evenTernaryLattice S2

theorem gaussSign_grossLattice11_1 :
    (latticeModule isEven_grossLattice11_1).gaussSign = (3 : ZMod 8) :=
  gaussSign_evenTernaryLattice S1

theorem gaussSign_grossLattice11_2 :
    (latticeModule isEven_grossLattice11_2).gaussSign = (3 : ZMod 8) :=
  gaussSign_evenTernaryLattice S2

theorem weilRep_grossLattice11_1_s_pow_four :
    (weilRep (latticeModule isEven_grossLattice11_1)
      (isNondegenerate_latticeModule isEven_grossLattice11_1) (s ^ 4) :
        Module.End ℂ (latticeModule isEven_grossLattice11_1 → ℂ)) = -1 :=
  weilRep_evenTernaryLattice_s_pow_four S1

theorem weilRep_grossLattice11_2_s_pow_four :
    (weilRep (latticeModule isEven_grossLattice11_2)
      (isNondegenerate_latticeModule isEven_grossLattice11_2) (s ^ 4) :
        Module.End ℂ (latticeModule isEven_grossLattice11_2 → ℂ)) = -1 :=
  weilRep_evenTernaryLattice_s_pow_four S2

theorem not_exists_weilRep_grossLattice11_1_comp_toSL :
    ¬ ∃ ρ : SL(2, ℤ) →* (Module.End ℂ (latticeModule isEven_grossLattice11_1 → ℂ))ˣ,
      weilRep (latticeModule isEven_grossLattice11_1)
        (isNondegenerate_latticeModule isEven_grossLattice11_1) = ρ.comp toSL :=
  not_exists_weilRep_evenTernaryLattice_comp_toSL S1

theorem not_exists_weilRep_grossLattice11_2_comp_toSL :
    ¬ ∃ ρ : SL(2, ℤ) →* (Module.End ℂ (latticeModule isEven_grossLattice11_2 → ℂ))ˣ,
      weilRep (latticeModule isEven_grossLattice11_2)
        (isNondegenerate_latticeModule isEven_grossLattice11_2) = ρ.comp toSL :=
  not_exists_weilRep_evenTernaryLattice_comp_toSL S2

/-- `0`-component generating series and `ternSet S1` `q`-expansion for `grossLattice11_1`. -/
theorem thetaVec_grossLattice11_1_zero (τ : ℍ) :
    thetaVec isEven_grossLattice11_1 τ 0 =
      (∑' v : ℤ × ℤ × ℤ, cexp (2 * π * I * (tf S1 v.1 v.2.1 v.2.2 : ℂ) * τ)) ∧
    HasSum (fun n : ℕ ↦ ((ternSet S1 n).ncard : ℂ) * Periodic.qParam 1 (τ : ℂ) ^ n)
      (thetaVec isEven_grossLattice11_1 τ 0) :=
  ⟨thetaVec_evenTernaryLattice_zero_eq_tsum S1 τ,
    hasSum_thetaVec_evenTernaryLattice_zero S1 τ⟩

/-- `0`-component generating series and `ternSet S2` `q`-expansion for `grossLattice11_2`. -/
theorem thetaVec_grossLattice11_2_zero (τ : ℍ) :
    thetaVec isEven_grossLattice11_2 τ 0 =
      (∑' v : ℤ × ℤ × ℤ, cexp (2 * π * I * (tf S2 v.1 v.2.1 v.2.2 : ℂ) * τ)) ∧
    HasSum (fun n : ℕ ↦ ((ternSet S2 n).ncard : ℂ) * Periodic.qParam 1 (τ : ℂ) ^ n)
      (thetaVec isEven_grossLattice11_2 τ 0) :=
  ⟨thetaVec_evenTernaryLattice_zero_eq_tsum S2 τ,
    hasSum_thetaVec_evenTernaryLattice_zero S2 τ⟩

/-- Weight-`3/2` vector-valued `Γ₀(4)` transformation laws for `grossLattice11_1` and
`grossLattice11_2`. -/
theorem thetaVec_grossLattice11_1_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    thetaVec isEven_grossLattice11_1 (γ • τ) =
      thetaAutomorphy γ τ ^ 3 •
        (rhoShimura isEven_grossLattice11_1 ⟨γ, hγ⟩ :
          Module.End ℂ (latticeModule isEven_grossLattice11_1 → ℂ))
            (thetaVec isEven_grossLattice11_1 τ) :=
  thetaVec_evenTernaryLattice_smul_gamma0 S1 hγ τ

theorem thetaVec_grossLattice11_2_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    thetaVec isEven_grossLattice11_2 (γ • τ) =
      thetaAutomorphy γ τ ^ 3 •
        (rhoShimura isEven_grossLattice11_2 ⟨γ, hγ⟩ :
          Module.End ℂ (latticeModule isEven_grossLattice11_2 → ℂ))
            (thetaVec isEven_grossLattice11_2 τ) :=
  thetaVec_evenTernaryLattice_smul_gamma0 S2 hγ τ

/-- Discriminant torsion `(44 : ℤ) • x = 0` (`N = 22`) on both level-`11` Gross lattices. -/
theorem rhoShimura_grossLattice11_u88 :
    rhoShimura isEven_grossLattice11_1 ⟨u4NMat 22, u4NMat_mem_gamma0_four 22⟩ = 1 ∧
      rhoShimura isEven_grossLattice11_2 ⟨u4NMat 22, u4NMat_mem_gamma0_four 22⟩ = 1 :=
  ⟨rhoShimura_u4NMat_of_two_mul_zsmul isEven_grossLattice11_1 22
      (two_mul_zsmul_evenTernaryLatticeModule S1
        (M := !![6, 0, -1; 0, 2, 0; -1, 0, 2]) (by decide)),
    rhoShimura_u4NMat_of_two_mul_zsmul isEven_grossLattice11_2 22
      (two_mul_zsmul_evenTernaryLatticeModule S2
        (M := !![8, 0, -1; 0, 2, -1; -1, -1, 2]) (by decide))⟩

/-- **Gross's level-`11` weight-`3/2` ternary theta difference** `θ_{S1} - θ_{S2}`, realized inside
the `(O(3), Mp₂(ℤ))` metaplectic framework: its `q`-series has Fourier coefficients
`#(ternSet S1 n) - #(ternSet S2 n)` (equal to `grossM11 (-n)` for `n ≥ 1`), and on `Γ₀(4)` it
transforms with weight `3/2` (`thetaAutomorphy γ τ ^ 3`). -/
noncomputable def grossThetaDiff11 (τ : ℍ) : ℂ :=
  thetaVec isEven_grossLattice11_1 τ 0 - thetaVec isEven_grossLattice11_2 τ 0

theorem hasSum_grossThetaDiff11 (τ : ℍ) :
    HasSum
      (fun n : ℕ ↦
        (((ternSet S1 n).ncard : ℂ) - ((ternSet S2 n).ncard : ℂ)) * Periodic.qParam 1 (τ : ℂ) ^ n)
      (grossThetaDiff11 τ) := by
  refine ((thetaVec_grossLattice11_1_zero τ).2.sub
    (thetaVec_grossLattice11_2_zero τ).2).congr_fun fun n ↦ ?_
  ring

theorem grossThetaDiff11_coeff_eq_grossM11 {n : ℕ} (hn : 0 < n) :
    (((ternSet S1 n).ncard : ℤ) - ((ternSet S2 n).ncard : ℤ)) = grossM11 (-(n : ℤ)) := by
  have hD : -(n : ℤ) < 0 := by omega
  rw [grossM11, emb1, emb2, ncard_embSet_O1 hD, ncard_embSet_O2 hD, neg_neg]

theorem grossThetaDiff11_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    grossThetaDiff11 (γ • τ) =
      thetaAutomorphy γ τ ^ 3 *
        ((rhoShimura isEven_grossLattice11_1 ⟨γ, hγ⟩ :
            Module.End ℂ (latticeModule isEven_grossLattice11_1 → ℂ))
              (thetaVec isEven_grossLattice11_1 τ) 0 -
          (rhoShimura isEven_grossLattice11_2 ⟨γ, hγ⟩ :
            Module.End ℂ (latticeModule isEven_grossLattice11_2 → ℂ))
              (thetaVec isEven_grossLattice11_2 τ) 0) := by
  rw [grossThetaDiff11, thetaVec_grossLattice11_1_smul_gamma0 hγ τ,
    thetaVec_grossLattice11_2_smul_gamma0 hγ τ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_sub]

/-! ### 3C. Gross's Level-`37` Ternary Lattices (`2 · SA` and `2 · SC`) -/

theorem two_smul_SA : (2 : ℤ) • SA = !![16, -4, -8; -4, 38, 2; -8, 2, 78] := by decide

theorem two_smul_SC : (2 : ℤ) • SC = !![30, 4, 14; 4, 40, -8; 14, -8, 46] := by decide

instance instPosDefSA : PosDefTernary SA where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  pos₁ := by decide
  pos₂ := by decide
  pos₃ := by decide

instance instPosDefSC : PosDefTernary SC where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  pos₁ := by decide
  pos₂ := by decide
  pos₃ := by decide

/-- Gross's first level-`37` rank-3 even lattice in `EuclideanSpace ℝ (Fin 3)` (`2 · SA`). -/
noncomputable abbrev grossLattice37_A : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  evenTernaryLattice SA

/-- Gross's second level-`37` rank-3 even lattice in `EuclideanSpace ℝ (Fin 3)` (`2 · SC`). -/
noncomputable abbrev grossLattice37_C : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) :=
  evenTernaryLattice SC

theorem isEven_grossLattice37_A : IsEven grossLattice37_A := isEven_evenTernaryLattice SA

theorem isEven_grossLattice37_C : IsEven grossLattice37_C := isEven_evenTernaryLattice SC

theorem gaussSign_grossLattice37_A :
    (latticeModule isEven_grossLattice37_A).gaussSign = (3 : ZMod 8) :=
  gaussSign_evenTernaryLattice SA

theorem gaussSign_grossLattice37_C :
    (latticeModule isEven_grossLattice37_C).gaussSign = (3 : ZMod 8) :=
  gaussSign_evenTernaryLattice SC

theorem weilRep_grossLattice37_A_s_pow_four :
    (weilRep (latticeModule isEven_grossLattice37_A)
      (isNondegenerate_latticeModule isEven_grossLattice37_A) (s ^ 4) :
        Module.End ℂ (latticeModule isEven_grossLattice37_A → ℂ)) = -1 :=
  weilRep_evenTernaryLattice_s_pow_four SA

theorem weilRep_grossLattice37_C_s_pow_four :
    (weilRep (latticeModule isEven_grossLattice37_C)
      (isNondegenerate_latticeModule isEven_grossLattice37_C) (s ^ 4) :
        Module.End ℂ (latticeModule isEven_grossLattice37_C → ℂ)) = -1 :=
  weilRep_evenTernaryLattice_s_pow_four SC

theorem not_exists_weilRep_grossLattice37_A_comp_toSL :
    ¬ ∃ ρ : SL(2, ℤ) →* (Module.End ℂ (latticeModule isEven_grossLattice37_A → ℂ))ˣ,
      weilRep (latticeModule isEven_grossLattice37_A)
        (isNondegenerate_latticeModule isEven_grossLattice37_A) = ρ.comp toSL :=
  not_exists_weilRep_evenTernaryLattice_comp_toSL SA

theorem not_exists_weilRep_grossLattice37_C_comp_toSL :
    ¬ ∃ ρ : SL(2, ℤ) →* (Module.End ℂ (latticeModule isEven_grossLattice37_C → ℂ))ˣ,
      weilRep (latticeModule isEven_grossLattice37_C)
        (isNondegenerate_latticeModule isEven_grossLattice37_C) = ρ.comp toSL :=
  not_exists_weilRep_evenTernaryLattice_comp_toSL SC

/-- `0`-component generating series and `ternSet SA` `q`-expansion for `grossLattice37_A`. -/
theorem thetaVec_grossLattice37_A_zero (τ : ℍ) :
    thetaVec isEven_grossLattice37_A τ 0 =
      (∑' v : ℤ × ℤ × ℤ, cexp (2 * π * I * (tf SA v.1 v.2.1 v.2.2 : ℂ) * τ)) ∧
    HasSum (fun n : ℕ ↦ ((ternSet SA n).ncard : ℂ) * Periodic.qParam 1 (τ : ℂ) ^ n)
      (thetaVec isEven_grossLattice37_A τ 0) :=
  ⟨thetaVec_evenTernaryLattice_zero_eq_tsum SA τ,
    hasSum_thetaVec_evenTernaryLattice_zero SA τ⟩

/-- `0`-component generating series and `ternSet SC` `q`-expansion for `grossLattice37_C`. -/
theorem thetaVec_grossLattice37_C_zero (τ : ℍ) :
    thetaVec isEven_grossLattice37_C τ 0 =
      (∑' v : ℤ × ℤ × ℤ, cexp (2 * π * I * (tf SC v.1 v.2.1 v.2.2 : ℂ) * τ)) ∧
    HasSum (fun n : ℕ ↦ ((ternSet SC n).ncard : ℂ) * Periodic.qParam 1 (τ : ℂ) ^ n)
      (thetaVec isEven_grossLattice37_C τ 0) :=
  ⟨thetaVec_evenTernaryLattice_zero_eq_tsum SC τ,
    hasSum_thetaVec_evenTernaryLattice_zero SC τ⟩

/-- Weight-`3/2` vector-valued `Γ₀(4)` transformation laws for `grossLattice37_A` and
`grossLattice37_C`. -/
theorem thetaVec_grossLattice37_A_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    thetaVec isEven_grossLattice37_A (γ • τ) =
      thetaAutomorphy γ τ ^ 3 •
        (rhoShimura isEven_grossLattice37_A ⟨γ, hγ⟩ :
          Module.End ℂ (latticeModule isEven_grossLattice37_A → ℂ))
            (thetaVec isEven_grossLattice37_A τ) :=
  thetaVec_evenTernaryLattice_smul_gamma0 SA hγ τ

theorem thetaVec_grossLattice37_C_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    thetaVec isEven_grossLattice37_C (γ • τ) =
      thetaAutomorphy γ τ ^ 3 •
        (rhoShimura isEven_grossLattice37_C ⟨γ, hγ⟩ :
          Module.End ℂ (latticeModule isEven_grossLattice37_C → ℂ))
            (thetaVec isEven_grossLattice37_C τ) :=
  thetaVec_evenTernaryLattice_smul_gamma0 SC hγ τ

/-- Discriminant torsion `(148 : ℤ) • x = 0` (`N = 74`) on both level-`37` Gross lattices. -/
theorem rhoShimura_grossLattice37_u296 :
    rhoShimura isEven_grossLattice37_A ⟨u4NMat 74, u4NMat_mem_gamma0_four 74⟩ = 1 ∧
      rhoShimura isEven_grossLattice37_C ⟨u4NMat 74, u4NMat_mem_gamma0_four 74⟩ = 1 :=
  ⟨rhoShimura_u4NMat_of_two_mul_zsmul isEven_grossLattice37_A 74
      (two_mul_zsmul_evenTernaryLatticeModule SA
        (M := !![10, 1, 1; 1, 4, 0; 1, 0, 2]) (by decide)),
    rhoShimura_u4NMat_of_two_mul_zsmul isEven_grossLattice37_C 74
      (two_mul_zsmul_evenTernaryLatticeModule SC
        (M := !![6, -1, -2; -1, 4, 1; -2, 1, 4]) (by decide))⟩

/-- **Gross's level-`37` weight-`3/2` ternary theta difference** `θ_{SA} - θ_{SC}`, realized inside
the `(O(3), Mp₂(ℤ))` metaplectic framework: its `q`-series has Fourier coefficients
`#(ternSet SA n) - #(ternSet SC n)` (equal to `grossM (-n)` for `n ≥ 1`), and on `Γ₀(4)` it
transforms with weight `3/2` (`thetaAutomorphy γ τ ^ 3`). -/
noncomputable def grossThetaDiff37 (τ : ℍ) : ℂ :=
  thetaVec isEven_grossLattice37_A τ 0 - thetaVec isEven_grossLattice37_C τ 0

theorem hasSum_grossThetaDiff37 (τ : ℍ) :
    HasSum
      (fun n : ℕ ↦
        (((ternSet SA n).ncard : ℂ) - ((ternSet SC n).ncard : ℂ)) * Periodic.qParam 1 (τ : ℂ) ^ n)
      (grossThetaDiff37 τ) := by
  refine ((thetaVec_grossLattice37_A_zero τ).2.sub
    (thetaVec_grossLattice37_C_zero τ).2).congr_fun fun n ↦ ?_
  ring

theorem grossThetaDiff37_coeff_eq_grossM {n : ℕ} (hn : 0 < n) :
    (((ternSet SA n).ncard : ℤ) - ((ternSet SC n).ncard : ℤ)) = grossM (-(n : ℤ)) := by
  have hD : -(n : ℤ) < 0 := by omega
  rw [grossM, embA, embC, ncard_embSet_R1 hD, ncard_embSet_R2 hD, neg_neg]

theorem grossThetaDiff37_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (τ : ℍ) :
    grossThetaDiff37 (γ • τ) =
      thetaAutomorphy γ τ ^ 3 *
        ((rhoShimura isEven_grossLattice37_A ⟨γ, hγ⟩ :
            Module.End ℂ (latticeModule isEven_grossLattice37_A → ℂ))
              (thetaVec isEven_grossLattice37_A τ) 0 -
          (rhoShimura isEven_grossLattice37_C ⟨γ, hγ⟩ :
            Module.End ℂ (latticeModule isEven_grossLattice37_C → ℂ))
              (thetaVec isEven_grossLattice37_C τ) 0) := by
  rw [grossThetaDiff37, thetaVec_grossLattice37_A_smul_gamma0 hγ τ,
    thetaVec_grossLattice37_C_smul_gamma0 hγ τ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_sub]

end TernaryRealizations

end TauTrack.Braiding.MetaplecticHoweBridge
