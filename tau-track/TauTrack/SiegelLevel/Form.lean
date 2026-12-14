import TauTrack.SiegelLevel.Character
import TauTrack.Siegel.ThetaHolomorphic

/-!
# Siegel modular forms of degree `n`, weight `k`, level `N` and character `χ`

* `SiegelLevelForm n k N χ`: holomorphic functions `F` on `ℍ_n` with
  `F ∣[k] γ = χ(det D) · F` for `γ = (A B; C D) ∈ Γ₀⁽ⁿ⁾(N)`, and with every `F ∣[k] γ`,
  `γ ∈ Sp(2n, ℤ)`, bounded on a region `Im Z ≥ c · 1` (boundedness at every cusp; for `n ≥ 2`
  the Koecher principle makes this automatic, for `n = 1` it is the usual condition).
* `SiegelLevelForm.map_smul`: the law `F(γ·Z) = χ(det D) · det(CZ + D)^k · F(Z)`.
* `SiegelLevelForm.ofLevelOne`, `SiegelLevelForm.restrict`: forms of level one, and the passage
  from level `N` to a multiple `M` of `N`.
* `slash_siegelTheta_eq`: every slash `Θ_L ∣[k] γ`, `γ ∈ Sp(2n, ℤ)`, is a linear combination of
  the components of the vector-valued theta series; hence it is bounded at infinity.
* `thetaLevelForm hL hk hN`: **the theta series of degree `n` of an even lattice `L` of rank
  `2k` and level dividing `N` is a Siegel modular form of weight `k`, level `N` and character
  `χ_L`** (the nebentypus of `L`, raised to modulus `N`).
* `thetaLevelFormOne`: the same with the trivial character, when `χ_L = 1`.
-/

open Matrix Complex Module
open scoped Real RealInnerProductSpace MatrixGroups

namespace TauTrack.SiegelLevel

open TauCeti FiniteQuadraticModule ZLattice
open TauTrack.Braiding TauTrack.Braiding.SiegelMetaplecticTower
open TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A Siegel modular form of degree `n`, weight `k`, level `N` and character `χ`.** -/
structure SiegelLevelForm (n : Type*) [Fintype n] [DecidableEq n] (k : ℤ) (N : ℕ)
    (χ : DirichletCharacter ℂ N) where
  /-- The underlying function on the Siegel upper half-space. -/
  toFun : SiegelUpperHalfSpace n → ℂ
  holo : IsHolomorphic toFun
  /-- `F ∣[k] γ = χ(det D) · F` for `γ ∈ Γ₀⁽ⁿ⁾(N)`. -/
  slash_eq : ∀ γ : Gamma0 n N,
    slash k (ofInt (γ : symplecticGroup n ℤ)) toFun = χ (detDHom n N γ) • toFun
  /-- Boundedness at every cusp. -/
  bdd : ∀ γ : symplecticGroup n ℤ, IsBoundedAtInfinity (slash k (ofInt γ) toFun)

theorem isBoundedAtInfinity_smul {F : SiegelUpperHalfSpace n → ℂ} (c : ℂ)
    (hF : IsBoundedAtInfinity F) : IsBoundedAtInfinity (c • F) := by
  obtain ⟨c', B, h⟩ := hF
  refine ⟨c', ‖c‖ * B, fun Z hZ ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (h Z hZ) (norm_nonneg c)

namespace SiegelLevelForm

variable {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}

instance : FunLike (SiegelLevelForm n k N χ) (SiegelUpperHalfSpace n) ℂ where
  coe := toFun
  coe_injective := fun F G h ↦ by cases F; cases G; congr

@[ext] theorem ext {F G : SiegelLevelForm n k N χ} (h : ∀ Z, F Z = G Z) : F = G :=
  DFunLike.ext F G h

/-- **The transformation law** `F(γ·Z) = χ(det D) · det(CZ + D)^k · F(Z)` for
`γ ∈ Γ₀⁽ⁿ⁾(N)`. -/
theorem map_smul (F : SiegelLevelForm n k N χ) (γ : Gamma0 n N) (Z : SiegelUpperHalfSpace n) :
    F (ofInt (γ : symplecticGroup n ℤ) • Z) =
      χ (detDHom n N γ) * j (ofInt (γ : symplecticGroup n ℤ)).1 Z.1 ^ k * F Z := by
  have h := congrFun (F.slash_eq γ) Z
  have hj := j_ne_zero (ofInt (γ : symplecticGroup n ℤ)).2 Z.2
  rw [slash_apply, _root_.zpow_neg, Pi.smul_apply, smul_eq_mul] at h
  change F.toFun _ = _ * F.toFun Z
  rw [mul_assoc, mul_left_comm, ← h, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hj), one_mul]

instance : Zero (SiegelLevelForm n k N χ) where
  zero :=
    { toFun := 0
      holo := (0 : SiegelModularForm n k).holo
      slash_eq := fun γ ↦ by funext Z; simp [slash_apply]
      bdd := fun γ ↦ ⟨0, 0, fun Z _ ↦ by simp [slash_apply]⟩ }

instance : Add (SiegelLevelForm n k N χ) where
  add F G :=
    { toFun := F.toFun + G.toFun
      holo := by
        rw [IsHolomorphic, SiegelModularForm.extend_add]
        exact F.holo.add G.holo
      slash_eq := fun γ ↦ by rw [slash_add, F.slash_eq, G.slash_eq, smul_add]
      bdd := fun γ ↦ by
        rw [slash_add]
        exact (F.bdd γ).add (G.bdd γ) }

instance : SMul ℂ (SiegelLevelForm n k N χ) where
  smul c F :=
    { toFun := c • F.toFun
      holo := by
        rw [IsHolomorphic, SiegelModularForm.extend_smul]
        exact F.holo.const_smul c
      slash_eq := fun γ ↦ by rw [slash_smul, F.slash_eq, smul_comm]
      bdd := fun γ ↦ by
        rw [slash_smul]
        exact isBoundedAtInfinity_smul c (F.bdd γ) }

@[simp] theorem zero_apply (Z : SiegelUpperHalfSpace n) : (0 : SiegelLevelForm n k N χ) Z = 0 :=
  rfl

@[simp] theorem add_apply (F G : SiegelLevelForm n k N χ) (Z : SiegelUpperHalfSpace n) :
    (F + G) Z = F Z + G Z := rfl

@[simp] theorem smul_apply (c : ℂ) (F : SiegelLevelForm n k N χ) (Z : SiegelUpperHalfSpace n) :
    (c • F) Z = c * F Z := rfl

/-- A Siegel modular form for `Sp(2n, ℤ)` is a form of level `1` with the trivial character. -/
def ofLevelOne (F : SiegelModularForm n k) : SiegelLevelForm n k 1 1 where
  toFun := F.toFun
  holo := F.holo
  slash_eq γ := by
    rw [F.slash_eq, MulChar.one_apply (isUnit_of_subsingleton _), one_smul]
  bdd γ := by
    rw [F.slash_eq]
    exact F.bdd

/-- Transport along an equality of characters. -/
def congrChar {χ' : DirichletCharacter ℂ N} (h : χ = χ') (F : SiegelLevelForm n k N χ) :
    SiegelLevelForm n k N χ' where
  toFun := F.toFun
  holo := F.holo
  slash_eq γ := by rw [← h, F.slash_eq]
  bdd := F.bdd

@[simp] theorem congrChar_apply {χ' : DirichletCharacter ℂ N} (h : χ = χ')
    (F : SiegelLevelForm n k N χ) (Z : SiegelUpperHalfSpace n) : F.congrChar h Z = F Z := rfl

end SiegelLevelForm

/-- The character raised from modulus `d` to a multiple `N`, at `det D` of `γ ∈ Γ₀⁽ⁿ⁾(N)`. -/
theorem changeLevel_apply_detDHom {d N : ℕ} (h : d ∣ N) (χ : DirichletCharacter ℂ d)
    (γ : Gamma0 n N) :
    DirichletCharacter.changeLevel h χ (detDHom n N γ) =
      χ ((dDet (γ : symplecticGroup n ℤ) : ℤ) : ZMod d) := by
  have hu : IsUnit (detDHom n N γ) := (Group.isUnit γ).map (detDHom n N)
  rw [← hu.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd χ h hu.unit, hu.unit_spec,
    detDHom_apply, ZMod.cast_intCast h]

namespace SiegelLevelForm

variable {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}

/-- A form of level `N` is a form of level `M` for every multiple `M` of `N`. -/
def restrict {M : ℕ} (h : N ∣ M) (F : SiegelLevelForm n k N χ) :
    SiegelLevelForm n k M (DirichletCharacter.changeLevel h χ) where
  toFun := F.toFun
  holo := F.holo
  slash_eq γ := by
    rw [changeLevel_apply_detDHom h χ γ]
    exact F.slash_eq ⟨γ, Gamma0_mono h γ.2⟩
  bdd := F.bdd

@[simp] theorem restrict_apply {M : ℕ} (h : N ∣ M) (F : SiegelLevelForm n k N χ)
    (Z : SiegelUpperHalfSpace n) : F.restrict h Z = F Z := rfl

end SiegelLevelForm

/-! ## The theta series -/

section Theta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- A linear form of the vector-valued theta series is bounded at infinity. -/
theorem isBoundedAtInfinity_linear_siegelThetaVec (hL : IsEven L)
    (ℓ : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ℂ) :
    IsBoundedAtInfinity fun Z : SiegelUpperHalfSpace n ↦ ℓ (siegelThetaVec hL Z.1) := by
  classical
  have : Fintype (n → latticeModule hL) := Fintype.ofFinite _
  have hB : ∀ a : n → latticeModule hL, ∃ B : ℝ, ∀ Z : Matrix n n ℂ,
      (Z.map Complex.im - (1 : ℝ) • (1 : Matrix n n ℝ)).PosSemidef →
        ‖siegelThetaVec hL Z a‖ ≤ B := fun a ↦
    ⟨_, fun Z hZ ↦ norm_siegelThetaShift_le L _ one_pos hZ⟩
  choose B hB using hB
  refine ⟨1, ∑ a, B a * ‖ℓ fun b ↦ if a = b then 1 else 0‖, fun Z hZ ↦ ?_⟩
  change ‖ℓ (siegelThetaVec hL Z.1)‖ ≤ _
  rw [LinearMap.pi_apply_eq_sum_univ ℓ (siegelThetaVec hL Z.1)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB a Z.1 hZ) (norm_nonneg _)

/-- **Every slash of the theta series is a linear form of the vector-valued theta series.** -/
theorem slash_siegelTheta_eq (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (γ : symplecticGroup n ℤ) :
    ∃ ℓ : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ℂ,
      slash (k : ℤ) (ofInt γ) (fun Z : SiegelUpperHalfSpace n ↦ siegelTheta L Z.1) =
        fun Z ↦ ℓ (siegelThetaVec hL Z.1) := by
  obtain ⟨R, hR⟩ := exists_isWeilOperator hL hk γ
  refine ⟨LinearMap.proj 0 ∘ₗ R, funext fun Z ↦ ?_⟩
  have h := congrFun (hR.theta Z) 0
  rw [siegelThetaVec_zero, Pi.smul_apply, smul_eq_mul] at h
  have hj := j_ne_zero (ofInt γ).2 Z.2
  rw [slash_apply, h, _root_.zpow_neg, zpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hj), one_mul]
  rfl

/-- **The theta series of degree `n` as a Siegel modular form with level.** For an even lattice
`L` of rank `2k` and level dividing `N`, `Z ↦ Θ_L(Z)` is a Siegel modular form of degree `n`,
weight `k`, level `N` and character `χ_L`. -/
noncomputable def thetaLevelForm (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) :
    SiegelLevelForm n k N (DirichletCharacter.changeLevel hN (hL.nebentypus ℂ ⟨k, by omega⟩)) where
  toFun := fun Z ↦ siegelTheta L Z.1
  holo := isHolomorphic_siegelTheta L
  slash_eq γ := by
    funext Z
    have hj := j_ne_zero (ofInt (γ : symplecticGroup n ℤ)).2 Z.2
    rw [slash_apply, siegelTheta_smul_eq_nebentypus hL hk hN γ Z, Pi.smul_apply, smul_eq_mul,
      changeLevel_apply_detDHom, _root_.zpow_neg, zpow_natCast, mul_assoc, mul_left_comm,
      inv_mul_cancel_left₀ (pow_ne_zero _ hj)]
  bdd γ := by
    obtain ⟨ℓ, hℓ⟩ := slash_siegelTheta_eq (n := n) hL hk γ
    rw [hℓ]
    exact isBoundedAtInfinity_linear_siegelThetaVec hL ℓ

@[simp] theorem thetaLevelForm_apply (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (Z : SiegelUpperHalfSpace n) :
    thetaLevelForm hL hk hN Z = siegelTheta L Z.1 := rfl

/-- The theta series as a form with the trivial character, when the nebentypus of `L` is
trivial. -/
noncomputable def thetaLevelFormOne (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) : SiegelLevelForm n k N 1 :=
  (thetaLevelForm hL hk hN).congrChar (by rw [hχ, DirichletCharacter.changeLevel_one])

@[simp] theorem thetaLevelFormOne_apply (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) (Z : SiegelUpperHalfSpace n) :
    thetaLevelFormOne hL hk hN hχ Z = siegelTheta L Z.1 := rfl

end Theta

end TauTrack.SiegelLevel
