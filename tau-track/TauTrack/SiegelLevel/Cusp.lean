import TauTrack.SiegelLevel.Klingen
import TauTrack.SiegelLevel.Yoshida
import TauTrack.S52.Hecke37
import TauTrack.Siegel.SiegelPhiBridge

/-!
# Siegel's `Φ` at every cusp, and cusp forms with level

For a function `F` on `ℍ_{n+1}` and `γ ∈ Sp(2(n+1), ℤ)`, the value of Siegel's operator on the
slash `F|γ` is the limit of `(F|γ)(diag(Z, it))` as `t → ∞`, a function of `Z ∈ ℍ_n`.

## Theta series

Let `L` be an even lattice of rank `2k`, level dividing `N`, with discriminant module `A` and
multiplier `χ_L` on `Γ₀(N)`. With the Weil operators `R(γ)` of `Covariance.lean`,
`(Θ_L|γ)(Z) = (R(γ) Θ(Z))(0)`, so the limit is `(R(γ) (Θ⁽ⁿ⁾(Z) ⊗ δ₀))(0)`
(`tendsto_slash_siegelTheta_pinch`). Hence, for `γ₀ ∈ Γ₀⁽ⁿ⁺¹⁾(N)` and `KRel q q'`:

* `Φ(Θ_L | γ₀ q) = χ_L(γ₀) · Θ_L⁽ⁿ⁾ | q'` (`tendsto_slash_siegelTheta_pinch_of_kRel`);
* `Φ(Θ_L | γ₀ J q) = χ_L(γ₀) · (−i)^k |A|^{−1/2} · Θ_L⁽ⁿ⁾ | J q'`
  (`tendsto_slash_siegelTheta_pinch_of_kRel_gJ`), from the value at `0` of the finite Fourier
  transform of `f ⊗ δ₀` (`gJ_pad_zero`).

`BoundaryPair k N χ κ F G` records these two laws for a pair of functions; it is stable under
sums and scalar multiples. When `N` is prime, the decomposition of `Klingen.lean` covers all of
`Sp(2(n+1), ℤ)`, so a boundary pair with `G = 0` has `Φ(F|γ) = 0` for every `γ`
(`BoundaryPair.tendsto_zero`).

## Cusp forms

`SiegelLevelForm.IsCuspForm F`: `Φ(F|γ) = 0` for every `γ ∈ Sp(2(n+1), ℤ)`.

* `yoshidaCusp11Form_isCuspForm`, `yoshidaCusp11Form_ne_zero`: the Yoshida lift at level `11` is
  a non-zero cusp form of degree `2`, weight `2` on `Γ₀⁽²⁾(11)`;
* `yoshidaCusp37bForm_isCuspForm`, `yoshidaCusp37bForm_ne_zero`: the same at level `37`;
* `boundaryPair_yoshidaDiag37aForm`, `yoshidaDiag37aForm_fin_one`: the boundary values of
  `yoshidaDiag37a` at every cusp are `cusp37a | q'` and `−(1/37) · cusp37a | J q'`; it is not a
  cusp form (`yoshidaDiag37aForm_not_isCuspForm`);
* `SiegelLevelForm.IsCuspFormAlong e F`, for an index type identified with `n ⊕ Fin 1` by `e`:
  the same statement after reindexing; `yoshidaCusp11Form_fin_two_isCuspForm` and
  `yoshidaCusp37bForm_fin_two_isCuspForm` are the statements for the index type `Fin 2`;
* `yoshidaCusp32Form`, `boundaryPair_yoshidaCusp32Form`, `tendsto_yoshidaCusp32Form_pinch_zero`:
  the lift at level `32` as a form with level, with `Φ = 0` on the two double cosets
  `Γ₀⁽²⁾(32)·P` and `Γ₀⁽²⁾(32)·J·P`.
-/

open Matrix Complex Module Filter Topology
open scoped Real RealInnerProductSpace MatrixGroups

namespace TauTrack.SiegelLevel

open TauCeti FiniteQuadraticModule ZLattice
open TauTrack.Braiding TauTrack.Braiding.SiegelMetaplecticTower
open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky
open TauTrack.GrossZagier TauTrack.GrossZagier.YoshidaGenusTwo TauTrack.S52
open TauTrack.GrossZagier.TunnellQuaternions (gramR1 gramR2 gramI12)

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The limit of a slash of the theta series -/

section Theta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- The slash of the theta series by `γ` is the zeroth component of `R(γ) Θ`. -/
theorem slash_siegelTheta_apply (hL : IsEven L) {γ : symplecticGroup n ℤ}
    {R : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ)}
    (hR : IsWeilOperator hL k γ R) (Z : SiegelUpperHalfSpace n) :
    slash (k : ℤ) (ofInt γ) (fun W : SiegelUpperHalfSpace n ↦ siegelTheta L W.1) Z =
      R (siegelThetaVec hL Z.1) 0 := by
  have h := congrFun (hR.theta Z) 0
  rw [siegelThetaVec_zero, Pi.smul_apply, smul_eq_mul] at h
  have hj := j_ne_zero (ofInt γ).2 Z.2
  rw [slash_apply, h, _root_.zpow_neg, zpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hj), one_mul]

/-- **Siegel's `Φ` on a slash of the theta series**: the limit of `(Θ_L|γ)(diag(Z, it))` is
`(R(γ) (Θ⁽ⁿ⁾(Z) ⊗ δ₀))(0)`. -/
theorem tendsto_slash_siegelTheta_pinch (hL : IsEven L)
    {γ : symplecticGroup (n ⊕ Fin 1) ℤ}
    {R : ((n ⊕ Fin 1 → latticeModule hL) → ℂ) →ₗ[ℂ] ((n ⊕ Fin 1 → latticeModule hL) → ℂ)}
    (hR : IsWeilOperator hL k γ R) (Z : SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ slash (k : ℤ) (ofInt γ)
        (fun W : SiegelUpperHalfSpace (n ⊕ Fin 1) ↦ siegelTheta L W.1) (pinch Z t)) atTop
      (𝓝 (R (pad (siegelThetaVec hL Z.1)) 0)) := by
  simp_rw [slash_siegelTheta_apply hL hR]
  exact ((continuous_apply 0).tendsto _).comp
    (((LinearMap.continuous_of_finiteDimensional R).tendsto _).comp
      (tendsto_siegelThetaVec_pinch_pad hL Z))

/-! ## The Fourier transform of `f ⊗ δ₀` at `0` -/

theorem weilFSiegel_apply_zero {m : Type*} [Fintype m] [DecidableEq m]
    (A : FiniteQuadraticModule) [Fintype A] (f : (m → A) → ℂ) :
    weilFSiegel A f 0 = ((Nat.card A : ℝ) ^ (-(Fintype.card m : ℝ) / 2)) • ∑ b : m → A, f b := by
  rw [weilFSiegel_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [prod_expCircle_neg_pairing, pairC_zero_left, inv_one, one_mul]

theorem sum_pad {X : Type*} [Zero X] [Fintype X] (g : (n → X) → ℂ) :
    ∑ b : n ⊕ Fin 1 → X, pad g b = ∑ b : n → X, g b := by
  classical
  calc ∑ b : n ⊕ Fin 1 → X, pad g b
      = ∑ b ∈ Finset.univ.image (fun b' : n → X ↦ (Sum.elim b' 0 : n ⊕ Fin 1 → X)),
          pad g b :=
        (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ pad_apply_of_ne g fun h0 ↦
          hb (Finset.mem_image.mpr
            ⟨b ∘ Sum.inl, Finset.mem_univ _, (eq_elim_zero_of_inr h0).symm⟩)).symm
    _ = ∑ b' : n → X, pad g (Sum.elim b' 0) :=
        Finset.sum_image fun x _ y _ h ↦ funext fun i ↦ congrFun h (Sum.inl i)
    _ = ∑ b : n → X, g b := by simp

/-- The Weil operator of `J` in degree `n + 1` on `f ⊗ δ₀`, at `0`: it is `(−i)^k |A|^{−1/2}`
times the value at `0` of the Weil operator of `J` in degree `n` on `f`. -/
theorem gJ_pad_zero (hL : IsEven L) (k : ℕ) (g : (n → latticeModule hL) → ℂ) :
    (((-I) ^ (Fintype.card (n ⊕ Fin 1) * k)) • weilFSiegel (latticeModule hL)) (pad g) 0 =
      ((-I) ^ k * (((Nat.card (latticeModule hL) : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) *
        (((-I) ^ (Fintype.card n * k)) • weilFSiegel (latticeModule hL)) g 0 := by
  classical
  let _ : Fintype (latticeModule hL) := Fintype.ofFinite _
  have hpos : (0 : ℝ) < Nat.card (latticeModule hL) := Nat.cast_pos.mpr Nat.card_pos
  have hr : (Nat.card (latticeModule hL) : ℝ) ^ (-(Fintype.card (n ⊕ Fin 1) : ℝ) / 2) =
      (Nat.card (latticeModule hL) : ℝ) ^ (-(1 : ℝ) / 2) *
        (Nat.card (latticeModule hL) : ℝ) ^ (-(Fintype.card n : ℝ) / 2) := by
    rw [← Real.rpow_add hpos]
    congr 1
    rw [Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  rw [LinearMap.smul_apply, Pi.smul_apply, LinearMap.smul_apply, Pi.smul_apply,
    weilFSiegel_apply_zero, weilFSiegel_apply_zero, sum_pad, hr, Fintype.card_sum,
    Fintype.card_fin, add_mul, one_mul, pow_add]
  simp only [Complex.real_smul, smul_eq_mul, ofReal_mul]
  ring

/-! ## The two boundary laws of the theta series -/

/-- **`Φ(Θ_L | γ₀ q) = χ_L(γ₀) · Θ_L⁽ⁿ⁾ | q'`** for `γ₀ ∈ Γ₀⁽ⁿ⁺¹⁾(N)` and `KRel q q'`. -/
theorem tendsto_slash_siegelTheta_pinch_of_kRel (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    {N : ℕ} (hN : level L ∣ N) (γ₀ : Gamma0 (n ⊕ Fin 1) N)
    {q : symplecticGroup (n ⊕ Fin 1) ℤ} {q' : symplecticGroup n ℤ} (hK : KRel q q')
    (Z : SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ slash (k : ℤ) (ofInt ((γ₀ : symplecticGroup (n ⊕ Fin 1) ℤ) * q))
        (fun W : SiegelUpperHalfSpace (n ⊕ Fin 1) ↦ siegelTheta L W.1) (pinch Z t)) atTop
      (𝓝 (thetaMultiplier hL hk hN γ₀ *
        slash (k : ℤ) (ofInt q') (fun W : SiegelUpperHalfSpace n ↦ siegelTheta L W.1) Z)) := by
  obtain ⟨Rq, Rq', hRq, hRq', hpad⟩ := hK.boundaryOp hL hk
  obtain ⟨R₀, hR₀⟩ := exists_isWeilOperator hL hk (γ₀ : symplecticGroup (n ⊕ Fin 1) ℤ)
  obtain ⟨c, hc⟩ := exists_eval_zero_of_mem_Gamma0 hL hN γ₀.2 hR₀
  have hcm : thetaMultiplier hL hk hN γ₀ = c :=
    thetaMultiplier_eq_of_isWeilOperator hL hk hN γ₀ hR₀ hc
  have h := tendsto_slash_siegelTheta_pinch hL (hR₀.mul hRq) Z
  rw [LinearMap.comp_apply, hc, hpad, pad_zero, ← slash_siegelTheta_apply hL hRq' Z,
    ← hcm] at h
  exact h

/-- **`Φ(Θ_L | γ₀ J q) = χ_L(γ₀) · (−i)^k |A|^{−1/2} · Θ_L⁽ⁿ⁾ | J q'`** for
`γ₀ ∈ Γ₀⁽ⁿ⁺¹⁾(N)` and `KRel q q'`. -/
theorem tendsto_slash_siegelTheta_pinch_of_kRel_gJ (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) {N : ℕ} (hN : level L ∣ N) (γ₀ : Gamma0 (n ⊕ Fin 1) N)
    {q : symplecticGroup (n ⊕ Fin 1) ℤ} {q' : symplecticGroup n ℤ} (hK : KRel q q')
    (Z : SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦
        slash (k : ℤ) (ofInt ((γ₀ : symplecticGroup (n ⊕ Fin 1) ℤ) * gJ * q))
          (fun W : SiegelUpperHalfSpace (n ⊕ Fin 1) ↦ siegelTheta L W.1) (pinch Z t)) atTop
      (𝓝 (thetaMultiplier hL hk hN γ₀ *
          ((-I) ^ k * (((Nat.card (latticeModule hL) : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) *
        slash (k : ℤ) (ofInt (gJ * q'))
          (fun W : SiegelUpperHalfSpace n ↦ siegelTheta L W.1) Z)) := by
  obtain ⟨Rq, Rq', hRq, hRq', hpad⟩ := hK.boundaryOp hL hk
  obtain ⟨R₀, hR₀⟩ := exists_isWeilOperator hL hk (γ₀ : symplecticGroup (n ⊕ Fin 1) ℤ)
  obtain ⟨c, hc⟩ := exists_eval_zero_of_mem_Gamma0 hL hN γ₀.2 hR₀
  have hcm : thetaMultiplier hL hk hN γ₀ = c :=
    thetaMultiplier_eq_of_isWeilOperator hL hk hN γ₀ hR₀ hc
  have hJ := isWeilOperator_gJ (n := n ⊕ Fin 1) hL hk
  have hJ' := isWeilOperator_gJ (n := n) hL hk
  have hs := slash_siegelTheta_apply hL (hJ'.mul hRq') Z
  rw [LinearMap.comp_apply] at hs
  have h := tendsto_slash_siegelTheta_pinch hL ((hR₀.mul hJ).mul hRq) Z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, hpad, gJ_pad_zero, ← hs, ← hcm,
    ← mul_assoc] at h
  exact h

end Theta

/-! ## Boundary pairs -/

/-- `BoundaryPair k N χ κ F G`: for `γ₀ ∈ Γ₀⁽ⁿ⁺¹⁾(N)` and `KRel q q'`,
`Φ(F | γ₀ q) = χ(γ₀) · G | q'` and `Φ(F | γ₀ J q) = χ(γ₀) κ · G | J q'`. -/
structure BoundaryPair (k : ℤ) (N : ℕ) (χ : Gamma0 (n ⊕ Fin 1) N → ℂ) (κ : ℂ)
    (F : SiegelUpperHalfSpace (n ⊕ Fin 1) → ℂ) (G : SiegelUpperHalfSpace n → ℂ) : Prop where
  /-- The law on `Γ₀·P`. -/
  tendsto : ∀ (γ₀ : Gamma0 (n ⊕ Fin 1) N) {q : symplecticGroup (n ⊕ Fin 1) ℤ}
    {q' : symplecticGroup n ℤ}, KRel q q' → ∀ Z : SiegelUpperHalfSpace n,
      Tendsto (fun t : ℝ ↦
        slash k (ofInt ((γ₀ : symplecticGroup (n ⊕ Fin 1) ℤ) * q)) F (pinch Z t)) atTop
        (𝓝 (χ γ₀ * slash k (ofInt q') G Z))
  /-- The law on `Γ₀·J·P`. -/
  tendsto_gJ : ∀ (γ₀ : Gamma0 (n ⊕ Fin 1) N) {q : symplecticGroup (n ⊕ Fin 1) ℤ}
    {q' : symplecticGroup n ℤ}, KRel q q' → ∀ Z : SiegelUpperHalfSpace n,
      Tendsto (fun t : ℝ ↦
        slash k (ofInt ((γ₀ : symplecticGroup (n ⊕ Fin 1) ℤ) * gJ * q)) F (pinch Z t)) atTop
        (𝓝 (χ γ₀ * κ * slash k (ofInt (gJ * q')) G Z))

namespace BoundaryPair

variable {k : ℤ} {N : ℕ} {χ : Gamma0 (n ⊕ Fin 1) N → ℂ} {κ : ℂ}
  {F F₁ F₂ : SiegelUpperHalfSpace (n ⊕ Fin 1) → ℂ} {G G₁ G₂ : SiegelUpperHalfSpace n → ℂ}

theorem add (h₁ : BoundaryPair k N χ κ F₁ G₁) (h₂ : BoundaryPair k N χ κ F₂ G₂) :
    BoundaryPair k N χ κ (F₁ + F₂) (G₁ + G₂) where
  tendsto γ₀ q q' hK Z := by
    have h := (h₁.tendsto γ₀ hK Z).add (h₂.tendsto γ₀ hK Z)
    simp only [slash_add, Pi.add_apply, mul_add]
    exact h
  tendsto_gJ γ₀ q q' hK Z := by
    have h := (h₁.tendsto_gJ γ₀ hK Z).add (h₂.tendsto_gJ γ₀ hK Z)
    simp only [slash_add, Pi.add_apply, mul_add]
    exact h

theorem smul (c : ℂ) (h : BoundaryPair k N χ κ F G) : BoundaryPair k N χ κ (c • F) (c • G) where
  tendsto γ₀ q q' hK Z := by
    have h' := (h.tendsto γ₀ hK Z).const_mul c
    simp only [slash_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact h'
  tendsto_gJ γ₀ q q' hK Z := by
    have h' := (h.tendsto_gJ γ₀ hK Z).const_mul c
    simp only [slash_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact h'

theorem slash_zero (k : ℤ) (M : symplecticGroup n ℝ) :
    slash k M (0 : SiegelUpperHalfSpace n → ℂ) = 0 := by
  funext Z
  simp [slash_apply]

/-- **Vanishing at every cusp**: for a prime level, a boundary pair `(F, 0)` has `Φ(F|γ) = 0`
for every `γ ∈ Sp(2(n+1), ℤ)`. -/
theorem tendsto_zero [Fact N.Prime] (h : BoundaryPair k N χ κ F 0)
    (γ : symplecticGroup (n ⊕ Fin 1) ℤ) (Z : SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ slash k (ofInt γ) F (pinch Z t)) atTop (𝓝 0) := by
  obtain ⟨γ₀, hγ₀, q, q', hK, rfl | rfl⟩ := exists_decomposition N γ
  · have h1 := h.tendsto ⟨γ₀, hγ₀⟩ hK Z
    rwa [slash_zero, Pi.zero_apply, mul_zero] at h1
  · have h1 := h.tendsto_gJ ⟨γ₀, hγ₀⟩ hK Z
    rwa [slash_zero, Pi.zero_apply, mul_zero] at h1

/-- **The boundary value at every cusp**: for a prime level and a boundary pair `(F, G)`, every
`Φ(F|γ)` is a constant times a slash of `G` by an element of `Sp(2n, ℤ)`; the constant is
`χ(γ₀)` or `χ(γ₀) κ` for some `γ₀ ∈ Γ₀⁽ⁿ⁺¹⁾(N)`. -/
theorem exists_boundary [Fact N.Prime] (h : BoundaryPair k N χ κ F G)
    (γ : symplecticGroup (n ⊕ Fin 1) ℤ) :
    ∃ (γ₀ : Gamma0 (n ⊕ Fin 1) N) (γ' : symplecticGroup n ℤ) (c : ℂ),
      (c = χ γ₀ ∨ c = χ γ₀ * κ) ∧ ∀ Z : SiegelUpperHalfSpace n,
        Tendsto (fun t : ℝ ↦ slash k (ofInt γ) F (pinch Z t)) atTop
          (𝓝 (c * slash k (ofInt γ') G Z)) := by
  obtain ⟨γ₀, hγ₀, q, q', hK, rfl | rfl⟩ := exists_decomposition N γ
  · exact ⟨⟨γ₀, hγ₀⟩, q', _, Or.inl rfl, h.tendsto ⟨γ₀, hγ₀⟩ hK⟩
  · exact ⟨⟨γ₀, hγ₀⟩, gJ * q', _, Or.inr rfl, h.tendsto_gJ ⟨γ₀, hγ₀⟩ hK⟩

end BoundaryPair

/-- **The theta series of consecutive degrees form a boundary pair.** -/
theorem boundaryPair_siegelTheta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}
    (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ} (hN : level L ∣ N) :
    BoundaryPair (n := n) (k : ℤ) N (thetaMultiplier hL hk hN)
      ((-I) ^ k * (((Nat.card (latticeModule hL) : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ))
      (fun W ↦ siegelTheta L W.1) (fun W ↦ siegelTheta L W.1) where
  tendsto γ₀ _ _ hK Z := tendsto_slash_siegelTheta_pinch_of_kRel hL hk hN γ₀ hK Z
  tendsto_gJ γ₀ _ _ hK Z := tendsto_slash_siegelTheta_pinch_of_kRel_gJ hL hk hN γ₀ hK Z

/-! ## Cusp forms -/

/-- **A Siegel cusp form with level**: Siegel's `Φ` vanishes on every slash of `F` by
`Sp(2(n+1), ℤ)`, that is, `(F|γ)(diag(Z, it)) → 0` as `t → ∞` for every `γ` and every
`Z ∈ ℍ_n`. -/
def SiegelLevelForm.IsCuspForm {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    (F : SiegelLevelForm (n ⊕ Fin 1) k N χ) : Prop :=
  ∀ (γ : symplecticGroup (n ⊕ Fin 1) ℤ) (Z : SiegelUpperHalfSpace n),
    Tendsto (fun t : ℝ ↦ slash k (ofInt γ) F (pinch Z t)) atTop (𝓝 0)

/-! ## Quaternary lattices -/

section Quat

variable {N : ℕ} [NeZero N] (c : EvenQuatGram N) [PosDefEvenQuaternary c.G]

theorem thetaMultiplier_evenQuaternaryLattice (γ : Gamma0 n N) :
    thetaMultiplier (isEven_evenQuaternaryLattice c.G) finrank_quat
      (level_evenQuaternaryLattice_dvd c) γ = 1 :=
  thetaMultiplier_eq _ _ _ γ fun Z ↦ by
    have h := (quatThetaForm c n).map_smul γ Z
    rw [quatThetaForm_apply, quatThetaForm_apply,
      MulChar.one_apply ((Group.isUnit γ).map (detDHom n N)), one_mul] at h
    rw [one_mul]
    exact_mod_cast h

theorem card_latticeModule_evenQuaternaryLattice :
    Nat.card (latticeModule (isEven_evenQuaternaryLattice c.G)) = N ^ 2 := by
  rw [← card_discriminantGroup_evenQuaternaryLattice c]
  exact (Nat.card_congr (latticeEquiv (isEven_evenQuaternaryLattice c.G)).toEquiv).symm

/-- **The quaternary theta series of consecutive degrees form a boundary pair** with trivial
multiplier and constant `−1/N`. -/
theorem boundaryPair_quatThetaForm :
    BoundaryPair (n := n) 2 N (fun _ ↦ 1) (-(1 / (N : ℂ))) (quatThetaForm c (n ⊕ Fin 1))
      (quatThetaForm c n) := by
  have hb := boundaryPair_siegelTheta (n := n) (isEven_evenQuaternaryLattice c.G) finrank_quat
    (level_evenQuaternaryLattice_dvd c)
  have hχ : ⇑(thetaMultiplier (n := n ⊕ Fin 1) (isEven_evenQuaternaryLattice c.G) finrank_quat
      (level_evenQuaternaryLattice_dvd c)) = fun _ ↦ 1 :=
    funext fun γ ↦ thetaMultiplier_evenQuaternaryLattice c γ
  have hκ : (-I) ^ 2 * (((Nat.card (latticeModule (isEven_evenQuaternaryLattice c.G)) : ℝ) ^
      (-(1 : ℝ) / 2) : ℝ) : ℂ) = -(1 / (N : ℂ)) := by
    have he : ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 := by norm_num
    rw [card_latticeModule_evenQuaternaryLattice, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg N), he, Real.rpow_neg_one, neg_sq, I_sq]
    push_cast
    ring
  rw [hχ, hκ] at hb
  exact hb

end Quat

/-! ## The Yoshida lifts -/

section Yoshida

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩

/-- **The Yoshida lifts at level `11` of consecutive degrees form a boundary pair**:
`Φ(F⁽ⁿ⁺¹⁾ | γ₀ q) = F⁽ⁿ⁾ | q'` and `Φ(F⁽ⁿ⁺¹⁾ | γ₀ J q) = −(1/11) · F⁽ⁿ⁾ | J q'`. -/
theorem boundaryPair_yoshidaCusp11Form :
    BoundaryPair (n := n) 2 11 (fun _ ↦ 1) (-(1 / ((11 : ℕ) : ℂ)))
      (yoshidaCusp11Form (n ⊕ Fin 1)) (yoshidaCusp11Form n) :=
  (((boundaryPair_quatThetaForm (n := n) gram1).smul 3).add
    (((boundaryPair_quatThetaForm gram2).smul (-2)).add
      ((boundaryPair_quatThetaForm gram12).smul (-1)))).smul (1 / 12)

/-- The same for `yoshidaCusp37b` at level `37`. -/
theorem boundaryPair_yoshidaCusp37bForm :
    BoundaryPair (n := n) 2 37 (fun _ ↦ 1) (-(1 / ((37 : ℕ) : ℂ)))
      (yoshidaCusp37bForm (n ⊕ Fin 1)) (yoshidaCusp37bForm n) :=
  ((boundaryPair_quatThetaForm (n := n) gramA).add
    ((boundaryPair_quatThetaForm gramB).add
      (((boundaryPair_quatThetaForm gramC).smul (-1)).add
        ((boundaryPair_quatThetaForm gramD).smul (-1))))).smul (1 / 2)

/-- **The boundary values of `yoshidaDiag37a` at every cusp**: for `γ₀ ∈ Γ₀⁽ⁿ⁺¹⁾(37)` and
`KRel q q'`, `Φ(F⁽ⁿ⁺¹⁾ | γ₀ q) = F⁽ⁿ⁾ | q'` and `Φ(F⁽ⁿ⁺¹⁾ | γ₀ J q) = −(1/37) · F⁽ⁿ⁾ | J q'`.
In degree `n = 1` the function `F⁽¹⁾` is the cusp form `cusp37a` of weight `2` on `Γ₀(37)`
(`yoshidaDiag37aForm_fin_one`). -/
theorem boundaryPair_yoshidaDiag37aForm :
    BoundaryPair (n := n) 2 37 (fun _ ↦ 1) (-(1 / ((37 : ℕ) : ℂ)))
      (yoshidaDiag37aForm (n ⊕ Fin 1)) (yoshidaDiag37aForm n) :=
  ((boundaryPair_quatThetaForm (n := n) gramC).add
    ((boundaryPair_quatThetaForm gramD).smul (-1))).smul (1 / 2)

theorem yoshidaCusp11Form_fin_one : ⇑(yoshidaCusp11Form (Fin 1)) = 0 := by
  funext Z
  rw [yoshidaCusp11Form_apply, ← DegreeOne.toSiegel_ofSiegel Z, DegreeOne.toSiegel_val]
  exact yoshidaCusp11_genus1 (DegreeOne.ofSiegel Z)

theorem yoshidaCusp37bForm_fin_one : ⇑(yoshidaCusp37bForm (Fin 1)) = 0 := by
  funext Z
  rw [yoshidaCusp37bForm_apply, ← DegreeOne.toSiegel_ofSiegel Z, DegreeOne.toSiegel_val]
  exact yoshidaCusp37b_genus1 (DegreeOne.ofSiegel Z)

/-- In degree one, `yoshidaDiag37a` is the cusp form `cusp37a` of weight `2` on `Γ₀(37)`. -/
theorem yoshidaDiag37aForm_fin_one (Z : SiegelUpperHalfSpace (Fin 1)) :
    yoshidaDiag37aForm (Fin 1) Z = cusp37a (DegreeOne.ofSiegel Z) := by
  rw [yoshidaDiag37aForm_apply, ← DegreeOne.toSiegel_ofSiegel Z, DegreeOne.toSiegel_val]
  exact yoshidaDiag37a_genus1 (DegreeOne.ofSiegel Z)

/-- **The Yoshida lift at level `11` is a Siegel cusp form of degree `2` and weight `2` on
`Γ₀⁽²⁾(11)`**: Siegel's `Φ` vanishes on every slash by `Sp(4, ℤ)`. -/
theorem yoshidaCusp11Form_isCuspForm : (yoshidaCusp11Form (Fin 1 ⊕ Fin 1)).IsCuspForm := by
  have h := boundaryPair_yoshidaCusp11Form (n := Fin 1)
  rw [yoshidaCusp11Form_fin_one] at h
  exact fun γ Z ↦ h.tendsto_zero γ Z

/-- The Yoshida lift at level `11` in degree `2` is not zero. -/
theorem yoshidaCusp11Form_ne_zero : yoshidaCusp11Form (Fin 1 ⊕ Fin 1) ≠ 0 := by
  obtain ⟨Z, hZ⟩ := exists_yoshidaCusp11_fin1Sum_ne_zero
  intro h
  apply hZ
  rw [← yoshidaCusp11Form_apply, h]
  rfl

/-- **The Yoshida lift `yoshidaCusp37b` is a Siegel cusp form of degree `2` and weight `2` on
`Γ₀⁽²⁾(37)`.** -/
theorem yoshidaCusp37bForm_isCuspForm : (yoshidaCusp37bForm (Fin 1 ⊕ Fin 1)).IsCuspForm := by
  have h := boundaryPair_yoshidaCusp37bForm (n := Fin 1)
  rw [yoshidaCusp37bForm_fin_one] at h
  exact fun γ Z ↦ h.tendsto_zero γ Z

/-- The Yoshida lift `yoshidaCusp37b` in degree `2` is not zero. -/
theorem yoshidaCusp37bForm_ne_zero : yoshidaCusp37bForm (Fin 1 ⊕ Fin 1) ≠ 0 := by
  obtain ⟨Z, hZ⟩ := exists_yoshidaCusp37b_fin1Sum_ne_zero
  intro h
  apply hZ
  rw [← yoshidaCusp37bForm_apply, h]
  rfl

/-- **`yoshidaDiag37a` is not a cusp form**: its boundary value at the standard cusp is the
non-zero cusp form `cusp37a` of degree one. -/
theorem yoshidaDiag37aForm_not_isCuspForm :
    ¬ (yoshidaDiag37aForm (Fin 1 ⊕ Fin 1)).IsCuspForm := by
  intro h
  apply cusp37a_ne_zero
  ext τ
  have h1 := h 1 (DegreeOne.toSiegel τ)
  simp only [map_one, slash_one, yoshidaDiag37aForm_apply] at h1
  exact tendsto_nhds_unique (tendsto_yoshidaDiag37a_pinch_cusp37a (DegreeOne.toSiegel τ)) h1

/-! ### Level `32` -/

/-- **The Yoshida lift at level `32` as a Siegel modular form of degree `n`, weight `2`, level
`32` and trivial character.** -/
noncomputable def yoshidaCusp32Form (n : Type*) [Fintype n] [DecidableEq n] :
    SiegelLevelForm n 2 32 1 :=
  ((1 : ℂ) / 6) • (quatThetaForm gramR1 n + ((-3 : ℂ) • quatThetaForm gramR2 n +
    (2 : ℂ) • quatThetaForm gramI12 n))

theorem yoshidaCusp32Form_apply (Z : SiegelUpperHalfSpace n) :
    yoshidaCusp32Form n Z = yoshidaCusp32 Z.1 := by
  simp only [yoshidaCusp32Form, SiegelLevelForm.smul_apply, SiegelLevelForm.add_apply,
    quatThetaForm_apply, yoshidaCusp32]
  ring

/-- **The Yoshida lifts at level `32` of consecutive degrees form a boundary pair**, with
constant `−1/32`. -/
theorem boundaryPair_yoshidaCusp32Form :
    BoundaryPair (n := n) 2 32 (fun _ ↦ 1) (-(1 / ((32 : ℕ) : ℂ)))
      (yoshidaCusp32Form (n ⊕ Fin 1)) (yoshidaCusp32Form n) :=
  ((boundaryPair_quatThetaForm (n := n) gramR1).add
    (((boundaryPair_quatThetaForm gramR2).smul (-3)).add
      ((boundaryPair_quatThetaForm gramI12).smul 2))).smul (1 / 6)

theorem yoshidaCusp32Form_fin_one : ⇑(yoshidaCusp32Form (Fin 1)) = 0 := by
  funext Z
  rw [yoshidaCusp32Form_apply, ← DegreeOne.toSiegel_ofSiegel Z, DegreeOne.toSiegel_val]
  exact yoshidaCusp32_genus1 (DegreeOne.ofSiegel Z)

/-- **`Φ` of the level-`32` lift vanishes on the double cosets `Γ₀⁽²⁾(32)·P` and
`Γ₀⁽²⁾(32)·J·P`** of `Sp(4, ℤ)`. -/
theorem tendsto_yoshidaCusp32Form_pinch_zero (γ₀ : Gamma0 (Fin 1 ⊕ Fin 1) 32)
    {q : symplecticGroup (Fin 1 ⊕ Fin 1) ℤ} {q' : symplecticGroup (Fin 1) ℤ} (hK : KRel q q')
    (Z : SiegelUpperHalfSpace (Fin 1)) :
    Tendsto (fun t : ℝ ↦ slash 2 (ofInt ((γ₀ : symplecticGroup (Fin 1 ⊕ Fin 1) ℤ) * q))
        (yoshidaCusp32Form (Fin 1 ⊕ Fin 1)) (pinch Z t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ slash 2 (ofInt ((γ₀ : symplecticGroup (Fin 1 ⊕ Fin 1) ℤ) * gJ * q))
        (yoshidaCusp32Form (Fin 1 ⊕ Fin 1)) (pinch Z t)) atTop (𝓝 0) := by
  have h := boundaryPair_yoshidaCusp32Form (n := Fin 1)
  rw [yoshidaCusp32Form_fin_one] at h
  have h1 := h.tendsto γ₀ hK Z
  have h2 := h.tendsto_gJ γ₀ hK Z
  rw [BoundaryPair.slash_zero, Pi.zero_apply, mul_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The Yoshida lift at level `32` in degree `2` is not zero. -/
theorem yoshidaCusp32Form_ne_zero : yoshidaCusp32Form (Fin 1 ⊕ Fin 1) ≠ 0 := by
  obtain ⟨Z, hZ⟩ := exists_yoshidaCusp32_fin1Sum_ne_zero
  intro h
  apply hZ
  rw [← yoshidaCusp32Form_apply, h]
  rfl

end Yoshida

/-! ## Other index types -/

section Reindex

variable {m : Type*} [Fintype m] [DecidableEq m] {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}

/-- The slash action commutes with reindexing along `e : m ≃ n`. -/
theorem slash_reindexPoint (e : m ≃ n) (k : ℤ) (M : symplecticGroup m ℝ)
    (F : SiegelUpperHalfSpace m → ℂ) (W : SiegelUpperHalfSpace n) :
    slash k M F (reindexPoint e.symm W) =
      slash k (reindexSp e ℝ M) (fun W' ↦ F (reindexPoint e.symm W')) W := by
  have hj : j (reindexSp e ℝ M).1 W.1 = j M.1 (reindexPoint e.symm W).1 := by
    have h := j_reindex e M.1 (reindexPoint e.symm W).1
    rw [← reindexPoint_val, reindexPoint_apply_symm] at h
    exact h
  have hp : reindexPoint e.symm (reindexSp e ℝ M • W) = M • reindexPoint e.symm W := by
    have h := reindexPoint_smul e M (reindexPoint e.symm W)
    rw [reindexPoint_apply_symm] at h
    rw [← h, reindexPoint_symm_apply]
  rw [slash_apply, slash_apply, hj, hp]

/-- **A Siegel cusp form with level, for an index type identified with `n ⊕ Fin 1`**: Siegel's
`Φ`, taken along the last index under `e`, vanishes on every slash of `F` by `Sp(2m, ℤ)`. -/
def SiegelLevelForm.IsCuspFormAlong (e : m ≃ n ⊕ Fin 1) (F : SiegelLevelForm m k N χ) : Prop :=
  ∀ (γ : symplecticGroup m ℤ) (Z : SiegelUpperHalfSpace n),
    Tendsto (fun t : ℝ ↦ slash k (ofInt γ) F (reindexPoint e.symm (pinch Z t))) atTop (𝓝 0)

theorem SiegelLevelForm.IsCuspForm.along (e : m ≃ n ⊕ Fin 1) {F : SiegelLevelForm m k N χ}
    {G : SiegelLevelForm (n ⊕ Fin 1) k N χ} (hG : G.IsCuspForm)
    (hFG : ∀ W : SiegelUpperHalfSpace (n ⊕ Fin 1), F (reindexPoint e.symm W) = G W) :
    F.IsCuspFormAlong e := by
  intro γ Z
  have h := hG (reindexSp e ℤ γ) Z
  have hfun : (fun W' : SiegelUpperHalfSpace (n ⊕ Fin 1) ↦ F (reindexPoint e.symm W')) = ⇑G :=
    funext hFG
  simp_rw [slash_reindexPoint e, ← ofInt_reindexSp, hfun]
  exact h

/-- **The Yoshida lift at level `11` on `ℍ₂` (index type `Fin 2`) is a cusp form.** -/
theorem yoshidaCusp11Form_fin_two_isCuspForm :
    (yoshidaCusp11Form (Fin 2)).IsCuspFormAlong fin2EquivSum :=
  yoshidaCusp11Form_isCuspForm.along fin2EquivSum fun W ↦ by
    rw [yoshidaCusp11Form_apply, yoshidaCusp11Form_apply]
    exact yoshidaCusp11_submatrix_equiv fin2EquivSum W.1

theorem yoshidaCusp11Form_fin_two_ne_zero : yoshidaCusp11Form (Fin 2) ≠ 0 := by
  obtain ⟨Z, hZ⟩ := exists_yoshidaCusp11_genus2_ne_zero
  intro h
  apply hZ
  rw [← yoshidaCusp11Form_apply, h]
  rfl

/-- **The Yoshida lift `yoshidaCusp37b` on `ℍ₂` (index type `Fin 2`) is a cusp form.** -/
theorem yoshidaCusp37bForm_fin_two_isCuspForm :
    (yoshidaCusp37bForm (Fin 2)).IsCuspFormAlong fin2EquivSum :=
  yoshidaCusp37bForm_isCuspForm.along fin2EquivSum fun W ↦ by
    rw [yoshidaCusp37bForm_apply, yoshidaCusp37bForm_apply]
    exact yoshidaCusp37b_submatrix_equiv fin2EquivSum W.1

theorem yoshidaCusp37bForm_fin_two_ne_zero : yoshidaCusp37bForm (Fin 2) ≠ 0 := by
  obtain ⟨Z, hZ⟩ := exists_yoshidaCusp37b_genus2_ne_zero
  intro h
  apply hZ
  rw [← yoshidaCusp37bForm_apply, h]
  rfl

end Reindex

end TauTrack.SiegelLevel
