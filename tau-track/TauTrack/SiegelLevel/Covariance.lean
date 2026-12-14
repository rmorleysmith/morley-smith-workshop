import TauTrack.SiegelLevel.Weyl
import TauTrack.Siegel.Generation

/-!
# The Weil operator of every element of `Sp(2n, ℤ)`

Let `L` be an even lattice of rank `2k` with discriminant module `A`, and `Θ(Z) ∈ ℂ[Aⁿ]` its
vector-valued theta series of degree `n`. For `h = (p, t) ∈ (L^∨)ⁿ ⊕ (L^∨)ⁿ` write `W(h)` for
the Weyl operator `weyl hL p t`.

`IsWeilOperator hL k γ R` says that the endomorphism `R` of `ℂ[Aⁿ]`

* is invertible,
* satisfies `R ∘ W(h) = W(γ h) ∘ R` for every `h`, where `γ ∈ Sp(2n, ℤ)` acts on
  `(L^∨)ⁿ ⊕ (L^∨)ⁿ` as an integral matrix, and
* gives the transformation law `Θ(γ·Z) = det(CZ + D)^k · R Θ(Z)` on `ℍ_n`.

The three generator laws of `Braiding/SiegelMetaplecticTower.lean` and the covariance relations
of `Weyl.lean` give such an operator for `(1 S; 0 1)`, `(U 0; 0 Vᵀ)` and `(0 −1; 1 0)`
(`isWeilOperator_gT`, `isWeilOperator_gU`, `isWeilOperator_gJ`). The property passes to
products and inverses with no cocycle to check, because the covariance relation carries no
scalar. By `standardSubgroup_eq_top`:

* `exists_isWeilOperator`: every `γ ∈ Sp(2n, ℤ)` has a Weil operator.
-/

open Matrix Complex Module
open scoped Real RealInnerProductSpace

namespace TauTrack.SiegelLevel

open TauCeti FiniteQuadraticModule ZLattice
open TauTrack.Braiding TauTrack.Braiding.SiegelMetaplecticTower
open TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- The Weyl operator of a pair `h = (p, t)`, written as one tuple indexed by `n ⊕ n`. -/
noncomputable def weylH (hL : IsEven L) (h : n ⊕ n → dual L) :
    ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ) :=
  weyl hL (h ∘ Sum.inl) (h ∘ Sum.inr)

theorem weylH_mv_fromBlocks (hL : IsEven L) (A B C D : Matrix n n ℤ) (h : n ⊕ n → dual L) :
    weylH hL (mv (fromBlocks A B C D) h) =
      weyl hL (mv A (h ∘ Sum.inl) + mv B (h ∘ Sum.inr))
        (mv C (h ∘ Sum.inl) + mv D (h ∘ Sum.inr)) := by
  rw [weylH, mv_comp_inl, mv_comp_inr, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]

/-- `R` is a Weil operator for `γ ∈ Sp(2n, ℤ)` in weight `k`: it is invertible, it moves the
Weyl operators by `γ`, and it gives the transformation law of the theta vector under `γ`. -/
structure IsWeilOperator (hL : IsEven L) (k : ℕ) (γ : symplecticGroup n ℤ)
    (R : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ)) : Prop where
  /-- `R` has a two-sided inverse. -/
  inv : ∃ R' : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ),
    R ∘ₗ R' = LinearMap.id ∧ R' ∘ₗ R = LinearMap.id
  /-- `R ∘ W(h) = W(γ h) ∘ R`. -/
  covariant : ∀ h : n ⊕ n → dual L, R ∘ₗ weylH hL h = weylH hL (mv γ.1 h) ∘ₗ R
  /-- `Θ(γ·Z) = det(CZ + D)^k · R Θ(Z)`. -/
  theta : ∀ Z : SiegelUpperHalfSpace n,
    siegelThetaVec hL (ofInt γ • Z).1 = (j (ofInt γ).1 Z.1 ^ k) • R (siegelThetaVec hL Z.1)

/-! ## The three generators -/

theorem j_gT (S : Matrix n n ℤ) (hS : S.IsSymm) (Z : Matrix n n ℂ) :
    j (ofInt (gT S hS)).1 Z = 1 := by
  rw [j, gT, den_ofInt_fromBlocks]
  simp

theorem j_gU {U V : Matrix n n ℤ} (hVU : V * U = 1) (Z : Matrix n n ℂ) :
    j (ofInt (gU U V hVU)).1 Z = (V.det : ℂ) := by
  rw [j, gU, den_ofInt_fromBlocks]
  simp [ci_transpose, det_ci]

/-- The translation `(1 S; 0 1)` has the Weil operator `T_S`. -/
theorem isWeilOperator_gT (hL : IsEven L) (k : ℕ) (S : Matrix n n ℤ) (hS : S.IsSymm) :
    IsWeilOperator hL k (gT S hS) (weilTSiegel (latticeModule hL) S) where
  inv := ⟨weilTSiegel (latticeModule hL) (-S), by
    rw [← weilTSiegel_add, add_neg_cancel, weilTSiegel_zero], by
    rw [← weilTSiegel_add, neg_add_cancel, weilTSiegel_zero]⟩
  covariant h := by
    rw [show (gT S hS).1 = fromBlocks 1 S 0 1 from rfl, weylH_mv_fromBlocks, mv_one, mv_one,
      mv_zero_left, zero_add]
    exact weilTSiegel_comp_weyl hL hS _ _
  theta Z := by
    rw [j_gT, one_pow, one_smul]
    exact siegelThetaVec_gT hL S hS Z

/-- The matrix `(U 0; 0 Vᵀ)` has the Weil operator `(det V)^k · U_U`. -/
theorem isWeilOperator_gU (hL : IsEven L) (k : ℕ) {U V : Matrix n n ℤ} (hUV : U * V = 1)
    (hVU : V * U = 1) :
    IsWeilOperator hL k (gU U V hVU)
      (((V.det : ℂ) ^ k) • weilUSiegel (latticeModule hL) U) := by
  have hdet : (V.det : ℂ) ^ k * (V.det : ℂ) ^ k = 1 := by
    have h1 : V.det * U.det = 1 := by rw [← det_mul, hVU, det_one]
    have h2 : V.det * V.det = 1 := by
      rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h1) with h | h <;> simp [h]
    rw [← mul_pow]
    have h3 : (V.det : ℂ) * (V.det : ℂ) = 1 := by exact_mod_cast h2
    rw [h3, one_pow]
  refine ⟨⟨((V.det : ℂ) ^ k) • weilUSiegel (latticeModule hL) V, ?_, ?_⟩, fun h ↦ ?_, fun Z ↦ ?_⟩
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hdet, one_smul, ← weilUSiegel_mul,
      hUV, weilUSiegel_one]
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hdet, one_smul, ← weilUSiegel_mul,
      hVU, weilUSiegel_one]
  · rw [show (gU U V hVU).1 = fromBlocks U 0 0 Vᵀ from rfl, weylH_mv_fromBlocks, mv_zero_left,
      mv_zero_left, add_zero, zero_add, LinearMap.smul_comp, LinearMap.comp_smul]
    exact congrArg _ (weilUSiegel_comp_weyl hL hVU _ _)
  · rw [j_gU, LinearMap.smul_apply, smul_smul, hdet, one_smul]
    exact siegelThetaVec_gU hL hUV hVU Z

theorem chargeConjSiegel_comp_chargeConjSiegel (A : FiniteQuadraticModule) :
    chargeConjSiegel (n := n) A ∘ₗ chargeConjSiegel A = LinearMap.id := by
  ext f a
  simp [chargeConjSiegel, LinearMap.funLeft]

/-- The inversion `(0 −1; 1 0)` has the Weil operator `(−i)^{nk} · F`, for a lattice of rank
`2k`. -/
theorem isWeilOperator_gJ (hL : IsEven L) {k : ℕ} (hk : finrank ℝ E = 2 * k) :
    IsWeilOperator (n := n) hL k gJ
      (((-I) ^ (Fintype.card n * k)) • weilFSiegel (latticeModule hL)) := by
  have hF4 : weilFSiegel (n := n) (latticeModule hL) ∘ₗ
      (weilFSiegel (latticeModule hL) ∘ₗ weilFSiegel (latticeModule hL) ∘ₗ
        weilFSiegel (latticeModule hL)) = LinearMap.id := by
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      weilFSiegel_comp_weilFSiegel (isNondegenerate_latticeModule hL), LinearMap.comp_assoc,
      weilFSiegel_comp_weilFSiegel (isNondegenerate_latticeModule hL),
      chargeConjSiegel_comp_chargeConjSiegel]
  have hF4' : (weilFSiegel (n := n) (latticeModule hL) ∘ₗ weilFSiegel (latticeModule hL) ∘ₗ
        weilFSiegel (latticeModule hL)) ∘ₗ weilFSiegel (latticeModule hL) = LinearMap.id := by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc,
      weilFSiegel_comp_weilFSiegel (isNondegenerate_latticeModule hL), ← LinearMap.comp_assoc,
      weilFSiegel_comp_weilFSiegel (isNondegenerate_latticeModule hL),
      chargeConjSiegel_comp_chargeConjSiegel]
  have hc : (-I) ^ (Fintype.card n * k) * I ^ (Fintype.card n * k) = 1 := by
    rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
  refine ⟨⟨(I ^ (Fintype.card n * k)) •
      (weilFSiegel (latticeModule hL) ∘ₗ weilFSiegel (latticeModule hL) ∘ₗ
        weilFSiegel (latticeModule hL)), ?_, ?_⟩, fun h ↦ ?_, fun Z ↦ ?_⟩
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hc, one_smul, hF4]
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm, hc, one_smul, hF4']
  · rw [show (gJ (n := n)).1 = fromBlocks 0 (-1) 1 0 from rfl, weylH_mv_fromBlocks, mv_zero_left,
      mv_zero_left, add_zero, zero_add, mv_neg_left, mv_one, mv_one, LinearMap.smul_comp,
      LinearMap.comp_smul]
    exact congrArg _ (weilFSiegel_comp_weyl hL _ _)
  · rw [siegelThetaVec_gJ hL hk Z, LinearMap.smul_apply, smul_smul, mul_comm]

/-! ## Products and inverses -/

theorem isWeilOperator_one (hL : IsEven L) (k : ℕ) :
    IsWeilOperator (n := n) hL k 1 LinearMap.id where
  inv := ⟨LinearMap.id, rfl, rfl⟩
  covariant h := by
    rw [Submonoid.coe_one, mv_one]
    rfl
  theta Z := by
    rw [map_one, one_smul, Submonoid.coe_one, j_one, one_pow, one_smul]
    rfl

theorem IsWeilOperator.mul {hL : IsEven L} {k : ℕ} {γ₁ γ₂ : symplecticGroup n ℤ}
    {R₁ R₂ : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ)}
    (h₁ : IsWeilOperator hL k γ₁ R₁) (h₂ : IsWeilOperator hL k γ₂ R₂) :
    IsWeilOperator hL k (γ₁ * γ₂) (R₁ ∘ₗ R₂) := by
  obtain ⟨R₁', h11, h12⟩ := h₁.inv
  obtain ⟨R₂', h21, h22⟩ := h₂.inv
  refine ⟨⟨R₂' ∘ₗ R₁', ?_, ?_⟩, fun h ↦ ?_, fun Z ↦ ?_⟩
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc R₁' R₂' R₂, h21, LinearMap.id_comp, h11]
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc R₂ R₁ R₁', h12, LinearMap.id_comp, h22]
  · rw [LinearMap.comp_assoc, h₂.covariant, ← LinearMap.comp_assoc, h₁.covariant,
      LinearMap.comp_assoc, Submonoid.coe_mul, mv_mul]
  · rw [map_mul, mul_smul, h₁.theta, h₂.theta, map_smul, smul_smul, LinearMap.comp_apply,
      Submonoid.coe_mul, j_mul _ _ (isUnit_den (ofInt γ₂).2 Z.2), mul_pow, ← smul_val]

theorem IsWeilOperator.inv_mem {hL : IsEven L} {k : ℕ} {γ : symplecticGroup n ℤ}
    {R R' : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ)}
    (hR : IsWeilOperator hL k γ R) (h1 : R ∘ₗ R' = LinearMap.id)
    (h2 : R' ∘ₗ R = LinearMap.id) : IsWeilOperator hL k γ⁻¹ R' := by
  have hγ : γ.1 * (γ⁻¹).1 = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  refine ⟨⟨R, h2, h1⟩, fun h ↦ ?_, fun Z ↦ ?_⟩
  · have hc := hR.covariant (mv (γ⁻¹).1 h)
    rw [← mv_mul, hγ, mv_one] at hc
    calc R' ∘ₗ weylH hL h = R' ∘ₗ (weylH hL h ∘ₗ R) ∘ₗ R' := by
          rw [LinearMap.comp_assoc, h1, LinearMap.comp_id]
      _ = (R' ∘ₗ R) ∘ₗ weylH hL (mv (γ⁻¹).1 h) ∘ₗ R' := by
          rw [← hc, LinearMap.comp_assoc, LinearMap.comp_assoc]
      _ = weylH hL (mv (γ⁻¹).1 h) ∘ₗ R' := by rw [h2, LinearMap.id_comp]
  · have hth := hR.theta (ofInt γ⁻¹ • Z)
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at hth
    have hj : j (ofInt γ).1 (ofInt γ⁻¹ • Z).1 * j (ofInt γ⁻¹).1 Z.1 = 1 := by
      rw [smul_val, ← j_mul _ _ (isUnit_den (ofInt γ⁻¹).2 Z.2), ← Submonoid.coe_mul, ← map_mul,
        mul_inv_cancel, map_one, Submonoid.coe_one, j_one]
    have h3 := congrArg (fun f ↦ (j (ofInt γ⁻¹).1 Z.1 ^ k) • R' f) hth
    simp only [map_smul, smul_smul, ← mul_pow] at h3
    rw [mul_comm, hj, one_pow, one_smul, ← LinearMap.comp_apply, h2, LinearMap.id_apply] at h3
    exact h3.symm

/-! ## Every element of `Sp(2n, ℤ)` -/

/-- **Every `γ ∈ Sp(2n, ℤ)` has a Weil operator** on `ℂ[Aⁿ]`: an invertible `R` with
`R ∘ W(h) = W(γ h) ∘ R` for all `h ∈ (L^∨)ⁿ ⊕ (L^∨)ⁿ` and
`Θ(γ·Z) = det(CZ + D)^k · R Θ(Z)` on `ℍ_n`. -/
theorem exists_isWeilOperator (hL : IsEven L) {k : ℕ} (hk : finrank ℝ E = 2 * k)
    (γ : symplecticGroup n ℤ) :
    ∃ R : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ),
      IsWeilOperator hL k γ R := by
  have hγ : γ ∈ standardSubgroup n := standardSubgroup_eq_top n ▸ Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨S, hS, rfl⟩ | ⟨U, V, hVU, hUV, rfl⟩
    · exact ⟨_, isWeilOperator_gJ hL hk⟩
    · exact ⟨_, isWeilOperator_gT hL k S hS⟩
    · exact ⟨_, isWeilOperator_gU hL k hUV hVU⟩
  | one => exact ⟨_, isWeilOperator_one hL k⟩
  | mul x y _ _ hx hy =>
    obtain ⟨R₁, h₁⟩ := hx
    obtain ⟨R₂, h₂⟩ := hy
    exact ⟨_, h₁.mul h₂⟩
  | inv x _ hx =>
    obtain ⟨R, hR⟩ := hx
    obtain ⟨R', h1, h2⟩ := hR.inv
    exact ⟨R', hR.inv_mem h1 h2⟩

end TauTrack.SiegelLevel
