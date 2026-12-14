import TauTrack.SiegelLevel.Gamma0

/-!
# Uniqueness of the Weil operator

The Weyl operators `W(p, t)` of `Weyl.lean` act irreducibly on `ℂ[Aⁿ]`: an endomorphism commuting
with all of them is a scalar (`eq_smul_of_commute_weyl`). The proof uses only the multiplication
operators `W(p, 0)`, which separate the points of `Aⁿ` because the discriminant form is
non-degenerate, and the translations `W(0, t)`, which are transitive on `Aⁿ`.

Consequences:

* `eq_smul_of_covariant`: two operators moving the Weyl operators by the same integral matrix
  are proportional;
* `IsWeilOperator.unique`: the Weil operator `R(γ)` of `γ ∈ Sp(2n, ℤ)` is unique. The scalar is
  fixed by the transformation law of the theta vector at `Z = i·1`, where its zeroth component
  is a power of a Gauss sum.

In particular `γ ↦ R(γ)` is a representation of `Sp(2n, ℤ)` on `ℂ[Aⁿ]` (`IsWeilOperator.mul`).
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

/-- `W(0, t)` is the translation by the class of `t`. -/
theorem weyl_zero_left_apply (hL : IsEven L) (t : n → dual L)
    (f : (n → latticeModule hL) → ℂ) (a : n → latticeModule hL) :
    weyl hL 0 t f a = f (a - clsT hL t) := by
  simp [weyl_apply]

/-- **The Weyl operators act irreducibly**: an endomorphism of `ℂ[Aⁿ]` commuting with every
Weyl operator is a scalar. -/
theorem eq_smul_of_commute_weyl (hL : IsEven L)
    (T : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ))
    (hT : ∀ p t : n → dual L, T ∘ₗ weyl hL p t = weyl hL p t ∘ₗ T) :
    ∃ c : ℂ, ∀ f : (n → latticeModule hL) → ℂ, T f = c • f := by
  classical
  have hdiag : ∀ a : n → latticeModule hL, ∃ c : ℂ,
      ∀ g : (n → latticeModule hL) → ℂ, T g a = c * g a := by
    intro a
    obtain ⟨t, rfl⟩ := clsT_surjective hL a
    have hinv : ∀ (p : n → dual L) (f : (n → latticeModule hL) → ℂ),
        T (weyl hL 0 t (weyl hL p 0 f)) (clsT hL t) = T (weyl hL 0 t f) (clsT hL t) := by
      intro p f
      have hne := pairC_ne_zero (latticeModule hL) (clsT hL p) (clsT hL t)
      have hcomm : weyl hL 0 t (weyl hL p 0 f) =
          (pairC (latticeModule hL) (clsT hL p) (clsT hL t))⁻¹ •
            weyl hL p 0 (weyl hL 0 t f) := by
        funext x
        simp only [weyl_zero_left_apply, weyl_zero_right_apply, Pi.smul_apply, smul_eq_mul,
          pairC_sub_right]
        ring
      have h := congrArg (fun S ↦ S (weyl hL 0 t f) (clsT hL t)) (hT p 0)
      simp only [LinearMap.comp_apply] at h
      rw [hcomm, map_smul, Pi.smul_apply, smul_eq_mul, h, weyl_zero_right_apply, ← mul_assoc,
        inv_mul_cancel₀ hne, one_mul]
    obtain ⟨c, hc⟩ := eq_smul_eval_zero_of_weyl_invariant hL
      ((LinearMap.proj (clsT hL t)) ∘ₗ T ∘ₗ weyl hL 0 t) hinv
    refine ⟨c, fun g ↦ ?_⟩
    have hg : weyl hL 0 t (weyl hL 0 (-t) g) = g := by
      funext x
      rw [weyl_zero_left_apply, weyl_zero_left_apply, clsT_neg]
      congr 1
      abel
    have h := hc (weyl hL 0 (-t) g)
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h
    rw [hg, weyl_zero_left_apply, clsT_neg, zero_sub, neg_neg] at h
    exact h
  choose c hc using hdiag
  refine ⟨c 0, fun f ↦ ?_⟩
  funext a
  obtain ⟨t, rfl⟩ := clsT_surjective hL a
  have h := congrArg (fun S ↦ S (Pi.single 0 1) (clsT hL t)) (hT 0 t)
  simp only [LinearMap.comp_apply] at h
  have hL1 : T (weyl hL 0 t (Pi.single 0 1)) (clsT hL t) = c (clsT hL t) := by
    rw [hc, weyl_zero_left_apply, sub_self, Pi.single_eq_same, mul_one]
  have hR1 : weyl hL 0 t (T (Pi.single 0 1)) (clsT hL t) = c 0 := by
    rw [weyl_zero_left_apply, sub_self, hc, Pi.single_eq_same, mul_one]
  have hca : c (clsT hL t) = c 0 := by rw [← hL1, ← hR1]; exact h
  rw [hc, hca, Pi.smul_apply, smul_eq_mul]

/-- Two operators moving the Weyl operators by the same integral matrix are proportional, if one
of them is invertible. -/
theorem eq_smul_of_covariant (hL : IsEven L) (M : Matrix (n ⊕ n) (n ⊕ n) ℤ)
    {R R' S : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ)}
    (h1 : R ∘ₗ R' = LinearMap.id) (h2 : R' ∘ₗ R = LinearMap.id)
    (hR : ∀ h : n ⊕ n → dual L, R ∘ₗ weylH hL h = weylH hL (mv M h) ∘ₗ R)
    (hS : ∀ h : n ⊕ n → dual L, S ∘ₗ weylH hL h = weylH hL (mv M h) ∘ₗ S) :
    ∃ c : ℂ, S = c • R := by
  have hR' : ∀ h : n ⊕ n → dual L, R' ∘ₗ weylH hL (mv M h) = weylH hL h ∘ₗ R' := by
    intro h
    calc R' ∘ₗ weylH hL (mv M h) = R' ∘ₗ (weylH hL (mv M h) ∘ₗ R) ∘ₗ R' := by
          rw [LinearMap.comp_assoc, h1, LinearMap.comp_id]
      _ = R' ∘ₗ (R ∘ₗ weylH hL h) ∘ₗ R' := by rw [hR h]
      _ = (R' ∘ₗ R) ∘ₗ weylH hL h ∘ₗ R' := by simp only [LinearMap.comp_assoc]
      _ = weylH hL h ∘ₗ R' := by rw [h2, LinearMap.id_comp]
  obtain ⟨c, hc⟩ := eq_smul_of_commute_weyl hL (R' ∘ₗ S) fun p t ↦ by
    have hw : weylH hL (Sum.elim p t) = weyl hL p t := by
      rw [weylH, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h3 := hS (Sum.elim p t)
    have h4 := hR' (Sum.elim p t)
    rw [hw] at h3 h4
    rw [LinearMap.comp_assoc, h3, ← LinearMap.comp_assoc, h4, LinearMap.comp_assoc]
  refine ⟨c, LinearMap.ext fun f ↦ ?_⟩
  have h5 : R (R' (S f)) = S f := congrArg (fun T ↦ T (S f)) h1
  have h6 : R' (S f) = c • f := hc f
  rw [← h5, h6, map_smul]
  rfl

theorem siegelThetaVec_iPoint_ne_zero (hL : IsEven L) :
    siegelThetaVec (n := n) hL (iPoint n).1 ≠ 0 := fun h ↦
  siegelTheta_iPoint_ne_zero (n := n) L (by rw [← siegelThetaVec_zero hL, h]; rfl)

theorem IsWeilOperator.injective {hL : IsEven L} {k : ℕ} {γ : symplecticGroup n ℤ}
    {R : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ)}
    (hR : IsWeilOperator hL k γ R) : Function.Injective R := by
  obtain ⟨R', -, h2⟩ := hR.inv
  exact Function.LeftInverse.injective (g := R') fun f ↦ congrArg (fun T ↦ T f) h2

/-- **Uniqueness of the Weil operator**: the operator `R(γ)` on `ℂ[Aⁿ]` attached to
`γ ∈ Sp(2n, ℤ)` by `IsWeilOperator` is unique. -/
theorem IsWeilOperator.unique {hL : IsEven L} {k : ℕ} {γ : symplecticGroup n ℤ}
    {R S : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ)}
    (hR : IsWeilOperator hL k γ R) (hS : IsWeilOperator hL k γ S) : S = R := by
  obtain ⟨R', h1, h2⟩ := hR.inv
  obtain ⟨c, rfl⟩ := eq_smul_of_covariant hL γ.1 h1 h2 hR.covariant hS.covariant
  have hθ := (hS.theta (iPoint n)).symm.trans (hR.theta (iPoint n))
  have hj : j (ofInt γ).1 (iPoint n).1 ^ k ≠ 0 :=
    pow_ne_zero _ (j_ne_zero (ofInt γ).2 (iPoint n).2)
  have h3 : c • R (siegelThetaVec hL (iPoint n).1) = R (siegelThetaVec hL (iPoint n).1) :=
    smul_right_injective _ hj hθ
  have hRv : R (siegelThetaVec hL (iPoint n).1) ≠ 0 := fun h ↦
    siegelThetaVec_iPoint_ne_zero hL (hR.injective (h.trans (map_zero R).symm))
  have hc : c = 1 := by
    by_contra hc
    apply hRv
    have h4 : (c - 1) • R (siegelThetaVec hL (iPoint n).1) = 0 := by
      rw [sub_smul, one_smul, h3, sub_self]
    exact (smul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hc)
  rw [hc, one_smul]

end TauTrack.SiegelLevel
