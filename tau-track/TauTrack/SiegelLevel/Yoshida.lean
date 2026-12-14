import TauTrack.SiegelLevel.Form
import TauTrack.GrossZagier.YoshidaGenusTwo

/-!
# The quaternary theta series and the Yoshida lifts as Siegel modular forms with level

For `c : EvenQuatGram N` (an even positive-definite quaternary Gram matrix `G` of determinant
`N²` with `N · G⁻¹` integral and even on the diagonal) and the Euclidean lattice
`L = evenQuaternaryLattice c.G ⊂ ℝ⁴`:

* `level_evenQuaternaryLattice_dvd`: the level of `L` divides `N`;
* `signedDiscr_evenQuaternaryLattice`: the signed discriminant of `L` is `N²`, so the
  nebentypus of `L` is trivial (`nebentypus_evenQuaternaryLattice`);
* `quatThetaForm c n : SiegelLevelForm n 2 N 1`: **the theta series of degree `n` of `L` is a
  Siegel modular form of weight `2` on `Γ₀⁽ⁿ⁾(N)` with the trivial character.**

Linear combinations give the Yoshida lifts of the corpus
(`GrossZagier/YoshidaGenusTwo.lean`), in every degree `n`:

* `yoshidaCusp11Form n : SiegelLevelForm n 2 11 1`, with underlying function `yoshidaCusp11`;
* `yoshidaCusp37bForm n`, `yoshidaDiag37aForm n : SiegelLevelForm n 2 37 1`, with underlying
  functions `yoshidaCusp37b`, `yoshidaDiag37a`.

At `n = 2` these are the degree-two lifts at levels `11` and `37`.
-/

open Matrix Complex Module
open scoped Real RealInnerProductSpace MatrixGroups

namespace TauTrack.SiegelLevel

open TauCeti ZLattice
open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky
open TauTrack.GrossZagier TauTrack.GrossZagier.YoshidaGenusTwo TauTrack.S52

set_option linter.unusedSectionVars false

section Quat

variable {N : ℕ} (c : EvenQuatGram N) [NeZero N] [PosDefEvenQuaternary c.G]

/-- The `ℤ`-basis of `evenQuaternaryLattice c.G` with Gram matrix `c.G`. -/
noncomputable def quatBasis : Basis (Fin 4) ℤ (evenQuaternaryLattice c.G) :=
  (Pi.basisFun ℤ (Fin 4)).map (quatCoordEquiv c.G)

theorem gram_quatBasis :
    (Matrix.gram ℝ fun i : Fin 4 ↦ (quatBasis c i : EuclideanSpace ℝ (Fin 4))) =
      c.G.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [Matrix.gram_apply, quatBasis, Module.Basis.map_apply, Matrix.map_apply,
    inner_quatCoordEquiv_eq_dotProduct]
  simp [Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]

/-- The level of `evenQuaternaryLattice c.G` divides `N`. -/
theorem level_evenQuaternaryLattice_dvd : level (evenQuaternaryLattice c.G) ∣ N := by
  rw [level_dvd_iff_gram (isEven_evenQuaternaryLattice c.G).isIntegral (quatBasis c) N,
    gram_quatBasis]
  refine ⟨c.A, c.evenA, ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hmul : c.G.map (Int.cast : ℤ → ℝ) * ((1 / (N : ℝ)) • c.A.map (Int.cast : ℤ → ℝ)) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℝ)) c.mul
    simp only [Matrix.map_mul_intCast] at h
    rw [Matrix.mul_smul, h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> simp [hN0]
  rw [Matrix.inv_eq_right_inv hmul, smul_smul]
  simp [hN0]

/-- The discriminant group of `evenQuaternaryLattice c.G` has order `N²`. -/
theorem card_discriminantGroup_evenQuaternaryLattice :
    Nat.card (DiscriminantGroup (evenQuaternaryLattice c.G)) = N ^ 2 := by
  have hint := (isEven_evenQuaternaryLattice c.G).isIntegral
  have h1 := hint.covolume_eq_sqrt_card_discriminantGroup
  rw [covolume_evenQuaternaryLattice, c.det] at h1
  have h2 := congrArg (fun x : ℝ ↦ x ^ 2) h1
  beta_reduce at h2
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
  exact_mod_cast h2.symm

/-- The signed discriminant of `evenQuaternaryLattice c.G` is `N²`. -/
theorem signedDiscr_evenQuaternaryLattice :
    signedDiscr (evenQuaternaryLattice c.G) = (N : ℤ) ^ 2 := by
  rw [signedDiscr_of_finrank_eq (evenQuaternaryLattice c.G) (k := 2)
    (by rw [finrank_euclideanSpace_fin]), card_discriminantGroup_evenQuaternaryLattice]
  push_cast
  ring

theorem finrank_quat : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by
  rw [finrank_euclideanSpace_fin]

/-- The nebentypus of `evenQuaternaryLattice c.G` is trivial. -/
theorem nebentypus_evenQuaternaryLattice :
    (isEven_evenQuaternaryLattice c.G).nebentypus ℂ ⟨2, by rw [finrank_quat]⟩ = 1 :=
  (ZLattice.IsEven.nebentypus_eq_one_iff_isSquare _ _).mpr
    ⟨N, by rw [signedDiscr_evenQuaternaryLattice]; ring⟩

/-- **The theta series of degree `n` of a quaternary lattice of determinant `N²` and level
dividing `N` is a Siegel modular form of weight `2`, level `N` and trivial character.** -/
noncomputable def quatThetaForm (n : Type*) [Fintype n] [DecidableEq n] :
    SiegelLevelForm n 2 N 1 :=
  thetaLevelFormOne (k := 2) (isEven_evenQuaternaryLattice c.G) finrank_quat
    (level_evenQuaternaryLattice_dvd c) (nebentypus_evenQuaternaryLattice c)

@[simp] theorem quatThetaForm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Z : SiegelUpperHalfSpace n) :
    quatThetaForm c n Z = siegelTheta (evenQuaternaryLattice c.G) Z.1 := rfl

end Quat

/-! ## The Yoshida lifts -/

section Yoshida

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- **The Yoshida lift at level `11` as a Siegel modular form of degree `n`, weight `2`, level
`11` and trivial character.** -/
noncomputable def yoshidaCusp11Form : SiegelLevelForm n 2 11 1 :=
  ((1 : ℂ) / 12) • ((3 : ℂ) • quatThetaForm gram1 n + ((-2 : ℂ) • quatThetaForm gram2 n +
    (-1 : ℂ) • quatThetaForm gram12 n))

theorem yoshidaCusp11Form_apply (Z : SiegelUpperHalfSpace n) :
    yoshidaCusp11Form n Z = yoshidaCusp11 Z.1 := by
  simp only [yoshidaCusp11Form, SiegelLevelForm.smul_apply, SiegelLevelForm.add_apply,
    quatThetaForm_apply, yoshidaCusp11]
  ring

/-- **The Yoshida lift `yoshidaCusp37b` at level `37` as a Siegel modular form of degree `n`,
weight `2`, level `37` and trivial character.** -/
noncomputable def yoshidaCusp37bForm : SiegelLevelForm n 2 37 1 :=
  ((1 : ℂ) / 2) • (quatThetaForm gramA n + (quatThetaForm gramB n +
    ((-1 : ℂ) • quatThetaForm gramC n + (-1 : ℂ) • quatThetaForm gramD n)))

theorem yoshidaCusp37bForm_apply (Z : SiegelUpperHalfSpace n) :
    yoshidaCusp37bForm n Z = yoshidaCusp37b Z.1 := by
  rw [yoshidaCusp37b_eq]
  simp only [yoshidaCusp37bForm, SiegelLevelForm.smul_apply, SiegelLevelForm.add_apply,
    quatThetaForm_apply]
  ring

/-- **The Yoshida lift `yoshidaDiag37a` at level `37` as a Siegel modular form of degree `n`,
weight `2`, level `37` and trivial character.** -/
noncomputable def yoshidaDiag37aForm : SiegelLevelForm n 2 37 1 :=
  ((1 : ℂ) / 2) • (quatThetaForm gramC n + (-1 : ℂ) • quatThetaForm gramD n)

theorem yoshidaDiag37aForm_apply (Z : SiegelUpperHalfSpace n) :
    yoshidaDiag37aForm n Z = yoshidaDiag37a Z.1 := by
  rw [yoshidaDiag37a_eq]
  simp only [yoshidaDiag37aForm, SiegelLevelForm.smul_apply, SiegelLevelForm.add_apply,
    quatThetaForm_apply]
  ring

/-- **The transformation law of the degree-two Yoshida lift at level `11`**:
`F(γ·Z) = det(CZ + D)² · F(Z)` for `γ ∈ Γ₀⁽²⁾(11)`. -/
theorem yoshidaCusp11_smul (γ : Gamma0 (Fin 2) 11) (Z : SiegelUpperHalfSpace (Fin 2)) :
    yoshidaCusp11 (ofInt (γ : symplecticGroup (Fin 2) ℤ) • Z).1 =
      j (ofInt (γ : symplecticGroup (Fin 2) ℤ)).1 Z.1 ^ 2 * yoshidaCusp11 Z.1 := by
  have h := (yoshidaCusp11Form (Fin 2)).map_smul γ Z
  rw [yoshidaCusp11Form_apply, yoshidaCusp11Form_apply,
    MulChar.one_apply ((Group.isUnit γ).map (detDHom (Fin 2) 11)), one_mul] at h
  exact_mod_cast h

/-- **The transformation law of the degree-two Yoshida lift `yoshidaCusp37b`** on
`Γ₀⁽²⁾(37)`. -/
theorem yoshidaCusp37b_smul (γ : Gamma0 (Fin 2) 37) (Z : SiegelUpperHalfSpace (Fin 2)) :
    yoshidaCusp37b (ofInt (γ : symplecticGroup (Fin 2) ℤ) • Z).1 =
      j (ofInt (γ : symplecticGroup (Fin 2) ℤ)).1 Z.1 ^ 2 * yoshidaCusp37b Z.1 := by
  have h := (yoshidaCusp37bForm (Fin 2)).map_smul γ Z
  rw [yoshidaCusp37bForm_apply, yoshidaCusp37bForm_apply,
    MulChar.one_apply ((Group.isUnit γ).map (detDHom (Fin 2) 37)), one_mul] at h
  exact_mod_cast h

/-- **The transformation law of the degree-two Yoshida lift `yoshidaDiag37a`** on
`Γ₀⁽²⁾(37)`. -/
theorem yoshidaDiag37a_smul (γ : Gamma0 (Fin 2) 37) (Z : SiegelUpperHalfSpace (Fin 2)) :
    yoshidaDiag37a (ofInt (γ : symplecticGroup (Fin 2) ℤ) • Z).1 =
      j (ofInt (γ : symplecticGroup (Fin 2) ℤ)).1 Z.1 ^ 2 * yoshidaDiag37a Z.1 := by
  have h := (yoshidaDiag37aForm (Fin 2)).map_smul γ Z
  rw [yoshidaDiag37aForm_apply, yoshidaDiag37aForm_apply,
    MulChar.one_apply ((Group.isUnit γ).map (detDHom (Fin 2) 37)), one_mul] at h
  exact_mod_cast h

end Yoshida

end TauTrack.SiegelLevel
