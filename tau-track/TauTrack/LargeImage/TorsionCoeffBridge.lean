module

public import TauTrack.LargeImage.Curves
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
public import TauTrack.ElevenFive.Torsion

/-!
# From `E(ℚ̄)[p]` to TauCeti's `E(ℚˢ)[p]`

`galRep` acts on `E(ℚ̄)[p]`, the `p`-torsion of the points over the algebraic closure. TauCeti's
Galois cohomology uses `W.TorsionCoeff p = E(ℚˢ)[p]`, over the separable closure
`ℚˢ = separableClosure ℚ ℚ̄`, acted on by `AbsoluteGaloisGroup ℚ = Gal(ℚˢ/ℚ)`.

The inclusion `ℚˢ → ℚ̄` induces `sepTorsEquiv : E(ℚˢ)[p] ≃+ E(ℚ̄)[p]`. It is injective, and both
sides have `p²` points. It is equivariant along TauCeti's restriction isomorphism
`absoluteGaloisGroupRestrictEquiv ℚ : Gal(ℚ̄/ℚ) ≃ Gal(ℚˢ/ℚ)` (`sepTorsEquiv_smul`, from TauCeti's
`Affine.Point.map_map_separableClosure_val`). So surjectivity of `galRep` gives the form used by
the Kolyvagin argument (`torsionCoeff_surjective`):

  `∀ A : W.TorsionCoeff p ≃+ W.TorsionCoeff p, ∃ σ : AbsoluteGaloisGroup ℚ, ∀ P, σ • P = A P`.

This is lane E's `TauTrack.Kolyvagin.RhoBarSurjective W p` unfolded; the corollaries below are
stated in exactly that form for 11a1 (`p = 3`, `p = 7`, and every odd `p ≠ 5`) and for 37a1
(every odd `p`). The converse also holds (`galRep_surjective_of_torsionCoeff`).

At `p = 5` the form fails for 11a1 (`not_torsionCoeff_surjective_11a1_five`): the rational point
`(5, 5)` of order 5 (`ElevenFive.P11`) is a nonzero vector of `E[5]` fixed by `G_ℚ`, and `−1`
moves it. So the exclusion `p ≠ 5` is sharp.
-/

@[expose] public section

open TauCeti WeierstrassCurve TauCeti.WorkedExamples
open scoped Classical

namespace TauTrack.LargeImage

local notation "Qbar" => AlgebraicClosure ℚ

variable (W : WeierstrassCurve ℚ) (p : ℕ) [hp : Fact p.Prime]

/-- The inclusion `E(ℚˢ)[p] → E(ℚ̄)[p]`. -/
noncomputable def sepTorsHom : W.TorsionCoeff p →+ torsQ W p :=
  ((Affine.Point.map (W' := W) (separableClosure ℚ Qbar).val).comp
    (W.pointCoeffEquiv.symm.toAddMonoidHom.comp
      (AddSubgroup.torsionBy W.PointCoeff (p : ℤ)).subtype)).codRestrict _ fun P ↦ by
    rw [AddSubgroup.torsionBy.nsmul_iff, AddMonoidHom.comp_apply, ← map_nsmul,
      AddMonoidHom.comp_apply, ← map_nsmul, AddSubgroup.coe_subtype,
      AddSubgroup.torsionBy.nsmul_iff.1 P.property, map_zero, map_zero]

omit hp in
theorem coe_sepTorsHom (P : W.TorsionCoeff p) :
    (sepTorsHom W p P : (W⁄Qbar).toAffine.Point) =
      Affine.Point.map (W' := W) (separableClosure ℚ Qbar).val
        (W.pointCoeffEquiv.symm (P : W.PointCoeff)) := rfl

theorem sepTorsHom_bijective [W.IsElliptic] : Function.Bijective (sepTorsHom W p) := by
  have hinj : Function.Injective (sepTorsHom W p) := fun P Q h ↦ by
    have h' := congrArg Subtype.val h
    rw [coe_sepTorsHom, coe_sepTorsHom] at h'
    exact Subtype.ext (W.pointCoeffEquiv.symm.injective (Affine.Point.map_injective _ h'))
  have hp0 : IsUnit (p : ℚ) := isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have h1 := W.natCard_torsionCoeff hp0
  have h2 := natCard_torsionBy (p := p) (W⁄Qbar) (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have : Finite (torsQ W p) :=
    Nat.finite_of_card_ne_zero (by rw [h2]; exact pow_ne_zero 2 hp.out.ne_zero)
  exact hinj.bijective_of_nat_card_le (by rw [h1, h2])

/-- **`E(ℚˢ)[p] ≃ E(ℚ̄)[p]`**, induced by `ℚˢ ⊆ ℚ̄`. -/
noncomputable def sepTorsEquiv [W.IsElliptic] : W.TorsionCoeff p ≃+ torsQ W p :=
  AddEquiv.ofBijective (sepTorsHom W p) (sepTorsHom_bijective W p)

/-- **Equivariance**: `σ ∈ Gal(ℚ̄/ℚ)` acts on `E(ℚ̄)[p]` as its restriction to `ℚˢ` acts on
`E(ℚˢ)[p]`. -/
theorem sepTorsEquiv_smul [W.IsElliptic] (σ : Gal(Qbar/ℚ)) (P : W.TorsionCoeff p) :
    sepTorsEquiv W p (absoluteGaloisGroupRestrictEquiv ℚ σ • P) =
      galRep W p σ (sepTorsEquiv W p P) := by
  apply Subtype.ext
  simp only [sepTorsEquiv, AddEquiv.ofBijective_apply]
  rw [galRep_apply_coe, coe_sepTorsHom, coe_sepTorsHom, coe_smul_torsionCoeff,
    pointCoeffEquiv_symm_smul, Affine.Point.map_map_separableClosure_val]

/-- **`ρ̄_{E,p}` surjective, in TauCeti's coefficients**: every additive automorphism of
`E(ℚˢ)[p]` is the action of some `σ ∈ Gal(ℚˢ/ℚ)`. This is `RhoBarSurjective W p` of
`TauTrack.Kolyvagin` unfolded. -/
theorem torsionCoeff_surjective [W.IsElliptic] (hs : Function.Surjective (galRep W p)) :
    ∀ A : W.TorsionCoeff p ≃+ W.TorsionCoeff p,
      ∃ σ : AbsoluteGaloisGroup ℚ, ∀ P : W.TorsionCoeff p, σ • P = A P := by
  intro A
  set e := sepTorsEquiv W p
  set B : torsQ W p ≃+ torsQ W p := e.symm.trans (A.trans e)
  obtain ⟨σ, hσ⟩ := hs (B.toLinearEquiv fun c x ↦ ZMod.map_smul B c x)
  refine ⟨absoluteGaloisGroupRestrictEquiv ℚ σ, fun P ↦ e.injective ?_⟩
  rw [sepTorsEquiv_smul, hσ]
  change B (e P) = e (A P)
  simp [B]

/-- **The converse**: the form in TauCeti's coefficients gives surjectivity of `galRep`. -/
theorem galRep_surjective_of_torsionCoeff [W.IsElliptic]
    (h : ∀ A : W.TorsionCoeff p ≃+ W.TorsionCoeff p,
      ∃ σ : AbsoluteGaloisGroup ℚ, ∀ P : W.TorsionCoeff p, σ • P = A P) :
    Function.Surjective (galRep W p) := by
  intro g
  obtain ⟨σ', hσ'⟩ := h ((sepTorsEquiv W p).trans (g.toAddEquiv.trans (sepTorsEquiv W p).symm))
  set σ : Gal(Qbar/ℚ) := (absoluteGaloisGroupRestrictEquiv ℚ).symm σ'
  have hσ : absoluteGaloisGroupRestrictEquiv ℚ σ = σ' := ContinuousMulEquiv.apply_symm_apply _ _
  refine ⟨σ, LinearEquiv.ext fun y ↦ ?_⟩
  obtain ⟨P, rfl⟩ := (sepTorsEquiv W p).surjective y
  rw [← sepTorsEquiv_smul, hσ, hσ']
  simp

/-! ### 11a1 and 37a1 -/

theorem isElliptic_curve11a2 : (curve11a2⁄ℚ).IsElliptic :=
  isElliptic_Q curve11a2 (by rw [Δ_curve11a2]; norm_num)

theorem isElliptic_curve37a1 : (curve37a1⁄ℚ).IsElliptic :=
  isElliptic_Q curve37a1 (by rw [Δ_curve37a1]; norm_num)

variable {p}

/-- **11a1, every odd `p ≠ 5`**, in TauCeti's coefficients. -/
theorem torsionCoeff_surjective_11a1 (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ∀ A : (curve11a2⁄ℚ).TorsionCoeff p ≃+ (curve11a2⁄ℚ).TorsionCoeff p,
      ∃ σ : AbsoluteGaloisGroup ℚ, ∀ P : (curve11a2⁄ℚ).TorsionCoeff p, σ • P = A P :=
  have := isElliptic_curve11a2
  torsionCoeff_surjective _ p (galRep_surjective_11a1 hp2 hp5)

/-- **11a1 at `p = 3`**, in TauCeti's coefficients. -/
theorem torsionCoeff_surjective_11a1_three :
    ∀ A : (curve11a2⁄ℚ).TorsionCoeff 3 ≃+ (curve11a2⁄ℚ).TorsionCoeff 3,
      ∃ σ : AbsoluteGaloisGroup ℚ, ∀ P : (curve11a2⁄ℚ).TorsionCoeff 3, σ • P = A P :=
  torsionCoeff_surjective_11a1 (by norm_num) (by norm_num)

/-- **11a1 at `p = 7`**, in TauCeti's coefficients. -/
theorem torsionCoeff_surjective_11a1_seven :
    ∀ A : (curve11a2⁄ℚ).TorsionCoeff 7 ≃+ (curve11a2⁄ℚ).TorsionCoeff 7,
      ∃ σ : AbsoluteGaloisGroup ℚ, ∀ P : (curve11a2⁄ℚ).TorsionCoeff 7, σ • P = A P :=
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  torsionCoeff_surjective_11a1 (by norm_num) (by norm_num)

/-- **37a1, every odd `p`**, in TauCeti's coefficients. -/
theorem torsionCoeff_surjective_37a1 (hp2 : p ≠ 2) :
    ∀ A : (curve37a1⁄ℚ).TorsionCoeff p ≃+ (curve37a1⁄ℚ).TorsionCoeff p,
      ∃ σ : AbsoluteGaloisGroup ℚ, ∀ P : (curve37a1⁄ℚ).TorsionCoeff p, σ • P = A P :=
  have := isElliptic_curve37a1
  torsionCoeff_surjective _ p (galRep_surjective_37a1 hp2)

/-! ### 11a1 at `p = 5`: the excluded prime -/

/-- The rational point `(5, 5)` of order 5 on 11a1 (`ElevenFive.P11`). -/
noncomputable def point11FiveQ : ((curve11a2⁄ℚ)⁄ℚ).toAffine.Point :=
  ElevenFive.P11 (F := ℚ) (by norm_num)

theorem five_nsmul_point11FiveQ : 5 • point11FiveQ = 0 :=
  ElevenFive.five_nsmul_P (F := ℚ) _

theorem point11FiveQ_ne_zero : point11FiveQ ≠ 0 := by
  unfold point11FiveQ ElevenFive.P11
  exact Affine.Point.some_ne_zero _

/-- `(5, 5)` in `E(ℚ̄)[5]`. -/
noncomputable def point11Five : torsQ (curve11a2⁄ℚ) 5 :=
  ⟨Affine.Point.baseChange ℚ Qbar point11FiveQ, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, five_nsmul_point11FiveQ, map_zero]⟩

/-- `(5, 5)` is fixed by `G_ℚ`. -/
theorem galRep_point11Five (σ : Gal(Qbar/ℚ)) :
    galRep (curve11a2⁄ℚ) 5 σ point11Five = point11Five :=
  Subtype.ext (by rw [galRep_apply_coe]; exact Affine.Point.map_baseChange _ _)

theorem point11Five_ne_zero : point11Five ≠ 0 := fun h ↦
  point11FiveQ_ne_zero
    (Affine.Point.map_injective _ ((congrArg Subtype.val h).trans (map_zero _).symm))

/-- **11a1 at `p = 5`: `ρ̄_{E,5}` is not onto.** The rational point `(5, 5)` of order 5 is a
nonzero vector fixed by `G_ℚ`, and `−1` moves it. So `p ≠ 5` in `torsionCoeff_surjective_11a1`
cannot be dropped. -/
theorem galRep_not_surjective_11a1_five : ¬ Function.Surjective (galRep (curve11a2⁄ℚ) 5) := by
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro hs
  obtain ⟨σ, hσ⟩ := hs (LinearEquiv.neg (ZMod 5))
  have h := galRep_point11Five σ
  rw [hσ] at h
  change -point11Five = point11Five at h
  have h2 : (2 : ZMod 5) • point11Five = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact point11Five_ne_zero ((smul_eq_zero.1 h2).resolve_left h20)

/-- **11a1 at `p = 5`**, in TauCeti's coefficients: `RhoBarSurjective (curve11a2⁄ℚ) 5` fails. -/
theorem not_torsionCoeff_surjective_11a1_five :
    ¬ ∀ A : (curve11a2⁄ℚ).TorsionCoeff 5 ≃+ (curve11a2⁄ℚ).TorsionCoeff 5,
      ∃ σ : AbsoluteGaloisGroup ℚ, ∀ P : (curve11a2⁄ℚ).TorsionCoeff 5, σ • P = A P := fun h ↦
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have := isElliptic_curve11a2
  galRep_not_surjective_11a1_five (galRep_surjective_of_torsionCoeff _ 5 h)

end TauTrack.LargeImage
