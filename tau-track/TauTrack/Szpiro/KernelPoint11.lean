module

public import TauTrack.BSDLadder.Velu11
public import TauTrack.S56.Sha27ThreeMuEquiv
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Cardinality

/-!
# The kernel of Vélu's isogeny `11a3 → 11a1` as points, and `ker φ̂ ≅ μ₅`

**Theorem** (Vélu 1971, kernel; Weil, duality of kernels). Let `W` be an elliptic curve over a
field `F` and `Φ` a finite subgroup of `W(F)`. A point `P ∈ W(F)` is sent to `O` by Vélu's isogeny
`W → W/Φ` exactly when `P ∈ Φ` (`pointMap_veluIsogeny_eq_zero_iff`). For
`φ : E₃ = 11a3 → E₁ = 11a1` with kernel `⟨A⟩`, `A = (0, 0)` (`BSDLadder.Velu11.phi11`):

* `φ(A) = O`, and `ker φ ∩ E₃(ℚ) = ⟨A⟩` (`pointMap_phi11_eq_zero_iff`, `pointMap_phi11_A₀`);
* `G_ℚ` acts trivially on `E₃(ℚˢ)[φ] = ⟨A⟩ ≅ ℤ/5` (`smul_kerCoeff_phi11`,
  `mem_zmultiples_kerPoint`);
* `Q ↦ e_φ(A, Q)` is a `G_ℚ`-equivariant isomorphism `E₁(ℚˢ)[φ̂] ≅ μ₅` (`weilDualEquiv`,
  `weilDualEquiv_smul`).

## The argument

TauCeti's `pointMap` sends `P` to `O` exactly when the pulled-back `x`-coordinate has a pole at
the place of `P` (`Hom.pointMap_eq_iff`). For Vélu's isogeny the pulled-back `x`-coordinate is
`veluX W Φ` (`fieldPullback_veluIsogeny_genericX`), whose poles are the translates of the place at
infinity by `Φ` (`one_lt_valuation_veluX_iff`), and the translate by `Q` of the place of `O` is the
place of `−Q` (`translation_smul_pointEquivDegreeOnePlace`). The change of variables in `phi11`
is an isomorphism. The Weil pairing `e_φ` is perfect and equivariant (TauCeti), and `A` is
rational and generates `E₃(ℚˢ)[φ]`, a group of prime order `5`.

## Classical links

* The kernel of `X₁(11) → X₀(11)` is the rational cuspidal subgroup `⟨A⟩ ≅ ℤ/5`; the kernel of the
  dual `X₀(11) → X₁(11)` is the Shimura subgroup, `≅ μ₅` (Mazur, *Modular curves and the
  Eisenstein ideal*, 1977).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny

namespace TauTrack.Szpiro.KernelPoint

/-! ## Vélu's kernel, as points -/

section Velu

variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F) [W.IsElliptic]
  (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]

/-- **The kernel of Vélu's isogeny is `Φ`, as points**: `P ∈ W(F)` maps to `O` under
`W → W/Φ` exactly when `P ∈ Φ`. -/
theorem pointMap_veluIsogeny_eq_zero_iff (P : W.Point) :
    (Hom.ofIsogeny (veluIsogeny W Φ)).pointMap P = 0 ↔ Point.equivBaseChangeSelf W P ∈ Φ := by
  have key : (Hom.ofIsogeny (veluIsogeny W Φ)).pointMap P = 0 ↔
      1 < (pointEquivDegreeOnePlace W P).val.valuation (veluX W Φ) := by
    rw [Hom.pointMap_eq_iff, map_zero, map_zero, sub_zero, mem_polePoints_iff,
      Hom.tautologicalPoint_ofIsogeny, CoordinatePullback.xCoord_tautologicalPoint,
      ← AdjoinRoot.mk_C, ← CoordinateRing.mk, ← Isogeny.fieldPullback_algebraMap,
      ← genericX_def, or_iff_right (CoordinatePullback.tautologicalPoint_ne_zero _),
      fieldPullback_veluIsogeny_genericX]
  rw [key, one_lt_valuation_veluX_iff]
  constructor
  · rintro ⟨⟨Q, hQ⟩, h⟩
    obtain ⟨R, rfl⟩ := (Point.equivBaseChangeSelf W).surjective Q
    dsimp only at h
    rw [← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def,
      translation_smul_pointEquivDegreeOnePlace, zero_sub] at h
    have hP : P = -R := (pointEquivDegreeOnePlace W).injective (Subtype.ext h)
    rw [hP, map_neg]
    exact neg_mem hQ
  · intro h
    refine ⟨⟨-(Point.equivBaseChangeSelf W P), neg_mem h⟩, ?_⟩
    dsimp only
    rw [← map_neg, ← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def,
      translation_smul_pointEquivDegreeOnePlace, zero_sub, neg_neg]

end Velu

/-! ## The kernel of `φ : 11a3 → 11a1` -/

open TauTrack.S52 TauTrack.BSDLadder.Velu11
open TauCeti.WorkedExamples (curve11a2 curve11a3)

/-- **`ker φ ∩ E₃(ℚ) = ⟨A⟩`** for `φ : 11a3 → 11a1`. -/
theorem pointMap_phi11_eq_zero_iff (P : W3.Point) :
    (Hom.ofIsogeny phi11).pointMap P = 0 ↔ Point.equivBaseChangeSelf W3 P ∈ Φ11 := by
  rw [← pointMap_veluIsogeny_eq_zero_iff, phi11, ← Hom.ofIsogeny_comp_ofIsogeny,
    Hom.comp_pointMap]
  set Q := (Hom.ofIsogeny (veluIsogeny W3 Φ11)).pointMap P
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Hom.pointMap_zero]⟩
  have hinv := Isogeny.variableChangeIsogeny_inv_comp (1 : VariableChange ℚ)
    one_smul_veluCurve_Φ11 (by rw [inv_one, one_smul, ← one_smul_veluCurve_Φ11, one_smul])
  have h' := congrArg (fun f ↦ (Hom.ofIsogeny f).pointMap Q) hinv
  simp only [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, h, Hom.pointMap_zero] at h'
  rw [← Hom.id_def, Hom.id_pointMap] at h'
  exact h'.symm

/-- The point `A = (0, 0)` of `E₃(ℚ)`. -/
noncomputable def A₀ : W3.Point := (Point.equivBaseChangeSelf W3).symm A

theorem A₀_ne_zero : A₀ ≠ 0 := fun h ↦ A_ne_zero (by
  rw [← (Point.equivBaseChangeSelf W3).apply_symm_apply A, ← A₀, h, map_zero])

/-- **`φ(A) = O`.** -/
theorem pointMap_phi11_A₀ : (Hom.ofIsogeny phi11).pointMap A₀ = 0 :=
  (pointMap_phi11_eq_zero_iff A₀).2 (by
    rw [A₀, AddEquiv.apply_symm_apply]
    exact AddSubgroup.mem_zmultiples A)

/-! ## The Galois modules `E₃[φ]` and `E₁[φ̂]` -/

instance : Algebra.IsSeparable phi11.fieldPullback.fieldRange W3.FunctionField :=
  ((phi11.isSeparable_dual_and_self_iff).2 (by rw [degree_phi11]; norm_num)).2

instance : Algebra.IsSeparable phi11.dual.fieldPullback.fieldRange W1.FunctionField :=
  ((phi11.isSeparable_dual_and_self_iff).2 (by rw [degree_phi11]; norm_num)).1

/-- `deg φ = 5` is invertible in `ℚ`. -/
theorem isUnit_degree_phi11 : IsUnit (phi11.degree : ℚ) := by
  rw [degree_phi11]
  exact isUnit_iff_ne_zero.2 (by norm_num)

/-- **The kernel point** `A ∈ E₃(ℚˢ)[φ]`. -/
noncomputable def kerPoint : (Hom.ofIsogeny phi11).KerCoeff :=
  ⟨(curve11a3.baseChange ℚ).basePointCoeff A₀, by
    classical
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, Hom.pointCoeffMap_basePointCoeff]
    exact (congrArg _ pointMap_phi11_A₀).trans (map_zero _)⟩

theorem kerPoint_ne_zero : kerPoint ≠ 0 := fun h ↦ A₀_ne_zero <|
  (curve11a3.baseChange ℚ).basePointCoeff_injective <|
    (congrArg Subtype.val h).trans (map_zero _).symm

theorem natCard_kerCoeff_phi11 : Nat.card (Hom.ofIsogeny phi11).KerCoeff = 5 := by
  rw [natCard_kerCoeff_eq_degree, degree_phi11]

theorem natCard_kerCoeff_phi11_dual : Nat.card (Hom.ofIsogeny phi11.dual).KerCoeff = 5 := by
  rw [phi11.natCard_kerCoeff_dual isUnit_degree_phi11, natCard_kerCoeff_phi11]

/-- **`E₃(ℚˢ)[φ] = ⟨A⟩`**: a group of prime order `5` generated by `A ≠ O`. -/
theorem mem_zmultiples_kerPoint (P : (Hom.ofIsogeny phi11).KerCoeff) :
    P ∈ AddSubgroup.zmultiples kerPoint := by
  have : Fact (Nat.card (Hom.ofIsogeny phi11).KerCoeff).Prime :=
    ⟨by rw [natCard_kerCoeff_phi11]; norm_num⟩
  rcases (AddSubgroup.zmultiples kerPoint).eq_bot_or_eq_top_of_prime_card with h | h
  · exact absurd (AddSubgroup.zmultiples_eq_bot.1 h) kerPoint_ne_zero
  · exact h ▸ AddSubgroup.mem_top P

theorem smul_kerPoint (σ : AbsoluteGaloisGroup ℚ) : σ • kerPoint = kerPoint :=
  Subtype.ext (smul_basePointCoeff _ σ A₀)

/-- **`G_ℚ` acts trivially on `E₃(ℚˢ)[φ]`.** -/
theorem smul_kerCoeff_phi11 (σ : AbsoluteGaloisGroup ℚ) (P : (Hom.ofIsogeny phi11).KerCoeff) :
    σ • P = P := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (mem_zmultiples_kerPoint P)
  rw [smul_comm, smul_kerPoint]

theorem zmultiples_kerPoint : AddSubgroup.zmultiples kerPoint = ⊤ :=
  eq_top_iff.2 fun P _ ↦ mem_zmultiples_kerPoint P

/-- `Q ↦ e_φ(A, Q)` on `E₁(ℚˢ)[φ̂]`, a `G_ℚ`-equivariant map to `μ₅` (S56 `weilDualAt`). -/
noncomputable abbrev weilDual :
    (Hom.ofIsogeny phi11.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ phi11.degree :=
  S56.Sha27Three.weilDualAt phi11 isUnit_degree_phi11 kerPoint smul_kerPoint

theorem weilDual_bijective : Function.Bijective weilDual :=
  S56.Sha27Three.weilDualAt_bijective _ _ _ _ zmultiples_kerPoint

/-- **`E₁(ℚˢ)[φ̂] ≅ μ₅`** as `G_ℚ`-modules, by `Q ↦ e_φ(A, Q)`. -/
noncomputable def weilDualEquiv :
    (Hom.ofIsogeny phi11.dual).KerCoeff ≃+ KummerCoeff ℚ phi11.degree :=
  AddEquiv.ofBijective weilDual.toAddMonoidHom weilDual_bijective

@[simp]
theorem weilDualEquiv_apply (Q : (Hom.ofIsogeny phi11.dual).KerCoeff) :
    weilDualEquiv Q = weilDual Q := rfl

theorem weilDualEquiv_smul (σ : AbsoluteGaloisGroup ℚ) (Q : (Hom.ofIsogeny phi11.dual).KerCoeff) :
    weilDualEquiv (σ • Q) = σ • weilDualEquiv Q :=
  weilDual.map_smul σ Q

end TauTrack.Szpiro.KernelPoint
