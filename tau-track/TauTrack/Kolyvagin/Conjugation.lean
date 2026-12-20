module

public import TauTrack.Kolyvagin.ConjugationAction
public import TauTrack.Kolyvagin.LocalAtKolyvaginPrime
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Restriction
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.GroupTheory.GroupAction.FixingSubgroup
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Topology.Algebra.ContinuousMonoidHom
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauTrack.S73.PrincipalPolarisation

/-!
# The action of `Gal(F/k)` on `H¹(F, E[p])`

Let `F/k` be a normal extension, embedded in `kˢ` by `σ₀`, and `E` an elliptic curve over
`k`. Through TauCeti's identification `G_F ≃ₜ* Gal(kˢ/σ₀(F))` and the identification of separable
closures `kˢ ≃ Fˢ` (`separableClosureAlgEquiv`), every `σ ∈ G_k` acts on `H¹(F, E[p])`
(`galoisConj`), by the generic construction of `ConjugationAction.lean`. Elements of
`Gal(kˢ/σ₀(F))` act trivially, so this is an action of `Gal(F/k)`. For `[F : k] = 2` the
nontrivial element acts as an involution (`galoisConj_galoisConj`).

**Theorem** (`localTateWeilPairing_galoisConj`). For nonarchimedean local fields `F/k`, the action
preserves the local Tate pairing: `⟨σ a, σ b⟩ = ⟨a, b⟩`.

At an inert prime `λ = ℓO_K` of an imaginary quadratic field, with `k = ℚ_ℓ` and `F = K_λ`, this is
the isometry of the local involution in Kolyvagin's argument.

## The argument

The cup product along the Weil pairing is natural for compatible pairs
(`explicitMap2_explicitCup11`), and the Weil pairing commutes with `σ` and with the
identification of separable closures. So `⟨σ a, σ b⟩` is the local invariant of `σ (a ∪ b)` in
`H²(F, μ_p)`. Mapping to `Br F`, the action of
`σ` on `Br F` fixes the restriction of every class of `Br k`
(`conj2_transport_explicitRes2`), and every class of `Br F` is such a restriction
(`brRes_surjective`). So `σ` fixes `Br F`, and the local invariant is unchanged.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory

section Galois

variable (k : Type*) [Field k] (F : Type*) [Field F] [Algebra k F]
  (σ₀ : F →ₐ[k] SeparableClosure k)

/-- The identification of separable closures `kˢ ≃ₐ[k] Fˢ` along `σ₀`. -/
noncomputable abbrev sepEquiv : SeparableClosure k ≃ₐ[k] SeparableClosure F :=
  separableClosureAlgEquiv k F σ₀

theorem absoluteGaloisGroupMap_sepEquiv (h : AbsoluteGaloisGroup F) :
    absoluteGaloisGroupMap (sepEquiv k F σ₀ : SeparableClosure k →ₐ[k] SeparableClosure F) h =
      (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ h : AbsoluteGaloisGroup k) := by
  rw [absoluteGaloisGroupMap_separableClosureAlgEquiv]
  rfl

variable (W : WeierstrassCurve k) (p : ℕ)

/-- `E(kˢ)[p] ≃ E(Fˢ)[p]` along the identification of separable closures. -/
noncomputable def torsionEquiv : W.TorsionCoeff p ≃+ (W⁄F).TorsionCoeff p :=
  AddEquiv.ofBijective (W.torsionCoeffBaseChange
      (sepEquiv k F σ₀ : SeparableClosure k →ₐ[k] SeparableClosure F) p)
    (W.torsionCoeffBaseChange_bijective p (sepEquiv k F σ₀).bijective)

theorem torsionEquiv_smul (h : AbsoluteGaloisGroup F) (P : W.TorsionCoeff p) :
    torsionEquiv k F σ₀ W p (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ h • P) =
      h • torsionEquiv k F σ₀ W p P := by
  change W.torsionCoeffBaseChange _ p ((absoluteGaloisGroupEquivFixingSubgroup k F σ₀ h :
    AbsoluteGaloisGroup k) • P) = _
  rw [← absoluteGaloisGroupMap_sepEquiv, torsionCoeffBaseChange_smul]
  rfl

variable [Normal k F]

/-- **The action of `σ ∈ G_k` on `H¹(F, E[p])`.** -/
noncomputable def galoisConj (σ : AbsoluteGaloisGroup k) :
    H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p) →+
      H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p) :=
  conj1 σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₀)
    (torsionEquiv k F σ₀ W p) (torsionEquiv_smul k F σ₀ W p) σ

/-- **For `σ² ∈ Gal(kˢ/σ₀(F))`, for instance `[F : k] = 2`, the action is an involution.** -/
theorem galoisConj_galoisConj {σ : AbsoluteGaloisGroup k}
    (hσ : σ * σ ∈ σ₀.fieldRange.fixingSubgroup) (x) :
    galoisConj k F σ₀ W p σ (galoisConj k F σ₀ W p σ x) = x :=
  conj1_conj1_of_mul_self_mem _ _ _ _ hσ x

end Galois

section Coefficients

variable (k : Type*) [Field k] (F : Type*) [Field F] [Algebra k F]
  (σ₀ : F →ₐ[k] SeparableClosure k)

/-- `μ_n(kˢ) ≃ μ_n(Fˢ)` along the identification of separable closures. -/
noncomputable def kummerEquiv (n : ℕ) : KummerCoeff k n ≃+ KummerCoeff F n :=
  AddEquiv.ofBijective (kummerCoeffBaseChange n
      (sepEquiv k F σ₀ : SeparableClosure k →ₐ[k] SeparableClosure F)) (by
    refine ⟨fun x y h => Additive.toMul.injective (Subtype.ext (Units.ext
      ((sepEquiv k F σ₀).injective ?_))), fun y => ?_⟩
    · simpa using congrArg (fun z : KummerCoeff F n =>
        ((z.toMul : (SeparableClosure F)ˣ) : SeparableClosure F)) h
    · refine ⟨Additive.ofMul (restrictRootsOfUnity (sepEquiv k F σ₀).symm n y.toMul), ?_⟩
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      simp [kummerCoeffBaseChange, restrictRootsOfUnity_coe_apply])

theorem kummerEquiv_smul (n : ℕ) (h : AbsoluteGaloisGroup F) (x : KummerCoeff k n) :
    kummerEquiv k F σ₀ n (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ h • x) =
      h • kummerEquiv k F σ₀ n x := by
  change kummerCoeffBaseChange n _ ((absoluteGaloisGroupEquivFixingSubgroup k F σ₀ h :
    AbsoluteGaloisGroup k) • x) = _
  rw [← absoluteGaloisGroupMap_sepEquiv, kummerCoeffBaseChange_smul]
  rfl

/-- `(kˢ)ˣ ≃ (Fˢ)ˣ` along the identification of separable closures (TauCeti's `unitsCoeffMap`). -/
noncomputable def unitsEquiv : UnitsCoeff k ≃+ UnitsCoeff F :=
  (unitsCoeffMap k F σ₀).toAddEquiv (unitsCoeffMapSymm k F σ₀)
    (unitsCoeffMapSymm_comp_unitsCoeffMap k F σ₀) (unitsCoeffMap_comp_unitsCoeffMapSymm k F σ₀)

theorem unitsEquiv_smul (h : AbsoluteGaloisGroup F) (x : UnitsCoeff k) :
    unitsEquiv k F σ₀ (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ h • x) =
      h • unitsEquiv k F σ₀ x :=
  unitsCoeffMap_smul k F σ₀ h x

theorem kummerCoeffIncl_kummerEquiv (n : ℕ) (x : KummerCoeff k n) :
    kummerCoeffIncl F n (kummerEquiv k F σ₀ n x) = unitsEquiv k F σ₀ (kummerCoeffIncl k n x) :=
  Additive.toMul.injective (Units.ext (by
    simp [kummerEquiv, unitsEquiv, kummerCoeffBaseChange, separableClosureAlgEquiv_apply]))

end Coefficients

section Isometry

variable (k : Type*) [Field k] (F : Type*) [Field F] [Algebra k F]
  (σ₀ : F →ₐ[k] SeparableClosure k) [Normal k F]

/-- The action of `σ ∈ G_k` on `H²(F, μ_n)`. -/
noncomputable abbrev galoisConjMu (n : ℕ) (σ : AbsoluteGaloisGroup k) :
    H2 (AbsoluteGaloisGroup F) (KummerCoeff F n) →+ H2 (AbsoluteGaloisGroup F) (KummerCoeff F n) :=
  conj2 σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₀)
    (kummerEquiv k F σ₀ n) (kummerEquiv_smul k F σ₀ n) σ

/-- The action of `σ ∈ G_k` on `H²(F, (Fˢ)ˣ)`. -/
noncomputable abbrev galoisConjUnits (σ : AbsoluteGaloisGroup k) :
    H2 (AbsoluteGaloisGroup F) (UnitsCoeff F) →+ H2 (AbsoluteGaloisGroup F) (UnitsCoeff F) :=
  conj2 σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₀)
    (unitsEquiv k F σ₀) (unitsEquiv_smul k F σ₀) σ

/-- The inclusion `μ_n → (Fˢ)ˣ` commutes with the action of `σ` on `H²`. -/
theorem explicitCoeff2_galoisConjMu (n : ℕ) (σ : AbsoluteGaloisGroup k)
    (x : H2 (AbsoluteGaloisGroup F) (KummerCoeff F n)) :
    explicitCoeff2 _ _ (kummerCoeffInclHom F n) continuous_of_discreteTopology
        (galoisConjMu k F σ₀ n σ x) =
      galoisConjUnits k F σ₀ σ
        (explicitCoeff2 _ _ (kummerCoeffInclHom F n) continuous_of_discreteTopology x) := by
  have hincl : ∀ (g : AbsoluteGaloisGroup F) (m : KummerCoeff F n),
      kummerCoeffInclHom F n (g • m) = g • kummerCoeffInclHom F n m :=
    fun g m => (kummerCoeffInclHom F n).map_smul g m
  have hμ := conjCoeff_smul σ₀.fieldRange.fixingSubgroup
    (absoluteGaloisGroupEquivFixingSubgroup k F σ₀) (kummerEquiv k F σ₀ n)
    (kummerEquiv_smul k F σ₀ n) σ
  have hU := conjCoeff_smul σ₀.fieldRange.fixingSubgroup
    (absoluteGaloisGroupEquivFixingSubgroup k F σ₀) (unitsEquiv k F σ₀)
    (unitsEquiv_smul k F σ₀) σ
  have h1 := explicitMap2_comp (AbsoluteGaloisGroup F) (KummerCoeff F n) (AbsoluteGaloisGroup F)
    (KummerCoeff F n) _ _ continuous_of_discreteTopology hμ (AbsoluteGaloisGroup F) (UnitsCoeff F)
    (ContinuousMonoidHom.id _) (kummerCoeffInclHom F n).toAddMonoidHom
    continuous_of_discreteTopology hincl
  have h2 := explicitMap2_comp (AbsoluteGaloisGroup F) (KummerCoeff F n) (AbsoluteGaloisGroup F)
    (UnitsCoeff F) (ContinuousMonoidHom.id _) (kummerCoeffInclHom F n).toAddMonoidHom
    continuous_of_discreteTopology hincl (AbsoluteGaloisGroup F) (UnitsCoeff F) _ _
    continuous_of_discreteTopology hU
  refine (DFunLike.congr_fun h1 x).symm.trans ((DFunLike.congr_fun
    (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_) x).trans (DFunLike.congr_fun h2 x))
  · ext h
    rfl
  · refine AddMonoidHom.ext fun y => ?_
    obtain ⟨y, rfl⟩ := (kummerEquiv k F σ₀ n).surjective y
    change kummerCoeffIncl F n (kummerEquiv k F σ₀ n (σ • (kummerEquiv k F σ₀ n).symm
        (kummerEquiv k F σ₀ n y))) = unitsEquiv k F σ₀ (σ • (unitsEquiv k F σ₀).symm
        (kummerCoeffIncl F n (kummerEquiv k F σ₀ n y)))
    rw [AddEquiv.symm_apply_apply, kummerCoeffIncl_kummerEquiv, kummerCoeffIncl_kummerEquiv,
      AddEquiv.symm_apply_apply, kummerCoeffIncl_equivariant]

variable (W : WeierstrassCurve k) [W.IsElliptic] (p : ℕ)

/-- **The Weil cup product is equivariant**: `σ a ∪ σ b = σ (a ∪ b)` in `H²(F, μ_p)`. -/
theorem torsionH1WeilPairing_galoisConj (hp : IsUnit (p : k)) (hpF : IsUnit (p : F))
    (σ : AbsoluteGaloisGroup k) (a b : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)) :
    (W⁄F).torsionH1WeilPairing p hpF (galoisConj k F σ₀ W p σ a) (galoisConj k F σ₀ W p σ b) =
      galoisConjMu k F σ₀ p σ ((W⁄F).torsionH1WeilPairing p hpF a b) := by
  simp only [torsionH1WeilPairing_eq_explicitCup11, galoisConj, galoisConjMu, conj1, conj2]
  have hc := conjCoeff_smul σ₀.fieldRange.fixingSubgroup
    (absoluteGaloisGroupEquivFixingSubgroup k F σ₀) (torsionEquiv k F σ₀ W p)
    (torsionEquiv_smul k F σ₀ W p) σ
  refine (explicitMap2_explicitCup11 _ _ _ _ _ continuous_of_discreteTopology
    ((W⁄F).torsionCoeffWeilPairing_smul p hpF) _ _ _ _ _ continuous_of_discreteTopology
    ((W⁄F).torsionCoeffWeilPairing_smul p hpF) _ _ _ _ continuous_of_discreteTopology
    continuous_of_discreteTopology continuous_of_discreteTopology hc hc
    (conjCoeff_smul σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₀)
      (kummerEquiv k F σ₀ p) (kummerEquiv_smul k F σ₀ p) σ) (fun P Q => ?_) a b).symm
  obtain ⟨P, rfl⟩ := (torsionEquiv k F σ₀ W p).surjective P
  obtain ⟨Q, rfl⟩ := (torsionEquiv k F σ₀ W p).surjective Q
  have hb := W.torsionCoeffWeilPairing_torsionCoeffBaseChange hp
    (sepEquiv k F σ₀ : SeparableClosure k →ₐ[k] SeparableClosure F)
  simp only [conjCoeff_apply, AddEquiv.symm_apply_apply]
  change kummerEquiv k F σ₀ p (σ • (kummerEquiv k F σ₀ p).symm
      ((W⁄F).torsionCoeffWeilPairing p _ (W.torsionCoeffBaseChange _ p P)
        (W.torsionCoeffBaseChange _ p Q))) =
    (W⁄F).torsionCoeffWeilPairing p _ (W.torsionCoeffBaseChange _ p (σ • P))
      (W.torsionCoeffBaseChange _ p (σ • Q))
  rw [hb, hb]
  change kummerEquiv k F σ₀ p (σ • (kummerEquiv k F σ₀ p).symm
      (kummerEquiv k F σ₀ p (W.torsionCoeffWeilPairing p hp P Q))) =
    kummerEquiv k F σ₀ p (W.torsionCoeffWeilPairing p hp (σ • P) (σ • Q))
  rw [AddEquiv.symm_apply_apply, torsionCoeffWeilPairing_smul]

end Isometry

section Local

variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra k F] [ValuativeExtension k F] (σ₀ : F →ₐ[k] SeparableClosure k)
  [Normal k F]

/-- **`Gal(F/k)` acts trivially on `Br F`** for nonarchimedean local fields: every class is
restricted from `Br k` (`brRes_surjective`), and restricted classes are fixed. -/
theorem galoisConjUnits_eq_self (σ : AbsoluteGaloisGroup k)
    (y : H2 (AbsoluteGaloisGroup F) (UnitsCoeff F)) : galoisConjUnits k F σ₀ σ y = y := by
  obtain ⟨x, hx⟩ := brRes_surjective k F σ₀ (unitsRepH2Equiv F y)
  rw [brRes_apply] at hx
  have hy : y = transport2 σ₀.fieldRange.fixingSubgroup
      (absoluteGaloisGroupEquivFixingSubgroup k F σ₀) (unitsEquiv k F σ₀)
      (unitsEquiv_smul k F σ₀) (explicitRes2 (AbsoluteGaloisGroup k) (UnitsCoeff k)
        σ₀.fieldRange.fixingSubgroup ((unitsRepH2Equiv k).symm x)) :=
    (unitsRepH2Equiv F).injective hx.symm
  rw [hy]
  exact conj2_transport_explicitRes2 _ _ _ _ σ _

/-- **`Gal(F/k)` preserves the local invariant on `H²(F, μ_n)`.** -/
theorem explicitH2MuEquivZMod_galoisConjMu {n : ℕ} (hn : IsUnit (n : F)) (σ : AbsoluteGaloisGroup k)
    (x : H2 (AbsoluteGaloisGroup F) (KummerCoeff F n)) :
    explicitH2MuEquivZMod F hn (galoisConjMu k F σ₀ n σ x) = explicitH2MuEquivZMod F hn x := by
  have := hn.neZero_natCast
  apply ZMod.toRatAddCircle_injective n
  rw [toRatAddCircle_explicitH2MuEquivZMod, toRatAddCircle_explicitH2MuEquivZMod,
    h2MuToBr_galRepOfModuleH2Equiv_eq_explicitCoeff2,
    h2MuToBr_galRepOfModuleH2Equiv_eq_explicitCoeff2, explicitCoeff2_galoisConjMu,
    galoisConjUnits_eq_self]

variable (W : WeierstrassCurve k) [W.IsElliptic] (p : ℕ)

/-- **The local Tate pairing is `Gal(F/k)`-invariant**: `⟨σ a, σ b⟩ = ⟨a, b⟩`. -/
theorem localTateWeilPairing_galoisConj (hp : IsUnit (p : k)) (hpF : IsUnit (p : F))
    (σ : AbsoluteGaloisGroup k) (a b : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)) :
    (W⁄F).localTateWeilPairing p hpF (galoisConj k F σ₀ W p σ a) (galoisConj k F σ₀ W p σ b) =
      (W⁄F).localTateWeilPairing p hpF a b := by
  rw [localTateWeilPairing_apply, localTateWeilPairing_apply,
    torsionH1WeilPairing_galoisConj k F σ₀ W p hp hpF, explicitH2MuEquivZMod_galoisConjMu]

end Local

end TauTrack.Kolyvagin
