module

public import TauTrack.Kolyvagin.HeegnerSystem
public import TauTrack.Kolyvagin.RhoBar
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Units
public import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
public import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
public import TauCeti.NumberTheory.NumberField.Quadratic.DecompositionLaw
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
public import TauCeti.RingTheory.RamificationInertia.Bijective
public import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
import all Mathlib.Algebra.Field.Defs
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IntermediateField.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.GroupTheory.GroupAction.FixingSubgroup
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import all Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import all Mathlib.RingTheory.Ideal.Defs
import all Mathlib.RingTheory.Ideal.Span
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.NumberTheory.LocalField.RamificationGroup
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
import all TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Topology.FiberBundle.Constructions
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.SemilocalUnits
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# Ring class field tower (B1) and torsion vanishing in abelian extensions (B3)

This file supplies the arithmetic field-tower machinery for Kolyvagin's theorem (steps B1 and B3
of `docs/CS-KOLYVAGIN-K1.md`):

* **Abelian Galois levels (`abelianGaloisLevel`).** Every finite abelian intermediate field
  `L : IntermediateField K (SeparableClosure K)` yields a `GaloisLevel` for any elliptic curve
  `W/K`, with group `AbelianGal K L ≃* Gal(L/K)`, open normal subgroup `L.fixingSubgroup`, and
  point module `(W⁄L).toAffine.Point`.
* **B3 (`torsion_eq_zero_of_isAbelianGalois`).** If `W/k` is an elliptic curve with
  `RhoBarSurjective W p`, `p` is an odd prime invertible in `K`, and `[K : k] = 2`, then
  `E(L)[p] = 0` for *every* finite abelian extension `L/K` (including every ring class field
  `K[f]`, uniformly for all odd primes including `p = 3`). The proof exhibits a single commutator
  `[w, u] ∈ [G_K, G_K]` acting on `E[p]` as `(a, c) ↦ (a − c, 2c − a)`, which has no nonzero
  fixed vector in any characteristic.
* **Local–global bridges.** Unramified primes send local inertia into `L.fixingSubgroup`
  (`absoluteGaloisGroupMap_mem_fixingSubgroup_of_isUnramifiedAt`), completely split primes send
  the full local absolute Galois group into `L.fixingSubgroup`
  (`absoluteGaloisGroupMap_mem_fixingSubgroup_of_splits`), and every element of the global inertia
  group of the place above `v` lifts to `separableClosureInertiaSubgroup (v.adicCompletion K)`
  (`exists_mem_inertia_restrictNormal_eq`).
* **B1 (ring class tower `ringClassFieldOf K f = ringClassField (intAddMulOrder K f)`).** For a
  quadratic number field `K`:
  * monotonicity `f₁ ∣ f₂ → K[f₁] ≤ K[f₂]` (`ringClassFieldOf_le`),
  * unramifiedness outside `f` (`isUnramifiedAt_ringClassFieldOf`,
    `inertia_le_fixingSubgroup_ringClassFieldOf`),
  * complete splitting of inert primes `ℓ ∤ f` in `K[f]`
    (`ncard_primesOver_ringClassFieldOf_of_inert`,
    `localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert`),
  * step degree `[K[fℓ] : K[f]] = ℓ + 1` (`finrank_ringClassFieldOf_mul`,
    `finrank_ringClassFieldOf_mul_over`),
  * total ramification of `λ = (ℓ)` in `K[fℓ]/K[f]` (`inertia_ringClassFieldOf_mul_eq`),
  * surjectivity of local inertia onto `Gal(K[fℓ]/K[f])`
    (`inertia_surjective_ringClassFieldOf_mul`, feeding B7's `hram`), and
  * cyclicity of `Gal(K[fℓ]/K[f])` via the tame ramification quotient
    (`isCyclic_fixingSubgroup_ringClassFieldOf_mul`).

Classical: Cox, *Primes of the Form x² + ny²*, §§7, 9; Gross, *Kolyvagin's work on modular
elliptic curves* (1991), §§2–3.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.NumberFieldOrder TauCeti.LocalFieldsRamification
  TauCeti.Multiquadratic IsDedekindDomain NumberField ValuativeRel
open scoped Pointwise AdicCompletionExtension

/-! ### Abelian Galois levels -/

section AbelianLevel

/-- Wrapper around `L ≃ₐ[K] L` carrying a `CommGroup` instance when `IsAbelianGalois K L`,
avoiding any typeclass diamond with `Group (L ≃ₐ[K] L)`. -/
@[ext]
structure AbelianGal (K L : Type*) [Field K] [Field L] [Algebra K L] where
  /-- The underlying `K`-automorphism of `L`. -/
  val : L ≃ₐ[K] L

namespace AbelianGal

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The group structure on `AbelianGal K L`, commutative when `IsAbelianGalois K L`. -/
noncomputable instance [IsAbelianGalois K L] : CommGroup (AbelianGal K L) where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := AbelianGal.ext (mul_assoc a.val b.val c.val)
  one_mul a := AbelianGal.ext (one_mul a.val)
  mul_one a := AbelianGal.ext (mul_one a.val)
  inv_mul_cancel a := AbelianGal.ext (inv_mul_cancel a.val)
  mul_comm a b := AbelianGal.ext (algEquiv_commute_of_isAbelianGalois a.val b.val).eq

/-- Identification `AbelianGal K L ≃* Gal(L/K)`. -/
noncomputable def mulEquiv (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] : AbelianGal K L ≃* (L ≃ₐ[K] L) where
  toFun := AbelianGal.val
  invFun := AbelianGal.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem mulEquiv_apply [IsAbelianGalois K L] (σ : AbelianGal K L) :
    mulEquiv K L σ = σ.val := rfl

@[simp]
theorem mulEquiv_symm_apply [IsAbelianGalois K L] (σ : L ≃ₐ[K] L) :
    (mulEquiv K L).symm σ = ⟨σ⟩ := rfl

/-- `AbelianGal K L` acts on `E(L)` by applying the automorphism to point coordinates. -/
noncomputable instance (W : WeierstrassCurve K) [DecidableEq L] [IsAbelianGalois K L] :
    DistribMulAction (AbelianGal K L) (W⁄L).toAffine.Point where
  smul σ P := Affine.Point.map (W' := W.toAffine) σ.val.toAlgHom P
  one_smul P := by
    change Affine.Point.map (W' := W.toAffine) (AlgHom.id K L) P = P
    exact Affine.Point.map_id P
  mul_smul σ τ P := by
    change Affine.Point.map (W' := W.toAffine) (σ.val.toAlgHom.comp τ.val.toAlgHom) P = _
    exact (Affine.Point.map_map τ.val.toAlgHom σ.val.toAlgHom P).symm
  smul_zero σ := map_zero _
  smul_add σ P Q := map_add _ P Q

theorem smul_def (W : WeierstrassCurve K) [DecidableEq L] [IsAbelianGalois K L]
    (σ : AbelianGal K L) (P : (W⁄L).toAffine.Point) :
    σ • P = Affine.Point.map (W' := W.toAffine) σ.val.toAlgHom P := rfl

end AbelianGal

variable {K : Type*} [Field K]

open scoped Classical in
/-- **The Galois level attached to a finite abelian subextension `L` of `Kˢ/K`.** -/
noncomputable def abelianGaloisLevel (W : WeierstrassCurve K)
    (L : IntermediateField K (SeparableClosure K)) [DecidableEq L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    GaloisLevel (AbsoluteGaloisGroup K) W.PointCoeff (AbelianGal K L) (W⁄L).toAffine.Point where
  N := L.fixingSubgroup
  normal := L.fixingSubgroup_normal
  isOpen := by
    have h := isOpen_fixingSubgroup_fieldRange K L L.val
    rwa [IntermediateField.fieldRange_val] at h
  res := (AbelianGal.mulEquiv K L).symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom L)
  res_surjective :=
    (AbelianGal.mulEquiv K L).symm.surjective.comp
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (SeparableClosure K))
  res_eq_one n hn := by
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe]
    have hker : n ∈ (AlgEquiv.restrictNormalHom L).ker := by
      rwa [IntermediateField.restrictNormalHom_ker]
    rw [MonoidHom.mem_ker.mp hker, map_one]
  incl := W.pointCoeffEquiv.toAddMonoidHom.comp (Affine.Point.map (W' := W.toAffine) L.val)
  incl_injective := W.pointCoeffEquiv.injective.comp (Affine.Point.map_injective L.val)
  incl_smul g a := by
    have hhom : L.val.comp (AlgEquiv.restrictNormalHom L g).toAlgHom = g.toAlgHom.comp L.val :=
      AlgHom.ext fun x => AlgEquiv.restrictNormal_commutes g L x
    change W.pointCoeffEquiv
        (Affine.Point.map (W' := W.toAffine) L.val
          (Affine.Point.map (W' := W.toAffine) (AlgEquiv.restrictNormalHom L g).toAlgHom a)) =
      g • W.pointCoeffEquiv (Affine.Point.map (W' := W.toAffine) L.val a)
    rw [smul_pointCoeffEquiv, Affine.Point.map_map, Affine.Point.map_map, hhom]
  exists_incl_eq x hx := by
    rcases hp : W.pointCoeffEquiv.symm x with _ | ⟨a, b, hns⟩
    · refine ⟨0, ?_⟩
      rw [map_zero]
      exact (W.pointCoeffEquiv.symm_apply_eq).mp hp |>.symm
    · have ha : a ∈ L := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup L]
        intro ⟨n, hn⟩
        have hnx := hx n hn
        have hmap : Affine.Point.map n.toAlgHom (W.pointCoeffEquiv.symm x) =
            W.pointCoeffEquiv.symm x := by
          rw [← pointCoeffEquiv_symm_smul, hnx]
        rw [hp, Affine.Point.map_some] at hmap
        exact (Affine.Point.some.inj hmap).1
      have hb : b ∈ L := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup L]
        intro ⟨n, hn⟩
        have hnx := hx n hn
        have hmap : Affine.Point.map n.toAlgHom (W.pointCoeffEquiv.symm x) =
            W.pointCoeffEquiv.symm x := by
          rw [← pointCoeffEquiv_symm_smul, hnx]
        rw [hp, Affine.Point.map_some] at hmap
        exact (Affine.Point.some.inj hmap).2
      have hnsL : (W⁄L).toAffine.Nonsingular ⟨a, ha⟩ ⟨b, hb⟩ :=
        (W.toAffine.baseChange_nonsingular L.val.injective ⟨a, ha⟩ ⟨b, hb⟩).1
          (by simpa using hns)
      refine ⟨.some ⟨a, ha⟩ ⟨b, hb⟩ hnsL, ?_⟩
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Affine.Point.map_some]
      apply W.pointCoeffEquiv.symm.injective
      rw [W.pointCoeffEquiv.symm_apply_apply, hp]
      rfl

@[simp]
theorem abelianGaloisLevel_N (W : WeierstrassCurve K)
    (L : IntermediateField K (SeparableClosure K)) [DecidableEq L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    (abelianGaloisLevel W L).N = L.fixingSubgroup := rfl

theorem abelianGaloisLevel_N_le (W : WeierstrassCurve K)
    {L₁ L₂ : IntermediateField K (SeparableClosure K)}
    [DecidableEq L₁] [FiniteDimensional K L₁] [IsAbelianGalois K L₁]
    [DecidableEq L₂] [FiniteDimensional K L₂] [IsAbelianGalois K L₂] (hle : L₁ ≤ L₂) :
    (abelianGaloisLevel W L₂).N ≤ (abelianGaloisLevel W L₁).N :=
  IntermediateField.fixingSubgroup_antitone hle

open scoped Classical in
theorem abelianGaloisLevel_incl_map (W : WeierstrassCurve K)
    {L₁ L₂ : IntermediateField K (SeparableClosure K)}
    [DecidableEq L₁] [FiniteDimensional K L₁] [IsAbelianGalois K L₁]
    [DecidableEq L₂] [FiniteDimensional K L₂] [IsAbelianGalois K L₂] (hle : L₁ ≤ L₂)
    (P : (W⁄L₁).toAffine.Point) :
    (abelianGaloisLevel W L₂).incl
        (Affine.Point.map (W' := W.toAffine) (IntermediateField.inclusion hle) P) =
      (abelianGaloisLevel W L₁).incl P := by
  change W.pointCoeffEquiv (Affine.Point.map (W' := W.toAffine) L₂.val
      (Affine.Point.map (W' := W.toAffine) (IntermediateField.inclusion hle) P)) =
    W.pointCoeffEquiv (Affine.Point.map (W' := W.toAffine) L₁.val P)
  rw [Affine.Point.map_map]
  rfl

end AbelianLevel

/-! ### B3: `E(L)[p] = 0` for every finite abelian extension `L/K` -/

section B3TorsionVanishing

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsSeparable k K]

/-- **Commutator vanishing in `GL₂(𝔽_p)`**: if `u = [[1, 1], [0, 1]]`, `l = [[1, 0], [1, 1]]`,
and `w = u l⁻¹ u = [[0, 1], [-1, 0]]`, then `[w, u] = w u w⁻¹ u⁻¹` fixes a vector `x` iff
`x = 0`. -/
private theorem eq_zero_of_commutator_shear_fix {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] (b : Module.Basis (Fin 2) (ZMod p) M)
    {G : Type*} [Group G] [DistribMulAction G M]
    {gU gL : G} (hgU : ∀ x : M, gU • x = shearUp b 1 x)
    (hgL : ∀ x : M, gL • x = shearDown b 1 x)
    {x : M} (hfix : (gU * gL⁻¹ * gU * gU * (gU * gL⁻¹ * gU)⁻¹ * gU⁻¹) • x = x) :
    x = 0 := by
  have hgU_inv : ∀ y : M, gU⁻¹ • y = shearUp b (-1) y := fun y => by
    apply (shearUpEquiv b 1).injective
    change shearUp b 1 (gU⁻¹ • y) = shearUp b 1 (shearUp b (-1) y)
    rw [← hgU, ← mul_smul, mul_inv_cancel, one_smul, ← LinearMap.comp_apply, shearUp_comp,
      add_neg_cancel, shearUp_zero, LinearMap.id_apply]
  have hgL_inv : ∀ y : M, gL⁻¹ • y = shearDown b (-1) y := fun y => by
    apply (shearDownEquiv b 1).injective
    change shearDown b 1 (gL⁻¹ • y) = shearDown b 1 (shearDown b (-1) y)
    rw [← hgL, ← mul_smul, mul_inv_cancel, one_smul, ← LinearMap.comp_apply, shearDown_comp,
      add_neg_cancel, shearDown_zero, LinearMap.id_apply]
  set w : G := gU * gL⁻¹ * gU
  have hw : ∀ y : M, w • y = b.repr y 1 • b 0 + (-b.repr y 0) • b 1 := fun y => by
    simp only [w, mul_smul, hgU, hgL_inv]
    conv_lhs => rw [eq_repr b y]
    simp only [map_add, map_neg, map_smul, shearUp_zero_apply, shearUp_one_apply,
      shearDown_zero_apply, shearDown_one_apply, one_smul, neg_smul, smul_add, smul_neg]
    module
  have hw_inv : ∀ y : M, w⁻¹ • y = (-b.repr y 1) • b 0 + b.repr y 0 • b 1 := fun y => by
    apply (MulAction.toPerm w).injective
    simp only [MulAction.toPerm_apply, ← mul_smul, mul_inv_cancel, one_smul]
    rw [hw]
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, neg_neg]
    exact eq_repr b y
  have hcomm : (w * gU * w⁻¹ * gU⁻¹) • x =
      (b.repr x 0 - b.repr x 1) • b 0 + (2 * b.repr x 1 - b.repr x 0) • b 1 := by
    simp only [mul_smul, hgU_inv, hw_inv, hgU, hw]
    have h1 : shearUp b (-1) x = (b.repr x 0 - b.repr x 1) • b 0 + b.repr x 1 • b 1 := by
      conv_lhs => rw [eq_repr b x]
      simp only [map_add, map_smul, shearUp_zero_apply, shearUp_one_apply, neg_smul, one_smul,
        smul_add, smul_neg]
      module
    rw [h1]
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, shearUp_zero_apply, shearUp_one_apply, one_smul, smul_add]
    module
  have hfix' : (w * gU * w⁻¹ * gU⁻¹) • x = x := by
    simpa only [w, mul_assoc] using hfix
  rw [hcomm] at hfix'
  have hc0 := congrArg (fun y => b.repr y 0) hfix'
  have hc1 := congrArg (fun y => b.repr y 1) hfix'
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add] at hc0 hc1
  have hr1 : b.repr x 1 = 0 := by linear_combination -hc0
  have hr0 : b.repr x 0 = 0 := by linear_combination -hc1 + hr1
  rw [eq_repr b x, hr0, hr1, zero_smul, zero_smul, add_zero]

/-- **Every `p`-torsion point fixed by the commutator subgroup `[G_K, G_K]` is `0`**, when
`ρ̄_p` is surjective over `k`, `p` is an odd prime invertible in `K`, and `[K : k] = 2`. -/
theorem eq_zero_of_commutator_fix {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hK : Module.finrank k K = 2) {W : WeierstrassCurve k} [W.IsElliptic]
    (hsurj : RhoBarSurjective W p) (hpK : IsUnit (p : K))
    {P : (W⁄K).TorsionCoeff p}
    (hfix : ∀ g₁ g₂ : AbsoluteGaloisGroup K,
      (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) • P = P) :
    P = 0 := by
  let b := torsionCoeffBasis (W⁄K) p hpK
  have hsq := exists_smul_eq_sq_of_rhoBarSurjective p hK hsurj
  obtain ⟨gU, hgU⟩ := exists_smul_eq_shearUp hsq hp b
  obtain ⟨gL, hgL⟩ := exists_smul_eq_shearDown hsq hp b
  exact eq_zero_of_commutator_shear_fix b hgU hgL (hfix (gU * gL⁻¹ * gU) gU)

/-- **B3: `E(L)[p] = 0` for every finite abelian extension `L/K`.** If `ρ̄_p` is surjective over
`k`, `p` is an odd prime invertible in `K`, and `[K : k] = 2`, then no finite abelian extension
`L` of `K` acquires a nonzero `p`-torsion point. Works uniformly for every odd prime `p`,
including `p = 3`. -/
theorem torsion_eq_zero_of_isAbelianGalois {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hK : Module.finrank k K = 2) {W : WeierstrassCurve k} [W.IsElliptic]
    (hsurj : RhoBarSurjective W p) (hpK : IsUnit (p : K))
    (L : IntermediateField K (SeparableClosure K)) [DecidableEq L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (a : ((W⁄K)⁄L).toAffine.Point) (ha : p • a = 0) : a = 0 := by
  let lv := abelianGaloisLevel (W⁄K) L
  have htor : p • lv.incl a = 0 := by rw [← map_nsmul, ha, map_zero]
  let P : (W⁄K).TorsionCoeff p := ⟨lv.incl a, AddSubgroup.torsionBy.nsmul_iff.mpr htor⟩
  have hP : P = 0 := eq_zero_of_commutator_fix hp hK hsurj hpK fun g₁ g₂ => by
    apply Subtype.ext
    have hmem : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ lv.N := by
      rw [abelianGaloisLevel_N, ← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker,
        map_mul, map_mul, map_mul, map_inv, map_inv]
      have hc := (algEquiv_commute_of_isAbelianGalois
        (AlgEquiv.restrictNormalHom L g₁) (AlgEquiv.restrictNormalHom L g₂)).eq
      rw [hc]
      group
    exact lv.smul_incl_of_mem a hmem
  exact lv.incl_injective (by simpa [P] using congrArg Subtype.val hP)

end B3TorsionVanishing

/-! ### Local–global Galois bridges -/

section LocalGlobalBridges

variable {K : Type} [Field K] [NumberField K]

/-- **Unramified places kill local inertia**: if every prime of `E` above `v` is unramified over
`K`, then along any embedding `τ : Kˢ →ₐ[K] K_vˢ`, local inertia `I_{K_v}` maps into
`E.fixingSubgroup`. -/
theorem absoluteGaloisGroupMap_mem_fixingSubgroup_of_isUnramifiedAt
    (E : IntermediateField K (SeparableClosure K)) [NumberField E]
    (v : HeightOneSpectrum (𝓞 K))
    (hunr : ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime], Q.LiesOver v.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {g : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hg : g ∈ separableClosureInertiaSubgroup (v.adicCompletion K)) :
    absoluteGaloisGroupMap τ g ∈ E.fixingSubgroup := by
  obtain ⟨w, hw, τ', hτ⟩ := exists_algHom_adicCompletion_eq E v
    (τ.comp (IsScalarTower.toAlgHom K E (SeparableClosure K)))
  have : w.asIdeal.LiesOver v.asIdeal := hw
  have : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := hunr w.asIdeal hw
  have : IsUnramified (v.adicCompletion K) (w.adicCompletion E) :=
    HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
  have hrange : τ'.fieldRange ≤
      maximalUnramifiedExtension (v.adicCompletion K)
        (SeparableClosure (v.adicCompletion K)) := by
    rw [τ'.fieldRange_eq_unramifiedExtension]
    exact unramifiedExtension_le_maximalUnramifiedExtension _ _ _
  have hg' : g ∈ τ'.fieldRange.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone hrange
      ((separableClosureInertiaSubgroup_eq_fixingSubgroup _).le hg)
  have hle := E.fixingSubgroup_le_comap_absoluteGaloisGroupMap τ'.fieldRange τ
    (fun x hx => ⟨algebraMap E (w.adicCompletion E) ⟨x, hx⟩, (hτ ⟨x, hx⟩).symm⟩)
  exact hle hg'

/-- **Completely split places kill the full local Galois group**: if `E/K` is finite Galois and
`v` splits completely in `E`, then along any embedding `τ : Kˢ →ₐ[K] K_vˢ`, every element of
`G_{K_v}` maps into `E.fixingSubgroup`. -/
theorem absoluteGaloisGroupMap_mem_fixingSubgroup_of_splits
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [NumberField E]
    [IsGalois K E] (v : HeightOneSpectrum (𝓞 K))
    (hsplit : (v.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (g : AbsoluteGaloisGroup (v.adicCompletion K)) :
    absoluteGaloisGroupMap τ g ∈ E.fixingSubgroup := by
  obtain ⟨w, hw, τ', hτ⟩ := exists_algHom_adicCompletion_eq E v
    (τ.comp (IsScalarTower.toAlgHom K E (SeparableClosure K)))
  have : w.asIdeal.LiesOver v.asIdeal := hw
  have hstab : MulAction.stabilizer Gal(E/K) w.asIdeal = ⊥ :=
    (NumberField.ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot K E v.asIdeal w.asIdeal).mp
      hsplit
  have hfin1 : Module.finrank (v.adicCompletion K) (w.adicCompletion E) = 1 := by
    rw [← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w, hstab,
      Subgroup.card_bot]
  have hrange_fin : Module.finrank (v.adicCompletion K) τ'.fieldRange = 1 := by
    rw [← τ'.equivFieldRange.toLinearEquiv.finrank_eq, hfin1]
  have hbot : τ'.fieldRange = ⊥ := IntermediateField.finrank_eq_one_iff.mp hrange_fin
  have hg' : g ∈ τ'.fieldRange.fixingSubgroup := by
    rw [hbot, IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top g
  have hle := E.fixingSubgroup_le_comap_absoluteGaloisGroupMap τ'.fieldRange τ
    (fun x hx => ⟨algebraMap E (w.adicCompletion E) ⟨x, hx⟩, (hτ ⟨x, hx⟩).symm⟩)
  exact hle hg'

/-- **Lifting global inertia to local inertia in `G_{K_v}`**: for a finite Galois subextension
`E` of `Kˢ/K`, an embedding `τ : Kˢ →ₐ[K] K_vˢ`, and `σ ∈ Gal(E/K)` lying in every
inertia group `I_w` above `v` (automatic for any `σ ∈ I_{w₀}` when `E/K` is abelian), there exists
`g ∈ separableClosureInertiaSubgroup (v.adicCompletion K)` whose restriction to `E` is `σ`. -/
theorem exists_mem_inertia_restrictNormal_eq_of_forall
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [NumberField E]
    [IsGalois K E] (v : HeightOneSpectrum (𝓞 K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {σ : Gal(E/K)}
    (hσ : ∀ (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal],
      σ ∈ w.asIdeal.inertia Gal(E/K)) :
    ∃ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
      AlgEquiv.restrictNormalHom E (absoluteGaloisGroupMap τ g) = σ := by
  obtain ⟨w, hw, τ', hτ⟩ := exists_algHom_adicCompletion_eq E v (τ.comp E.val)
  have : w.asIdeal.LiesOver v.asIdeal := hw
  let kv := v.adicCompletion K
  let Ew := w.adicCompletion E
  have hσ0 : σ ∈ w.asIdeal.ramificationGroup Gal(E/K) 0 := by
    rw [Ideal.ramificationGroup_zero]
    exact hσ w
  have hσ_stab : σ ∈ MulAction.stabilizer Gal(E/K) w.asIdeal :=
    w.asIdeal.ramificationGroup_le_stabilizer 0 hσ0
  have hloc : HeightOneSpectrum.decompositionHom v w ⟨σ, hσ_stab⟩ ∈
      lowerRamificationGroup kv Ew 0 :=
    (HeightOneSpectrum.mem_ramificationGroup_iff_decompositionHom_mem v 0 ⟨σ, hσ_stab⟩).1 hσ0
  let iSep : SeparableClosure kv →ₐ[kv] AlgebraicClosure kv :=
    (separableClosure kv (AlgebraicClosure kv)).val
  let τ'' : Ew →ₐ[kv] AlgebraicClosure kv := iSep.comp τ'
  let F : IntermediateField kv (AlgebraicClosure kv) := τ''.fieldRange
  let e : Ew ≃ₐ[kv] F := τ''.equivFieldRange
  have : IsGalois kv Ew := HeightOneSpectrum.isGalois_adicCompletion v w
  have : Module.Finite kv F := Module.Finite.equiv e.toLinearEquiv
  have : IsGalois kv F := IsGalois.of_algEquiv e
  let _ := finiteIntermediateFieldValuativeRel kv (AlgebraicClosure kv) F
  let _ := finiteIntermediateFieldTopology kv (AlgebraicClosure kv) F
  have := finiteIntermediateField_isNonarchimedeanLocalField kv (AlgebraicClosure kv) F
  have := finiteIntermediateField_valuativeExtension kv (AlgebraicClosure kv) F
  let σF : F ≃ₐ[kv] F := e.autCongr (HeightOneSpectrum.decompositionHom v w ⟨σ, hσ_stab⟩)
  have hσF_lower : σF ∈ lowerRamificationGroup kv F 0 := by
    rw [← map_autCongr_lowerRamificationGroup e 0]
    exact ⟨HeightOneSpectrum.decompositionHom v w ⟨σ, hσ_stab⟩, hloc, rfl⟩
  have hσF_upper : σF ∈ upperRamificationGroup kv F ⟨0, by norm_num⟩ := by
    have h0 : ((⟨0, by norm_num⟩ : RamificationIndexDomain) : ℝ) = ((0 : ℤ) : ℝ) := by
      norm_num
    rw [upperRamificationGroup_of_coe_le_zero kv F le_rfl, h0, lowerRamificationGroupReal_intCast]
    exact hσF_lower
  obtain ⟨gAlg, hgAlg, hresF⟩ :=
    exists_mem_localAbsoluteUpperRamificationGroup_restrictNormal_eq F hσF_upper
  rw [localAbsoluteUpperRamificationGroup_zero] at hgAlg
  let g : AbsoluteGaloisGroup kv := absoluteGaloisGroupRestrictEquiv kv gAlg
  refine ⟨g, (absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff).2 hgAlg,
    AlgEquiv.ext fun x => ?_⟩
  apply E.val.injective
  apply τ.injective
  apply iSep.injective
  let gAlg' : Gal(AlgebraicClosure kv/kv) := gAlg
  have hτ' : ∀ y : E, τ' (algebraMap E Ew y) = τ (E.val y) := fun y => (hτ y).symm
  have hLHS : iSep (τ (E.val (AlgEquiv.restrictNormalHom E (absoluteGaloisGroupMap τ g) x))) =
      gAlg' (τ'' (algebraMap E Ew x)) := by
    change iSep (τ (algebraMap E (SeparableClosure K)
      (AlgEquiv.restrictNormal (absoluteGaloisGroupMap τ g) E x))) = _
    rw [AlgEquiv.restrictNormal_commutes (absoluteGaloisGroupMap τ g) E x,
      absoluteGaloisGroupMap_commutes]
    change iSep (g (τ (E.val x))) = _
    rw [← hτ' x]
    change iSep (absoluteGaloisGroupRestrictEquiv kv gAlg (τ' (algebraMap E Ew x))) = _
    exact coe_absoluteGaloisGroupRestrictEquiv_apply kv gAlg (τ' (algebraMap E Ew x))
  have hRHS : gAlg' (τ'' (algebraMap E Ew x)) = iSep (τ (E.val (σ x))) := by
    have hmem : τ'' (algebraMap E Ew x) ∈ F := ⟨algebraMap E Ew x, rfl⟩
    have h1 := AlgEquiv.restrictNormal_commutes gAlg' F ⟨τ'' (algebraMap E Ew x), hmem⟩
    rw [hresF] at h1
    have h2 : (σF ⟨τ'' (algebraMap E Ew x), hmem⟩ : AlgebraicClosure kv) =
        τ'' (HeightOneSpectrum.decompositionHom v w ⟨σ, hσ_stab⟩ (algebraMap E Ew x)) := by
      have hsymm : e.symm ⟨τ'' (algebraMap E Ew x), hmem⟩ = algebraMap E Ew x :=
        e.symm_apply_apply (algebraMap E Ew x)
      change (e ((HeightOneSpectrum.decompositionHom v w ⟨σ, hσ_stab⟩)
        (e.symm ⟨τ'' (algebraMap E Ew x), hmem⟩)) : AlgebraicClosure kv) = _
      rw [hsymm]
      rfl
    change gAlg' (algebraMap F (AlgebraicClosure kv) ⟨τ'' (algebraMap E Ew x), hmem⟩) = _
    rw [← h1]
    change (σF ⟨τ'' (algebraMap E Ew x), hmem⟩ : AlgebraicClosure kv) = _
    rw [h2, HeightOneSpectrum.decompositionHom_algebraMap (v := v) ⟨σ, hσ_stab⟩ x]
    exact congrArg iSep (hτ' (σ x))
  exact hLHS.trans hRHS

end LocalGlobalBridges

/-! ### B1: Ring class field tower of a quadratic field -/

section RingClassTower

variable (K : Type) [Field K] [NumberField K]

/-- **The ring class field of conductor `f`** of a number field `K`: `K[f] = ringClassField O_f`,
where `O_f = ℤ + f 𝓞 K`. -/
noncomputable abbrev ringClassFieldOf (f : ℕ) [NeZero f] :
    IntermediateField K (SeparableClosure K) :=
  ringClassField (intAddMulOrder K f)

/-- At conductor `1`, `K[1]` is the Hilbert class field of `K`. -/
theorem ringClassFieldOf_one : ringClassFieldOf K 1 = hilbertClassField K := by
  refine ringClassField_maximal ?_
  rw [conductor_eq_top_iff]
  refine NumberFieldOrder.toRingOfIntegers_injective (Subalgebra.ext fun x => ?_)
  rw [mem_toRingOfIntegers_intAddMulOrder, mem_toRingOfIntegers,
    maximalNumberFieldOrder_toSubalgebra]
  exact ⟨fun _ => x.property, fun _ => ⟨0, x, by simp⟩⟩

variable {K}

/-- **Monotonicity of the ring class tower**: if `f ∣ g`, then `K[f] ≤ K[g]`. -/
theorem ringClassFieldOf_le (hK : Module.finrank ℚ K = 2) {f g : ℕ} [NeZero f] [NeZero g]
    (hfg : f ∣ g) : ringClassFieldOf K f ≤ ringClassFieldOf K g :=
  ringClassField_le_ringClassField
    ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).2 hfg)

/-- **Unramifiedness outside `f`**: every prime of `K[f]` above a finite place `v` not dividing
`f 𝓞 K` is unramified over `K`. -/
theorem isUnramifiedAt_ringClassFieldOf (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f]
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ Ideal.span {(f : 𝓞 K)})
    (Q : Ideal (𝓞 (ringClassFieldOf K f))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q :=
  isUnramifiedAt_ringClassField (intAddMulOrder K f)
    (by rwa [conductor_intAddMulOrder hK f]) Q

/-- **Local inertia fixes `K[f]` outside `f`**: for any place `v` of `K` not dividing `f 𝓞 K`
and any embedding `τ : Kˢ →ₐ[K] K_vˢ`, local inertia `I_{K_v}` maps into
`K[f].fixingSubgroup`. -/
theorem inertia_le_fixingSubgroup_ringClassFieldOf (hK : Module.finrank ℚ K = 2) (f : ℕ)
    [NeZero f] {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ Ideal.span {(f : 𝓞 K)})
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {g : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hg : g ∈ separableClosureInertiaSubgroup (v.adicCompletion K)) :
    absoluteGaloisGroupMap τ g ∈ (ringClassFieldOf K f).fixingSubgroup :=
  absoluteGaloisGroupMap_mem_fixingSubgroup_of_isUnramifiedAt (ringClassFieldOf K f) v
    (fun Q hQp hQl => @isUnramifiedAt_ringClassFieldOf K _ _ hK f _ v hv Q hQp hQl) τ hg

/-- Helper: if `ℓ` is prime, `v.asIdeal = Ideal.span {ℓ}`, and `¬ ℓ ∣ f`, then `v` does not
divide `f 𝓞 K`. -/
private theorem not_dvd_span_natCast_of_inert {f ℓ : ℕ} [NeZero f]
    (hndvd : ¬ ℓ ∣ f) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal = Ideal.span {(ℓ : 𝓞 K)}) :
    ¬ v.asIdeal ∣ Ideal.span {(f : 𝓞 K)} := by
  rw [hv, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
  intro hdvd
  exact hndvd (RingOfIntegers.natCast_dvd_natCast.mp hdvd)

/-- Helper: an inert prime `v = (ℓ)` with `ℓ ∤ f` lies in `integralIdealsPrimeTo` of the
conductor modulus of `O_f`. -/
private theorem mem_integralIdealsPrimeTo_of_inert (hK : Module.finrank ℚ K = 2) {f ℓ : ℕ}
    [NeZero f] (hndvd : ¬ ℓ ∣ f) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal = Ideal.span {(ℓ : 𝓞 K)}) :
    v.asIdeal ∈ integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := by
  rw [NumberFieldArithmetic.mem_integralIdealsAway_iff]
  refine ⟨v.ne_bot, fun q hq hdvd => ?_⟩
  rw [Modulus.mem_support_iff, conductorModulus_finitePart, conductor_intAddMulOrder hK f] at hq
  have hqv : q.asIdeal = v.asIdeal :=
    (v.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
  rw [hqv] at hq
  exact not_dvd_span_natCast_of_inert hndvd hv hq

/-- **Inert primes `ℓ ∤ f` split completely in `K[f]`**: since `v = (ℓ)` is generated by the
rational integer `ℓ ∈ O_f`, it has `[K[f] : K]` primes above it in `K[f]`. -/
theorem ncard_primesOver_ringClassFieldOf_of_inert (hK : Module.finrank ℚ K = 2) (f : ℕ)
    [NeZero f] {ℓ : ℕ} (hndvd : ¬ ℓ ∣ f)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(ℓ : 𝓞 K)}) :
    (v.asIdeal.primesOver (𝓞 (ringClassFieldOf K f))).ncard =
      Module.finrank K (ringClassFieldOf K f) := by
  let J : integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
    ⟨v.asIdeal, mem_integralIdealsPrimeTo_of_inert hK hndvd hv⟩
  have : (J : Ideal (𝓞 K)).IsMaximal := v.isMaximal
  exact (ncard_primesOver_ringClassField_eq_finrank_iff (intAddMulOrder K f) J).2
    ⟨(ℓ : 𝓞 K), (mem_toRingOfIntegers_intAddMulOrder).2 ⟨(ℓ : ℤ), 0, by simp⟩, hv⟩

/-- **Inert primes `ℓ ∤ f` map the full local Galois group into `K[f].fixingSubgroup`**:
feeds `hsplit` in B6 and B7. -/
theorem localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] {ℓ : ℕ} (hndvd : ¬ ℓ ∣ f)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (g : AbsoluteGaloisGroup (v.adicCompletion K)) :
    absoluteGaloisGroupMap τ g ∈ (ringClassFieldOf K f).fixingSubgroup :=
  absoluteGaloisGroupMap_mem_fixingSubgroup_of_splits (ringClassFieldOf K f) v
    (ncard_primesOver_ringClassFieldOf_of_inert hK f hndvd hv) τ g

/-! #### Step degree `[K[fℓ] : K[f]] = ℓ + 1` -/

/-- **General step-degree identity for an inert prime `ℓ ∤ f`**:
`[K[fℓ] : K] · [(𝓞 K)ˣ : O_{fℓ}ˣ] = [K[f] : K] · [(𝓞 K)ˣ : O_fˣ] · (ℓ + 1)`. -/
theorem finrank_ringClassFieldOf_mul_unitIndex (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hndvd : ¬ ℓ ∣ f)
    (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime) :
    Module.finrank K (ringClassFieldOf K (f * ℓ)) *
        (Units.map ((intAddMulOrder K (f * ℓ)).toRingOfIntegers.val :
          (intAddMulOrder K (f * ℓ)).toRingOfIntegers →* 𝓞 K)).range.index =
      Module.finrank K (ringClassFieldOf K f) *
        (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
          (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index * (ℓ + 1) := by
  have hℓ : ℓ.Prime := Fact.out
  have hχ : fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) ℓ =
      -1 := (fundamentalDiscriminantChar_discr_eq_neg_one_iff_isPrime hK ℓ).2 hinert
  have h1 := card_pic_intAddMulOrder_mul_index_eq hK f
  have h2 := card_pic_intAddMulOrder_mul_index_eq hK (f * ℓ)
  have hpf : (f * ℓ).primeFactors = insert ℓ f.primeFactors := by
    rw [Nat.primeFactors_mul (NeZero.ne f) hℓ.ne_zero, hℓ.primeFactors, Finset.union_comm,
      Finset.singleton_union]
  have hnotmem : ℓ ∉ f.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact fun h => hndvd h.2.1
  have hfac_self : (f * ℓ).factorization ℓ = 1 := by
    rw [Nat.factorization_mul (NeZero.ne f) hℓ.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, hℓ.factorization_self, zero_add]
  have hfac_other : ∀ p ∈ f.primeFactors, (f * ℓ).factorization p = f.factorization p := by
    intro p hp
    have hne : p ≠ ℓ := fun h => hnotmem (h ▸ hp)
    have hnd : ¬ p ∣ ℓ := fun hdvd =>
      hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hℓ).mp hdvd)
    rw [Nat.factorization_mul (NeZero.ne f) hℓ.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  rw [hpf, Finset.prod_insert hnotmem, hfac_self, Nat.sub_self, pow_zero, one_mul, hχ] at h2
  have hprod_eq :
      ∏ p ∈ f.primeFactors, (p : ℤ) ^ ((f * ℓ).factorization p - 1) *
        ((p : ℤ) - fundamentalDiscriminantChar (NumberField.discr K)
          (isFundamentalDiscr_discr hK) p) =
      ∏ p ∈ f.primeFactors, (p : ℤ) ^ (f.factorization p - 1) *
        ((p : ℤ) - fundamentalDiscriminantChar (NumberField.discr K)
          (isFundamentalDiscr_discr hK) p) :=
    Finset.prod_congr rfl fun p hp => by rw [hfac_other p hp]
  rw [hprod_eq] at h2
  have hfin1 : Module.finrank K (ringClassFieldOf K f) = Nat.card (Pic (intAddMulOrder K f)) :=
    finrank_ringClassField (intAddMulOrder K f)
  have hfin2 : Module.finrank K (ringClassFieldOf K (f * ℓ)) =
      Nat.card (Pic (intAddMulOrder K (f * ℓ))) :=
    finrank_ringClassField (intAddMulOrder K (f * ℓ))
  have hZ : ((Module.finrank K (ringClassFieldOf K (f * ℓ)) *
      (Units.map ((intAddMulOrder K (f * ℓ)).toRingOfIntegers.val :
        (intAddMulOrder K (f * ℓ)).toRingOfIntegers →* 𝓞 K)).range.index : ℕ) : ℤ) =
      ((Module.finrank K (ringClassFieldOf K f) *
      (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index *
          (ℓ + 1) : ℕ) : ℤ) := by
    rw [hfin1, hfin2]
    push_cast
    rw [h2, ← mul_assoc, mul_comm _ ((ℓ : ℤ) - -1), mul_assoc, ← h1]
    ring
  exact_mod_cast hZ

/-- **Step degree `[K[fℓ] : K] = [K[f] : K] · (ℓ + 1)`** in an imaginary quadratic field when
either `f ≠ 1` or `disc K ∉ {-3, -4}` (so the unit index does not change). -/
theorem finrank_ringClassFieldOf_mul [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hndvd : ¬ ℓ ∣ f)
    (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)) :
    Module.finrank K (ringClassFieldOf K (f * ℓ)) =
      Module.finrank K (ringClassFieldOf K f) * (ℓ + 1) := by
  have h := finrank_ringClassFieldOf_mul_unitIndex hK f hndvd hinert
  have hfℓ1 : f * ℓ ≠ 1 := by
    intro heq
    exact (Fact.out : ℓ.Prime).ne_one (Nat.eq_one_of_mul_eq_one_left heq)
  rw [index_range_unitsMap_intAddMulOrder hK, index_range_unitsMap_intAddMulOrder hK,
    ite_eq_right_iff.2 (fun hc => absurd hc hfℓ1)] at h
  rcases hunit with hf1 | ⟨hd4, hd3⟩
  · rw [ite_eq_right_iff.2 (fun hc => absurd hc hf1)] at h
    have hpos : 0 < (if NumberField.discr K = -4 then 2
        else if NumberField.discr K = -3 then 3 else 1) := by split_ifs <;> norm_num
    rw [mul_right_comm] at h
    exact Nat.eq_of_mul_eq_mul_right hpos h
  · rw [ite_eq_right_iff.2 (fun hc => absurd hc hd4),
      ite_eq_right_iff.2 (fun hc => absurd hc hd3)] at h
    split_ifs at h <;> simpa using h

/-- Helper avoiding subtype-`SMul` loops when applying `Module.finrank_mul_finrank` to an
intermediate field `E` of an intermediate field `L` of `SeparableClosure K`. -/
private theorem finrank_mul_finrank_intermediateField {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (E : IntermediateField F L) :
    Module.finrank F E * Module.finrank E L = Module.finrank F L := by
  have : IsScalarTower F E L := E.isScalarTower_mid'
  exact Module.finrank_mul_finrank F E L

/-- **Relative degree `[K[fℓ] : K[f]] = ℓ + 1`** (read on the intermediate field `K[f]` inside
`K[fℓ]`). -/
theorem finrank_ringClassFieldOf_mul_over [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hndvd : ¬ ℓ ∣ f)
    (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)) :
    Module.finrank ((ringClassFieldOf K f).comap (ringClassFieldOf K (f * ℓ)).val)
      (ringClassFieldOf K (f * ℓ)) = ℓ + 1 := by
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K (f * ℓ) :=
    ringClassFieldOf_le hK (dvd_mul_right f ℓ)
  let L := ringClassFieldOf K (f * ℓ)
  let L₀ : IntermediateField K L := (ringClassFieldOf K f).comap L.val
  have heq : Module.finrank K L₀ = Module.finrank K (ringClassFieldOf K f) := by
    let e : ringClassFieldOf K f ≃ₐ[K] L₀ :=
      { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact e.symm.toLinearEquiv.finrank_eq
  have hmul := finrank_mul_finrank_intermediateField L₀
  rw [heq, finrank_ringClassFieldOf_mul hK f hndvd hinert hunit] at hmul
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul

/-! #### Total ramification, inertia surjection, and cyclicity of `Gal(K[fℓ]/K[f])` -/

/-- Helper: if `span {a + f * y}` is prime to `f`, and `a' = a` or `a' = a + f` with `ℓ ∤ a'`,
then `span {a'}` is prime to `f * ℓ`. -/
private theorem span_int_mem_integralIdealsPrimeTo_mul (hK : Module.finrank ℚ K = 2)
    {f ℓ : ℕ} [NeZero f] [NeZero ℓ] (hℓ : ℓ.Prime) {a : ℤ} {y : 𝓞 K}
    (ha_prime : Ideal.span {(a : 𝓞 K) + (f : 𝓞 K) * y} ∈
      integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus)
    {a' : ℤ}
    (hsub : (a' : 𝓞 K) - ((a : 𝓞 K) + (f : 𝓞 K) * y) ∈ Ideal.span {(f : 𝓞 K)})
    (hℓa' : ¬ (ℓ : ℤ) ∣ a') :
    Ideal.span {(a' : 𝓞 K)} ∈
      integralIdealsPrimeTo (intAddMulOrder K (f * ℓ)).conductorModulus := by
  have ha'0 : a' ≠ 0 := fun h => hℓa' (h ▸ dvd_zero _)
  have ha'ne : (a' : 𝓞 K) ≠ 0 := by exact_mod_cast ha'0
  rw [NumberFieldArithmetic.mem_integralIdealsAway_iff] at ha_prime ⊢
  refine ⟨by simpa using ha'ne, fun q hq hdvd => ?_⟩
  rw [Modulus.mem_support_iff, conductorModulus_finitePart,
    conductor_intAddMulOrder hK (f * ℓ), Nat.cast_mul,
    ← Ideal.span_singleton_mul_span_singleton]
    at hq
  rcases q.prime.dvd_or_dvd hq with hqf | hqℓ
  · refine ha_prime.2 q ?_ ?_
    · rwa [Modulus.mem_support_iff, conductorModulus_finitePart, conductor_intAddMulOrder hK f]
    · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd hqf ⊢
      have hsubq : (a' : 𝓞 K) - ((a : 𝓞 K) + (f : 𝓞 K) * y) ∈ q.asIdeal :=
        (Ideal.span_singleton_le_iff_mem q.asIdeal |>.mpr hqf) hsub
      have := q.asIdeal.sub_mem hdvd hsubq
      simpa using this
  · have hqa' : (a' : 𝓞 K) ∈ q.asIdeal :=
      Ideal.span_singleton_le_iff_mem q.asIdeal |>.mp (Ideal.dvd_iff_le.mp hdvd)
    have hqℓ' : (ℓ : 𝓞 K) ∈ q.asIdeal :=
      Ideal.span_singleton_le_iff_mem q.asIdeal |>.mp (Ideal.dvd_iff_le.mp hqℓ)
    have hcop : IsCoprime (ℓ : ℤ) a' :=
      (Nat.prime_iff_prime_int.mp hℓ).coprime_iff_not_dvd.mpr hℓa'
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (1 : 𝓞 K) ∈ q.asIdeal := by
      have hcast : (u : 𝓞 K) * (ℓ : 𝓞 K) + (v : 𝓞 K) * (a' : 𝓞 K) = 1 := by
        exact_mod_cast huv
      rw [← hcast]
      exact q.asIdeal.add_mem (q.asIdeal.mul_mem_left _ hqℓ') (q.asIdeal.mul_mem_left _ hqa')
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Helper: if `M/K` is a finite abelian extension contained in `K[fℓ]` for which `O_f` is
admissible, then `N_{K[f]/K}(C_{K[f]}) ≤ N_{M/K}(C_M)`. -/
private theorem range_ideleClassNormMap_ringClassFieldOf_le (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f)
    (M : Type) [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    (hM_adm : IsAdmissibleModulus K M (intAddMulOrder K f).conductorModulus)
    (hL_norm : (ideleClassNormMap K (ringClassFieldOf K (f * ℓ)) :
          IdeleClassGroup (𝓞 (ringClassFieldOf K (f * ℓ))) (ringClassFieldOf K (f * ℓ)) →*
            IdeleClassGroup (𝓞 K) K).range ≤
        (ideleClassNormMap K M :
          IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range) :
    (ideleClassNormMap K (ringClassFieldOf K f) :
          IdeleClassGroup (𝓞 (ringClassFieldOf K f)) (ringClassFieldOf K f) →*
            IdeleClassGroup (𝓞 K) K).range ≤
        (ideleClassNormMap K M :
          IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range := by
  have hray : raySubgroup (intAddMulOrder K f).conductorModulus ≤
      (ideleClassNormMap K M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range :=
    isAdmissibleModulus_iff.1 hM_adm
  intro c hc
  have hc' : c ∈ (ringClassIdeleQuotient (intAddMulOrder K f)).ker :=
    (range_ideleClassNormMap_ringClassField (intAddMulOrder K f)).le hc
  obtain ⟨J, hJc, a, y, hJ⟩ :=
    (mem_ker_ringClassIdeleQuotient_iff_of_finrank_eq_two (intAddMulOrder K f) hK).mp hc'
  have hidx : (intAddMulOrder K f).index = f := by
    rw [index_intAddMulOrder, hK, pow_one]
  rw [hidx] at hJ
  let a' : ℤ := if (ℓ : ℤ) ∣ a then a + f else a
  have hℓa' : ¬ (ℓ : ℤ) ∣ a' := by
    dsimp only [a']
    split_ifs with hda
    · intro h
      have hℓf : (ℓ : ℤ) ∣ (f : ℤ) := by
        have := dvd_sub h hda
        simpa using this
      exact hndvd (Int.natCast_dvd_natCast.mp hℓf)
    · exact hda
  have hsub : (a' : 𝓞 K) - ((a : 𝓞 K) + (f : 𝓞 K) * y) ∈ Ideal.span {(f : 𝓞 K)} := by
    rw [Ideal.mem_span_singleton]
    dsimp only [a']
    split_ifs
    · refine ⟨1 - y, ?_⟩
      push_cast
      ring
    · refine ⟨-y, ?_⟩
      ring
  have hJa_f : Ideal.span {(a : 𝓞 K) + (f : 𝓞 K) * y} ∈
      integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := hJ ▸ J.property
  have hJa'_fℓ : Ideal.span {(a' : 𝓞 K)} ∈
      integralIdealsPrimeTo (intAddMulOrder K (f * ℓ)).conductorModulus :=
    span_int_mem_integralIdealsPrimeTo_mul hK hℓ hJa_f hsub hℓa'
  let Ja' : integralIdealsPrimeTo (intAddMulOrder K (f * ℓ)).conductorModulus :=
    ⟨Ideal.span {(a' : 𝓞 K)}, hJa'_fℓ⟩
  obtain ⟨ca, hca⟩ := rayClassQuotient_surjective (intAddMulOrder K (f * ℓ)).conductorModulus
    (idealClass _ Ja')
  have hca_ker : ca ∈ (ringClassIdeleQuotient (intAddMulOrder K (f * ℓ))).ker :=
    (mem_ker_ringClassIdeleQuotient_iff (intAddMulOrder K (f * ℓ))).mpr
      ⟨Ja', hca.symm, (a' : 𝓞 K),
        mem_toRingOfIntegers_intAddMulOrder.mpr ⟨a', 0, by simp⟩, rfl⟩
  have hca_L : ca ∈ (ideleClassNormMap K (ringClassFieldOf K (f * ℓ)) :
      IdeleClassGroup (𝓞 (ringClassFieldOf K (f * ℓ))) (ringClassFieldOf K (f * ℓ)) →*
        IdeleClassGroup (𝓞 K) K).range :=
    (range_ideleClassNormMap_ringClassField (intAddMulOrder K (f * ℓ))).ge hca_ker
  have hdvd_mod : (intAddMulOrder K f).conductorModulus ∣
      (intAddMulOrder K (f * ℓ)).conductorModulus :=
    conductorModulus_dvd_conductorModulus
      ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).2 (dvd_mul_right f ℓ))
  have hca_ray : rayClassQuotient (intAddMulOrder K f).conductorModulus ca =
      rayClassQuotient (intAddMulOrder K f).conductorModulus c := by
    rw [← classMap_rayClassQuotient hdvd_mod, hca, classMap_idealClass, ← hJc]
    have hJa'_f : Ideal.span {(a' : 𝓞 K)} ∈
        integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
      (integralIdealsPrimeToInclusion hdvd_mod Ja').property
    have h1 : idealClass (intAddMulOrder K f).conductorModulus
        (integralIdealsPrimeToInclusion hdvd_mod Ja') =
        idealClass (intAddMulOrder K f).conductorModulus ⟨Ideal.span {(a' : 𝓞 K)}, hJa'_f⟩ :=
      congrArg _ (Subtype.ext (coe_integralIdealsPrimeToInclusion hdvd_mod Ja'))
    have h2 : idealClass (intAddMulOrder K f).conductorModulus J =
        idealClass (intAddMulOrder K f).conductorModulus
          ⟨Ideal.span {(a : 𝓞 K) + (f : 𝓞 K) * y}, hJa_f⟩ :=
      congrArg _ (Subtype.ext hJ)
    rw [h1, h2]
    exact idealClass_span_eq_of_sub_mem hJa_f hJa'_f
      (by rwa [conductorModulus_finitePart, conductor_intAddMulOrder hK f])
      (fun w hw => by simp [conductorModulus_infinitePart] at hw)
  have hratio : c * ca⁻¹ ∈ raySubgroup (intAddMulOrder K f).conductorModulus := by
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker, map_mul, map_inv, hca_ray, mul_inv_cancel]
  have hmul := (ideleClassNormMap K M :
    IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range.mul_mem
      (hray hratio) (hL_norm hca_L)
  simpa [mul_assoc] using hmul

/-- Helper (Step 4): if `L/K` is finite Galois, `M, L₀' : IntermediateField K L` with `M/K`
normal, and `M` embeds into `L₀'` over `K`, then `M ≤ L₀'`. -/
private theorem intermediateField_le_of_algHom {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] {M L₀' : IntermediateField F L} [Normal F M]
    (ψ : M →ₐ[F] L₀') : M ≤ L₀' := by
  let ψL : M →ₐ[F] L := L₀'.val.comp ψ
  let γ : L ≃ₐ[F] L :=
    AlgEquiv.ofBijective (ψL.liftNormal L)
      (Normal.toIsAlgebraic.algHom_bijective₂ (ψL.liftNormal L) (AlgHom.id F L)).1
  intro x hx
  have hγM : γ⁻¹ x ∈ M := by
    have h1 : (γ⁻¹ : L ≃ₐ[F] L) x = (AlgEquiv.restrictNormal γ⁻¹ M ⟨x, hx⟩ : L) :=
      (AlgEquiv.restrictNormal_commutes γ⁻¹ M ⟨x, hx⟩).symm
    rw [h1]
    exact (AlgEquiv.restrictNormal γ⁻¹ M ⟨x, hx⟩).2
  have h3 : γ (γ⁻¹ x) = ψL ⟨γ⁻¹ x, hγM⟩ := by
    change (ψL.liftNormal L) (algebraMap M L ⟨γ⁻¹ x, hγM⟩) = _
    simpa using AlgHom.liftNormal_commutes ψL L ⟨γ⁻¹ x, hγM⟩
  have h4 : γ (γ⁻¹ x) = x := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [← h4, h3]
  exact (ψ ⟨γ⁻¹ x, hγM⟩).2

/-- Helper (`≤` direction): `I_w ≤ Gal(K[fℓ]/K[f])`, since `v = (ℓ)` is unramified
in `K[f]`. -/
private theorem inertia_ringClassFieldOf_mul_le (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f]
    {ℓ : ℕ} [NeZero ℓ] (hndvd : ¬ ℓ ∣ f)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    (w : HeightOneSpectrum (𝓞 (ringClassFieldOf K (f * ℓ))))
    [hw : w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.inertia Gal(ringClassFieldOf K (f * ℓ)/K) ≤
      ((ringClassFieldOf K f).comap (ringClassFieldOf K (f * ℓ)).val).fixingSubgroup := by
  let L := ringClassFieldOf K (f * ℓ)
  let L₀ := ringClassFieldOf K f
  let L₀' : IntermediateField K L := L₀.comap L.val
  have hle : L₀ ≤ L := ringClassFieldOf_le hK (dvd_mul_right f ℓ)
  let eL₀ : L₀ ≃ₐ[K] L₀' :=
    { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hfix : IntermediateField.fixedField L₀'.fixingSubgroup = L₀' :=
    IsGalois.fixedField_fixingSubgroup L₀'
  rw [← Ideal.ramificationIdx_under_fixedField_eq_one_iff (K := K) w.asIdeal L₀'.fixingSubgroup]
  let Q := w.asIdeal.under (𝓞 ↥(IntermediateField.fixedField L₀'.fixingSubgroup))
  let fIso : L₀ ≃ₐ[K] ↥(IntermediateField.fixedField L₀'.fixingSubgroup) :=
    eL₀.trans (IntermediateField.equivOfEq hfix.symm)
  let eR : 𝓞 L₀ ≃+* 𝓞 ↥(IntermediateField.fixedField L₀'.fixingSubgroup) :=
    RingOfIntegers.mapRingEquiv fIso.toRingEquiv
  let Q₀ : Ideal (𝓞 L₀) := Q.comap eR.toRingHom
  have : Q₀.IsPrime := Ideal.comap_isPrime eR.toRingHom Q
  have hQ_lies_v : Q.LiesOver v.asIdeal := ⟨by rw [Ideal.under_under, hw.over]⟩
  have heR_alg : ∀ x : 𝓞 K, eR (algebraMap (𝓞 K) (𝓞 L₀) x) =
      algebraMap (𝓞 K) (𝓞 ↥(IntermediateField.fixedField L₀'.fixingSubgroup)) x :=
    fun x => by
    apply RingOfIntegers.coe_injective
    change fIso (algebraMap K L₀ (x : K)) = algebraMap K _ (x : K)
    exact fIso.commutes (x : K)
  have : Q₀.LiesOver v.asIdeal := by
    refine ⟨?_⟩
    ext x
    rw [Ideal.under_def, Ideal.mem_comap]
    change x ∈ v.asIdeal ↔ eR (algebraMap (𝓞 K) (𝓞 L₀) x) ∈ Q
    rw [heR_alg x, hQ_lies_v.over, Ideal.under_def, Ideal.mem_comap]
  have : Algebra.IsUnramifiedAt (𝓞 K) Q₀ :=
    isUnramifiedAt_ringClassFieldOf hK f (not_dvd_span_natCast_of_inert hndvd hv) Q₀
  have hQ₀_ram : Q₀.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one Q₀ (𝓞 K)
  let eAlg : 𝓞 L₀ ≃ₐ[𝓞 K] 𝓞 ↥(IntermediateField.fixedField L₀'.fixingSubgroup) :=
    AlgEquiv.ofRingEquiv (f := eR) heR_alg
  have hmap : Q₀.map eAlg.toRingHom = Q := Ideal.map_comap_of_surjective _ eR.surjective Q
  change Q.ramificationIdx (𝓞 K) = 1
  rw [← hQ₀_ram, ← hmap]
  exact Ideal.ramificationIdx_map_algEquiv eAlg Q₀

/-- Helper (Steps 1–2): for `M = K[fℓ] ^ I_w`, `O_f.conductorModulus` is admissible for
`M/K`. -/
private theorem isAdmissibleModulus_fixedField_inertia (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] {ℓ : ℕ} [NeZero ℓ]
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    (w : HeightOneSpectrum (𝓞 (ringClassFieldOf K (f * ℓ))))
    [hw : w.asIdeal.LiesOver v.asIdeal] :
    IsAdmissibleModulus K
      (IntermediateField.fixedField (w.asIdeal.inertia Gal(ringClassFieldOf K (f * ℓ)/K)))
      (intAddMulOrder K f).conductorModulus := by
  let L := ringClassFieldOf K (f * ℓ)
  set H : Subgroup Gal(L/K) := w.asIdeal.inertia Gal(L/K)
  let M : IntermediateField K L := IntermediateField.fixedField H
  have : IsAbelianGalois K M := IsAbelianGalois.tower_bot K M L
  have hM_exp_v : (abelianConductor K M).exponent v = 0 := by
    let wM_ideal : Ideal (𝓞 M) := w.asIdeal.under (𝓞 M)
    have hwM_ne : wM_ideal ≠ ⊥ := by
      intro hbot
      have hvb : v.asIdeal = ⊥ := by
        have h1 := Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)
        have h2 : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) =
            (w.asIdeal.comap (algebraMap (𝓞 M) (𝓞 L))).comap
              (algebraMap (𝓞 K) (𝓞 M)) := by
          rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        rw [h1, Ideal.under_def, h2]
        change wM_ideal.comap _ = ⊥
        rw [hbot, Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
      exact v.ne_bot hvb
    let wM : HeightOneSpectrum (𝓞 M) := ⟨wM_ideal, w.isPrime.under (𝓞 M), hwM_ne⟩
    have : wM.asIdeal.LiesOver v.asIdeal := ⟨by rw [Ideal.under_under, hw.over]⟩
    have hwM_ram : wM.asIdeal.ramificationIdx (𝓞 K) = 1 :=
      (Ideal.ramificationIdx_under_fixedField_eq_one_iff (K := K) w.asIdeal H).2 le_rfl
    have : IsUnramified (v.adicCompletion K) (wM.adicCompletion M) := by
      rw [isUnramified_iff_ramificationIndex_eq_one,
        HeightOneSpectrum.ramificationIndex_adicCompletion v wM, hwM_ram]
    rw [exponent_abelianConductor v wM]
    exact conductorExponent_eq_zero_of_isUnramified (v.adicCompletion K) (wM.adicCompletion M)
  rw [isAdmissibleModulus_iff_abelianConductor_dvd]
  have hMdvd : abelianConductor K M ∣ (intAddMulOrder K (f * ℓ)).conductorModulus :=
    Modulus.dvd_trans (abelianConductor_dvd_abelianConductor (K := K) (L := M) L)
      (abelianConductor_ringClassField_dvd (intAddMulOrder K (f * ℓ)))
  rw [Modulus.dvd_iff] at hMdvd ⊢
  refine ⟨?_, fun r hr => by simpa [conductorModulus_infinitePart] using hMdvd.2 hr⟩
  have hfin_dvd : (abelianConductor K M).finitePart ∣ Ideal.span {(f : 𝓞 K)} * v.asIdeal := by
    have h1 := hMdvd.1
    rw [conductorModulus_finitePart, conductor_intAddMulOrder hK (f * ℓ), Nat.cast_mul,
      ← Ideal.span_singleton_mul_span_singleton, ← hv] at h1
    exact h1
  have hndvd_v : ¬ v.asIdeal ∣ (abelianConductor K M).finitePart := by
    rw [← Modulus.mem_support_iff, Modulus.mem_support_iff_exponent_ne_zero, hM_exp_v]
    exact not_not.mpr rfl
  have hcop : IsCoprime (abelianConductor K M).finitePart v.asIdeal := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have heq : v.asIdeal = (abelianConductor K M).finitePart ⊔ v.asIdeal :=
      v.isMaximal.eq_of_le hne le_sup_right
    exact hndvd_v (Ideal.dvd_iff_le.mpr (le_sup_left.trans heq.symm.le))
  rw [conductorModulus_finitePart, conductor_intAddMulOrder hK f]
  exact hcop.dvd_of_dvd_mul_right hfin_dvd

/-- **Total ramification of an inert prime `λ = (ℓ)` in `K[fℓ]/K[f]`**: for every prime `w` of
`K[fℓ]` above `v = (ℓ)` (`ℓ ∤ f`), the global inertia group `I_w ≤ Gal(K[fℓ]/K)` equals
`Gal(K[fℓ]/K[f]) = (K[f].comap K[fℓ].val).fixingSubgroup`. -/
theorem inertia_ringClassFieldOf_mul_eq (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f]
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    (w : HeightOneSpectrum (𝓞 (ringClassFieldOf K (f * ℓ))))
    [hw : w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal.inertia Gal(ringClassFieldOf K (f * ℓ)/K) =
      ((ringClassFieldOf K f).comap (ringClassFieldOf K (f * ℓ)).val).fixingSubgroup := by
  refine le_antisymm (inertia_ringClassFieldOf_mul_le hK f hndvd hv w) ?_
  let L := ringClassFieldOf K (f * ℓ)
  let L₀ := ringClassFieldOf K f
  let L₀' : IntermediateField K L := L₀.comap L.val
  have hle : L₀ ≤ L := ringClassFieldOf_le hK (dvd_mul_right f ℓ)
  let eL₀ : L₀ ≃ₐ[K] L₀' :=
    { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  set H : Subgroup Gal(L/K) := w.asIdeal.inertia Gal(L/K)
  let M : IntermediateField K L := IntermediateField.fixedField H
  have : IsAbelianGalois K M := IsAbelianGalois.tower_bot K M L
  have hM_adm : IsAdmissibleModulus K M (intAddMulOrder K f).conductorModulus :=
    isAdmissibleModulus_fixedField_inertia hK f hv w
  have hnorm_le := range_ideleClassNormMap_ringClassFieldOf_le hK f hℓ hndvd M hM_adm
    (range_ideleClassNormMap_le_of_algHom M.val)
  obtain ⟨φ⟩ := (range_ideleClassNormMap_le_iff_nonempty_algHom L₀ M).1 hnorm_le
  have hML₀ : M ≤ L₀' := intermediateField_le_of_algHom (eL₀.toAlgHom.comp φ)
  rw [← IntermediateField.fixingSubgroup_fixedField H]
  exact IntermediateField.fixingSubgroup_antitone hML₀

/-- **Surjectivity of local inertia onto `Gal(K[fℓ]/K[f])`**: for any inert prime `v = (ℓ)` with
`ℓ ∤ f`, any `τ : Kˢ →ₐ[K] K_vˢ`, and any `σ ∈ Gal(K[fℓ]/K)` fixing `K[f]`, there is
`g ∈ separableClosureInertiaSubgroup (v.adicCompletion K)` whose restriction to `K[fℓ]`
is `σ`. Feeds `hram` in B7 (`HeegnerSystem.locAt_not_mem_unramifiedAt`). -/
theorem inertia_surjective_ringClassFieldOf_mul (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f]
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ f)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(ℓ : 𝓞 K)})
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {σ : Gal(ringClassFieldOf K (f * ℓ)/K)}
    (hσ : σ ∈
      ((ringClassFieldOf K f).comap (ringClassFieldOf K (f * ℓ)).val).fixingSubgroup) :
    ∃ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
      AlgEquiv.restrictNormalHom (ringClassFieldOf K (f * ℓ))
        (absoluteGaloisGroupMap τ g) = σ :=
  exists_mem_inertia_restrictNormal_eq_of_forall (ringClassFieldOf K (f * ℓ)) v τ fun w _ => by
    rw [inertia_ringClassFieldOf_mul_eq hK f hℓ hndvd hv w]
    exact hσ

/-- **Cyclicity of `Gal(K[fℓ]/K[f])`**: for any inert prime `v = (ℓ)` with `ℓ ∤ f`, the
relative Galois group `Gal(K[fℓ]/K[f])` (seen as a subgroup of `Gal(K[fℓ]/K)`) is cyclic. Since
`e(w/v) = [K[fℓ] : K[f]] ∣ ℓ + 1` is prime to `ℓ`, ramification is tame, so `G₁ = 1` and
`Gal(K[fℓ]/K[f]) = G₀ ≃ G₀ / G₁` embeds in the residue field's multiplicative group. -/
theorem isCyclic_fixingSubgroup_ringClassFieldOf_mul (hK : Module.finrank ℚ K = 2)
    (f : ℕ) [NeZero f] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hndvd : ¬ ℓ ∣ f)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(ℓ : 𝓞 K)}) :
    IsCyclic ((ringClassFieldOf K f).comap (ringClassFieldOf K (f * ℓ)).val).fixingSubgroup := by
  have hℓ : ℓ.Prime := Fact.out
  let L := ringClassFieldOf K (f * ℓ)
  let L₀ := ringClassFieldOf K f
  let L₀' : IntermediateField K L := L₀.comap L.val
  have hle : L₀ ≤ L := ringClassFieldOf_le hK (dvd_mul_right f ℓ)
  obtain ⟨Q, hQ_max, hQ_lies⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (R := 𝓞 K) (S := 𝓞 L) v.asIdeal
    (fun x hx => by
      have h0 : x = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
        (by simpa [RingHom.mem_ker] using hx)
      rw [h0]
      exact v.asIdeal.zero_mem)
  have hQ_ne : Q ≠ ⊥ := by
    intro hbot
    have h1 : Q.under (𝓞 K) = v.asIdeal := hQ_lies
    rw [hbot, Ideal.under_def,
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))] at h1
    exact v.ne_bot h1.symm
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ_max.isPrime, hQ_ne⟩
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hQ_lies.symm⟩
  have hI_eq : w.asIdeal.inertia Gal(L/K) = L₀'.fixingSubgroup :=
    inertia_ringClassFieldOf_mul_eq hK f hℓ hndvd hv w
  -- Bound `e(w/v) = #I_w = [L : L₀]` as a divisor of `ℓ + 1`, hence prime to `ℓ`.
  have hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime := hv ▸ v.isPrime
  have hdeg := finrank_ringClassFieldOf_mul_unitIndex hK f hndvd hinert
  have hcard_I : Nat.card (w.asIdeal.inertia Gal(L/K)) = Module.finrank L₀' L := by
    rw [hI_eq, ← IsGalois.card_aut_eq_finrank L₀' L]
    exact Nat.card_congr (IntermediateField.fixingSubgroupEquiv L₀').toEquiv
  have hmul_fin : Module.finrank K L₀ * Module.finrank L₀' L = Module.finrank K L := by
    let eL₀ : L₀ ≃ₐ[K] L₀' :=
      { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    rw [eL₀.toLinearEquiv.finrank_eq]
    exact finrank_mul_finrank_intermediateField L₀'
  have hidx_dvd : (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index ∣
      (Units.map ((intAddMulOrder K (f * ℓ)).toRingOfIntegers.val :
        (intAddMulOrder K (f * ℓ)).toRingOfIntegers →* 𝓞 K)).range.index := by
    have hsub : (Units.map ((intAddMulOrder K (f * ℓ)).toRingOfIntegers.val :
          (intAddMulOrder K (f * ℓ)).toRingOfIntegers →* 𝓞 K)).range ≤
        (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
          (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range := by
      rintro u ⟨w, rfl⟩
      have hinc := toRingOfIntegers_le_toRingOfIntegers_iff.mpr
        ((intAddMulOrder_le_intAddMulOrder_iff (K := K) (by omega)).2 (dvd_mul_right f ℓ))
      refine ⟨Units.map (Subalgebra.inclusion hinc : _ →* _) w, Units.ext rfl⟩
    exact Subgroup.index_dvd_of_le hsub
  obtain ⟨k, hk⟩ := hidx_dvd
  have hfin_dvd : Module.finrank L₀' L ∣ ℓ + 1 := by
    refine ⟨k, ?_⟩
    rw [← hmul_fin, hk] at hdeg
    have hpos_idx : 0 < (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index := by
      have : Finite (𝓞 K ⧸ Ideal.span {(f : 𝓞 K)}) :=
        Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using NeZero.ne f)
      have hc := card_pic_intAddMulOrder_mul_index_mul_totient hK f
      by_contra h0
      rw [Nat.not_lt, Nat.le_zero] at h0
      rw [h0, mul_zero, zero_mul] at hc
      exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne' hc.symm
    have hpos : 0 < Module.finrank K L₀ *
        (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
          (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index :=
      Nat.mul_pos Module.finrank_pos hpos_idx
    have hdeg' : Module.finrank K L₀ *
        (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
          (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index *
          (Module.finrank L₀' L * k) =
        Module.finrank K L₀ *
        (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
          (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index * (ℓ + 1) := by
      linarith
    exact (Nat.eq_of_mul_eq_mul_left hpos hdeg').symm
  have hram_eq : w.asIdeal.ramificationIdx (𝓞 K) = Module.finrank L₀' L := by
    rw [← hcard_I, Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(L/K) w.asIdeal]
  have hndvd_ram : ¬ ℓ ∣ w.asIdeal.ramificationIdx (𝓞 K) := by
    rw [hram_eq]
    intro hdvd
    have h1 : ℓ ∣ ℓ + 1 := hdvd.trans hfin_dvd
    have h2 : ℓ ∣ 1 := (Nat.dvd_add_right (dvd_refl ℓ)).mp h1
    exact hℓ.not_dvd_one h2
  have hres_ne : ((w.asIdeal.ramificationIdx (𝓞 K) : ℕ) : 𝓞 K ⧸ v.asIdeal) ≠ 0 := by
    intro h0
    have hmem : ((w.asIdeal.ramificationIdx (𝓞 K) : ℕ) : 𝓞 K) ∈ v.asIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [hv, Ideal.mem_span_singleton] at hmem
    exact hndvd_ram (RingOfIntegers.natCast_dvd_natCast.mp hmem)
  have hG1_bot : w.asIdeal.ramificationGroup Gal(L/K) 1 = ⊥ :=
    (HeightOneSpectrum.ramificationGroup_one_eq_bot_iff_natCast_ramificationIdx_ne_zero v w).2
      hres_ne
  -- Transport `G₀` to local `lowerRamificationGroup 0`; `G₁ = ⊥`, so `G₀ ≃ G₀ / G₁`
  -- is cyclic by `isCyclic_ramificationGroupGraded_zero`.
  have hG1_loc : lowerRamificationGroup (v.adicCompletion K) (w.adicCompletion L) 1 = ⊥ := by
    rw [← Subgroup.card_eq_one]
    change Nat.card (lowerRamificationGroup (v.adicCompletion K) (w.adicCompletion L) (1 : ℕ)) = 1
    rw [← HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup v w 1,
      hG1_bot, Subgroup.card_bot]
  have : IsGalois (v.adicCompletion K) (w.adicCompletion L) :=
    HeightOneSpectrum.isGalois_adicCompletion v w
  let G := w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L
  have hcyc_graded :
      IsCyclic (IsLocalRing.RamificationGroupGraded G 𝒪[w.adicCompletion L] (0 : ℤ)) :=
    isCyclic_ramificationGroupGraded_zero (w.adicCompletion L) G
  have hG1_sub :
      (IsLocalRing.ramificationGroup G 𝒪[w.adicCompletion L] ((0 : ℤ) + 1)).subgroupOf
        (IsLocalRing.ramificationGroup G 𝒪[w.adicCompletion L] (0 : ℤ)) = ⊥ := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot, zero_add]
    change (x : G) ∈ lowerRamificationGroup (v.adicCompletion K) (w.adicCompletion L) 1 ↔ x = 1
    rw [hG1_loc, Subgroup.mem_bot, OneMemClass.coe_eq_one]
  have hcyc_loc :
      IsCyclic (lowerRamificationGroup (v.adicCompletion K) (w.adicCompletion L) 0) := by
    let q := QuotientGroup.mk'
      ((IsLocalRing.ramificationGroup G 𝒪[w.adicCompletion L] ((0 : ℤ) + 1)).subgroupOf
        (IsLocalRing.ramificationGroup G 𝒪[w.adicCompletion L] (0 : ℤ)))
    have hinj : Function.Injective q := by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hG1_sub]
    exact isCyclic_of_injective q hinj
  -- Pull cyclicity back along `decompositionHom v w` to `I_w = L₀'.fixingSubgroup`.
  rw [← hI_eq, ← Ideal.ramificationGroup_zero]
  let e1 : w.asIdeal.ramificationGroup Gal(L/K) 0 ≃*
      w.asIdeal.ramificationGroup (MulAction.stabilizer Gal(L/K) w.asIdeal) 0 :=
    (Subgroup.subgroupOfEquivOfLe (w.asIdeal.ramificationGroup_le_stabilizer 0)).symm.trans
      (MulEquiv.subgroupCongr (Ideal.ramificationGroup_subgroupOf _ _ _))
  let e2 : w.asIdeal.ramificationGroup (MulAction.stabilizer Gal(L/K) w.asIdeal) 0 ≃*
      lowerRamificationGroup (v.adicCompletion K) (w.adicCompletion L) 0 :=
    (Subgroup.equivMapOfInjective _ _ (HeightOneSpectrum.decompositionHom_injective v w)).trans
      (MulEquiv.subgroupCongr (HeightOneSpectrum.map_ramificationGroup_decompositionHom v w 0))
  exact isCyclic_of_injective (e1.trans e2).toMonoidHom (e1.trans e2).injective

end RingClassTower

end TauTrack.Kolyvagin
