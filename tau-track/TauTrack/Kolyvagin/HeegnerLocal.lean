module

public import TauTrack.Kolyvagin.HeegnerSystem
public import TauTrack.Kolyvagin.SelmerSystem
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauTrack.FontaineLaffaille.OmegaTwo
import all TauTrack.Kolyvagin.DescentClass
import all TauTrack.Kolyvagin.HeegnerSystem
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.S54.Gauss32
import all TauTrack.Siegel.Hodge
import all TauTrack.Szpiro.ShaThree11

/-!
# Local Selmer conditions for Kolyvagin descent classes (B6)

Let `E/K` be an elliptic curve over a number field, `p` a prime, `N ≤ G_K` an open normal
subgroup, and `D : DescentDatum N p P` a descent datum for a point `P ∈ E(Kˢ)^N` invariant
modulo `p` (`DescentClass.lean`), with descent class `κ(P) ∈ H¹(K, E[p])`.

This file proves the local Selmer condition `E.pointRes (placeEmb v) (toPointH1 E p κ(P)) = 0`
in each of the four regimes needed for step B6 of `docs/CS-KOLYVAGIN-K1.md`:

* **Split places** (`DescentDatum.pointRes_toPointH1_descentClass_eq_zero_of_split`). If a local
  Galois group maps into `N` (e.g. a prime above `p` splitting completely in `K[s]`, or any complex
  infinite place), the cocycle `Q` vanishes on `G_{K_v}`, so `pointRes (classQ) = 0`.
* **Good unramified places away from `p`**
  (`DescentDatum.pointRes_toPointH1_descentClass_eq_zero_of_unramified`). If `E⁄K_v` has an
  elliptic integral model, `(p : 𝓀[K_v]) ≠ 0`, and inertia maps into `N`, then inertia fixes `P`
  and hence any `p`-division point `R` of `P` (Tau Ceti's
  `Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure`); the descent cocycle vanishes
  on inertia, so `torsionRes κ(P)` is unramified, hence lies in the local Kummer image
  (`ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology`).
* **Bad places with trivial local `p`-torsion**
  (`pointRes_toPointH1_eq_zero_of_localTorsion_eq_zero`). If `(p : 𝓀[K_v]) ≠ 0` and
  `E(K_v)[p] = 0` (hypothesis (h3)), Tate's local Euler characteristic and Weil self-duality give
  `#H¹(K_v, E[p]) = #E(K_v)[p]² = 1`, so `H¹(K_v, E[p]) = 0`.
* **Assembly** (`DescentDatum.isSelmerAway`, `HeegnerSystem.isSelmerAway_kappa`). Combining the
  three cases yields `IsSelmerAway E p S κ_s` (condition (A3')), and at `s = ∅`,
  `H.kappa hA hm ∅ ∈ selmerSpace E p` unconditionally from `κ_∅ = kummerMap y_K`.

Classical: Gross, *Kolyvagin's work on modular elliptic curves* (1991), Proposition 6.2;
Kolyvagin, *Euler systems* (1990).
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory ValuativeRel
  IsDedekindDomain NumberField

section Split

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
  {W : WeierstrassCurve K} {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff}
  (D : DescentDatum N p P)

/-- **Split places kill `classQ`**: if `G_L` maps into `N`, the cocycle `D.Q` vanishes on `G_L`,
so `pointRes ρ D.classQ = 0`. -/
theorem DescentDatum.pointRes_classQ_eq_zero
    (hsplit : ∀ g : AbsoluteGaloisGroup L, absoluteGaloisGroupMap ρ g ∈ N) :
    W.pointRes ρ D.classQ = 0 := by
  rw [DescentDatum.classQ, W.pointRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply,
    explicitMap1_mk, ← map_zero (H1pi _ _)]
  congr 1
  refine Subtype.ext (funext fun g => ?_)
  change W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ g)) = 0
  rw [D.Q_eq_zero_of_mem (hsplit g), map_zero]

/-- **Split places satisfy the local Selmer condition**: if `G_L` maps into `N`, the image of
`κ(P)` in `H¹(L, E)` vanishes. -/
theorem DescentDatum.pointRes_toPointH1_descentClass_eq_zero_of_split {R : W.PointCoeff}
    (hR : p • R = P) (hsplit : ∀ g : AbsoluteGaloisGroup L, absoluteGaloisGroupMap ρ g ∈ N) :
    W.pointRes ρ (explicitCoeff1 _ _ (W.torsionCoeffIncl p) continuous_of_discreteTopology
      (D.descentClass hR)) = 0 := by
  rw [D.explicitCoeff1_descentClass, map_neg, D.pointRes_classQ_eq_zero ρ hsplit, neg_zero]

/-- Any place with trivial absolute Galois group (in particular every complex place) satisfies
the local Selmer condition for every descent class. -/
theorem DescentDatum.pointRes_toPointH1_descentClass_eq_zero_of_subsingleton
    [Subsingleton (AbsoluteGaloisGroup L)] {R : W.PointCoeff} (hR : p • R = P) :
    W.pointRes ρ (explicitCoeff1 _ _ (W.torsionCoeffIncl p) continuous_of_discreteTopology
      (D.descentClass hR)) = 0 :=
  D.pointRes_toPointH1_descentClass_eq_zero_of_split ρ hR fun g => by
    rw [Subsingleton.elim g 1, map_one]
    exact N.one_mem

end Split

section Unramified

variable {K L : Type*} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]
  (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
  {W : WeierstrassCurve K} [IsIntegral 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]

/-- **Inertia fixes division points of inertia-fixed points at good reduction.** Generalises
Tau Ceti's `smul_pointCoeff_eq_self_of_mem_inertiaSubgroup` from `L`-rational points to any point
of `E(Lˢ)` fixed by `σ ∈ I_L`. -/
theorem smul_pointCoeff_eq_self_of_mem_inertiaSubgroup_of_smul {m : ℕ} (hm : (m : 𝓀[L]) ≠ 0)
    {Q : (W⁄L).PointCoeff} {σ : Gal(AlgebraicClosure L/L)} (hσ : σ ∈ inertiaSubgroup L)
    (hfix : absoluteGaloisGroupRestrictEquiv L σ • (m • Q) = m • Q) :
    absoluteGaloisGroupRestrictEquiv L σ • Q = Q := by
  let := Classical.decEq (AlgebraicClosure L)
  let i : SeparableClosure L →ₐ[L] AlgebraicClosure L :=
    (separableClosure L (AlgebraicClosure L)).val
  have hfix' : Affine.Point.map σ.toAlgHom
      (m • Affine.Point.map i ((W⁄L).pointCoeffEquiv.symm Q)) =
        m • Affine.Point.map i ((W⁄L).pointCoeffEquiv.symm Q) := by
    rw [← map_nsmul, ← map_nsmul, Affine.Point.map_map_separableClosure_val,
      ← pointCoeffEquiv_symm_smul, hfix]
  have h := Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure (W := W⁄L)
    hm hσ hfix'
  apply (W⁄L).pointCoeffEquiv.symm.injective
  rw [pointCoeffEquiv_symm_smul]
  apply Affine.Point.map_injective i
  rw [← Affine.Point.map_map_separableClosure_val]
  exact h

/-- **Descent classes are unramified at good unramified places away from `p`.** If `W⁄L` has an
elliptic integral model, `(p : 𝓀[L]) ≠ 0`, and inertia of `L` maps into `N`, then the restriction
of `κ(P)` to `L` lies in `(W⁄L).unramifiedTorsionCohomology p`. -/
theorem DescentDatum.torsionRes_descentClass_mem_unramified
    {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff} (D : DescentDatum N p P)
    {R : W.PointCoeff} (hR : p • R = P) (hp : (p : 𝓀[L]) ≠ 0)
    (hunr : ∀ g ∈ separableClosureInertiaSubgroup L, absoluteGaloisGroupMap ρ g ∈ N) :
    W.torsionRes ρ p (D.descentClass hR) ∈ (W⁄L).unramifiedTorsionCohomology p := by
  rw [unramifiedTorsionCohomology_eq_unramifiedH1, DescentDatum.descentClass,
    W.torsionRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply, explicitMap1_mk]
  refine mk_mem_unramifiedH1_of_forall_mem_inertiaSubgroup fun σ hσ => ?_
  set g := absoluteGaloisGroupRestrictEquiv L σ
  have hgN : absoluteGaloisGroupMap ρ g ∈ N :=
    hunr g (absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.mpr hσ)
  have hfix : g • (p • W.pointCoeffBaseChange ρ R) = p • W.pointCoeffBaseChange ρ R := by
    rw [← map_nsmul, hR, ← W.pointCoeffBaseChange_smul, D.smul_P _ hgN]
  have hgR : g • W.pointCoeffBaseChange ρ R = W.pointCoeffBaseChange ρ R :=
    smul_pointCoeff_eq_self_of_mem_inertiaSubgroup_of_smul hp hσ hfix
  refine Subtype.ext ?_
  rw [cocyclesMap1_apply, coe_torsionCoeffBaseChange, D.coe_descentCocycle, map_sub, map_sub,
    W.pointCoeffBaseChange_smul, hgR, sub_self, D.Q_eq_zero_of_mem hgN, map_zero, sub_zero]
  rfl

/-- **Good unramified places away from `p` satisfy the local Selmer condition.** -/
theorem DescentDatum.pointRes_toPointH1_descentClass_eq_zero_of_unramified
    {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff} (D : DescentDatum N p P)
    {R : W.PointCoeff} (hR : p • R = P) (hp : (p : 𝓀[L]) ≠ 0)
    (hunr : ∀ g ∈ separableClosureInertiaSubgroup L, absoluteGaloisGroupMap ρ g ∈ N) :
    W.pointRes ρ (explicitCoeff1 _ _ (W.torsionCoeffIncl p) continuous_of_discreteTopology
      (D.descentClass hR)) = 0 := by
  rw [W.pointRes_torsionCoeffIncl]
  have hmem := D.torsionRes_descentClass_mem_unramified ρ hR hp hunr
  rw [← (W⁄L).ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology p hp] at hmem
  exact hmem

end Unramified

section TrivialTorsion

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  (E : WeierstrassCurve L) [E.IsElliptic]

/-- **Order of local `H²(L, E[p])`**: by local Tate duality and the Weil pairing,
`#H²(L, E[p]) = #E(L)[p]`. -/
theorem natCard_H2_torsionCoeff [DecidableEq L] {p : ℕ} (hp : IsUnit (p : L)) :
    Nat.card (H2 (AbsoluteGaloisGroup L) (E.TorsionCoeff p)) =
      Nat.card (AddSubgroup.torsionBy E.toAffine.Point p) := by
  have := hp.neZero_natCast
  rw [natCard_H2_eq_natCard_H0_internalHom hp (E.TorsionCoeff p)
    fun P => AddSubgroup.torsionBy.nsmul P]
  refine (Nat.card_congr (Equiv.ofBijective _
    (explicitCoeff0_bijective _ _ (E.torsionCoeffWeilDual_bijective p hp)))).symm.trans ?_
  exact (Nat.card_congr (E.baseTorsionEquivInvariants p).toEquiv).symm

/-- **Order of local `H¹(L, E[p])` away from the residue characteristic**:
`#H¹(L, E[p]) = #E(L)[p]²`. -/
theorem natCard_H1_torsionCoeff_of_not_dvd [DecidableEq L] (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension L ℓ] {p : ℕ} (hℓp : ¬ ℓ ∣ p) (hp : IsUnit (p : L)) :
    Nat.card (H1 (AbsoluteGaloisGroup L) (E.TorsionCoeff p)) =
      Nat.card (AddSubgroup.torsionBy E.toAffine.Point p) ^ 2 := by
  have := hp.neZero_natCast
  rw [natCard_H1_eq_natCard_H0_mul_natCard_H2_of_not_dvd_of_nsmul_eq_zero ℓ hℓp
      (E.TorsionCoeff p) (fun P => AddSubgroup.torsionBy.nsmul P),
    ← Nat.card_congr (E.baseTorsionEquivInvariants p).toEquiv, natCard_H2_torsionCoeff E hp, sq]

/-- **Vanishing of local `H¹(L, E[p])` under (h3)**: if `ℓ ∤ p` and `E(L)[p] = 0`, then
`H¹(L, E[p]) = 0`. -/
theorem subsingleton_H1_torsionCoeff_of_eq_zero [DecidableEq L] (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension L ℓ] {p : ℕ} (hℓp : ¬ ℓ ∣ p) (hp : IsUnit (p : L))
    (htors : ∀ P : E.toAffine.Point, p • P = 0 → P = 0) :
    Subsingleton (H1 (AbsoluteGaloisGroup L) (E.TorsionCoeff p)) := by
  have hsub : Subsingleton (AddSubgroup.torsionBy E.toAffine.Point p) :=
    ⟨fun ⟨P, hP⟩ ⟨Q, hQ⟩ => Subtype.ext <| by
      dsimp only
      rw [htors P (by simpa [natCast_zsmul] using (Submodule.mem_torsionBy_iff _ _).mp hP),
        htors Q (by simpa [natCast_zsmul] using (Submodule.mem_torsionBy_iff _ _).mp hQ)]⟩
  have hcard : Nat.card (H1 (AbsoluteGaloisGroup L) (E.TorsionCoeff p)) = 1 := by
    rw [natCard_H1_torsionCoeff_of_not_dvd E ℓ hℓp hp,
      Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨0⟩⟩, one_pow]
  exact (Nat.card_eq_one_iff_unique.mp hcard).1

end TrivialTorsion

section Global

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
  {p : ℕ} [Fact p.Prime]

/-- **Trivial local `p`-torsion away from `p` kills every class at `v`** (hypothesis (h3)). -/
theorem pointRes_toPointH1_eq_zero_of_localTorsion_eq_zero (v : HeightOneSpectrum (𝓞 K))
    [DecidableEq (v.adicCompletion K)] (hp : (p : 𝓀[v.adicCompletion K]) ≠ 0)
    (htors : ∀ P : (E⁄(v.adicCompletion K)).toAffine.Point, p • P = 0 → P = 0)
    (c : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff p)) :
    E.pointRes (placeEmb (Sum.inl v)) (toPointH1 E p c) = 0 := by
  let _ := v.finitePadicExtension
  set ℓ := Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ))
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hchar : CharP 𝓀[v.adicCompletion K] (ℓ : ℕ) :=
    charP_residueField (v.adicCompletion K) (ℓ : ℕ)
  have hℓp : ¬ (ℓ : ℕ) ∣ p := (CharP.cast_eq_zero_iff 𝓀[v.adicCompletion K] (ℓ : ℕ) p).not.mp hp
  have hpL : IsUnit (p : v.adicCompletion K) :=
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  have := subsingleton_H1_torsionCoeff_of_eq_zero (E⁄(v.adicCompletion K)) (ℓ : ℕ) hℓp hpL htors
  rw [toPointH1, E.pointRes_torsionCoeffIncl,
    Subsingleton.elim (E.torsionRes (placeEmb (Sum.inl v)) p c) 0, map_zero]

/-- **B6 for a descent datum**: `κ(P)` satisfies the Selmer conditions away from `S` provided
every place outside `S` is either complex (or splits in `N`), splits completely in `N`, is a good
unramified place away from `p`, or has `(p : 𝓀[K_v]) ≠ 0` and `E(K_v)[p] = 0`. -/
theorem DescentDatum.isSelmerAway {N : Subgroup (AbsoluteGaloisGroup K)} {P : E.PointCoeff}
    (D : DescentDatum N p P) {R : E.PointCoeff} (hR : p • R = P)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hinf : ∀ w : InfinitePlace K, w.IsComplex ∨
      ∀ g : AbsoluteGaloisGroup w.Completion,
        absoluteGaloisGroupMap (placeEmb (Sum.inr w)) g ∈ N)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      (∃ ρ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        ∀ g : AbsoluteGaloisGroup (v.adicCompletion K), absoluteGaloisGroupMap ρ g ∈ N) ∨
      (∃ ρ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        (p : 𝓀[v.adicCompletion K]) ≠ 0 ∧
        (∀ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
          absoluteGaloisGroupMap ρ g ∈ N) ∧
        ∃ _ : IsIntegral 𝒪[v.adicCompletion K] (E⁄(v.adicCompletion K)),
          (integralModel 𝒪[v.adicCompletion K] (E⁄(v.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[v.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (v.adicCompletion K)] (Q : (E⁄(v.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0)) :
    IsSelmerAway E p S (D.descentClass hR) := by
  intro v hv
  rcases v with v | w
  · have hvS : v ∉ S := fun h => hv ⟨v, h, rfl⟩
    rcases hfin v hvS with ⟨ρ, hsplit⟩ | ⟨ρ, hp, hunr, _, _⟩ | ⟨hp, htors⟩
    · rw [E.pointRes_eq_pointRes (placeEmb (Sum.inl v)) ρ]
      exact D.pointRes_toPointH1_descentClass_eq_zero_of_split ρ hR hsplit
    · rw [E.pointRes_eq_pointRes (placeEmb (Sum.inl v)) ρ]
      exact D.pointRes_toPointH1_descentClass_eq_zero_of_unramified ρ hR hp hunr
    · classical
      exact pointRes_toPointH1_eq_zero_of_localTorsion_eq_zero E v hp htors _
  · rcases hinf w with hw | hsplit
    · have := subsingleton_absoluteGaloisGroup_of_isComplex w hw
      exact D.pointRes_toPointH1_descentClass_eq_zero_of_subsingleton _ hR
    · exact D.pointRes_toPointH1_descentClass_eq_zero_of_split _ hR hsplit

/-- **B6 for a Heegner system**: `H.kappa hA hm s` satisfies `IsSelmerAway E p S`. -/
theorem HeegnerSystem.isSelmerAway_kappa {ι : Type*} [DecidableEq ι]
    {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem E p ι Γ A) (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0)
    (hm : IsUnit (p : K)) (s : Finset ι) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hinf : ∀ w : InfinitePlace K, w.IsComplex ∨
      ∀ g : AbsoluteGaloisGroup w.Completion,
        absoluteGaloisGroupMap (placeEmb (Sum.inr w)) g ∈ (H.level s).N)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      (∃ ρ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        ∀ g : AbsoluteGaloisGroup (v.adicCompletion K),
          absoluteGaloisGroupMap ρ g ∈ (H.level s).N) ∨
      (∃ ρ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        (p : 𝓀[v.adicCompletion K]) ≠ 0 ∧
        (∀ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
          absoluteGaloisGroupMap ρ g ∈ (H.level s).N) ∧
        ∃ _ : IsIntegral 𝒪[v.adicCompletion K] (E⁄(v.adicCompletion K)),
          (integralModel 𝒪[v.adicCompletion K] (E⁄(v.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[v.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (v.adicCompletion K)] (Q : (E⁄(v.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0)) :
    IsSelmerAway E p S (H.kappa hA hm s) :=
  (H.descentDatum hA s).isSelmerAway E _ S hinf hfin

/-- **The base Kolyvagin class `κ_∅` always lies in `Sel_p(E/K)`** (from `κ_∅ = kummerMap y_K`). -/
theorem HeegnerSystem.kappa_empty_mem_selmerSpace {ι : Type*} [DecidableEq ι]
    {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem E p ι Γ A) (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0)
    (hm : IsUnit (p : K)) :
    H.kappa hA hm ∅ ∈ selmerSpace E p := by
  classical
  rw [mem_selmerSpace_iff]
  intro v
  obtain ⟨yK, hyK⟩ := H.exists_basePointCoeff_eq
  rw [H.kappa_empty_eq_kummerMap hA hm hyK]
  have hker : E.kummerMap p hm yK ∈
      (explicitCoeff1 _ _ (E.torsionCoeffIncl p) continuous_of_discreteTopology).ker := by
    rw [← E.range_kummerMap p hm]
    exact ⟨yK, rfl⟩
  rw [toPointH1, AddMonoidHom.mem_ker.mp hker, map_zero]

end Global

end TauTrack.Kolyvagin
