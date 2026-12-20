module

public import TauTrack.Kolyvagin.FiniteSingular
public import TauTrack.Kolyvagin.HeegnerSigns
public import TauCeti.NumberTheory.LocalField.GaloisAction
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Subgroup.Basic
import all Mathlib.Algebra.Module.Torsion.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Logic.Basic
import all Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
import all Mathlib.Data.Fintype.Card
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import all Mathlib.FieldTheory.PolynomialGaloisGroup
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.NumberTheory.Padics.HeightOneSpectrum
import all Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import all Mathlib.RingTheory.Ideal.Defs
import all Mathlib.RingTheory.Valuation.ValuationSubring
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Tactic.TermCongr
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Algebra.Algebra.Hom
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative
import all TauCeti.Algebra.Polynomial.Laurent.Derivative
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Extension
import all TauCeti.CategoryTheory.Exact.Equivalence
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.RamificationGroup
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist
import all TauTrack.FontaineLaffaille.OmegaTwo
import all TauTrack.Kolyvagin.ChebotarevStep
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.DerivativeInvariance
import all TauTrack.Kolyvagin.DescentClass
import all TauTrack.Kolyvagin.DescentConj
import all TauTrack.Kolyvagin.FiniteSingular
import all TauTrack.Kolyvagin.HeegnerSigns
import all TauTrack.Kolyvagin.HeegnerSystem
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.KolyvaginSystem
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import all TauTrack.Kolyvagin.LocalInvolution
import all TauTrack.Kolyvagin.RhoBar
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.S54.Gauss32
import all TauTrack.S62.WeilFrobenius
import all TauTrack.Siegel.Hodge
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified
import TauCeti.Data.ZMod.OrderOf
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The finite-singular relation (B7) and full Layer B assembly

This file completes Layer B of Kolyvagin's theorem (`docs/CS-KOLYVAGIN-K1.md`):

1. **Exact formula for `Q_s(g_q)`** (`HeegnerSystem.Q_eq_of_res_eq_sigma`). From
   `sub_smul_groupRingAct_prod` and uniqueness of `p`-th parts in `E(K[s])`, for `q ∈ s` and a
   lift `g_q ∈ G_K` of `σ_q ∈ Gal(K[s]/K)`,
   `Q_s(g_q) = (m_q / p) • D' y_s - (a_q / p) • P_{s\q}`, where
   `D' y_s = Σ_{r ∈ R_s} r D_{s\q} y_s`.
2. **Split localization equals Kummer**
   (`DescentDatum.torsionRes_descentClass_eq_kummerMap_of_split`). At a place `L` splitting
   completely in `N`, `Q` vanishes on `G_L` so `torsionRes κ(P) = kummerMap P`.
3. **Kolyvagin place Frobenius on reduced `p`-torsion**
   (`KolyvaginPlace.exists_torsion_quadFrob_ne`). At a Kolyvagin place `w | v` of good reduction,
   `E[p] ⊆ E(K_w)` (since `I_w` and `frobSq` fix `E[p]` and generate `G_{K_w}` topologically),
   reduction injects `E(K_w)[p]` into `C(𝓀[K_w])[p]`, and `frobLift k_v` restricts to the
   nontrivial element of `Gal(K_w/k_v)` — hence the `q_v`-power Frobenius on `𝓀[K_w]` — so
   `quadFrob C` is neither `+1` nor `−1` on `C(𝓀[K_w])[p]`.
4. **Finite-singular step (B7 / (A4))** (`HeegnerSystem.locAt_not_mem_unramifiedAt`). Combining
   (1)–(3) with `FiniteSingular.lean` and the Frobenius congruence (S3): if `κ_s` were unramified
   at `w`, then `Q_s(g_q)` would reduce to `0`, giving
   `m' • Fr(red P_{s\q}) - a' • red P_{s\q} = 0`, hence `red P_{s\q} ∈ p C(𝓀[K_w])`, hence
   `P_{s\q} ∈ p E(K_w)` and `locAt ℓ κ_{s\q} = 0`.
5. **Full Layer B assembly** (`HeegnerSystem.isKolyvaginFamily`,
   `HeegnerSystem.selmerSpace_eq_span`). A Heegner system with conjugation data (B5), local
   conditions (B6), Frobenius congruences (B7), and `y_K ∉ p E(K)` (B8) produces an
   `IsKolyvaginFamily` and hence
   `selmerSpace (W⁄K) p = Submodule.span (ZMod p) {H.kappa hA hm ∅}`.

Classical: Kolyvagin (1990); Gross, *Kolyvagin's work on modular elliptic curves* (1991),
§§3–6, 10.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open MonoidAlgebra WeierstrassCurve TauCeti TauCeti.ContCohomology ValuativeRel IsLocalRing
  IsDedekindDomain NumberField
open scoped AdicCompletionExtension

section PartialDerivative

variable {K : Type*} [Field K] {W : WeierstrassCurve K} {p : ℕ}
  {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
  {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
  (H : HeegnerSystem W p ι Γ A)

/-- The partial derivative point `D' y_s = Σ_{r ∈ R_s} r D_{s\q} y_s` in `E(K[s])`. -/
noncomputable def HeegnerSystem.partialDerivativePoint (s : Finset ι) (q : ι) : A s :=
  ∑ r ∈ H.R s, r • groupRingAct (Γ s) (A s)
    (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) (H.y s)

/-- **Compatibility of transversals and generators** gives
`Σ_{r ∈ R_s} r D_{s\q} y' = P_{s\q}` in `E(Kˢ)`. -/
theorem HeegnerSystem.incl_sum_derivative_eq_derivativePoint (s : Finset ι) {q : ι}
    [DecidableEq (Γ (s.erase q))]
    (proj : Γ s →* Γ (s.erase q))
    (hproj_res : ∀ g : AbsoluteGaloisGroup K,
      proj ((H.level s).res g) = (H.level (s.erase q)).res g)
    (hproj_σ : ∀ t ∈ s.erase q, proj (H.σ s t) = H.σ (s.erase q) t)
    (hproj_R_img : Finset.image proj (H.R s) = H.R (s.erase q))
    (hproj_R_inj : Set.InjOn proj (H.R s))
    {y' : A s} (hy' : (H.level s).incl y' = (H.level (s.erase q)).incl (H.y (s.erase q))) :
    (H.level s).incl (∑ r ∈ H.R s, r • groupRingAct (Γ s) (A s)
        (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) y') =
      (H.level (s.erase q)).incl (H.derivativePoint (s.erase q)) := by
  have hmap_of : ∀ γ : Γ s,
      MonoidAlgebra.mapDomainRingHom ℤ proj (MonoidAlgebra.of ℤ (Γ s) γ) =
        MonoidAlgebra.of ℤ (Γ (s.erase q)) (proj γ) := fun γ => by
    change MonoidAlgebra.mapDomain proj (MonoidAlgebra.single γ (1 : ℤ)) =
      MonoidAlgebra.single (proj γ) (1 : ℤ)
    exact MonoidAlgebra.mapDomain_single
  have hsmul : ∀ (γ : Γ s) (a : A s) (b : A (s.erase q)),
      (H.level s).incl a = (H.level (s.erase q)).incl b →
      (H.level s).incl (γ • a) = (H.level (s.erase q)).incl (proj γ • b) := by
    intro γ a b hab
    obtain ⟨g, rfl⟩ := (H.level s).res_surjective γ
    rw [(H.level s).incl_smul, hab, hproj_res, (H.level (s.erase q)).incl_smul]
  have hring : ∀ (x : MonoidAlgebra ℤ (Γ s)) (a : A s) (b : A (s.erase q)),
      (H.level s).incl a = (H.level (s.erase q)).incl b →
      (H.level s).incl (groupRingAct (Γ s) (A s) x a) =
        (H.level (s.erase q)).incl
          (groupRingAct (Γ (s.erase q)) (A (s.erase q))
            (MonoidAlgebra.mapDomainRingHom ℤ proj x) b) := by
    intro x a b hab
    induction x using MonoidAlgebra.induction_on generalizing a b with
    | of g =>
      rw [groupRingAct_of, hmap_of, groupRingAct_of]
      exact hsmul g a b hab
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, LinearMap.add_apply, hx₁ a b hab, hx₂ a b hab]
    | smul c x hx =>
      simp only [map_zsmul, LinearMap.smul_apply, hx a b hab]
  have hD : MonoidAlgebra.mapDomainRingHom ℤ proj
      (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) =
        ∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ (s.erase q) t) (H.m t) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun t ht => ?_
    simp only [kolyvaginDerivative, map_sum, map_nsmul, map_pow, hmap_of, hproj_σ t ht]
  have hDy : (H.level s).incl (groupRingAct (Γ s) (A s)
      (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) y') =
        (H.level (s.erase q)).incl (groupRingAct (Γ (s.erase q)) (A (s.erase q))
          (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ (s.erase q) t) (H.m t))
          (H.y (s.erase q))) := by
    rw [hring _ y' (H.y (s.erase q)) hy', hD]
  rw [map_sum, HeegnerSystem.derivativePoint, map_sum, ← hproj_R_img,
    Finset.sum_image (fun x hx y hy hxy => hproj_R_inj hx hy hxy)]
  exact Finset.sum_congr rfl fun r _ => hsmul r _ _ hDy

/-- **Exact formula for `Q_s(g_q)`**: for `q ∈ s` and any lift `g_q ∈ G_K` of `σ_q`,
`Q_s(g_q) = (m_q / p) • D' y_s − (a_q / p) • P_{s\q}` on the nose in `E(Kˢ)`. -/
theorem HeegnerSystem.Q_eq_of_res_eq_sigma
    (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0) (s : Finset ι) {q : ι} (hq : q ∈ s)
    {y' : A s} (hy' : (H.level s).incl y' = (H.level (s.erase q)).incl (H.y (s.erase q)))
    (hcompat : (H.level s).incl (∑ r ∈ H.R s, r • groupRingAct (Γ s) (A s)
        (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) y') =
      (H.level (s.erase q)).incl (H.derivativePoint (s.erase q)))
    {m' : ℕ} (hm' : p * m' = H.m q) {a' : ℤ} (ha' : (p : ℤ) * a' = H.a q)
    {g : AbsoluteGaloisGroup K} (hg : (H.level s).res g = H.σ s q) :
    (H.descentDatum hA s).Q g =
      (m' : ℤ) • (H.level s).incl (H.partialDerivativePoint s q) -
        a' • (H.level (s.erase q)).incl (H.derivativePoint (s.erase q)) := by
  set D := H.descentDatum hA s
  have hN_rhs : ∀ n ∈ (H.level s).N,
      n • ((m' : ℤ) • (H.level s).incl (H.partialDerivativePoint s q) -
        a' • (H.level (s.erase q)).incl (H.derivativePoint (s.erase q))) =
      (m' : ℤ) • (H.level s).incl (H.partialDerivativePoint s q) -
        a' • (H.level (s.erase q)).incl (H.derivativePoint (s.erase q)) := by
    intro n hn
    rw [smul_sub, smul_comm n (m' : ℤ), smul_comm n a',
      (H.level s).smul_incl_of_mem _ hn,
      (H.level (s.erase q)).smul_incl_of_mem _ (H.N_le (Finset.erase_subset q s) hn)]
  refine D.eq_of_nsmul_eq (D.smul_Q g) hN_rhs ?_
  rw [D.nsmul_Q g, ← (H.level s).incl_smul, hg, ← map_sub]
  have hN : groupRingAct (Γ s) (A s) (liftedNorm ℤ (H.σ s q) (H.m q)) (H.y s) = H.a q • y' :=
    (H.level s).incl_injective (by rw [H.trace s q hq, map_zsmul, hy'])
  have hdiff : H.σ s q • H.derivativePoint s - H.derivativePoint s =
      p • ((m' : ℤ) • H.partialDerivativePoint s q -
        a' • ∑ r ∈ H.R s, r • groupRingAct (Γ s) (A s)
          (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) y') := by
    rw [HeegnerSystem.derivativePoint, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ r ∈ H.R s,
        H.σ s q • (r • groupRingAct (Γ s) (A s)
            (∏ t ∈ s, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) (H.y s)) -
          r • groupRingAct (Γ s) (A s)
            (∏ t ∈ s, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) (H.y s) =
        H.m q • (r • groupRingAct (Γ s) (A s)
            (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) (H.y s)) -
          H.a q • (r • groupRingAct (Γ s) (A s)
            (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) y') := by
      intro r _
      rw [smul_comm (H.σ s q) r, ← smul_sub,
        sub_smul_groupRingAct_prod (H.σ s) H.m hq (H.pow_m s q hq) hN,
        smul_sub, smul_comm r (H.m q), smul_comm r (H.a q)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, ← HeegnerSystem.partialDerivativePoint, smul_sub, ← hm', ← ha',
      mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
  rw [hdiff, map_nsmul, map_sub, map_zsmul, map_zsmul, hcompat]

end PartialDerivative

section SplitKummer

/-- **At a split place, the restriction of a descent class is a Kummer class.** -/
theorem DescentDatum.torsionRes_descentClass_eq_kummerMap_of_split
    {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {W : WeierstrassCurve K} [W.IsElliptic]
    {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff} (D : DescentDatum N p P)
    {R : W.PointCoeff} (hR : p • R = P) (hpL : IsUnit (p : L))
    (hsplit : ∀ g : AbsoluteGaloisGroup L, absoluteGaloisGroupMap ρ g ∈ N)
    {P₀ : (W⁄L).toAffine.Point}
    (hP₀ : (W⁄L).basePointCoeff P₀ = W.pointCoeffBaseChange ρ P) :
    W.torsionRes ρ p (D.descentClass hR) = (W⁄L).kummerMap p hpL P₀ := by
  have hR' : p • W.pointCoeffBaseChange ρ R = (W⁄L).basePointCoeff P₀ := by
    rw [← map_nsmul, hR, hP₀]
  rw [DescentDatum.descentClass, W.torsionRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply,
    explicitMap1_mk, (W⁄L).kummerMap_eq_H1pi hpL hR', H1pi, QuotientAddGroup.mk'_apply]
  congr 1
  refine Subtype.ext (funext fun g => Subtype.ext ?_)
  rw [cocyclesMap1_apply, coe_torsionCoeffBaseChange, D.coe_descentCocycle, map_sub, map_sub,
    W.pointCoeffBaseChange_smul, D.Q_eq_zero_of_mem (hsplit g), map_zero, sub_zero,
    coe_kummerCocycle]

end SplitKummer

section ValuativeBaseChange

/-- Base-changing an integral model along a valuation extension stays integral over `𝒪[M]`. -/
theorem isIntegral_of_valExt {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] :
    IsIntegral 𝒪[M] (E⁄M) :=
  isIntegral_valuationSubring_baseChange E

/-- Base-changing an integral elliptic model along a valuation extension stays elliptic. -/
theorem isElliptic_integralModel_of_valExt {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_of_valExt E
  have h : integralModel 𝒪[M] (E⁄M) =
      (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x => Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

/-- The reduced curve of a base-changed integral model over a valuation extension is the base
change of the reduced curve to the extended residue field. -/
private theorem integralModel_map_residue_of_valExt {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).map
        (residue (valuation M).valuationSubring) =
      ((integralModel 𝒪[L] E).map (residue 𝒪[L]))⁄𝓀[M] := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_of_valExt E
  have h : integralModel 𝒪[M] (E⁄M) =
      (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x => Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  change (integralModel 𝒪[M] (E⁄M)).map (residue 𝒪[M]) = _
  rw [h, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg _ (RingHom.ext fun x => (ResidueField.algebraMap_residue x).symm)

theorem isElliptic_integralModel_of_eq {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂)
    [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    (hE₁ : (integralModel 𝒪[L] E₁).IsElliptic) :
    (integralModel 𝒪[L] E₂).IsElliptic := by
  subst h; exact hE₁

theorem integralModel_map_residue_congr {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂)
    [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂] :
    (integralModel (valuation L).valuationSubring E₁.toAffine).map
        (residue (valuation L).valuationSubring) =
      (integralModel (valuation L).valuationSubring E₂.toAffine).map
        (residue (valuation L).valuationSubring) := by
  subst h; rfl

theorem integralModel_map_residue_baseChange_tower {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] {D : WeierstrassCurve 𝓀[L]}
    (hD : (integralModel (valuation L).valuationSubring E.toAffine).map
        (residue (valuation L).valuationSubring) = D) :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).map
        (residue (valuation M).valuationSubring) = D⁄𝓀[M] := by
  rw [integralModel_map_residue_of_valExt (M := M) E]
  exact congrArg (·⁄𝓀[M]) hD

/-- Reduction commutes with point transport along a valuation extension `M/L`. -/
private theorem cast_reductionHom_mapAlong {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    [DecidableEq L] [DecidableEq M] [DecidableEq 𝓀[L]] [DecidableEq 𝓀[M]]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    {D : WeierstrassCurve 𝓀[L]}
    (hD : (integralModel (valuation L).valuationSubring E.toAffine).map
        (residue (valuation L).valuationSubring) = D)
    (P : E.toAffine.Point) :
    haveI := isElliptic_integralModel_of_valExt (M := M) E
    haveI : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
      inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
    AddEquiv.cast (M := fun V => V.toAffine.Point)
        (integralModel_map_residue_baseChange_tower (M := M) E hD)
        (Affine.Point.reductionHom (valuation M)
          (Affine.Point.mapAlong (algebraMap L M) (algebraMap L M).injective P)) =
      Affine.Point.mapAlong (algebraMap 𝓀[L] 𝓀[M]) (algebraMap 𝓀[L] 𝓀[M]).injective
        (AddEquiv.cast (M := fun V => V.toAffine.Point) hD
          (Affine.Point.reductionHom (valuation L) P)) := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_of_valExt E
  have := isElliptic_integralModel_of_valExt (M := M) E
  have : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
  rcases P with _ | ⟨x, y, hxy⟩
  · have h0 : Affine.Point.mapAlong (algebraMap L M) (algebraMap L M).injective
        (0 : E.toAffine.Point) = (0 : (E⁄M).toAffine.Point) := rfl
    rw [← Affine.Point.zero_def, h0, map_zero, map_zero, map_zero, map_zero,
      Affine.Point.mapAlong_zero]
    rfl
  · have hnsM_pt : (E⁄M).toAffine.Nonsingular (algebraMap L M x) (algebraMap L M y) :=
      (Affine.map_nonsingular E.toAffine (algebraMap L M).injective x y).mpr hxy
    have hsome : Affine.Point.mapAlong (algebraMap L M) (algebraMap L M).injective
        (Affine.Point.some x y hxy) =
        Affine.Point.some (W' := (E⁄M).toAffine) (algebraMap L M x) (algebraMap L M y)
          hnsM_pt := rfl
    by_cases hx : valuation L x ≤ 1
    · have hy : valuation L y ≤ 1 :=
        Affine.valuation_y_le_one_of_valuation_x_le_one (valuation L) hxy.left hx
      have hxM : valuation M (algebraMap L M x) ≤ 1 :=
        (ValuativeRel.isEquiv (valuation L)
          ((valuation M).comap (algebraMap L M))).le_one_iff_le_one.mp hx
      have hnsL := (Affine.some_mem_nonsingularReduction_iff (valuation L) hxy hx).mp (by simp)
      have hnsM := (Affine.some_mem_nonsingularReduction_iff (valuation M) hnsM_pt hxM).mp (by simp)
      rw [hsome,
        Affine.Point.reductionHom_some_of_valuation_le_one (valuation M) _ hxM hnsM,
        Affine.Point.reductionHom_some_of_valuation_le_one (valuation L) _ hx hnsL,
        AddEquiv.cast_apply, AddEquiv.cast_apply,
        Affine.Point.cast_some (integralModel_map_residue_baseChange_tower (M := M) E hD),
        Affine.Point.cast_some hD, Affine.Point.mapAlong_some]
      congr 1
    · have hx1 : 1 < valuation L x := not_le.mp hx
      have hxM1 : 1 < valuation M (algebraMap L M x) :=
        (ValuativeRel.isEquiv (valuation L)
          ((valuation M).comap (algebraMap L M))).one_lt_iff_one_lt.mp hx1
      rw [hsome, Affine.Point.reductionHom_some_of_one_lt _ _ hxM1,
        Affine.Point.reductionHom_some_of_one_lt _ _ hx1, map_zero, map_zero]
      rfl

/-- Reduction intertwines a local Galois automorphism acting as the `q`-power Frobenius on `𝓀[M]`
with `quadFrob C`. -/
private theorem cast_reductionHom_map_eq_quadFrob {L M : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
    [DecidableEq M] [Fintype 𝓀[L]] [Fintype 𝓀[M]] [DecidableEq 𝓀[M]]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    (τ : M ≃ₐ[L] M) (hτ : ∀ z : 𝓀[M], τ • z = z ^ Fintype.card 𝓀[L])
    (P : (E⁄M).toAffine.Point) :
    haveI : IsIntegral 𝒪[M] (E⁄M) := isIntegral_of_valExt E
    haveI := isElliptic_integralModel_of_valExt (M := M) E
    let C := (integralModel 𝒪[L] E).map (residue 𝒪[L])
    let hC := integralModel_map_residue_of_valExt (M := M) E
    AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[M] => V.toAffine.Point) hC
        (Affine.Point.reductionHom (valuation M) (Affine.Point.map τ.toAlgHom P)) =
      quadFrob C (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[M] => V.toAffine.Point) hC
        (Affine.Point.reductionHom (valuation M) P)) := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_of_valExt E
  have := isElliptic_integralModel_of_valExt (M := M) E
  intro C hC
  rcases P with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero]
  · have hτx_val : valuation M (τ.toAlgHom x) = valuation M x := τ.valuation_eq x
    have hxy_τ : (E⁄M).toAffine.Nonsingular (τ.toAlgHom x) (τ.toAlgHom y) :=
      (E.toAffine.baseChange_nonsingular τ.toAlgHom.injective x y).mpr hxy
    have hmap_some : Affine.Point.map τ.toAlgHom (Affine.Point.some x y hxy) =
        Affine.Point.some (W' := (E⁄M).toAffine) (τ.toAlgHom x) (τ.toAlgHom y) hxy_τ := rfl
    by_cases hx : valuation M x ≤ 1
    · have hy : valuation M y ≤ 1 :=
        Affine.valuation_y_le_one_of_valuation_x_le_one (valuation M) hxy.left hx
      have hτx : valuation M (τ.toAlgHom x) ≤ 1 := hτx_val.symm ▸ hx
      have hns := (Affine.some_mem_nonsingularReduction_iff (valuation M) hxy hx).mp (by simp)
      have hnsτ :=
        (Affine.some_mem_nonsingularReduction_iff (valuation M) hxy_τ hτx).mp (by simp)
      rw [hmap_some,
        Affine.Point.reductionHom_some_of_valuation_le_one (valuation M) _ hτx hnsτ,
        Affine.Point.reductionHom_some_of_valuation_le_one (valuation M) _ hx hns,
        AddEquiv.cast_apply, AddEquiv.cast_apply,
        Affine.Point.cast_some hC, Affine.Point.cast_some hC,
        quadFrob, Affine.Point.map_some]
      congr 1
      · change residue 𝒪[M] (τ • (⟨x, hx⟩ : 𝒪[M])) =
          (residue 𝒪[M] ⟨x, hx⟩) ^ Fintype.card 𝓀[L]
        rw [IsLocalRing.ResidueField.residue_smul, hτ]
      · change residue 𝒪[M] (τ • (⟨y, hy⟩ : 𝒪[M])) =
          (residue 𝒪[M] ⟨y, hy⟩) ^ Fintype.card 𝓀[L]
        rw [IsLocalRing.ResidueField.residue_smul, hτ]
    · have hx1 : 1 < valuation M x := not_le.mp hx
      have hτx1 : 1 < valuation M (τ.toAlgHom x) := hτx_val.symm ▸ hx1
      rw [hmap_some, Affine.Point.reductionHom_some_of_one_lt _ _ hτx1,
        Affine.Point.reductionHom_some_of_one_lt _ _ hx1, map_zero, map_zero]

end ValuativeBaseChange

section KolyvaginPlaceFrob

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] {W : WeierstrassCurve k} {p : ℕ} [Fact p.Prime]

omit [IsGalois k K] in
/-- At a Kolyvagin place where `W⁄k_v` has an elliptic integral model, the reduced curve of
`(W⁄k_v)⁄K_w` is the base change of the reduced curve of `W⁄k_v` to `𝓀[K_w]`. -/
theorem integralModel_map_residue_eq_baseChange (ℓ : KolyvaginPlace K W p)
    [IsIntegral 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))] :
    (integralModel (valuation (ℓ.w.adicCompletion K)).valuationSubring
        ((W⁄(ℓ.v.adicCompletion k))⁄(ℓ.w.adicCompletion K)).toAffine).map
          (residue (valuation (ℓ.w.adicCompletion K)).valuationSubring) =
      ((integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
        (residue 𝒪[ℓ.v.adicCompletion k])).baseChange 𝓀[ℓ.w.adicCompletion K] :=
  integralModel_map_residue_of_valExt (W⁄(ℓ.v.adicCompletion k))

omit [IsGalois k K] in
/-- At a Kolyvagin place, all of `G_{K_w}` acts trivially on `E[p]` (since inertia and `frobSq`
fix `E[p]` and topologically generate `G_{K_w}`). -/
private theorem KolyvaginPlace.smul_torsionCoeff_eq_self (ℓ : KolyvaginPlace K W p)
    (T : ((W⁄(ℓ.v.adicCompletion k))⁄(ℓ.w.adicCompletion K)).TorsionCoeff p)
    (g : AbsoluteGaloisGroup (ℓ.w.adicCompletion K)) : g • T = T := by
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  obtain ⟨he, hf, _, hI, hΦ2, _⟩ := ℓ.isKolyvagin
  set Φ := frobLift kv
  have hΦ := mk_frobLift kv
  have hΦN := mul_self_mem_fixingSubgroup (localEmb ℓ.v ℓ.w) he hf hΦ
  have hFrob := frobSq_eq_unramifiedQuotientFrobenius (localEmb ℓ.v ℓ.w) he hf hΦ hΦN
  have hI' : ∀ i ∈ separableClosureInertiaSubgroup Kw, i • T = T := by
    intro i hi
    have heq := baseChange_square (k := kv) (F₀ := K) (F := Kw) W
    have h := hI i hi
      (AddEquiv.cast (M := fun V : WeierstrassCurve Kw => V.TorsionCoeff p) heq T)
    rw [← cast_torsionCoeff_smul] at h
    exact (AddEquiv.cast (M := fun V : WeierstrassCurve Kw => V.TorsionCoeff p) heq).injective h
  let S : Subgroup (AbsoluteGaloisGroup Kw) :=
    { carrier := {g | g • T = T}
      one_mem' := one_smul _ T
      mul_mem' := fun {a b} ha hb => by
        change (a * b) • T = T; rw [mul_smul, hb, ha]
      inv_mem' := fun {a} ha => by
        change a⁻¹ • T = T; rw [inv_smul_eq_iff]; exact ha.symm }
  have hclosed : IsClosed (S : Set (AbsoluteGaloisGroup Kw)) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have hle : Subgroup.zpowers (frobSq (localEmb ℓ.v ℓ.w) Φ hΦN) ⊔
      separableClosureInertiaSubgroup Kw ≤ S := by
    refine sup_le ?_ (fun i hi => hI' i hi)
    rw [Subgroup.zpowers_le]
    exact frobSq_smul (localEmb ℓ.v ℓ.w) (W⁄kv) p Φ hΦN hΦ2 T
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← topologicalClosure_zpowers_sup_separableClosureInertiaSubgroup hFrob]
    exact Subgroup.topologicalClosure_minimal _ hle hclosed
  change g ∈ S
  rw [htop]
  trivial

/-- At a Kolyvagin place, `frobLift k_v` restricts to `τ_w ∈ Gal(K_w/k_v)` acting on `𝓀[K_w]`
as the `#𝓀[k_v]`-power Frobenius. -/
private theorem KolyvaginPlace.exists_galois_frob (ℓ : KolyvaginPlace K W p)
    [Fintype 𝓀[ℓ.v.adicCompletion k]] [Fintype 𝓀[ℓ.w.adicCompletion K]] :
    ∃ τ_w : Gal(ℓ.w.adicCompletion K / ℓ.v.adicCompletion k),
      (∀ x : ℓ.w.adicCompletion K,
        localEmb ℓ.v ℓ.w (τ_w x) =
          frobLift (ℓ.v.adicCompletion k) (localEmb ℓ.v ℓ.w x)) ∧
      (∀ z : 𝓀[ℓ.w.adicCompletion K],
        τ_w • z = z ^ Fintype.card 𝓀[ℓ.v.adicCompletion k]) := by
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  obtain ⟨he, hf, _, _, _, _⟩ := ℓ.isKolyvagin
  have hdeg : Module.finrank 𝓀[kv] 𝓀[Kw] = 2 := hf
  set Φ := frobLift kv
  have : Normal kv Kw := inferInstance
  let eEmb : Kw ≃ₐ[kv] (localEmb ℓ.v ℓ.w).fieldRange :=
    AlgEquiv.ofInjectiveField (localEmb ℓ.v ℓ.w)
  let τ_w : Gal(Kw/kv) :=
    eEmb.trans ((AlgEquiv.restrictNormal Φ (localEmb ℓ.v ℓ.w).fieldRange).trans eEmb.symm)
  have hτ_emb : ∀ x : Kw, localEmb ℓ.v ℓ.w (τ_w x) = Φ (localEmb ℓ.v ℓ.w x) := by
    intro x
    change (eEmb (τ_w x) : SeparableClosure kv) = _
    simp only [τ_w, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    exact AlgEquiv.restrictNormal_commutes Φ (localEmb ℓ.v ℓ.w).fieldRange (eEmb x)
  have hτ_ne : τ_w ≠ 1 := by
    intro h1
    apply frobLift_not_mem_fixingSubgroup (localEmb ℓ.v ℓ.w) (by rw [hf]; decide)
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    have := hτ_emb x
    rw [h1, AlgEquiv.one_apply] at this
    exact this.symm
  have hτ_res : ∀ x : 𝓀[Kw], τ_w • x = x ^ Fintype.card 𝓀[kv] := by
    let σres : 𝓀[Kw] ≃ₐ[𝓀[kv]] 𝓀[Kw] := τ_w.residueFieldEquiv
    have hσ_ne : σres ≠ 1 := by
      intro h1
      have hmem : τ_w ∈ LocalFieldsRamification.lowerRamificationGroup kv Kw 0 := by
        rw [LocalFieldsRamification.lowerRamificationGroup_def,
          TauCeti.IsLocalRing.mem_ramificationGroup_zero_iff]
        intro x
        have hx := AlgEquiv.congr_fun h1 (residue 𝒪[Kw] x)
        rw [AlgEquiv.residueFieldEquiv_apply, AlgEquiv.one_apply,
          ← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub] at hx
        exact (IsLocalRing.residue_eq_zero_iff _).mp hx
      have hbot : LocalFieldsRamification.lowerRamificationGroup kv Kw 0 = ⊥ := by
        have hcard : Nat.card (LocalFieldsRamification.lowerRamificationGroup kv Kw 0) = 1 := by
          rw [LocalFieldsRamification.natCard_lowerRamificationGroup_zero, he]
        have := (Nat.card_eq_one_iff_unique.mp hcard).1
        exact (Subgroup.eq_bot_iff_forall _).mpr fun g hg =>
          congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ :
            LocalFieldsRamification.lowerRamificationGroup kv Kw 0) 1)
      exact hτ_ne (Subgroup.mem_bot.mp (hbot ▸ hmem))
    let : Fintype (𝓀[Kw] ≃ₐ[𝓀[kv]] 𝓀[Kw]) := Fintype.ofFinite _
    let : DecidableEq (𝓀[Kw] ≃ₐ[𝓀[kv]] 𝓀[Kw]) := Classical.decEq _
    have hcard_gal : Fintype.card (𝓀[Kw] ≃ₐ[𝓀[kv]] 𝓀[Kw]) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    let fr : 𝓀[Kw] ≃ₐ[𝓀[kv]] 𝓀[Kw] :=
      AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom 𝓀[kv] 𝓀[Kw])
        ⟨(FiniteField.frobeniusAlgHom 𝓀[kv] 𝓀[Kw]).injective,
         Finite.injective_iff_surjective.mp
           (FiniteField.frobeniusAlgHom 𝓀[kv] 𝓀[Kw]).injective⟩
    have hfr_ne : fr ≠ 1 := by
      intro h1
      have hsub : ∀ z : 𝓀[Kw], z ∈ Set.range (algebraMap 𝓀[kv] 𝓀[Kw]) := fun z => by
        have hz : FiniteField.frobeniusAlgHom 𝓀[kv] 𝓀[Kw] z = z := AlgEquiv.congr_fun h1 z
        exact mem_range_algebraMap_of_pow_card_eq (F₂ := 𝓀[kv])
          (by simpa [FiniteField.frobeniusAlgHom_apply] using hz)
      have hcard_le : Fintype.card 𝓀[Kw] ≤ Fintype.card 𝓀[kv] :=
        Fintype.card_le_of_surjective _ (fun z => hsub z)
      have hcard2 : Fintype.card 𝓀[Kw] = Fintype.card 𝓀[kv] ^ 2 := by
        rw [Module.card_eq_pow_finrank (K := 𝓀[kv]) (V := 𝓀[Kw]), hdeg]
      have h1lt : 1 < Fintype.card 𝓀[kv] := Fintype.one_lt_card
      nlinarith
    have hσ_eq : σres = fr := by
      have hpair : ({1, fr} : Finset (𝓀[Kw] ≃ₐ[𝓀[kv]] 𝓀[Kw])) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_pair hfr_ne.symm, hcard_gal]
      have hmem : σres ∈ ({1, fr} : Finset (𝓀[Kw] ≃ₐ[𝓀[kv]] 𝓀[Kw])) :=
        hpair ▸ Finset.mem_univ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hσ_ne
    intro x
    have hx : τ_w • x = FiniteField.frobeniusAlgHom 𝓀[kv] 𝓀[Kw] x := by
      rw [← AlgEquiv.residueFieldEquiv_apply]
      exact AlgEquiv.congr_fun hσ_eq x
    simpa [FiniteField.frobeniusAlgHom_apply] using hx
  exact ⟨τ_w, hτ_emb, hτ_res⟩

/-- **At a Kolyvagin place of good reduction, `quadFrob` is neither `+1` nor `−1` on
`C(𝓀[K_w])[p]`.** -/
theorem KolyvaginPlace.exists_torsion_quadFrob_ne (ℓ : KolyvaginPlace K W p)
    [IsIntegral 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))]
    [(integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).IsElliptic]
    [Fintype 𝓀[ℓ.v.adicCompletion k]] [Fintype 𝓀[ℓ.w.adicCompletion K]]
    [DecidableEq 𝓀[ℓ.w.adicCompletion K]] :
    let C := (integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
      (residue 𝒪[ℓ.v.adicCompletion k])
    (∃ P : (C⁄𝓀[ℓ.w.adicCompletion K]).toAffine.Point,
      p • P = 0 ∧ quadFrob C P ≠ P) ∧
    (∃ P : (C⁄𝓀[ℓ.w.adicCompletion K]).toAffine.Point,
      p • P = 0 ∧ quadFrob C P ≠ -P) := by
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  let : DecidableEq Kw := Classical.decEq Kw
  let : DecidableEq (AlgebraicClosure kv) := Classical.decEq (AlgebraicClosure kv)
  let C := (integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])
  have hKw_int : IsIntegral 𝒪[Kw] ((W⁄kv)⁄Kw) := isIntegral_of_valExt (W⁄kv)
  have hKw_ell_im :
      (integralModel (valuation Kw).valuationSubring ((W⁄kv)⁄Kw).toAffine).IsElliptic :=
    isElliptic_integralModel_of_valExt (W⁄kv)
  have hKw_ell : ((W⁄kv)⁄Kw).IsElliptic := by
    have : (integralModel 𝒪[Kw] ((W⁄kv)⁄Kw)).IsElliptic := hKw_ell_im
    rw [← baseChange_integralModel_eq 𝒪[Kw] ((W⁄kv)⁄Kw)]; infer_instance
  have hp_res : (p : 𝓀[Kw]) ≠ 0 := by
    let := HeightOneSpectrum.finitePadicExtension ℓ.w
    set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)
    have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
    have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr ℓ.isKolyvagin.not_dvd
  set Φ := frobLift kv
  obtain ⟨_, _, _, _, _, hΦne⟩ := ℓ.isKolyvagin
  obtain ⟨τ_w, hτ_emb, hτ_res⟩ := ℓ.exists_galois_frob
  have hC := integralModel_map_residue_eq_baseChange ℓ
  have step : ∀ δ : ZMod p, δ * δ = 1 →
      ∃ P : (C⁄𝓀[Kw]).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ δ.val • P := by
    intro δ hδ
    obtain ⟨T, hT⟩ := hΦne δ hδ
    let Tw := torsionEquiv kv Kw (localEmb ℓ.v ℓ.w) (W⁄kv) p T
    let Pw : AddSubgroup.torsionBy ((W⁄kv)⁄Kw).toAffine.Point p :=
      (((W⁄kv)⁄Kw).baseTorsionEquivInvariants p).symm
        ⟨Tw, fun g => ℓ.smul_torsionCoeff_eq_self Tw g⟩
    have hPw_eq : ((W⁄kv)⁄Kw).baseTorsionCoeff p Pw = Tw := by
      have h := (((W⁄kv)⁄Kw).baseTorsionEquivInvariants p).apply_symm_apply
        ⟨Tw, fun g => ℓ.smul_torsionCoeff_eq_self Tw g⟩
      exact congrArg Subtype.val h
    have hPw_smul : ((W⁄kv)⁄Kw).basePointCoeff (Affine.Point.map τ_w.toAlgHom Pw.1) =
        (torsionEquiv kv Kw (localEmb ℓ.v ℓ.w) (W⁄kv) p (Φ • T) :
          ((W⁄kv)⁄Kw).PointCoeff) := by
      have h1 : (W⁄kv).pointCoeffBaseChange (sepEquiv kv Kw (localEmb ℓ.v ℓ.w))
          (Φ • (T : (W⁄kv).PointCoeff)) =
          (torsionEquiv kv Kw (localEmb ℓ.v ℓ.w) (W⁄kv) p (Φ • T) :
            ((W⁄kv)⁄Kw).PointCoeff) := rfl
      rw [← h1]
      rcases hPw_val : Pw.1 with _ | ⟨x, y, hxy⟩
      · have hTw0 : Tw = 0 := by
          rw [← hPw_eq]; apply Subtype.ext; simp [hPw_val, ← Affine.Point.zero_def]
        have hT0 : T = 0 := (torsionEquiv kv Kw (localEmb ℓ.v ℓ.w) (W⁄kv) p).injective
          (by simpa [Tw] using hTw0)
        simp [hT0, ← Affine.Point.zero_def]
      · have hcomm_sep : ∀ z : Kw,
            (sepEquiv kv Kw (localEmb ℓ.v ℓ.w)) (Φ (localEmb ℓ.v ℓ.w z)) =
              algebraMap Kw (SeparableClosure Kw) (τ_w z) := by
          intro z
          rw [← hτ_emb z, sepEquiv, separableClosureAlgEquiv_apply,
            separableClosureRingEquiv_symm_apply_eq_algebraMap]
        have hsep_loc : ∀ z : Kw,
            (sepEquiv kv Kw (localEmb ℓ.v ℓ.w)).toAlgHom (localEmb ℓ.v ℓ.w z) =
              algebraMap Kw (SeparableClosure Kw) z := fun z => by
          rw [AlgEquiv.toAlgHom_apply, sepEquiv, separableClosureAlgEquiv_apply,
            separableClosureRingEquiv_symm_apply_eq_algebraMap]
        have hTw_some : (T : (W⁄kv).PointCoeff) =
            (W⁄kv).pointCoeffEquiv (Affine.Point.some
              (localEmb ℓ.v ℓ.w x) (localEmb ℓ.v ℓ.w y)
              (((W⁄kv).toAffine.baseChange_nonsingular
                (localEmb ℓ.v ℓ.w).injective x y).mpr hxy)) := by
          apply (pointEquiv kv Kw (localEmb ℓ.v ℓ.w) (W⁄kv)).injective
          change (Tw : ((W⁄kv)⁄Kw).PointCoeff) = _
          rw [← hPw_eq]
          change ((W⁄kv)⁄Kw).basePointCoeff Pw.1 =
            (W⁄kv).pointCoeffBaseChange (sepEquiv kv Kw (localEmb ℓ.v ℓ.w)) _
          rw [hPw_val, pointCoeffBaseChange_pointCoeffEquiv_some, basePointCoeff_some]
          congr 1
          simp only [hsep_loc]
        rw [hTw_some, smul_pointCoeffEquiv, Affine.Point.map_some, Affine.Point.map_some,
          pointCoeffBaseChange_pointCoeffEquiv_some, basePointCoeff_some]
        congr 1
        simp only [AlgEquiv.toAlgHom_apply, hcomm_sep]
    have hPw_ne : Affine.Point.map τ_w.toAlgHom Pw.1 ≠ δ.val • Pw.1 := by
      intro heq
      apply hT
      apply (torsionEquiv kv Kw (localEmb ℓ.v ℓ.w) (W⁄kv) p).injective
      apply Subtype.ext
      have hlin : (torsionEquiv kv Kw (localEmb ℓ.v ℓ.w) (W⁄kv) p (δ • T) :
          ((W⁄kv)⁄Kw).PointCoeff) = δ.val • (Tw : ((W⁄kv)⁄Kw).PointCoeff) := by
        rw [zmod_smul_eq_val_nsmul, map_nsmul]; rfl
      rw [← hPw_smul, heq, map_nsmul, hlin, ← hPw_eq]
      rfl
    let eCast := AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] => V.toAffine.Point) hC
    let redP : (C⁄𝓀[Kw]).toAffine.Point :=
      eCast (Affine.Point.reductionHom (valuation Kw) Pw.1)
    have hredP_tors : p • redP = 0 := by
      have h0 : p • Pw.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp Pw.2
      have h1 := congrArg (fun P => eCast (Affine.Point.reductionHom (valuation Kw) P)) h0
      rwa [map_nsmul, map_nsmul, map_zero, map_zero] at h1
    have hredP_ne : quadFrob C redP ≠ δ.val • redP := by
      intro heq
      apply hPw_ne
      have hdiff_tors : p • (Affine.Point.map τ_w.toAlgHom Pw.1 - δ.val • Pw.1) = 0 := by
        rw [smul_sub, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp Pw.2, map_zero,
          smul_comm p δ.val, AddSubgroup.torsionBy.nsmul_iff.mp Pw.2, smul_zero, sub_self]
      have hdiff_red : Affine.Point.reductionHom (valuation Kw)
          (Affine.Point.map τ_w.toAlgHom Pw.1 - δ.val • Pw.1) = 0 := by
        apply eCast.injective
        rw [map_zero, map_sub, map_sub, map_nsmul, map_nsmul,
          cast_reductionHom_map_eq_quadFrob (W⁄kv) τ_w hτ_res Pw.1]
        exact sub_eq_zero.mpr heq
      have hmem : Affine.Point.map τ_w.toAlgHom Pw.1 - δ.val • Pw.1 ∈
          ((W⁄kv)⁄Kw).toAffine.nonsingularReduction (valuation Kw) := by simp
      have hker_mem : (⟨Affine.Point.map τ_w.toAlgHom Pw.1 - δ.val • Pw.1, hmem⟩ :
          ((W⁄kv)⁄Kw).toAffine.nonsingularReduction (valuation Kw)) ∈
          (((W⁄kv)⁄Kw).toAffine.nonsingularReductionHom (valuation Kw)).ker := by
        change ((W⁄kv)⁄Kw).toAffine.nonsingularReductionHom (valuation Kw) ⟨_, hmem⟩ = 0
        rw [← Affine.Point.reductionHom_apply (valuation Kw), hdiff_red]
      have hinj := (Affine.nsmul_ker_nonsingularReductionHom_bijective_of_localField
        ((W⁄kv)⁄Kw).toAffine hp_res).1
      have h0 : (⟨⟨Affine.Point.map τ_w.toAlgHom Pw.1 - δ.val • Pw.1, hmem⟩, hker_mem⟩ :
          (((W⁄kv)⁄Kw).toAffine.nonsingularReductionHom (valuation Kw)).ker) = 0 :=
        hinj (Subtype.ext (Subtype.ext (by
          change p • (Affine.Point.map τ_w.toAlgHom Pw.1 - δ.val • Pw.1) =
            p • (0 : ((W⁄kv)⁄Kw).toAffine.Point)
          rw [hdiff_tors, nsmul_zero])))
      exact sub_eq_zero.mp (congrArg (fun z => z.1.1) h0)
    exact ⟨redP, hredP_tors, hredP_ne⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP, hne⟩ := step 1 (mul_one 1)
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    rw [h1, one_smul] at hne
    exact ⟨P, hP, hne⟩
  · obtain ⟨P, hP, hne⟩ := step (-1) (by ring)
    refine ⟨P, hP, fun h => hne ?_⟩
    have hadd : (-1 : ZMod p).val • P + P = 0 := by
      have hdvd : p ∣ (-1 : ZMod p).val + 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one,
          neg_add_cancel]
      obtain ⟨r, hr⟩ := hdvd
      have h1 : ((-1 : ZMod p).val + 1) • P = 0 := by
        rw [hr, mul_comm, mul_smul, hP, nsmul_zero]
      rwa [add_smul, one_smul] at h1
    rw [h, eq_neg_of_add_eq_zero_left hadd]

end KolyvaginPlaceFrob

section FiniteSingularStep

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] {W : WeierstrassCurve k} [W.IsElliptic] {p : ℕ} [Fact p.Prime]

/-- **B7 (the finite-singular relation (A4))**: at a Kolyvagin place `ℓ` of good reduction,
if `w` splits completely in `K[s\q]` and is totally ramified in `K[s]/K[s\q]` with inertia
hitting `σ_q`, `m_q = #𝓀[k_v] + 1`, `a_q = a_{k_v}(Ẽ)`, `σ, R` are compatible between `s` and
`s\q`, and the Frobenius congruence (S3) holds for `D' y_s` and `P_{s\q}`, then
`locAt ℓ κ_{s\q} ≠ 0 → locAt ℓ κ_s ∉ unramifiedAt ℓ`. -/
theorem HeegnerSystem.locAt_not_mem_unramifiedAt {ι : Type*} [DecidableEq ι]
    {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem (W⁄K) p ι Γ A) (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0)
    (hm : IsUnit (p : K)) (hp2 : p ≠ 2)
    (s : Finset ι) {q : ι} (hq : q ∈ s) (ℓ : KolyvaginPlace K W p)
    [IsIntegral 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))]
    [(integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).IsElliptic]
    [DecidableEq (ℓ.w.adicCompletion K)]
    [Fintype 𝓀[ℓ.v.adicCompletion k]] [Fintype 𝓀[ℓ.w.adicCompletion K]]
    [DecidableEq 𝓀[ℓ.w.adicCompletion K]]
    (hm_eq : (H.m q : ℤ) = (Nat.card 𝓀[ℓ.v.adicCompletion k] : ℤ) + 1)
    (ha_eq : H.a q =
      ((integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
        (residue 𝒪[ℓ.v.adicCompletion k])).frobeniusTrace)
    {y' : A s} (hy' : (H.level s).incl y' = (H.level (s.erase q)).incl (H.y (s.erase q)))
    (hcompat : (H.level s).incl (∑ r ∈ H.R s, r • groupRingAct (Γ s) (A s)
        (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) y') =
      (H.level (s.erase q)).incl (H.derivativePoint (s.erase q)))
    (hsplit : ∀ g : AbsoluteGaloisGroup (ℓ.w.adicCompletion K),
      absoluteGaloisGroupMap (localization ℓ.w) g ∈ (H.level (s.erase q)).N)
    (hram : ∃ g ∈ separableClosureInertiaSubgroup (ℓ.w.adicCompletion K),
      (H.level s).res (absoluteGaloisGroupMap (localization ℓ.w) g) = H.σ s q)
    (hfrob_cong : ∀ (P₀ : ((W⁄K)⁄(ℓ.w.adicCompletion K)).toAffine.Point),
      ((W⁄K)⁄(ℓ.w.adicCompletion K)).basePointCoeff P₀ =
        (W⁄K).pointCoeffBaseChange (localization ℓ.w)
          ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q))) →
      ∃ (F : IntermediateField (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)))
        (_ : FiniteDimensional (ℓ.w.adicCompletion K) F)
        (D'_F : (((W⁄K)⁄(ℓ.w.adicCompletion K))⁄F).toAffine.Point),
        letI := Classical.decEq (AlgebraicClosure (ℓ.w.adicCompletion K))
        letI := Classical.decEq F
        letI := finiteIntermediateFieldValuativeRel (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        letI := finiteIntermediateFieldTopology (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        haveI := finiteIntermediateField_isNonarchimedeanLocalField (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        haveI := finiteIntermediateField_valuativeExtension (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        letI := Classical.decEq 𝓀[F]
        let C := (integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
          (residue 𝒪[ℓ.v.adicCompletion k])
        let hW := baseChange_square (k := ℓ.v.adicCompletion k) (F₀ := K)
          (F := ℓ.w.adicCompletion K) W
        haveI : IsIntegral 𝒪[ℓ.w.adicCompletion K] ((W⁄(ℓ.v.adicCompletion k))⁄
            (ℓ.w.adicCompletion K)) :=
          isIntegral_of_valExt (W⁄(ℓ.v.adicCompletion k))
        haveI : IsIntegral 𝒪[ℓ.w.adicCompletion K] ((W⁄K)⁄(ℓ.w.adicCompletion K)) :=
          hW ▸ inferInstance
        haveI : (integralModel 𝒪[ℓ.w.adicCompletion K]
            ((W⁄K)⁄(ℓ.w.adicCompletion K))).IsElliptic :=
          isElliptic_integralModel_of_eq hW
            (isElliptic_integralModel_of_valExt (W⁄(ℓ.v.adicCompletion k)))
        haveI : (integralModel (valuation (ℓ.w.adicCompletion K)).valuationSubring
            ((W⁄K)⁄(ℓ.w.adicCompletion K)).toAffine).IsElliptic :=
          inferInstanceAs ((integralModel 𝒪[ℓ.w.adicCompletion K]
            ((W⁄K)⁄(ℓ.w.adicCompletion K))).IsElliptic)
        haveI := isElliptic_integralModel_of_valExt (M := F) ((W⁄K)⁄(ℓ.w.adicCompletion K))
        let hKw_red := (integralModel_map_residue_congr hW.symm).trans
          (integralModel_map_residue_eq_baseChange ℓ)
        let hCF := integralModel_map_residue_baseChange_tower (M := F)
          ((W⁄K)⁄(ℓ.w.adicCompletion K)) hKw_red
        Affine.Point.map F.val D'_F =
          Affine.Point.map (separableClosure (ℓ.w.adicCompletion K)
            (AlgebraicClosure (ℓ.w.adicCompletion K))).val
            (((W⁄K)⁄(ℓ.w.adicCompletion K)).pointCoeffEquiv.symm
              ((W⁄K).pointCoeffBaseChange (localization ℓ.w)
                ((H.level s).incl (H.partialDerivativePoint s q)))) ∧
        AddEquiv.cast (M := fun V => V.toAffine.Point) hCF
            (Affine.Point.reductionHom (valuation F) D'_F) =
          Affine.Point.mapAlong (algebraMap 𝓀[ℓ.w.adicCompletion K] 𝓀[F])
            (algebraMap 𝓀[ℓ.w.adicCompletion K] 𝓀[F]).injective
            (quadFrob C (AddEquiv.cast (M := fun V => V.toAffine.Point) hKw_red
              (Affine.Point.reductionHom (valuation (ℓ.w.adicCompletion K)) P₀))))
    (hne : locAt W p ℓ (H.kappa hA hm (s.erase q)) ≠ 0) :
    locAt W p ℓ (H.kappa hA hm s) ∉ unramifiedAt W p ℓ := by
  intro hu
  apply hne
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  let C := (integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])
  have hW : (W⁄kv)⁄Kw = (W⁄K)⁄Kw := baseChange_square W
  have : IsIntegral 𝒪[Kw] ((W⁄kv)⁄Kw) := isIntegral_of_valExt (W⁄kv)
  have : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW ▸ inferInstance
  have : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
    isElliptic_integralModel_of_eq hW (isElliptic_integralModel_of_valExt (W⁄kv))
  have : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic)
  have hp_res : (p : 𝓀[Kw]) ≠ 0 := by
    let := HeightOneSpectrum.finitePadicExtension ℓ.w
    set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)
    have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
    have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr ℓ.isKolyvagin.not_dvd
  have hpKw : IsUnit (p : Kw) := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  -- Step 1: `P_{s\q}` is `Kw`-rational, and `locAt ℓ κ_{s\q} = kummerMap P₀`.
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ((W⁄K)⁄Kw).toAffine.Point,
      ((W⁄K)⁄Kw).basePointCoeff P₀ =
        (W⁄K).pointCoeffBaseChange (localization ℓ.w)
          ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q))) :=
    ((W⁄K)⁄Kw).mem_H0_pointCoeff_iff.1 fun g => by
      rw [← (W⁄K).pointCoeffBaseChange_smul,
        (H.level (s.erase q)).smul_incl_of_mem _ (hsplit g)]
  obtain ⟨R', hR'⟩ := exists_nsmul_eq_of_isUnit hm
    ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q)))
  have hloc_eq : locAt W p ℓ (H.kappa hA hm (s.erase q)) =
      ((W⁄K)⁄Kw).kummerMap p hpKw P₀ := by
    change (W⁄K).torsionRes (localization ℓ.w) p (H.kappa hA hm (s.erase q)) = _
    rw [HeegnerSystem.kappa, DescentDatum.kappa_eq_descentClass _ hm hR']
    exact (H.descentDatum hA (s.erase q)).torsionRes_descentClass_eq_kummerMap_of_split
      (localization ℓ.w) hR' hpKw hsplit hP₀
  rw [hloc_eq]
  -- Step 2: inertia lift `g` of `σ_q` gives `Q_s(φ g) = m' • D' y_s - a' • P_{s\q}`.
  obtain ⟨g, hgI, hgres⟩ := hram
  obtain ⟨m', hm'⟩ := H.p_dvd_m q
  obtain ⟨a', ha'⟩ := H.p_dvd_a q
  have hQ_eq := H.Q_eq_of_res_eq_sigma hA s hq hy' hcompat hm'.symm ha'.symm hgres
  -- Step 3: apply (S3) to obtain `D'_F` over a finite `F/Kw`, and form `Q_F`.
  obtain ⟨F, hFfin, D'_F, hDF_val, hDF_red⟩ := hfrob_cong P₀ hP₀
  let : DecidableEq (AlgebraicClosure Kw) := Classical.decEq (AlgebraicClosure Kw)
  let : DecidableEq F := Classical.decEq F
  let := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  let := finiteIntermediateFieldTopology Kw (AlgebraicClosure Kw) F
  have := finiteIntermediateField_isNonarchimedeanLocalField Kw (AlgebraicClosure Kw) F
  have := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  let : DecidableEq 𝓀[F] := Classical.decEq 𝓀[F]
  have := isElliptic_integralModel_of_valExt (M := F) ((W⁄K)⁄Kw)
  let P₀_F : (((W⁄K)⁄Kw)⁄F).toAffine.Point :=
    Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective P₀
  let Q_F : (((W⁄K)⁄Kw)⁄F).toAffine.Point := (m' : ℤ) • D'_F - a' • P₀_F
  have hQF_val : Affine.Point.map F.val Q_F =
      Affine.Point.map (separableClosure Kw (AlgebraicClosure Kw)).val
        (((W⁄K)⁄Kw).pointCoeffEquiv.symm
          ((W⁄K).pointCoeffBaseChange (localization ℓ.w)
            ((H.descentDatum hA s).Q (absoluteGaloisGroupMap (localization ℓ.w) g)))) := by
    dsimp only [Q_F]
    rw [map_sub, map_zsmul, map_zsmul, hDF_val, hQ_eq, map_sub, map_zsmul, map_zsmul, map_sub,
      map_zsmul, map_zsmul, map_sub, map_zsmul, map_zsmul, ← hP₀]
    congr 2
    dsimp only [P₀_F]
    rcases P₀ with _ | ⟨x, y, hxy⟩
    · have h0 : Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective
          (0 : ((W⁄K)⁄Kw).toAffine.Point) = (0 : (((W⁄K)⁄Kw)⁄F).toAffine.Point) := rfl
      rw [← Affine.Point.zero_def, h0, map_zero, map_zero, map_zero, map_zero]
    · have hnsF_pt : (((W⁄K)⁄Kw)⁄F).toAffine.Nonsingular
          (algebraMap Kw F x) (algebraMap Kw F y) :=
        (Affine.map_nonsingular ((W⁄K)⁄Kw).toAffine (algebraMap Kw F).injective x y).mpr hxy
      have hsome : Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective
          (Affine.Point.some x y hxy) =
          Affine.Point.some (W' := (((W⁄K)⁄Kw)⁄F).toAffine)
            (algebraMap Kw F x) (algebraMap Kw F y) hnsF_pt := rfl
      rw [hsome, basePointCoeff_some, AddEquiv.symm_apply_apply, Affine.Point.map_some]
      change Affine.Point.some _ _ _ = Affine.Point.some
        ((separableClosure Kw (AlgebraicClosure Kw)).val
          (algebraMap Kw (SeparableClosure Kw) x))
        ((separableClosure Kw (AlgebraicClosure Kw)).val
          (algebraMap Kw (SeparableClosure Kw) y)) _
      congr 1
  -- Step 4: `κ_s` unramified forces `reductionHom (valuation F) Q_F = 0`.
  obtain ⟨R, hR⟩ := exists_nsmul_eq_of_isUnit hm ((H.level s).incl (H.derivativePoint s))
  have hu' : (W⁄K).torsionRes (localization ℓ.w) p ((H.descentDatum hA s).descentClass hR) ∈
      ((W⁄K)⁄Kw).unramifiedTorsionCohomology p := by
    rw [← DescentDatum.kappa_eq_descentClass _ hm hR]
    exact hu
  have hredQ : Affine.Point.reductionHom (valuation F) Q_F = 0 :=
    (H.descentDatum hA s).reductionHom_Q_eq_zero_of_mem_unramified (localization ℓ.w) hR hp_res
      hu' hgI F Q_F hQF_val
  -- Step 5: descend along `𝓀[Kw] ↪ 𝓀[F]` to `m' • Fr(red P₀) - a' • red P₀ = 0`.
  let hKw_red := (integralModel_map_residue_congr hW.symm).trans
    (integralModel_map_residue_eq_baseChange ℓ)
  let hCF := integralModel_map_residue_baseChange_tower (M := F) ((W⁄K)⁄Kw) hKw_red
  let redP₀ : (C⁄𝓀[Kw]).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] => V.toAffine.Point) hKw_red
      (Affine.Point.reductionHom (valuation Kw) P₀)
  have hDF_red' : AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] => V.toAffine.Point) hCF
      (Affine.Point.reductionHom (valuation F) D'_F) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
        (quadFrob C redP₀) := hDF_red
  have hred_P₀F : AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] => V.toAffine.Point) hCF
      (Affine.Point.reductionHom (valuation F) P₀_F) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F])
        (algebraMap 𝓀[Kw] 𝓀[F]).injective redP₀ :=
    cast_reductionHom_mapAlong (M := F) ((W⁄K)⁄Kw) hKw_red P₀
  have hcombo : (m' : ℤ) • quadFrob C redP₀ - a' • redP₀ = 0 := by
    apply Affine.Point.mapAlong_injective (algebraMap 𝓀[Kw] 𝓀[F])
      (algebraMap 𝓀[Kw] 𝓀[F]).injective
    rw [Affine.Point.mapAlong_zero, sub_eq_add_neg, Affine.Point.mapAlong_add,
      Affine.Point.mapAlong_neg, ← sub_eq_add_neg, Affine.Point.mapAlong_zsmul,
      Affine.Point.mapAlong_zsmul, ← hDF_red', ← hred_P₀F]
    have hQ_cast : AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] => V.toAffine.Point) hCF
        (Affine.Point.reductionHom (valuation F) Q_F) =
      (m' : ℤ) • AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] => V.toAffine.Point) hCF
          (Affine.Point.reductionHom (valuation F) D'_F) -
        a' • AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] => V.toAffine.Point) hCF
          (Affine.Point.reductionHom (valuation F) P₀_F) := by
      dsimp only [Q_F]
      rw [map_sub, map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    change (m' : ℤ) • AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] => V.toAffine.Point)
        hCF (Affine.Point.reductionHom (valuation F) D'_F) -
      a' • AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] => V.toAffine.Point) hCF
        (Affine.Point.reductionHom (valuation F) P₀_F) = 0
    rw [← hQ_cast, hredQ, map_zero]
  -- Step 6: the Frobenius relation forces `red P₀ ∈ p C(𝓀[Kw])` and hence `kummerMap P₀ = 0`.
  have ⟨hne1, hne2⟩ := ℓ.exists_torsion_quadFrob_ne
  have hm'z : (p : ℤ) * (m' : ℤ) = (Nat.card 𝓀[kv] : ℤ) + 1 := by
    rw [← hm_eq]; exact_mod_cast hm'.symm
  have ha'z : (p : ℤ) * a' = C.frobeniusTrace := by rw [← ha_eq, ha']
  obtain ⟨yred, hyred⟩ := exists_nsmul_eq_of_quadFrob_combo C
    ℓ.isKolyvagin.inertiaDegree_eq hp2 hp_res hm'z ha'z hne1 hne2 hcombo
  -- Transport `p • yred = redP₀` back to `(W⁄K)⁄Kw` and lift via kernel divisibility.
  have hred_div :
      letI : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).IsElliptic :=
        inferInstanceAs ((integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic)
      ∃ y, p • y = Affine.Point.reductionHom (valuation Kw) P₀ := by
    refine ⟨(AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] => V.toAffine.Point)
      hKw_red).symm yred, ?_⟩
    apply (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] => V.toAffine.Point)
      hKw_red).injective
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    exact hyred
  exact kummerMap_eq_zero_of_reductionHom_mem_nsmul ((W⁄K)⁄Kw) hp_res hpKw hred_div

end FiniteSingularStep

section Assembly

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] [DecidableEq K] (σ₀ : K →ₐ[k] SeparableClosure k)
  {W : WeierstrassCurve k} [W.IsElliptic] {p : ℕ} [Fact p.Prime]

/-- **Full Layer B assembly into `IsKolyvaginFamily`**: a Heegner system over the Kolyvagin places
away from `B₁`, together with conjugation data (B5), local conditions (B6), finite-singular
conditions (B7), and `y_K ∉ p E(K)` (B8), forms an `IsKolyvaginFamily`. -/
theorem HeegnerSystem.isKolyvaginFamily {B₁ : Set (HeightOneSpectrum (𝓞 k))}
    [DecidableEq (KolyvaginPlaceAway K W p B₁)]
    {Γ : Finset (KolyvaginPlaceAway K W p B₁) → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset (KolyvaginPlaceAway K W p B₁) → Type*}
    [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem (W⁄K) p (KolyvaginPlaceAway K W p B₁) Γ A)
    (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0) (hm : IsUnit (p : K))
    {τ : AbsoluteGaloisGroup k} {ε : ℤ} (hε : ε * ε = 1) (C : HeegnerConj σ₀ H τ ε)
    (hyK : ∀ (yK : (W⁄K).toAffine.Point),
      (W⁄K).basePointCoeff yK = (H.level ∅).incl (H.derivativePoint ∅) →
      ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK)
    (hsel₂ : ∀ ℓ : KolyvaginPlaceAway K W p B₁,
      IsSelmerAway (W⁄K) p {ℓ.1.w} (H.kappa hA hm {ℓ}))
    (hsel₃ : ∀ ℓ₁ ℓ₂ : KolyvaginPlaceAway K W p B₁, ℓ₁ ≠ ℓ₂ →
      IsSelmerAway (W⁄K) p {ℓ₁.1.w, ℓ₂.1.w} (H.kappa hA hm {ℓ₁, ℓ₂}))
    (hsing₂ : ∀ ℓ : KolyvaginPlaceAway K W p B₁,
      locAt W p ℓ.1 (H.kappa hA hm ∅) ≠ 0 →
      locAt W p ℓ.1 (H.kappa hA hm {ℓ}) ∉ unramifiedAt W p ℓ.1)
    (hsing₃ : ∀ ℓ₁ ℓ₂ : KolyvaginPlaceAway K W p B₁, ℓ₁ ≠ ℓ₂ →
      locAt W p ℓ₂.1 (H.kappa hA hm {ℓ₁}) ≠ 0 →
      locAt W p ℓ₂.1 (H.kappa hA hm {ℓ₁, ℓ₂}) ∉ unramifiedAt W p ℓ₂.1) :
    IsKolyvaginFamily σ₀ τ B₁ (ε : ZMod p) (H.kappa hA hm ∅)
      (fun ℓ => H.kappa hA hm {ℓ})
      (fun ℓ₁ ℓ₂ => if ℓ₁ = ℓ₂ then 0 else H.kappa hA hm {ℓ₁, ℓ₂}) where
  ε_mul_ε := by rw [← Int.cast_mul, hε, Int.cast_one]
  κ₁_mem := H.kappa_empty_mem_selmerSpace (W⁄K) hA hm
  κ₁_ne_zero := by
    obtain ⟨yK, hyK_eq⟩ := H.exists_basePointCoeff_eq
    exact (H.kappa_empty_ne_zero_iff hA hm hyK_eq).mpr (hyK yK hyK_eq)
  selmerAway₂ := hsel₂
  selmerAway₃ ℓ₁ ℓ₂ := by
    by_cases h : ℓ₁ = ℓ₂
    · simp only [h, ↓reduceIte]
      intro v _
      simp only [toPointH1, map_zero]
    · simp only [h, ↓reduceIte]
      exact hsel₃ ℓ₁ ℓ₂ h
  map_κ₁ := by
    change galoisConj k K σ₀ W p τ (H.kappa hA hm ∅) = (ε : ZMod p) • H.kappa hA hm ∅
    rw [C.galoisConj_kappa hA hm ∅, Finset.card_empty, pow_zero, mul_one, Int.cast_smul_eq_zsmul]
  map_κ₂ ℓ := by
    change galoisConj k K σ₀ W p τ (H.kappa hA hm {ℓ}) =
      (-(ε : ZMod p)) • H.kappa hA hm {ℓ}
    rw [C.galoisConj_kappa hA hm {ℓ}, Finset.card_singleton, pow_one, mul_neg, mul_one,
      ← Int.cast_neg, Int.cast_smul_eq_zsmul]
  map_κ₃ ℓ₁ ℓ₂ := by
    by_cases h : ℓ₁ = ℓ₂
    · simp only [h, ↓reduceIte, map_zero, smul_zero]
    · simp only [h, ↓reduceIte]
      change galoisConj k K σ₀ W p τ (H.kappa hA hm {ℓ₁, ℓ₂}) =
        (ε : ZMod p) • H.kappa hA hm {ℓ₁, ℓ₂}
      rw [C.galoisConj_kappa hA hm {ℓ₁, ℓ₂}, Finset.card_pair h]
      norm_num
      rw [Int.cast_smul_eq_zsmul]
  sing₂ := hsing₂
  sing₃ ℓ₁ ℓ₂ hne hloc := by
    simp only [hne, ↓reduceIte]
    exact hsing₃ ℓ₁ ℓ₂ hne hloc

/-- **Theorem (Kolyvagin's Selmer bound from a Heegner system — Layer A + Layer B)**:
under the hypotheses of Theorem B (`SelmerSystem.lean`) and a Heegner system satisfying B5–B8,
`Sel_p(E/K) = 𝔽_p · κ_∅`. -/
theorem HeegnerSystem.selmerSpace_eq_span (hK : Module.finrank k K = 2) (hp2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) {τ : AbsoluteGaloisGroup k}
    (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup)
    (hτ2 : ∀ P : W.TorsionCoeff p, τ • τ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P)
    {B₁ : Set (HeightOneSpectrum (𝓞 k))} (hB₁ : B₁.Finite)
    [DecidableEq (KolyvaginPlaceAway K W p B₁)]
    {Γ : Finset (KolyvaginPlaceAway K W p B₁) → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset (KolyvaginPlaceAway K W p B₁) → Type*}
    [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem (W⁄K) p (KolyvaginPlaceAway K W p B₁) Γ A)
    (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0) (hm : IsUnit (p : K))
    {ε : ℤ} (hε : ε * ε = 1) (C : HeegnerConj σ₀ H τ ε)
    (hyK : ∀ (yK : (W⁄K).toAffine.Point),
      (W⁄K).basePointCoeff yK = (H.level ∅).incl (H.derivativePoint ∅) →
      ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK)
    (hsel₂ : ∀ ℓ : KolyvaginPlaceAway K W p B₁,
      IsSelmerAway (W⁄K) p {ℓ.1.w} (H.kappa hA hm {ℓ}))
    (hsel₃ : ∀ ℓ₁ ℓ₂ : KolyvaginPlaceAway K W p B₁, ℓ₁ ≠ ℓ₂ →
      IsSelmerAway (W⁄K) p {ℓ₁.1.w, ℓ₂.1.w} (H.kappa hA hm {ℓ₁, ℓ₂}))
    (hsing₂ : ∀ ℓ : KolyvaginPlaceAway K W p B₁,
      locAt W p ℓ.1 (H.kappa hA hm ∅) ≠ 0 →
      locAt W p ℓ.1 (H.kappa hA hm {ℓ}) ∉ unramifiedAt W p ℓ.1)
    (hsing₃ : ∀ ℓ₁ ℓ₂ : KolyvaginPlaceAway K W p B₁, ℓ₁ ≠ ℓ₂ →
      locAt W p ℓ₂.1 (H.kappa hA hm {ℓ₁}) ≠ 0 →
      locAt W p ℓ₂.1 (H.kappa hA hm {ℓ₁, ℓ₂}) ∉ unramifiedAt W p ℓ₂.1) :
    selmerSpace (W⁄K) p = Submodule.span (ZMod p) {H.kappa hA hm ∅} :=
  selmerSpace_eq_span_of_isKolyvaginFamily σ₀ hK hp2 hρ hτ hτ2 hτne hB₁
    (H.isKolyvaginFamily σ₀ hA hm hε C hyK hsel₂ hsel₃ hsing₂ hsing₃)

end Assembly

end TauTrack.Kolyvagin
