module

public import TauTrack.HeegnerBridge.System
public import TauTrack.HeegnerBridge.CMConj
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.CategoryTheory.Exact.Equivalence
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauCeti.Topology.PathComponent
import all TauTrack.BSDLadder.NewformHalfDiff
import all TauTrack.Heegner.CMPoints
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.HeegnerBridge.Bridge
import all TauTrack.HeegnerBridge.CMConj
import all TauTrack.HeegnerBridge.CMValues
import all TauTrack.HeegnerBridge.Heegner
import all TauTrack.HeegnerBridge.Points
import all TauTrack.HeegnerBridge.System
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.HeegnerBridge.Transport
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.DescentConj
import all TauTrack.Kolyvagin.KolyvaginSystem
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RingClassDihedral
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S51.ProductEndomorphisms
import all TauTrack.S54.Gauss32
import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On

/-!
# Condition (S4) of the Heegner system of a modular bridge

Let `B : ModularBridge N W` be a modular bridge, `P(τ) = (x(τ), y(τ)) ∈ W(ℂ)` its complex point.
The one input of this file beyond the bridge is the **Fricke relation** of the parametrisation
(`ModularBridge.FrickeRelation B ε`):

  `P(w_N τ) = ε • P(τ) + T₀` for every `τ ∈ ℍ`, with `T₀` (the image of) a rational torsion point.

For the modular parametrisation `φ : X₀(N) → E` of an optimal curve this holds with `ε = w`, `w`
the Atkin–Lehner eigenvalue of the newform (`f ∣₂ W_N = w·f`), and `T₀ = φ(0)` the image of the cusp `0`, a rational
torsion point (Manin–Drinfeld).

**Complex conjugation on points.** For `τ_c ∈ G_ℚ` complex conjugation for `ψ`
(`IsComplexConj σ₀ ψ τ_c`), the action `conjPoint ℚ K σ₀ W τ_c` on `E(Kˢ)` becomes complex
conjugation of coordinates on `W(ℂ)` (`mapPointCoeffToC_conjPoint`), and the complex point of the
bridge satisfies `P(−τ̄) = conj P(τ)` (`ModularBridge.pointC_J_smul`, from `IsGamma0Fn.apply_J_smul`).

**(S4).** Let `τ_s` be a Heegner point of the trivial class of conductor `f_s`, `conj j(1) = j(u_s)`.
Then `−τ̄_s` is a Heegner point for `(𝔫', u_s)` (`isHeegnerPoint_J_smul`), `w_N(−τ̄_s)` one for
`(𝔫, [𝔫'] u_s)` (`isHeegnerPoint_fricke`), and

  `conj y_s = P(−τ̄_s) = ε • P(w_N(−τ̄_s)) + T₀ = ε • σ'_s y_s + t_s`,

with `σ'_s` the Artin automorphism carrying the trivial class to `[𝔫'] u_s` and `t_s` the image of
`T₀` in `W(K[f_s])` (`conj_systemPoint`). This is the field `conj_y` of
`RingClassHeegnerPoints`, with `τ₀ = complexConj σ₀ ψ`.

**The system.** `ringClassHeegnerPointsOfFricke` assembles `RingClassHeegnerPoints` from a bridge
with its Fricke relation and Hecke relations; its only argument that is a field of the structure is
the Frobenius congruence (S3), `hfrob`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices ComplexConjugate
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open IsDedekindDomain
open scoped MatrixGroups Manifold

noncomputable section

namespace TauTrack.HeegnerBridge

/-! ## Rational points and complex conjugation on `W(ℂ)` -/

section Points

variable (W : WeierstrassCurve ℚ)

/-- Complex conjugation of coordinates on `W(ℂ)`. -/
def conjPointC : (W⁄ℂ).toAffine.Point →+ (W⁄ℂ).toAffine.Point :=
  letI := Classical.decEq ℂ
  Affine.Point.map (W' := W.toAffine) (starRingEnd ℂ).toRatAlgHom

theorem conjPointC_some {x y : ℂ} (h : (W⁄ℂ).toAffine.Nonsingular x y) :
    conjPointC W (.some x y h) = .some (conj x) (conj y)
      ((W.toAffine.baseChange_nonsingular (f := (starRingEnd ℂ).toRatAlgHom)
        (RingHom.injective _) x y).mpr h) := by
  let _ := Classical.decEq ℂ
  rw [conjPointC, Affine.Point.map_some]
  rfl

/-- The image of a rational point in `W(ℂ)`. -/
def ratPointC (T : W.toAffine.Point) : (W⁄ℂ).toAffine.Point :=
  Affine.Point.mapAlong (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective T

/-- The image of a rational point in `((W⁄K)⁄L)(L)`. -/
def ratPointAt (K L : Type*) [Field K] [Algebra ℚ K] [Field L] [Algebra K L]
    (T : W.toAffine.Point) : ((W⁄K)⁄L).toAffine.Point :=
  Affine.Point.mapAlong ((algebraMap K L).comp (algebraMap ℚ K)) (RingHom.injective _) T

theorem isOfFinAddOrder_ratPointAt (K L : Type*) [Field K] [Algebra ℚ K] [Field L] [Algebra K L]
    [DecidableEq L] {T : W.toAffine.Point} (hT : IsOfFinAddOrder T) :
    IsOfFinAddOrder (ratPointAt W K L T) := by
  let φ : W.toAffine.Point →+ ((W⁄K)⁄L).toAffine.Point :=
    AddMonoidHom.mk' (Affine.Point.mapAlong ((algebraMap K L).comp (algebraMap ℚ K))
      (RingHom.injective _)) (Affine.Point.mapAlong_add _ _)
  obtain ⟨n, hn, hnT⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
  change n • φ T = 0
  rw [← map_nsmul, hnT, map_zero]

theorem mapPointToC_ratPointAt (K L : Type*) [Field K] [Algebra ℚ K] [Field L] [DecidableEq L]
    [Algebra K L] (φ : L →+* ℂ) (T : W.toAffine.Point) :
    mapPointToC W K L φ (ratPointAt W K L T) = ratPointC W T := by
  cases T with
  | zero =>
    let _ := Classical.decEq ℂ
    change mapPointToC W K L φ 0 = Affine.Point.mapAlong (algebraMap ℚ ℂ) _ 0
    rw [map_zero, Affine.Point.mapAlong_zero]
    rfl
  | some x y h =>
    have hns : ((W⁄K)⁄L).toAffine.Nonsingular ((algebraMap K L) (algebraMap ℚ K x))
        ((algebraMap K L) (algebraMap ℚ K y)) :=
      (Affine.map_nonsingular W.toAffine (RingHom.injective ((algebraMap K L).comp
        (algebraMap ℚ K))) x y).mpr h
    have e1 : ratPointAt W K L (.some x y h) = .some _ _ hns := by
      rw [ratPointAt, Affine.Point.mapAlong_some]
      rfl
    rw [e1]
    obtain ⟨h', e2⟩ := mapPointToC_some W K L φ hns
    rw [e2, ratPointC, Affine.Point.mapAlong_some]
    have hc : ∀ r : ℚ, φ ((algebraMap K L) ((algebraMap ℚ K) r)) = algebraMap ℚ ℂ r := fun r ↦ by
      rw [eq_ratCast (algebraMap ℚ K), map_ratCast, map_ratCast, eq_ratCast (algebraMap ℚ ℂ)]
    congr 1 <;> exact hc _

end Points

/-! ## Complex conjugation and the transport to `W(ℂ)` -/

section Conj

variable (W : WeierstrassCurve ℚ) {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {ψ : SeparableClosure K →+* ℂ}

omit [IsGalois ℚ K] in
theorem psi_sepEquiv {τ : AbsoluteGaloisGroup ℚ} (hτ : IsComplexConj σ₀ ψ τ)
    (z : SeparableClosure ℚ) :
    ψ (sepEquiv ℚ K σ₀ (τ z)) = conj (ψ (sepEquiv ℚ K σ₀ z)) := by
  have h := hτ z
  simp only [sepEmbQ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
  simpa only [sepEquiv, separableClosureAlgEquiv_apply] using h

omit [IsGalois ℚ K] in
/-- **Complex conjugation on `E(Kˢ)` is complex conjugation on `W(ℂ)`**: for `τ` complex
conjugation for `ψ`, `ψ(τ P) = conj ψ(P)`. -/
theorem mapPointCoeffToC_conjPoint {τ : AbsoluteGaloisGroup ℚ} (hτ : IsComplexConj σ₀ ψ τ)
    (P : (W⁄K).PointCoeff) :
    mapPointCoeffToC W K ψ (conjPoint ℚ K σ₀ W τ P) =
      conjPointC W (mapPointCoeffToC W K ψ P) := by
  let _ := Classical.decEq (AlgebraicClosure K)
  let _ := Classical.decEq (AlgebraicClosure ℚ)
  let _ := Classical.decEq ℂ
  obtain ⟨Q, rfl⟩ := (pointEquiv ℚ K σ₀ W).surjective P
  obtain ⟨R, rfl⟩ := W.pointCoeffEquiv.surjective Q
  cases R with
  | zero =>
    change mapPointCoeffToC W K ψ
        (conjPoint ℚ K σ₀ W τ (pointEquiv ℚ K σ₀ W (W.pointCoeffEquiv 0))) =
      conjPointC W (mapPointCoeffToC W K ψ (pointEquiv ℚ K σ₀ W (W.pointCoeffEquiv 0)))
    rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | some x y hns =>
    rw [conjPoint, conjCoeff_apply, AddEquiv.symm_apply_apply, smul_pointCoeffEquiv]
    change mapPointCoeffToC W K ψ
        (W.pointCoeffBaseChange (sepEquiv ℚ K σ₀ : _ →ₐ[ℚ] _)
          (W.pointCoeffEquiv (Affine.Point.map τ.toAlgHom (.some x y hns)))) =
      conjPointC W (mapPointCoeffToC W K ψ
          (W.pointCoeffBaseChange (sepEquiv ℚ K σ₀ : _ →ₐ[ℚ] _)
            (W.pointCoeffEquiv (.some x y hns))))
    rw [Affine.Point.map_some, pointCoeffBaseChange_pointCoeffEquiv_some,
      pointCoeffBaseChange_pointCoeffEquiv_some, mapPointCoeffToC, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply]
    obtain ⟨h1, e1⟩ := mapPointToC_some W K (SeparableClosure K) ψ
      (W.nonsingular_baseChange_separableClosure
        (sepEquiv ℚ K σ₀).toAlgHom
        ((Affine.baseChange_nonsingular W (f := τ.toAlgHom) (RingHom.injective _) x y).mpr hns))
    obtain ⟨h2, e2⟩ := mapPointToC_some W K (SeparableClosure K) ψ
      (W.nonsingular_baseChange_separableClosure
        (sepEquiv ℚ K σ₀).toAlgHom hns)
    rw [e1, e2, conjPointC_some]
    congr 1
    · exact psi_sepEquiv hτ x
    · exact psi_sepEquiv hτ y

end Conj

/-! ## The Fricke relation of a bridge -/

section Fricke

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  (B : ModularBridge N W)

omit [Fact N.Prime] in
/-- **The complex point of a bridge commutes with complex conjugation**: `P(−τ̄) = conj P(τ)`. -/
theorem ModularBridge.pointC_J_smul (τ : ℍ) :
    B.pointC (UpperHalfPlane.J • τ) = conjPointC W (B.pointC τ) := by
  rw [ModularBridge.pointC, ModularBridge.pointC, conjPointC_some]
  congr 1
  · exact B.hx.apply_J_smul τ
  · exact B.hy.apply_J_smul τ

/-- **The Fricke relation of a modular bridge**: `P(w_N τ) = ε • P(τ) + T₀` on `W(ℂ)`, with `T₀`
the image of a rational torsion point. For the modular parametrisation of an optimal curve,
`ε = w` with `w` the Atkin–Lehner eigenvalue of the newform, and `T₀` is the image of the cusp
`0`. -/
structure ModularBridge.FrickeRelation (ε : ℤ) where
  /-- The rational point `T₀`, image of the cusp `0`. -/
  T₀ : W.toAffine.Point
  isOfFinAddOrder_T₀ : IsOfFinAddOrder T₀
  /-- `P(w_N τ) = ε • P(τ) + T₀`. -/
  pointC_fricke : ∀ τ : ℍ, B.pointC (fricke N τ) = ε • B.pointC τ + ratPointC W T₀

omit [Fact N.Prime] in
/-- The Fricke relation read backwards: `P(τ) = ε • P(w_N τ) + T₀`. -/
theorem ModularBridge.FrickeRelation.pointC_eq {B : ModularBridge N W} {ε : ℤ}
    (F : B.FrickeRelation ε) (τ : ℍ) :
    B.pointC τ = ε • B.pointC (fricke N τ) + ratPointC W F.T₀ := by
  have h := F.pointC_fricke (fricke N τ)
  rwa [fricke_fricke] at h

end Fricke

/-! ## (S4) for the system over the Kolyvagin conductors -/

section System

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2)
  (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
  {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
  {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
  {N : ℕ} [Fact N.Prime] [NeZero N] (B : ModularBridge N W)
  (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)

/-- The class `u_s` with `conj j(1) = j(u_s)` in `Pic(O_{f_s})`. -/
def conjClass (s : Finset (KolyvaginPlaceAway K W p B₁)) : Pic (intAddMulOrder K (kolyvaginConductor s)) :=
  (exists_conj_jPic hK ψ (kolyvaginConductor s) 1).choose

omit [IsGalois ℚ K] [DecidableEq K] [W.IsElliptic] in
theorem conj_jPic_one_eq (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    conj (jPic K hK ψ (kolyvaginConductor s) 1) =
      jPic K hK ψ (kolyvaginConductor s) (conjClass hK ψ s) :=
  (exists_conj_jPic hK ψ (kolyvaginConductor s) 1).choose_spec

/-- The element `g` of `Pic(O_f)` with `g ⋆ 1 = c`. -/
def starPreimage (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) : Pic (intAddMulOrder K f) :=
  if cmSign K hK ψ f then c else c⁻¹

omit [IsGalois ℚ K] [DecidableEq K] in
theorem star_starPreimage (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    RatExpr.star hK ψ f (starPreimage hK ψ f c) 1 = c := by
  unfold RatExpr.star starPreimage
  split_ifs <;> simp

/-- The Galois element `σ'_s` of (S4): the Artin automorphism carrying the trivial class to
`[𝔫'] u_s`. -/
def conjSigma (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)) :=
  AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K (kolyvaginConductor s))
    (starPreimage hK ψ (kolyvaginConductor s)
      (H.cls' hK (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK H s) *
        conjClass hK ψ s)))

/-- The torsion point `t_s ∈ W(K[f_s])` of (S4): the image of `T₀`. -/
def conjTorsion (T₀ : W.toAffine.Point) (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point :=
  ratPointAt W K (ringClassFieldOf K (kolyvaginConductor s)) T₀

omit [DecidableEq K] in
open scoped Classical in
/-- **(S4) for the Heegner points of a modular bridge**: with `τ_c` complex conjugation for `ψ`,

  `τ_c y_s = ε • σ'_s y_s + t_s`,

where `σ'_s = conjSigma …` and `t_s` is the image of the rational torsion point `T₀` of the
Fricke relation. -/
theorem conj_systemPoint {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {τc : AbsoluteGaloisGroup ℚ}
    (hτc : IsComplexConj σ₀ ψ τc) (hτK : τc ∉ σ₀.fieldRange.fixingSubgroup)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) {ε : ℤ} (F : B.FrickeRelation ε)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) :
    conjPoint ℚ K σ₀ W τc
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
          (systemPoint hK hdiscr B ψ H hN1 hnd1 s)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
        (ε • conjSigma hK ψ H s • systemPoint hK hdiscr B ψ H hN1 hnd1 s +
          conjTorsion F.T₀ s) := by
  have hNf := not_dvd_kolyvaginConductor hK H s
  have hnd := cls_ne_cls'_of_one hK H hN1 hnd1 (kolyvaginConductor s) hNf
  have hτs := heegnerTau_spec hK ψ H (kolyvaginConductor s) hNf 1
  -- `−τ̄_s` is a Heegner point for `(𝔫', u_s)`
  have h1 := isHeegnerPoint_J_smul hK H (kolyvaginConductor s) hτc hτK hmul hNf
    (conj_jPic_one_eq hK ψ s) hτs
  -- `w_N(−τ̄_s)` is a Heegner point for `(𝔫, [𝔫'] u_s)`
  have hmul' : H.swap.𝔫 * H.swap.𝔫' = Ideal.span {(N : 𝓞 K)} := by
    rw [← hmul, mul_comm]; rfl
  have h2 := isHeegnerPoint_fricke hK ψ H.swap (kolyvaginConductor s) hmul' hNf _ h1
  have h2' : IsHeegnerPoint hK ψ H (kolyvaginConductor s) hNf
      (H.cls' hK (kolyvaginConductor s) hNf * conjClass hK ψ s)
      (fricke N (UpperHalfPlane.J • heegnerTau hK ψ H (kolyvaginConductor s) hNf 1)) := h2
  -- the two sides in `W(ℂ)`
  have hL : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
      (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
      (systemPoint hK hdiscr B ψ H hN1 hnd1 s) =
      B.pointC (heegnerTau hK ψ H (kolyvaginConductor s) hNf 1) :=
    mapPointToC_point B hK ψ H _ hNf (Or.inr hdiscr) hnd 1 hτs
  have hσ : conjSigma hK ψ H s • systemPoint hK hdiscr B ψ H hN1 hnd1 s =
      B.point hK ψ H (kolyvaginConductor s) hNf (Or.inr hdiscr) hnd
        (H.cls' hK (kolyvaginConductor s) hNf * conjClass hK ψ s) := by
    rw [conjSigma, systemPoint, artin_smul_point' B hK ψ H _ hNf (Or.inr hdiscr) hnd,
      star_starPreimage]
  have hR : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
      (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
      (conjSigma hK ψ H s • systemPoint hK hdiscr B ψ H hN1 hnd1 s) =
      B.pointC (fricke N (UpperHalfPlane.J • heegnerTau hK ψ H (kolyvaginConductor s) hNf 1)) := by
    rw [hσ]
    exact mapPointToC_point B hK ψ H _ hNf (Or.inr hdiscr) hnd _ h2'
  have hT : mapPointToC W K (ringClassFieldOf K (kolyvaginConductor s))
      (ψ.comp (ringClassFieldOf K (kolyvaginConductor s)).val.toRingHom)
      (conjTorsion F.T₀ s) = ratPointC W F.T₀ :=
    mapPointToC_ratPointAt W K _ _ F.T₀
  apply mapPointCoeffToC_injective W K ψ
  rw [mapPointCoeffToC_conjPoint W hτc, mapPointCoeffToC_incl, mapPointCoeffToC_incl, hL,
    ← B.pointC_J_smul, map_add, map_zsmul, hR, hT]
  exact F.pointC_eq _

omit [DecidableEq K] [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] in
open scoped Classical in
theorem isOfFinAddOrder_conjTorsion {T₀ : W.toAffine.Point} (hT : IsOfFinAddOrder T₀)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) : IsOfFinAddOrder (conjTorsion T₀ s) := by
  exact isOfFinAddOrder_ratPointAt W K _ hT

open scoped Classical in
/-- **A ring class Heegner system from a modular bridge with its Fricke relation.** The points
`y_s`, the base point `y_K` and the conditions (S1), (S2), (S4), (S5) are proved from the bridge
`B`, the Hecke relations `hHecke` (Eichler–Shimura) and the Fricke relation `F`, with
`τ₀ = complexConj σ₀ ψ`. The only argument that is a field of `RingClassHeegnerPoints` is the
Frobenius congruence (S3), `hfrob`. -/
def ringClassHeegnerPointsOfFricke (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v) (ε : ℤ)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • B.pointC τ)
    (F : B.FrickeRelation ε)
    (hfrob : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)) (_ : s.card ≤ 2)
      (q : KolyvaginPlaceAway K W p B₁), q ∈ s →
      ∀ (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))),
      ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
          (γ • systemPoint hK hdiscr B ψ H hN1 hnd1 s) =
        ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
          (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
          (abelianGalProj
            (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
              systemPoint hK hdiscr B ψ H hN1 hnd1 (s.erase q))) :
    RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε
      (heegnerYK hK hdiscr B ψ H p B₁ hN1 hnd1) :=
  ringClassHeegnerPointsOf hK hdiscr B ψ H σ₀ hgood ε hN1 hnd1 hHecke hfrob
    (complexConj σ₀ ψ) (complexConj_not_mem_fixingSubgroup σ₀ ψ)
    (conjSigma hK ψ H) (conjTorsion F.T₀)
    (isOfFinAddOrder_conjTorsion F.isOfFinAddOrder_T₀)
    (conj_systemPoint hK hdiscr B ψ H (isComplexConj_complexConj σ₀ ψ)
      (complexConj_not_mem_fixingSubgroup σ₀ ψ) hmul F hN1 hnd1)

end System

end TauTrack.HeegnerBridge
