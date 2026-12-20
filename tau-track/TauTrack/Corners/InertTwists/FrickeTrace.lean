/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.HalfOrbit

/-!
# Keep the exact cusp translation on every orbit

Refine ChartConj.conj_point, retaining the specified rational point. The
Hilbert trace sees the class number times that translation.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain ComplexConjugate
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open scoped MatrixGroups Manifold
open TauTrack.HeegnerDenom

namespace CMChart

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  (B : CMChart N W)
  {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)


def atCusp (T : W.toAffine.Point) : Prop :=
  ∀ τ : ℍ, B.pointC (TauTrack.HeegnerBridge.fricke N τ) =
    (-1 : ℤ) • B.pointC τ + ratPointC W T

variable [IsGalois ℚ K]

theorem conj_exact (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf)
    {T : W.toAffine.Point} (hB : B.atCusp T) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
    (hj : conj (jPic K hK ψ f 1) = jPic K hK ψ f 1)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {τc : AbsoluteGaloisGroup ℚ}
    (hτc : IsComplexConj σ₀ ψ τc) :
      conjPoint ℚ K σ₀ W τc
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl (B.point hK ψ H f hNf hunit hnd 1)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl
        ((-1 : ℤ) • AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f)
          (starPreimage hK ψ f (H.cls' hK f hNf))) • B.point hK ψ H f hNf hunit hnd 1 + ratPointAt W K _ T) := by
  have hτs := heegnerTau_spec hK ψ H f hNf 1
  have hτK := not_mem_fixingSubgroup_of_isComplexConj σ₀ ψ hτc
  have h1 := isHeegnerPoint_J_smul hK H f hτc hτK hmul hNf hj hτs
  have hmul' : H.swap.𝔫 * H.swap.𝔫' = Ideal.span {(N : 𝓞 K)} := by
    rw [← hmul, mul_comm]; rfl
  have h2 := isHeegnerPoint_fricke hK ψ H.swap f hmul' hNf _ h1
  rw [mul_one] at h2
  have h2' : IsHeegnerPoint hK ψ H f hNf (H.cls' hK f hNf)
      (TauTrack.HeegnerBridge.fricke N (UpperHalfPlane.J • heegnerTau hK ψ H f hNf 1)) := h2
  apply mapPointCoeffToC_injective W K ψ
  rw [mapPointCoeffToC_conjPoint W hτc, mapPointCoeffToC_incl, mapPointCoeffToC_incl,
    B.map_complex hK ψ H f hNf hunit hnd 1 hτs, ← B.pointC_J, map_add, map_zsmul,
    B.artin, star_starPreimage, B.map_complex hK ψ H f hNf hunit hnd _ h2',
    mapPointToC_ratPointAt]
  have h := hB (TauTrack.HeegnerBridge.fricke N
    (UpperHalfPlane.J • heegnerTau hK ψ H f hNf 1))
  rwa [fricke_fricke] at h

end CMChart

variable {K : Type} [Field K] [NumberField K]

abbrev ClassGal (K : Type) [Field K] [NumberField K] (f : ℕ) [NeZero f] :=
  AbelianGal K (ringClassFieldOf K f)

noncomputable abbrev classFintype (K : Type) [Field K] [NumberField K] (f : ℕ) [NeZero f] :
    Fintype (ClassGal K f) := by
  letI : Finite (ClassGal K f) := Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  exact Fintype.ofFinite _

variable {E : WeierstrassCurve ℚ} {f : ℕ} [NeZero f]

def cmOrbit (P : ((E⁄K)⁄(ringClassFieldOf K f)).toAffine.Point) (a : ClassGal K f) :=
  (abelianGaloisLevel (E⁄K) (ringClassFieldOf K f)).incl (a • P)

def cuspLift (E : WeierstrassCurve ℚ) (K : Type) [Field K] [NumberField K]
    (f : ℕ) [NeZero f] : E.toAffine.Point →+ (E⁄K).PointCoeff :=
  (abelianGaloisLevel (E⁄K) (ringClassFieldOf K f)).incl.comp
    (AddMonoidHom.mk' (ratPointAt E K (ringClassFieldOf K f)) (Affine.Point.mapAlong_add _ _))

theorem cuspLift_injective : Function.Injective (cuspLift E K f) :=
  (abelianGaloisLevel (E⁄K) (ringClassFieldOf K f)).incl_injective.comp
    (Affine.Point.mapAlong_injective _ (RingHom.injective _))

theorem cuspLift_eq (ψ : SeparableClosure K →+* ℂ) (T : E.toAffine.Point) :
    cuspLift E K f T = cuspLift E K 1 T := by
  apply mapPointCoeffToC_injective E K ψ
  have he (g : ℕ) [NeZero g] : mapPointCoeffToC E K ψ (cuspLift E K g T) = ratPointC E T := by
    change mapPointCoeffToC E K ψ ((abelianGaloisLevel (E⁄K) (ringClassFieldOf K g)).incl
      (ratPointAt E K _ T)) = _
    rw [mapPointCoeffToC_incl, mapPointToC_ratPointAt]
  rw [he, he]

namespace ReadySource
variable [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  {A : ℤ}
  (D : ReadySource hK hd N q E W)

def orbit (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) : ClassGal K f → (E⁄K).PointCoeff :=
  cmOrbit (E := E) (cmPoint hK hd D.B D.ψ D.H D.hN1 D.hnd1 f hf)

def artin (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) : ClassGal K f :=
  AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f)
    (starPreimage hK D.ψ f (D.H.cls' hK f hf)))

def reflection (σ : K →ₐ[ℚ] SeparableClosure ℚ) :=
  conjPoint ℚ K σ E (complexConj σ D.ψ)

theorem reflect_orbit {T : E.toAffine.Point} (hc : D.B.atCusp T)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) (i : ClassGal K f) :
    D.reflection σ (D.orbit f hf i) =
      -D.orbit f hf (i⁻¹ * D.artin f hf) + cuspLift E K 1 T := by
  have ht := D.B.conj_exact hK D.ψ D.H f hf (Or.inr hd)
    (cls_ne_cls'_of_one hK D.H D.hN1 D.hnd1 f hf) hc
    (level_product hK D.H D.hnd1) (conj_jPic_one hK D.ψ f) (isComplexConj_complexConj σ D.ψ)
  have he := conj_incl_smul hK E (complexConj_not_mem_fixingSubgroup σ D.ψ) ht i
  rw [neg_one_zsmul, smul_add, smul_neg, ← mul_smul, smul_ratPointAt, map_add, map_neg] at he
  rw [← cuspLift_eq (f := f) D.ψ]
  exact he

local instance (f : ℕ) [NeZero f] : Fintype (ClassGal K f) := classFintype K f

def lower := ∑ i, D.orbit 1 D.hN1 i

theorem reflect_lower {T : E.toAffine.Point} (hc : D.B.atCusp T)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) :
    D.reflection σ D.lower = -D.lower + (Nat.card (ClassGal K 1) : ℤ) • cuspLift E K 1 T := by
  rw [lower, map_sum]
  simp_rw [D.reflect_orbit hc σ]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  congr 2
  exact Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulRight (D.artin 1 D.hN1))) _ _ fun _ => rfl

end ReadySource

end TauTrack.Corners.InertTwists
