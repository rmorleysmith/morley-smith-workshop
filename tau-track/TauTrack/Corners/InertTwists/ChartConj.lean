/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrimeModels

/-!
# Conjugation of the original CM point at arbitrary conductor

Adapt HeegnerBridge.SystemConj and HeegnerDenom.SystemDenom. Reality of
the principal j-value makes the translate explicit. It is the Artin class
of the other level prime or its inverse, according to the CM convention.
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

/-- The Fricke involution negates the point up to a rational torsion translation. -/
def frickeNeg : Prop :=
  ∃ T : W.toAffine.Point, IsOfFinAddOrder T ∧
    ∀ τ : ℍ, B.pointC (TauTrack.HeegnerBridge.fricke N τ) =
      (-1 : ℤ) • B.pointC τ + ratPointC W T

theorem frickeNeg_of_regular {b : ModularBridge N W} (F : b.FrickeRelation (-1)) :
    (regular b).frickeNeg :=
  ⟨F.T₀, F.isOfFinAddOrder_T₀, F.pointC_fricke⟩

theorem frickeNeg_of_bezout {D : DenomBridge N W} {F : D.base.FrickeRelation (-1)}
    (bez : D.FrickeBezout F) : (fricke bez).frickeNeg :=
  ⟨F.T₀, F.isOfFinAddOrder_T₀, F.param_fricke⟩

theorem pointC_J (τ : ℍ) :
    B.pointC (UpperHalfPlane.J • τ) = conjPointC W (B.pointC τ) := by
  cases B with
  | regular b => exact b.pointC_J_smul τ
  | fricke bez => exact bez.param_J_smul τ

variable [IsGalois ℚ K]

theorem conj_point (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf)
    (hB : B.frickeNeg) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
    (hj : conj (jPic K hK ψ f 1) = jPic K hK ψ f 1)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {τc : AbsoluteGaloisGroup ℚ}
    (hτc : IsComplexConj σ₀ ψ τc) :
    ∃ T : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point, IsOfFinAddOrder T ∧
      conjPoint ℚ K σ₀ W τc
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl (B.point hK ψ H f hNf hunit hnd 1)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl
        ((-1 : ℤ) • AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f)
          (starPreimage hK ψ f (H.cls' hK f hNf))) • B.point hK ψ H f hNf hunit hnd 1 + T) := by
  obtain ⟨T,hT,hfr⟩ := hB
  refine ⟨ratPointAt W K _ T, isOfFinAddOrder_ratPointAt W K _ hT, ?_⟩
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
  have h := hfr (TauTrack.HeegnerBridge.fricke N
    (UpperHalfPlane.J • heegnerTau hK ψ H f hNf 1))
  rwa [fricke_fricke] at h

end CMChart

theorem frickeNeg17 : model17.B.frickeNeg :=
  CMChart.frickeNeg_of_regular TauTrack.HeegnerBridge.Instances.fricke17

local instance : Fact (Nat.Prime 73) := ⟨TauTrack.Level73.prime_73⟩
theorem frickeNeg73 : model73.B.frickeNeg :=
  CMChart.frickeNeg_of_bezout TauTrack.Level73.frickeBezout73

theorem frickeNeg89 : model89.B.frickeNeg :=
  CMChart.frickeNeg_of_bezout TauTrack.Level89.bezout89

theorem frickeNeg113 : model113.B.frickeNeg :=
  CMChart.frickeNeg_of_bezout TauTrack.Level113.bezout113

end TauTrack.Corners.InertTwists
