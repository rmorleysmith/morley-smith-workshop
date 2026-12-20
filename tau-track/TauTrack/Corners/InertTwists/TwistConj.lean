/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistCoords
public import TauTrack.Corners.InertTwists.TwistedOrbit
public import TauTrack.HeegnerBridge.SystemConj

/-!
# Complex conjugation and a negative quadratic twist

Complex conjugation negates the twisting root. Thus twisting takes a
conjugate pair to a pair related by negative conjugation. If an Artin
translate negates the root too, the two changes of sign cancel.
-/

@[expose] public section

open ComplexConjugate
open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

theorem conj_neg_root {z : ℂ} {q : ℕ} (hq : 0 < q) (hs : z^2 = -(q : ℂ)) :
    conj z = -z := by
  have h : conj z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (conj z)^2 = z^2 by
    rw [← map_pow, hs, map_neg, map_natCast]) with he|he
  · rw [he, ← sq, hs] at h
    have hr : -(q : ℝ) = Complex.normSq z := by exact_mod_cast h
    have hp : (0 : ℝ) < q := by exact_mod_cast hq
    linarith [Complex.normSq_nonneg z]
  · exact he

variable {K : Type} [Field K] [NumberField K]
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {ψ : SeparableClosure K →+* ℂ}
    {τ : AbsoluteGaloisGroup ℚ}

variable {L : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L] [IsAbelianGalois K L]
    {α : SeparableClosure K} (V : WeierstrassCurve ℤ) {t n : ℤ}
    (hu : α ≠ 0)
    (hsq : α^2 = algebraMap ℚ (SeparableClosure K) ((t : ℚ)^2 - 4*(n : ℚ)))
    (ha : α ∈ L)
local notation "E" => (V⁄ℚ)
local notation "W" => WeierstrassCurve.quadraticTwistOf (V⁄ℚ) (t : ℚ) (n : ℚ)
local notation "d" => TwistMap.ofRoot E hu hsq

theorem TwistMap.conj_atLevel (hτ : IsComplexConj σ₀ ψ τ) (hα : conj (ψ α) = -ψ α)
    {P Q : ((E⁄K)⁄L).toAffine.Point}
    (h : conjPoint ℚ K σ₀ E τ ((abelianGaloisLevel (E⁄K) L).incl P) =
      (abelianGaloisLevel (E⁄K) L).incl Q) :
    conjPoint ℚ K σ₀ W τ ((abelianGaloisLevel (W⁄K) L).incl ((d).atLevel ha P)) =
      (abelianGaloisLevel (W⁄K) L).incl (-((d).atLevel ha Q)) := by
  apply mapPointCoeffToC_injective W K ψ
  replace h := congrArg (mapPointCoeffToC E K ψ) h
  rw [mapPointCoeffToC_conjPoint E hτ, mapPointCoeffToC_incl, mapPointCoeffToC_incl] at h
  rw [mapPointCoeffToC_conjPoint W hτ, mapPointCoeffToC_incl, mapPointCoeffToC_incl]
  let φ := ψ.comp L.val.toRingHom
  have hr : conj (φ ⟨α,ha⟩) = -φ ⟨α,ha⟩ := hα
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, map_zero, map_zero] at h
    have hQ : Q = 0 := (mapPointToC_injective E K L φ) (h.symm.trans (map_zero _).symm)
    simp [hQ, ← Affine.Point.zero_def]
  | some x y hx =>
    obtain ⟨_,hp⟩ := mapPointToC_some E K L φ hx
    rw [hp, conjPointC_some] at h
    cases Q with
    | zero =>
      rw [← Affine.Point.zero_def, map_zero] at h
      contradiction
    | some u v hv =>
      obtain ⟨_,hq⟩ := mapPointToC_some E K L φ hv
      erw [hq, Affine.Point.some.injEq] at h
      obtain ⟨h1,e1⟩ := TwistMap.atLevel_ofRoot_some V hu hsq ha x y hx
      obtain ⟨h2,e2⟩ := TwistMap.neg_atLevel_ofRoot_some V hu hsq ha u v hv
      obtain ⟨_,e3⟩ := mapPointToC_some W K L φ h1
      obtain ⟨_,e4⟩ := mapPointToC_some W K L φ h2
      erw [e1, e2, e3, e4, conjPointC_some, Affine.Point.some.injEq]
      simp only [map_mul, map_pow, map_div₀, map_sub, map_neg, map_add,
        map_ofNat, map_intCast, hr, h.1, h.2, and_self]


/-- If both conjugation and the translating automorphism negate the root,
the original Fricke sign survives. The translated cusp contributes −Ψ(T). -/
theorem TwistMap.conj_translate (hτ : IsComplexConj σ₀ ψ τ) (hα : conj (ψ α) = -ψ α)
    (g : AbelianGal K L) (hg : g.val ⟨α,ha⟩ = -(⟨α,ha⟩ : L))
    {P T : ((E⁄K)⁄L).toAffine.Point}
    (h : conjPoint ℚ K σ₀ E τ ((abelianGaloisLevel (E⁄K) L).incl P) =
      (abelianGaloisLevel (E⁄K) L).incl ((-1 : ℤ) • g • P + T)) :
    conjPoint ℚ K σ₀ W τ ((abelianGaloisLevel (W⁄K) L).incl ((d).atLevel ha P)) =
      (abelianGaloisLevel (W⁄K) L).incl
        ((-1 : ℤ) • g • (d).atLevel ha P + -((d).atLevel ha T)) := by
  have hn : g.val ⟨α,ha⟩ ≠ (⟨α,ha⟩ : L) := by
    rw [hg]
    intro he
    have he' : -α = α := congrArg L.val he
    exact (mul_ne_zero (two_ne_zero : (2 : SeparableClosure K) ≠ 0) hu) (by linear_combination -he')
  rw [TwistMap.conj_atLevel V hu hsq ha hτ hα h]
  simp only [neg_one_zsmul, map_add, map_neg, TwistMap.signed_orbit, ite_eq_right hn,
    TwistMap.incl_atLevel, neg_add, neg_neg]

end TauTrack.Corners.InertTwists
