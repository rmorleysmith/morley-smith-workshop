/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RealJ
public import TauTrack.Corners.InertTwists.ChartConj
public import TauTrack.Corners.InertTwists.LevelProduct
public import TauTrack.Corners.InertTwists.ArtinSign
public import TauTrack.Corners.InertTwists.TwistConj
public import TauTrack.Corners.InertTwists.TraceConj

/-!
# Conjugation of the signed point at an arbitrary conductor

The principal CM class is fixed by reflection. Fricke supplies the class
of the opposite prime over N, whose Artin action on √(−q) is negative
because N is a nonsquare modulo q. This cancels the sign of conjugation
on the same root. The Fricke eigenvalue −1 therefore survives descent.
-/

@[expose] public section

open ComplexConjugate
open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic] {t n : ℤ}
  [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
local notation "W" => WeierstrassCurve.quadraticTwistOf (V⁄ℚ) (t : ℚ) (n : ℚ)

namespace PrimeSource

variable (D : PrimeSource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)))

def reflector (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) : AbelianGal K (ringClassFieldOf K f) :=
  abelianGalProj (ringClassFieldOf_le hK (dvd_mul_left f q))
    (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K (q*f))
      (starPreimage hK D.ψ (q*f) (D.H.cls' hK (q*f) (D.level_away hf)))))

theorem conj_of_root (h4 : q % 4 = 3) (h2 : N ≠ 2) (hi : ¬ IsSquare (N : ZMod q))
    (hu : D.α ≠ 0)
    (hsq : D.α^2 = algebraMap ℚ (SeparableClosure K) ((t : ℚ)^2 - 4*(n : ℚ)))
    (he : D.d = TwistMap.ofRoot (V⁄ℚ) hu hsq)
    (hB : D.B.frickeNeg) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) :
    ∃ T : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point, IsOfFinAddOrder T ∧
      conjPoint ℚ K σ₀ W (complexConj σ₀ D.ψ)
        ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl (D.point f hf)) =
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl
          ((-1 : ℤ) • D.reflector f hf • D.point f hf + T) := by
  have hnf := D.level_away hf
  have ha := ringClassFieldOf_le hK (dvd_mul_right q f) D.mem
  have hc := isComplexConj_complexConj σ₀ D.ψ
  obtain ⟨T,hT,ht⟩ := D.B.conj_point hK D.ψ D.H (q*f) hnf (Or.inr hd)
    (cls_ne_cls'_of_one hK D.H D.hN1 D.hnd1 (q*f) hnf) hB
    (level_product hK D.H D.hnd1) (conj_jPic_one hK D.ψ (q*f)) hc
  have hα : conj (D.ψ D.α) = -D.ψ D.α := by
    apply conj_neg_root (Fact.out : q.Prime).pos
    rw [← map_pow, D.sq, map_neg, map_natCast]
  let g := AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K (q*f))
    (starPreimage hK D.ψ (q*f) (D.H.cls' hK (q*f) hnf)))
  have hg : g.val ⟨D.α,ha⟩ = -(⟨D.α,ha⟩ : ringClassFieldOf K (q*f)) :=
    artin_star_cls'_neg hK D.ψ D.H (q*f) hnf h4 h2 hi ha D.sq
  have ht' := TwistMap.conj_translate V hu hsq ha hc hα g hg ht
  rw [← he] at ht'
  let l := ringClassFieldOf_le hK (dvd_mul_left f q)
  let c := legendreSym q (f : ℤ)
  refine ⟨c • relTrace (W⁄K) l (-(D.d.atLevel ha T)), ?_,
    conj_signed_trace hK W (complexConj_not_mem_fixingSubgroup σ₀ D.ψ) l c g ht'⟩
  obtain ⟨m,hm,hmT⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, ?_⟩
  rw [smul_comm m c, ← map_nsmul, smul_neg, ← map_nsmul, hmT, map_zero, neg_zero,
    map_zero, smul_zero]

end PrimeSource

end TauTrack.Corners.InertTwists
