/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.InertValue
public import TauTrack.Corners.InertTwists.HeegnerNorm

/-!
# Transport coordinate congruences through a change of CM chart

Adapt HeegnerDenom.FrobCongDenom to an arbitrary inert step and a pair
of additive maps. The Bézout identity picks one chart at both levels.
Doubling removes the rational translation on the Fricke chart.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open scoped MatrixGroups Manifold
open IsLocalRing ValuativeRel TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerDenom
open scoped AdicCompletionExtension ValuativeRel

namespace CMChart

variable {N : ℕ} [Fact N.Prime] [NeZero N] {E : WeierstrassCurve ℚ} [E.IsElliptic]

def twoChart : CMChart N E → Prop
  | .regular _ => True
  | .fricke (fr := fr) _ => (2 : ℤ) • fr.T₀ = 0

def denom : CMChart N E → ℤ
  | .regular b => bridgeDenomInt b
  | .fricke bez => denomTotalInt bez

theorem denom_ne (B : CMChart N E) : B.denom ≠ 0 := by
  cases B with
  | regular b => exact bridgeDenomInt_ne_zero b
  | fricke bez => exact denomTotalInt_ne_zero bez

end CMChart

namespace InertStep

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {W : WeierstrassCurve ℚ} {p f g : ℕ} [Fact p.Prime] [NeZero f] [NeZero g]
  (a : InertStep K W p f g) (γ : AbelianGal K (ringClassFieldOf K g))

theorem pair_div {x d : ringClassFieldOf K g} {y e : ringClassFieldOf K f}
    (hx : a.Pair γ x y) (hd : a.Pair γ d e)
    (hu : valuation (a.u.w.adicCompletion K) (a.j γ e) = 1) (k : ℕ) :
    d ≠ 0 ∧ e ≠ 0 ∧ a.Pair γ (x/d^k) (y/e^k) := by
  let L := a.u.w.adicCompletion K
  let F := ringClassLocalField K a.u.w g
  let _ := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  have _ := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  exact FrobPair.divPow hx hd hu k

theorem pair_bound {x : ringClassFieldOf K g} {y : ringClassFieldOf K f}
    (h : a.Pair γ x y) : valuation (a.u.w.adicCompletion K) (a.j γ y) ≤ 1 := by
  let L := a.u.w.adicCompletion K
  let F := ringClassLocalField K a.u.w g
  let _ := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  have _ := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  exact (FrobPair.bounds h).choose_spec.choose

variable [IsTotallyComplex K] {N : ℕ} [Fact N.Prime] [NeZero N]
  (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
  (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
  (hN1 : ¬ N ∣ 1) (hnd1 : H.cls a.hK 1 hN1 ≠ H.cls' a.hK 1 hN1)
  (hf : ¬ N ∣ f) (hg : ¬ N ∣ g)

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {X : Type*} [AddCommGroup X]
  (R : ((E⁄K)⁄(ringClassFieldOf K g)).toAffine.Point →+ X)
  (S : ((E⁄K)⁄(ringClassFieldOf K f)).toAffine.Point →+ X)

variable {D : DenomBridge N E} {ε : ℤ} {fr : D.base.FrickeRelation ε}
  (bez : D.FrickeBezout fr)

include hnd1 hd hg in
private theorem choose_chart {M : ℤ} (hW : AwayWitness bez M) (hM : ¬ (a.r : ℤ) ∣ M)
    (hm : ¬ (a.r : ℤ) ∣ bez.m.num) (hn : ¬ (a.r : ℤ) ∣ (bez.m.den : ℤ)) :
    valuation (a.u.w.adicCompletion K) (a.j γ (D.dVal a.hK ψ H f hf 1)) = 1 ∨
    valuation (a.u.w.adicCompletion K) (a.j γ (D.dfVal a.hK ψ H f hf 1)) = 1 := by
  have hnd := cls_ne_cls'_of_one a.hK H hN1 hnd1 f hf
  have hbez_f :
      heegnerValue a.hK ψ H f ((hW.hu.baseChange ℚ).ratExpr Fact.out) hf 1 *
        heegnerValue a.hK ψ H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hf 1 +
      heegnerValue a.hK ψ H f ((hW.hv.baseChange ℚ).ratExpr Fact.out) hf 1 *
        heegnerValue a.hK ψ H f ((hW.hdf.baseChange ℚ).ratExpr Fact.out) hf 1 =
      (bez.m : ringClassFieldOf K f) := by
    apply RatExpr.psiRCF_injective ψ f
    have hτ := heegnerTau_spec a.hK ψ H f hf 1
    simp only [map_add, map_mul, map_ratCast]
    rw [psi_heegnerValue a.hK ψ H f _ hf (Or.inr hd) hnd 1 hτ,
        psi_heegnerValue a.hK ψ H f _ hf (Or.inr hd) hnd 1 hτ,
        psi_heegnerValue a.hK ψ H f _ hf (Or.inr hd) hnd 1 hτ,
        psi_heegnerValue a.hK ψ H f _ hf (Or.inr hd) hnd 1 hτ]
    exact bez.bezout _
  have hchar := a.char
  have hm_unit : valuation (a.u.w.adicCompletion K) (bez.m : a.u.w.adicCompletion K) = 1 :=
    valuation_ratCast_eq_one_of_not_dvd hm hn
  have hb := congrArg (a.j γ) hbez_f
  rw [map_add, map_mul, map_mul, map_ratCast] at hb
  exact valuation_eq_one_or_of_bezout
    (a.pair_bound γ (a.value γ hd ψ H hN1 hnd1 hf hg hW.hM hW.hu hM))
    (a.pair_bound γ (a.value γ hd ψ H hN1 hnd1 hf hg hW.hM hW.hd hM))
    (a.pair_bound γ (a.value γ hd ψ H hN1 hnd1 hf hg hW.hM hW.hv hM))
    (a.pair_bound γ (a.value γ hd ψ H hN1 hnd1 hf hg hW.hM hW.hdf hM)) hb hm_unit

omit [IsGalois ℚ K] [IsTotallyComplex K] [E.IsElliptic] in
private theorem twice_rat {L : Type} [Field L] [Algebra K L] [DecidableEq L] (T : E.toAffine.Point)
    (ht : (2 : ℤ) • T = 0) : (2 : ℤ) • ratPointAt E K L T = 0 := by
  let φ : E.toAffine.Point →+ ((E⁄K)⁄L).toAffine.Point :=
    AddMonoidHom.mk' (Affine.Point.mapAlong ((algebraMap K L).comp (algebraMap ℚ K))
      (RingHom.injective _)) (Affine.Point.mapAlong_add _ _)
  change (2 : ℤ) • φ T = 0
  rw [← map_zsmul, ht, map_zero]

private theorem transfer {Y Z : Type*} [AddCommGroup Y] [AddCommGroup Z]
    (l : Y →+ X) (m : Z →+ X) {P T : Y} {Q U : Z}
    (e : ℤ) (hl : (2 : ℤ) • T = 0) (hm : (2 : ℤ) • U = 0) (he : l P = m Q) :
    (2 : ℤ) • l (e • (P-T)) = (2 : ℤ) • m (e • (Q-U)) := by
  rw [← map_zsmul, ← map_zsmul, smul_comm (2 : ℤ) e, smul_comm (2 : ℤ) e,
    smul_sub (2 : ℤ), smul_sub (2 : ℤ), hl, hm, sub_zero, sub_zero,
    map_zsmul, map_zsmul, map_zsmul, map_zsmul, he]

/-- The two maps can be reduction on the twist and signed Frobenius
on the twist. Only their effect on affine coordinates enters here. -/
theorem compare (B : CMChart N E) (hT : B.twoChart) (hM : ¬ (a.r : ℤ) ∣ B.denom)
    (h : ∀ x y z w hx hz, a.Pair γ x z → a.Pair γ y w →
      R (.some x y hx) = S (.some z w hz)) :
    (2 : ℤ) • R (cmPoint a.hK hd B ψ H hN1 hnd1 g hg) =
    (2 : ℤ) • S (cmPoint a.hK hd B ψ H hN1 hnd1 f hf) := by
  cases B with
  | regular b =>
    have hx := a.value γ hd ψ H hN1 hnd1 hf hg (bridgeDenomInt_ne_zero b)
      (bridge_isGamma0Fn_away_x b) hM
    have hy := a.value γ hd ψ H hN1 hnd1 hf hg (bridgeDenomInt_ne_zero b)
      (bridge_isGamma0Fn_away_y b) hM
    unfold cmPoint CMChart.point ModularBridge.point
    exact congrArg ((2 : ℤ) • ·) (h _ _ _ _ _ _ hx hy)
  | @fricke D ε fr bez =>
    change ¬ (a.r : ℤ) ∣ denomAwayInt bez * bez.m.num * (bez.m.den : ℤ) * ratPointDenom fr.T₀ at hM
    have hm : ¬ (a.r : ℤ) ∣ denomAwayInt bez := fun h => hM
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
    have hn : ¬ (a.r : ℤ) ∣ bez.m.num := fun h => hM
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
    have he : ¬ (a.r : ℤ) ∣ (bez.m.den : ℤ) := fun h => hM
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have hw := awayWitness_denomAwayInt bez
    have hnd := cls_ne_cls'_of_one a.hK H hN1 hnd1 f hf
    have hnd' := cls_ne_cls'_of_one a.hK H hN1 hnd1 g hg
    unfold cmPoint
    simp only [CMChart.point]
    rcases a.choose_chart γ hd ψ H hN1 hnd1 hf hg bez hw hm hn he with hu | hu
    · have d := a.value γ hd ψ H hN1 hnd1 hf hg hw.hM hw.hd hm
      obtain ⟨hdg,hdf,hx⟩ := a.pair_div γ (a.value γ hd ψ H hN1 hnd1 hf hg hw.hM hw.hA hm) d hu 2
      have hy := (a.pair_div γ (a.value γ hd ψ H hN1 hnd1 hf hg hw.hM hw.hC hm) d hu 3).2.2
      rw [bez.point_eq_chart1 a.hK ψ H g hg _ hnd' 1 hdg,
        bez.point_eq_chart1 a.hK ψ H f hf _ hnd 1 hdf]
      unfold DenomBridge.pointChart1
      exact congrArg ((2 : ℤ) • ·) (h _ _ _ _ _ _ hx hy)
    · have d := a.value γ hd ψ H hN1 hnd1 hf hg hw.hM hw.hdf hm
      obtain ⟨hdg,hdf,hx⟩ := a.pair_div γ (a.value γ hd ψ H hN1 hnd1 hf hg hw.hM hw.hAf hm) d hu 2
      have hy := (a.pair_div γ (a.value γ hd ψ H hN1 hnd1 hf hg hw.hM hw.hCf hm) d hu 3).2.2
      change D.dfVal a.hK ψ H g hg 1 ≠ 0 at hdg
      change D.dfVal a.hK ψ H f hf 1 ≠ 0 at hdf
      rw [bez.point_eq_chart2 a.hK ψ H g hg _ hnd' 1 hdg,
        bez.point_eq_chart2 a.hK ψ H f hf _ hnd 1 hdf]
      refine transfer R S ε (twice_rat (K := K) (L := ringClassFieldOf K g) fr.T₀ hT)
        (twice_rat (K := K) (L := ringClassFieldOf K f) fr.T₀ hT) ?_
      unfold DenomBridge.pointChart2Raw
      exact h _ _ _ _ _ _ hx hy

end InertStep

end TauTrack.Corners.InertTwists
