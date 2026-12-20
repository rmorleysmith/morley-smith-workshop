/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.BipartiteRoot
public import TauTrack.Corners.InertTwists.BipartiteDescent
public import TauTrack.Corners.InertTwists.QuaternaryDatum

/-!
# The definite criterion for the four twist families

Only a single precision per odd prime enters this argument. The arithmetic
inputs are the finite local system, normalization of its first scalar and
a paired description of the actual root Selmer group. Primitivity is a
separate test, needed only at divisors of the half-amplitude.
-/

@[expose] public section

open NumberField WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open TauTrack.GrossZagier.SiegelMetaplecticBSD TauTrack.BSDBridge
open TauTrack.Corners.Twists TauTrack.Corners.ShaAmplitude
open scoped Classical

noncomputable section
namespace TauTrack.Corners.InertTwists

namespace Bipartite

abbrev precision (A : ℤ) (p : ℕ) := (predicted A).factorization p + 1

/-- A normalized root, without requiring a preferred sign or unit.
The isomorphism records a type of group, not a predicted order. -/
structure Layer (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) (p : ℕ) where
  Site : Type
  [dec : DecidableEq Site]
  D : System Site p (precision A p)
  root : ∃ u : ZMod (p ^ precision A p), IsUnit u ∧ D.value ∅ = u • ((A/2 : ℤ) : ZMod _)
  paired : W.selmerGroup (placeEmb (K := ℚ)) (testOrder (predicted A) p) ≃+
    Paired p (D.col ∅)

attribute [instance] Layer.dec

variable {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime]

namespace Layer

/-- The paired root can be constructed over the original imaginary
quadratic field. The rational isomorphism is then a theorem. -/
def ofQuadratic {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}
    (b : OddBase E) (hp2 : p ≠ 2)
    (hK : Module.finrank ℚ K = 2) (hg : g ∉ σ.fieldRange.fixingSubgroup) (hgg : g * g = 1)
    (t : SelmerTwist σ g E W (p ^ precision A p))
    {ι : Type} [DecidableEq ι] (D : System ι p (precision A p))
    (root : ∃ u : ZMod (p ^ precision A p), IsUnit u ∧ D.value ∅ = u • ((A/2 : ℤ) : ZMod _))
    (paired : (E⁄K).selmerGroup (placeEmb (K := K)) (p ^ precision A p) ≃+
      Paired p (D.col ∅)) : Layer W A p where
  Site := ι
  D := D
  root := root
  paired := (t.descend hK hg hgg hp2 b.1 (b.2 p (hp.out.odd_of_ne_two hp2))).symm.trans paired

variable (L : Layer W A p)

theorem initial (h : FamilyData W A) :
    L.D.depth ∅ = (A/2).natAbs.factorization p ∧ L.D.depth ∅ < precision A p := by
  obtain ⟨u,hu,he⟩ := L.root
  have hb : A/2 ≠ 0 := by have := h.mod_four; omega
  have hl : (A/2).natAbs.factorization p < precision A p := by
    rw [precision,predicted_valuation]; omega
  have heq : L.D.depth ∅ = (A/2).natAbs.factorization p := by
    rw [System.depth,he,divExp,ordExp_smul_eq_of_isUnit hu]
    exact (depth_cast hb).trans (min_eq_right hl.le)
  exact ⟨heq,heq.symm ▸ hl⟩

/-- Exact discrepancy, including when the initial coefficient is a unit. -/
theorem count (h : FamilyData W A) :
    selmerSize W (testOrder (predicted A) p) * p ^ (2 * L.D.defect) =
      p ^ (predicted A).factorization p := by
  obtain ⟨he,hk⟩ := L.initial h
  have hc : selmerSize W (testOrder (predicted A) p) = p ^ (2 * L.D.mass ∅) :=
    (Nat.card_congr L.paired.toEquiv).trans (card_paired _)
  rw [hc,← pow_add,predicted_valuation,← he,(L.D.visible hk).1]
  congr 1
  omega

def UnitTest := ∃ s : Finset L.Site, s.card = (predicted A).factorization p ∧ IsUnit (L.D.value s)

theorem lower_iff (h : FamilyData W A) :
    p ^ (predicted A).factorization p ∣ selmerSize W (testOrder (predicted A) p) ↔ L.UnitTest := by
  obtain ⟨he,hk⟩ := L.initial h
  have hc : selmerSize W (testOrder (predicted A) p) = p ^ (2 * L.D.mass ∅) :=
    (Nat.card_congr L.paired.toEquiv).trans (card_paired _)
  have hm := (L.D.visible hk).1
  rw [hc,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt,UnitTest,predicted_valuation,← he,
    ← L.D.bounded_unit hk,L.D.primitive_iff hk]
  omega

end Layer

abbrev Layers (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → Layer W A p

def UnitsAtDivisors (L : Layers W A) : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, ∀ h2 : p ≠ 2, p ∣ (A/2).natAbs → (L p hp h2).UnitTest

end Bipartite

open Bipartite
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ}

theorem FamilyData.definite (h : FamilyData W A) (L : Layers W A) :
    Finite W.sha ∧ Nat.card W.sha ∣ predicted A ∧
    (FormalConjectures.StrongBSD W.toAffine ↔ UnitsAtDivisors L) := by
  have bound (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
      selmerSize W (testOrder (predicted A) p) ∣ p ^ (predicted A).factorization p := by
    let : Fact p.Prime := ⟨hp⟩
    exact ⟨_,((L p hp h2).count h).symm⟩
  obtain ⟨hf,hu⟩ := h.upper bound
  refine ⟨hf,hu,(h.strong_iff_lower bound).trans ?_⟩
  unfold UnitsAtDivisors
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun h2 => ?_
  let : Fact p.Prime := ⟨hp⟩
  exact forall_congr' fun _ => (L p hp h2).lower_iff h

theorem FamilyData.matches_iff_definite (h : FamilyData W A) (L : Layers W A)
    (d : SiegelMetaplecticBSDDatum W) : d.MatchesTateBSD ↔ UnitsAtDivisors L :=
  (matches_iff_strong d).trans (h.definite L).2.2

theorem definite_of_arithmetic {ι : Type} [Fintype ι] {S : QuaternarySum ι}
    (C : AnalyticRankZeroTwist) [C.E.IsElliptic] (h : FamilyData C.E A)
    (hL : ModularForm.L two_pos C.F 1 =
      (C.E.minimalRealPeriod : ℂ) * (((A : ℝ) ^ 2 / 4 : ℝ) : ℂ))
    (a : S.Arithmetic (twistChiD0 C.hD C.f)) (L : Layers C.E A) :
    ∃ d : SiegelMetaplecticBSDDatum C.E, d.r_aut = 0 ∧
      d.Q_aut = C.E.minimalRealPeriod * ((A : ℝ)^2/4) ∧
      (d.MatchesTateBSD ↔ UnitsAtDivisors L) := by
  let d := squareDatum C h.nonzero hL (QuaternarySum.forTwist C a)
  exact ⟨d,rfl,rfl,h.matches_iff_definite L d⟩

end TauTrack.Corners.InertTwists
