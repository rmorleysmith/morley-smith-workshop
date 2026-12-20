/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDFamilies.Bridges
public import TauTrack.External.Sources
import all TauTrack.External.Sources
import all TauTrack.Corners.InertTwists.GrossCentral

/-!
# Transport of the four literature hypotheses

Each input is compared for every curve in its statement, with no inertness or
family hypothesis. The two terms involving torsion in these formulas are
valuations of the square of the rational torsion order.
-/

public section
noncomputable section
namespace BSDFamilies.Bridge

open TauTrack WeierstrassCurve

section Quantities

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) (r : ℚ)

theorem ratio_eq (F : ℂ → ℂ) :
    (F 1).re / FormalConjectures.period E = Corners.InertTwists.centralRatio E F := by
  rw [period_eq]
  rfl

theorem centralValue_iff : CentralValue E r ↔ External.CentralValue E r := by
  simp only [CentralValue, External.CentralValue, entire_iff, ratio_eq]

omit [E.IsElliptic] in
theorem torsionOrder_eq : torsionOrder E = External.torsionOrder E := rfl

theorem upperAt_iff : UpperAt E p r ↔ External.UpperAt E p r := by
  simp only [UpperAt, External.UpperAt, shaCard_eq, tamagawa_eq, torsionOrder_eq]

theorem formulaAt_iff : FormulaAt E p r ↔ External.FormulaAt E p r := by
  simp only [FormulaAt, External.FormulaAt, shaCard_eq, tamagawa_eq]

theorem formulaTorsionAt_iff : FormulaTorsionAt E p r ↔ External.FormulaTorsionAt E p r := by
  simp only [FormulaTorsionAt, External.FormulaTorsionAt, shaCard_eq, tamagawa_eq, torsionOrder_eq]

theorem ramified_iff : RamifiedMultiplicative E p ↔ External.RamifiedMultiplicative E p := by
  constructor
  · rintro ⟨ℓ, hℓ, hne, hm, hd⟩
    exact ⟨ℓ, hℓ, hne, (multiplicative_iff E ℓ).mp hm, by rwa [← minimalDiscVal_eq]⟩
  · rintro ⟨ℓ, hℓ, hne, hm, hd⟩
    exact ⟨ℓ, hℓ, hne, (multiplicative_iff E ℓ).mpr hm, by rwa [minimalDiscVal_eq]⟩

omit [E.IsElliptic] in
theorem twistBy_iff (W : WeierstrassCurve ℚ) (D : ℤ) : TwistBy E W D ↔ External.TwistBy E W D := by
  constructor
  · rintro ⟨hf, hn, t, n, ht, hw⟩
    exact ⟨hf, hn, t, n, ht, hw.trans (twist_eq E t n)⟩
  · rintro ⟨hf, hn, t, n, ht, hw⟩
    exact ⟨hf, hn, t, n, ht, hw.trans (twist_eq E t n).symm⟩

end Quantities

/-- Transfer finiteness and the upper bound without changing the exceptional set. -/
theorem kato_iff : KatoBound ↔ External.KatoBound := by
  unfold KatoBound External.KatoBound
  refine forall_congr' fun E => forall_congr' fun hE => ?_
  have : E.IsElliptic := hE
  simp only [centralValue_iff, shaFinite_iff, additive_iff,
    rho_iff, upperAt_iff]

/-- The ordinary input uses the same multiplicative prime and discriminant valuation. -/
theorem ordinaryFormula_iff : OrdinaryFormula ↔ External.OrdinaryFormula := by
  unfold OrdinaryFormula External.OrdinaryFormula
  refine forall_congr' fun E => forall_congr' fun hE => ?_
  have : E.IsElliptic := hE
  simp only [ordinary_iff, rho_iff, ramified_iff,
    centralValue_iff, shaFinite_iff, formulaAt_iff]

/-- The trace is zero on the base and the central ratio belongs to the twist. -/
theorem supersingularFormula_iff : SupersingularFormula ↔ External.SupersingularFormula := by
  unfold SupersingularFormula External.SupersingularFormula
  refine forall_congr' fun E => forall_congr' fun W =>
    forall_congr' fun hE => forall_congr' fun hW => ?_
  have : E.IsElliptic := hE
  have : W.IsElliptic := hW
  simp only [semistable_iff, good_iff,
    ap_eq, twistBy_iff, centralValue_iff, shaFinite_iff, formulaAt_iff]

/-- At a divisor of the twisting discriminant the image condition is on the twist. -/
theorem additiveTwistFormula_iff : AdditiveTwistFormula ↔ External.AdditiveTwistFormula := by
  unfold AdditiveTwistFormula External.AdditiveTwistFormula
  refine forall_congr' fun E => forall_congr' fun W =>
    forall_congr' fun hE => forall_congr' fun hW => ?_
  have : E.IsElliptic := hE
  have : W.IsElliptic := hW
  simp only [semistable_iff, ordinary_iff,
    rho_iff, twistBy_iff, good_iff, centralValue_iff, shaFinite_iff, formulaTorsionAt_iff]

/-- Convert all four hypotheses together. Each individual conversion is available separately. -/
theorem cited_iff : Cited ↔ External.Cited :=
  ⟨fun c => ⟨kato_iff.mp c.kato, ordinaryFormula_iff.mp c.ordinary,
      supersingularFormula_iff.mp c.supersingular, additiveTwistFormula_iff.mp c.additive⟩,
    fun c => ⟨kato_iff.mpr c.kato, ordinaryFormula_iff.mpr c.ordinary,
      supersingularFormula_iff.mpr c.supersingular, additiveTwistFormula_iff.mpr c.additive⟩⟩

end BSDFamilies.Bridge
