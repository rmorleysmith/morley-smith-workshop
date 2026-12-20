/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDFamilies.LocalBridges
public import TauTrack.BSDBridge.InvariantsBridge
public import TauTrack.BSDBridge.ShaBridge
public import TauTrack.External.Vocabulary
public import TauTrack.Kolyvagin.RhoBar
public import TauTrack.BSDLadder.Curve17a1
public import TauTrack.NeumannSetzer.Descent
public import TauTrack.Level73.Modularity73
public import TauTrack.Level89.Modularity89
public import TauTrack.Level113.Modularity113
public import TauTrack.Siegel.LatticeCholesky
public import TauTrack.TernarySplit.Q17Orders
public import TauTrack.TernarySplit.Q17Eigen
public import TauTrack.GrossPrime.Q17Gross
public import TauTrack.Corners.ShaAmplitude.Package1719
public import TauTrack.TernarySplit.Q73Orders
public import TauTrack.TernarySplit.Q73Eigen
public import TauTrack.GrossPrime.Q73Gross
public import TauTrack.Corners.ShaAmplitude.Package73
public import TauTrack.TernarySplit.Q89Orders
public import TauTrack.TernarySplit.Q89Eigen
public import TauTrack.GrossPrime.Q89Gross
public import TauTrack.Corners.ShaAmplitude.Package89
public import TauTrack.TernarySplit.Q113Orders
public import TauTrack.TernarySplit.Q113Eigen
public import TauTrack.GrossPrime.Q113Gross
public import TauTrack.Corners.ShaAmplitude.Package113

-- The comparison proofs use the actual equation and counting definitions.
import all TauCeti.RingTheory.Localization.AtPrime.FractionRing
import all TauTrack.BSDBridge.Statements
import all TauTrack.External.Vocabulary
import all TauTrack.Kolyvagin.RhoBar
import all TauTrack.BSDLadder.Curve17a1
import all TauTrack.NeumannSetzer.Descent
import all TauTrack.Level73.Modularity73
import all TauTrack.Level89.Modularity89
import all TauTrack.Level113.Modularity113
import all TauTrack.Siegel.LatticeCholesky
import all TauTrack.TernarySplit.Q17Orders
import all TauTrack.TernarySplit.Q17Eigen
import all TauTrack.GrossPrime.Q17Gross
import all TauTrack.Corners.ShaAmplitude.Package1719
import all TauTrack.TernarySplit.Q73Orders
import all TauTrack.TernarySplit.Q73Eigen
import all TauTrack.GrossPrime.Q73Gross
import all TauTrack.Corners.ShaAmplitude.Package73
import all TauTrack.TernarySplit.Q89Orders
import all TauTrack.TernarySplit.Q89Eigen
import all TauTrack.GrossPrime.Q89Gross
import all TauTrack.Corners.ShaAmplitude.Package89
import all TauTrack.TernarySplit.Q113Orders
import all TauTrack.TernarySplit.Q113Eigen
import all TauTrack.GrossPrime.Q113Gross
import all TauTrack.Corners.ShaAmplitude.Package113

/-!
# Arithmetic comparisons with the workshop

All comparisons before the last section apply to arbitrary elliptic equations over ℚ.
The order and finiteness comparisons are stated twice. The headline uses the
Formal Conjectures group, while the four arithmetic inputs use Tau Ceti's group.
-/

public section
noncomputable section
namespace BSDFamilies.Bridge

open WeierstrassCurve IsLocalRing TauTrack
open BSDFamilies.FormalConjectures

section BSD

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

omit [E.IsElliptic] in
theorem meromorphic_iff (L : ℂ → ℂ) :
    HasMeromorphicContinuation E L ↔
      BSDBridge.FormalConjectures.HasMeromorphicContinuation E L := Iff.rfl

omit [E.IsElliptic] in
theorem weakBSD_iff : WeakBSD E.toAffine ↔ BSDBridge.FormalConjectures.WeakBSD E.toAffine :=
  Iff.rfl

omit [E.IsElliptic] in
theorem period_eq_library : period E = BSDBridge.FormalConjectures.period E := rfl

/-- The period in the BSD quotient is the full period of a minimal real equation. -/
theorem period_eq : period E = E.minimalRealPeriod :=
  (period_eq_library E).trans (BSDBridge.period_eq_minimalRealPeriod E)

omit [E.IsElliptic] in
theorem tamagawa_eq_library : FormalConjectures.tamagawaProduct E.toProjective =
    BSDBridge.FormalConjectures.tamagawaProduct E.toProjective := rfl

theorem tamagawa_eq : FormalConjectures.tamagawaProduct E.toProjective =
    E.tamagawaProduct (R := ℤ) :=
  (tamagawa_eq_library E).trans (BSDBridge.tamagawaProduct_eq E)

omit [E.IsElliptic] in
theorem shaCard_eq_library : Nat.card (tateShafarevich E.toAffine) =
    Nat.card (BSDBridge.FormalConjectures.tateShafarevich E.toAffine) := rfl

omit [E.IsElliptic] in
theorem shaFinite_iff_library : Finite (tateShafarevich E.toAffine) ↔
    Finite (BSDBridge.FormalConjectures.tateShafarevich E.toAffine) := Iff.rfl

/-- Transfer the order through the comparison of the two global-to-local kernels. -/
theorem shaCard_eq : Nat.card (tateShafarevich E.toAffine) = Nat.card E.sha :=
  (shaCard_eq_library E).trans (BSDBridge.natCard_tateShafarevich_eq_natCard_sha E)

theorem shaFinite_iff : Finite (tateShafarevich E.toAffine) ↔ Finite E.sha :=
  (shaFinite_iff_library E).trans (BSDBridge.finite_tateShafarevich_iff_finite_sha E)

omit [E.IsElliptic] in
theorem regulator_eq [Module.Finite ℤ (E.toAffine.Point ⧸ Submodule.torsion ℤ E.toAffine.Point)] :
    regulator E.toAffine = BSDBridge.FormalConjectures.regulator E.toAffine := rfl

theorem quotient_eq [Module.Finite ℤ (E.toAffine.Point ⧸ Submodule.torsion ℤ E.toAffine.Point)] :
    bsdQuotient E.toAffine = BSDBridge.FormalConjectures.bsdQuotient E.toAffine := rfl

/-- Drop or supply the explicit Mordell–Weil witness. The choice of proof used by
the two regulator definitions is immaterial. -/
theorem strongBSD_iff : StrongBSD E.toAffine ↔ BSDBridge.FormalConjectures.StrongBSD E.toAffine := by
  constructor
  · rintro ⟨_, L, hL, ho, hf, hv⟩
    exact ⟨L, (meromorphic_iff E L).mp hL, ho, (shaFinite_iff_library E).mp hf,
      hv.trans (congrArg Complex.ofReal (quotient_eq E))⟩
  · rintro ⟨L, hL, ho, hf, hv⟩
    have := finite_free_quotient E
    exact ⟨this, L, (meromorphic_iff E L).mpr hL, ho, (shaFinite_iff_library E).mpr hf,
      hv.trans (congrArg Complex.ofReal (quotient_eq E)).symm⟩

end BSD

section Reduction

variable (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]

theorem place_eq : place p = External.place p := rfl

theorem localRing_eq : localRing p = External.localRing p := rfl

theorem good_iff : GoodAt E p ↔ External.GoodAt E p := Iff.rfl

theorem multiplicative_iff : MultiplicativeAt E p ↔ External.MultiplicativeAt E p := Iff.rfl

theorem additive_iff : AdditiveAt E p ↔ External.AdditiveAt E p := Iff.rfl

/-- Identify the same residue field with ℤ/p to supply the finite-field argument
of the library trace. -/
theorem ap_eq : ap E p = External.ap E p := by
  let e : ResidueField (localRing p) ≃+* ZMod p :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal (place p).asIdeal
      (localRing p)).toRingEquiv.symm.trans (Int.quotientSpanNatEquivZMod p)
  have : Finite (ResidueField (localRing p)) := Finite.of_equiv _ e.symm.toEquiv
  exact ap_eq_frobeniusTrace E p

theorem ordinary_iff : OrdinaryAt E p ↔ External.OrdinaryAt E p := by
  unfold OrdinaryAt External.OrdinaryAt
  rw [good_iff, ap_eq]

theorem minimalDiscVal_eq [E.IsElliptic] : minimalDiscVal E p = External.minimalDiscVal E p :=
  discVal_eq E p

omit [Fact p.Prime] in
theorem rho_iff : RhoBarSurjective E p ↔ Kolyvagin.RhoBarSurjective E p :=
  rho_iff_coeff E p

end Reduction

/-! ## The four equations and all discriminants of the four ternary sums -/

theorem E17_eq : E17Q = BSDLadder.Level17.E17Q := rfl
theorem E73_eq : E73Q = Level73.E73Q := rfl
theorem E89_eq : E89Q = Level89.E89Q := rfl
theorem E113_eq : E113Q = Level113.E113Q := rfl

theorem tf_eq : tf = Siegel.LatticeCholesky.tf := rfl
theorem ternSet_eq : ternSet = Siegel.LatticeCholesky.ternSet := rfl

theorem gram17_eq : gram17 = TernarySplit.Q17.S17 := rfl
theorem psi17_eq : psi17_0 = TernarySplit.Q17.psi17_0 := rfl
theorem emb17_eq : emb17 = GrossPrime.Q17.emb17 := rfl
theorem amp17_eq : amp17 = Corners.ShaAmplitude.Level17.amp17 := rfl

theorem gram73_eq : gram73 = TernarySplit.Q73.S73 := rfl
theorem psi73_eq : psi73_0 = TernarySplit.Q73.psi73_0 := rfl
theorem emb73_eq : emb73 = GrossPrime.Q73.emb73 := rfl
theorem amp73_eq : amp73 = Corners.ShaAmplitude.Level73.amp73 := rfl

theorem gram89_eq : gram89 = TernarySplit.Q89.S89 := rfl
theorem psi89_eq : psi89_0 = TernarySplit.Q89.psi89_0 := rfl
theorem emb89_eq : emb89 = GrossPrime.Q89.emb89 := rfl
theorem amp89_eq : amp89 = Corners.ShaAmplitude.Level89.amp89 := rfl

theorem gram113_eq : gram113 = TernarySplit.Q113.S113 := rfl
theorem psi113_eq : psi113_0 = TernarySplit.Q113.psi113_0 := rfl
theorem emb113_eq : emb113 = GrossPrime.Q113.emb113 := rfl
theorem amp113_eq : amp113 = Corners.ShaAmplitude.Level113.amp113 := rfl

end BSDFamilies.Bridge
