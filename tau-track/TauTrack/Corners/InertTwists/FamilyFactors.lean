/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.HalfAmplitude
public import TauTrack.Corners.InertTwists.OddSelmer
public import TauTrack.Corners.InertTwists.TwistTorsion
public import TauTrack.Corners.InertTwists.TwistTamagawa
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import all TauTrack.Corners.InertTwists.OddImage
import all TauTrack.Corners.InertTwists.SharpDescent
import all TauTrack.Corners.ShaAmplitude.Package
import all TauTrack.Corners.Twists.Rule
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.IsogenyBSD.TwoIsogenyDescent
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.NeumannSetzer.Descent

/-!
# Cancellation of the finite local and rational factors

All first Neumann–Setzer models at prime conductor and 17a1 admit the
same short model after twisting. This section uses no L-value hypothesis.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauTrack.IsogenyBSD
open TauTrack.NeumannSetzer TauTrack.BSDLadder.Level17

namespace TauTrack.Corners.InertTwists

structure ArithmeticFactors (W : WeierstrassCurve ℚ) [W.IsElliptic] : Prop where
  clean : CleanTwo W
  image : FullOddImage W
  torsion : Nat.card (AddCommGroup.torsion W.toAffine.Point) = 2
  tamagawa : W.tamagawaProduct (R := ℤ) = 4

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]

theorem ArithmeticFactors.points (a : ArithmeticFactors W) : Nat.card W.toAffine.Point = 2 :=
  (card_point_eq_card_torsion_of_finrank_eq_zero W a.clean.1).trans a.torsion

theorem ArithmeticFactors.quotient (a : ArithmeticFactors W) :
    ShaAmplitude.shaQuotient W = (Nat.card W.sha : ℝ) := by
  rw [ShaAmplitude.shaQuotient, a.tamagawa, a.torsion]
  push_cast
  ring

variable {q p : ℕ} [hq : Fact q.Prime] {t n : ℤ}

-- Record the two changes from TwistModels.ns_twist_clean and twist17_clean
-- as explicit witnesses for the torsion and local calculations.
omit [Fact q.Prime] in
theorem ns_twist_change {t n : ℚ} (k : ℤ) (h : t^2 - 4*n = -(q : ℚ)) :
    ∃ C : VariableChange ℚ, C • (nsE1 k).quadraticTwistOf t n =
      twoIsogenyTarget (lhsA (nsU k) q) (lhsB q) := by
  have hn : n = (t^2 + q) / 4 := by linarith
  subst n
  refine ⟨⟨Units.mk0 (1/2) (by norm_num), (nsU k : ℚ) * q / 4,
      -t / 2, -(nsU k : ℚ) * q * t / 8⟩, ?_⟩
  ext <;> simp [twoIsogenyTarget, twoTorsionCurveQ, lhsA, lhsB, nsE1, nsU,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, quadraticTwistOf, variableChange_a₁,
      variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring

omit [Fact q.Prime] in
theorem twist17_change {t n : ℚ} (h : t^2 - 4*n = -(q : ℚ)) :
    ∃ C : VariableChange ℚ, C • E17Q.quadraticTwistOf t n =
      twoIsogenyTarget (lhsA (-15) q) (lhsB q) := by
  have hn : n = (t^2 + q) / 4 := by linarith
  subst n
  refine ⟨⟨Units.mk0 (1/2) (by norm_num), -11 * q / 4,
    -t / 2, 15 * q * t / 8⟩, ?_⟩
  ext <;> simp [twoIsogenyTarget, twoTorsionCurveQ, lhsA, lhsB, E17Q,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, quadraticTwistOf, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring

theorem arithmetic_of_model {u : ℤ} (hp : p.Prime) (h4 : q % 4 = 3)
    (hi : ¬ IsSquare (p : ZMod q)) (he : u^2 + 64 = p ∨ (p = 17 ∧ u = -15))
    (V : WeierstrassCurve ℤ) (hv : V.baseChange ℚ = W)
    (hd : V.Δ = -((u^2 + 64)^2 * (q : ℤ)^6))
    (hc : ∃ C : VariableChange ℚ, C • W = twoIsogenyTarget (lhsA u q) (lhsB q))
    (hc₂ : CleanTwo W) (him : FullOddImage W) : ArithmeticFactors W := by
  subst W
  obtain ⟨C,hC⟩ := hc
  exact ⟨hc₂, him, card_torsion_twist hp (he.imp_right And.right) C hC him.no_odd,
    tamagawaProduct_twist hp h4 hi he V hd C hC⟩

attribute [local instance] isElliptic_nsE1

theorem arithmetic_ns {k : ℤ} (hp : p.Prime) (he : (p : ℤ) = (4*k+1)^2 + 64)
    (h4 : q % 4 = 3) (hi : ¬ IsSquare (p : ZMod q)) (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic (nsE1 k) (q := q) (t := t) (n := n) (by exact_mod_cast h)
    ArithmeticFactors ((nsE1 k).quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic (nsE1 k) ht
  refine arithmetic_of_model (u := 4*k+1) hp h4 hi (.inl he.symm)
    ((nsCurve1 k).quadraticTwistOf t n) ?_ ?_ (ns_twist_change k ht)
    (ns_twist_clean hp he h4 hi ht).1 (fullOddNS hp he)
  · rw [baseChange_quadraticTwistOf]; rfl
  · rw [Δ_quadraticTwistOf, h, Δ_nsCurve1_poly]; ring

theorem arithmetic17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    ArithmeticFactors (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E17Q ht
  refine arithmetic_of_model (u := -15) (p := 17) (by decide) h4 (by simpa using hi)
    (.inr ⟨rfl,rfl⟩) (curve17a1.quadraticTwistOf t n) ?_ ?_ (twist17_change ht)
    (twist17_clean h4 hi ht) fullOdd17
  · rw [baseChange_quadraticTwistOf]; rfl
  · rw [Δ_quadraticTwistOf, h, Δ_curve17a1]; ring

end TauTrack.Corners.InertTwists
