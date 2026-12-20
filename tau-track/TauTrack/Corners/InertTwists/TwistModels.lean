/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistDescent
public import TauTrack.NeumannSetzer.Descent
public import TauTrack.BSDLadder.Curve17a1
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauTrack.Corners.InertTwists.SharpDescent
import all TauTrack.IsogenyBSD.TwoIsogenyDescent
import all TauTrack.S54.Gauss32

/-!
# From the two short models to the workshop curves

Complete the square, translate a rational root to zero, and scale by 1/2.
For 17a1 the same construction works with u = −15 after a translation by D.
The changes below work for every presentation D = t² − 4n = −q.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Isogeny
open TauTrack.IsogenyBSD TauTrack.NeumannSetzer TauTrack.BSDLadder.Level17

namespace TauTrack.Corners.InertTwists

theorem clean_of_change {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (C : VariableChange ℚ) (h : C • W = V) (hv : CleanTwo V) : CleanTwo W := by
  let φ : Isogeny W.toAffine V.toAffine := variableChangeIsogeny C h
  exact ⟨(finrank_point_eq_of_isogeny φ).trans hv.1,
    TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange C h 2 hv.2⟩

variable {q p : ℕ} [hq : Fact q.Prime] {t n : ℚ}

theorem twist_elliptic (W : WeierstrassCurve ℚ) [W.IsElliptic] (h : t^2 - 4*n = -(q : ℚ)) :
    (W.quadraticTwistOf t n).IsElliptic :=
  W.isElliptic_quadraticTwistOf t n (by rw [h]; exact neg_ne_zero.mpr (by exact_mod_cast hq.out.ne_zero))

attribute [local instance] isElliptic_nsE1 isElliptic_nsE2

/-- Both members of every prime-conductor Neumann–Setzer pair. -/
theorem ns_twist_clean {k : ℤ} (hp : p.Prime) (he : (p : ℤ) = (4*k+1)^2 + 64)
    (h4 : q % 4 = 3) (hi : ¬ IsSquare (p : ZMod q)) (h : t^2 - 4*n = -(q : ℚ)) :
    letI := twist_elliptic (nsE1 k) h
    letI := twist_elliptic (nsE2 k) h
    CleanTwo ((nsE1 k).quadraticTwistOf t n) ∧ CleanTwo ((nsE2 k).quadraticTwistOf t n) := by
  have := twist_elliptic (nsE1 k) h
  have := twist_elliptic (nsE2 k) h
  have := isElliptic_twoTorsionCurveQ (lhsB_ne q) (disc_ne (nsU k) q)
  have := isElliptic_twoIsogenyTarget (lhsB_ne q) (disc_ne (nsU k) q)
  obtain ⟨h₂,h₁⟩ := prime_twist_pair (u := nsU k) h4 (by unfold nsU; omega) hp hi (Or.inl he.symm)
  have hn : n = (t^2 + q) / 4 := by linarith
  subst n
  constructor
  · refine clean_of_change ⟨Units.mk0 (1/2) (by norm_num), (nsU k : ℚ) * q / 4,
      -t / 2, -(nsU k : ℚ) * q * t / 8⟩ ?_ h₁
    ext <;> simp [twoIsogenyTarget, twoTorsionCurveQ, lhsA, lhsB, nsE1, nsU,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, quadraticTwistOf, variableChange_a₁,
      variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring
  · refine clean_of_change ⟨Units.mk0 (1/2) (by norm_num), 0, -t / 2, 0⟩ ?_ h₂
    ext <;> simp [twoTorsionCurveQ, lhsA, lhsB, nsE2, nsU,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, quadraticTwistOf, variableChange_a₁,
      variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring

/-- The square-discriminant branch gives the 17a1 model itself. -/
theorem twist17_clean (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (h : t^2 - 4*n = -(q : ℚ)) :
    letI := twist_elliptic E17Q h
    CleanTwo (E17Q.quadraticTwistOf t n) := by
  have := twist_elliptic E17Q h
  have := isElliptic_twoIsogenyTarget (lhsB_ne q) (disc_ne (-15) q)
  have h₁ := (prime_twist_pair (p := 17) (u := -15) h4 (by decide) (by decide)
    (by simpa using hi) (Or.inr (by decide))).2
  have hn : n = (t^2 + q) / 4 := by linarith
  subst n
  refine clean_of_change ⟨Units.mk0 (1/2) (by norm_num), -11 * q / 4,
    -t / 2, 15 * q * t / 8⟩ ?_ h₁
  ext <;> simp [twoIsogenyTarget, twoTorsionCurveQ, lhsA, lhsB, E17Q,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, quadraticTwistOf, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring

end TauTrack.Corners.InertTwists
