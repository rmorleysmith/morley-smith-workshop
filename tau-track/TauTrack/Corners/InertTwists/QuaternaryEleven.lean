/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.QuaternaryDatum

/-!
# Testing the all-genera criterion on the existing level-eleven lift

The three matrices and weights are those of YoshidaGenusTwo.yoshidaCusp11.
The arithmetic input uses GrossDefiniteFormula and BochererBridge directly.
-/

open Complex Filter Topology Matrix ModularForm
open UpperHalfPlane hiding I
open scoped Real BigOperators Classical
open TauTrack.Siegel TauTrack.GrossZagier.YoshidaGenusTwo

open TauCeti WeierstrassCurve CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.GrossZagier TauTrack.GrossZagier.SiegelMetaplecticBSD
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.BochererBridge
open TauTrack.Corners.Twists TauTrack.Corners.ShaAmplitude

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauTrack.GrossZagier.QuaternionBrandtSystem TauTrack.GrossZagier.AllGeneraUnification
open TauTrack.GrossZagier.GrossDefiniteFormula TauTrack.S75.TwistFricke

def levelElevenSum : QuaternarySum (Fin 3) where
  gram := ![gram1.G, gram2.G, gram12.G]
  positive := by
    intro i
    fin_cases i
    · exact instPosDefGram1
    · exact instPosDefGram2
    · exact instPosDefGram12
  weight := ![3/12, -2/12, -1/12]

theorem levelEleven_theta {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    levelElevenSum.theta Z = yoshidaCusp11 Z := by
  simp [levelElevenSum, QuaternarySum.theta, Fin.sum_univ_succ, yoshidaCusp11,
    quatLattice11_1, quatLattice11_2, quatLattice11_12]
  ring

theorem levelEleven_coeff (T : Matrix (Fin 2) (Fin 2) ℤ) :
    levelElevenSum.coeff T = yoshidaCoeff11 T := by
  apply (Rat.cast_injective (α := ℂ))
  rw [← yoshidaCusp11Coeff_eq_yoshidaCoeff11]
  simp [levelElevenSum, QuaternarySum.coeff, Fin.sum_univ_succ, yoshidaCusp11Coeff,
    quatLattice11_1, quatLattice11_2, quatLattice11_12]
  ring

def levelElevenArithmetic : levelElevenSum.Arithmetic TauTrack.eta11Form where
  constant := 2/5
  positive := by norm_num
  admits D := ∃ (hD : Int.IsFundamentalDiscr D), chiD hD (11 : ZMod D.natAbs) = -1
  cancel := by
    apply levelElevenSum.vanish_iff.mp
    intro Z
    rw [levelEleven_theta, ← DegreeOne.toSiegel_ofSiegel Z, DegreeOne.toSiegel_val]
    exact yoshidaCusp11_genus1 _
  witness := by
    refine ⟨-3, by decide, isFundamentalDiscr_neg_three,
      ⟨isFundamentalDiscr_neg_three, chiD_11_neg_three⟩, ?_⟩
    rw [levelEleven_coeff, yoshidaCoeff11_principalMat (by decide) (by decide), grossM11_neg_three]
    norm_num
  central {D} _ hn hD hadm := by
    obtain ⟨_,hχ⟩ := hadm
    have hc : chiD hD (11 : ZMod D.natAbs) = -1 := by convert hχ
    have hb := bocherer_central_L_11 hn hD hc
    rw [levelEleven_coeff]
    push_cast
    linear_combination hb

theorem yoshidaCusp11_all_higher (g : ℕ) (hg : 2 ≤ g) :
    ∃ Z : SiegelUpperHalfSpace (Fin g), yoshidaCusp11 Z.1 ≠ 0 := by
  simpa only [levelEleven_theta] using levelElevenArithmetic.nonzero g hg

end TauTrack.Corners.InertTwists
