/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.QuaternaryEleven
import TauTrack.Corners.InertTwists.MetaplecticTwists
import TauTrack.GrossZagier.SiegelMetaplecticBSD37b
import TauTrack.HeegnerDenom.StrongBSD37b
import TauTrack.BSDBridge.Main

/-!
# Matching the actual quaternary witness

At rank zero we can insist that the stored tower is the one constructed from
a specified rational sum of lattices. At one nonzero principal coefficient,
substituting Tate's quotient into the central identity is then equivalent to
matching the leading coefficient. The examples use the existing strong BSD
proofs and identify the original witnesses in all genera.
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

theorem datum11a1_matches : datum11a1.MatchesTateBSD :=
  (matches_iff_strong datum11a1).mpr TauTrack.BSDBridge.strongBSD_curve11a1

theorem datum37b1_matches : datum37b1.MatchesTateBSD :=
  (matches_iff_strong datum37b1).mpr TauTrack.HeegnerDenom.strongBSD_curve37b1

namespace QuaternarySum

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {ι : Type} [Fintype ι]
    (S : QuaternarySum ι) (d : SiegelMetaplecticBSDDatum E)

/-- Identify the entire stored tower, including its coefficient function and
admissibility predicate. -/
def Realizes (a : S.Arithmetic d.f) : Prop :=
  ∃ (h : d.r_aut = 0) (hf : d.f ≠ 0),
    (h ▸ d.towerWitness : TowerChannelWitness d.N d.f 0) = a.tower hf

variable {S d}

theorem tower_eq {N : ℕ} [NeZero N] {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}
    {a b : RankZeroSiegelMetaplecticBSD N f}
    (ht : @a.yoshidaLift = @b.yoshidaLift) (hc : a.yoshidaCoeff = b.yoshidaCoeff)
    (hk : a.brandtConst = b.brandtConst) (hd : a.AdmissibleDiscr = b.AdmissibleDiscr) :
    a = b := by
  cases a
  cases b
  congr

end QuaternarySum

open TauTrack.GrossZagier.QuaternionBrandtSystem TauTrack.GrossZagier.AllGeneraUnification
open TauTrack.GrossZagier.GrossDefiniteFormula TauTrack.S75.TwistFricke
open TauTrack.S52 TauTrack.BSDLadder.EichlerShimura37b TauTrack.BSDLadder.Rank37b

def level37bSum : QuaternarySum (Fin 4) where
  gram := ![gramA.G, gramB.G, gramC.G, gramD.G]
  positive := by
    intro i
    fin_cases i
    · exact instPosDefGramA
    · exact instPosDefGramB
    · exact instPosDefGramC
    · exact instPosDefGramD
  weight := ![1/2, 1/2, -1/2, -1/2]

theorem level37b_theta {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    level37bSum.theta Z = yoshidaCusp37b Z := by
  rw [yoshidaCusp37b_eq]
  simp [level37bSum, QuaternarySum.theta, Fin.sum_univ_succ,
    quatLattice37_A, quatLattice37_B, quatLattice37_C, quatLattice37_D]
  ring

theorem level37b_coeff (T : Matrix (Fin 2) (Fin 2) ℤ) :
    level37bSum.coeff T = yoshidaCoeff37b T := by
  apply (Rat.cast_injective (α := ℂ))
  rw [← yoshidaCusp37bCoeff_eq_yoshidaCoeff37b]
  simp [level37bSum, QuaternarySum.coeff, Fin.sum_univ_succ, yoshidaCusp37bCoeff,
    quatLattice37_A, quatLattice37_B, quatLattice37_C, quatLattice37_D]
  ring

def level37bArithmetic : level37bSum.Arithmetic cusp37b where
  constant := 4/3
  positive := by norm_num
  admits := siegelMetaplecticBSD_37b1.AdmissibleDiscr
  cancel := by
    apply level37bSum.vanish_iff.mp
    intro Z
    rw [level37b_theta, ← DegreeOne.toSiegel_ofSiegel Z, DegreeOne.toSiegel_val]
    exact yoshidaCusp37b_genus1 _
  witness := by
    obtain ⟨D, hn, ha, hb⟩ := siegelMetaplecticBSD_37b1.exists_basepoint
    refine ⟨D, hn, ha.choose, ha, ?_⟩
    rw [level37b_coeff]
    exact hb
  central {D} _ hn hD ha := by
    rw [level37b_coeff]
    exact siegelMetaplecticBSD_37b1.bocherer_central_L hn hD ha

theorem levelEleven_realizes : levelElevenSum.Realizes datum11a1 levelElevenArithmetic := by
  refine ⟨rfl, GrossDefiniteFormula.eta11Form_ne_zero, ?_⟩
  apply QuaternarySum.tower_eq
  · funext n _ _ Z
    exact (levelEleven_theta Z).symm
  · exact funext fun T ↦ (levelEleven_coeff T).symm
  · rfl
  · rfl

theorem level37b_realizes : level37bSum.Realizes datum37b1 level37bArithmetic := by
  refine ⟨rfl, GrossDefiniteFormula.cusp37b_ne_zero, ?_⟩
  apply QuaternarySum.tower_eq
  · funext n _ _ Z
    exact (level37b_theta Z).symm
  · exact funext fun T ↦ (level37b_coeff T).symm
  · rfl
  · rfl

namespace QuaternarySum

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {ι : Type} [Fintype ι]
    (S : QuaternarySum ι) (d : SiegelMetaplecticBSDDatum E)
    (a : S.Arithmetic d.f)

/-- Replace the central value by Tate's quotient at a nonzero principal
coefficient. The identity involves only counts and the auxiliary twist
on the analytic side, besides the fixed Petersson factor. -/
def Matches : Prop :=
  S.Realizes d a ∧ Module.finrank ℤ E.toAffine.Point = 0 ∧
    ∃ (_ : Finite E.sha) (D : ℤ) (_ : NeZero D.natAbs)
      (_ : D < 0) (hD : Int.IsFundamentalDiscr D), a.admits D ∧
      S.coeff (principalMatRed D) ≠ 0 ∧
      (Real.sqrt (D.natAbs : ℝ) : ℂ) * (E.bsdQuotient : ℂ) *
          ModularForm.L two_pos (twistChiD d.N hD d.f) 1 =
        ((a.constant : ℂ) * (Real.pi : ℂ) ^ 2) *
          peterssonInnerCosetsMF d.f (CuspForm.toModularFormₗ d.f) *
          (S.coeff (principalMatRed D) : ℂ) ^ 2

theorem matches_iff : S.Matches d a ↔ S.Realizes d a ∧ d.MatchesTateBSD := by
  have leading (h : d.r_aut = 0) : ModularForm.L two_pos d.f 1 = (d.Q_aut : ℂ) := by
    simpa [h] using d.leadingCoeff_eq
  constructor
  · rintro ⟨hr, hk, hF, D, h₀, hn, hD, ha, hb, he⟩
    refine ⟨hr, hr.choose.trans hk.symm, hF, ?_⟩
    have ht := a.central hn hD ha
    rw [leading hr.choose] at ht
    have hz := (a.tower hr.choose_spec.choose).twist_L_eq_zero_iff hn hD ha
    have hs : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 := by
      exact ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))).ne'
    exact Complex.ofReal_injective (mul_left_cancel₀ hs (mul_right_cancel₀
      (mt hz.mp hb) (ht.trans he.symm)))
  · rintro ⟨hr, hk, hF, he⟩
    obtain ⟨D, hn, hD, ha, hb⟩ := a.witness
    let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hn.ne⟩
    refine ⟨hr, hk.symm.trans hr.choose, hF, D, inferInstance, hn, hD, ha, hb, ?_⟩
    rw [← he, ← leading hr.choose]
    exact a.central hn hD ha

end QuaternarySum

theorem levelEleven_matches : levelElevenSum.Matches datum11a1 levelElevenArithmetic :=
  (QuaternarySum.matches_iff _ _ _).mpr ⟨levelEleven_realizes, datum11a1_matches⟩

theorem level37b_matches : level37bSum.Matches datum37b1 level37bArithmetic :=
  (QuaternarySum.matches_iff _ _ _).mpr ⟨level37b_realizes, datum37b1_matches⟩

end TauTrack.Corners.InertTwists
