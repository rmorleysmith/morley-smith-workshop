/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.QuaternarySum
public import TauTrack.Corners.InertTwists.FamilyDatum

/-!
# An arithmetic criterion for the rank-zero tower on a twist

The input is a finite rational combination of positive even quaternary
lattices. Require cancellation of its one-vector counts, one nonzero
principal count and the principal Böcherer identity. The theta expansion,
boundary, birth in genus two and twist-vanishing test are then theorems.
-/

@[expose] public section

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

namespace QuaternarySum

variable {ι : Type} [Fintype ι] (S : QuaternarySum ι)
    {N : ℕ} [NeZero N] (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)

/-- Arithmetic input for the quaternary construction. Require a fundamental
base discriminant so that the identity applies there as well. -/
structure Arithmetic where
  constant : ℚ
  positive : 0 < constant
  admits : ℤ → Prop
  cancel : ∀ T : Matrix (Fin 1) (Fin 1) ℤ, S.coeff T = 0
  witness : ∃ D : ℤ, D < 0 ∧ Int.IsFundamentalDiscr D ∧ admits D ∧
    S.coeff (principalMatRed D) ≠ 0
  central : ∀ {D : ℤ} [NeZero D.natAbs],
    D < 0 → ∀ (hD : Int.IsFundamentalDiscr D), admits D →
      (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
          ModularForm.L two_pos (twistChiD N hD f) 1 =
        ((constant : ℂ) * (Real.pi : ℂ) ^ 2) *
          peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
          (S.coeff (principalMatRed D) : ℂ) ^ 2

variable {S f}

/-- The same count witnesses nonvanishing at all genera ≥ 2. -/
theorem Arithmetic.nonzero (a : S.Arithmetic f) (g : ℕ) (hg : 2 ≤ g) :
    ∃ Z : SiegelUpperHalfSpace (Fin g), S.theta Z.1 ≠ 0 := by
  obtain ⟨D,-,-,-,hd⟩ := a.witness
  exact S.all_higher hd g hg

theorem Arithmetic.central_ne_zero (a : S.Arithmetic f) (hf : f ≠ 0) :
    ModularForm.L two_pos f 1 ≠ 0 := by
  obtain ⟨D,hn,hD,ha,hb⟩ := a.witness
  let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hn.ne⟩
  have hp : peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) ≠ 0 :=
    (GrossProjections.peterssonInnerCosetsMF_self_pos hf).1
  have hc : (a.constant : ℂ) ≠ 0 := by exact_mod_cast a.positive.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  intro hz
  have h := a.central hn hD ha
  simp [hz, hp, hc, hπ, hb] at h

def Arithmetic.tower (a : S.Arithmetic f) (hf : f ≠ 0) :
    RankZeroSiegelMetaplecticBSD N f where
  yoshidaLift := S.theta
  yoshidaCoeff := S.coeff
  brandtConst := a.constant
  brandtConst_pos := a.positive
  AdmissibleDiscr := a.admits
  vanishes_genus1 τ := S.vanish_iff.mpr a.cancel (DegreeOne.toSiegel τ)
  mem_ker_siegelPhi Z := by
    have he := S.vanish_iff.mpr a.cancel Z
    simpa only [he] using S.lower Z
  born_at_genus2 := a.nonzero 2 le_rfl
  hasSum_genus2 hZ := S.expansion hZ
  L_one_ne_zero := a.central_ne_zero hf
  exists_basepoint := by
    obtain ⟨D,hn,-,ha,hb⟩ := a.witness
    exact ⟨D,hn,ha,hb⟩
  bocherer_central_L := a.central
  twist_L_eq_zero_iff := by
    intro D _ hn hD ha
    have hp : peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) ≠ 0 :=
      (GrossProjections.peterssonInnerCosetsMF_self_pos hf).1
    have hc : (a.constant : ℂ) ≠ 0 := by exact_mod_cast a.positive.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h := congrArg (· = (0 : ℂ)) (a.central hn hD ha)
    simpa [mul_eq_zero, hp, hc, hn.ne, hπ, a.central_ne_zero hf] using h

/-- The twisted Γ₀ form is nonzero because its first coefficient is one. -/
theorem form_ne_zero (C : AnalyticRankZeroTwist) [C.E.IsElliptic] :
    twistChiD0 C.hD C.f ≠ 0 := by
  intro he
  have h : (C.E.LFunction 1 : ℂ) = (qExpansion 1 (twistChiD0 C.hD C.f)).coeff 1 := by
    rw [qExpansion_twistChiD0]
    exact C.coeff_F 1
  rw [C.E.isMultiplicative_LFunction.map_one, he] at h
  have h0 : (⇑(0 : CuspForm ((Gamma0 (C.N * C.D.natAbs ^ 2)).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h
  simp at h

def forTwist (C : AnalyticRankZeroTwist) [C.E.IsElliptic]
    (a : S.Arithmetic (twistChiD0 C.hD C.f)) :
    RankZeroSiegelMetaplecticBSD (C.N * C.D.natAbs ^ 2) (twistChiD0 C.hD C.f) :=
  a.tower (form_ne_zero C)

end QuaternarySum

end TauTrack.Corners.InertTwists
