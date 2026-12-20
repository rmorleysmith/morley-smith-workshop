/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ClassThree
public import TauTrack.Corners.InertTwists.ClassLattice
public import TauTrack.Corners.InertTwists.LatticeShape
public import TauTrack.Corners.InertTwists.GrossIntegralExamples

/-!
# The cubic test for 17a1 twisted by −139

The CM count and the four point equations are kernel calculations.
The class field chart, local splitting and two reduction maps remain
arithmetic inputs. See CLASS-FIELD-POINTS for their interpretation.
-/

@[expose] public section

open NumberField TauCeti WeierstrassCurve TauTrack.BSDLadder.Level17
open TauTrack.GrossZagier TauTrack.Corners.ShaAmplitude TauTrack.GrossZagier.GrossGenusTheory
open TauTrack.Corners.ShaAmplitude.Level17 TauTrack.TernarySplit.Q17
open TauTrack.MassFormula TauTrack.Corners.Embeddings TauTrack.Siegel.LatticeCholesky
open TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossPrime TauTrack.GrossPrime.Q17
open scoped Classical NumberField

noncomputable section
namespace TauTrack.Corners.InertTwists.Capitulation.At139

set_option maxHeartbeats 1600000

local instance : Fact (Nat.Prime 139) := ⟨by norm_num⟩
local instance : (E17Q.quadraticTwistOf 1 35).IsElliptic :=
  twist_elliptic E17Q (q := 139) (by norm_num)

/-- Same two ternary lattices and bounds as the count at −227. -/
theorem amplitude : amp17 (-139) = -6 := by
  have e : emb17 (-139) = ![0,6] := by
    funext i
    fin_cases i
    · change (ternSet (S17 0) (-(-139))).ncard = 0
      rw [neg_neg,ncard_ternSet_eq (S17 0) 139 9 3 3 (tf_box (S17 0) 139 9 3 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
      decide +kernel
    · change (ternSet (S17 1) (-(-139))).ncard = 6
      rw [neg_neg,ncard_ternSet_eq (S17 1) 139 6 5 3 (tf_box (S17 1) 139 6 5 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
      decide +kernel
  rw [amp17_of_emb e]
  norm_num

theorem family : FamilyData (E17Q.quadraticTwistOf 1 35) (-6) := by
  have hi : ¬ IsSquare (17 : ZMod 139) := by
    rintro ⟨x,hx⟩
    exact (by decide +kernel : ∀ x : ZMod 139, 17 ≠ x*x) x hx
  have h := odd_twist17 (t := 1) (n := 35) (by decide) hi (by norm_num)
  simpa only [Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, amplitude] using h

variable {K : Type} [Field K] [NumberField K]
    {a : SeparableClosure K} (ha : a^3-8*a-9 = 0)

local notation "V" => (E17Q⁄K)

private theorem on_curve {x y : SeparableClosure K}
    (h : y^2 + x*y + y - x^3 + x^2 + x + 14 = 0) :
    (V⁄(SeparableClosure K)).toAffine.Nonsingular x y := by
  apply Affine.equation_iff_nonsingular.mp
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, E17Q,
    map_one,map_neg,map_ofNat]
  linear_combination h

include ha in
theorem four_points :
    (V⁄(SeparableClosure K)).toAffine.Nonsingular (3*a^2-5) (-13*a^2-9*a+15) ∧
    (V⁄(SeparableClosure K)).toAffine.Nonsingular (3*a+1) (-9*a^2+6*a+37) ∧
    (V⁄(SeparableClosure K)).toAffine.Nonsingular (-a^2+3*a+5) (-4*a^2+4*a+21) ∧
    (V⁄(SeparableClosure K)).toAffine.Nonsingular (-a^2+2*a+7) (-3*a^2+5*a+15) := by
  refine ⟨on_curve ?_,on_curve ?_,on_curve ?_,on_curve ?_⟩
  · linear_combination (-27*a^3+58*a-36)*ha
  · linear_combination (81*a-162)*ha
  · linear_combination (a^3-9*a^2+41*a-54)*ha
  · linear_combination (a^3-6*a^2+12*a-8)*ha

def first : (V).PointCoeff := (V).pointCoeffEquiv (.some _ _ (four_points ha).1)
def third : (V).PointCoeff := (V).pointCoeffEquiv (.some _ _ (four_points ha).2.2.1)

variable {M : Type} [AddCommGroup M] (C : Chart (E17Q⁄K) 3 M)

/-- Reduction at a split prime, projection by #E(k)/3, and coordinates
in the resulting cyclic group. Values are specified on the actual
geometric points after clearing torsion. -/
def Reads (l : M →+ ZMod 3) (P : (V).PointCoeff) (b : ZMod 3) : Prop :=
  ∀ (k : ℕ) (x : M), C.point x = (1+k*3) • P → l x = b

structure Reductions where
  at41 : M →+ ZMod 3
  at283 : M →+ ZMod 3
  first41 : Reads C at41 (first ha) 1
  nextFirst41 : Reads C at41 (C.gen • first ha) 1
  third41 : Reads C at41 (third ha) 1
  nextThird41 : Reads C at41 (C.gen • third ha) 0
  first283 : Reads C at283 (first ha) 1
  nextFirst283 : Reads C at283 (C.gen • first ha) 2
  third283 : Reads C at283 (third ha) 1
  nextThird283 : Reads C at283 (C.gen • third ha) 2

theorem index (R : Reductions ha C)
    (hP : ∀ g ∈ C.χ.ker, g • first ha = first ha)
    (hQ : ∀ g ∈ C.χ.ker, g • third ha = third ha) :
    9 ∣ Nat.card (M ⧸ Difference C.s) := by
  obtain ⟨k,x,hx⟩ := C.clear _ hP
  obtain ⟨j,y,hy⟩ := C.clear _ hQ
  have next (P : (V).PointCoeff) (i : ℕ) (z : M) (hz : (1+i*3) • P = C.point z) :
      C.point (C.s z) = (1+i*3) • (C.gen • P) := by
    rw [← smul_comm, hz, C.action, C.generator,ZMod.val_one,pow_one]
  have ex := next _ _ _ hx
  have ey := next _ _ _ hy
  exact two_lines C.period C.fixed R.at41 R.at283 x y
    ⟨R.first41 _ _ hx.symm, R.nextFirst41 _ _ ex, R.first283 _ _ hx.symm,
      R.nextFirst283 _ _ ex⟩
    ⟨R.third41 _ _ hy.symm, R.nextThird41 _ _ ey, R.third283 _ _ hy.symm,
      R.nextThird283 _ _ ey⟩

theorem lower [IsGalois ℚ K] [IsTotallyComplex K]
    (R : Reductions ha C) (hl : C.Places)
    (hP : ∀ g ∈ C.χ.ker, g • first ha = first ha)
    (hQ : ∀ g ∈ C.χ.ker, g • third ha = third ha)
    (hK : Module.finrank ℚ K = 2) (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    (g : AbsoluteGaloisGroup ℚ) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (hgg : g*g = 1) (b : K) (hb : b^2 = -139) (hgb : g (σ b) ≠ σ b) :
    predicted (-6) ∣ Nat.card (AddSubgroup.torsionBy (E17Q.quadraticTwistOf 1 35).sha 3) := by
  have hs : b^2 = algebraMap ℚ K ((1 : ℚ)^2 - 4*35) := by norm_num [hb]
  let t := SelmerTwist.ofRoot σ (E := E17Q) (t := 1) (n := 35) rfl b hs hgb (3^1)
  have h := C.twist_dvd hl oddBase17 family.points (by decide) hK σ hg hgg t
  exact (index ha C R hP hQ).trans h

/-- With the cyclic character cutting out the splitting field over K,
only the root's field of definition is needed for both point lifts. -/
theorem lower_of_cover [IsGalois ℚ K] [IsTotallyComplex K]
    (H : Cover (E17Q⁄K) 3) (R : Reductions ha H.chart) (hl : H.chart.Places)
    (hfield : ∀ g ∈ H.χ.ker, g a = a)
    (hK : Module.finrank ℚ K = 2) (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    (g : AbsoluteGaloisGroup ℚ) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (hgg : g*g = 1) (b : K) (hb : b^2 = -139) (hgb : g (σ b) ≠ σ b) :
    predicted (-6) ∣ Nat.card (E17Q.quadraticTwistOf 1 35).sha := by
  refine (lower ha H.chart R hl ?_ ?_ hK σ g hg hgg b hb hgb).trans
    (AddSubgroup.card_addSubgroup_dvd_card _)
  · intro u hu
    rw [first, smul_pointCoeffEquiv, Affine.Point.map_some]
    apply congrArg
    rw [Affine.Point.some.injEq]
    simp [hfield u hu, map_ofNat]
  · intro u hu
    rw [third, smul_pointCoeffEquiv, Affine.Point.map_some]
    apply congrArg
    rw [Affine.Point.some.injEq]
    simp [hfield u hu, map_ofNat]

end TauTrack.Corners.InertTwists.Capitulation.At139
