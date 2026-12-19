/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteRelax

/-!
# Two ways to use the conductor mixed moment

Either one axis is a site of a raised system (possibly at a different
precision), or a second conductor pair supplies the class at that axis.
The two pairs may share the other prime.
-/

open WeierstrassCurve TauCeti NumberField
open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived

open TauTrack.TernarySplit.General
variable {N h : ℕ} [NeZero h] {a b : ℚ} {C : ClassList N a b h}
    {D : ℤ} {hd : D % 4 = 0 ∨ D % 4 = 1} {l r : ℕ} {i : Fin h}

local notation "H" => ℍ[ℚ,a,0,b]

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

local notation "Cl" => ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))

variable {p : ℕ} [hp : Fact p.Prime] {E : WeierstrassCurve ℚ}

variable {hn hf hi}

open Definite Bipartite TauTrack.Kolyvagin TauTrack.KolyvaginDeep
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {C₀ : WeierstrassCurve ℤ} [(C₀⁄ℚ).IsElliptic]
    {q k : ℕ} [hq : Fact q.Prime] {P : ℤ} {ε : ℕ → ℤ}

theorem Pair.residual_of_second (U : Pair hn hf hi C l r) {ψ : Fin h → ℤ}
    (hD : D = -(q:ℤ)) (_hne : q ≠ 3)
    (hl : PrimeAt (C₀⁄ℚ) N D p l) (hr : PrimeAt (C₀⁄ℚ) N D p r)
    (el : Eigen C ψ l ((C₀⁄ℚ).LFunction l)) (er : Eigen C ψ r ((C₀⁄ℚ).LFunction r))
    (fx : Reflects U.X ψ p) (fy : Reflects U.Y ψ p)
    (M : Model K q N (C₀⁄ℚ) W (amplitude C ψ D) P)
    (hd : NumberField.discr K = D)
    (h2 : p ≠ 2)
    (x : Above K l) (y : Above K r)
    (T : Responds (C₀⁄ℚ) N q (Sum.inl x.w) (Sum.inl y.w) (P : ZMod p) (single U.X ψ hl)
      (single U.Y ψ hr) (U.derived ψ hl hr))
    {m n : ℕ} (U' : Pair hn hf hi C m n)
    (hm : PrimeAt (C₀⁄ℚ) N D p m) (hn' : PrimeAt (C₀⁄ℚ) N D p n)
    (_fresh : l ≠ m ∧ l ≠ n) (u : Above K m) (v : Above K n)
    (S : Seed (C₀⁄ℚ) (Sum.inl x.w) (Sum.inl u.w) (Sum.inl v.w) (U'.derived ψ hm hn'))
    (hdv : p ∣ (amplitude C ψ D/2).natAbs)
    (hu' : IsUnit (U'.derived ψ hm hn')) (hu : IsUnit (U.derived ψ hl hr)) :
    selmerSize W p ≠ 1 := by
  obtain ⟨B⟩ := T.patch_of_seed S hu'
  have hz : (P : ZMod p) = 0 := by
    rw [M.root.normalized,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hdv
  rw [hz,single_zero U.X hl el h2 fx,single_zero U.Y hr er h2 fy] at B
  exact M.residual_of_patch (hd.trans hD) h2 (by rintro rfl; exact hl.away (by simp)) B hu

theorem Pair.raised_of_second (U : Pair hn hf hi C l r) {ψ : Fin h → ℤ}
    (hD : D = -(q:ℤ)) (hne : q ≠ 3)
    (hl : PrimeAt (C₀⁄ℚ) N D p l) (hr : PrimeAt (C₀⁄ℚ) N D p r)
    (el : Eigen C ψ l ((C₀⁄ℚ).LFunction l)) (er : Eigen C ψ r ((C₀⁄ℚ).LFunction r))
    (fx : Reflects U.X ψ p) (fy : Reflects U.Y ψ p)
    (M : Model K q N (C₀⁄ℚ) W (amplitude C ψ D) P)
    (hd : NumberField.discr K = D)
    (h2 : p ≠ 2)
    (x : Above K l) (y : Above K r)
    (T : Responds (C₀⁄ℚ) N q (Sum.inl x.w) (Sum.inl y.w) (P : ZMod p) (single U.X ψ hl)
      (single U.Y ψ hr) (U.derived ψ hl hr))
    {m n : ℕ} (U' : Pair hn hf hi C m n)
    (hm : PrimeAt (C₀⁄ℚ) N D p m) (hn' : PrimeAt (C₀⁄ℚ) N D p n)
    (_fresh : l ≠ m ∧ l ≠ n) (u : Above K m) (v : Above K n)
    (S : Seed (C₀⁄ℚ) (Sum.inl x.w) (Sum.inl u.w) (Sum.inl v.w) (U'.derived ψ hm hn'))
    (hw : FamilyData W (amplitude C ψ D))
    (R : Realization K (C₀⁄ℚ) N q p k ε P)
    (he : PairedJumps p k (modified R.L ∅)) (hk : 1 < k)
    (h1 : (amplitude C ψ D/2).natAbs.factorization p = 1)
    (hu' : IsUnit (U'.derived ψ hm hn')) (hu : IsUnit (U.derived ψ hl hr)) :
    Model.RaisedAt R 1 := by
  obtain ⟨B⟩ := T.patch_of_seed S hu'
  exact U.raised_of_unit hD hne hl hr el er fx fy M hw hd h2 x y B R he hk h1 hu

theorem Pair.raised_of_site {j : ℕ} {sign : ℕ → ℤ}
    (R₀ : Realization K (C₀⁄ℚ) N q p j sign P) (hj : 1 ≤ j)
    (t : Site (C₀⁄ℚ) N q p j sign)
    (U : Pair hn hf hi C t.val r) {ψ : Fin h → ℤ}
    (hD : D = -(q:ℤ)) (hne : q ≠ 3)
    (hl : PrimeAt (C₀⁄ℚ) N D p t.val) (hr : PrimeAt (C₀⁄ℚ) N D p r)
    (el : Eigen C ψ t.val ((C₀⁄ℚ).LFunction t.val)) (er : Eigen C ψ r ((C₀⁄ℚ).LFunction r))
    (fx : Reflects U.X ψ p) (fy : Reflects U.Y ψ p)
    (M : Model K q N (C₀⁄ℚ) W (amplitude C ψ D) P)
    (hd : NumberField.discr K = D)
    (h2 : p ≠ 2)
    (y : Above K r)
    (T : Responds (C₀⁄ℚ) N q (Sum.inl (R₀.L t).w) (Sum.inl y.w) (P : ZMod p) (single U.X ψ hl)
      (single U.Y ψ hr) (U.derived ψ hl hr))
    (hw : FamilyData W (amplitude C ψ D))
    (R : Realization K (C₀⁄ℚ) N q p k ε P)
    (he : PairedJumps p k (modified R.L ∅)) (hk : 1 < k)
    (h1 : (amplitude C ψ D/2).natAbs.factorization p = 1)
    (hu : IsUnit (U.derived ψ hl hr)) : Model.RaisedAt R 1 := by
  obtain ⟨B⟩ := M.patch_of_site h2 R₀ hj t T
  exact U.raised_of_unit hD hne hl hr el er fx fy M hw hd h2 (R₀.L t).toAbove y B R he hk h1 hu

end TauTrack.Corners.InertTwists.Derived
