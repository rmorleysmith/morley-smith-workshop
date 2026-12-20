/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteSignedLower
import TauTrack.Corners.InertTwists.DerivedWalkReflect
import TauTrack.Corners.InertTwists.ChainMatching

/-!
# Two conductor pairs at squarefree Gross amplitude

For a single odd divisor, use the second pair to start the two passes
on the first. This proves a lower divisor already at depth one. At
squarefree |A/2| those divisors account for the whole predicted order.
The separate upper bound is retained explicitly.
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

theorem Pair.lower_of_second (U : Pair hn hf hi C l r) {ψ : Fin h → ℤ}
    (hD : D = -(q:ℤ))
    (hl : PrimeAt (C₀⁄ℚ) N D p l) (hr : PrimeAt (C₀⁄ℚ) N D p r)
    (g : Positive C ψ (C₀⁄ℚ))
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
    p^2 ∣ selmerSize W p := by
  obtain ⟨hx,hy⟩ := g.singles U hl hr h2
  have hz : (P : ZMod p) = 0 := by
    rw [M.root.normalized,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hdv
  rw [hz,hx,hy] at T
  exact M.square_lower (hd.trans hD) h2 (by rintro rfl; exact hl.away (by simp))
    T hu (S.relaxed hu')

end TauTrack.Corners.InertTwists.Derived

namespace TauTrack.Corners.InertTwists

open TauTrack.GrossZagier.SiegelMetaplecticBSD TauTrack.BSDBridge
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ}

theorem FamilyData.squarefree_lower (h : FamilyData W A) (sq : Squarefree (A/2).natAbs)
    (pairs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (A/2).natAbs → p^2 ∣ selmerSize W p) :
    predicted A ∣ selmerSize W (A/2).natAbs := by
  have hn : (A/2).natAbs ≠ 0 := by have := h.mod_four; omega
  have ho : Odd (A/2).natAbs := by rw [Nat.odd_iff]; have := h.mod_four; omega
  have : NeZero (A/2).natAbs := ⟨hn⟩
  have hf := W.finite_selmerGroup_place (A/2).natAbs (TauTrack.Kolyvagin.placeEmb (K := ℚ))
  have hs : selmerSize W (A/2).natAbs ≠ 0 := Nat.card_pos.ne'
  rw [← Nat.factorization_prime_le_iff_dvd (show predicted A ≠ 0 from pow_ne_zero 2 hn) hs]
  intro p hp
  rw [predicted_valuation]
  by_cases hd : p ∣ (A/2).natAbs
  · have h2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
    let : Fact p.Prime := ⟨hp⟩
    have hl := pairs p hp h2 hd
    apply (hp.pow_dvd_iff_le_factorization hs).mp
    have small := sq.natFactorization_le_one p
    refine dvd_trans (pow_dvd_pow p (show 2 * (A/2).natAbs.factorization p ≤ 2 by omega))
      (hl.trans ?_)
    rw [selmerSize_eq h.points (hp.odd_of_ne_two h2), selmerSize_eq h.points ho]
    apply AddSubgroup.card_dvd_of_le
    intro x hx
    rw [AddSubgroup.torsionBy.nsmul_iff] at hx ⊢
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_of_nsmul_eq_zero hx).trans hd)
  rw [Nat.factorization_eq_zero_of_not_dvd hd, mul_zero]
  exact Nat.zero_le _

theorem FamilyData.squarefree_strong (h : FamilyData W A) (sq : Squarefree (A/2).natAbs)
    (pairs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (A/2).natAbs → p^2 ∣ selmerSize W p)
    (hb : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      selmerSize W (testOrder (predicted A) ℓ) ∣ ℓ ^ (predicted A).factorization ℓ) :
    Nat.card W.sha = predicted A ∧ FormalConjectures.StrongBSD W.toAffine ∧
      ∀ d : SiegelMetaplecticBSDDatum W, d.MatchesTateBSD := by
  have ho : Odd (A/2).natAbs := by rw [Nat.odd_iff]; have := h.mod_four; omega
  have hl := h.squarefree_lower sq pairs
  have : NeZero (A/2).natAbs := ⟨sq.ne_zero⟩
  rw [selmerSize_eq h.points ho] at hl
  have eq := Nat.dvd_antisymm (h.upper hb).2
    (hl.trans (AddSubgroup.card_addSubgroup_dvd_card _))
  have strong := h.strong_iff_card.mpr eq
  exact ⟨eq,strong,fun d => (matches_iff_strong d).mpr strong⟩

end TauTrack.Corners.InertTwists
