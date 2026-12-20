/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.GrossIntegralFamilies
public import TauTrack.Corners.InertTwists.BipartiteComparison
public import TauTrack.GrossPrime.Q17GrossSmall

/-!
# Discriminant −3 and the 5-primary test at discriminant −227

At −3, the three inert levels give 3 on the uncorrected class sum
and 1 after division in ℤ. At −227, a direct ternary count gives
the full predicted order 25 at level 17. No 5-layer is constructed.
-/

@[expose] public section

open NumberField TauCeti TauCeti.Multiquadratic
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.Corners.Embeddings TauTrack.Corners.ShaAmplitude
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossPrime

noncomputable section
namespace TauTrack.Corners.InertTwists.GrossIntegral

open TauTrack.GrossZagier WeierstrassCurve TauTrack.BSDBridge TauTrack.BSDLadder.Level17
open TauTrack.Corners.ShaAmplitude.Level17 TauTrack.Corners.ShaAmplitude.Level89
open TauTrack.Corners.ShaAmplitude.Level113 TauTrack.TernarySplit.Q17 TauTrack.GrossPrime.Q17

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem amp17_neg_three : amp17 (-3) = 2 := by
  rw [amp17_of_emb emb17_neg_three]
  norm_num

theorem inert_three : ¬ IsSquare (17 : ZMod 3) ∧ ¬ IsSquare (89 : ZMod 3) ∧
    ¬ IsSquare (113 : ZMod 3) ∧ IsSquare (73 : ZMod 3) := by
  refine ⟨?_,?_,?_,1,by decide⟩
  all_goals rintro ⟨x,hx⟩; fin_cases x <;> contradiction

theorem corner_three :
    let h4 : 3 % 4 = 3 := by decide
    (period17 h4 inert_three.1 = 3 ∧ normalized17 h4 inert_three.1 = 1) ∧
    (period89 h4 inert_three.2.1 = 3 ∧ normalized89 h4 inert_three.2.1 = 1) ∧
    (period113 h4 inert_three.2.2.1 = 3 ∧ normalized113 h4 inert_three.2.2.1 = 1) := by
  intro h4
  rw [period17_eq,normalized17_eq,period89_eq,normalized89_eq,period113_eq,normalized113_eq]
  norm_num [unitIndex,amp17_neg_three,amp89_neg_three,amp113_neg_three]

theorem emb17_m227 : emb17 (-227) = ![0,10] := by
  funext i
  fin_cases i
  · change (ternSet (S17 0) (-(-227))).ncard = 0
    rw [neg_neg,ncard_ternSet_eq (S17 0) 227 9 3 3 (tf_box (S17 0) 227 9 3 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
    decide +kernel
  · change (ternSet (S17 1) (-(-227))).ncard = 10
    rw [neg_neg,ncard_ternSet_eq (S17 1) 227 6 5 3 (tf_box (S17 1) 227 6 5 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
    decide +kernel

theorem amp17_m227 : amp17 (-227) = -10 := by
  rw [amp17_of_emb emb17_m227]
  norm_num

local instance : Fact (Nat.Prime 227) := ⟨by norm_num⟩

local instance : (E17Q.quadraticTwistOf 1 57).IsElliptic :=
  twist_elliptic E17Q (q := 227) (by norm_num)

theorem inert_m227 : ¬ IsSquare (17 : ZMod 227) := by
  rintro ⟨x,hx⟩
  exact (by decide +kernel : ∀ x : ZMod 227, 17 ≠ x*x) x hx

theorem period17_m227 : period17 (by decide) inert_m227 = -5 := by
  rw [period17_eq]
  norm_num [unitIndex, amp17_m227]

theorem five_test_17_m227 : FamilyData (E17Q.quadraticTwistOf 1 57) (-10) := by
  have h := odd_twist17 (t := 1) (n := 57) (by decide) inert_m227 (by norm_num)
  simpa only [Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, amp17_m227] using h

theorem strong_iff_twenty_five :
    FormalConjectures.StrongBSD (E17Q.quadraticTwistOf 1 57).toAffine ↔
      Nat.card (E17Q.quadraticTwistOf 1 57).sha = 25 :=
  five_test_17_m227.strong_iff_card

open Bipartite

/-- For a half-amplitude equal in absolute value to one odd prime p,
a layer at p alone reduces the entire problem to residual Selmer tests. -/
theorem residual_iff_prime {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {A : ℤ} (h : FamilyData W A) {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2)
    (hA : (A/2).natAbs = p) (L : Layer W A p) :
    FormalConjectures.StrongBSD W.toAffine ↔
      selmerSize W p ≠ 1 ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≠ p → selmerSize W ℓ = 1 := by
  have h1 : (A/2).natAbs.factorization p = 1 := by
    rw [hA,Nat.Prime.factorization_self hp.out]
  have hu : selmerSize W (testOrder (predicted A) p) ∣ p ^ (predicted A).factorization p :=
    ⟨_,(L.count h).symm⟩
  have away {ℓ : ℕ} (hl : ℓ.Prime) (hne : ℓ ≠ p) :
      (predicted A).factorization ℓ = 0 := by
    rw [predicted_valuation,hA,Nat.factorization_eq_zero_of_not_dvd,mul_zero]
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq hl hp.out).mp hd)
  rw [h.strong_iff_selmer,← L.residual_iff h h2 h1,← L.lower_iff h]
  constructor
  · intro he
    exact ⟨(he p hp.out h2).symm.dvd,fun ℓ hl h2' hne => by
      simpa [testOrder,away hl hne] using he ℓ hl h2'⟩
  rintro ⟨hlower,haway⟩ ℓ hl h2'
  by_cases he : ℓ = p
  · subst ℓ
    exact Nat.dvd_antisymm hu hlower
  simpa [testOrder,away hl he] using haway ℓ hl h2' he

theorem residual_iff_twenty_five (L : Layer (E17Q.quadraticTwistOf 1 57) (-10) 5) :
    FormalConjectures.StrongBSD (E17Q.quadraticTwistOf 1 57).toAffine ↔
      selmerSize (E17Q.quadraticTwistOf 1 57) 5 ≠ 1 ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≠ 5 →
        selmerSize (E17Q.quadraticTwistOf 1 57) ℓ = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact residual_iff_prime five_test_17_m227 (by decide) (by decide) L

end TauTrack.Corners.InertTwists.GrossIntegral
