/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FourNonvanishing

/-!
# The order of `Ш` in the inert twist families: the statement

Let `E` be one of `17a1`, `73a1`, `89b1`, `113a1`, of prime level `N`, let `q ≡ 3 (mod 4)` be a
prime with `N` inert in `ℚ(√−q)`, and let `W` be the twist of `E` by `−q`. Write `A` for the
amplitude of the family and `B = A / 2`, an odd integer.

In the Lean statements the inertness of `N` is the hypothesis `¬ IsSquare (N : ZMod q)`, which
is the same condition by quadratic reciprocity since `q ≡ 3 (mod 4)`, and `W` is
`E.quadraticTwistOf t n` for integers `t`, `n` with `t² − 4n = −q`.

This file separates what is proved in the workshop from what is taken from outside it.

* **Proved here, for every member** (`order_test`): `Ш(W)` is finite of odd order, and strong BSD
  for `W` is the family of equations `v_p(#Ш(W)) = 2 v_p(B)`, one for each odd prime `p`.
* **The hypotheses** (`PrimaryParts`): three statements about the odd primary parts of `Ш(W)`.
  Each is what a cited theorem gives for `W`. The cited theorems are stated as propositions in
  `Sources.lean`, and `Criterion.lean` derives `PrimaryParts` from them for the members with
  `q ≥ 5` at which the base curve is ordinary. Their status is listed in `README.md`.
* **The conclusions** from those hypotheses (`Conclusions`, proved in `order_of_parts`):
  `#Ш(W)` divides `B²` (`PrimaryParts.card_dvd`), the quotient `B² / #Ш(W)` is a power of `N`
  (`PrimaryParts.level_power`), strong BSD is the single equation at `N`
  (`PrimaryParts.strong_iff_level`), and if `N ∤ B` then `#Ш(W) = B²` and strong BSD holds
  (`PrimaryParts.card_eq`, `PrimaryParts.strong`).

Nothing outside this folder imports it.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.External

open TauTrack.Corners.InertTwists TauTrack.BSDBridge

section General

variable {N q : ℕ} {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}

/-! ## Proved in the workshop -/

theorem half_ne_zero (F : FamilyData W A) : (A / 2).natAbs ≠ 0 := by
  have := F.mod_four
  omega

theorem half_odd (F : FamilyData W A) : Odd (A / 2).natAbs := by
  rw [Nat.odd_iff]
  have := F.mod_four
  omega

theorem half_two (F : FamilyData W A) : (A / 2).natAbs.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd
    fun h => Nat.not_even_iff_odd.mpr (half_odd F) (even_iff_two_dvd.mpr h)

omit [W.IsElliptic] in
theorem card_ne_zero (hf : Finite W.sha) : Nat.card W.sha ≠ 0 := by
  have := hf
  exact Nat.card_pos.ne'

theorem card_two (F : FamilyData W A) (hf : Finite W.sha) :
    (Nat.card W.sha).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd
    fun h => Nat.not_even_iff_odd.mpr (F.odd_of_finite hf) (even_iff_two_dvd.mpr h)

/-- **Strong BSD, one odd prime at a time.** For a curve carrying `FamilyData` with finite `Ш`,
strong BSD holds exactly when `v_p(#Ш) = 2 v_p(A / 2)` at every odd prime `p`. -/
theorem strong_iff_primary (F : FamilyData W A) (hf : Finite W.sha) :
    FormalConjectures.StrongBSD W.toAffine ↔ ∀ p : ℕ, p.Prime → p ≠ 2 →
      (Nat.card W.sha).factorization p = 2 * (A / 2).natAbs.factorization p := by
  rw [F.strong_iff_card]
  constructor
  · intro h p _ _
    rw [h, predicted_valuation]
  · intro h
    apply Nat.eq_of_factorization_eq (card_ne_zero hf)
      (show predicted A ≠ 0 from pow_ne_zero 2 (half_ne_zero F))
    intro p
    rw [predicted_valuation]
    by_cases hp : p.Prime
    · by_cases h2 : p = 2
      · rw [h2, card_two F hf, half_two F]
      · exact h p hp h2
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **What is proved for every member of the four families.** A `TraceResult` gives a finite
group `Ш(W)` of odd order, and reduces strong BSD to one equation at each odd prime. The four
theorems `nonvanishing17`, `nonvanishing73`, `nonvanishing89` and `nonvanishing113` supply the
`TraceResult` for every `q` of the family. -/
theorem order_test [Fact N.Prime] [NeZero N] [Fact q.Prime] (H : TraceResult N q E W A) :
    Finite W.sha ∧ Odd (Nat.card W.sha) ∧
      (FormalConjectures.StrongBSD W.toAffine ↔ ∀ p : ℕ, p.Prime → p ≠ 2 →
        (Nat.card W.sha).factorization p = 2 * (A / 2).natAbs.factorization p) :=
  ⟨H.finite, H.odd_of_finite H.finite, strong_iff_primary H.toFamilyData H.finite⟩

/-! ## The hypotheses -/

/-- The statements about the odd primary parts of `Ш(W)` that are taken from outside the
workshop. With `B = A / 2`:

* `upper`: `v_p(#Ш) ≤ 2 v_p(B)` at every odd prime `p ≠ q`;
* `upper_twist`: the same inequality at the twisting prime `q`;
* `lower`: `2 v_p(B) ≤ v_p(#Ш)` at every odd prime `p ≠ N`.

No statement is made about the lower bound at the level `N`. -/
structure PrimaryParts (N q : ℕ) (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) : Prop where
  upper : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q →
    (Nat.card W.sha).factorization p ≤ 2 * (A / 2).natAbs.factorization p
  upper_twist : (Nat.card W.sha).factorization q ≤ 2 * (A / 2).natAbs.factorization q
  lower : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ N →
    2 * (A / 2).natAbs.factorization p ≤ (Nat.card W.sha).factorization p

/-! ## The conclusions -/

namespace PrimaryParts

variable (P : PrimaryParts N q W A)
include P

/-- The two upper bounds give `#Ш ∣ (A / 2)²`. -/
theorem card_dvd (F : FamilyData W A) (hf : Finite W.sha) :
    Nat.card W.sha ∣ predicted A := by
  rw [← Nat.factorization_prime_le_iff_dvd (card_ne_zero hf)
    (show predicted A ≠ 0 from pow_ne_zero 2 (half_ne_zero F))]
  intro p hp
  rw [predicted_valuation]
  by_cases h2 : p = 2
  · rw [h2, card_two F hf]
    exact Nat.zero_le _
  by_cases hq : p = q
  · rw [hq]
    exact P.upper_twist
  exact P.upper p hp h2 hq

/-- The lower bounds give `(A / 2)² ∣ #Ш` once the equation at `N` is known. -/
theorem predicted_dvd (F : FamilyData W A) (hf : Finite W.sha)
    (hN : 2 * (A / 2).natAbs.factorization N ≤ (Nat.card W.sha).factorization N) :
    predicted A ∣ Nat.card W.sha := by
  rw [← Nat.factorization_prime_le_iff_dvd
    (show predicted A ≠ 0 from pow_ne_zero 2 (half_ne_zero F)) (card_ne_zero hf)]
  intro p hp
  rw [predicted_valuation]
  by_cases h2 : p = 2
  · rw [h2, half_two F]
    exact Nat.zero_le _
  by_cases hpN : p = N
  · rw [hpN]
    exact hN
  exact P.lower p hp h2 hpN

/-- **Strong BSD is the equation at the level.** Under the hypotheses, strong BSD for `W` holds
exactly when `v_N(#Ш) = 2 v_N(A / 2)`. -/
theorem strong_iff_level (F : FamilyData W A) (hf : Finite W.sha) :
    FormalConjectures.StrongBSD W.toAffine ↔
      (Nat.card W.sha).factorization N = 2 * (A / 2).natAbs.factorization N := by
  rw [F.strong_iff_card]
  constructor
  · intro h
    rw [h, predicted_valuation]
  · intro h
    exact Nat.dvd_antisymm (P.card_dvd F hf) (P.predicted_dvd F hf h.ge)

/-- **The order of `Ш` when the level does not divide the half-amplitude.** -/
theorem card_eq (F : FamilyData W A) (hf : Finite W.sha) (hN : ¬ N ∣ (A / 2).natAbs) :
    Nat.card W.sha = predicted A := by
  apply Nat.dvd_antisymm (P.card_dvd F hf) (P.predicted_dvd F hf _)
  rw [Nat.factorization_eq_zero_of_not_dvd hN]
  exact Nat.zero_le _

/-- **Strong BSD when the level does not divide the half-amplitude.** -/
theorem strong (F : FamilyData W A) (hf : Finite W.sha) (hN : ¬ N ∣ (A / 2).natAbs) :
    FormalConjectures.StrongBSD W.toAffine :=
  F.strong_iff_card.mpr (P.card_eq F hf hN)

/-- **The discrepancy is supported at the level.** Under the hypotheses, `(A / 2)²` is `#Ш`
times a power of `N`. -/
theorem level_power (F : FamilyData W A) (hf : Finite W.sha) :
    ∃ δ : ℕ, predicted A = Nat.card W.sha * N ^ δ := by
  obtain ⟨m, hm⟩ := P.card_dvd F hf
  have hpred : predicted A ≠ 0 := pow_ne_zero 2 (half_ne_zero F)
  have hc := card_ne_zero hf
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hpred (by rw [hm, mul_zero])
  refine ⟨m.primeFactorsList.length, ?_⟩
  rw [hm]
  congr 1
  apply Nat.eq_prime_pow_of_unique_prime_dvd hm0
  intro d hd hdm
  by_contra hne
  have hpos : 0 < m.factorization d := hd.factorization_pos_of_dvd hm0 hdm
  have hfac : (predicted A).factorization d =
      (Nat.card W.sha).factorization d + m.factorization d := by
    rw [hm, Nat.factorization_mul hc hm0, Finsupp.add_apply]
  rw [predicted_valuation] at hfac
  by_cases h2 : d = 2
  · rw [h2, half_two F, card_two F hf] at hfac
    rw [h2] at hpos
    omega
  · have := P.lower d hd h2 hne
    omega

end PrimaryParts

/-- The conclusions drawn from `PrimaryParts`, with `B = A / 2`: `#Ш ∣ B²`; the quotient is a
power of `N`; strong BSD is the equation `v_N(#Ш) = 2 v_N(B)`; and if `N ∤ B` then `#Ш = B²` and
strong BSD holds. -/
def Conclusions (N : ℕ) (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) : Prop :=
  Nat.card W.sha ∣ predicted A ∧
    (∃ δ : ℕ, predicted A = Nat.card W.sha * N ^ δ) ∧
    (FormalConjectures.StrongBSD W.toAffine ↔
      (Nat.card W.sha).factorization N = 2 * (A / 2).natAbs.factorization N) ∧
    (¬ N ∣ (A / 2).natAbs →
      Nat.card W.sha = predicted A ∧ FormalConjectures.StrongBSD W.toAffine)

/-- **The statement under `PrimaryParts`.** For a curve `W` carrying a `TraceResult`, the
hypotheses `PrimaryParts` give `Conclusions`. -/
theorem order_of_parts [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (H : TraceResult N q E W A) (P : PrimaryParts N q W A) : Conclusions N W A :=
  ⟨P.card_dvd H.toFamilyData H.finite, P.level_power H.toFamilyData H.finite,
    P.strong_iff_level H.toFamilyData H.finite,
    fun h => ⟨P.card_eq H.toFamilyData H.finite h, P.strong H.toFamilyData H.finite h⟩⟩

end General

/-! ## The four families

For every member `W` of a family: `Ш(W)` is finite of odd order, with no hypotheses, and
`PrimaryParts` gives `Conclusions`. -/

section Families

open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
local instance : Fact (Nat.Prime 73) := ⟨prime_73⟩

variable {q : ℕ} [Fact q.Prime] {t n : ℤ}

open TauTrack.Corners.ShaAmplitude.Level17 in
/-- The statement for the twists of `17a1`. -/
theorem order17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    let W := E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    let A := amp17 (-(q : ℤ))
    (Finite W.sha ∧ Odd (Nat.card W.sha)) ∧ (PrimaryParts 17 q W A → Conclusions 17 W A) := by
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing17 h4 hi ht
  exact ⟨⟨H.finite, H.odd_of_finite H.finite⟩, fun P => order_of_parts H P⟩

open TauTrack.Corners.ShaAmplitude.Level73 in
/-- The statement for the twists of `73a1`. -/
theorem order73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    let W := E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    let A := amp73 (-(q : ℤ))
    (Finite W.sha ∧ Odd (Nat.card W.sha)) ∧ (PrimaryParts 73 q W A → Conclusions 73 W A) := by
  have := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing73 h4 hi ht
  exact ⟨⟨H.finite, H.odd_of_finite H.finite⟩, fun P => order_of_parts H P⟩

open TauTrack.Corners.ShaAmplitude.Level89 in
/-- The statement for the twists of `89b1`. -/
theorem order89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    let W := E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    let A := amp89 (-(q : ℤ))
    (Finite W.sha ∧ Odd (Nat.card W.sha)) ∧ (PrimaryParts 89 q W A → Conclusions 89 W A) := by
  have := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing89 h4 hi ht
  exact ⟨⟨H.finite, H.odd_of_finite H.finite⟩, fun P => order_of_parts H P⟩

open TauTrack.Corners.ShaAmplitude.Level113 in
/-- The statement for the twists of `113a1`. -/
theorem order113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    let W := E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    let A := amp113 (-(q : ℤ))
    (Finite W.sha ∧ Odd (Nat.card W.sha)) ∧ (PrimaryParts 113 q W A → Conclusions 113 W A) := by
  have := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing113 h4 hi ht
  exact ⟨⟨H.finite, H.odd_of_finite H.finite⟩, fun P => order_of_parts H P⟩

end Families

end TauTrack.External
