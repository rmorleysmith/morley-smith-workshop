/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.Sources
public import TauTrack.External.Progression
public import TauTrack.External.Reduction
public import TauTrack.External.Statement

/-!
# The order of Ш from the cited statements

`PrimaryParts` of `Statement.lean` is derived here from the propositions of `Sources.lean` and
the local facts of `BaseCurves.lean`, `Reduction.lean` and `Ordinary.lean`. The cited
statements enter as hypotheses and nowhere else.

For a member `W` of a family, with `E` ordinary at the twisting prime `q ≥ 5`:

* `parts_of_cited`: the four cited statements give `PrimaryParts`;
* `parts_of_unit`: if `A / 2 = ±1`, the statements `KatoBound` and `AdditiveTwistFormula` alone
  give `PrimaryParts`;
* `criterion17`, `criterion73`, `criterion89`, `criterion113`: the four cited statements give
  `Conclusions` for every member of the family with `q ≥ 5` (at level 17, `q ≡ 7 (mod 8)`, or
  any `q ≥ 5` at which `17a1` is ordinary: `criterion17_of_ordinary`). In particular
  `#Ш(W) = (A / 2)²` and strong BSD hold for `W` when `N ∤ A / 2`;
* `criterion_of_progression`: for every prime `q ≡ 431 (mod 99845896)` the four cited
  statements give `Conclusions` for the twists by `−q` of all four base curves.

Which statement is used at which prime:

| Prime `p` | Field of `PrimaryParts` | Statement |
|---|---|---|
| odd `p ≠ q` | `upper` | `KatoBound` |
| `p = q` | `upper_twist`, `lower` | `AdditiveTwistFormula` |
| `p ∣ A / 2`, `p ∤ 2 N q`, `W` ordinary at `p` | `lower` | `OrdinaryFormula` |
| `p ∣ A / 2`, `p ∤ 2 N q`, `W` supersingular at `p` | `lower` | `SupersingularFormula` |

No statement is used for `lower` at a prime not dividing `A / 2`, where it is trivial.
-/

@[expose] public section

open WeierstrassCurve
open TauTrack.Corners.InertTwists TauTrack.Kolyvagin TauTrack.BSDBridge
open TauCeti.Multiquadratic TauTrack.GrossPrime

namespace TauTrack.External

section General

variable {N q e : ℕ} [hN : Fact N.Prime] [NeZero N] [hq : Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A a : ℤ} {h4 : q % 4 = 3} {t n : ℤ}

private theorem val_sq (B : ℤ) (p : ℕ) [hp : Fact p.Prime] :
    padicValRat p ((B : ℚ) ^ 2) = 2 * (B.natAbs.factorization p : ℤ) := by
  rw [padicValRat.pow, padicValRat.of_int, padicValInt, Nat.factorization_def _ hp.out]
  rfl

private theorem fact_small {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : m ∣ 4) :
    m.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h => hp2 <|
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (n := 2) (h.trans hm))

/-- `PrimaryParts` from Kato's bound, the formula at the twisting prime, and the formula at the
other primes dividing `A / 2`. -/
private theorem parts_core (K : KatoBound) (Ad : AdditiveTwistFormula)
    (H : TraceResult N q E W A) (Bf : BaseFacts E N e a) (T : TwistFacts E W N q e h4)
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) (hW : W = E.quadraticTwistOf (t : ℚ) (n : ℚ))
    (hq5 : 5 ≤ q) (ho : OrdinaryAt E q)
    (hlow : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ N → p ≠ q → p ∣ (A / 2).natAbs →
      FormulaAt W p (((A / 2 : ℤ) : ℚ) ^ 2)) :
    PrimaryParts N q W A := by
  have F := H.toFamilyData
  have hf := H.finite
  have hB : A / 2 ≠ 0 := Int.natAbs_ne_zero.mp (half_ne_zero F)
  have hc := centralValue_of_gross H.toGrossCentral
  have hr : ((A / 2 : ℤ) : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hB)
  have hq2 : q ≠ 2 := by omega
  have htw : TwistBy E W (-(q : ℤ)) :=
    ⟨(isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr,
      by have := hq.out.pos; omega, t, n, ht, hW⟩
  have hgood : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : ℤ) ∣ -(q : ℤ) → GoodAt E ℓ := by
    intro ℓ hℓ hd
    rw [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hℓ.out hq.out] at hd
    subst hd
    exact Bf.good _ T.distinct.symm
  have hqf := Ad E W (-(q : ℤ)) q _ Bf.semistable hq5 ho (F.image q hq2) htw hgood
    (dvd_neg.mpr dvd_rfl) hc hr hf
  rw [FormulaTorsionAt, torsionOrder, F.tamagawa, F.torsion, val_sq (A / 2) q,
    fact_small hq.out hq2 (dvd_refl 4), fact_small hq.out hq2 (by decide : 2 ∣ 4)] at hqf
  refine ⟨?_, by omega, ?_⟩
  · intro p hp hp2 hpq
    have : Fact p.Prime := ⟨hp⟩
    have h := (K W _ hc hr).2 p hp2 (fun ha => hpq (T.additive_iff.mp ha)) (F.image p hp2)
    rw [UpperAt, torsionOrder, F.tamagawa, F.torsion, val_sq (A / 2) p,
      fact_small hp hp2 (dvd_refl 4), fact_small hp hp2 (by decide : 2 ∣ 4)] at h
    omega
  · intro p hp hp2 hpN
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpq : p = q
    · subst hpq
      omega
    by_cases hd : p ∣ (A / 2).natAbs
    · have h := hlow p hp2 hpN hpq hd
      rw [FormulaAt, F.tamagawa, val_sq (A / 2) p, fact_small hp hp2 (dvd_refl 4)] at h
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      omega

/-- **The hypotheses of `Statement.lean` from the cited statements.** For a member `W` of a
family with base curve `E` ordinary at the twisting prime `q ≥ 5`, the four cited statements
give `PrimaryParts`. Here `e ∣ 4` is the valuation at `N` of the minimal discriminant. -/
theorem parts_of_cited (C : Cited) (H : TraceResult N q E W A) (Bf : BaseFacts E N e a)
    (T : TwistFacts E W N q e h4) (he : e ∣ 4)
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) (hW : W = E.quadraticTwistOf (t : ℚ) (n : ℚ))
    (hq5 : 5 ≤ q) (ho : OrdinaryAt E q) : PrimaryParts N q W A := by
  have F := H.toFamilyData
  have hB : A / 2 ≠ 0 := Int.natAbs_ne_zero.mp (half_ne_zero F)
  have hc := centralValue_of_gross H.toGrossCentral
  have hr : ((A / 2 : ℤ) : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hB)
  have htw : TwistBy E W (-(q : ℤ)) :=
    ⟨(isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr,
      by have := hq.out.pos; omega, t, n, ht, hW⟩
  have hgood : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : ℤ) ∣ -(q : ℤ) → GoodAt E ℓ := by
    intro ℓ hℓ hd
    rw [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hℓ.out hq.out] at hd
    subst hd
    exact Bf.good _ T.distinct.symm
  refine parts_core C.kato C.additive H Bf T ht hW hq5 ho fun p hp hp2 hpN hpq _ => ?_
  rcases (goodAt_iff_ordinary_or_supersingular W p).mp (T.good p hpN hpq) with ho' | hs
  · refine C.ordinary W p _ hp2 ho' (F.image p hp2)
      ⟨N, hN, fun h => hpN h.symm, T.multiplicative, fun hd => hp2 ?_⟩ hc hr H.finite
    rw [T.valuation] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      (hp.out.dvd_of_dvd_pow (n := 2) (hd.trans he))
  · have hsE := (T.supersingular_iff hpq).mp hs
    refine C.supersingular E W (-(q : ℤ)) p _ Bf.semistable hp2 hsE.1 (Bf.super_zero p hp2 hsE)
      htw hgood (fun hd => hpq ?_) hc hr H.finite
    rwa [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp.out hq.out] at hd

/-- When `A / 2 = ±1`, Kato's bound and the formula at the twisting prime give
`PrimaryParts`: no lower bound is used. -/
theorem parts_of_unit (K : KatoBound) (Ad : AdditiveTwistFormula) (H : TraceResult N q E W A)
    (Bf : BaseFacts E N e a) (T : TwistFacts E W N q e h4)
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) (hW : W = E.quadraticTwistOf (t : ℚ) (n : ℚ))
    (hq5 : 5 ≤ q) (ho : OrdinaryAt E q) (h1 : (A / 2).natAbs = 1) : PrimaryParts N q W A :=
  parts_core K Ad H Bf T ht hW hq5 ho fun p hp _ _ _ hd => by
    rw [h1] at hd
    exact absurd (Nat.dvd_one.mp hd) hp.out.ne_one

end General

/-! ## The four families -/

section Families

open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
local instance : Fact (Nat.Prime 73) := ⟨prime_73⟩

variable {q : ℕ} [Fact q.Prime] {t n : ℤ}

open TauTrack.Corners.ShaAmplitude.Level17 in
/-- The twists of `17a1` by `−q` with `q ≥ 5` and `17a1` ordinary at `q`: the cited statements
give `Conclusions`. -/
theorem criterion17_of_ordinary (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3)
    (hi : ¬ IsSquare (17 : ZMod q)) (ht : t^2 - 4*n = -(q : ℤ)) (ho : OrdinaryAt E17Q q) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Conclusions 17 (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ))) := by
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing17 h4 hi ht
  exact order_of_parts H (parts_of_cited C H base17 (reduction17 h4 hi ht) (dvd_refl 4) ht rfl
    hq ho)

open TauTrack.Corners.ShaAmplitude.Level17 in
/-- The twists of `17a1` by `−q` with `q ≡ 7 (mod 8)`: the cited statements give `Conclusions`. -/
theorem criterion17 (C : Cited) (h8 : q % 8 = 7) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Conclusions 17 (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ))) :=
  criterion17_of_ordinary C (by omega) (by omega) hi ht (ordinary17 h8 hi)

open TauTrack.Corners.ShaAmplitude.Level73 in
/-- The twists of `73a1` by `−q` with `q ≥ 5`: the cited statements give `Conclusions`. -/
theorem criterion73 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Conclusions 73 (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ))) := by
  have := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing73 h4 hi ht
  exact order_of_parts H (parts_of_cited C H base73 (reduction73 h4 hi ht) (by decide) ht rfl
    hq (ordinary73 hq h4 hi))

open TauTrack.Corners.ShaAmplitude.Level89 in
/-- The twists of `89b1` by `−q` with `q ≥ 5`: the cited statements give `Conclusions`. -/
theorem criterion89 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Conclusions 89 (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ))) := by
  have := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing89 h4 hi ht
  exact order_of_parts H (parts_of_cited C H base89 (reduction89 h4 hi ht) (by decide) ht rfl
    hq (ordinary89 hq h4 hi))

open TauTrack.Corners.ShaAmplitude.Level113 in
/-- The twists of `113a1` by `−q` with `q ≥ 5`: the cited statements give `Conclusions`. -/
theorem criterion113 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Conclusions 113 (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ))) := by
  have := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have H := nonvanishing113 h4 hi ht
  exact order_of_parts H (parts_of_cited C H base113 (reduction113 h4 hi ht) (by decide) ht rfl
    hq (ordinary113 hq h4 hi))

open TauTrack.Corners.ShaAmplitude.Level17 TauTrack.Corners.ShaAmplitude.Level73
  TauTrack.Corners.ShaAmplitude.Level89 TauTrack.Corners.ShaAmplitude.Level113 in
/-- Every prime `q ≡ 431 (mod 99845896)`: the cited statements give `Conclusions` for the twists
by `−q` of all four base curves. Such primes exist above every bound (`progression`). -/
theorem criterion_of_progression (C : Cited) (hr : q ≡ 431 [MOD 99845896])
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Conclusions 17 (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ))) ∧
      Conclusions 73 (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ))) ∧
      Conclusions 89 (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ))) ∧
      Conclusions 113 (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ))) := by
  obtain ⟨h8, h17, h73, h89, h113, -⟩ := ordinary_of_progression hr
  have h4 : q % 4 = 3 := by omega
  exact ⟨criterion17 C h8 h17 ht, criterion73 C (by omega) h4 h73 ht,
    criterion89 C (by omega) h4 h89 ht, criterion113 C (by omega) h4 h113 ht⟩

end Families

end TauTrack.External
