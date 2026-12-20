/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.Criterion

/-!
# A single prime in the half-amplitude

When |A/2| is a prime p distinct from the level and twisting prime, it
suffices to supply the formula for the reduction type at p. We use the same
primary inequalities as `Criterion`, isolating this one application so that
the unused formula drops out of the hypotheses of a concrete example.
-/

@[expose] public section

open WeierstrassCurve TauTrack.Corners.InertTwists TauTrack.BSDBridge
open TauCeti.Multiquadratic TauTrack.GrossPrime

namespace TauTrack.External

private theorem ratio_val {r : ℕ} [hr : Fact r.Prime] (B : ℤ) :
    padicValRat r ((B : ℚ) ^ 2) = 2 * (B.natAbs.factorization r : ℤ) := by
  rw [padicValRat.pow, padicValRat.of_int, padicValInt, Nat.factorization_def _ hr.out]
  rfl

private theorem away_two {r : ℕ} (hr : r.Prime) (h : r ≠ 2) :
    Nat.factorization 4 r = 0 ∧ Nat.factorization 2 r = 0 := by
  have hn : ¬ r ∣ 2 := fun hd => h ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (fun hd => hn (hr.dvd_of_dvd_pow (n := 2) hd)),
    Nat.factorization_eq_zero_of_not_dvd hn⟩

/-- A prime half-amplitude requires just one good-prime formula. All inputs from
the literature are propositions from `Sources`. -/
theorem prime_half {N q p e : ℕ} [hN : Fact N.Prime] [NeZero N] [hq : Fact q.Prime]
    [hp : Fact p.Prime] {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
    {A a t n : ℤ} {h4 : q % 4 = 3}
    (H : TraceResult N q E W A) (F : BaseFacts E N e a) (T : TwistFacts E W N q e h4)
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) (hW : W = E.quadraticTwistOf (t : ℚ) (n : ℚ))
    (hq5 : 5 ≤ q) (ho : OrdinaryAt E q) (hb : (A / 2).natAbs = p)
    (hp2 : p ≠ 2) (hpN : p ≠ N) (hpq : p ≠ q) (he : ¬ p ∣ e)
    (K : KatoBound) (Ad : AdditiveTwistFormula)
    (source : (OrdinaryAt E p ∧ OrdinaryFormula) ∨ (ap E p = 0 ∧ SupersingularFormula)) :
    Nat.card W.sha = p ^ 2 ∧ FormalConjectures.StrongBSD W.toAffine := by
  have D := H.toFamilyData
  have hc := centralValue_of_gross H.toGrossCentral
  have hr : ((A / 2 : ℤ) : ℚ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (half_ne_zero D)))
  have hq2 : q ≠ 2 := by omega
  have tw : TwistBy E W (-(q : ℤ)) :=
    ⟨(isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr,
      by omega, t, n, ht, hW⟩
  have good : ∀ (r : ℕ) [Fact r.Prime], (r : ℤ) ∣ -(q : ℤ) → GoodAt E r := by
    intro r hr hd
    rw [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hr.out hq.out] at hd
    subst r
    exact F.good q T.distinct.symm
  have at_p : FormulaAt W p (((A / 2 : ℤ) : ℚ) ^ 2) := by
    rcases source with ⟨h, O⟩ | ⟨h, S⟩
    · exact O W p _ hp2 ((T.ordinary_iff hpq).mpr h) (D.image p hp2)
        ⟨N, hN, Ne.symm hpN, T.multiplicative, by rwa [T.valuation]⟩ hc hr H.finite
    · refine S E W _ p _ F.semistable hp2 (F.good p hpN) h tw good ?_ hc hr H.finite
      rwa [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp.out hq.out]
  have P : PrimaryParts N q W A := by
    constructor
    · intro r hr' hr2 hrq
      have : Fact r.Prime := ⟨hr'⟩
      have b := (K W _ hc hr).2 r hr2 (fun ha => hrq (T.additive_iff.mp ha)) (D.image r hr2)
      obtain ⟨h₄,h₂⟩ := away_two hr' hr2
      rw [UpperAt, torsionOrder, D.tamagawa, D.torsion, ratio_val, h₄, h₂] at b
      omega
    · have b := Ad E W _ q _ F.semistable hq5 ho (D.image q hq2) tw good
        (dvd_neg.mpr dvd_rfl) hc hr H.finite
      obtain ⟨h₄,h₂⟩ := away_two hq.out hq2
      rw [FormulaTorsionAt, torsionOrder, D.tamagawa, D.torsion, ratio_val, h₄, h₂] at b
      omega
    · intro r hr' _ _
      by_cases h : r = p
      · subst r
        rw [FormulaAt, D.tamagawa, ratio_val, (away_two hp.out hp2).1] at at_p
        omega
      · rw [hb, Nat.factorization_eq_zero_of_not_dvd
          (mt (Nat.prime_dvd_prime_iff_eq hr' hp.out).mp h)]
        simp
  have hn : ¬ N ∣ (A / 2).natAbs := by
    rwa [hb, Nat.prime_dvd_prime_iff_eq hN.out hp.out, eq_comm]
  simpa only [predicted, hb] using (order_of_parts H P).2.2.2 hn

end TauTrack.External
