/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.Precision
import TauTrack.SerreDerivative.QExpansion
import TauTrack.CauchyDirichlet.Congruence

/-!
# Ramanujan's tau, divisor reflection and the Brandt congruence

Start from van der Pol's identity in SerreDerivative/QExpansion.
Modulo 60 the convolution disappears. The two complementary idempotents
25 and 36 select the mod 12 and mod 5 terms, respectively. Reflect d to
m/d in the second term. This gives one formula at every index.
-/

open WeierstrassCurve TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Trace
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace TauTrack.Corners.InertTwists

/-- n² modulo 12 and n modulo 5. -/
def tauWeight (n : ℕ) : ℤ := 25 * (n : ℤ)^2 + 36 * n

theorem tauWeight_mul (m n : ℕ) :
    tauWeight (m*n) ≡ tauWeight m * tauWeight n [ZMOD 60] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨10*(m : ℤ)^2*n^2 + 15*m^2*(n : ℤ) + 15*m*(n : ℤ)^2 + 21*m*n, ?_⟩
  simp only [tauWeight, Nat.cast_mul]
  ring

private theorem divisor_reflection {n d : ℕ} (hd : d ∣ n) :
    (60 : ℤ) ∣ (n : ℤ)^2 * (d : ℤ)^3 -
      (25*(n : ℤ)^2*d + 36*n*((n/d : ℕ) : ℤ)) := by
  have hf : ∀ z : ZMod 60, z^5 = 25*z^3 + 36*z := by decide +kernel
  have hn : (n : ZMod 60) = d * ((n/d : ℕ) : ZMod 60) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
  rw [show (60 : ℤ) = ((60 : ℕ) : ℤ) by decide, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  generalize n/d = a at hn ⊢
  push_cast
  rw [hn]
  linear_combination (a : ZMod 60)^2 * hf d

theorem tau_divisor (n : ℕ) :
    ramanujanTau n ≡ tauWeight n * (σ 1 n : ℤ) [ZMOD 60] := by
  have hsum := Finset.dvd_sum (s := n.divisors) (a := (60 : ℤ))
    (f := fun d ↦ (n : ℤ)^2 * (d : ℤ)^3 - (25*(n : ℤ)^2*d + 36*n*((n/d : ℕ) : ℤ)))
    (fun _ hd ↦ divisor_reflection (Nat.dvd_of_mem_divisors hd))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have href : (∑ d ∈ n.divisors, ((n/d : ℕ) : ℤ)) = (σ 1 n : ℤ) := by
    simp [ArithmeticFunction.sigma_eq_sum_div]
  have hd : (60 : ℤ) ∣ (n : ℤ)^2 * (σ 3 n : ℤ) - tauWeight n * (σ 1 n : ℤ) := by
    rw [href] at hsum
    simpa only [ArithmeticFunction.sigma_apply, pow_one, Nat.cast_sum, Nat.cast_pow,
      tauWeight, add_mul] using hsum
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, ramanujanTau_vanDerPol, add_sub_right_comm]
  exact dvd_add hd (dvd_mul_right _ _)

/-- The local Hecke polynomial 1 − X² modulo t gives period two in
the prime exponent, uniformly over all other prime factors. -/
theorem hecke_square_scale {p : ℕ} (hp : p.Prime) {f : ArithmeticFunction ℤ}
    (hf : f.IsMultiplicative) {t a : ℤ}
    (rec : ∀ e : ℕ, f (p^(e+2)) = f p * f (p^(e+1)) - a * f (p^e))
    (hz : f p ≡ 0 [ZMOD t]) (ha : a ≡ -1 [ZMOD t]) (m : ℕ) :
    f (p^2*m) ≡ f m [ZMOD t] := by
  have step (e : ℕ) : f (p^(e+2)) ≡ f (p^e) [ZMOD t] := by
    rw [rec]
    simpa using (hz.mul_right (f (p^(e+1)))).sub (ha.mul_right (f (p^e)))
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨e,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hn
  rw [← mul_assoc, ← pow_add, add_comm 2 e, hf.map_mul_of_coprime
    (hc.pow_left _), hf.map_mul_of_coprime (hc.pow_left _)]
  exact (step e).mul_right _

private theorem sigma_zero_at_prime {p : ℕ} (hp : p.Prime) {t : ℤ}
    (hr : (p : ℤ) ≡ -1 [ZMOD t]) : (σ 1 p : ℤ) ≡ 0 [ZMOD t] := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.divisors hp, Finset.sum_pair hp.ne_one.symm]
  push_cast
  simpa [add_comm] using hr.add_right 1

/-- A repeated prime uses the second term of the Hecke recurrence.
No coprimality between p and the index m is required. -/
theorem tau_square_scale {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : t ∣ 60)
    (hr : (p : ℤ) ≡ -1 [ZMOD t]) (m : ℕ) :
    ramanujanTau (p^2*m) ≡ ramanujanTau m [ZMOD t] := by
  have hz : ramanujanTau p ≡ 0 [ZMOD t] := by
    simpa using ((tau_divisor p).of_dvd ht).trans ((sigma_zero_at_prime hp hr).mul_left (tauWeight p))
  exact hecke_square_scale hp ramanujanTau_isMultiplicative (ramanujanTau_prime_pow hp)
    hz (by simpa using hr.pow 11) m

/-- Sharp converse from the test at index one. The polynomial factor
recovers p+1 even at nonunits modulo 60, without dividing in ZMod 60. -/
theorem tau_square_scale_iff {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : t ∣ 60) :
    (∀ m : ℕ, ramanujanTau (p^2*m) ≡ ramanujanTau m [ZMOD t]) ↔
      (p : ℤ) ≡ -1 [ZMOD t] := by
  refine ⟨fun h ↦ ?_, fun hr ↦ tau_square_scale hp ht hr⟩
  have htau := h 1
  rw [mul_one, ramanujanTau_one] at htau
  have hx := ((tau_divisor (p^2)).of_dvd ht).symm.trans htau
  have hσ : σ 1 (p^2) = 1 + p + p^2 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
  rw [hσ] at hx
  let z := (p : ℤ)
  have hpoly : (tauWeight (p^2) * ((1 + p + p^2 : ℕ) : ℤ) - 1) *
      (z^2 - (1-z^4)*(z+1)) ≡ z+1 [ZMOD 60] := by
    have h60 : ∀ x : ZMod 60,
        ((25*(x^2)^2 + 36*x^2)*(1+x+x^2)-1)*(x^2-(1-x^4)*(x+1)) = x+1 := by decide +kernel
    apply (ZMod.intCast_eq_intCast_iff _ _ 60).mp
    unfold tauWeight z
    push_cast
    exact h60 p
  have hd : t ∣ z+1 := (hpoly.of_dvd ht).dvd_iff.mp
    (dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp hx.symm) _)
  apply Int.ModEq.symm
  rwa [Int.modEq_iff_dvd, sub_neg_eq_add]

theorem sigma_square_scale {p : ℕ} (hp : p.Prime) {t : ℤ}
    (hr : (p : ℤ) ≡ -1 [ZMOD t]) (m : ℕ) :
    (σ 1 (p^2*m) : ℤ) ≡ σ 1 m [ZMOD t] := by
  let f : ArithmeticFunction ℤ := ⟨fun n ↦ (σ 1 n : ℤ), by simp⟩
  have hf : f.IsMultiplicative :=
    ⟨by simp [f], fun hmn ↦ by simp [f, isMultiplicative_sigma.map_mul_of_coprime hmn]⟩
  exact hecke_square_scale hp hf (CauchyDirichlet.sigma_prime_pow_rec 1 hp)
    (sigma_zero_at_prime hp hr) (by simpa using hr) m

theorem Precision.square_scale {ι : Type} [Fintype ι] {W : WeierstrassCurve ℚ} {N : ℕ}
    {v : ι → ℤ} (h : Precision W N v) {t : ℤ}
    (ht : t ∣ (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℤ))
    {p : ℕ} (hp : p.Prime) (hr : (p : ℤ) ≡ -1 [ZMOD t])
    (hN : Nat.Coprime N p) {m : ℕ} (hm : m ≠ 0) :
    W.LFunction (p^2*m) ≡ W.LFunction m [ZMOD t] := by
  have row (a : ℕ) (ha : a ≠ 0) : W.LFunction a ≡ sigmaN N a [ZMOD t] :=
    Int.modEq_iff_dvd.mpr ((h t).2.2.mpr ht a ha)
  refine (row _ (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm)).trans
    (Int.ModEq.trans ?_ (row _ hm).symm)
  simp only [sigmaN, (hN.pow_right 2).dvd_mul_left]
  apply (sigma_square_scale hp hr m).sub
  split
  next hd =>
    rw [Nat.mul_div_assoc _ hd]
    exact (sigma_square_scale hp hr _).mul_left _
  · rfl

/-- Deleting the rescaled copy at level N transports the congruence
to every coefficient, including those divisible by N. -/
theorem Precision.tau {ι : Type} [Fintype ι] {W : WeierstrassCurve ℚ} {N : ℕ}
    {v : ι → ℤ} (h : Precision W N v) {t : ℤ} (ht : t ∣ 60)
    (htor : t ∣ (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℤ))
    (hN : (N : ℤ) ≡ 1 [ZMOD t]) {m : ℕ} (hm : m ≠ 0) :
    ramanujanTau m - (if N ∣ m then ramanujanTau (m/N) else 0) ≡
      tauWeight m * W.LFunction m [ZMOD t] := by
  have hrow : sigmaN N m ≡ W.LFunction m [ZMOD t] :=
    (Int.modEq_iff_dvd.mpr ((h t).2.2.mpr htor m hm)).symm
  refine Int.ModEq.trans ?_ (hrow.mul_left (tauWeight m))
  rw [sigmaN, mul_sub]
  split
  next hd =>
    apply ((tau_divisor m).of_dvd ht).sub
    have he : (m : ℤ) ≡ ((m/N : ℕ) : ℤ) [ZMOD t] := by
      simpa only [one_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd] using
        hN.mul_right ((m/N : ℕ) : ℤ)
    have hw : tauWeight m ≡ tauWeight (m/N) [ZMOD t] :=
      ((he.pow 2).mul_left 25).add (he.mul_left 36)
    refine ((tau_divisor (m/N)).of_dvd ht).trans ?_
    simpa only [one_mul] using hw.symm.mul (hN.symm.mul_right (σ 1 (m/N) : ℤ))
  · simpa using (tau_divisor m).of_dvd ht

/-- Both identities at full torsion precision. -/
def MatchesTau (W : WeierstrassCurve ℚ) (N : ℕ) (t : ℤ) : Prop :=
  (∀ m : ℕ, m ≠ 0 → ramanujanTau m - (if N ∣ m then ramanujanTau (m/N) else 0) ≡
      tauWeight m * W.LFunction m [ZMOD t]) ∧
  (∀ p : ℕ, p.Prime → (p : ℤ) ≡ -1 [ZMOD t] → Nat.Coprime N p →
    ∀ m : ℕ, m ≠ 0 → W.LFunction (p^2*m) ≡ W.LFunction m [ZMOD t])

theorem Precision.matches {ι : Type} [Fintype ι] {W : WeierstrassCurve ℚ} {N : ℕ}
    {v : ι → ℤ} (h : Precision W N v) {t : ℕ} (ht : (t : ℤ) ∣ 60)
    (htor : Nat.card (AddCommGroup.torsion W.toAffine.Point) = t)
    (hN : (N : ℤ) ≡ 1 [ZMOD (t : ℤ)]) : MatchesTau W N t := by
  have hd : (t : ℤ) ∣ (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℤ) := by rw [htor]
  exact ⟨fun _ hm ↦ h.tau ht hd hN hm, fun _ hp hr hc _ hm ↦ h.square_scale hd hp hr hc hm⟩

open TauTrack.S48 TauTrack.BSDLadder.Level17 TauTrack.BSDLadder.Level19
open TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

theorem six_tau :
    MatchesTau E11Q 11 5 ∧
    MatchesTau E17Q 17 4 ∧
    MatchesTau E19Q 19 3 ∧
    MatchesTau E73Q 73 2 ∧
    MatchesTau E89Q 89 2 ∧
    MatchesTau E113Q 113 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact precision11.matches (t := 5) (by decide) card_torsion11
      (by decide)
  · exact precision17.matches (t := 4) (by decide) card_torsion17
      (by decide)
  · exact precision19.matches (t := 3) (by decide) card_torsion19
      (by decide)
  · exact precision73.matches (t := 2) (by decide) card_torsion73
      (by decide)
  · exact precision89.matches (t := 2) (by decide)
      (TauTrack.NeumannSetzer.card_torsion_nsE1 (k := 1) (N := 89) (by decide) (by decide))
      (by decide)
  · exact precision113.matches (t := 2) (by decide)
      (TauTrack.NeumannSetzer.card_torsion_nsE1 (k := -2) (N := 113) (by decide) (by decide))
      (by decide)

end TauTrack.Corners.InertTwists
