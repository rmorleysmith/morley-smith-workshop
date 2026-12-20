/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NodeDescent

/-!
# All finite places for prime twists of semistable integral equations

For odd modulus m, require coprimality with the positive exponents of
the original discriminant. There is no restriction on the number of nodes,
their splitting, or ramification of the quadratic field at those nodes.
Use Tate's algorithm at q and the multiplicative index at every old node.
-/

@[expose] public section

open WeierstrassCurve TauCeti IsDedekindDomain NumberField ValuativeRel IsLocalRing
open TauTrack.Corners.BSD99 TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField

namespace TauTrack.Corners.InertTwists

variable {q : ℕ} [hq : Fact q.Prime] {t b : ℤ} {K : Type} [Field K] [NumberField K]

/-- All the local conditions at once for the odd descent moduli. -/
def OddLocal (W : WeierstrassCurve ℚ) (q : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ¬ (q : ℤ) ∣ NumberField.discr K → ∀ m : ℕ, Nat.Coprime 2 m →
      ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W m w

theorem semistable_twist_vanish (V : WeierstrassCurve ℤ) (hc : IsCoprime V.c₄ V.Δ)
    (h4 : q % 4 = 3) (h : t^2 - 4*b = -(q : ℤ)) (hd : ¬ (q : ℤ) ∣ V.Δ)
    (hK : Module.finrank ℚ K = 2) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    {m : ℕ} (ho : Nat.Coprime 2 m)
    (hm : ∀ p : ℕ, p.Prime → p ∣ V.Δ.natAbs → Nat.Coprime (V.Δ.natAbs.factorization p) m)
    (w : HeightOneSpectrum (𝓞 K)) :
    DescentClassesVanishAt ((V⁄ℚ).quadraticTwistOf (t : ℚ) (b : ℚ)) m w := by
  let p : ℕ := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ))
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ))).2
  by_cases hq' : p = q
  · exact twist_vanish V h4 h hd hK hu ho w hq'
  have hbase : (V.quadraticTwistOf t b).baseChange ℚ =
      (V⁄ℚ).quadraticTwistOf (t : ℚ) (b : ℚ) := by rw [baseChange_quadraticTwistOf]; rfl
  rw [← hbase]
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hq0 : ¬ (p : ℤ) ∣ -(q : ℤ) := by
    rw [dvd_neg, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp hq.out]
    exact hq'
  have hpow (j : ℕ) : ¬ (p : ℤ) ∣ (-(q : ℤ))^j := fun h' ↦ hq0 (hpr.dvd_of_dvd_pow h')
  by_cases hpΔ : (p : ℤ) ∣ V.Δ
  · have h0 : V.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun hz ↦ hd (hz.symm ▸ dvd_zero _))
    have hdvd := Int.natCast_dvd.mp hpΔ
    let n := V.Δ.natAbs.factorization p
    have hn : n ≠ 0 := (hp.factorization_pos_of_dvd h0 hdvd).ne'
    have hpn : (p : ℤ)^n ∣ V.Δ := by
      rw [← Nat.cast_pow, Int.natCast_dvd]
      exact Nat.ordProj_dvd _ _
    obtain ⟨u,hv⟩ := hpn
    have hpu : ¬ (p : ℤ) ∣ u := by
      intro h'
      apply Nat.pow_succ_factorization_not_dvd h0 hp
      change p^(n+1) ∣ V.Δ.natAbs
      rw [← Int.natCast_dvd, Nat.cast_pow, pow_succ, hv]
      exact mul_dvd_mul_left _ h'
    refine node_vanish hK _ hp (n := n) (u := (-(q : ℤ))^6 * u) ?_
      (hpr.not_dvd_mul (hpow 6) hpu) ?_ hn (hm p hp hdvd) ho w rfl
    · rw [Δ_quadraticTwistOf, h, hv]; ring
    · rw [c₄_quadraticTwistOf, h]
      exact hpr.not_dvd_mul (hpow 2) (fun h' ↦ hpr.not_isUnit (hc.isUnit_of_dvd' h' hpΔ))
  · obtain ⟨_,_⟩ := hasGoodReduction_over_K_of_not_dvd (V.quadraticTwistOf t b) w (by
      rw [Δ_quadraticTwistOf, h]
      exact hpr.not_dvd_mul (hpow 6) hpΔ)
    exact descentClassesVanishAt_of_good hK _ _ w

/-- Prime-power discriminant with exponent 2^a, for every a including zero. -/
theorem oddLocal_of_power {p a : ℕ} (hp : p.Prime)
    (V : WeierstrassCurve ℤ) (hc : IsCoprime V.c₄ V.Δ) (hΔ : V.Δ.natAbs = p^(2^a))
    (h4 : q % 4 = 3) (hne : q ≠ p) (h : t^2 - 4*b = -(q : ℤ)) :
    OddLocal ((V⁄ℚ).quadraticTwistOf (t : ℚ) (b : ℚ)) q := by
  have hd : ¬ (q : ℤ) ∣ V.Δ := by
    rw [Int.natCast_dvd, hΔ]
    exact fun d ↦ hne ((Nat.prime_dvd_prime_iff_eq hq.out hp).mp (hq.out.dvd_of_dvd_pow d))
  intro K _ _ hK hu m ho w
  refine semistable_twist_vanish V hc h4 h hd hK hu ho ?_ w
  intro r hr dr
  rw [hΔ] at dr ⊢
  have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow dr)
  rw [he, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
  exact ho.pow_left _

open TauTrack.NeumannSetzer TauTrack.BSDLadder.Level17

theorem oddLocal_ns {k : ℤ} {p : ℕ} (hp : p.Prime) (he : (p : ℤ) = (4*k+1)^2 + 64)
    (h4 : q % 4 = 3) (hne : q ≠ p) (h : t^2 - 4*b = -(q : ℤ)) :
    OddLocal ((nsE1 k).quadraticTwistOf (t : ℚ) (b : ℚ)) q ∧
    OddLocal ((nsE2 k).quadraticTwistOf (t : ℚ) (b : ℚ)) q := by
  constructor
  · exact oddLocal_of_power (a := 1) hp _ (isCoprime_c₄_Δ_nsCurve1 he)
      (by simp [Δ_nsCurve1 he]) h4 hne h
  · exact oddLocal_of_power (a := 0) hp _ (isCoprime_c₄_Δ_nsCurve2 he)
      (by simp [Δ_nsCurve2 he]) h4 hne h

theorem oddLocal17 (h4 : q % 4 = 3) (hne : q ≠ 17) (h : t^2 - 4*b = -(q : ℤ)) :
    OddLocal (E17Q.quadraticTwistOf (t : ℚ) (b : ℚ)) q :=
  oddLocal_of_power (a := 2) (p := 17) (by decide) _
    TauTrack.GenusOneBSD.isCoprime_c₄_Δ_curve17a1 (by rw [Δ_curve17a1]; decide) h4 hne h

end TauTrack.Corners.InertTwists
