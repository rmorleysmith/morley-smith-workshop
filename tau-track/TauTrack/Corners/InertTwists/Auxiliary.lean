/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.Instances.QuadraticSplit
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# One auxiliary quadratic field for every prime dividing a prescribed modulus

Dirichlet's theorem gives arbitrarily large primes r ≡ −1 modulo 4M.
Writing r = 4m − 1 makes X² − X + m split with distinct roots 0, 1
modulo every prime dividing M. Use the integral model and split ideals
of HeegnerBridge/Instances/QuadraticSplit. The discriminant estimate of
HeegnerBridge/NonDegenerate separates the two classes at every order of
conductor prime to the chosen level prime.

These are the field and splitting conditions of the classical Heegner
hypothesis. No assertion about the trace of a Heegner point is needed here.
-/

@[expose] public section

open NumberField TauTrack.Index11 TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances
open scoped NumberField

namespace TauTrack.Corners.InertTwists

/-- Data for the individual prime factors of M, simultaneously over the same K. -/
def SplitAuxiliary (M r : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
    (_ : IsTotallyComplex K) (hK : Module.finrank ℚ K = 2),
    discr K = -(r : ℤ) ∧ discr K ≠ -4 ∧ discr K ≠ -3 ∧
    ∀ N : ℕ, ∀ [Fact N.Prime], N ∣ M →
      ¬ (N : ℤ) ∣ discr K ∧
      ∃ H : HeegnerPrime K N, H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)} ∧ H.𝔫 ≠ H.𝔫' ∧
        ∀ f : ℕ, ∀ [NeZero f], ∀ hn : ¬ N ∣ f, H.cls hK f hn ≠ H.cls' hK f hn

theorem splitAuxiliary_of_dvd {M r : ℕ} (hM : M ≠ 0) (hr : r.Prime)
    (hlt : 4 * M ^ 2 < r) (hd : 4 * M ∣ r + 1) : SplitAuxiliary M r := by
  obtain ⟨k,hk⟩ := hd
  let m := (M : ℤ) * k
  have he : 4 * m - 1 = (r : ℤ) := by
    have hx : (r : ℤ) + 1 = 4 * M * k := by exact_mod_cast hk
    unfold m
    linarith
  have hr4 : 4 < r := lt_of_le_of_lt (by nlinarith [Nat.pos_of_ne_zero hM]) hlt
  have hn : -(r : ℤ) < 0 := by omega
  have hd' : 1 + 4 * (-(m : ℚ)) = ((-(r : ℤ)) : ℚ) := by
    exact_mod_cast (show 1 + 4 * (-m) = -(r : ℤ) by omega)
  have : Fact (∀ x : ℚ, x ^ 2 ≠ -(m : ℚ) + 1 * x) :=
    fact_of_one_add_four_mul_neg (hd' ▸ (by exact_mod_cast hn))
  let K := QuadraticAlgebra ℚ (-(m : ℚ)) 1
  have hK : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have : IsGalois ℚ K := isGalois_quadraticAlgebra_one hd' hn
  have : IsTotallyComplex K := isTotallyComplex_quadraticAlgebra_one hd' hn
  have hD : discr K = -(r : ℤ) :=
    discr_quadraticAlgebra_one hd' hn
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hr)).squarefree (by omega)
  have hsf : Squarefree (4 * m - 1) := by
    rw [he]
    exact (Nat.prime_iff_prime_int.mp hr).squarefree
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK, hD,
    by omega, by omega, ?_⟩
  intro N hN hNM
  have hltN : 4 * N ^ 2 < r := lt_of_le_of_lt (by gcongr; exact Nat.le_of_dvd (by omega) hNM) hlt
  have hrN : (N : ℤ) ∣ (0 : ℤ)^2 - 0 + m := by
    simpa [m] using dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hNM) (k : ℤ)
  have hnd : ¬ (N : ℤ) ∣ 2 * (0 : ℤ) - 1 := by
    simp only [mul_zero, zero_sub, dvd_neg]
    exact_mod_cast (show ¬ N ∣ 1 from fun hx ↦ hN.out.ne_one (Nat.dvd_one.mp hx))
  let H := splitHeegnerPrime hsf hN.out hrN hnd
  have hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)} := splitIdeal_mul_splitIdeal' hN.out hrN hnd
  have hne : H.𝔫 ≠ H.𝔫' := splitIdeal_ne_splitIdeal' hsf hN.out hrN hnd
  refine ⟨?_, H, hmul, hne, ?_⟩
  · rw [hD, dvd_neg, Int.natCast_dvd_natCast]
    intro hx
    have := (Nat.prime_dvd_prime_iff_eq hN.out hr).mp hx
    nlinarith
  · intro f hf hnf
    apply cls_ne_cls'_of_lt hK H f hmul hne hnf
    rw [hD, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (r : ℤ))]
    have hf1 : 1 ≤ (f : ℤ)^2 := by
      have hf' : 1 ≤ (f : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hf.out
      nlinarith
    exact lt_of_lt_of_le (by exact_mod_cast hltN : 4 * (N : ℤ)^2 < (r : ℤ))
      (le_mul_of_one_le_left (by positivity) hf1)

/-- The same field supplies splitting at all prescribed primes, with no bound on |D|. -/
theorem exists_splitAuxiliary {M : ℕ} (hM : M ≠ 0) (X : ℕ) :
    ∃ r > X, r.Prime ∧ 4 * M ^ 2 < r ∧ 4 * M ∣ r + 1 ∧ SplitAuxiliary M r := by
  have hc : Nat.Coprime (4 * M - 1) (4 * M) :=
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  obtain ⟨r,hX,hr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max X (4 * M ^ 2))
    (by omega : 4 * M ≠ 0) hc
  have hd : 4 * M ∣ r + 1 := by
    have h := hmod.add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 4 * M)] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨hx,hl⟩ := max_lt_iff.mp hX
  exact ⟨r,hx,hr,hl,hd,splitAuxiliary_of_dvd hM hr hl hd⟩

end TauTrack.Corners.InertTwists
