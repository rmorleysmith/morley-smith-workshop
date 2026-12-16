/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P11m103.DescentModel
import TauTrack.RankTwoTwist.L11.Local11
import TauTrack.RankTwoTwist.P19m83.DescentPrimes

/-!
# The 2-descent for `E = 11a1 ⊗ χ₋₁₀₃`: the three primes above 103

In the cubic field `K = ℚ(θ)`, `θ³ − 2θ² + 2 = 0`, of discriminant `−44`, the prime 103 splits
completely: `(2θ² − 2θ + 3)(−4θ² + 5θ + 1)(4θ² − 4θ − 1) = 103 (θ − 1)` with `θ − 1` a unit, and
the three factors have norms `103`, `−103`, `103` (`norm_int_π₁`, `norm_int_π₂`, `norm_int_π₃`, by
`L11.norm_int_quad`). They are the primes with `θ ≡ 22, 12, 71 (mod 103)`.

* `eq_of_onehundredthree_mem`: a prime containing 103 is one of the three.
* `two_dvd_of_onehundredthree_mem`: for a unit of square norm with even valuation at the primes
  `w₁ = (2θ² − 2θ + 3)` and `w₃ = (4θ² − 4θ − 1)`, the valuation at every prime above 103 is even:
  the 103-adic valuation of the norm is `v_{w₁} + v_{w₂} + v_{w₃}`
  (`P19m83.Descent.additive_eq_of_three_primes`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD TauTrack.S52
open TauTrack.RankTwoTwist.L11 (norm_int_quad norm_int_intCast isMaximal_span_of_natAbs_norm)
open TauTrack.RankTwoTwist.P19m83.Descent (additive_eq_of_three_primes not_dvd_norm_of_notMem₃)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P11m103.Descent

/-! ### 1. The primes above 103 in the cubic field of discriminant `−44` -/

section Cubic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 3 - 2 * X ^ 2 + 2)
  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)

include hmin hgen

/-- `N(2θ² − 2θ + 3) = 103`. -/
theorem norm_int_π₁ : Algebra.norm ℤ (2 * θ ^ 2 - 2 * θ + 3) = 103 := by
  have h := norm_int_quad hmin hgen 3 (-2) 2
  push_cast at h
  rw [show (2 * θ ^ 2 - 2 * θ + 3 : 𝓞 K) = 3 + -2 * θ + 2 * θ ^ 2 by ring, h]

/-- `N(−4θ² + 5θ + 1) = −103`. -/
theorem norm_int_π₂ : Algebra.norm ℤ (-4 * θ ^ 2 + 5 * θ + 1) = -103 := by
  have h := norm_int_quad hmin hgen 1 5 (-4)
  push_cast at h
  rw [show (-4 * θ ^ 2 + 5 * θ + 1 : 𝓞 K) = 1 + 5 * θ + -4 * θ ^ 2 by ring, h]

/-- `N(4θ² − 4θ − 1) = 103`. -/
theorem norm_int_π₃ : Algebra.norm ℤ (4 * θ ^ 2 - 4 * θ - 1) = 103 := by
  have h := norm_int_quad hmin hgen (-1) (-4) 4
  push_cast at h
  rw [show (4 * θ ^ 2 - 4 * θ - 1 : 𝓞 K) = -1 + -4 * θ + 4 * θ ^ 2 by ring, h]

omit [NumberField K] hgen in
/-- `(2θ² − 2θ + 3)(−4θ² + 5θ + 1)(4θ² − 4θ − 1) = 103 (θ − 1)`, and `θ − 1` is a unit. -/
theorem prod_primes103 :
    (2 * θ ^ 2 - 2 * θ + 3) * (-4 * θ ^ 2 + 5 * θ + 1) * (4 * θ ^ 2 - 4 * θ - 1) =
      103 * (θ - 1) := by
  linear_combination (-32 * θ ^ 3 + 40 * θ ^ 2 - 64 * θ + 50) * Cubic44.generator_eq hmin

theorem intCast_notMem_span_of_norm {π : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 103) {n : ℤ}
    (hn : ¬ (103 : ℤ) ∣ n) : (n : 𝓞 K) ∉ Ideal.span {π} := by
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hN := congrArg (Algebra.norm ℤ) hc
  rw [map_mul, norm_int_intCast hmin hgen] at hN
  have h103 : (103 : ℤ) ∣ Algebra.norm ℤ π := Int.natAbs_dvd_natAbs.mp (by rw [hπ]; norm_num)
  have h3 : (103 : ℤ) ∣ n ^ 3 := hN ▸ dvd_mul_of_dvd_right h103 _
  exact hn ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h3)

theorem natAbs_norm_π₁ : (Algebra.norm ℤ (2 * θ ^ 2 - 2 * θ + 3)).natAbs = 103 := by
  rw [norm_int_π₁ hmin hgen]; rfl

theorem natAbs_norm_π₂ : (Algebra.norm ℤ (-4 * θ ^ 2 + 5 * θ + 1)).natAbs = 103 := by
  rw [norm_int_π₂ hmin hgen]; rfl

theorem natAbs_norm_π₃ : (Algebra.norm ℤ (4 * θ ^ 2 - 4 * θ - 1)).natAbs = 103 := by
  rw [norm_int_π₃ hmin hgen]; rfl

/-- **The primes above 103**: a prime containing 103 contains one of the three factors of 103,
and equals the maximal ideal it generates. -/
theorem eq_of_onehundredthree_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h103 : (103 : 𝓞 K) ∈ P) :
    P = Ideal.span {2 * θ ^ 2 - 2 * θ + 3} ∨ P = Ideal.span {-4 * θ ^ 2 + 5 * θ + 1} ∨
      P = Ideal.span {4 * θ ^ 2 - 4 * θ - 1} := by
  have hprod : (2 * θ ^ 2 - 2 * θ + 3) * (-4 * θ ^ 2 + 5 * θ + 1) * (4 * θ ^ 2 - 4 * θ - 1) ∈ P := by
    rw [prod_primes103 hmin]
    exact P.mul_mem_right _ h103
  have hmax : ∀ π : 𝓞 K, (Algebra.norm ℤ π).natAbs = 103 → π ∈ P → P = Ideal.span {π} :=
    fun π hπ hπP ↦ ((isMaximal_span_of_natAbs_norm (by norm_num) hπ).eq_of_le hP.ne_top
      ((Ideal.span_singleton_le_iff_mem P).mpr hπP)).symm
  rcases hP.mem_or_mem hprod with h12 | h3
  · rcases hP.mem_or_mem h12 with h1 | h2
    · exact Or.inl (hmax _ (natAbs_norm_π₁ hmin hgen) h1)
    · exact Or.inr (Or.inl (hmax _ (natAbs_norm_π₂ hmin hgen) h2))
  · exact Or.inr (Or.inr (hmax _ (natAbs_norm_π₃ hmin hgen) h3))

private theorem notMem_of_combination {π a b : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 103)
    {n : ℤ} (hn : ¬ (103 : ℤ) ∣ n) (c : 𝓞 K) (hc : (n : 𝓞 K) = c * a + b)
    (hb : b ∈ Ideal.span {π}) : a ∉ Ideal.span {π} := fun ha ↦
  intCast_notMem_span_of_norm hmin hgen hπ hn
    (hc ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ c ha) hb)

theorem π₁_notMem_π₂ : 2 * θ ^ 2 - 2 * θ + 3 ∉ Ideal.span {-4 * θ ^ 2 + 5 * θ + 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₂ hmin hgen) (n := -42) (by norm_num) 1
    (b := (-5 * θ ^ 2 - 3 * θ + 9) * (-4 * θ ^ 2 + 5 * θ + 1))
    (by push_cast; linear_combination (-(20 * θ + 27)) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₂_notMem_π₁ : -4 * θ ^ 2 + 5 * θ + 1 ∉ Ideal.span {2 * θ ^ 2 - 2 * θ + 3} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₁ hmin hgen) (n := 29) (by norm_num) 1
    (b := (-2 * θ ^ 2 + θ + 8) * (2 * θ ^ 2 - 2 * θ + 3))
    (by push_cast; linear_combination (4 * θ + 2) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₁_notMem_π₃ : 2 * θ ^ 2 - 2 * θ + 3 ∉ Ideal.span {4 * θ ^ 2 - 4 * θ - 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₃ hmin hgen) (n := -48) (by norm_num) 1
    (b := (6 * θ ^ 2 + 2 * θ - 13) * (4 * θ ^ 2 - 4 * θ - 1))
    (by push_cast; linear_combination (-(24 * θ + 32)) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₃_notMem_π₁ : 4 * θ ^ 2 - 4 * θ - 1 ∉ Ideal.span {2 * θ ^ 2 - 2 * θ + 3} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₁ hmin hgen) (n := -7) (by norm_num) 1
    (b := (-2) * (2 * θ ^ 2 - 2 * θ + 3))
    (by push_cast; linear_combination (0) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₂_notMem_π₃ : -4 * θ ^ 2 + 5 * θ + 1 ∉ Ideal.span {4 * θ ^ 2 - 4 * θ - 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₃ hmin hgen) (n := -32) (by norm_num) 1
    (b := (4 * θ ^ 2 + θ - 7) * (4 * θ ^ 2 - 4 * θ - 1))
    (by push_cast; linear_combination (-(16 * θ + 20)) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₃_notMem_π₂ : 4 * θ ^ 2 - 4 * θ - 1 ∉ Ideal.span {-4 * θ ^ 2 + 5 * θ + 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₂ hmin hgen) (n := 12) (by norm_num) 1
    (b := (θ ^ 2 + θ - 1) * (-4 * θ ^ 2 + 5 * θ + 1))
    (by push_cast; linear_combination (4 * θ + 7) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- **Outside the three primes above 103, norms are prime to 103.** -/
theorem not_dvd_norm_of_notMem_onehundredthree {x : 𝓞 K} (h₁ : x ∉ Ideal.span {2 * θ ^ 2 - 2 * θ + 3})
    (h₂ : x ∉ Ideal.span {-4 * θ ^ 2 + 5 * θ + 1}) (h₃ : x ∉ Ideal.span {4 * θ ^ 2 - 4 * θ - 1}) :
    ¬ (103 : ℤ) ∣ Algebra.norm ℤ x := by
  have : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  have h := not_dvd_norm_of_notMem₃ (p := 103)
    (fun P hP h103 ↦ eq_of_onehundredthree_mem hmin hgen hP.isPrime (by simpa using h103)) h₁ h₂ h₃
  exact_mod_cast h

end Cubic

/-! ### 2. The primes above 103 in the factor ring, and the parity there -/

section FactorPrimes

variable (p : modelW.toAffine.f.Factors)

theorem mem_span_symm_iff (π : 𝓞 (AdjoinRoot (p : ℚ[X])))
    (b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    b ∈ Ideal.span {(factorEquivW p).symm π} ↔ factorEquivW p b ∈ Ideal.span {π} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨factorEquivW p c, by rw [hc, map_mul, RingEquiv.apply_symm_apply]⟩
  · rintro ⟨c, hc⟩
    exact ⟨(factorEquivW p).symm c, by
      rw [← (factorEquivW p).symm_apply_apply b, hc, map_mul]⟩

theorem map_span_symm (π : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
    (Ideal.span {π}).map (factorEquivW p).symm = Ideal.span {(factorEquivW p).symm π} := by
  rw [Ideal.map_span, Set.image_singleton]

/-- The prime of the factor ring generated by (the preimage of) an element of norm `±103`. -/
noncomputable def primeW (π : 𝓞 (AdjoinRoot (p : ℚ[X])))
    (hπ : (Algebra.norm ℤ π).natAbs = 103) :
    HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) where
  asIdeal := Ideal.span {(factorEquivW p).symm π}
  isPrime := by
    rw [← map_span_symm]
    have := (isMaximal_span_of_natAbs_norm (by norm_num) hπ).isPrime
    exact Ideal.map_isPrime_of_equiv _
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    have h0 : π = 0 := by simpa using congrArg (factorEquivW p) h
    rw [h0, Algebra.norm_zero] at hπ
    exact absurd hπ (by norm_num)

/-- The prime `(2θ² − 2θ + 3)` above 103 (`θ ≡ 22`). -/
noncomputable def w₁ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₁ (minpoly_thetaW p) (adjoin_thetaW p))

/-- The prime `(−4θ² + 5θ + 1)` above 103 (`θ ≡ 12`). -/
noncomputable def w₂ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₂ (minpoly_thetaW p) (adjoin_thetaW p))

/-- The prime `(4θ² − 4θ − 1)` above 103 (`θ ≡ 71`). -/
noncomputable def w₃ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₃ (minpoly_thetaW p) (adjoin_thetaW p))

theorem eq_w_of_onehundredthree_mem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h103w : (103 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal) :
    w = w₁ p ∨ w = w₂ p ∨ w = w₃ p := by
  let e := factorEquivW p
  have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have h103 : (103 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
    have h := Ideal.mem_map_of_mem e h103w
    rwa [map_ofNat] at h
  have hback : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), w.asIdeal.map e = Ideal.span {π} →
      w.asIdeal = Ideal.span {e.symm π} := fun π h ↦ by
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm π} := by rw [h, map_span_symm]
  rcases eq_of_onehundredthree_mem (minpoly_thetaW p) (adjoin_thetaW p) hP h103 with h | h | h
  · exact Or.inl (HeightOneSpectrum.ext (hback _ h))
  · exact Or.inr (Or.inl (HeightOneSpectrum.ext (hback _ h)))
  · exact Or.inr (Or.inr (HeightOneSpectrum.ext (hback _ h)))

/-- **The parity at the primes above 103.** For a unit of square norm with even valuation at
`w₁ = (2θ² − 2θ + 3)` and at `w₃ = (4θ² − 4θ − 1)`, the valuation is even at every prime above 103: the
103-adic valuation of the norm is `v_{w₁} + v_{w₂} + v_{w₃}` (`additive_eq_of_three_primes`). -/
theorem two_dvd_of_onehundredthree_mem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h103w : (103 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hN : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X]))))
    (h₁ : (2 : ℤ) ∣ Multiplicative.toAdd ((w₁ p).valuationOfNeZero u))
    (h₃ : (2 : ℤ) ∣ Multiplicative.toAdd ((w₃ p).valuationOfNeZero u)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  set θ := thetaW p
  let e := factorEquivW p
  have he : ∀ b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p,
      algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b =
        ((e b : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) :=
    fun b ↦ (algebraMap_factorEquivW p b).symm
  have hval103 : padicValRat 103 (103 : ℚ) = 1 := by
    have h := padicValRat.self (p := 103) (by norm_num)
    simpa using h
  have hν₁ : padicValRat 103 (Algebra.norm ℚ (((2 * θ ^ 2 - 2 * θ + 3 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₁ hmin hgen]
    push_cast
    exact hval103
  have hν₂ : padicValRat 103 (Algebra.norm ℚ (((-4 * θ ^ 2 + 5 * θ + 1 :
      𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₂ hmin hgen]
    push_cast
    rw [padicValRat.neg]
    exact hval103
  have hν₃ : padicValRat 103 (Algebra.norm ℚ (((4 * θ ^ 2 - 4 * θ - 1 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₃ hmin hgen]
    push_cast
    exact hval103
  have hNorm := additive_eq_of_three_primes (L := AdjoinRoot (p : ℚ[X])) (w₁ p) (w₂ p) (w₃ p)
    rfl rfl rfl
    (by
      change e.symm (2 * θ ^ 2 - 2 * θ + 3) ∉ Ideal.span {e.symm (-4 * θ ^ 2 + 5 * θ + 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₁_notMem_π₂ hmin hgen)
    (by
      change e.symm (2 * θ ^ 2 - 2 * θ + 3) ∉ Ideal.span {e.symm (4 * θ ^ 2 - 4 * θ - 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₁_notMem_π₃ hmin hgen)
    (by
      change e.symm (-4 * θ ^ 2 + 5 * θ + 1) ∉ Ideal.span {e.symm (2 * θ ^ 2 - 2 * θ + 3)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₂_notMem_π₁ hmin hgen)
    (by
      change e.symm (-4 * θ ^ 2 + 5 * θ + 1) ∉ Ideal.span {e.symm (4 * θ ^ 2 - 4 * θ - 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₂_notMem_π₃ hmin hgen)
    (by
      change e.symm (4 * θ ^ 2 - 4 * θ - 1) ∉ Ideal.span {e.symm (2 * θ ^ 2 - 2 * θ + 3)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₃_notMem_π₁ hmin hgen)
    (by
      change e.symm (4 * θ ^ 2 - 4 * θ - 1) ∉ Ideal.span {e.symm (-4 * θ ^ 2 + 5 * θ + 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₃_notMem_π₂ hmin hgen)
    (ν := fun x ↦ padicValRat 103 (Algebra.norm ℚ x)) (c₁ := 1) (c₂ := 1) (c₃ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy))
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₁)
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₂)
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₃)
    (fun a ha₁ ha₂ ha₃ ↦ by
      rw [he, ← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
      exact padicValInt.eq_zero_of_not_dvd (not_dvd_norm_of_notMem_onehundredthree hmin hgen
        (fun h ↦ ha₁ ((mem_span_symm_iff p _ a).mpr h))
        (fun h ↦ ha₂ ((mem_span_symm_iff p _ a).mpr h))
        (fun h ↦ ha₃ ((mem_span_symm_iff p _ a).mpr h))))
    u
  have hNsq : Even (padicValRat 103 (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) := by
    obtain ⟨q, hq⟩ := hN
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact (Algebra.norm_ne_zero_iff.mpr u.ne_zero) (by rw [hq, mul_zero])
    rw [hq, padicValRat.mul hq0 hq0]
    exact ⟨_, rfl⟩
  rw [hNorm] at hNsq
  obtain ⟨a, ha⟩ := hNsq
  obtain ⟨b, hb⟩ := h₁
  obtain ⟨c, hc⟩ := h₃
  rcases eq_w_of_onehundredthree_mem p w h103w with rfl | rfl | rfl
  · exact ⟨b, hb⟩
  · exact ⟨-a - b - c, by linarith⟩
  · exact ⟨c, hc⟩

end FactorPrimes

end TauTrack.RankTwoTwist.P11m103.Descent
