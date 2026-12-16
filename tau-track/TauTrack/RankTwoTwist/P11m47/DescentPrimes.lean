/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P11m47.DescentModel
import TauTrack.RankTwoTwist.L11.Local11
import TauTrack.RankTwoTwist.P19m83.DescentPrimes

/-!
# The 2-descent for `E = 11a1 ⊗ χ₋₄₇`: the three primes above 47

In the cubic field `K = ℚ(θ)`, `θ³ − 2θ² + 2 = 0`, of discriminant `−44`, the prime 47 splits
completely: `(−3θ² + 4θ + 1)(2θ² − 4θ − 1)(3θ² − 2θ − 1) = −47`, and the three factors have norms
`−47`, `47`, `47` (`norm_int_π₁`, `norm_int_π₂`, `norm_int_π₃`, by `L11.norm_int_quad`). They are
the primes with `θ ≡ 22, 43, 31 (mod 47)`.

* `eq_of_fortyseven_mem`: a prime containing 47 is one of the three.
* `two_dvd_of_fortyseven_mem`: for a unit of square norm with even valuation at the primes
  `w₁ = (−3θ² + 4θ + 1)` and `w₃ = (3θ² − 2θ − 1)`, the valuation at every prime above 47 is even:
  the 47-adic valuation of the norm is `v_{w₁} + v_{w₂} + v_{w₃}`
  (`P19m83.Descent.additive_eq_of_three_primes`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD TauTrack.S52
open TauTrack.RankTwoTwist.L11 (norm_int_quad norm_int_intCast isMaximal_span_of_natAbs_norm)
open TauTrack.RankTwoTwist.P19m83.Descent (additive_eq_of_three_primes not_dvd_norm_of_notMem₃)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P11m47.Descent

/-! ### 1. The primes above 47 in the cubic field of discriminant `−44` -/

section Cubic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 3 - 2 * X ^ 2 + 2)
  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)

include hmin hgen

/-- `N(−3θ² + 4θ + 1) = −47`. -/
theorem norm_int_π₁ : Algebra.norm ℤ (-3 * θ ^ 2 + 4 * θ + 1) = -47 := by
  have h := norm_int_quad hmin hgen 1 4 (-3)
  push_cast at h
  rw [show (-3 * θ ^ 2 + 4 * θ + 1 : 𝓞 K) = 1 + 4 * θ + -3 * θ ^ 2 by ring, h]

/-- `N(2θ² − 4θ − 1) = 47`. -/
theorem norm_int_π₂ : Algebra.norm ℤ (2 * θ ^ 2 - 4 * θ - 1) = 47 := by
  have h := norm_int_quad hmin hgen (-1) (-4) 2
  push_cast at h
  rw [show (2 * θ ^ 2 - 4 * θ - 1 : 𝓞 K) = -1 + -4 * θ + 2 * θ ^ 2 by ring, h]

/-- `N(3θ² − 2θ − 1) = 47`. -/
theorem norm_int_π₃ : Algebra.norm ℤ (3 * θ ^ 2 - 2 * θ - 1) = 47 := by
  have h := norm_int_quad hmin hgen (-1) (-2) 3
  push_cast at h
  rw [show (3 * θ ^ 2 - 2 * θ - 1 : 𝓞 K) = -1 + -2 * θ + 3 * θ ^ 2 by ring, h]

omit [NumberField K] hgen in
/-- `(−3θ² + 4θ + 1)(2θ² − 4θ − 1)(3θ² − 2θ − 1) = −47`. -/
theorem prod_primes47 :
    (-3 * θ ^ 2 + 4 * θ + 1) * (2 * θ ^ 2 - 4 * θ - 1) * (3 * θ ^ 2 - 2 * θ - 1) = -47 := by
  linear_combination (-18 * θ ^ 3 + 36 * θ ^ 2 + 5 * θ + 24) * Cubic44.generator_eq hmin

theorem intCast_notMem_span_of_norm {π : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 47) {n : ℤ}
    (hn : ¬ (47 : ℤ) ∣ n) : (n : 𝓞 K) ∉ Ideal.span {π} := by
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hN := congrArg (Algebra.norm ℤ) hc
  rw [map_mul, norm_int_intCast hmin hgen] at hN
  have h47 : (47 : ℤ) ∣ Algebra.norm ℤ π := Int.natAbs_dvd_natAbs.mp (by rw [hπ]; norm_num)
  have h3 : (47 : ℤ) ∣ n ^ 3 := hN ▸ dvd_mul_of_dvd_right h47 _
  exact hn ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h3)

theorem natAbs_norm_π₁ : (Algebra.norm ℤ (-3 * θ ^ 2 + 4 * θ + 1)).natAbs = 47 := by
  rw [norm_int_π₁ hmin hgen]; rfl

theorem natAbs_norm_π₂ : (Algebra.norm ℤ (2 * θ ^ 2 - 4 * θ - 1)).natAbs = 47 := by
  rw [norm_int_π₂ hmin hgen]; rfl

theorem natAbs_norm_π₃ : (Algebra.norm ℤ (3 * θ ^ 2 - 2 * θ - 1)).natAbs = 47 := by
  rw [norm_int_π₃ hmin hgen]; rfl

/-- **The primes above 47**: a prime containing 47 contains one of the three factors of 47,
and equals the maximal ideal it generates. -/
theorem eq_of_fortyseven_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h47 : (47 : 𝓞 K) ∈ P) :
    P = Ideal.span {-3 * θ ^ 2 + 4 * θ + 1} ∨ P = Ideal.span {2 * θ ^ 2 - 4 * θ - 1} ∨
      P = Ideal.span {3 * θ ^ 2 - 2 * θ - 1} := by
  have hprod : (-3 * θ ^ 2 + 4 * θ + 1) * (2 * θ ^ 2 - 4 * θ - 1) * (3 * θ ^ 2 - 2 * θ - 1) ∈ P := by
    rw [prod_primes47 hmin]
    exact P.neg_mem_iff.mpr h47
  have hmax : ∀ π : 𝓞 K, (Algebra.norm ℤ π).natAbs = 47 → π ∈ P → P = Ideal.span {π} :=
    fun π hπ hπP ↦ ((isMaximal_span_of_natAbs_norm (by norm_num) hπ).eq_of_le hP.ne_top
      ((Ideal.span_singleton_le_iff_mem P).mpr hπP)).symm
  rcases hP.mem_or_mem hprod with h12 | h3
  · rcases hP.mem_or_mem h12 with h1 | h2
    · exact Or.inl (hmax _ (natAbs_norm_π₁ hmin hgen) h1)
    · exact Or.inr (Or.inl (hmax _ (natAbs_norm_π₂ hmin hgen) h2))
  · exact Or.inr (Or.inr (hmax _ (natAbs_norm_π₃ hmin hgen) h3))

private theorem notMem_of_combination {π a b : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 47)
    {n : ℤ} (hn : ¬ (47 : ℤ) ∣ n) (c : 𝓞 K) (hc : (n : 𝓞 K) = c * a + b)
    (hb : b ∈ Ideal.span {π}) : a ∉ Ideal.span {π} := fun ha ↦
  intCast_notMem_span_of_norm hmin hgen hπ hn
    (hc ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ c ha) hb)

theorem π₁_notMem_π₂ : -3 * θ ^ 2 + 4 * θ + 1 ∉ Ideal.span {2 * θ ^ 2 - 4 * θ - 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₂ hmin hgen) (n := -16) (by norm_num) 1
    (b := (-θ ^ 2 + 4 * θ + 1) * (2 * θ ^ 2 - 4 * θ - 1))
    (by push_cast; linear_combination (2 * θ - 8) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₂_notMem_π₁ : 2 * θ ^ 2 - 4 * θ - 1 ∉ Ideal.span {-3 * θ ^ 2 + 4 * θ + 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₁ hmin hgen) (n := -14) (by norm_num) 1
    (b := (-θ ^ 2 - 2 * θ + 3) * (-3 * θ ^ 2 + 4 * θ + 1))
    (by push_cast; linear_combination (-(3 * θ + 8)) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₁_notMem_π₃ : -3 * θ ^ 2 + 4 * θ + 1 ∉ Ideal.span {3 * θ ^ 2 - 2 * θ - 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₃ hmin hgen) (n := 15) (by norm_num) 1
    (b := (-θ ^ 2 - 2 * θ + 6) * (3 * θ ^ 2 - 2 * θ - 1))
    (by push_cast; linear_combination (3 * θ + 10) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₃_notMem_π₁ : 3 * θ ^ 2 - 2 * θ - 1 ∉ Ideal.span {-3 * θ ^ 2 + 4 * θ + 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₁ hmin hgen) (n := -3) (by norm_num) 1
    (b := (-θ ^ 2 + 2) * (-3 * θ ^ 2 + 4 * θ + 1))
    (by push_cast; linear_combination (-(3 * θ + 2)) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₂_notMem_π₃ : 2 * θ ^ 2 - 4 * θ - 1 ∉ Ideal.span {3 * θ ^ 2 - 2 * θ - 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₃ hmin hgen) (n := 11) (by norm_num) 1
    (b := (-2 * θ ^ 2 + 4) * (3 * θ ^ 2 - 2 * θ - 1))
    (by push_cast; linear_combination (6 * θ + 8) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₃_notMem_π₂ : 3 * θ ^ 2 - 2 * θ - 1 ∉ Ideal.span {2 * θ ^ 2 - 4 * θ - 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₂ hmin hgen) (n := 8) (by norm_num) 1
    (b := (θ ^ 2 - 2 * θ - 1) * (2 * θ ^ 2 - 4 * θ - 1))
    (by push_cast; linear_combination (-(2 * θ - 4)) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- **Outside the three primes above 47, norms are prime to 47.** -/
theorem not_dvd_norm_of_notMem_fortyseven {x : 𝓞 K} (h₁ : x ∉ Ideal.span {-3 * θ ^ 2 + 4 * θ + 1})
    (h₂ : x ∉ Ideal.span {2 * θ ^ 2 - 4 * θ - 1}) (h₃ : x ∉ Ideal.span {3 * θ ^ 2 - 2 * θ - 1}) :
    ¬ (47 : ℤ) ∣ Algebra.norm ℤ x := by
  have : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have h := not_dvd_norm_of_notMem₃ (p := 47)
    (fun P hP h47 ↦ eq_of_fortyseven_mem hmin hgen hP.isPrime (by simpa using h47)) h₁ h₂ h₃
  exact_mod_cast h

end Cubic

/-! ### 2. The primes above 47 in the factor ring, and the parity there -/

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

/-- The prime of the factor ring generated by (the preimage of) an element of norm `±47`. -/
noncomputable def primeW (π : 𝓞 (AdjoinRoot (p : ℚ[X])))
    (hπ : (Algebra.norm ℤ π).natAbs = 47) :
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

/-- The prime `(−3θ² + 4θ + 1)` above 47 (`θ ≡ 100`). -/
noncomputable def w₁ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₁ (minpoly_thetaW p) (adjoin_thetaW p))

/-- The prime `(2θ² − 4θ − 1)` above 47 (`θ ≡ 86`). -/
noncomputable def w₂ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₂ (minpoly_thetaW p) (adjoin_thetaW p))

/-- The prime `(3θ² − 2θ − 1)` above 47 (`θ ≡ 77`), the place of `ev₁₃₁`. -/
noncomputable def w₃ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₃ (minpoly_thetaW p) (adjoin_thetaW p))

theorem eq_w_of_fortyseven_mem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h47w : (47 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal) :
    w = w₁ p ∨ w = w₂ p ∨ w = w₃ p := by
  let e := factorEquivW p
  have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have h47 : (47 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
    have h := Ideal.mem_map_of_mem e h47w
    rwa [map_ofNat] at h
  have hback : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), w.asIdeal.map e = Ideal.span {π} →
      w.asIdeal = Ideal.span {e.symm π} := fun π h ↦ by
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm π} := by rw [h, map_span_symm]
  rcases eq_of_fortyseven_mem (minpoly_thetaW p) (adjoin_thetaW p) hP h47 with h | h | h
  · exact Or.inl (HeightOneSpectrum.ext (hback _ h))
  · exact Or.inr (Or.inl (HeightOneSpectrum.ext (hback _ h)))
  · exact Or.inr (Or.inr (HeightOneSpectrum.ext (hback _ h)))

/-- **The parity at the primes above 47.** For a unit of square norm with even valuation at
`w₁ = (−3θ² + 4θ + 1)` and at `w₃ = (3θ² − 2θ − 1)`, the valuation is even at every prime above 47: the
47-adic valuation of the norm is `v_{w₁} + v_{w₂} + v_{w₃}` (`additive_eq_of_three_primes`). -/
theorem two_dvd_of_fortyseven_mem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h47w : (47 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hN : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X]))))
    (h₁ : (2 : ℤ) ∣ Multiplicative.toAdd ((w₁ p).valuationOfNeZero u))
    (h₃ : (2 : ℤ) ∣ Multiplicative.toAdd ((w₃ p).valuationOfNeZero u)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  set θ := thetaW p
  let e := factorEquivW p
  have he : ∀ b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p,
      algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b =
        ((e b : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) :=
    fun b ↦ (algebraMap_factorEquivW p b).symm
  have hval47 : padicValRat 47 (47 : ℚ) = 1 := by
    have h := padicValRat.self (p := 47) (by norm_num)
    simpa using h
  have hν₁ : padicValRat 47 (Algebra.norm ℚ (((-3 * θ ^ 2 + 4 * θ + 1 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₁ hmin hgen]
    push_cast
    rw [padicValRat.neg]
    exact hval47
  have hν₂ : padicValRat 47 (Algebra.norm ℚ (((2 * θ ^ 2 - 4 * θ - 1 :
      𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₂ hmin hgen]
    push_cast
    exact hval47
  have hν₃ : padicValRat 47 (Algebra.norm ℚ (((3 * θ ^ 2 - 2 * θ - 1 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₃ hmin hgen]
    push_cast
    exact hval47
  have hNorm := additive_eq_of_three_primes (L := AdjoinRoot (p : ℚ[X])) (w₁ p) (w₂ p) (w₃ p)
    rfl rfl rfl
    (by
      change e.symm (-3 * θ ^ 2 + 4 * θ + 1) ∉ Ideal.span {e.symm (2 * θ ^ 2 - 4 * θ - 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₁_notMem_π₂ hmin hgen)
    (by
      change e.symm (-3 * θ ^ 2 + 4 * θ + 1) ∉ Ideal.span {e.symm (3 * θ ^ 2 - 2 * θ - 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₁_notMem_π₃ hmin hgen)
    (by
      change e.symm (2 * θ ^ 2 - 4 * θ - 1) ∉ Ideal.span {e.symm (-3 * θ ^ 2 + 4 * θ + 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₂_notMem_π₁ hmin hgen)
    (by
      change e.symm (2 * θ ^ 2 - 4 * θ - 1) ∉ Ideal.span {e.symm (3 * θ ^ 2 - 2 * θ - 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₂_notMem_π₃ hmin hgen)
    (by
      change e.symm (3 * θ ^ 2 - 2 * θ - 1) ∉ Ideal.span {e.symm (-3 * θ ^ 2 + 4 * θ + 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₃_notMem_π₁ hmin hgen)
    (by
      change e.symm (3 * θ ^ 2 - 2 * θ - 1) ∉ Ideal.span {e.symm (2 * θ ^ 2 - 4 * θ - 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₃_notMem_π₂ hmin hgen)
    (ν := fun x ↦ padicValRat 47 (Algebra.norm ℚ x)) (c₁ := 1) (c₂ := 1) (c₃ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy))
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₁)
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₂)
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₃)
    (fun a ha₁ ha₂ ha₃ ↦ by
      rw [he, ← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
      exact padicValInt.eq_zero_of_not_dvd (not_dvd_norm_of_notMem_fortyseven hmin hgen
        (fun h ↦ ha₁ ((mem_span_symm_iff p _ a).mpr h))
        (fun h ↦ ha₂ ((mem_span_symm_iff p _ a).mpr h))
        (fun h ↦ ha₃ ((mem_span_symm_iff p _ a).mpr h))))
    u
  have hNsq : Even (padicValRat 47 (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) := by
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
  rcases eq_w_of_fortyseven_mem p w h47w with rfl | rfl | rfl
  · exact ⟨b, hb⟩
  · exact ⟨-a - b - c, by linarith⟩
  · exact ⟨c, hc⟩

end FactorPrimes

end TauTrack.RankTwoTwist.P11m47.Descent
