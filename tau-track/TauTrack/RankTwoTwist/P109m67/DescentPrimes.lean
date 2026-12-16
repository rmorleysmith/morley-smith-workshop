/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P109m67.DescentModel
import TauTrack.RankTwoTwist.L109.Local109
import TauTrack.RankTwoTwist.P19m83.DescentPrimes

/-!
# The 2-descent for `E = 109a1 ⊗ χ₋₆₇`: the three primes above 67

In the cubic field `K = ℚ(θ)`, `θ³ + θ − 4 = 0`, of discriminant `−436`, the prime 67 splits
completely: `(−θ² − 3θ − 3)(3θ² + 3θ + 7)(2θ² + 2θ − 7) = 67`, and the three factors have norms
`−67`, `67`, `−67` (`norm_int_π₁`, `norm_int_π₂`, `norm_int_π₃`, by `Cubic436.norm_coords`). They
are the primes with `θ ≡ 28, 62, 44 (mod 67)`.

* `eq_of_sixtyseven_mem`: a prime containing 67 is one of the three.
* `two_dvd_of_sixtyseven_mem`: for a unit of square norm with even valuation at the primes
  `w₁ = (−θ² − 3θ − 3)` and `w₃ = (2θ² + 2θ − 7)`, the valuation at every prime above 67 is even:
  the 67-adic valuation of the norm is `v_{w₁} + v_{w₂} + v_{w₃}`
  (`P19m83.Descent.additive_eq_of_three_primes`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD TauTrack.Level109
open TauTrack.RankTwoTwist.L109 (norm_int_quad norm_int_intCast isMaximal_span_of_natAbs_norm)
open TauTrack.RankTwoTwist.P19m83.Descent (additive_eq_of_three_primes not_dvd_norm_of_notMem₃)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P109m67.Descent

/-! ### 1. The primes above 67 in the cubic field of discriminant `−436` -/

section Cubic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 3 + X - 4)
  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)

include hmin hgen

/-- `N(−θ² − 3θ − 3) = −67`. -/
theorem norm_int_π₁ : Algebra.norm ℤ (-θ ^ 2 - 3 * θ - 3) = -67 := by
  have h := norm_int_quad hmin hgen (-3) (-3) (-1)
  push_cast at h
  rw [show (-θ ^ 2 - 3 * θ - 3 : 𝓞 K) = -3 + -3 * θ + -1 * θ ^ 2 by ring, h]

/-- `N(3θ² + 3θ + 7) = 67`. -/
theorem norm_int_π₂ : Algebra.norm ℤ (3 * θ ^ 2 + 3 * θ + 7) = 67 := by
  have h := norm_int_quad hmin hgen 7 3 3
  push_cast at h
  rw [show (3 * θ ^ 2 + 3 * θ + 7 : 𝓞 K) = 7 + 3 * θ + 3 * θ ^ 2 by ring, h]

/-- `N(2θ² + 2θ − 7) = −67`. -/
theorem norm_int_π₃ : Algebra.norm ℤ (2 * θ ^ 2 + 2 * θ - 7) = -67 := by
  have h := norm_int_quad hmin hgen (-7) 2 2
  push_cast at h
  rw [show (2 * θ ^ 2 + 2 * θ - 7 : 𝓞 K) = -7 + 2 * θ + 2 * θ ^ 2 by ring, h]

omit [NumberField K] hgen in
/-- `(−θ² − 3θ − 3)(3θ² + 3θ + 7)(2θ² + 2θ − 7) = 67`. -/
theorem prod_primes67 :
    (-θ ^ 2 - 3 * θ - 3) * (3 * θ ^ 2 + 3 * θ + 7) * (2 * θ ^ 2 + 2 * θ - 7) = 67 := by
  linear_combination (-6 * θ ^ 3 - 30 * θ ^ 2 - 47 * θ - 20) * Cubic436.generator_eq hmin

theorem intCast_notMem_span_of_norm {π : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 67) {n : ℤ}
    (hn : ¬ (67 : ℤ) ∣ n) : (n : 𝓞 K) ∉ Ideal.span {π} := by
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hN := congrArg (Algebra.norm ℤ) hc
  rw [map_mul, norm_int_intCast hmin hgen] at hN
  have h67 : (67 : ℤ) ∣ Algebra.norm ℤ π := Int.natAbs_dvd_natAbs.mp (by rw [hπ]; norm_num)
  have h3 : (67 : ℤ) ∣ n ^ 3 := hN ▸ dvd_mul_of_dvd_right h67 _
  exact hn ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h3)

theorem natAbs_norm_π₁ : (Algebra.norm ℤ (-θ ^ 2 - 3 * θ - 3)).natAbs = 67 := by
  rw [norm_int_π₁ hmin hgen]; rfl

theorem natAbs_norm_π₂ : (Algebra.norm ℤ (3 * θ ^ 2 + 3 * θ + 7)).natAbs = 67 := by
  rw [norm_int_π₂ hmin hgen]; rfl

theorem natAbs_norm_π₃ : (Algebra.norm ℤ (2 * θ ^ 2 + 2 * θ - 7)).natAbs = 67 := by
  rw [norm_int_π₃ hmin hgen]; rfl

/-- **The primes above 67**: a prime containing 67 contains one of the three factors of 67,
and equals the maximal ideal it generates. -/
theorem eq_of_sixtyseven_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h67 : (67 : 𝓞 K) ∈ P) :
    P = Ideal.span {-θ ^ 2 - 3 * θ - 3} ∨ P = Ideal.span {3 * θ ^ 2 + 3 * θ + 7} ∨
      P = Ideal.span {2 * θ ^ 2 + 2 * θ - 7} := by
  have hprod : (-θ ^ 2 - 3 * θ - 3) * (3 * θ ^ 2 + 3 * θ + 7) * (2 * θ ^ 2 + 2 * θ - 7) ∈ P := by
    rw [prod_primes67 hmin]
    exact h67
  have hmax : ∀ π : 𝓞 K, (Algebra.norm ℤ π).natAbs = 67 → π ∈ P → P = Ideal.span {π} :=
    fun π hπ hπP ↦ ((isMaximal_span_of_natAbs_norm (by norm_num) hπ).eq_of_le hP.ne_top
      ((Ideal.span_singleton_le_iff_mem P).mpr hπP)).symm
  rcases hP.mem_or_mem hprod with h12 | h3
  · rcases hP.mem_or_mem h12 with h1 | h2
    · exact Or.inl (hmax _ (natAbs_norm_π₁ hmin hgen) h1)
    · exact Or.inr (Or.inl (hmax _ (natAbs_norm_π₂ hmin hgen) h2))
  · exact Or.inr (Or.inr (hmax _ (natAbs_norm_π₃ hmin hgen) h3))

private theorem notMem_of_combination {π a b : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 67)
    {n : ℤ} (hn : ¬ (67 : ℤ) ∣ n) (c : 𝓞 K) (hc : (n : 𝓞 K) = c * a + b)
    (hb : b ∈ Ideal.span {π}) : a ∉ Ideal.span {π} := fun ha ↦
  intCast_notMem_span_of_norm hmin hgen hπ hn
    (hc ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ c ha) hb)

theorem π₁_notMem_π₂ : -θ ^ 2 - 3 * θ - 3 ∉ Ideal.span {3 * θ ^ 2 + 3 * θ + 7} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₂ hmin hgen) (n := -13) (by norm_num) 1
    (b := (θ ^ 2 - 3 * θ + 2) * (3 * θ ^ 2 + 3 * θ + 7))
    (by push_cast; linear_combination (-(3 * θ - 6)) * Cubic436.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₂_notMem_π₁ : 3 * θ ^ 2 + 3 * θ + 7 ∉ Ideal.span {-θ ^ 2 - 3 * θ - 3} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₁ hmin hgen) (n := 31) (by norm_num) 1
    (b := (-3 * θ ^ 2 + 3 * θ) * (-θ ^ 2 - 3 * θ - 3))
    (by push_cast; linear_combination (-(3 * θ + 6)) * Cubic436.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₁_notMem_π₃ : -θ ^ 2 - 3 * θ - 3 ∉ Ideal.span {2 * θ ^ 2 + 2 * θ - 7} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₃ hmin hgen) (n := 6) (by norm_num) 1
    (b := (-5 * θ ^ 2 - 7 * θ - 15) * (2 * θ ^ 2 + 2 * θ - 7))
    (by push_cast; linear_combination (10 * θ + 24) * Cubic436.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₃_notMem_π₁ : 2 * θ ^ 2 + 2 * θ - 7 ∉ Ideal.span {-θ ^ 2 - 3 * θ - 3} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₁ hmin hgen) (n := 9) (by norm_num) 1
    (b := (-2 * θ ^ 2 + 2 * θ) * (-θ ^ 2 - 3 * θ - 3))
    (by push_cast; linear_combination (-(2 * θ + 4)) * Cubic436.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₂_notMem_π₃ : 3 * θ ^ 2 + 3 * θ + 7 ∉ Ideal.span {2 * θ ^ 2 + 2 * θ - 7} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₃ hmin hgen) (n := -16) (by norm_num) 1
    (b := (11 * θ ^ 2 + 15 * θ + 33) * (2 * θ ^ 2 + 2 * θ - 7))
    (by push_cast; linear_combination (-(22 * θ + 52)) * Cubic436.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₃_notMem_π₂ : 2 * θ ^ 2 + 2 * θ - 7 ∉ Ideal.span {3 * θ ^ 2 + 3 * θ + 7} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₂ hmin hgen) (n := 33) (by norm_num) 1
    (b := (-2 * θ ^ 2 + 10 * θ - 8) * (3 * θ ^ 2 + 3 * θ + 7))
    (by push_cast; linear_combination (6 * θ - 24) * Cubic436.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- **Outside the three primes above 67, norms are prime to 67.** -/
theorem not_dvd_norm_of_notMem_sixtyseven {x : 𝓞 K} (h₁ : x ∉ Ideal.span {-θ ^ 2 - 3 * θ - 3})
    (h₂ : x ∉ Ideal.span {3 * θ ^ 2 + 3 * θ + 7}) (h₃ : x ∉ Ideal.span {2 * θ ^ 2 + 2 * θ - 7}) :
    ¬ (67 : ℤ) ∣ Algebra.norm ℤ x := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have h := not_dvd_norm_of_notMem₃ (p := 67)
    (fun P hP h67 ↦ eq_of_sixtyseven_mem hmin hgen hP.isPrime (by simpa using h67)) h₁ h₂ h₃
  exact_mod_cast h

end Cubic

/-! ### 2. The primes above 67 in the factor ring, and the parity there -/

section FactorPrimes

variable (p : modelW.toAffine.f.Factors)

/-- The prime of the factor ring generated by (the preimage of) an element of norm `±67`. -/
noncomputable def primeW (π : 𝓞 (AdjoinRoot (p : ℚ[X])))
    (hπ : (Algebra.norm ℤ π).natAbs = 67) :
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

/-- The prime `(−θ² − 3θ − 3)` above 67 (`θ ≡ 27`), the place of `PlaceB.ev₆₇`. -/
noncomputable def w₁ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₁ (minpoly_thetaW p) (adjoin_thetaW p))

/-- The prime `(3θ² + 3θ + 7)` above 67 (`θ ≡ 52`). -/
noncomputable def w₂ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₂ (minpoly_thetaW p) (adjoin_thetaW p))

/-- The prime `(2θ² + 2θ − 7)` above 67 (`θ ≡ 39`), the place of `ev₆₇`. -/
noncomputable def w₃ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₃ (minpoly_thetaW p) (adjoin_thetaW p))

theorem eq_w_of_sixtyseven_mem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h67w : (67 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal) :
    w = w₁ p ∨ w = w₂ p ∨ w = w₃ p := by
  let e := factorEquivW p
  have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have h67 : (67 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
    have h := Ideal.mem_map_of_mem e h67w
    rwa [map_ofNat] at h
  have hback : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), w.asIdeal.map e = Ideal.span {π} →
      w.asIdeal = Ideal.span {e.symm π} := fun π h ↦ by
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm π} := by rw [h, map_span_symm]
  rcases eq_of_sixtyseven_mem (minpoly_thetaW p) (adjoin_thetaW p) hP h67 with h | h | h
  · exact Or.inl (HeightOneSpectrum.ext (hback _ h))
  · exact Or.inr (Or.inl (HeightOneSpectrum.ext (hback _ h)))
  · exact Or.inr (Or.inr (HeightOneSpectrum.ext (hback _ h)))

/-- **The parity at the primes above 67.** For a unit of square norm with even valuation at
`w₁ = (−θ² − 3θ − 3)` and at `w₃ = (2θ² + 2θ − 7)`, the valuation is even at every prime above 67: the
67-adic valuation of the norm is `v_{w₁} + v_{w₂} + v_{w₃}` (`additive_eq_of_three_primes`). -/
theorem two_dvd_of_sixtyseven_mem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h67w : (67 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hN : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X]))))
    (h₁ : (2 : ℤ) ∣ Multiplicative.toAdd ((w₁ p).valuationOfNeZero u))
    (h₃ : (2 : ℤ) ∣ Multiplicative.toAdd ((w₃ p).valuationOfNeZero u)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  set θ := thetaW p
  let e := factorEquivW p
  have he : ∀ b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p,
      algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b =
        ((e b : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) :=
    fun b ↦ (algebraMap_factorEquivW p b).symm
  have hval67 : padicValRat 67 (67 : ℚ) = 1 := by
    have h := padicValRat.self (p := 67) (by norm_num)
    simpa using h
  have hν₁ : padicValRat 67 (Algebra.norm ℚ (((-θ ^ 2 - 3 * θ - 3 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₁ hmin hgen]
    push_cast
    rw [padicValRat.neg]
    exact hval67
  have hν₂ : padicValRat 67 (Algebra.norm ℚ (((3 * θ ^ 2 + 3 * θ + 7 :
      𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₂ hmin hgen]
    push_cast
    exact hval67
  have hν₃ : padicValRat 67 (Algebra.norm ℚ (((2 * θ ^ 2 + 2 * θ - 7 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₃ hmin hgen]
    push_cast
    rw [padicValRat.neg]
    exact hval67
  have hNorm := additive_eq_of_three_primes (L := AdjoinRoot (p : ℚ[X])) (w₁ p) (w₂ p) (w₃ p)
    rfl rfl rfl
    (by
      change e.symm (-θ ^ 2 - 3 * θ - 3) ∉ Ideal.span {e.symm (3 * θ ^ 2 + 3 * θ + 7)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₁_notMem_π₂ hmin hgen)
    (by
      change e.symm (-θ ^ 2 - 3 * θ - 3) ∉ Ideal.span {e.symm (2 * θ ^ 2 + 2 * θ - 7)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₁_notMem_π₃ hmin hgen)
    (by
      change e.symm (3 * θ ^ 2 + 3 * θ + 7) ∉ Ideal.span {e.symm (-θ ^ 2 - 3 * θ - 3)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₂_notMem_π₁ hmin hgen)
    (by
      change e.symm (3 * θ ^ 2 + 3 * θ + 7) ∉ Ideal.span {e.symm (2 * θ ^ 2 + 2 * θ - 7)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₂_notMem_π₃ hmin hgen)
    (by
      change e.symm (2 * θ ^ 2 + 2 * θ - 7) ∉ Ideal.span {e.symm (-θ ^ 2 - 3 * θ - 3)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₃_notMem_π₁ hmin hgen)
    (by
      change e.symm (2 * θ ^ 2 + 2 * θ - 7) ∉ Ideal.span {e.symm (3 * θ ^ 2 + 3 * θ + 7)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₃_notMem_π₂ hmin hgen)
    (ν := fun x ↦ padicValRat 67 (Algebra.norm ℚ x)) (c₁ := 1) (c₂ := 1) (c₃ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy))
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₁)
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₂)
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₃)
    (fun a ha₁ ha₂ ha₃ ↦ by
      rw [he, ← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
      exact padicValInt.eq_zero_of_not_dvd (not_dvd_norm_of_notMem_sixtyseven hmin hgen
        (fun h ↦ ha₁ ((mem_span_symm_iff p _ a).mpr h))
        (fun h ↦ ha₂ ((mem_span_symm_iff p _ a).mpr h))
        (fun h ↦ ha₃ ((mem_span_symm_iff p _ a).mpr h))))
    u
  have hNsq : Even (padicValRat 67 (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) := by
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
  rcases eq_w_of_sixtyseven_mem p w h67w with rfl | rfl | rfl
  · exact ⟨b, hb⟩
  · exact ⟨-a - b - c, by linarith⟩
  · exact ⟨c, hc⟩

end FactorPrimes

end TauTrack.RankTwoTwist.P109m67.Descent
