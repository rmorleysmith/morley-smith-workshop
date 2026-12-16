/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P19m83.DescentModel

/-!
# The 2-descent for `E = 19a1 ⊗ χ₋₈₃`: the three primes above 83

In the cubic field `K = ℚ(θ)`, `θ³ + 2θ² + 4θ + 2 = 0`, of discriminant `−76`, the prime 83 splits
completely:
`(2θ² − 2θ − 1)(2θ² + 3)(θ² − 3) = −83(θ + 1)²`, with `θ + 1` a unit, and the three factors have
norms `83`, `83`, `−83` (`norm_int_π₁`, `norm_int_π₂`,
`norm_int_π₃`). They are the primes with `θ ≡ 77, 17, 70 (mod 83)`; the norms of
quadratic elements are computed by `norm_int_quad`.

* `eq_of_eightythree_mem`: a prime containing 83 is one of the three.
* `additive_eq_of_three_primes`: in a Dedekind domain, an additive function on `Lˣ` that vanishes
  on integers outside three principal primes `(πᵢ)` is `Σ cᵢ vᵢ`, with `cᵢ` its value at `πᵢ`
  (the three-prime form of `ShaTwo19.additive_eq_of_two_primes`).
* `two_dvd_of_eightythree_mem`: for a unit of square norm with even valuation at the primes
  `w₁ = (2θ² − 2θ − 1)` and `w₃ = (θ² − 3)`, the valuation at every prime above 83 is even: the 83-adic
  valuation of the norm is `v_{w₁} + v_{w₂} + v_{w₃}`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open TauCeti.NumberField (IntegralPrimitiveElement)
open TauTrack.TwistFamily.ShaTwo19 (norm_algebraMap_sub_generator not_dvd_card_of_isUnit)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P19m83.Descent

/-! ### 1. The primes above 83 in the cubic field of discriminant `−76` -/

section Cubic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 3 + 2 * X ^ 2 + 4 * X + 2)
  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)

include hmin hgen

/-- **The norm of `a + bθ + cθ²`**, the determinant of multiplication in the basis
`1, θ, θ²` (the method of `Level67.Cubic268.norm_sub_int`). -/
theorem norm_int_quad (a b c : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2) =
      a * ((a - 4 * c) * (a - 2 * b) - (-4 * b + 6 * c) * (b - 2 * c)) -
        (-2 * c) * (b * (a - 2 * b) - (-4 * b + 6 * c) * c) +
          (-2 * b + 4 * c) * (b * (b - 2 * c) - (a - 4 * c) * c) := by
  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  have hdim : t.powerBasis.dim = 3 := by
    rw [← t.powerBasis.finrank, Cubic76.finrank_eq_three hmin hgen]
  let B : Module.Basis (Fin 3) ℚ K := t.powerBasis.basis.reindex (finCongr hdim)
  have hb0 : B 0 = 1 := by
    simp [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  have hb1 : B 1 = (θ : K) := by
    simp [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
  have hb2 : B 2 = (θ : K) ^ 2 := by
    simp [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
  have hθ3 : (θ : K) ^ 3 = -2 * (θ : K) ^ 2 - 4 * (θ : K) - 2 := by
    have h := congrArg (algebraMap (𝓞 K) K) (Cubic76.generator_eq hmin)
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at h
    linear_combination h
  set x : 𝓞 K := (a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2
  have hxK : (x : K) = (a : ℚ) • B 0 + (b : ℚ) • B 1 + (c : ℚ) • B 2 := by
    change algebraMap (𝓞 K) K ((a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2) = _
    rw [hb0, hb1, hb2]
    simp only [map_add, map_mul, map_pow, map_intCast, Algebra.smul_def, mul_one]
  have hmul0 : (x : K) * B 0 = (a : ℚ) • B 0 + (b : ℚ) • B 1 + (c : ℚ) • B 2 := by
    rw [hb0, mul_one, ← hb0, hxK]
  have hmul1 : (x : K) * B 1 =
      (-2 * c : ℚ) • B 0 + (a - 4 * c : ℚ) • B 1 + (b - 2 * c : ℚ) • B 2 := by
    rw [hxK, hb0, hb1, hb2]
    simp only [Algebra.smul_def, map_sub, map_mul, map_neg, map_intCast, map_ofNat]
    linear_combination (c : K) * hθ3
  have hmul2 : (x : K) * B 2 =
      (-2 * b + 4 * c : ℚ) • B 0 + (-4 * b + 6 * c : ℚ) • B 1 + (a - 2 * b : ℚ) • B 2 := by
    rw [hxK, hb0, hb1, hb2]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_neg, map_intCast, map_ofNat]
    linear_combination ((b : K) - 2 * (c : K) + (c : K) * (θ : K)) * hθ3
  have hcol : ∀ (j : Fin 3) (v0 v1 v2 : ℚ),
      (x : K) * B j = v0 • B 0 + v1 • B 1 + v2 • B 2 →
      Algebra.leftMulMatrix B (x : K) 0 j = v0 ∧
      Algebra.leftMulMatrix B (x : K) 1 j = v1 ∧
      Algebra.leftMulMatrix B (x : K) 2 j = v2 := by
    intro j v0 v1 v2 hv
    have hr : B.repr ((x : K) * B j) =
        v0 • Finsupp.single (0 : Fin 3) (1 : ℚ) +
        v1 • Finsupp.single (1 : Fin 3) (1 : ℚ) +
        v2 • Finsupp.single (2 : Fin 3) (1 : ℚ) := by
      rw [hv, map_add, map_add, map_smul, map_smul, map_smul,
        B.repr_self, B.repr_self, B.repr_self]
    refine ⟨?_, ?_, ?_⟩
    · rw [Algebra.leftMulMatrix_eq_repr_mul, hr]; simp
    · rw [Algebra.leftMulMatrix_eq_repr_mul, hr]; simp
    · rw [Algebra.leftMulMatrix_eq_repr_mul, hr]; simp
  obtain ⟨m00, m10, m20⟩ := hcol 0 _ _ _ hmul0
  obtain ⟨m01, m11, m21⟩ := hcol 1 _ _ _ hmul1
  obtain ⟨m02, m12, m22⟩ := hcol 2 _ _ _ hmul2
  have hnorm : ((Algebra.norm ℤ x : ℤ) : ℚ) = (Algebra.leftMulMatrix B (x : K)).det := by
    rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det B]
  rw [Matrix.det_fin_three, m00, m01, m02, m10, m11, m12, m20, m21, m22] at hnorm
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination hnorm

/-- `N(2θ² − 2θ − 1) = 83`. -/
theorem norm_int_π₁ : Algebra.norm ℤ (2 * θ ^ 2 - 2 * θ - 1) = 83 := by
  have h := norm_int_quad hmin hgen (-1) (-2) 2
  push_cast at h
  rw [show (2 * θ ^ 2 - 2 * θ - 1 : 𝓞 K) = -1 + -2 * θ + 2 * θ ^ 2 by ring, h]

/-- `N(2θ² + 3) = 83`. -/
theorem norm_int_π₂ : Algebra.norm ℤ (2 * θ ^ 2 + 3) = 83 := by
  have h := norm_int_quad hmin hgen 3 0 2
  push_cast at h
  rw [show (2 * θ ^ 2 + 3 : 𝓞 K) = 3 + 0 * θ + 2 * θ ^ 2 by ring, h]

/-- `N(θ² − 3) = −83`. -/
theorem norm_int_π₃ : Algebra.norm ℤ (θ ^ 2 - 3) = -83 := by
  have h := norm_int_quad hmin hgen (-3) 0 1
  push_cast at h
  rw [show (θ ^ 2 - 3 : 𝓞 K) = -3 + 0 * θ + 1 * θ ^ 2 by ring, h]

/-- `N(θ + 1) = 1`: `θ + 1` is a unit. -/
theorem norm_generator_add_one : Algebra.norm ℚ ((θ : K) + 1) = 1 := by
  have h := norm_algebraMap_sub_generator hmin hgen (-1)
  rw [show (θ : K) + 1 = algebraMap ℚ K (-1) * (algebraMap ℚ K (-1) - (θ : K)) by
      simp only [map_neg, map_one]; ring,
    map_mul, h, Algebra.norm_algebraMap, Cubic76.finrank_eq_three hmin hgen]
  norm_num

theorem norm_int_intCast (n : ℤ) : Algebra.norm ℤ (n : 𝓞 K) = n ^ 3 := by
  rw [show (n : 𝓞 K) = algebraMap ℤ (𝓞 K) n by simp, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Cubic76.finrank_eq_three hmin hgen]

omit [NumberField K] hgen in
/-- `(2θ² − 2θ − 1)(2θ² + 3)(θ² − 3) = −83(θ + 1)²`. -/
theorem prod_primes83 :
    (2 * θ ^ 2 - 2 * θ - 1) * (2 * θ ^ 2 + 3) * (θ ^ 2 - 3) = -83 * (θ + 1) ^ 2 := by
  linear_combination (4 * θ ^ 3 - 12 * θ ^ 2 + 46) * Cubic76.generator_eq hmin

omit hmin hgen in
/-- An element whose norm is a prime number generates a maximal ideal. -/
theorem isMaximal_span_of_natAbs_norm {π : 𝓞 K} {q : ℕ} (hq : q.Prime)
    (h : (Algebra.norm ℤ π).natAbs = q) : (Ideal.span {π} : Ideal (𝓞 K)).IsMaximal := by
  have hnorm : (Ideal.span {π} : Ideal (𝓞 K)).absNorm = q := by
    rw [Ideal.absNorm_span_singleton, h]
  have hprime : (Ideal.span {π} : Ideal (𝓞 K)).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hnorm]; exact hq)
  have hne : (Ideal.span {π} : Ideal (𝓞 K)) ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hnorm
    exact hq.ne_zero hnorm.symm
  exact hprime.isMaximal hne

/-- An integer prime to 83 lies in no ideal generated by an element of norm `±83`. -/
theorem intCast_notMem_span_of_norm {π : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 83) {n : ℤ}
    (hn : ¬ (83 : ℤ) ∣ n) : (n : 𝓞 K) ∉ Ideal.span {π} := by
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hN := congrArg (Algebra.norm ℤ) hc
  rw [map_mul, norm_int_intCast hmin hgen] at hN
  have h83 : (83 : ℤ) ∣ Algebra.norm ℤ π := Int.natAbs_dvd_natAbs.mp (by rw [hπ]; norm_num)
  have h3 : (83 : ℤ) ∣ n ^ 3 := hN ▸ dvd_mul_of_dvd_right h83 _
  exact hn ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h3)

theorem natAbs_norm_π₁ : (Algebra.norm ℤ (2 * θ ^ 2 - 2 * θ - 1)).natAbs = 83 := by
  rw [norm_int_π₁ hmin hgen]; rfl

theorem natAbs_norm_π₂ : (Algebra.norm ℤ (2 * θ ^ 2 + 3)).natAbs = 83 := by
  rw [norm_int_π₂ hmin hgen]; rfl

theorem natAbs_norm_π₃ : (Algebra.norm ℤ (θ ^ 2 - 3)).natAbs = 83 := by
  rw [norm_int_π₃ hmin hgen]; rfl

/-- **The primes above 83**: a prime containing 83 contains one of the three factors of
`−83(θ + 1)²`, and equals the maximal ideal it generates. -/
theorem eq_of_eightythree_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h83 : (83 : 𝓞 K) ∈ P) :
    P = Ideal.span {2 * θ ^ 2 - 2 * θ - 1} ∨ P = Ideal.span {2 * θ ^ 2 + 3} ∨
      P = Ideal.span {θ ^ 2 - 3} := by
  have hprod : (2 * θ ^ 2 - 2 * θ - 1) * (2 * θ ^ 2 + 3) * (θ ^ 2 - 3) ∈ P := by
    have h := P.mul_mem_right (-(θ + 1) ^ 2) h83
    rw [prod_primes83 hmin]
    convert h using 1
    ring
  have hmax : ∀ π : 𝓞 K, (Algebra.norm ℤ π).natAbs = 83 → π ∈ P → P = Ideal.span {π} :=
    fun π hπ hπP ↦ ((isMaximal_span_of_natAbs_norm (by norm_num) hπ).eq_of_le hP.ne_top
      ((Ideal.span_singleton_le_iff_mem P).mpr hπP)).symm
  rcases hP.mem_or_mem hprod with h12 | h3
  · rcases hP.mem_or_mem h12 with h1 | h2
    · exact Or.inl (hmax _ (natAbs_norm_π₁ hmin hgen) h1)
    · exact Or.inr (Or.inl (hmax _ (natAbs_norm_π₂ hmin hgen) h2))
  · exact Or.inr (Or.inr (hmax _ (natAbs_norm_π₃ hmin hgen) h3))

private theorem notMem_of_combination {π a b : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 83)
    {n : ℤ} (hn : ¬ (83 : ℤ) ∣ n) (c : 𝓞 K) (hc : (n : 𝓞 K) = c * a + b)
    (hb : b ∈ Ideal.span {π}) : a ∉ Ideal.span {π} := fun ha ↦
  intCast_notMem_span_of_norm hmin hgen hπ hn
    (hc ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ c ha) hb)

theorem π₁_notMem_π₂ : 2 * θ ^ 2 - 2 * θ - 1 ∉ Ideal.span {2 * θ ^ 2 + 3} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₂ hmin hgen) (n := -38) (by norm_num) 1
    (b := (-4 * θ ^ 2 - 10 * θ - 15) * (2 * θ ^ 2 + 3)) (by push_cast; linear_combination (-(-8 * θ - 4)) * Cubic76.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₂_notMem_π₁ : 2 * θ ^ 2 + 3 ∉ Ideal.span {2 * θ ^ 2 - 2 * θ - 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₁ hmin hgen) (n := -8) (by norm_num) 1
    (b := (-4 * θ ^ 2 - 6 * θ - 13) * (2 * θ ^ 2 - 2 * θ - 1)) (by push_cast; linear_combination (-(-8 * θ + 12)) * Cubic76.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₁_notMem_π₃ : 2 * θ ^ 2 - 2 * θ - 1 ∉ Ideal.span {θ ^ 2 - 3} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₃ hmin hgen) (n := 31) (by norm_num) 1
    (b := (-2 * θ ^ 2 - 2 * θ - 12) * (θ ^ 2 - 3)) (by push_cast; linear_combination (-(-2 * θ + 2)) * Cubic76.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₃_notMem_π₁ : θ ^ 2 - 3 ∉ Ideal.span {2 * θ ^ 2 - 2 * θ - 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₁ hmin hgen) (n := 33) (by norm_num) 1
    (b := (13 * θ ^ 2 + 20 * θ + 40) * (2 * θ ^ 2 - 2 * θ - 1)) (by push_cast; linear_combination (-(26 * θ - 38)) * Cubic76.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₂_notMem_π₃ : 2 * θ ^ 2 + 3 ∉ Ideal.span {θ ^ 2 - 3} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₃ hmin hgen) (n := 9) (by norm_num) 1
    (b := (-2) * (θ ^ 2 - 3)) (by push_cast; ring)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem π₃_notMem_π₂ : θ ^ 2 - 3 ∉ Ideal.span {2 * θ ^ 2 + 3} :=
  notMem_of_combination hmin hgen (natAbs_norm_π₂ hmin hgen) (n := 37) (by norm_num) 1
    (b := (5 * θ ^ 2 + 12 * θ + 16) * (2 * θ ^ 2 + 3)) (by push_cast; linear_combination (-(10 * θ + 4)) * Cubic76.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

omit hmin hgen in
/-- **Outside three primes, norms are prime to `p`**: the argument of
`ShaTwo19.not_dvd_norm_of_notMem`, with three primes. -/
theorem not_dvd_norm_of_notMem₃ {p : ℕ} [Fact p.Prime]
    {𝔭₁ 𝔭₂ 𝔭₃ : Ideal (𝓞 K)}
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → (p : 𝓞 K) ∈ P → P = 𝔭₁ ∨ P = 𝔭₂ ∨ P = 𝔭₃)
    {x : 𝓞 K} (hx₁ : x ∉ 𝔭₁) (hx₂ : x ∉ 𝔭₂) (hx₃ : x ∉ 𝔭₃) :
    ¬ (p : ℤ) ∣ Algebra.norm ℤ x := by
  have hx0 : x ≠ 0 := fun h ↦ hx₁ (h ▸ 𝔭₁.zero_mem)
  have htop : Ideal.span {x} ⊔ Ideal.span {(p : 𝓞 K)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have hpP : (p : 𝓞 K) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hxP : x ∈ P := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
    rcases h P hP hpP with rfl | rfl | rfl
    · exact hx₁ hxP
    · exact hx₂ hxP
    · exact hx₃ hxP
  have hunit : IsUnit (p : 𝓞 K ⧸ Ideal.span {x}) := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
    obtain ⟨a, ha, b, hb, hab⟩ := htop
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have ha0 : Ideal.Quotient.mk (Ideal.span {x}) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ c) ?_
    calc (p : 𝓞 K ⧸ Ideal.span {x}) * Ideal.Quotient.mk _ c =
          Ideal.Quotient.mk (Ideal.span {x}) (a + c * p) := by
          rw [map_add, ha0, zero_add, map_mul, map_natCast, mul_comm]
      _ = 1 := by rw [hab, map_one]
  have hfin : Finite (𝓞 K ⧸ Ideal.span {x}) := by
    rw [← Ideal.absNorm_ne_zero_iff, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx0
  have hnd := not_dvd_card_of_isUnit hunit
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton] at hnd
  intro hd
  exact hnd (Int.natCast_dvd.mp hd)

/-- **Outside the three primes above 83, norms are prime to 83.** -/
theorem not_dvd_norm_of_notMem_eightythree {x : 𝓞 K} (h₁ : x ∉ Ideal.span {2 * θ ^ 2 - 2 * θ - 1})
    (h₂ : x ∉ Ideal.span {2 * θ ^ 2 + 3}) (h₃ : x ∉ Ideal.span {θ ^ 2 - 3}) :
    ¬ (83 : ℤ) ∣ Algebra.norm ℤ x := by
  have : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  have h := not_dvd_norm_of_notMem₃ (p := 83)
    (fun P hP h83 ↦ eq_of_eightythree_mem hmin hgen hP.isPrime (by simpa using h83)) h₁ h₂ h₃
  exact_mod_cast h

end Cubic

/-! ### 2. Valuations at three principal primes, read off an additive function -/

section ThreePrimes

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L]

private theorem additive_one {ν : L → ℤ}
    (hν : ∀ x y : L, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y) : ν 1 = 0 := by
  have h := hν 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

private theorem additive_pow {ν : L → ℤ}
    (hν : ∀ x y : L, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y) {x : L} (hx : x ≠ 0) (n : ℕ) :
    ν (x ^ n) = n * ν x := by
  induction n with
  | zero => simp [additive_one hν]
  | succ n ih =>
    rw [pow_succ, hν _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

/-- `x = πⁱ b` with `b` outside the principal prime `(π)`. -/
private theorem exists_pow_mul (w : HeightOneSpectrum B) {π : B}
    (h : w.asIdeal = Ideal.span {π}) {x : B} (hx : x ≠ 0) :
    ∃ i : ℕ, ∃ b : B, x = π ^ i * b ∧ b ∉ w.asIdeal ∧ b ≠ 0 := by
  have hπu : ¬IsUnit π := fun hu ↦
    w.isPrime.ne_top (by rw [h, Ideal.span_singleton_eq_top]; exact hu)
  obtain ⟨b, hxb, hnb⟩ := (FiniteMultiplicity.of_not_isUnit hπu hx).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity π x, b, hxb, ?_, ?_⟩
  · rwa [h, Ideal.mem_span_singleton]
  · rintro rfl
    rw [mul_zero] at hxb
    exact hx hxb

private theorem valuation_pow_mul (w : HeightOneSpectrum B) {π : B}
    (h : w.asIdeal = Ideal.span {π}) {b : B} (hb : b ∉ w.asIdeal) (i : ℕ) :
    w.valuation L (algebraMap B L (π ^ i * b)) = WithZero.exp (-(i : ℤ)) := by
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact w.ne_bot (by rw [h, Ideal.span_singleton_eq_bot])
  simp only [map_mul, map_pow]
  rw [(w.valuation_eq_one_iff_notMem (K := L)).mpr hb, w.valuation_of_algebraMap,
    w.intValuation_singleton hπ0 h, mul_one, ← WithZero.exp_nsmul]
  simp

omit [IsDedekindDomain B] in
private theorem notMem_mul {w : HeightOneSpectrum B} {a b : B} (ha : a ∉ w.asIdeal)
    (hb : b ∉ w.asIdeal) : a * b ∉ w.asIdeal := fun h ↦
  (w.isPrime.mem_or_mem h).elim ha hb

omit [IsDedekindDomain B] in
private theorem notMem_pow {w : HeightOneSpectrum B} {a : B} (ha : a ∉ w.asIdeal) (n : ℕ) :
    a ^ n ∉ w.asIdeal := fun h ↦ ha (w.isPrime.mem_of_pow_mem n h)

/-- **Three principal primes and an additive function.** Let `wᵢ = (πᵢ)` be three principal
primes of `B`, each generator outside the other two primes, and `ν : L → ℤ` additive on nonzero
elements, with `ν πᵢ = cᵢ` and `ν a = 0` for `a ∈ B` outside the three primes. Then
`ν u = Σ cᵢ v_{wᵢ}(u)` for every `u ∈ Lˣ`. -/
theorem additive_eq_of_three_primes (w₁ w₂ w₃ : HeightOneSpectrum B) {π₁ π₂ π₃ : B}
    (h₁ : w₁.asIdeal = Ideal.span {π₁}) (h₂ : w₂.asIdeal = Ideal.span {π₂})
    (h₃ : w₃.asIdeal = Ideal.span {π₃})
    (h₁₂ : π₁ ∉ w₂.asIdeal) (h₁₃ : π₁ ∉ w₃.asIdeal) (h₂₁ : π₂ ∉ w₁.asIdeal)
    (h₂₃ : π₂ ∉ w₃.asIdeal) (h₃₁ : π₃ ∉ w₁.asIdeal) (h₃₂ : π₃ ∉ w₂.asIdeal)
    {ν : L → ℤ} (hν : ∀ x y : L, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y) {c₁ c₂ c₃ : ℤ}
    (hν₁ : ν (algebraMap B L π₁) = c₁) (hν₂ : ν (algebraMap B L π₂) = c₂)
    (hν₃ : ν (algebraMap B L π₃) = c₃)
    (hνa : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal → a ∉ w₃.asIdeal →
      ν (algebraMap B L a) = 0) (u : Lˣ) :
    ν u = -c₁ * Multiplicative.toAdd (w₁.valuationOfNeZero u) -
      c₂ * Multiplicative.toAdd (w₂.valuationOfNeZero u) -
      c₃ * Multiplicative.toAdd (w₃.valuationOfNeZero u) := by
  have hinj := IsFractionRing.injective B L
  have hne : ∀ b : B, b ≠ 0 → algebraMap B L b ≠ 0 := fun b hb ↦ (map_ne_zero_iff _ hinj).mpr hb
  have hπ₁ : π₁ ≠ 0 := by
    rintro rfl
    exact h₁₂ w₂.asIdeal.zero_mem
  have hπ₂ : π₂ ≠ 0 := by
    rintro rfl
    exact h₂₁ w₁.asIdeal.zero_mem
  have hπ₃ : π₃ ≠ 0 := by
    rintro rfl
    exact h₃₁ w₁.asIdeal.zero_mem
  have key : ∀ x : B, x ≠ 0 → ∃ i j k : ℕ,
      w₁.valuation L (algebraMap B L x) = WithZero.exp (-(i : ℤ)) ∧
      w₂.valuation L (algebraMap B L x) = WithZero.exp (-(j : ℤ)) ∧
      w₃.valuation L (algebraMap B L x) = WithZero.exp (-(k : ℤ)) ∧
      ν (algebraMap B L x) = c₁ * i + c₂ * j + c₃ * k := by
    intro x hx
    obtain ⟨i, b₁, rfl, hb₁, hb₁0⟩ := exists_pow_mul w₁ h₁ hx
    obtain ⟨j, b₂, rfl, hb₂, hb₂0⟩ := exists_pow_mul w₂ h₂ hb₁0
    obtain ⟨k, a, rfl, ha₃, ha0⟩ := exists_pow_mul w₃ h₃ hb₂0
    have ha₂ : a ∉ w₂.asIdeal := fun h ↦ hb₂ (w₂.asIdeal.mul_mem_left _ h)
    have ha₁ : a ∉ w₁.asIdeal := fun h ↦ hb₁ (w₁.asIdeal.mul_mem_left _
      (w₁.asIdeal.mul_mem_left _ h))
    refine ⟨i, j, k, ?_, ?_, ?_, ?_⟩
    · exact valuation_pow_mul w₁ h₁ hb₁ i
    · rw [show π₁ ^ i * (π₂ ^ j * (π₃ ^ k * a)) = π₂ ^ j * (π₁ ^ i * (π₃ ^ k * a)) by ring]
      exact valuation_pow_mul w₂ h₂
        (notMem_mul (notMem_pow h₁₂ i) (notMem_mul (notMem_pow h₃₂ k) ha₂)) j
    · rw [show π₁ ^ i * (π₂ ^ j * (π₃ ^ k * a)) = π₃ ^ k * (π₁ ^ i * (π₂ ^ j * a)) by ring]
      exact valuation_pow_mul w₃ h₃
        (notMem_mul (notMem_pow h₁₃ i) (notMem_mul (notMem_pow h₂₃ j) ha₃)) k
    · have e1 := hne _ (pow_ne_zero i hπ₁)
      have e2 := hne _ (pow_ne_zero j hπ₂)
      have e3 := hne _ (pow_ne_zero k hπ₃)
      have ea := hne _ ha0
      simp only [map_mul, map_pow] at e1 e2 e3 ⊢
      rw [hν _ _ e1 (mul_ne_zero e2 (mul_ne_zero e3 ea)), hν _ _ e2 (mul_ne_zero e3 ea),
        hν _ _ e3 ea, additive_pow hν (hne _ hπ₁), additive_pow hν (hne _ hπ₂),
        additive_pow hν (hne _ hπ₃), hν₁, hν₂, hν₃, hνa a ha₁ ha₂ ha₃]
      ring
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := B) (u : L)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyL := hne y hy0
  have hxL : algebraMap B L x ≠ 0 := by
    intro h
    rw [h, zero_div] at hxy
    exact u.ne_zero hxy.symm
  have hx0 : x ≠ 0 := fun h ↦ hxL (by rw [h, map_zero])
  have hmul : (u : L) * algebraMap B L y = algebraMap B L x := by
    rw [← hxy, div_mul_cancel₀ _ hyL]
  obtain ⟨ix, jx, kx, hv₁x, hv₂x, hv₃x, hνx⟩ := key x hx0
  obtain ⟨iy, jy, ky, hv₁y, hv₂y, hv₃y, hνy⟩ := key y hy0
  have hn : ν (u : L) + ν (algebraMap B L y) = ν (algebraMap B L x) := by
    rw [← hν _ _ u.ne_zero hyL, hmul]
  have hv : ∀ (w : HeightOneSpectrum B) (i j : ℕ),
      w.valuation L (algebraMap B L x) = WithZero.exp (-(i : ℤ)) →
      w.valuation L (algebraMap B L y) = WithZero.exp (-(j : ℤ)) →
      Multiplicative.toAdd (w.valuationOfNeZero u) = (j : ℤ) - i := by
    intro w i j hx hy
    have h : w.valuation L (u : L) * WithZero.exp (-(j : ℤ)) = WithZero.exp (-(i : ℤ)) := by
      rw [← hx, ← hy, ← map_mul, hmul]
    have hm : ((w.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u)) := rfl
    rw [← w.valuationOfNeZero_eq u, hm, ← WithZero.exp_add, WithZero.exp_inj] at h
    omega
  rw [hv w₁ ix iy hv₁x hv₁y, hv w₂ jx jy hv₂x hv₂y, hv w₃ kx ky hv₃x hv₃y]
  linear_combination hn + hνx - hνy

end ThreePrimes

/-! ### 3. The primes above 83 in the factor ring, and the parity there -/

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

/-- The prime of the factor ring generated by (the preimage of) an element of norm `±83`. -/
noncomputable def primeW (π : 𝓞 (AdjoinRoot (p : ℚ[X])))
    (hπ : (Algebra.norm ℤ π).natAbs = 83) :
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

/-- The prime `(2θ² − 2θ − 1)` above 83 (`θ ≡ 77`). -/
noncomputable def w₁ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₁ (minpoly_thetaW p) (adjoin_thetaW p))

/-- The prime `(2θ² + 3)` above 83 (`θ ≡ 17`). -/
noncomputable def w₂ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₂ (minpoly_thetaW p) (adjoin_thetaW p))

/-- The prime `(θ² − 3)` above 83 (`θ ≡ 70`). -/
noncomputable def w₃ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeW p _ (natAbs_norm_π₃ (minpoly_thetaW p) (adjoin_thetaW p))

theorem eq_w_of_eightythree_mem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h83w : (83 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal) :
    w = w₁ p ∨ w = w₂ p ∨ w = w₃ p := by
  let e := factorEquivW p
  have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have h83 : (83 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
    have h := Ideal.mem_map_of_mem e h83w
    rwa [map_ofNat] at h
  have hback : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), w.asIdeal.map e = Ideal.span {π} →
      w.asIdeal = Ideal.span {e.symm π} := fun π h ↦ by
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm π} := by rw [h, map_span_symm]
  rcases eq_of_eightythree_mem (minpoly_thetaW p) (adjoin_thetaW p) hP h83 with h | h | h
  · exact Or.inl (HeightOneSpectrum.ext (hback _ h))
  · exact Or.inr (Or.inl (HeightOneSpectrum.ext (hback _ h)))
  · exact Or.inr (Or.inr (HeightOneSpectrum.ext (hback _ h)))

/-- **The parity at the primes above 83.** For a unit of square norm with even valuation at
`w₁ = (2θ² − 2θ − 1)` and at `w₃ = (θ² − 3)`, the valuation is even at every prime above 83: the
83-adic valuation of the norm is `v_{w₁} + v_{w₂} + v_{w₃}` (`additive_eq_of_three_primes`). -/
theorem two_dvd_of_eightythree_mem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h83w : (83 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hN : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X]))))
    (h₁ : (2 : ℤ) ∣ Multiplicative.toAdd ((w₁ p).valuationOfNeZero u))
    (h₃ : (2 : ℤ) ∣ Multiplicative.toAdd ((w₃ p).valuationOfNeZero u)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  set θ := thetaW p
  let e := factorEquivW p
  have he : ∀ b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p,
      algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b =
        ((e b : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) :=
    fun b ↦ (algebraMap_factorEquivW p b).symm
  have hval83 : padicValRat 83 (83 : ℚ) = 1 := by
    have h := padicValRat.self (p := 83) (by norm_num)
    simpa using h
  have hν₁ : padicValRat 83 (Algebra.norm ℚ (((2 * θ ^ 2 - 2 * θ - 1 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₁ hmin hgen]
    push_cast
    exact hval83
  have hν₂ : padicValRat 83 (Algebra.norm ℚ (((2 * θ ^ 2 + 3 :
      𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₂ hmin hgen]
    push_cast
    exact hval83
  have hν₃ : padicValRat 83 (Algebra.norm ℚ (((θ ^ 2 - 3 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X])))) = 1 := by
    rw [← Algebra.coe_norm_int, norm_int_π₃ hmin hgen]
    push_cast
    rw [padicValRat.neg]
    exact hval83
  have hNorm := additive_eq_of_three_primes (L := AdjoinRoot (p : ℚ[X])) (w₁ p) (w₂ p) (w₃ p)
    rfl rfl rfl
    (by
      change e.symm (2 * θ ^ 2 - 2 * θ - 1) ∉ Ideal.span {e.symm (2 * θ ^ 2 + 3)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₁_notMem_π₂ hmin hgen)
    (by
      change e.symm (2 * θ ^ 2 - 2 * θ - 1) ∉ Ideal.span {e.symm (θ ^ 2 - 3)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₁_notMem_π₃ hmin hgen)
    (by
      change e.symm (2 * θ ^ 2 + 3) ∉ Ideal.span {e.symm (2 * θ ^ 2 - 2 * θ - 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₂_notMem_π₁ hmin hgen)
    (by
      change e.symm (2 * θ ^ 2 + 3) ∉ Ideal.span {e.symm (θ ^ 2 - 3)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₂_notMem_π₃ hmin hgen)
    (by
      change e.symm (θ ^ 2 - 3) ∉ Ideal.span {e.symm (2 * θ ^ 2 - 2 * θ - 1)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₃_notMem_π₁ hmin hgen)
    (by
      change e.symm (θ ^ 2 - 3) ∉ Ideal.span {e.symm (2 * θ ^ 2 + 3)}
      rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
      exact π₃_notMem_π₂ hmin hgen)
    (ν := fun x ↦ padicValRat 83 (Algebra.norm ℚ x)) (c₁ := 1) (c₂ := 1) (c₃ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy))
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₁)
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₂)
    (by rw [he, RingEquiv.apply_symm_apply]; exact hν₃)
    (fun a ha₁ ha₂ ha₃ ↦ by
      rw [he, ← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
      exact padicValInt.eq_zero_of_not_dvd (not_dvd_norm_of_notMem_eightythree hmin hgen
        (fun h ↦ ha₁ ((mem_span_symm_iff p _ a).mpr h))
        (fun h ↦ ha₂ ((mem_span_symm_iff p _ a).mpr h))
        (fun h ↦ ha₃ ((mem_span_symm_iff p _ a).mpr h))))
    u
  have hNsq : Even (padicValRat 83 (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) := by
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
  rcases eq_w_of_eightythree_mem p w h83w with rfl | rfl | rfl
  · exact ⟨b, hb⟩
  · exact ⟨-a - b - c, by linarith⟩
  · exact ⟨c, hc⟩

end FactorPrimes

end TauTrack.RankTwoTwist.P19m83.Descent
