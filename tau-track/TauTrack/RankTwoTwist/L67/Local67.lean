/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level67.ShaTwo67
import TauTrack.TwistFamily.ShaTwo19

/-!
# The place 67 of the cubic field of discriminant `−268`

`K = ℚ(θ)`, `θ³ − θ² − 3θ + 5 = 0` (`Level67.Cubic268`: class number 1, unit rank 1), is the
2-division field of `67a1` and of all its quadratic twists. The prime 67 is ramified:
`(67) = 𝔭² 𝔮` with `𝔭 = (θ² − θ − 7)` and `𝔮 = (θ² + θ + 1)` of norms `−67` and `67`
(`norm_int_P`, `norm_int_Q`, by the multiplication determinant `norm_int_quad`), and
`(θ² − θ − 7)² (θ² + θ + 1) = 67 (θ + 2)` with `θ + 2` a unit (`prod_primes67`).

At the unramified prime `𝔮` the completion is `ℚ₆₇`, `θ ↦ θ_𝔮`, the root `θ_𝔮 ≡ 37` of the cubic
(Hensel, `thetaQ`); `v₆₇(θ_𝔮² + θ_𝔮 + 1) = 1` and `θ_𝔮² − θ_𝔮 − 7` is a unit. The root of the short
cubic `X³ + 4X² − 192X − 1328` of `67a1` is `e = 2θ_𝔮² − 6θ_𝔮 − 4 ≡ 33` (`eZ`; the relation
`X₀ = 2(β² − 3β − 2)` of `Level67.ShaTwo67`).

These are the inputs of the local condition at 67 in the 2-descents of the twists `67a1 ⊗ χ₋q`
(`P67m83`, `P67m131`), in the form of `TwistFamily.ShaTwo19`, §§ 3–4.
-/

open Polynomial NumberField IsDedekindDomain
open TauCeti.NumberField (IntegralPrimitiveElement)
open TauTrack.Level67
open TauTrack.TwistFamily.ShaTwo19 (not_dvd_norm_of_notMem)
open scoped NumberField

namespace TauTrack.RankTwoTwist.L67

/-! ### 1. The primes above 67 -/

section Cubic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 3 - X ^ 2 - 3 * X + 5)
  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)

include hmin hgen

/-- **The norm of `a + bθ + cθ²`**, the determinant of multiplication in the basis
`1, θ, θ²` (the method of `Level67.Cubic268.norm_sub_int`), for `θ³ = θ² + 3θ − 5`. -/
theorem norm_int_quad (a b c : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2) =
      a * ((a + 3 * c) * (a + b + 4 * c) - (3 * b - 2 * c) * (b + c)) -
        (-5 * c) * (b * (a + b + 4 * c) - (3 * b - 2 * c) * c) +
          (-5 * b - 5 * c) * (b * (b + c) - (a + 3 * c) * c) := by
  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  have hdim : t.powerBasis.dim = 3 := by
    rw [← t.powerBasis.finrank, Cubic268.finrank_eq_three hmin hgen]
  let B : Module.Basis (Fin 3) ℚ K := t.powerBasis.basis.reindex (finCongr hdim)
  have hb0 : B 0 = 1 := by
    simp [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  have hb1 : B 1 = (θ : K) := by
    simp [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
  have hb2 : B 2 = (θ : K) ^ 2 := by
    simp [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
  have hθ3 : (θ : K) ^ 3 = (θ : K) ^ 2 + 3 * (θ : K) - 5 := by
    have h := congrArg (algebraMap (𝓞 K) K) (Cubic268.generator_eq hmin)
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
    linear_combination h
  set x : 𝓞 K := (a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2
  have hxK : (x : K) = (a : ℚ) • B 0 + (b : ℚ) • B 1 + (c : ℚ) • B 2 := by
    change algebraMap (𝓞 K) K ((a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2) = _
    rw [hb0, hb1, hb2]
    simp only [map_add, map_mul, map_pow, map_intCast, Algebra.smul_def, mul_one]
  have hmul0 : (x : K) * B 0 = (a : ℚ) • B 0 + (b : ℚ) • B 1 + (c : ℚ) • B 2 := by
    rw [hb0, mul_one, ← hb0, hxK]
  have hmul1 : (x : K) * B 1 =
      (-5 * c : ℚ) • B 0 + (a + 3 * c : ℚ) • B 1 + (b + c : ℚ) • B 2 := by
    rw [hxK, hb0, hb1, hb2]
    simp only [Algebra.smul_def, map_add, map_mul, map_neg, map_intCast, map_ofNat]
    linear_combination (c : K) * hθ3
  have hmul2 : (x : K) * B 2 =
      (-5 * b - 5 * c : ℚ) • B 0 + (3 * b - 2 * c : ℚ) • B 1 + (a + b + 4 * c : ℚ) • B 2 := by
    rw [hxK, hb0, hb1, hb2]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_neg, map_intCast, map_ofNat]
    linear_combination ((b : K) + (c : K) * ((θ : K) + 1)) * hθ3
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

/-- `N(θ² − θ − 7) = −67`. -/
theorem norm_int_P : Algebra.norm ℤ (θ ^ 2 - θ - 7) = -67 := by
  have h := norm_int_quad hmin hgen (-7) (-1) 1
  push_cast at h
  rw [show (θ ^ 2 - θ - 7 : 𝓞 K) = -7 + -1 * θ + 1 * θ ^ 2 by ring, h]

/-- `N(θ² + θ + 1) = 67`. -/
theorem norm_int_Q : Algebra.norm ℤ (θ ^ 2 + θ + 1) = 67 := by
  have h := norm_int_quad hmin hgen 1 1 1
  push_cast at h
  rw [show (θ ^ 2 + θ + 1 : 𝓞 K) = 1 + 1 * θ + 1 * θ ^ 2 by ring, h]

omit [NumberField K] hmin hgen in
theorem coe_P (x : 𝓞 K) : ((x ^ 2 - x - 7 : 𝓞 K) : K) = (x : K) ^ 2 - x - 7 := rfl

omit [NumberField K] hmin hgen in
theorem coe_Q (x : 𝓞 K) : ((x ^ 2 + x + 1 : 𝓞 K) : K) = (x : K) ^ 2 + x + 1 := rfl

theorem norm_P : Algebra.norm ℚ ((θ : K) ^ 2 - θ - 7) = -67 := by
  rw [← coe_P, ← Algebra.coe_norm_int, norm_int_P hmin hgen]
  norm_num

theorem norm_Q : Algebra.norm ℚ ((θ : K) ^ 2 + θ + 1) = 67 := by
  rw [← coe_Q, ← Algebra.coe_norm_int, norm_int_Q hmin hgen]
  norm_num

theorem natAbs_norm_P : (Algebra.norm ℤ (θ ^ 2 - θ - 7)).natAbs = 67 := by
  rw [norm_int_P hmin hgen]; rfl

theorem natAbs_norm_Q : (Algebra.norm ℤ (θ ^ 2 + θ + 1)).natAbs = 67 := by
  rw [norm_int_Q hmin hgen]; rfl

theorem norm_int_intCast (n : ℤ) : Algebra.norm ℤ (n : 𝓞 K) = n ^ 3 := by
  rw [show (n : 𝓞 K) = algebraMap ℤ (𝓞 K) n by simp, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Cubic268.finrank_eq_three hmin hgen]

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

/-- An integer prime to 67 lies in no ideal generated by an element of norm `±67`. -/
theorem intCast_notMem_span_of_norm {π : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 67) {n : ℤ}
    (hn : ¬ (67 : ℤ) ∣ n) : (n : 𝓞 K) ∉ Ideal.span {π} := by
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hN := congrArg (Algebra.norm ℤ) hc
  rw [map_mul, norm_int_intCast hmin hgen] at hN
  have h67 : (67 : ℤ) ∣ Algebra.norm ℤ π := Int.natAbs_dvd_natAbs.mp (by rw [hπ]; norm_num)
  have h3 : (67 : ℤ) ∣ n ^ 3 := hN ▸ dvd_mul_of_dvd_right h67 _
  exact hn ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h3)

omit [NumberField K] hgen in
/-- `(θ² − θ − 7)² (θ² + θ + 1) = 67 (θ + 2)`. -/
theorem prod_primes67 : (θ ^ 2 - θ - 7) ^ 2 * (θ ^ 2 + θ + 1) = 67 * (θ + 2) := by
  linear_combination (θ ^ 3 - 11 * θ - 17) * Cubic268.generator_eq hmin

/-- **The primes above 67**: a prime containing 67 is `(θ² − θ − 7)` or `(θ² + θ + 1)`. -/
theorem eq_of_sixtyseven_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h67 : (67 : 𝓞 K) ∈ P) :
    P = Ideal.span {θ ^ 2 - θ - 7} ∨ P = Ideal.span {θ ^ 2 + θ + 1} := by
  have hprod : (θ ^ 2 - θ - 7) ^ 2 * (θ ^ 2 + θ + 1) ∈ P := by
    rw [prod_primes67 hmin]
    exact P.mul_mem_right _ h67
  have hmax : ∀ π : 𝓞 K, (Algebra.norm ℤ π).natAbs = 67 → π ∈ P → P = Ideal.span {π} :=
    fun π hπ hπP ↦ ((isMaximal_span_of_natAbs_norm (by norm_num) hπ).eq_of_le hP.ne_top
      ((Ideal.span_singleton_le_iff_mem P).mpr hπP)).symm
  rcases hP.mem_or_mem hprod with h1 | h2
  · exact Or.inl (hmax _ (natAbs_norm_P hmin hgen) (hP.mem_of_pow_mem 2 h1))
  · exact Or.inr (hmax _ (natAbs_norm_Q hmin hgen) h2)

theorem notMem_of_combination {π a b : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 67)
    {n : ℤ} (hn : ¬ (67 : ℤ) ∣ n) (c : 𝓞 K) (hc : (n : 𝓞 K) = c * a + b)
    (hb : b ∈ Ideal.span {π}) : a ∉ Ideal.span {π} := fun ha ↦
  intCast_notMem_span_of_norm hmin hgen hπ hn
    (hc ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ c ha) hb)

theorem P_notMem_Q : θ ^ 2 - θ - 7 ∉ Ideal.span {θ ^ 2 + θ + 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_Q hmin hgen) (n := -15) (by norm_num) 1
    (b := (θ - 3) * (θ ^ 2 + θ + 1)) (by push_cast; linear_combination (-1) * Cubic268.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem Q_notMem_P : θ ^ 2 + θ + 1 ∉ Ideal.span {θ ^ 2 - θ - 7} :=
  notMem_of_combination hmin hgen (natAbs_norm_P hmin hgen) (n := -28) (by norm_num) 1
    (b := (2 * θ ^ 2 - 4 * θ + 7) * (θ ^ 2 - θ - 7))
    (by push_cast; linear_combination (-(2 * θ - 4)) * Cubic268.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- **Outside the two primes above 67, norms are prime to 67.** -/
theorem not_dvd_norm_of_notMem_sixtyseven {x : 𝓞 K} (h₁ : x ∉ Ideal.span {θ ^ 2 - θ - 7})
    (h₂ : x ∉ Ideal.span {θ ^ 2 + θ + 1}) : ¬ (67 : ℤ) ∣ Algebra.norm ℤ x := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have h := not_dvd_norm_of_notMem (p := 67)
    (fun P hP h67 ↦ eq_of_sixtyseven_mem hmin hgen hP.isPrime (by simpa using h67)) h₁ h₂
  exact_mod_cast h

end Cubic

/-! ### 2. The 67-adic root `θ_𝔮 ≡ 37` -/

section SixtySeven

local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩

theorem toZMod_eq_zero_iff_norm_lt_one (x : ℤ_[67]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one (x : ℤ_[67]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

/-- Nonzero 67-adic numbers of equal norm have equal valuation. -/
theorem valuation_eq_of_norm_eq {a b : ℚ_[67]} (ha : a ≠ 0) (hb : b ≠ 0) (h : ‖a‖ = ‖b‖) :
    a.valuation = b.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((67 : ℕ) : ℝ)) (by norm_num) h
  simpa using this

theorem valuation_eq_zero_of_norm_eq_one {a : ℚ_[67]} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  rw [valuation_eq_of_norm_eq ha one_ne_zero (by rw [h, norm_one]), Padic.valuation_one]

/-- A 67-adic integer with nonzero residue has valuation 0. -/
theorem valuation_coe_eq_zero_of_toZMod_ne_zero {x : ℤ_[67]} (h : PadicInt.toZMod x ≠ 0) :
    Padic.valuation (x : ℚ_[67]) = 0 :=
  valuation_eq_zero_of_norm_eq_one ((toZMod_ne_zero_iff_norm_eq_one x).mp h)

theorem valuation_sixtyseven : Padic.valuation (67 : ℚ_[67]) = 1 := by
  have h := Padic.valuation_p (p := 67)
  rwa [Nat.cast_ofNat] at h

/-- An algebraic integer of `ℚ₆₇` lies in `ℤ₆₇`. -/
theorem norm_le_one_of_isIntegral {z : ℚ_[67]} (hz : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  have hz' : IsIntegral ℤ_[67] z := hz.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz'
  exact y.norm_le_one

/-- `θ_𝔮 ∈ ℤ₆₇`: the simple root of `X³ − X² − 3X + 5` congruent to 37 (Hensel). -/
theorem exists_theta67 :
    ∃ z : ℤ_[67], z ^ 3 - z ^ 2 - 3 * z + 5 = 0 ∧ PadicInt.toZMod z = 37 := by
  let F : Polynomial ℤ_[67] := X ^ 3 - X ^ 2 - 3 * X + 5
  have hFa : ‖F.aeval (37 : ℤ_[67])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one _).mp ?_
    simp only [F, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (37 : ℤ_[67]) = 4030 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (37 : ℤ_[67])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (37 : ℤ_[67])‖ < ‖F.derivative.aeval (37 : ℤ_[67])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 37) = 0 := (toZMod_eq_zero_iff_norm_lt_one _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The root `θ_𝔮 ∈ ℤ₆₇` of `X³ − X² − 3X + 5` with `θ_𝔮 ≡ 37 (mod 67)`. -/
noncomputable def thetaQ : ℤ_[67] := exists_theta67.choose

theorem thetaQ_eq : thetaQ ^ 3 - thetaQ ^ 2 - 3 * thetaQ + 5 = 0 :=
  exists_theta67.choose_spec.1

theorem toZMod_thetaQ : PadicInt.toZMod thetaQ = 37 := exists_theta67.choose_spec.2

theorem coe_thetaQ_eq :
    (thetaQ : ℚ_[67]) ^ 3 - (thetaQ : ℚ_[67]) ^ 2 - 3 * (thetaQ : ℚ_[67]) + 5 = 0 := by
  have h := congrArg ((↑) : ℤ_[67] → ℚ_[67]) thetaQ_eq
  push_cast at h
  exact h

/-- The root `e = 2θ_𝔮² − 6θ_𝔮 − 4 ≡ 33` of `X³ + 4X² − 192X − 1328` in `ℤ₆₇`. -/
noncomputable def eZ : ℤ_[67] := 2 * thetaQ ^ 2 - 6 * thetaQ - 4

theorem eZ_eq : eZ ^ 3 + 4 * eZ ^ 2 - 192 * eZ - 1328 = 0 := by
  unfold eZ
  linear_combination (8 * thetaQ ^ 3 - 64 * thetaQ ^ 2 + 144 * thetaQ - 112) * thetaQ_eq

theorem toZMod_eZ : PadicInt.toZMod eZ = 33 := by
  unfold eZ
  simp only [map_sub, map_mul, map_pow, map_ofNat, toZMod_thetaQ]
  decide

theorem coe_eZ : (eZ : ℚ_[67]) = 2 * (thetaQ : ℚ_[67]) ^ 2 - 6 * (thetaQ : ℚ_[67]) - 4 := by
  unfold eZ
  push_cast
  rfl

theorem coe_eZ_eq :
    (eZ : ℚ_[67]) ^ 3 + 4 * (eZ : ℚ_[67]) ^ 2 - 192 * (eZ : ℚ_[67]) - 1328 = 0 := by
  have h := congrArg ((↑) : ℤ_[67] → ℚ_[67]) eZ_eq
  push_cast at h
  exact h

/-- `v₆₇(θ_𝔮² + θ_𝔮 + 1) = 1`: with `w = −2θ_𝔮² − 5θ_𝔮 + 22 ≡ 47`,
`(θ_𝔮² + θ_𝔮 + 1) w = 67 − (2θ_𝔮 + 9)(θ_𝔮³ − θ_𝔮² − 3θ_𝔮 + 5) = 67`. -/
theorem valuation_Q_thetaQ :
    Padic.valuation ((thetaQ : ℚ_[67]) ^ 2 + (thetaQ : ℚ_[67]) + 1) = 1 := by
  set w : ℤ_[67] := -2 * thetaQ ^ 2 - 5 * thetaQ + 22 with hw_def
  have hzw : (thetaQ ^ 2 + thetaQ + 1) * w = 67 := by
    rw [hw_def]
    linear_combination (-2 * thetaQ - 9) * thetaQ_eq
  have hw : PadicInt.toZMod w ≠ 0 := by
    rw [hw_def]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, toZMod_thetaQ]
    decide
  have hzw' : ((thetaQ : ℚ_[67]) ^ 2 + (thetaQ : ℚ_[67]) + 1) * (w : ℚ_[67]) = 67 := by
    have h := congrArg ((↑) : ℤ_[67] → ℚ_[67]) hzw
    push_cast at h
    exact h
  have h67 : (67 : ℚ_[67]) ≠ 0 := by norm_num
  have hz0 : (thetaQ : ℚ_[67]) ^ 2 + (thetaQ : ℚ_[67]) + 1 ≠ 0 :=
    left_ne_zero_of_mul (hzw' ▸ h67)
  have hw0 : (w : ℚ_[67]) ≠ 0 := right_ne_zero_of_mul (hzw' ▸ h67)
  have h := congrArg Padic.valuation hzw'
  rw [Padic.valuation_mul hz0 hw0, valuation_coe_eq_zero_of_toZMod_ne_zero hw, add_zero,
    valuation_sixtyseven] at h
  exact h

/-- `θ_𝔮² − θ_𝔮 − 7 ≡ 52` is a 67-adic unit. -/
theorem valuation_P_thetaQ :
    Padic.valuation ((thetaQ : ℚ_[67]) ^ 2 - (thetaQ : ℚ_[67]) - 7) = 0 := by
  have h := valuation_coe_eq_zero_of_toZMod_ne_zero (x := thetaQ ^ 2 - thetaQ - 7) (by
    simp only [map_sub, map_pow, map_ofNat, toZMod_thetaQ]
    decide)
  push_cast at h
  exact h

end SixtySeven

section Place

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

/-- The place `67` of `ℚ`. -/
noncomputable def placeSixtySeven : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨67, by norm_num⟩

/-- The `ℚ`-algebra equivalence `placeSixtySeven.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[67]`. -/
noncomputable def completionSixtySevenEquiv :
    placeSixtySeven.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[67] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨67, by norm_num⟩).symm.toAlgEquiv

end Place

end TauTrack.RankTwoTwist.L67
