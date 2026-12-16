/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S52.Cubic44
import TauTrack.TwistFamily.ShaTwo19

/-!
# The place 11 of the cubic field of discriminant `−44`

`K = ℚ(θ)`, `θ³ − 2θ² + 2 = 0` (`S52.Cubic44`: class number 1, unit rank 1), is the 2-division
field of `11a1` and of all its quadratic twists. The prime 11 is ramified: `(11) = 𝔭² 𝔮` with
`𝔭 = (θ² − 3)` and `𝔮 = (2θ² − 2θ − 1)` of norms `−11` and `11` (`norm_int_P`, `norm_int_Q`, by the
multiplication determinant `norm_int_quad`), and `(θ² − 3)² (2θ² − 2θ − 1) = 11`
(`prod_primes11`).

At the unramified prime `𝔮` the completion is `ℚ₁₁`, `θ ↦ θ_𝔮`, the root `θ_𝔮 ≡ 3` of the cubic
(Hensel, `thetaQ`); `v₁₁(2θ_𝔮² − 2θ_𝔮 − 1) = 1` and `θ_𝔮² − 3` is a unit. The root of the short
cubic `X³ − 4X² − 160X − 1264` of `11a1` (`X = 4x − 4`) is `e = 8θ_𝔮² − 14θ_𝔮 ≡ 8` (`eZ`).

These are the inputs of the local condition at 11 in the 2-descents of the twists `11a1 ⊗ χ₋q`
(`P11m47`), in the form of `TwistFamily.ShaTwo19`, §§ 3–4, and of `RankTwoTwist/L67`.
-/

open Polynomial NumberField IsDedekindDomain
open TauCeti.NumberField (IntegralPrimitiveElement)
open TauTrack.S52
open TauTrack.TwistFamily.ShaTwo19 (not_dvd_norm_of_notMem)
open scoped NumberField

namespace TauTrack.RankTwoTwist.L11

/-! ### 1. The primes above 11 -/

section Cubic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 3 - 2 * X ^ 2 + 2)
  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)

include hmin hgen

/-- **The norm of `a + bθ + cθ²`**, the determinant of multiplication in the basis
`1, θ, θ²` (the method of `Level67.Cubic268.norm_sub_int`), for `θ³ = 2θ² − 2`. -/
theorem norm_int_quad (a b c : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + (b : 𝓞 K) * θ + (c : 𝓞 K) * θ ^ 2) =
      a * (a * (a + 2 * b + 4 * c) - (-2 * c) * (b + 2 * c)) -
        (-2 * c) * (b * (a + 2 * b + 4 * c) - (-2 * c) * c) +
          (-2 * b - 4 * c) * (b * (b + 2 * c) - a * c) := by
  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩
  have hdim : t.powerBasis.dim = 3 := by
    rw [← t.powerBasis.finrank, Cubic44.finrank_eq_three hmin hgen]
  let B : Module.Basis (Fin 3) ℚ K := t.powerBasis.basis.reindex (finCongr hdim)
  have hb0 : B 0 = 1 := by
    simp [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  have hb1 : B 1 = (θ : K) := by
    simp [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
  have hb2 : B 2 = (θ : K) ^ 2 := by
    simp [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
  have hθ3 : (θ : K) ^ 3 = 2 * (θ : K) ^ 2 - 2 := by
    have h := congrArg (algebraMap (𝓞 K) K) (Cubic44.generator_eq hmin)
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
      (-2 * c : ℚ) • B 0 + (a : ℚ) • B 1 + (b + 2 * c : ℚ) • B 2 := by
    rw [hxK, hb0, hb1, hb2]
    simp only [Algebra.smul_def, map_add, map_mul, map_neg, map_intCast, map_ofNat]
    linear_combination (c : K) * hθ3
  have hmul2 : (x : K) * B 2 =
      (-2 * b - 4 * c : ℚ) • B 0 + (-2 * c : ℚ) • B 1 + (a + 2 * b + 4 * c : ℚ) • B 2 := by
    rw [hxK, hb0, hb1, hb2]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_neg, map_intCast, map_ofNat]
    linear_combination ((b : K) + (c : K) * ((θ : K) + 2)) * hθ3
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

/-- `N(θ² − 3) = −11`. -/
theorem norm_int_P : Algebra.norm ℤ (θ ^ 2 - 3) = -11 := by
  have h := norm_int_quad hmin hgen (-3) 0 1
  push_cast at h
  rw [show (θ ^ 2 - 3 : 𝓞 K) = -3 + 0 * θ + 1 * θ ^ 2 by ring, h]

/-- `N(2θ² − 2θ − 1) = 11`. -/
theorem norm_int_Q : Algebra.norm ℤ (2 * θ ^ 2 - 2 * θ - 1) = 11 := by
  have h := norm_int_quad hmin hgen (-1) (-2) 2
  push_cast at h
  rw [show (2 * θ ^ 2 - 2 * θ - 1 : 𝓞 K) = -1 + -2 * θ + 2 * θ ^ 2 by ring, h]

omit [NumberField K] hmin hgen in
theorem coe_P (x : 𝓞 K) : ((x ^ 2 - 3 : 𝓞 K) : K) = (x : K) ^ 2 - 3 := rfl

omit [NumberField K] hmin hgen in
theorem coe_Q (x : 𝓞 K) : ((2 * x ^ 2 - 2 * x - 1 : 𝓞 K) : K) = 2 * (x : K) ^ 2 - 2 * x - 1 :=
  rfl

theorem norm_P : Algebra.norm ℚ ((θ : K) ^ 2 - 3) = -11 := by
  rw [← coe_P, ← Algebra.coe_norm_int, norm_int_P hmin hgen]
  norm_num

theorem norm_Q : Algebra.norm ℚ (2 * (θ : K) ^ 2 - 2 * θ - 1) = 11 := by
  rw [← coe_Q, ← Algebra.coe_norm_int, norm_int_Q hmin hgen]
  norm_num

theorem natAbs_norm_P : (Algebra.norm ℤ (θ ^ 2 - 3)).natAbs = 11 := by
  rw [norm_int_P hmin hgen]; rfl

theorem natAbs_norm_Q : (Algebra.norm ℤ (2 * θ ^ 2 - 2 * θ - 1)).natAbs = 11 := by
  rw [norm_int_Q hmin hgen]; rfl

theorem norm_int_intCast (n : ℤ) : Algebra.norm ℤ (n : 𝓞 K) = n ^ 3 := by
  rw [show (n : 𝓞 K) = algebraMap ℤ (𝓞 K) n by simp, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Cubic44.finrank_eq_three hmin hgen]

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

/-- An integer prime to 11 lies in no ideal generated by an element of norm `±11`. -/
theorem intCast_notMem_span_of_norm {π : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 11) {n : ℤ}
    (hn : ¬ (11 : ℤ) ∣ n) : (n : 𝓞 K) ∉ Ideal.span {π} := by
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hN := congrArg (Algebra.norm ℤ) hc
  rw [map_mul, norm_int_intCast hmin hgen] at hN
  have h11 : (11 : ℤ) ∣ Algebra.norm ℤ π := Int.natAbs_dvd_natAbs.mp (by rw [hπ]; norm_num)
  have h3 : (11 : ℤ) ∣ n ^ 3 := hN ▸ dvd_mul_of_dvd_right h11 _
  exact hn ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h3)

omit [NumberField K] hgen in
/-- `(θ² − 3)² (2θ² − 2θ − 1) = 11`. -/
theorem prod_primes11 : (θ ^ 2 - 3) ^ 2 * (2 * θ ^ 2 - 2 * θ - 1) = 11 := by
  linear_combination (2 * θ ^ 3 + 2 * θ ^ 2 - 9 * θ - 10) * Cubic44.generator_eq hmin

/-- **The primes above 11**: a prime containing 11 is `(θ² − 3)` or `(2θ² − 2θ − 1)`. -/
theorem eq_of_eleven_mem {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h11 : (11 : 𝓞 K) ∈ P) :
    P = Ideal.span {θ ^ 2 - 3} ∨ P = Ideal.span {2 * θ ^ 2 - 2 * θ - 1} := by
  have hprod : (θ ^ 2 - 3) ^ 2 * (2 * θ ^ 2 - 2 * θ - 1) ∈ P := by
    rw [prod_primes11 hmin]
    exact h11
  have hmax : ∀ π : 𝓞 K, (Algebra.norm ℤ π).natAbs = 11 → π ∈ P → P = Ideal.span {π} :=
    fun π hπ hπP ↦ ((isMaximal_span_of_natAbs_norm (by norm_num) hπ).eq_of_le hP.ne_top
      ((Ideal.span_singleton_le_iff_mem P).mpr hπP)).symm
  rcases hP.mem_or_mem hprod with h1 | h2
  · exact Or.inl (hmax _ (natAbs_norm_P hmin hgen) (hP.mem_of_pow_mem 2 h1))
  · exact Or.inr (hmax _ (natAbs_norm_Q hmin hgen) h2)

theorem notMem_of_combination {π a b : 𝓞 K} (hπ : (Algebra.norm ℤ π).natAbs = 11)
    {n : ℤ} (hn : ¬ (11 : ℤ) ∣ n) (c : 𝓞 K) (hc : (n : 𝓞 K) = c * a + b)
    (hb : b ∈ Ideal.span {π}) : a ∉ Ideal.span {π} := fun ha ↦
  intCast_notMem_span_of_norm hmin hgen hπ hn
    (hc ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ c ha) hb)

theorem P_notMem_Q : θ ^ 2 - 3 ∉ Ideal.span {2 * θ ^ 2 - 2 * θ - 1} :=
  notMem_of_combination hmin hgen (natAbs_norm_Q hmin hgen) (n := -5) (by norm_num) 1
    (b := (θ ^ 2 - 2) * (2 * θ ^ 2 - 2 * θ - 1))
    (by push_cast; linear_combination (-(2 * θ + 2)) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem Q_notMem_P : 2 * θ ^ 2 - 2 * θ - 1 ∉ Ideal.span {θ ^ 2 - 3} :=
  notMem_of_combination hmin hgen (natAbs_norm_P hmin hgen) (n := -5) (by norm_num) 1
    (b := (2 * θ ^ 2 - 2 * θ) * (θ ^ 2 - 3))
    (by push_cast; linear_combination (-(2 * θ + 2)) * Cubic44.generator_eq hmin)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- **Outside the two primes above 11, norms are prime to 11.** -/
theorem not_dvd_norm_of_notMem_eleven {x : 𝓞 K} (h₁ : x ∉ Ideal.span {θ ^ 2 - 3})
    (h₂ : x ∉ Ideal.span {2 * θ ^ 2 - 2 * θ - 1}) : ¬ (11 : ℤ) ∣ Algebra.norm ℤ x := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h := not_dvd_norm_of_notMem (p := 11)
    (fun P hP h11 ↦ eq_of_eleven_mem hmin hgen hP.isPrime (by simpa using h11)) h₁ h₂
  exact_mod_cast h

end Cubic

/-! ### 2. The 11-adic root `θ_𝔮 ≡ 37` -/

section Eleven

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem toZMod_eq_zero_iff_norm_lt_one (x : ℤ_[11]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one (x : ℤ_[11]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

/-- Nonzero 11-adic numbers of equal norm have equal valuation. -/
theorem valuation_eq_of_norm_eq {a b : ℚ_[11]} (ha : a ≠ 0) (hb : b ≠ 0) (h : ‖a‖ = ‖b‖) :
    a.valuation = b.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((11 : ℕ) : ℝ)) (by norm_num) h
  simpa using this

theorem valuation_eq_zero_of_norm_eq_one {a : ℚ_[11]} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  rw [valuation_eq_of_norm_eq ha one_ne_zero (by rw [h, norm_one]), Padic.valuation_one]

/-- A 11-adic integer with nonzero residue has valuation 0. -/
theorem valuation_coe_eq_zero_of_toZMod_ne_zero {x : ℤ_[11]} (h : PadicInt.toZMod x ≠ 0) :
    Padic.valuation (x : ℚ_[11]) = 0 :=
  valuation_eq_zero_of_norm_eq_one ((toZMod_ne_zero_iff_norm_eq_one x).mp h)

theorem valuation_eleven : Padic.valuation (11 : ℚ_[11]) = 1 := by
  have h := Padic.valuation_p (p := 11)
  rwa [Nat.cast_ofNat] at h

/-- An algebraic integer of `ℚ₁₁` lies in `ℤ₁₁`. -/
theorem norm_le_one_of_isIntegral {z : ℚ_[11]} (hz : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  have hz' : IsIntegral ℤ_[11] z := hz.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz'
  exact y.norm_le_one

/-- `θ_𝔮 ∈ ℤ₁₁`: the simple root of `X³ − 2X² + 2` congruent to 3 (Hensel). -/
theorem exists_theta11 :
    ∃ z : ℤ_[11], z ^ 3 - 2 * z ^ 2 + 2 = 0 ∧ PadicInt.toZMod z = 3 := by
  let F : Polynomial ℤ_[11] := X ^ 3 - 2 * X ^ 2 + 2
  have hFa : ‖F.aeval (3 : ℤ_[11])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one _).mp ?_
    simp only [F, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (3 : ℤ_[11]) = 15 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (3 : ℤ_[11])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (3 : ℤ_[11])‖ < ‖F.derivative.aeval (3 : ℤ_[11])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 3) = 0 := (toZMod_eq_zero_iff_norm_lt_one _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The root `θ_𝔮 ∈ ℤ₁₁` of `X³ − 2X² + 2` with `θ_𝔮 ≡ 3 (mod 11)`. -/
noncomputable def thetaQ : ℤ_[11] := exists_theta11.choose

theorem thetaQ_eq : thetaQ ^ 3 - 2 * thetaQ ^ 2 + 2 = 0 :=
  exists_theta11.choose_spec.1

theorem toZMod_thetaQ : PadicInt.toZMod thetaQ = 3 := exists_theta11.choose_spec.2

theorem coe_thetaQ_eq :
    (thetaQ : ℚ_[11]) ^ 3 - 2 * (thetaQ : ℚ_[11]) ^ 2 + 2 = 0 := by
  have h := congrArg ((↑) : ℤ_[11] → ℚ_[11]) thetaQ_eq
  push_cast at h
  exact h

/-- The root `e = 8θ_𝔮² − 14θ_𝔮 ≡ 8` of `X³ − 4X² − 160X − 1264` in `ℤ₁₁`. -/
noncomputable def eZ : ℤ_[11] := 8 * thetaQ ^ 2 - 14 * thetaQ

theorem eZ_eq : eZ ^ 3 - 4 * eZ ^ 2 - 160 * eZ - 1264 = 0 := by
  unfold eZ
  linear_combination (512 * thetaQ ^ 3 - 1664 * thetaQ ^ 2 + 1120 * thetaQ - 632) * thetaQ_eq

theorem toZMod_eZ : PadicInt.toZMod eZ = 8 := by
  unfold eZ
  simp only [map_sub, map_mul, map_pow, map_ofNat, toZMod_thetaQ]
  decide

theorem coe_eZ : (eZ : ℚ_[11]) = 8 * (thetaQ : ℚ_[11]) ^ 2 - 14 * (thetaQ : ℚ_[11]) := by
  unfold eZ
  push_cast
  rfl

theorem coe_eZ_eq :
    (eZ : ℚ_[11]) ^ 3 - 4 * (eZ : ℚ_[11]) ^ 2 - 160 * (eZ : ℚ_[11]) - 1264 = 0 := by
  have h := congrArg ((↑) : ℤ_[11] → ℚ_[11]) eZ_eq
  push_cast at h
  exact h

/-- `v₁₁(2θ_𝔮² − 2θ_𝔮 − 1) = 1`: with `w = −2θ_𝔮² − 2θ_𝔮 + 5 ≡ 3`,
`(2θ_𝔮² − 2θ_𝔮 − 1) w = 11 − (4θ_𝔮 + 8)(θ_𝔮³ − 2θ_𝔮² + 2) = 11`. -/
theorem valuation_Q_thetaQ :
    Padic.valuation (2 * (thetaQ : ℚ_[11]) ^ 2 - 2 * (thetaQ : ℚ_[11]) - 1) = 1 := by
  set w : ℤ_[11] := -2 * thetaQ ^ 2 - 2 * thetaQ + 5 with hw_def
  have hzw : (2 * thetaQ ^ 2 - 2 * thetaQ - 1) * w = 11 := by
    rw [hw_def]
    linear_combination (-4 * thetaQ - 8) * thetaQ_eq
  have hw : PadicInt.toZMod w ≠ 0 := by
    rw [hw_def]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, toZMod_thetaQ]
    decide
  have hzw' : (2 * (thetaQ : ℚ_[11]) ^ 2 - 2 * (thetaQ : ℚ_[11]) - 1) * (w : ℚ_[11]) = 11 := by
    have h := congrArg ((↑) : ℤ_[11] → ℚ_[11]) hzw
    push_cast at h
    exact h
  have h11 : (11 : ℚ_[11]) ≠ 0 := by norm_num
  have hz0 : 2 * (thetaQ : ℚ_[11]) ^ 2 - 2 * (thetaQ : ℚ_[11]) - 1 ≠ 0 :=
    left_ne_zero_of_mul (hzw' ▸ h11)
  have hw0 : (w : ℚ_[11]) ≠ 0 := right_ne_zero_of_mul (hzw' ▸ h11)
  have h := congrArg Padic.valuation hzw'
  rw [Padic.valuation_mul hz0 hw0, valuation_coe_eq_zero_of_toZMod_ne_zero hw, add_zero,
    valuation_eleven] at h
  exact h

/-- `θ_𝔮² − 3 ≡ 6` is an 11-adic unit. -/
theorem valuation_P_thetaQ :
    Padic.valuation ((thetaQ : ℚ_[11]) ^ 2 - 3) = 0 := by
  have h := valuation_coe_eq_zero_of_toZMod_ne_zero (x := thetaQ ^ 2 - 3) (by
    simp only [map_sub, map_pow, map_ofNat, toZMod_thetaQ]
    decide)
  push_cast at h
  exact h

end Eleven

section Place

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

/-- The place `11` of `ℚ`. -/
noncomputable def placeEleven : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨11, by norm_num⟩

/-- The `ℚ`-algebra equivalence `placeEleven.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[11]`. -/
noncomputable def completionElevenEquiv :
    placeEleven.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[11] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨11, by norm_num⟩).symm.toAlgEquiv

end Place

end TauTrack.RankTwoTwist.L11
