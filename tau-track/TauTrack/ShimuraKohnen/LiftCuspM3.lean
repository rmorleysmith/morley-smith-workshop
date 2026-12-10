import TauTrack.ShimuraKohnen.LiftFourierM3
import TauTrack.ShimuraKohnen.LiftWitness

/-!
# The `D = −3` theta lift is Shimura's lift at `t = 3`, and `Φ_{-3}(φ_{10,1}) = 1024√3·ΔE₆`

Mirrors `LiftCusp.lean` and the witness part of `LiftWitness.lean` for the `D = −3` datum `kdM3`.

* **The character and the twist.** `leg3_mul`, `leg3_natCast_pow`, `kronDisc_neg_three`
  (`(−3/p) = χ₋₃(p)`), `leg3TwistAF` (`d ↦ χ₋₃(d) d^{λ−1}`), `isMultiplicative_leg3TwistAF`,
  and **`twistAF_three`**: `ShimuraPlus.twistAF (λ + 1) 3 = χ₋₃(d) d^{λ−1}`.
* **The swap and the `v`-integral.** `hasSum_integral_strip_tTM3`,
  `integral_strip_tTM3_of_nonneg` (`J ≥ 0` vanishes), **`liftCM3`** (`C_λ^{(−3)} = −2√3 i (2i)^λ`),
  `vKer_neg_m3`, **`prefactor_mul_integral_strip_tTM3_neg`**, and **`hasSum_shkLiftM3`**:
  `Φ_{-3}(z) = C_λ^{(−3)} Σ_{n, J ≥ 1} χ₋₃(n) n^{λ−1} c(3J²) e(Jnz)`.
* **The match and cuspidality.** `liftCoeffM3` (`A(N) = C_λ^{(−3)} · shimuraLift (λ + 1) c 3 N`),
  `shimuraLift_three_apply`, `hasSum_shkLiftM3_pnat`, `shkLiftM3_eq_qser`, `qsummable_liftCoeffM3`,
  `qser_liftCoeffM3_S`, **`shkCuspM3`** (`CuspForm 𝒮ℒ (2λ)`), `shkCuspM3_apply`,
  `liftCoeffM3_one` (`A(1) = C_λ^{(−3)} c(3)`), `qExpansion_coeff_shkCuspM3`, and
  `liftCoeffM3_eq_hecke`.
* **The witness `φ_{10,1}` (`λ = 9`).** `liftCM3_nine` (`1024√3`), `hTen_coeff_three` (`c(3) = 1`),
  **`shkCuspM3_hTen_apply`** and **`shkLiftM3_hTen_apply`**:
  `Φ_{-3}(h) = 1024√3 · ΔE₆`.

No named inputs. No novelty is claimed.
-/

open Complex Filter Topology MeasureTheory ArithmeticFunction ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ComplexConjugate

namespace TauTrack.ShimuraKohnen.MinusThree

open TauTrack.Siegel TauTrack.Siegel.PlusSpace TauTrack.RankinSelberg

/-! ## The character `χ₋₃` and the twist at `t = 3` -/

theorem leg3_mul (a b : ℤ) : leg3 (a * b) = leg3 a * leg3 b := by
  have hab : (a * b) % 3 = ((a % 3) * (b % 3)) % 3 := Int.mul_emod a b 3
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  unfold leg3
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp only [hab, ha, hb] <;> norm_num

theorem leg3_natCast_pow (n e : ℕ) : leg3 ((n ^ e : ℕ) : ℤ) = leg3 n ^ e := by
  induction e with
  | zero => simp [leg3]
  | succ e ih => rw [pow_succ, Nat.cast_mul, leg3_mul, ih, pow_succ]

/-- `(−3/p) = χ₋₃(p)` at every prime. -/
theorem kronDisc_neg_three {p : ℕ} (hp : p.Prime) : kronDisc (-3) p = leg3 p := by
  by_cases h2 : p = 2
  · subst h2
    decide
  · have hodd := hp.odd_of_ne_two h2
    have h1 : p % 2 = 1 := Nat.odd_iff.mp hodd
    simp only [kronDisc, h2, ↓reduceIte]
    rw [show (-3 : ℤ) = -1 * (3 : ℕ) by norm_num, jacobiSym.mul_left,
      jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four]
    have hqr : jacobiSym (3 : ℕ) p =
        (if p % 4 = 3 then -jacobiSym (p : ℤ) 3 else jacobiSym (p : ℤ) 3) := by
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
      · simp only [h4, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte]
        exact jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) h4
      · simp only [h4, ↓reduceIte]
        exact jacobiSym.quadratic_reciprocity_three_mod_four (by decide) h4
    have hj : jacobiSym (-1) p * jacobiSym (3 : ℕ) p = jacobiSym (p : ℤ) 3 := by
      rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four, hqr]
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4 <;> simp [h1, h4]
    rw [← ZMod.χ₄_nat_eq_if_mod_four, ← jacobiSym.at_neg_one hodd, hj, jacobiSym.mod_left]
    have hmod : ((p : ℤ) % (3 : ℕ)) = ((p % 3 : ℕ) : ℤ) := by omega
    rw [hmod]
    unfold leg3
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h3 | h3 | h3
    · have h3' : (p : ℤ) % 3 = 0 := by omega
      simp [h3, h3', jacobiSym.zero_left]
    · have h3' : (p : ℤ) % 3 = 1 := by omega
      simp [h3, h3']
    · have h3' : (p : ℤ) % 3 = 2 := by omega
      simp only [h3, h3', show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, Nat.cast_ofNat]
      rw [show (2 : ℤ) = (-1 : ℤ) % (3 : ℕ) by norm_num, ← jacobiSym.mod_left,
        jacobiSym.at_neg_one (by decide)]
      decide

/-- `d ↦ χ₋₃(d) d^{λ−1}`. -/
noncomputable def leg3TwistAF (lam : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d ↦ (leg3 d : ℂ) * (d : ℂ) ^ (lam - 1), by simp [leg3]⟩

theorem leg3TwistAF_apply (lam d : ℕ) :
    leg3TwistAF lam d = (leg3 d : ℂ) * (d : ℂ) ^ (lam - 1) := rfl

theorem isMultiplicative_leg3TwistAF (lam : ℕ) : (leg3TwistAF lam).IsMultiplicative := by
  refine ⟨by simp [leg3TwistAF_apply, leg3], fun {m n} _ ↦ ?_⟩
  simp only [leg3TwistAF_apply, Nat.cast_mul, leg3_mul, Int.cast_mul, mul_pow]
  ring

/-- **The twist at `t = 3`**: the Euler product `Π_p (1 − (−3/p)p^{λ−1}p^{−s})⁻¹` has coefficients
`χ₋₃(d) d^{λ−1}`. -/
theorem twistAF_three {lam : ℕ} (hlam : 1 ≤ lam) :
    twistAF ((lam : ℤ) + 1) 3 = leg3TwistAF lam := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_twistAF _ _) _
    (isMultiplicative_leg3TwistAF lam)]
  intro p e hp
  rw [twistAF_prime_pow _ _ hp, leg3TwistAF_apply, rayChar, kronDisc_neg_three hp,
    leg3_natCast_pow, show (lam : ℤ) + 1 - 2 = ((lam - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  push_cast
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e]

/-! ## The `(n, J)`-sum of strip integrals -/

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

theorem hasSum_integral_strip_tTM3 (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    HasSum (fun p ↦ ∫ τ in strip, tTM3 H z p τ) (∫ τ in strip, kdM3.unfoldG H z τ) := by
  have hfin := tsum_lintegral_tTM3_ne_top H hk z
  have hsum : Summable fun p ↦ ∫ τ in strip, tTM3 H z p τ := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun p ↦ ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (integrableOn_tTM3 H hk z p).2.ne
      (eNorm_integral_le_lintegral_eNorm _)
  have hint : ∫ τ in strip, kdM3.unfoldG H z τ = ∑' p, ∫ τ in strip, tTM3 H z p τ := by
    rw [← integral_tsum (fun p ↦ (measurable_tTM3 H z p).aestronglyMeasurable) hfin]
    exact setIntegral_congr_fun measurableSet_strip fun τ _ ↦ (hasSum_tTM3 H z τ).tsum_eq.symm
  rw [hint]
  exact hsum.hasSum

/-- **The terms `J ≥ 0` vanish**: `c(0) = 0`, and `V_λ(y, w₀, √3J/2) = 0` for `J > 0`. -/
theorem integral_strip_tTM3_of_nonneg (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ)
    (hp : 0 ≤ p.2) : ∫ τ in strip, tTM3 H z p τ = 0 := by
  rw [integral_strip_tTM3 H hk z]
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simp [H.coeff_nonpos 0 le_rfl]
  · obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by have := one_le_of_even hk; omega⟩
    have hn : (0 : ℝ) < ((p.1 : ℕ) : ℤ) := by exact_mod_cast p.1.pos
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hJ : (0 : ℝ) < Real.sqrt 3 * (p.2 : ℝ) / 2 := by
      have : (0 : ℝ) < (p.2 : ℝ) := Int.cast_pos.mpr h
      positivity
    rw [vKer_pos z.im_pos (div_pos (mul_pos z.im_pos hn) h3) hJ m]
    simp

/-- The constant of the `D = −3` lift: `C_λ^{(−3)} = −2√3 i (2i)^λ`. -/
noncomputable def liftCM3 (lam : ℕ) : ℂ := -2 * r3 * I * (2 * I) ^ lam

theorem liftCM3_ne_zero (lam : ℕ) : liftCM3 lam ≠ 0 := by
  unfold liftCM3
  have h2 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) r3_ne_zero) I_ne_zero)
    (pow_ne_zero _ h2)

/-- `C_{2m+1}^{(−3)} = 4√3 · (−4)^m`. -/
theorem liftCM3_two_mul_add_one (m : ℕ) : liftCM3 (2 * m + 1) = 4 * r3 * (-4) ^ m := by
  have h : (2 * I : ℂ) ^ (2 * m + 1) = (-4) ^ m * (2 * I) := by
    rw [pow_succ, pow_mul, mul_pow, I_sq]
    ring
  rw [liftCM3, h]
  linear_combination (-4 * r3 * (-4 : ℂ) ^ m) * I_sq

theorem liftCM3_nine : liftCM3 9 = 1024 * r3 := by
  rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, liftCM3_two_mul_add_one]
  ring

/-- **`V_{m+1}` at `w₀ = yn/√3`, `j = −√3J/2`**:
`V_{m+1}(y, yn/√3, −√3J/2) = (−2i)^{m+1} (2/y) (2/√3)^m n^m e^{−2πJny}`. -/
theorem vKer_neg_m3 {y n J : ℝ} (hy : 0 < y) (hn : 0 < n) (hJ : 0 < J) (m : ℕ) :
    vKer (m + 1) y (y * n / Real.sqrt 3) (-(Real.sqrt 3 * J / 2)) =
      (-2 * I) ^ (m + 1) * (2 / y) * (2 / r3) ^ m * n ^ m *
        Real.exp (-(2 * π * J * n * y)) := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [vKer_neg hy (by positivity) (by positivity) m]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hr3 : r3 ≠ 0 := r3_ne_zero
  have he : Real.exp (-(4 * π * (Real.sqrt 3 * J / 2) * (y * n / Real.sqrt 3))) =
      Real.exp (-(2 * π * J * n * y)) := by
    congr 1
    field_simp
    ring
  rw [he]
  push_cast
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, pow_succ (π : ℂ), pow_succ (y : ℂ), div_pow,
    div_pow, mul_pow]
  field_simp

/-- **The terms `J = −K < 0` at `D = −3`**:
`(2y/√3) ∫_{strip} F_z(·; n, −K) dμ = C_λ^{(−3)} χ₋₃(n) n^{λ−1} c(3K²) e(Knz)`. -/
theorem prefactor_mul_integral_strip_tTM3_neg (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (n J : ℕ+) :
    ((2 * z.im / Real.sqrt 3 : ℝ) : ℂ) * ∫ τ in strip, tTM3 H z (n, -((J : ℕ) : ℤ)) τ =
      liftCM3 lam * leg3 ((n : ℕ) : ℤ) * ((n : ℕ) : ℂ) ^ (lam - 1) *
        H.coeff (3 * ((J : ℕ) : ℤ) ^ 2) *
          cexp (2 * π * I * (((J : ℕ) * (n : ℕ) : ℕ) : ℂ) * z) := by
  obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by have := one_le_of_even hk; omega⟩
  rw [integral_strip_tTM3 H hk z, cexp_pair]
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hJ : (0 : ℝ) < ((J : ℕ) : ℝ) := by exact_mod_cast J.pos
  have hv := vKer_neg_m3 z.im_pos hn hJ m
  have e1 : Real.sqrt 3 * (((-((J : ℕ) : ℤ) : ℤ)) : ℝ) / 2 =
      -(Real.sqrt 3 * ((J : ℕ) : ℝ) / 2) := by push_cast; ring
  have e2 : ((((n : ℕ) : ℤ)) : ℝ) = ((n : ℕ) : ℝ) := by push_cast; ring
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  have hr3 : r3 ≠ 0 := r3_ne_zero
  simp only [e1, e2, hv, neg_sq]
  simp only [map_mul, map_pow, map_neg, map_ofNat, conj_I, conj_ofReal, map_intCast, map_div₀,
    Nat.add_sub_cancel, liftCM3, ← Complex.exp_conj, Complex.ofReal_natCast, map_natCast,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [pow_succ' (r3 / 2), div_pow, div_pow]
  field_simp

/-- **The Fourier expansion of `Φ_{-3}`, as a double series**:
`Φ_{-3}(z) = C_λ^{(−3)} Σ_{n, J ≥ 1} χ₋₃(n) n^{λ−1} c(3J²) e(Jnz)`. -/
theorem hasSum_shkLiftM3 (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    HasSum (fun p : ℕ+ × ℕ+ ↦ liftCM3 lam * leg3 ((p.1 : ℕ) : ℤ) * ((p.1 : ℕ) : ℂ) ^ (lam - 1) *
      H.coeff (3 * ((p.2 : ℕ) : ℤ) ^ 2) *
        cexp (2 * π * I * (((p.2 : ℕ) * (p.1 : ℕ) : ℕ) : ℂ) * z)) (kdM3.shkLift H z) := by
  have h := (hasSum_integral_strip_tTM3 H hk z).mul_left ((2 * z.im / Real.sqrt 3 : ℝ) : ℂ)
  rw [← shkLiftM3_eq_strip H hk z] at h
  have hf : ∀ p ∉ Set.range negPair,
      ((2 * z.im / Real.sqrt 3 : ℝ) : ℂ) * ∫ τ in strip, tTM3 H z p τ = 0 := by
    intro p hp
    have h0 : 0 ≤ p.2 := by
      by_contra hneg
      rw [not_le] at hneg
      refine hp ⟨(p.1, ⟨(-p.2).toNat, by omega⟩), Prod.ext rfl ?_⟩
      simp only [negPair, PNat.mk_coe]
      omega
    rw [integral_strip_tTM3_of_nonneg H hk z p h0, mul_zero]
  have h' := (negPair_injective.hasSum_iff hf).mpr h
  have hfun : (fun p : ℕ+ × ℕ+ ↦ liftCM3 lam * leg3 ((p.1 : ℕ) : ℤ) *
      ((p.1 : ℕ) : ℂ) ^ (lam - 1) * H.coeff (3 * ((p.2 : ℕ) : ℤ) ^ 2) *
        cexp (2 * π * I * (((p.2 : ℕ) * (p.1 : ℕ) : ℕ) : ℂ) * z)) =
      (fun p ↦ ((2 * z.im / Real.sqrt 3 : ℝ) : ℂ) * ∫ τ in strip, tTM3 H z p τ) ∘ negPair := by
    funext p
    exact (prefactor_mul_integral_strip_tTM3_neg H hk z p.1 p.2).symm
  rw [hfun]
  exact h'

/-! ## The match with Shimura's lift at `t = 3` and cuspidality -/

/-- **The coefficients of `Φ_{-3}`**:
`A(N) = C_λ^{(−3)} · (Shimura's lift of `c` at `t = 3`)(N)`. -/
noncomputable def liftCoeffM3 (N : ℤ) : ℂ :=
  if 0 < N then liftCM3 lam * shimuraLift ((lam : ℤ) + 1) H.coeff 3 N.toNat else 0

theorem liftCoeffM3_nonpos : ∀ N ≤ 0, liftCoeffM3 H N = 0 := fun N hN ↦ by
  simp [liftCoeffM3, not_lt.mpr hN]

/-- `(Shimura's lift at `t = 3`)(N) = Σ_{de = N} χ₋₃(d) d^{λ−1} c(3e²)`. -/
theorem shimuraLift_three_apply (hk : Even ((lam : ℤ) + 1)) {N : ℕ} (hN : N ≠ 0) :
    shimuraLift ((lam : ℤ) + 1) H.coeff 3 N = ∑ x ∈ N.divisorsAntidiagonal,
      (leg3 x.1 : ℂ) * (x.1 : ℂ) ^ (lam - 1) * H.coeff (3 * (x.2 : ℤ) ^ 2) := by
  rw [shimuraLift_apply _ _ _ hN, twistAF_three (one_le_of_even hk),
    Nat.sum_divisorsAntidiagonal
      (fun a b ↦ (leg3 a : ℂ) * (a : ℂ) ^ (lam - 1) * H.coeff (3 * (b : ℤ) ^ 2))]
  rfl

/-- **Regrouping by `N = nJ`**: `Φ_{-3}(z) = Σ_{N ≥ 1} A(N) e(Nz)`. -/
theorem hasSum_shkLiftM3_pnat (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    HasSum (fun N : ℕ+ ↦ liftCoeffM3 H ((N : ℕ) : ℤ) *
      cexp (2 * π * I * ((((N : ℕ) : ℤ) : ℂ) * z))) (kdM3.shkLift H z) := by
  have h := ((Equiv.hasSum_iff sigmaAntidiagonalEquivProd).mpr (hasSum_shkLiftM3 H hk z)).sigma
    (fun N ↦ hasSum_fintype _)
  convert h using 1
  funext N
  have hN : 0 < ((N : ℕ) : ℤ) := by exact_mod_cast N.pos
  simp only [liftCoeffM3, hN, ↓reduceIte]
  rw [Int.toNat_natCast, shimuraLift_three_apply H hk N.ne_zero,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := (Nat.mem_divisorsAntidiagonal.mp c.2).1
  simp only [Function.comp, sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk,
    divisorsAntidiagonalFactors, PNat.mk_coe]
  rw [mul_comm c.1.2 c.1.1, hc]
  push_cast
  ring_nf

theorem shkLiftM3_eq_qser (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    kdM3.shkLift H z = qser (liftCoeffM3 H) z := by
  rw [qser]
  exact ((hasSum_int_of_pnat (liftCoeffM3_nonpos H) z
    (hasSum_shkLiftM3_pnat H hk z)).tsum_eq).symm

theorem qsummable_liftCoeffM3 (hk : Even ((lam : ℤ) + 1)) : QSummable (liftCoeffM3 H) := by
  intro y hy
  have h := hasSum_int_of_pnat (liftCoeffM3_nonpos H) _ (hasSum_shkLiftM3_pnat H hk (pt 0 hy))
  refine (summable_norm_iff.mpr h.summable).congr fun N ↦ ?_
  rw [norm_mul, norm_cexp_qn, UpperHalfPlane.coe_im, im_pt]

theorem qser_liftCoeffM3_S (hk : Even ((lam : ℤ) + 1)) (τ : ℂ) (hτ : 0 < τ.im) :
    qser (liftCoeffM3 H) (-1 / τ) = τ ^ ((2 * lam : ℕ) : ℤ) * qser (liftCoeffM3 H) τ := by
  have h1 := kdM3.shkLift_S H (UpperHalfPlane.mk τ hτ)
  rw [shkLiftM3_eq_qser H hk, shkLiftM3_eq_qser H hk, UpperHalfPlane.modular_S_smul] at h1
  rw [zpow_natCast, show -1 / τ = (-τ)⁻¹ by rw [inv_neg, neg_div, one_div], h1]

/-- **Holomorphy and cuspidality**: `Φ_{-3}(h)` is a cusp form of weight `2λ` for `SL(2, ℤ)`. -/
noncomputable def shkCuspM3 (hk : Even ((lam : ℤ) + 1)) : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) :=
  cuspFormOfQSeries _ (liftCoeffM3 H) (qsummable_liftCoeffM3 H hk) (liftCoeffM3_nonpos H)
    (qser_liftCoeffM3_S H hk)

theorem shkCuspM3_apply (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    shkCuspM3 H hk z = kdM3.shkLift H z :=
  (shkLiftM3_eq_qser H hk z).symm

/-- `A(1) = C_λ^{(−3)} c(3)`. -/
theorem liftCoeffM3_one (hk : Even ((lam : ℤ) + 1)) :
    liftCoeffM3 H 1 = liftCM3 lam * H.coeff 3 := by
  simp only [liftCoeffM3, zero_lt_one, ↓reduceIte]
  rw [show (1 : ℤ).toNat = 1 from rfl, shimuraLift_three_apply H hk one_ne_zero]
  simp [leg3]

theorem hasSum_qParam_shkCuspM3 (hk : Even ((lam : ℤ) + 1)) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ liftCoeffM3 H m • Function.Periodic.qParam 1 τ ^ m)
      (shkCuspM3 H hk τ) := by
  rw [shkCuspM3_apply]
  have h := hasSum_int_of_pnat (liftCoeffM3_nonpos H) τ (hasSum_shkLiftM3_pnat H hk τ)
  have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ)) := Nat.cast_injective
  have hf : ∀ x ∉ Set.range (fun m : ℕ ↦ (m : ℤ)),
      liftCoeffM3 H x * cexp (2 * π * I * (x * τ)) = 0 := by
    intro x hx
    have hx0 : x ≤ 0 := by
      by_contra h0
      exact hx ⟨x.toNat, by simp only; omega⟩
    rw [liftCoeffM3_nonpos H x hx0, zero_mul]
  convert (hinj.hasSum_iff hf).mpr h using 1
  funext m
  simp only [Function.comp_apply, smul_eq_mul, Function.Periodic.qParam]
  rw [← Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem qExpansion_coeff_shkCuspM3 (hk : Even ((lam : ℤ) + 1)) (m : ℕ) :
    (qExpansion 1 (shkCuspM3 H hk)).coeff m = liftCoeffM3 H m :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (hasSum_qParam_shkCuspM3 H hk) m).symm

theorem liftCoeffM3_eq_hecke {ev : ℕ → ℂ}
    (hev : ∀ p : ℕ, p.Prime → kohnenT ((lam : ℤ) + 1) p H.coeff = ev p • H.coeff) {N : ℕ}
    (hN : 0 < N) :
    liftCoeffM3 H N = liftCM3 lam * H.coeff 3 * heckeAF ((lam : ℤ) + 1) ev N := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  simp only [liftCoeffM3, hN', ↓reduceIte]
  rw [Int.toNat_natCast, shimura_plusCuspForm plusFundamental_three H hev, mul_assoc]

/-! ## The witness `φ_{10,1}` (`λ = 9`): `Φ_{-3}(h) = 1024√3 · ΔE₆` -/

theorem hTen_coeff_three : hTen.coeff 3 = 1 := phiTenPlus_coeff_three

theorem shkCuspM3_hTen_ne_zero : shkCuspM3 hTen even_nine_add_one ≠ 0 := by
  intro h0
  have h1 := qExpansion_coeff_shkCuspM3 hTen even_nine_add_one 1
  rw [h0] at h1
  simp only [FunLike.coe_zero, qExpansion_zero, _root_.map_zero, Nat.cast_one] at h1
  rw [liftCoeffM3_one hTen even_nine_add_one, hTen_coeff_three, mul_one] at h1
  exact liftCM3_ne_zero 9 h1.symm

theorem exists_hTenM3 :
    ∃ c : ℂ, ∀ z : ℍ, shkCuspM3 hTen even_nine_add_one z =
      c * (ModularForm.discriminant z * E₆ z) :=
  exists_eq_smul_discriminant_mul_E₆ (shkCuspM3 hTen even_nine_add_one : CuspForm 𝒮ℒ 18)

/-- **`Φ_{-3}(h) = C₉^{(−3)} c(3) · ΔE₆ = 1024√3 · ΔE₆`.** -/
theorem shkCuspM3_hTen_apply (z : ℍ) :
    shkCuspM3 hTen even_nine_add_one z = 1024 * r3 * (ModularForm.discriminant z * E₆ z) := by
  obtain ⟨c, hc⟩ := exists_hTenM3
  have h1 := (qExpansion_coeff_shkCuspM3 hTen even_nine_add_one 1).symm.trans
    (coeff_eq_of_eq_smul _ hc 1)
  rw [Nat.cast_one, liftCoeffM3_one hTen even_nine_add_one, liftCM3_nine, hTen_coeff_three,
    dE6_one] at h1
  have hc1 : c = 1024 * r3 := by linear_combination -h1
  rw [hc z, hc1]

theorem shkLiftM3_hTen_apply (z : ℍ) :
    kdM3.shkLift hTen z = 1024 * r3 * (ModularForm.discriminant z * E₆ z) := by
  rw [← shkCuspM3_apply hTen even_nine_add_one, shkCuspM3_hTen_apply]

end TauTrack.ShimuraKohnen.MinusThree
