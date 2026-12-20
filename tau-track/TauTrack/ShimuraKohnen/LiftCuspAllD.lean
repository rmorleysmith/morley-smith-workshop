module

public import TauTrack.ShimuraKohnen.LiftFourierAllD
public import TauTrack.ShimuraKohnen.LiftWitness
public import TauTrack.ShimuraKohnen.LiftWitnessTwelve
public import TauTrack.ShimuraKohnen.TwistCentral

/-!
# Phase C.3: the uniform `D < 0` theta lift is Shimura's lift at `t = |D|`, and witnesses

Mirrors `LiftCuspM3.lean` and `LiftWitnessTwelve.lean` uniformly for every negative fundamental
discriminant `D < 0` (`hD : Int.IsFundamentalDiscr D`, `hDneg : D < 0`), generic weight `lam : ℕ`,
and plus-space cusp form `H : PlusCuspForm ((lam : ℤ) + 1)`.

* **The character twist.** `chiDTwistAF` (`d ↦ χ_D(d) d^{λ−1}`), `isMultiplicative_chiDTwistAF`,
  and **`twistAF_allD`**: `ShimuraPlus.twistAF (λ + 1) |D| = chiDTwistAF D hD λ`.
* **The swap and `v`-integral.** `hasSum_integral_strip_tTAllD`, `integral_strip_tTAllD_of_nonneg`
  (`J ≥ 0` vanishes), **`liftCD`** (`C_λ^{(D)} = −2√|D| i (2i)^λ`, with `liftCD_two_mul_add_one`,
  `liftCD_nine = 1024√|D|`, `liftCD_eleven = −4096√|D|`), `vKer_neg_allD`,
  **`prefactor_mul_integral_strip_tTAllD_neg`**, and **`hasSum_shkLiftAllD`**:
  `Φ_D(z) = C_λ^{(D)} Σ_{n, J ≥ 1} χ_D(n) n^{λ−1} c(|D|J²) e(Jnz)`.
* **Shimura match and cuspidality.** `liftCoeffAllD` (`A(N) = C_λ^{(D)} · shimuraLift (λ+1) c |D|`),
  `shimuraLift_allD_apply`, `hasSum_shkLiftAllD_pnat`, `shkLiftAllD_eq_qser`,
  `qsummable_liftCoeffAllD`, `qser_liftCoeffAllD_S`, **`shkCuspAllD`** (`CuspForm 𝒮ℒ (2λ)`),
  `shkCuspAllD_apply`, `liftCoeffAllD_one` (`A(1) = C_λ^{(D)} c(|D|)`),
  `qExpansion_coeff_shkCuspAllD`, and `liftCoeffAllD_eq_hecke`.
* **Unconditional witnesses (no `c(|D|) ≠ 0` hypothesis).**
  - At `λ = 9` (`hTen`, `φ_{10,1}`): `liftCoeffAllD_hTen`, **`shkCuspAllD_hTen_apply`**,
    **`shkLiftAllD_hTen_apply`**, and **`shkLiftAllD_hTen_eq`**:
    `Φ_D(hTen) = 1024√|D| · c(|D|) · ΔE₆`.
  - At `λ = 11` (`hTwelve`, `φ_{12,1}`): `liftCoeffAllD_hTwelve`, **`shkCuspAllD_hTwelve_apply`**,
    and **`shkLiftAllD_hTwelve_apply`**:
    `Φ_D(hTwelve) = −4096√|D| · c(|D|) · ΔE₄E₆`.

No named inputs.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory ArithmeticFunction ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open TauCeti.Multiquadratic
open scoped Real MatrixGroups ComplexConjugate

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace TauTrack.RankinSelberg

/-! ## The character `χ_D` and the Shimura twist at `t = |D|` -/

/-- `d ↦ χ_D(d) d^{λ−1}` as an arithmetic function. -/
noncomputable def chiDTwistAF (D : ℤ) (hD : Int.IsFundamentalDiscr D) (lam : ℕ) :
    ArithmeticFunction ℂ :=
  ⟨fun d ↦ if d = 0 then 0 else
      (fundamentalDiscriminantChar D hD (d : ZMod D.natAbs) : ℂ) * (d : ℂ) ^ (lam - 1),
    by simp⟩

theorem chiDTwistAF_apply_of_ne_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ)
    {d : ℕ} (hd : d ≠ 0) :
    chiDTwistAF D hD lam d =
      (fundamentalDiscriminantChar D hD (d : ZMod D.natAbs) : ℂ) * (d : ℂ) ^ (lam - 1) := by
  simp [chiDTwistAF, hd]

theorem chiDTwistAF_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (lam d : ℕ) :
    chiDTwistAF D hD lam d =
      (fundamentalDiscriminantChar D hD (d : ZMod D.natAbs) : ℂ) * (d : ℂ) ^ (lam - 1) := by
  by_cases hd : d = 0
  · subst hd
    have h3 := three_le_natAbs_of_neg hD hDneg
    have : Fact (1 < D.natAbs) := ⟨by omega⟩
    have h0 : fundamentalDiscriminantChar D hD (0 : ZMod D.natAbs) = 0 :=
      MulChar.map_nonunit _ not_isUnit_zero
    simp [chiDTwistAF, h0]
  · exact chiDTwistAF_apply_of_ne_zero hD lam hd

theorem isMultiplicative_chiDTwistAF {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ) :
    (chiDTwistAF D hD lam).IsMultiplicative := by
  refine ⟨by simp [chiDTwistAF], fun {m n} _ ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [chiDTwistAF]
  by_cases hn : n = 0
  · subst hn; simp [chiDTwistAF]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [chiDTwistAF_apply_of_ne_zero hD lam hmn, chiDTwistAF_apply_of_ne_zero hD lam hm,
    chiDTwistAF_apply_of_ne_zero hD lam hn]
  simp only [Nat.cast_mul, map_mul, Int.cast_mul, mul_pow]
  ring

/-- **The Shimura twist at `t = |D|`**: the Euler product
`Π_p (1 − (D/p) p^{λ−1} p^{−s})⁻¹` has coefficients `χ_D(d) d^{λ−1}`. -/
theorem twistAF_allD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (hlam : 1 ≤ lam) :
    twistAF ((lam : ℤ) + 1) (D.natAbs : ℤ) = chiDTwistAF D hD lam := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_twistAF _ _) _
    (isMultiplicative_chiDTwistAF hD lam)]
  intro p e hp
  have hneg : -(D.natAbs : ℤ) = D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le
    omega
  rw [twistAF_prime_pow _ _ hp, chiDTwistAF_apply hD hDneg, rayChar, hneg,
    kronDisc_eq_fundamentalDiscriminantChar hD hp,
    show (lam : ℤ) + 1 - 2 = ((lam - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  simp only [Nat.cast_pow, map_pow, Int.cast_pow]
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e]

/-! ## The `(n, J)`-sum of strip integrals and the constant `liftCD` -/

theorem hasSum_integral_strip_tTAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    HasSum (fun p ↦ ∫ τ in strip, tTAllD D hD H z p τ)
      (∫ τ in strip, (kdD D hD hDneg).unfoldG H z τ) := by
  have hfin := tsum_lintegral_tTAllD_ne_top hD hDneg H hk z
  have hsum : Summable fun p ↦ ∫ τ in strip, tTAllD D hD H z p τ := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun p ↦ ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (integrableOn_tTAllD hD hDneg H hk z p).2.ne
      (eNorm_integral_le_lintegral_eNorm _)
  have hint : ∫ τ in strip, (kdD D hD hDneg).unfoldG H z τ =
      ∑' p, ∫ τ in strip, tTAllD D hD H z p τ := by
    rw [← integral_tsum (fun p ↦ (measurable_tTAllD hD hDneg H z p).aestronglyMeasurable) hfin]
    exact setIntegral_congr_fun measurableSet_strip fun τ _ ↦
      (hasSum_tTAllD hD hDneg H z τ).tsum_eq.symm
  rw [hint]
  exact hsum.hasSum

/-- **The terms `J ≥ 0` vanish**: `c(0) = 0`, and `V_λ(y, w₀, √|D| J / 2) = 0` for `J > 0`. -/
theorem integral_strip_tTAllD_of_nonneg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (z : ℍ)
    (p : ℕ+ × ℤ) (hp : 0 ≤ p.2) : ∫ τ in strip, tTAllD D hD H z p τ = 0 := by
  rw [integral_strip_tTAllD hD hDneg H hk z]
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simp [H.coeff_nonpos 0 le_rfl]
  · obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by have := one_le_of_even hk; omega⟩
    have hn : (0 : ℝ) < ((p.1 : ℕ) : ℤ) := by exact_mod_cast p.1.pos
    have hκ : (0 : ℝ) < Real.sqrt D.natAbs :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (natAbs_pos_of_neg hD hDneg))
    have hJ : (0 : ℝ) < Real.sqrt D.natAbs * (p.2 : ℝ) / 2 := by
      have : (0 : ℝ) < (p.2 : ℝ) := Int.cast_pos.mpr h
      positivity
    rw [vKer_pos z.im_pos (div_pos (mul_pos z.im_pos hn) hκ) hJ m]
    simp

/-- The constant of the `D < 0` lift at `t = |D|`: `C_λ^{(D)} = −2√t i (2i)^λ`. -/
noncomputable def liftCD (t lam : ℕ) : ℂ := -2 * (Real.sqrt t : ℂ) * I * (2 * I) ^ lam

theorem liftCD_ne_zero {t : ℕ} (ht : 0 < t) (lam : ℕ) : liftCD t lam ≠ 0 := by
  unfold liftCD
  have h2 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hr : (Real.sqrt t : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
    exact_mod_cast this.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr) I_ne_zero)
    (pow_ne_zero _ h2)

/-- `C_{2m+1}^{(D)} = 4√t · (−4)^m`. -/
theorem liftCD_two_mul_add_one (t m : ℕ) :
    liftCD t (2 * m + 1) = 4 * (Real.sqrt t : ℂ) * (-4) ^ m := by
  have h : (2 * I : ℂ) ^ (2 * m + 1) = (-4) ^ m * (2 * I) := by
    rw [pow_succ, pow_mul, mul_pow, I_sq]
    ring
  rw [liftCD, h]
  linear_combination (-4 * (Real.sqrt t : ℂ) * (-4 : ℂ) ^ m) * I_sq

theorem liftCD_nine (t : ℕ) : liftCD t 9 = 1024 * (Real.sqrt t : ℂ) := by
  rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, liftCD_two_mul_add_one]
  ring

theorem liftCD_eleven (t : ℕ) : liftCD t 11 = -4096 * (Real.sqrt t : ℂ) := by
  rw [show (11 : ℕ) = 2 * 5 + 1 by norm_num, liftCD_two_mul_add_one]
  ring

/-- **`V_{m+1}` at `w₀ = yn/√t`, `j = −√t J / 2`**:
`V_{m+1}(y, yn/√t, −√t J / 2) = (−2i)^{m+1} (2/y) (2/√t)^m n^m e^{−2πJny}`. -/
theorem vKer_neg_allD {t : ℕ} (ht : 0 < t) {y n J : ℝ} (hy : 0 < y) (hn : 0 < n) (hJ : 0 < J)
    (m : ℕ) :
    vKer (m + 1) y (y * n / Real.sqrt t) (-(Real.sqrt t * J / 2)) =
      (-2 * I) ^ (m + 1) * (2 / y) * (2 / (Real.sqrt t : ℂ)) ^ m * n ^ m *
        Real.exp (-(2 * π * J * n * y)) := by
  have hκ : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  rw [vKer_neg hy (by positivity) (by positivity) m]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hr : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
  have he : Real.exp (-(4 * π * (Real.sqrt t * J / 2) * (y * n / Real.sqrt t))) =
      Real.exp (-(2 * π * J * n * y)) := by
    congr 1
    field_simp
    ring
  rw [he]
  push_cast
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, pow_succ (π : ℂ), pow_succ (y : ℂ), div_pow,
    div_pow, mul_pow]
  field_simp

/-- **The terms `J = −K < 0` for any negative fundamental `D < 0`**:
`(2y/√|D|) ∫_{strip} F_z(·; n, −K) dμ = C_λ^{(D)} χ_D(n) n^{λ−1} c(|D|K²) e(Knz)`. -/
theorem prefactor_mul_integral_strip_tTAllD_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1))
    (z : ℍ) (n J : ℕ+) :
    ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ) *
        ∫ τ in strip, tTAllD D hD H z (n, -((J : ℕ) : ℤ)) τ =
      liftCD D.natAbs lam * (fundamentalDiscriminantChar D hD ((n : ℕ) : ℤ) : ℂ) *
        ((n : ℕ) : ℂ) ^ (lam - 1) * H.coeff ((D.natAbs : ℤ) * ((J : ℕ) : ℤ) ^ 2) *
        cexp (2 * π * I * (((J : ℕ) * (n : ℕ) : ℕ) : ℂ) * z) := by
  obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by have := one_le_of_even hk; omega⟩
  rw [integral_strip_tTAllD hD hDneg H hk z, cexp_pair]
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hJ : (0 : ℝ) < ((J : ℕ) : ℝ) := by exact_mod_cast J.pos
  have hv := vKer_neg_allD (natAbs_pos_of_neg hD hDneg) z.im_pos hn hJ m
  have e1 : Real.sqrt D.natAbs * (((-((J : ℕ) : ℤ) : ℤ)) : ℝ) / 2 =
      -(Real.sqrt D.natAbs * ((J : ℕ) : ℝ) / 2) := by push_cast; ring
  have e2 : ((((n : ℕ) : ℤ)) : ℝ) = ((n : ℕ) : ℝ) := by push_cast; ring
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  have hr : rD D ≠ 0 := rD_ne_zero hD hDneg
  simp only [e1, e2, hv, neg_sq]
  simp only [map_mul, map_pow, map_neg, map_ofNat, conj_I, conj_ofReal, map_intCast, map_div₀,
    Nat.add_sub_cancel, liftCD, ← Complex.exp_conj, Complex.ofReal_natCast, map_natCast,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [pow_succ' (rD D / 2), div_pow, div_pow]
  field_simp

/-- **The Fourier expansion of `Φ_D`, as a double series**:
`Φ_D(z) = C_λ^{(D)} Σ_{n, J ≥ 1} χ_D(n) n^{λ−1} c(|D|J²) e(Jnz)`. -/
theorem hasSum_shkLiftAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    HasSum (fun p : ℕ+ × ℕ+ ↦ liftCD D.natAbs lam *
        (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) * ((p.1 : ℕ) : ℂ) ^ (lam - 1) *
        H.coeff ((D.natAbs : ℤ) * ((p.2 : ℕ) : ℤ) ^ 2) *
          cexp (2 * π * I * (((p.2 : ℕ) * (p.1 : ℕ) : ℕ) : ℂ) * z))
      ((kdD D hD hDneg).shkLift H z) := by
  have h := (hasSum_integral_strip_tTAllD hD hDneg H hk z).mul_left
    ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ)
  rw [← shkLiftAllD_eq_strip hD hDneg H hk z] at h
  have hf : ∀ p ∉ Set.range negPair,
      ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ) * ∫ τ in strip, tTAllD D hD H z p τ = 0 := by
    intro p hp
    have h0 : 0 ≤ p.2 := by
      by_contra hneg
      rw [not_le] at hneg
      refine hp ⟨(p.1, ⟨(-p.2).toNat, by omega⟩), Prod.ext rfl ?_⟩
      simp only [negPair, PNat.mk_coe]
      omega
    rw [integral_strip_tTAllD_of_nonneg hD hDneg H hk z p h0, mul_zero]
  have h' := (negPair_injective.hasSum_iff hf).mpr h
  have hfun : (fun p : ℕ+ × ℕ+ ↦ liftCD D.natAbs lam *
      (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) * ((p.1 : ℕ) : ℂ) ^ (lam - 1) *
      H.coeff ((D.natAbs : ℤ) * ((p.2 : ℕ) : ℤ) ^ 2) *
        cexp (2 * π * I * (((p.2 : ℕ) * (p.1 : ℕ) : ℕ) : ℂ) * z)) =
      (fun p ↦ ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ) *
        ∫ τ in strip, tTAllD D hD H z p τ) ∘ negPair := by
    funext p
    exact (prefactor_mul_integral_strip_tTAllD_neg hD hDneg H hk z p.1 p.2).symm
  rw [hfun]
  exact h'

/-! ## Match with Shimura's lift at `t = |D|` and cuspidality -/

/-- **The coefficients of `Φ_D`**:
`A(N) = C_λ^{(D)} · (Shimura's lift of `c` at `t = |D|`)(N)`. -/
noncomputable def liftCoeffAllD (D : ℤ) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))
    (N : ℤ) : ℂ :=
  if 0 < N then
    liftCD D.natAbs lam * shimuraLift ((lam : ℤ) + 1) H.coeff (D.natAbs : ℤ) N.toNat
  else 0

theorem liftCoeffAllD_nonpos (D : ℤ) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) :
    ∀ N ≤ 0, liftCoeffAllD D H N = 0 := fun N hN ↦ by
  simp [liftCoeffAllD, not_lt.mpr hN]

/-- `(Shimura's lift at `t = |D|`)(N) = Σ_{de = N} χ_D(d) d^{λ−1} c(|D|e²)`. -/
theorem shimuraLift_allD_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1))
    {N : ℕ} (hN : N ≠ 0) :
    shimuraLift ((lam : ℤ) + 1) H.coeff (D.natAbs : ℤ) N = ∑ x ∈ N.divisorsAntidiagonal,
      (fundamentalDiscriminantChar D hD (x.1 : ZMod D.natAbs) : ℂ) * (x.1 : ℂ) ^ (lam - 1) *
        H.coeff ((D.natAbs : ℤ) * (x.2 : ℤ) ^ 2) := by
  rw [shimuraLift_apply _ _ _ hN, twistAF_allD hD hDneg (one_le_of_even hk),
    Nat.sum_divisorsAntidiagonal
      (fun a b ↦ (fundamentalDiscriminantChar D hD (a : ZMod D.natAbs) : ℂ) *
        (a : ℂ) ^ (lam - 1) * H.coeff ((D.natAbs : ℤ) * (b : ℤ) ^ 2))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [chiDTwistAF_apply hD hDneg]

/-- **Regrouping by `N = nJ`**: `Φ_D(z) = Σ_{N ≥ 1} A(N) e(Nz)`. -/
theorem hasSum_shkLiftAllD_pnat {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    HasSum (fun N : ℕ+ ↦ liftCoeffAllD D H ((N : ℕ) : ℤ) *
        cexp (2 * π * I * ((((N : ℕ) : ℤ) : ℂ) * z)))
      ((kdD D hD hDneg).shkLift H z) := by
  have h := ((Equiv.hasSum_iff sigmaAntidiagonalEquivProd).mpr
    (hasSum_shkLiftAllD hD hDneg H hk z)).sigma (fun N ↦ hasSum_fintype _)
  convert h using 1
  funext N
  have hN : 0 < ((N : ℕ) : ℤ) := by exact_mod_cast N.pos
  simp only [liftCoeffAllD, hN, ↓reduceIte]
  rw [Int.toNat_natCast, shimuraLift_allD_apply hD hDneg H hk N.ne_zero,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := (Nat.mem_divisorsAntidiagonal.mp c.2).1
  simp only [Function.comp, sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk,
    divisorsAntidiagonalFactors, PNat.mk_coe, Int.cast_natCast]
  rw [mul_comm c.1.2 c.1.1, hc]
  push_cast
  ring_nf

theorem shkLiftAllD_eq_qser {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    (kdD D hD hDneg).shkLift H z = qser (liftCoeffAllD D H) z := by
  rw [qser]
  exact ((hasSum_int_of_pnat (liftCoeffAllD_nonpos D H) z
    (hasSum_shkLiftAllD_pnat hD hDneg H hk z)).tsum_eq).symm

theorem qsummable_liftCoeffAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) :
    QSummable (liftCoeffAllD D H) := by
  intro y hy
  have h := hasSum_int_of_pnat (liftCoeffAllD_nonpos D H) _
    (hasSum_shkLiftAllD_pnat hD hDneg H hk (pt 0 hy))
  refine (summable_norm_iff.mpr h.summable).congr fun N ↦ ?_
  rw [norm_mul, norm_cexp_qn, UpperHalfPlane.coe_im, im_pt]

theorem qser_liftCoeffAllD_S {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1))
    (τ : ℂ) (hτ : 0 < τ.im) :
    qser (liftCoeffAllD D H) (-1 / τ) = τ ^ ((2 * lam : ℕ) : ℤ) * qser (liftCoeffAllD D H) τ := by
  have h1 := (kdD D hD hDneg).shkLift_S H (UpperHalfPlane.mk τ hτ)
  rw [shkLiftAllD_eq_qser hD hDneg H hk, shkLiftAllD_eq_qser hD hDneg H hk,
    UpperHalfPlane.modular_S_smul] at h1
  rw [zpow_natCast, show -1 / τ = (-τ)⁻¹ by rw [inv_neg, neg_div, one_div], h1]

/-- **Holomorphy and cuspidality for every negative fundamental discriminant `D < 0`**:
`Φ_D(h)` is a cusp form of weight `2λ` for `SL(2, ℤ)`. -/
noncomputable def shkCuspAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) :
    CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) :=
  cuspFormOfQSeries _ (liftCoeffAllD D H) (qsummable_liftCoeffAllD hD hDneg H hk)
    (liftCoeffAllD_nonpos D H) (qser_liftCoeffAllD_S hD hDneg H hk)

theorem shkCuspAllD_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    shkCuspAllD hD hDneg H hk z = (kdD D hD hDneg).shkLift H z :=
  (shkLiftAllD_eq_qser hD hDneg H hk z).symm

/-- `A(1) = C_λ^{(D)} c(|D|)`. -/
theorem liftCoeffAllD_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) :
    liftCoeffAllD D H 1 = liftCD D.natAbs lam * H.coeff (D.natAbs : ℤ) := by
  simp only [liftCoeffAllD, zero_lt_one, ↓reduceIte]
  rw [show (1 : ℤ).toNat = 1 from rfl, shimuraLift_allD_apply hD hDneg H hk one_ne_zero]
  simp

theorem hasSum_qParam_shkCuspAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ liftCoeffAllD D H m • Function.Periodic.qParam 1 τ ^ m)
      (shkCuspAllD hD hDneg H hk τ) := by
  rw [shkCuspAllD_apply]
  have h := hasSum_int_of_pnat (liftCoeffAllD_nonpos D H) τ
    (hasSum_shkLiftAllD_pnat hD hDneg H hk τ)
  have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ)) := Nat.cast_injective
  have hf : ∀ x ∉ Set.range (fun m : ℕ ↦ (m : ℤ)),
      liftCoeffAllD D H x * cexp (2 * π * I * (x * τ)) = 0 := by
    intro x hx
    have hx0 : x ≤ 0 := by
      by_contra h0
      exact hx ⟨x.toNat, by simp only; omega⟩
    rw [liftCoeffAllD_nonpos D H x hx0, zero_mul]
  convert (hinj.hasSum_iff hf).mpr h using 1
  funext m
  simp only [Function.comp_apply, smul_eq_mul, Function.Periodic.qParam]
  rw [← Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem qExpansion_coeff_shkCuspAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (m : ℕ) :
    (qExpansion 1 (shkCuspAllD hD hDneg H hk)).coeff m = liftCoeffAllD D H m :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (hasSum_qParam_shkCuspAllD hD hDneg H hk) m).symm

theorem liftCoeffAllD_eq_hecke {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) {ev : ℕ → ℂ}
    (hev : ∀ p : ℕ, p.Prime → kohnenT ((lam : ℤ) + 1) p H.coeff = ev p • H.coeff) {N : ℕ}
    (hN : 0 < N) :
    liftCoeffAllD D H N =
      liftCD D.natAbs lam * H.coeff (D.natAbs : ℤ) * heckeAF ((lam : ℤ) + 1) ev N := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  simp only [liftCoeffAllD, hN', ↓reduceIte]
  rw [Int.toNat_natCast,
    shimura_plusCuspForm (plusFundamental_of_isFundamentalDiscr_neg hD hDneg) H hev, mul_assoc]

/-! ## Unconditional witnesses: `φ_{10,1}` (`λ = 9`) and `φ_{12,1}` (`λ = 11`) -/

theorem exists_hTenAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    ∃ c : ℂ, ∀ z : ℍ, shkCuspAllD hD hDneg hTen even_nine_add_one z =
      c * (ModularForm.discriminant z * E₆ z) :=
  exists_eq_smul_discriminant_mul_E₆
    (shkCuspAllD hD hDneg hTen even_nine_add_one : CuspForm 𝒮ℒ 18)

theorem liftCoeffAllD_hTen {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (j : ℕ) :
    liftCoeffAllD D hTen j = 1024 * rD D * hTen.coeff D.natAbs * dE6 j := by
  obtain ⟨c, hc⟩ := exists_hTenAllD hD hDneg
  have hj := fun j ↦ (qExpansion_coeff_shkCuspAllD hD hDneg hTen even_nine_add_one j).symm.trans
    (coeff_eq_of_eq_smul _ hc j)
  have h1 := hj 1
  rw [Nat.cast_one, liftCoeffAllD_one hD hDneg hTen even_nine_add_one, liftCD_nine, dE6_one] at h1
  have hc1 : c = 1024 * rD D * hTen.coeff D.natAbs := by linear_combination -h1
  rw [hj j, hc1]

/-- **`Φ_D(hTen) = 1024√|D| · c(|D|) · ΔE₆`** (unconditional, valid even when `c(|D|) = 0`). -/
theorem shkCuspAllD_hTen_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (z : ℍ) :
    shkCuspAllD hD hDneg hTen even_nine_add_one z =
      1024 * rD D * hTen.coeff D.natAbs * (ModularForm.discriminant z * E₆ z) := by
  obtain ⟨c, hc⟩ := exists_hTenAllD hD hDneg
  have h1 := (qExpansion_coeff_shkCuspAllD hD hDneg hTen even_nine_add_one 1).symm.trans
    (coeff_eq_of_eq_smul _ hc 1)
  rw [Nat.cast_one, liftCoeffAllD_one hD hDneg hTen even_nine_add_one, liftCD_nine, dE6_one] at h1
  have hc1 : c = 1024 * rD D * hTen.coeff D.natAbs := by linear_combination -h1
  rw [hc z, hc1]

theorem shkLiftAllD_hTen_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (z : ℍ) :
    (kdD D hD hDneg).shkLift hTen z =
      1024 * rD D * hTen.coeff D.natAbs * (ModularForm.discriminant z * E₆ z) := by
  rw [← shkCuspAllD_apply hD hDneg hTen even_nine_add_one, shkCuspAllD_hTen_apply]

/-- **`Φ_D(hTen) = 1024√|D| · c(|D|) · deltaE6`** in terms of `TwistCentral.deltaE6`. -/
theorem shkLiftAllD_hTen_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (z : ℍ) :
    (kdD D hD hDneg).shkLift hTen z = 1024 * rD D * hTen.coeff D.natAbs * deltaE6 z := by
  rw [shkLiftAllD_hTen_apply, deltaE6, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    shkCusp_hTen_apply]
  field_simp

theorem exists_hTwelveAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    ∃ c : ℂ, ∀ z : ℍ, shkCuspAllD hD hDneg hTwelve even_eleven_add_one z =
      c * (ModularForm.discriminant z * (E₄ z * E₆ z)) :=
  exists_eq_smul_discriminant_mul_E₁₀
    (shkCuspAllD hD hDneg hTwelve even_eleven_add_one : CuspForm 𝒮ℒ 22)

theorem liftCoeffAllD_hTwelve {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (j : ℕ) :
    liftCoeffAllD D hTwelve j = -4096 * rD D * hTwelve.coeff D.natAbs * dE10 j := by
  obtain ⟨c, hc⟩ := exists_hTwelveAllD hD hDneg
  have hj := fun j ↦
    (qExpansion_coeff_shkCuspAllD hD hDneg hTwelve even_eleven_add_one j).symm.trans
      (coeff_eq_of_eq_smul_E₁₀ _ hc j)
  have h1 := hj 1
  rw [Nat.cast_one, liftCoeffAllD_one hD hDneg hTwelve even_eleven_add_one, liftCD_eleven,
    dE10_one] at h1
  have hc1 : c = -4096 * rD D * hTwelve.coeff D.natAbs := by linear_combination -h1
  rw [hj j, hc1]

/-- **`Φ_D(hTwelve) = −4096√|D| · c(|D|) · ΔE₄E₆`** (unconditional, valid even when `c(|D|) = 0`).
-/
theorem shkCuspAllD_hTwelve_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (z : ℍ) :
    shkCuspAllD hD hDneg hTwelve even_eleven_add_one z =
      -4096 * rD D * hTwelve.coeff D.natAbs * (ModularForm.discriminant z * (E₄ z * E₆ z)) := by
  obtain ⟨c, hc⟩ := exists_hTwelveAllD hD hDneg
  have h1 := (qExpansion_coeff_shkCuspAllD hD hDneg hTwelve even_eleven_add_one 1).symm.trans
    (coeff_eq_of_eq_smul_E₁₀ _ hc 1)
  rw [Nat.cast_one, liftCoeffAllD_one hD hDneg hTwelve even_eleven_add_one, liftCD_eleven,
    dE10_one] at h1
  have hc1 : c = -4096 * rD D * hTwelve.coeff D.natAbs := by linear_combination -h1
  rw [hc z, hc1]

theorem shkLiftAllD_hTwelve_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (z : ℍ) :
    (kdD D hD hDneg).shkLift hTwelve z =
      -4096 * rD D * hTwelve.coeff D.natAbs * (ModularForm.discriminant z * (E₄ z * E₆ z)) := by
  rw [← shkCuspAllD_apply hD hDneg hTwelve even_eleven_add_one, shkCuspAllD_hTwelve_apply]

end TauTrack.ShimuraKohnen
