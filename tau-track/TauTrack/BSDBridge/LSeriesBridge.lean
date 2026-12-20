module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
public import TauTrack.BSDBridge.Statements
public import TauTrack.S56.EulerCoeffCurve

/-!
# L-series, half-plane of convergence, and meromorphic order bridge

This module connects Mathlib/Tau Ceti's analytic continuations of elliptic curve L-series
(`LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U`, `analyticOrderAt`, and
`iteratedDeriv (analyticOrderNatAt F 1) F 1 / (analyticOrderNatAt F 1).factorial`) to the
meromorphic continuation vocabulary of `google-deepmind/formal-conjectures`
(`HasMeromorphicContinuation`, `HasAnalyticContinuation`, `meromorphicOrderAt`,
`meromorphicTrailingCoeffAt`, and `WeakBSD`).

## Main results

* `TauTrack.BSDBridge.abs_LFunction_le_card_divisors_mul_sqrt`: for every Weierstrass curve
  `E / ℚ` and every `n ≥ 1`, `|E.LFunction n| ≤ d(n) · √n`, from the Hasse bound
  (`WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card`) and multiplicativity.
* `TauTrack.BSDBridge.lseriesSummable_LFunction`: `LSeriesSummable ((↑) ∘ E.LFunction) s` for
  every `s : ℂ` with `3 / 2 < s.re` (comparing with `ζ * ζ` at `s - 1/2`).
* `TauTrack.BSDBridge.abscissaOfAbsConv_LFunction_le`:
  `LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) ≤ 3 / 2`.
* `TauTrack.BSDBridge.hasAnalyticContinuation_of_isContinuationOn_univ` and
  `TauTrack.BSDBridge.hasMeromorphicContinuation_of_isContinuationOn_univ`: an entire
  `LSeries.IsContinuationOn` gives `FormalConjectures.HasAnalyticContinuation` and
  `FormalConjectures.HasMeromorphicContinuation`.
* `TauTrack.BSDBridge.meromorphicOrderAt_eq_natCast_of_analyticAt` and
  `TauTrack.BSDBridge.meromorphicTrailingCoeffAt_eq_iteratedDeriv_div_factorial`: identification
  of `meromorphicOrderAt` and `meromorphicTrailingCoeffAt` with `analyticOrderAt` and the leading
  Taylor coefficient for an analytic function of finite order.
* `TauTrack.BSDBridge.weakBSD_of_analyticOrderAt_eq_finrank` and
  `TauTrack.BSDBridge.weakBSD_of_birchSwinnertonDyer`: Tau Ceti's rank clause plus an entire
  continuation implies `FormalConjectures.WeakBSD`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Polynomial ArithmeticFunction IsDedekindDomain
open Rat.HeightOneSpectrum
open scoped NumberField LSeries.notation ArithmeticFunction.zeta

namespace TauTrack.BSDBridge

open FormalConjectures

/-! ### 1. Hasse bound on coefficients of `E.LFunction` and abscissa `≤ 3 / 2` -/

/-- For integers `a, q` with `0 ≤ q` and `a² ≤ 4 q`, the `e`-th coefficient of
`1 / (1 - a T + q T²)` satisfies `|c_e| ≤ (e + 1) · (√q)^e`. -/
theorem abs_coeff_invOfUnit_quadratic_le {a q : ℤ} (hq : 0 ≤ q) (hdisc : a ^ 2 ≤ 4 * q) (e : ℕ) :
    |((PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff e : ℝ)|
      ≤ ((e + 1 : ℕ) : ℝ) * (√(q : ℝ)) ^ e := by
  set c : ℕ → ℤ := fun n ↦
    (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff n
  obtain ⟨hc0, hc1, hcrec⟩ := WeierstrassCurve.coeff_invOfUnit_quadratic a q
  have hdiscR : (0 : ℝ) ≤ 4 * (q : ℝ) - (a : ℝ) ^ 2 := by
    have : ((a ^ 2 : ℤ) : ℝ) ≤ ((4 * q : ℤ) : ℝ) := by exact_mod_cast hdisc
    push_cast at this
    linarith
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set d : ℝ := √(4 * (q : ℝ) - (a : ℝ) ^ 2)
  have hd_sq : d ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hdiscR
  set α : ℂ := ((a : ℝ) + I * d) / 2
  set β : ℂ := ((a : ℝ) - I * d) / 2
  have hsum : α + β = (a : ℂ) := by
    simp only [α, β, Complex.ofReal_intCast]
    ring
  have hprod : α * β = (q : ℂ) := by
    have hdC : (d : ℂ) ^ 2 = 4 * (q : ℂ) - (a : ℂ) ^ 2 := by
      exact_mod_cast hd_sq
    simp only [α, β, Complex.ofReal_intCast]
    ring_nf
    rw [I_sq]
    linear_combination hdC / 4
  have hnorm_α : ‖α‖ = √(q : ℝ) := by
    have hre : α.re = (a : ℝ) / 2 := by simp [α]
    have him : α.im = d / 2 := by simp [α]
    have hsq : ‖α‖ ^ 2 = (q : ℝ) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      nlinarith [hd_sq]
    rw [← Real.sqrt_sq (norm_nonneg α), hsq]
  have hnorm_β : ‖β‖ = √(q : ℝ) := by
    have hre : β.re = (a : ℝ) / 2 := by simp [β]
    have him : β.im = -(d / 2) := by simp [β]; ring
    have hsq : ‖β‖ ^ 2 = (q : ℝ) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      nlinarith [hd_sq]
    rw [← Real.sqrt_sq (norm_nonneg β), hsq]
  have hformula : ∀ n : ℕ, (c n : ℂ) = ∑ i ∈ Finset.range (n + 1), α ^ i * β ^ (n - i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        rw [show c 0 = 1 from hc0]
        simp
      | 1 =>
        rw [show c 1 = a from hc1, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero]
        simpa [add_comm] using hsum.symm
      | m + 2 =>
        have hm1 := ih (m + 1) (by omega)
        have hm0 := ih m (by omega)
        have hstep : (c (m + 2) : ℂ) = (a : ℂ) * (c (m + 1) : ℂ) - (q : ℂ) * (c m : ℂ) := by
          exact_mod_cast hcrec m
        rw [hstep, hm1, hm0, ← hsum, ← hprod]
        have h1 : α * ∑ i ∈ Finset.range (m + 2), α ^ i * β ^ (m + 1 - i) =
            ∑ i ∈ Finset.range (m + 2), α ^ (i + 1) * β ^ (m + 1 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ']; ring
        have h2 : β * ∑ i ∈ Finset.range (m + 2), α ^ i * β ^ (m + 1 - i) =
            ∑ i ∈ Finset.range (m + 2), α ^ i * β ^ (m + 2 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : m + 2 - i = (m + 1 - i) + 1 := by omega
          rw [hsub, pow_succ']; ring
        have h3 : α * β * ∑ i ∈ Finset.range (m + 1), α ^ i * β ^ (m - i) =
            ∑ i ∈ Finset.range (m + 1), α ^ (i + 1) * β ^ (m + 1 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : m + 1 - i = (m - i) + 1 := by omega
          rw [hsub, pow_succ', pow_succ']; ring
        rw [add_mul, h1, h2, h3]
        have hsplit : ∑ i ∈ Finset.range (m + 2), α ^ (i + 1) * β ^ (m + 1 - i) =
            (∑ i ∈ Finset.range (m + 1), α ^ (i + 1) * β ^ (m + 1 - i)) + α ^ (m + 2) := by
          rw [Finset.sum_range_succ]
          simp
        rw [hsplit]
        have hrhs : ∑ i ∈ Finset.range (m + 3), α ^ i * β ^ (m + 2 - i) =
            (∑ i ∈ Finset.range (m + 2), α ^ i * β ^ (m + 2 - i)) + α ^ (m + 2) := by
          rw [Finset.sum_range_succ]
          simp
        rw [hrhs]
        ring
  have hnorm_eq : |(c e : ℝ)| = ‖(c e : ℂ)‖ := by
    rw [Complex.norm_intCast]
  rw [hnorm_eq, hformula e]
  calc ‖∑ i ∈ Finset.range (e + 1), α ^ i * β ^ (e - i)‖
      ≤ ∑ i ∈ Finset.range (e + 1), ‖α ^ i * β ^ (e - i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (e + 1), (√(q : ℝ)) ^ e := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_pow, norm_pow, hnorm_α, hnorm_β, ← pow_add, Nat.add_sub_of_le hi']
    _ = ((e + 1 : ℕ) : ℝ) * (√(q : ℝ)) ^ e := by
        simp [Finset.sum_const, Finset.card_range]

private theorem coeff_invOfUnit_one_sub_X (e : ℕ) :
    (PowerSeries.invOfUnit ((1 - X : ℤ[X]) : PowerSeries ℤ) 1).coeff e = 1 := by
  have h := WeierstrassCurve.coeff_invOfUnit_quadratic 1 0
  have heq : (1 - C (1 : ℤ) * X + C (0 : ℤ) * X ^ 2 : ℤ[X]) = 1 - X := by simp
  rw [heq] at h
  obtain ⟨h0, h1, hrec⟩ := h
  induction e using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | m + 2 =>
      rw [hrec m, ih (m + 1) (by omega)]
      ring

private theorem coeff_invOfUnit_one_add_X (e : ℕ) :
    (PowerSeries.invOfUnit ((1 + X : ℤ[X]) : PowerSeries ℤ) 1).coeff e = (-1) ^ e := by
  have h := WeierstrassCurve.coeff_invOfUnit_quadratic (-1) 0
  have heq : (1 - C (-1 : ℤ) * X + C (0 : ℤ) * X ^ 2 : ℤ[X]) = 1 + X := by
    simp [sub_neg_eq_add]
  rw [heq] at h
  obtain ⟨h0, h1, hrec⟩ := h
  induction e using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa only [pow_zero] using h0
    | 1 => simpa only [pow_one] using h1
    | m + 2 =>
      rw [hrec m, ih (m + 1) (by omega), pow_succ']
      ring

/-- Over any DVR `R` with finite residue field of cardinality `q`, the `e`-th coefficient of the
local power series `W.localPowerSeries R` satisfies `|c_e| ≤ (e + 1) · (√q)^e`. -/
private theorem abs_coeff_localPowerSeries_le (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (e : ℕ) :
    |((W.localPowerSeries R).coeff e : ℝ)| ≤
      ((e + 1 : ℕ) : ℝ) * (√(Nat.card (IsLocalRing.ResidueField R) : ℝ)) ^ e := by
  set q := Nat.card (IsLocalRing.ResidueField R)
  have hq_pos : 1 ≤ q := Nat.card_pos
  have h1le : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) * (√(q : ℝ)) ^ e := by
    have hsqrt : (1 : ℝ) ≤ √(q : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hq_pos)
    have hpow : (1 : ℝ) ≤ (√(q : ℝ)) ^ e := one_le_pow₀ hsqrt
    have he1 : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos e
    nlinarith
  unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  split_ifs with hgood hsplit hmul
  · set V := (W.minimal R).reduction R
    have : (W.minimal R).IsMinimal R := hgood.toIsMinimal
    have : V.IsElliptic := (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    have htr : ((q : ℤ) + 1 - (Nat.card V.toAffine.Point : ℤ)) = V.frobeniusTrace := by
      rw [WeierstrassCurve.frobeniusTrace_eq_card_point]
    have hhasse : V.frobeniusTrace ^ 2 ≤ 4 * (q : ℤ) :=
      @WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card _ _ _ V
    simpa only [← htr, Int.cast_natCast, q] using
      abs_coeff_invOfUnit_quadratic_le (Int.natCast_nonneg q) hhasse e
  · rw [coeff_invOfUnit_one_sub_X]
    simpa using h1le
  · rw [coeff_invOfUnit_one_add_X]
    have hpow : |(((-1 : ℤ) ^ e : ℤ) : ℝ)| = 1 := by
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hpow]
    exact h1le
  · have hinv1 : PowerSeries.invOfUnit (((1 : ℤ[X]) : PowerSeries ℤ)) 1 = 1 := by
      have hm := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
      simpa only [Polynomial.coe_one, one_mul] using hm
    rw [hinv1]
    rcases e with _ | e
    · simp
    · simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, Int.cast_zero, abs_zero]
      positivity

/-- At every prime power `p^e`, the coefficient `E.LFunction (p^e)` of any Weierstrass curve over
`ℚ` satisfies `|E.LFunction (p^e)| ≤ (e + 1) · (√p)^e`. -/
theorem abs_LFunction_prime_pow_le (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    |(E.LFunction (p ^ e) : ℝ)| ≤ ((e + 1 : ℕ) : ℝ) * (√(p : ℝ)) ^ e := by
  let v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p, hp⟩
  have hv : (primesEquiv v : ℕ) = p := congrArg Subtype.val (primesEquiv.apply_symm_apply ⟨p, hp⟩)
  have hL := WeierstrassCurve.LFunction_apply_prime_pow E v e
  rw [hv] at hL
  rw [hL]
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    WeierstrassCurve.finite_residueField_rat v
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    simpa [hv] using WeierstrassCurve.natCard_residueField_rat v
  simpa only [hcard] using
    abs_coeff_localPowerSeries_le (v.adicCompletionIntegers ℚ) _ e

/-- **Hasse-type global bound**: for every Weierstrass curve `E / ℚ` and every `n : ℕ`,
`|E.LFunction n| ≤ d(n) · √n`. -/
theorem abs_LFunction_le_card_divisors_mul_sqrt (E : WeierstrassCurve ℚ) (n : ℕ) :
    |(E.LFunction n : ℝ)| ≤ ((Nat.divisors n).card : ℝ) * √(n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmult := E.isMultiplicative_LFunction
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization E.LFunction hmult hn,
    Finsupp.prod, Nat.support_factorization]
  push_cast
  rw [Finset.abs_prod]
  have hprod_le :
      ∏ p ∈ n.primeFactors, |(E.LFunction (p ^ n.factorization p) : ℝ)| ≤
        ∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ) * (√(p : ℝ)) ^ n.factorization p) := by
    gcongr with p hp
    exact abs_LFunction_prime_pow_le E (Nat.prime_of_mem_primeFactors hp) (n.factorization p)
  refine hprod_le.trans_eq ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Nat.card_divisors hn]
    push_cast
    rfl
  · have hsqrt : ∀ p ∈ n.primeFactors,
        (√(p : ℝ)) ^ n.factorization p = √(((p ^ n.factorization p : ℕ) : ℝ)) := by
      intro p _
      induction n.factorization p with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih]
    rw [Finset.prod_congr rfl hsqrt, ← Real.sqrt_prod _ (fun p _ ↦ Nat.cast_nonneg _)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

/-- The Dirichlet series of any Weierstrass curve over `ℚ` is absolutely summable on
`Re s > 3 / 2`. -/
theorem lseriesSummable_LFunction (E : WeierstrassCurve ℚ) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable ((↑) ∘ E.LFunction) s := by
  have hs' : 1 < (s - (1 / 2 : ℂ)).re := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]
    linarith
  have hzeta : LSeriesSummable (↗(ζ : ArithmeticFunction ℂ)) (s - (1 / 2 : ℂ)) := by
    have hz : LSeriesSummable (ζ ·) (s - (1 / 2 : ℂ)) := LSeriesSummable_zeta_iff.mpr hs'
    simpa [ArithmeticFunction.natCoe_apply] using hz
  have hdiv : LSeriesSummable (↗((ζ * ζ : ArithmeticFunction ℂ))) (s - (1 / 2 : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_mul hzeta hzeta
  refine Summable.of_norm_bounded (g := fun n ↦
      ‖LSeries.term (↗((ζ * ζ : ArithmeticFunction ℂ))) (s - (1 / 2 : ℂ)) n‖) hdiv.norm fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hre_sub : (s - (1 / 2 : ℂ)).re = s.re - 1 / 2 := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]
    ring
  have hdiv_n : ((ζ * ζ : ArithmeticFunction ℂ) n) = ((Nat.divisors n).card : ℂ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b ↦
      (ζ : ArithmeticFunction ℂ) a * (ζ : ArithmeticFunction ℂ) b)]
    have hsum : ∑ d ∈ n.divisors, (ζ : ArithmeticFunction ℂ) (n / d) * (ζ : ArithmeticFunction ℂ) d =
        ∑ _d ∈ n.divisors, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        (Nat.dvd_of_mem_divisors hd)⟩
      simp [ArithmeticFunction.zeta_apply, hd0, hnd0]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnorm_lhs : ‖LSeries.term ((↑) ∘ E.LFunction) s n‖ =
      |(E.LFunction n : ℝ)| / (n : ℝ) ^ s.re := by
    rw [LSeries.term_of_ne_zero hn, norm_div, Function.comp_apply, Complex.norm_intCast,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  have hnorm_rhs : ‖LSeries.term (↗(ζ * ζ : ArithmeticFunction ℂ)) (s - (1 / 2 : ℂ)) n‖ =
      ((Nat.divisors n).card : ℝ) / (n : ℝ) ^ (s.re - 1 / 2) := by
    rw [LSeries.term_of_ne_zero hn, norm_div, hdiv_n, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre_sub]
  rw [hnorm_lhs, hnorm_rhs]
  have hrpow : (n : ℝ) ^ s.re = √(n : ℝ) * (n : ℝ) ^ (s.re - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
    congr 1
    ring
  rw [hrpow, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hpos.le _)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
  exact abs_LFunction_le_card_divisors_mul_sqrt E n

/-- **Abscissa of absolute convergence**: for every Weierstrass curve `E / ℚ`,
`LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) ≤ 3 / 2`. -/
theorem abscissaOfAbsConv_LFunction_le (E : WeierstrassCurve ℚ) :
    LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) ≤ ((3 / 2 : ℝ) : EReal) := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun x hx ↦ ?_
  exact lseriesSummable_LFunction E (by simpa using hx)

/-! ### 2. Analytic / meromorphic continuation and order / trailing coefficient bridge -/

/-- Any entire `LSeries.IsContinuationOn` of `E.LFunction` is a `FormalConjectures.HasAnalyticContinuation`
of `E`. -/
theorem hasAnalyticContinuation_of_isContinuationOn_univ {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) :
    HasAnalyticContinuation E F := by
  refine ⟨fun z ↦ hF.analyticOnNhd z (Set.mem_univ z), fun s hs ↦ ?_⟩
  have hab : LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) < (s.re : EReal) :=
    (abscissaOfAbsConv_LFunction_le E).trans_lt (by exact_mod_cast hs)
  exact hF.eq_LSeries (Set.mem_univ s) hab

/-- Any entire `LSeries.IsContinuationOn` of `E.LFunction` is a
`FormalConjectures.HasMeromorphicContinuation` of `E`. -/
theorem hasMeromorphicContinuation_of_isContinuationOn_univ {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) :
    HasMeromorphicContinuation E F :=
  (hasAnalyticContinuation_of_isContinuationOn_univ hF).hasMeromorphicContinuation

/-- For a function analytic at `z` with `analyticOrderAt F z = n`, its meromorphic order at `z`
is `(n : ℤ)`. -/
theorem meromorphicOrderAt_eq_natCast_of_analyticAt {F : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F z) (hord : analyticOrderAt F z = (n : ℕ∞)) :
    meromorphicOrderAt F z = (n : ℤ) := by
  rw [hF.meromorphicOrderAt_eq, hord]
  rfl

/-- Iterated derivative of `(w - z) ^ n` at `z`: vanishes for `k < n` and equals `n!` at `k = n`. -/
private theorem iteratedDeriv_sub_pow_self (z : ℂ) (n : ℕ) :
    (∀ k < n, iteratedDeriv k (fun w : ℂ ↦ (w - z) ^ n) z = 0) ∧
      iteratedDeriv n (fun w : ℂ ↦ (w - z) ^ n) z = (n.factorial : ℂ) := by
  have hcomp (k : ℕ) :
      iteratedDeriv k (fun w : ℂ ↦ (w - z) ^ n) z =
        iteratedDeriv k (fun w : ℂ ↦ w ^ n) 0 := by
    have h1 := iteratedDeriv_comp_sub_const k (fun w : ℂ ↦ w ^ n) z
    simpa [sub_self] using congrFun h1 z
  constructor
  · intro k hk
    rw [hcomp k, iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (fun h ↦ (hk.ne h).elim)]
    simp
  · rw [hcomp n, iteratedDeriv_fun_pow_zero, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- **Trailing coefficient equals leading Taylor coefficient** for an analytic function of finite
order: `meromorphicTrailingCoeffAt F z = iteratedDeriv n F z / n!` where `n = analyticOrderNatAt F z`. -/
theorem meromorphicTrailingCoeffAt_eq_iteratedDeriv_div_factorial {F : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hfin : analyticOrderAt F z ≠ ⊤) :
    meromorphicTrailingCoeffAt F z =
      iteratedDeriv (analyticOrderNatAt F z) F z / ((analyticOrderNatAt F z).factorial : ℂ) := by
  set n := analyticOrderNatAt F z
  have hord : analyticOrderAt F z = (n : ℕ∞) := (ENat.natCast_toNat hfin).symm
  obtain ⟨g, hg, hgne, hfg⟩ := hF.analyticOrderAt_eq_natCast.mp hord
  have hfg' : F =ᶠ[𝓝[≠] z] fun w ↦ (w - z) ^ (n : ℤ) • g w := by
    filter_upwards [nhdsWithin_le_nhds hfg] with w hw
    simpa [zpow_natCast] using hw
  have htrail : meromorphicTrailingCoeffAt F z = g z :=
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hgne hfg'
  have hmul : F =ᶠ[𝓝 z] fun w ↦ (w - z) ^ n * g w := by
    filter_upwards [hfg] with w hw
    simpa [smul_eq_mul] using hw
  have hderiv_eq : iteratedDeriv n F z = iteratedDeriv n (fun w ↦ (w - z) ^ n * g w) z :=
    hmul.iteratedDeriv_eq n
  have hsmooth_p : ContDiffAt ℂ n (fun w : ℂ ↦ (w - z) ^ n) z :=
    ((contDiffAt_id.sub contDiffAt_const).pow n)
  have hsmooth_g : ContDiffAt ℂ n g z := hg.contDiffAt.of_le le_top
  rw [hderiv_eq, iteratedDeriv_fun_mul hsmooth_p hsmooth_g]
  obtain ⟨hzero, hfac⟩ := iteratedDeriv_sub_pow_self z n
  have hsum : ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℂ) * iteratedDeriv i (fun w : ℂ ↦ (w - z) ^ n) z *
        iteratedDeriv (n - i) g z = (n.factorial : ℂ) * g z := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ ?_), zero_add]
    · simp [hfac]
    · rw [hzero i (Finset.mem_range.mp hi), mul_zero, zero_mul]
  rw [hsum, htrail]
  have hfac_ne : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac_ne]

/-! ### 3. General `WeakBSD` bridge -/

/-- **General weak BSD bridge**: for any elliptic curve `E / ℚ` admitting an entire continuation of
its L-series, Tau Ceti's rank clause implies `FormalConjectures.WeakBSD E.toAffine`. -/
theorem weakBSD_of_analyticOrderAt_eq_finrank (E : WeierstrassCurve ℚ)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ)
    (hrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point) :
    WeakBSD E.toAffine := by
  obtain ⟨F, hF⟩ := hcont
  refine ⟨F, hasMeromorphicContinuation_of_isContinuationOn_univ hF, ?_⟩
  exact meromorphicOrderAt_eq_natCast_of_analyticAt
    (hF.analyticOnNhd 1 (Set.mem_univ 1)) (hrank hF (Set.mem_univ 1))

/-- **Weak BSD from `WeierstrassCurve.BirchSwinnertonDyer`**: Tau Ceti's `BirchSwinnertonDyer`
together with an entire continuation implies `FormalConjectures.WeakBSD`. -/
theorem weakBSD_of_birchSwinnertonDyer (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hBSD : E.BirchSwinnertonDyer)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) :
    WeakBSD E.toAffine :=
  weakBSD_of_analyticOrderAt_eq_finrank E hcont hBSD.analyticOrderAt_eq_finrank

end TauTrack.BSDBridge
