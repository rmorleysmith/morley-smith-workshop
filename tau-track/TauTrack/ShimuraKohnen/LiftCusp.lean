module

public import TauTrack.ShimuraKohnen.LiftFourier
public import TauTrack.ShimuraKohnen.ShimuraPlus
public import TauTrack.Siegel.LevelOneSeries

/-!
# The `D = −4` theta lift is Shimura's lift at `t = 4` (round 8: CS-4, steps 5 and 6)

`LiftFourier.integral_strip_tT` computed the strip integral of every `(n, j)`-term. Here they are
summed, and the lift `Φ = shkLift H` of a plus-space cusp form `h = Σ c(N) qᴺ` of weight `λ + ½`
(`λ` odd) is identified.

**The character and the twist.** `chiM4_mul`, `chiM4_natCast_pow`, `kronDisc_neg_four`
(`(−4/p) = χ₋₄(p)`), `chiTwistAF` (`d ↦ χ₋₄(d) d^{λ−1}`), `isMultiplicative_chiTwistAF` and
**`twistAF_four`**: `ShimuraPlus.twistAF (λ + 1) 4 = χ₋₄(d) d^{λ−1}` (equal on prime powers).

**The swap and the values (step 5).** **`hasSum_integral_strip_tT`** (`Σ_{n,j} ∫ = ∫ Σ_{n,j}`,
from `tsum_lintegral_tT_ne_top`), `integral_strip_tT_of_nonneg` (the terms `j ≥ 0` vanish:
`c(0) = 0`, and `VIntegral.vKer_pos`), `cexp_pair`, **`im_mul_integral_strip_tT_neg`**
(`j = −J`, from `vKer_neg_half`), and **`hasSum_shkLift`**:
`Φ(z) = C_λ Σ_{n, J ≥ 1} χ₋₄(n) n^{λ−1} c(4J²) e(Jnz)`, `C_λ = −4i(2i)^λ` (`liftC`). The constant
was checked numerically first, without float assertions, by `scripts/numerics/shk_constant.py`.

**The match (step 6).** `liftCoeff` (`A(N) = C_λ · shimuraLift (λ + 1) c 4 N`),
`shimuraLift_four_apply` (`= Σ_{de = N} χ₋₄(d) d^{λ−1} c(4e²)`), **`hasSum_shkLift_pnat`**
(regrouping by `N = nJ` through Mathlib's `sigmaAntidiagonalEquivProd`), `hasSum_int_of_pnat`,
**`shkLift_eq_qser`** (`Φ = Σ A(N) qᴺ`), `qsummable_liftCoeff`, `qser_liftCoeff_S` (the `S`-law
from `LiftIntegral.shkLift_S`), and **`shkCusp`**: `Φ` is a cusp form of weight `2λ` for
`SL(2, ℤ)` (`Siegel.cuspFormOfQSeries`), with `shkCusp_apply`. For a Kohnen eigenform with
eigenvalues `ev`, **`liftCoeff_eq_hecke`** and **`hasSum_shkLift_hecke`**:
`Φ(z) = C_λ c(4) Σ_{N ≥ 1} a(N) e(Nz)`, `a` the coefficients of
`Π_p (1 − ev_p p^{−s} + p^{2λ−1−2s})⁻¹` (`ShimuraPlus.shimura_plusCuspForm` at `t = 4`).

No named inputs. No novelty is claimed.

Classical: Shimura (*Ann. of Math.* 97 (1973)); the theta-lift realisation of Shintani
(*Nagoya Math. J.* 58 (1975)) and Niwa (*Nagoya Math. J.* 56 (1975)); Kohnen's plus space and the
`D`-th Shimura lift (*Math. Ann.* 248 (1980), 271 (1985)); Zagier's kernel computations (LNM 627,
1977) `[memory]`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory ArithmeticFunction
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace TauTrack.RankinSelberg

/-! ## The character `χ₋₄` and the twist at `t = 4` -/

theorem chiM4_mul (a b : ℤ) : chiM4 (a * b) = chiM4 a * chiM4 b := by
  have hab : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Int.mul_emod a b 4
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  unfold chiM4
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp only [hab, ha, hb] <;> norm_num

theorem chiM4_natCast_pow (n e : ℕ) : chiM4 ((n ^ e : ℕ) : ℤ) = chiM4 n ^ e := by
  induction e with
  | zero => simp [chiM4]
  | succ e ih => rw [pow_succ, Nat.cast_mul, chiM4_mul, ih, pow_succ]

/-- `(−4/p) = χ₋₄(p)` at every prime. -/
theorem kronDisc_neg_four {p : ℕ} (hp : p.Prime) : kronDisc (-4) p = chiM4 p := by
  by_cases h2 : p = 2
  · subst h2
    norm_num [kronDisc, chiM4]
  · have hodd := hp.odd_of_ne_two h2
    have hcop : Int.gcd 2 p = 1 := by
      show Int.gcd ((2 : ℕ) : ℤ) p = 1
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
    simp only [kronDisc, h2, ↓reduceIte]
    rw [show (-4 : ℤ) = -1 * 2 ^ 2 by norm_num, jacobiSym.mul_left, jacobiSym.sq_one' hcop,
      mul_one, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four]
    have h1 : p % 2 = 1 := Nat.odd_iff.mp hodd
    unfold chiM4
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
    · have h4' : (p : ℤ) % 4 = 1 := by omega
      simp [h1, h4, h4']
    · have h4' : (p : ℤ) % 4 = 3 := by omega
      simp [h1, h4, h4']

/-- `d ↦ χ₋₄(d) d^{λ−1}`. -/
noncomputable def chiTwistAF (lam : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d ↦ (chiM4 d : ℂ) * (d : ℂ) ^ (lam - 1), by simp [chiM4]⟩

theorem chiTwistAF_apply (lam d : ℕ) :
    chiTwistAF lam d = (chiM4 d : ℂ) * (d : ℂ) ^ (lam - 1) := rfl

theorem isMultiplicative_chiTwistAF (lam : ℕ) : (chiTwistAF lam).IsMultiplicative := by
  refine ⟨by simp [chiTwistAF_apply, chiM4], fun {m n} _ ↦ ?_⟩
  simp only [chiTwistAF_apply, Nat.cast_mul, chiM4_mul, Int.cast_mul, mul_pow]
  ring

/-- **The twist at `t = 4`**: the Euler product `Π_p (1 − (−4/p)p^{λ−1}p^{−s})⁻¹` has coefficients
`χ₋₄(d) d^{λ−1}`. -/
theorem twistAF_four {lam : ℕ} (hlam : 1 ≤ lam) : twistAF ((lam : ℤ) + 1) 4 = chiTwistAF lam := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_twistAF _ _) _
    (isMultiplicative_chiTwistAF lam)]
  intro p e hp
  rw [twistAF_prime_pow _ _ hp, chiTwistAF_apply, rayChar, kronDisc_neg_four hp,
    chiM4_natCast_pow, show (lam : ℤ) + 1 - 2 = ((lam - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  push_cast
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e]

/-! ## The `(n, j)`-sum of strip integrals -/

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

theorem one_le_of_even (hk : Even ((lam : ℤ) + 1)) : 1 ≤ lam := by
  obtain ⟨r, hr⟩ := hk
  omega

/-- **Step (5), the swap `Σ_{n,j} ∫ = ∫ Σ_{n,j}`** on the strip, from the majorant of
`tsum_lintegral_tT_ne_top`. -/
theorem hasSum_integral_strip_tT (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    HasSum (fun p ↦ ∫ τ in strip, tT H z p τ) (∫ τ in strip, unfoldG H z τ) := by
  have hfin := tsum_lintegral_tT_ne_top H hk z
  have hsum : Summable fun p ↦ ∫ τ in strip, tT H z p τ := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun p ↦ ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (integrableOn_tT H hk z p).2.ne
      (eNorm_integral_le_lintegral_eNorm _)
  have hint : ∫ τ in strip, unfoldG H z τ = ∑' p, ∫ τ in strip, tT H z p τ := by
    rw [← integral_tsum (fun p ↦ (measurable_tT H z p).aestronglyMeasurable) hfin]
    exact setIntegral_congr_fun measurableSet_strip fun τ _ ↦ (hasSum_tT H z τ).tsum_eq.symm
  rw [hint]
  exact hsum.hasSum

/-- **The terms `j ≥ 0` vanish**: `c(0) = 0`, and `V_λ(y, w₀, j) = 0` for `j > 0`. -/
theorem integral_strip_tT_of_nonneg (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ)
    (hp : 0 ≤ p.2) : ∫ τ in strip, tT H z p τ = 0 := by
  rw [integral_strip_tT H hk z]
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simp [H.coeff_nonpos 0 le_rfl]
  · obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by have := one_le_of_even hk; omega⟩
    have hn : (0 : ℝ) < ((p.1 : ℕ) : ℤ) := by exact_mod_cast p.1.pos
    rw [vKer_pos z.im_pos (div_pos (mul_pos z.im_pos hn) two_pos) (Int.cast_pos.mpr h) m]
    simp

/-- The constant of the lift: `C_λ = −4i(2i)^λ`. -/
noncomputable def liftC (lam : ℕ) : ℂ := -4 * I * (2 * I) ^ lam

theorem cexp_pair (z : ℍ) (n J : ℕ+) :
    cexp (2 * π * I * (((J : ℕ) * (n : ℕ) : ℕ) : ℂ) * z) =
      cexp (conj (2 * π * I * ((-((J : ℕ) : ℤ) : ℤ) : ℂ) * (z.re * (((n : ℕ) : ℤ) : ℂ)))) *
        ((Real.exp (-(2 * π * ((J : ℕ) : ℝ) * ((n : ℕ) : ℝ) * z.im)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← UpperHalfPlane.re_add_im z]
  simp only [map_mul, map_ofNat, conj_I, conj_ofReal, map_intCast]
  push_cast
  linear_combination (2 * π * ((J : ℕ) : ℂ) * ((n : ℕ) : ℂ) * (z.im : ℂ)) * I_sq

/-- **The terms `j = −J < 0`**:
`y ∫_{strip} F_z(·; n, −J) dμ = C_λ χ₋₄(n) n^{λ−1} c(4J²) e(Jnz)`. -/
theorem im_mul_integral_strip_tT_neg (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (n J : ℕ+) :
    (z.im : ℂ) * ∫ τ in strip, tT H z (n, -((J : ℕ) : ℤ)) τ =
      liftC lam * chiM4 ((n : ℕ) : ℤ) * ((n : ℕ) : ℂ) ^ (lam - 1) *
        H.coeff (4 * ((J : ℕ) : ℤ) ^ 2) *
          cexp (2 * π * I * (((J : ℕ) * (n : ℕ) : ℕ) : ℂ) * z) := by
  obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by have := one_le_of_even hk; omega⟩
  rw [integral_strip_tT H hk z, cexp_pair]
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hJ : (0 : ℝ) < ((J : ℕ) : ℝ) := by exact_mod_cast J.pos
  have hv := vKer_neg_half z.im_pos hn hJ m
  have e1 : (((-((J : ℕ) : ℤ) : ℤ)) : ℝ) = -((J : ℕ) : ℝ) := by push_cast; ring
  have e2 : ((((n : ℕ) : ℤ)) : ℝ) = ((n : ℕ) : ℝ) := by push_cast; ring
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  simp only [e1, e2, hv, neg_sq]
  simp only [map_mul, map_pow, map_neg, map_ofNat, conj_I, conj_ofReal, map_intCast, map_div₀,
    Nat.add_sub_cancel, liftC, ← Complex.exp_conj, Complex.ofReal_natCast, map_natCast]
  field_simp
  ring

/-- `(n, J) ↦ (n, −J)`. -/
def negPair (p : ℕ+ × ℕ+) : ℕ+ × ℤ := (p.1, -((p.2 : ℕ) : ℤ))

theorem negPair_injective : Function.Injective negPair := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [negPair, Prod.mk.injEq, neg_inj, Nat.cast_inj, PNat.coe_inj] at h
  rw [h.1, h.2]

/-- **The Fourier expansion of the lift, as a double series**:
`Φ(z) = C_λ Σ_{n, J ≥ 1} χ₋₄(n) n^{λ−1} c(4J²) e(Jnz)`, `C_λ = −4i(2i)^λ`. -/
theorem hasSum_shkLift (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    HasSum (fun p : ℕ+ × ℕ+ ↦ liftC lam * chiM4 ((p.1 : ℕ) : ℤ) * ((p.1 : ℕ) : ℂ) ^ (lam - 1) *
      H.coeff (4 * ((p.2 : ℕ) : ℤ) ^ 2) *
        cexp (2 * π * I * (((p.2 : ℕ) * (p.1 : ℕ) : ℕ) : ℂ) * z)) (shkLift H z) := by
  have h := (hasSum_integral_strip_tT H hk z).mul_left (z.im : ℂ)
  rw [← shkLift_eq_strip' H hk z] at h
  have hf : ∀ p ∉ Set.range negPair, (z.im : ℂ) * ∫ τ in strip, tT H z p τ = 0 := by
    intro p hp
    have h0 : 0 ≤ p.2 := by
      by_contra hneg
      rw [not_le] at hneg
      refine hp ⟨(p.1, ⟨(-p.2).toNat, by omega⟩), Prod.ext rfl ?_⟩
      simp only [negPair, PNat.mk_coe]
      omega
    rw [integral_strip_tT_of_nonneg H hk z p h0, mul_zero]
  have h' := (negPair_injective.hasSum_iff hf).mpr h
  have hfun : (fun p : ℕ+ × ℕ+ ↦ liftC lam * chiM4 ((p.1 : ℕ) : ℤ) *
      ((p.1 : ℕ) : ℂ) ^ (lam - 1) * H.coeff (4 * ((p.2 : ℕ) : ℤ) ^ 2) *
        cexp (2 * π * I * (((p.2 : ℕ) * (p.1 : ℕ) : ℕ) : ℂ) * z)) =
      (fun p ↦ (z.im : ℂ) * ∫ τ in strip, tT H z p τ) ∘ negPair := by
    funext p
    exact (im_mul_integral_strip_tT_neg H hk z p.1 p.2).symm
  rw [hfun]
  exact h'

/-! ## Step (6): the match with Shimura's lift at `t = 4` -/

/-- **The coefficients of the lift**: `A(N) = C_λ · (Shimura's lift of `c` at `t = 4`)(N)`. -/
noncomputable def liftCoeff (N : ℤ) : ℂ :=
  if 0 < N then liftC lam * shimuraLift ((lam : ℤ) + 1) H.coeff 4 N.toNat else 0

theorem liftCoeff_nonpos : ∀ N ≤ 0, liftCoeff H N = 0 := fun N hN ↦ by
  simp [liftCoeff, not_lt.mpr hN]

/-- `(Shimura's lift at `t = 4`)(N) = Σ_{de = N} χ₋₄(d) d^{λ−1} c(4e²)`. -/
theorem shimuraLift_four_apply (hk : Even ((lam : ℤ) + 1)) {N : ℕ} (hN : N ≠ 0) :
    shimuraLift ((lam : ℤ) + 1) H.coeff 4 N = ∑ x ∈ N.divisorsAntidiagonal,
      (chiM4 x.1 : ℂ) * (x.1 : ℂ) ^ (lam - 1) * H.coeff (4 * (x.2 : ℤ) ^ 2) := by
  rw [shimuraLift_apply _ _ _ hN, twistAF_four (one_le_of_even hk),
    Nat.sum_divisorsAntidiagonal
      (fun a b ↦ (chiM4 a : ℂ) * (a : ℂ) ^ (lam - 1) * H.coeff (4 * (b : ℤ) ^ 2))]
  rfl

/-- **Regrouping by `N = nJ`**: `Φ(z) = Σ_{N ≥ 1} A(N) e(Nz)`. -/
theorem hasSum_shkLift_pnat (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    HasSum (fun N : ℕ+ ↦ liftCoeff H ((N : ℕ) : ℤ) * cexp (2 * π * I * ((((N : ℕ) : ℤ) : ℂ) * z)))
      (shkLift H z) := by
  have h := ((Equiv.hasSum_iff sigmaAntidiagonalEquivProd).mpr (hasSum_shkLift H hk z)).sigma
    (fun N ↦ hasSum_fintype _)
  convert h using 1
  funext N
  have hN : 0 < ((N : ℕ) : ℤ) := by exact_mod_cast N.pos
  simp only [liftCoeff, hN, ↓reduceIte]
  rw [Int.toNat_natCast, shimuraLift_four_apply H hk N.ne_zero,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := (Nat.mem_divisorsAntidiagonal.mp c.2).1
  simp only [Function.comp, sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk,
    divisorsAntidiagonalFactors, PNat.mk_coe]
  rw [mul_comm c.1.2 c.1.1, hc]
  push_cast
  ring_nf

/-- From `ℕ+` to `ℤ`, for coefficients vanishing at `N ≤ 0`. -/
theorem hasSum_int_of_pnat {b : ℤ → ℂ} (hb0 : ∀ N ≤ 0, b N = 0) {a : ℂ} (τ : ℂ)
    (h : HasSum (fun N : ℕ+ ↦ b ((N : ℕ) : ℤ) * cexp (2 * π * I * ((((N : ℕ) : ℤ) : ℂ) * τ))) a) :
    HasSum (fun N : ℤ ↦ b N * cexp (2 * π * I * (N * τ))) a := by
  have hinj : Function.Injective (fun N : ℕ+ ↦ ((N : ℕ) : ℤ)) := fun a b h ↦ by
    simpa using h
  refine (hinj.hasSum_iff fun N hN ↦ ?_).mp h
  have h0 : N ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    exact hN ⟨⟨N.toNat, by omega⟩, by simp only [PNat.mk_coe]; omega⟩
  simp [hb0 N h0]

theorem shkLift_eq_qser (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    shkLift H z = qser (liftCoeff H) z := by
  rw [qser]
  exact ((hasSum_int_of_pnat (liftCoeff_nonpos H) z (hasSum_shkLift_pnat H hk z)).tsum_eq).symm

theorem qsummable_liftCoeff (hk : Even ((lam : ℤ) + 1)) : QSummable (liftCoeff H) := by
  intro y hy
  have h := hasSum_int_of_pnat (liftCoeff_nonpos H) _ (hasSum_shkLift_pnat H hk (pt 0 hy))
  refine (summable_norm_iff.mpr h.summable).congr fun N ↦ ?_
  rw [norm_mul, norm_cexp_qn, UpperHalfPlane.coe_im, im_pt]

theorem qser_liftCoeff_S (hk : Even ((lam : ℤ) + 1)) (τ : ℂ) (hτ : 0 < τ.im) :
    qser (liftCoeff H) (-1 / τ) = τ ^ ((2 * lam : ℕ) : ℤ) * qser (liftCoeff H) τ := by
  have h1 := shkLift_S H (UpperHalfPlane.mk τ hτ)
  rw [shkLift_eq_qser H hk, shkLift_eq_qser H hk, UpperHalfPlane.modular_S_smul] at h1
  rw [zpow_natCast, show -1 / τ = (-τ)⁻¹ by rw [inv_neg, neg_div, one_div], h1]

/-- **Holomorphy and cuspidality**: the lift is a cusp form of weight `2λ` for `SL(2, ℤ)`. -/
noncomputable def shkCusp (hk : Even ((lam : ℤ) + 1)) : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) :=
  cuspFormOfQSeries _ (liftCoeff H) (qsummable_liftCoeff H hk) (liftCoeff_nonpos H)
    (qser_liftCoeff_S H hk)

theorem shkCusp_apply (hk : Even ((lam : ℤ) + 1)) (z : ℍ) : shkCusp H hk z = shkLift H z :=
  (shkLift_eq_qser H hk z).symm

/-- **The match with the Hecke series**: if `c` is a Kohnen eigenform with eigenvalues `ev`, then
`A(N) = C_λ c(4) a_λ(N)`, `a_λ` the coefficients of `Π_p (1 − ev_p p^{−s} + p^{2λ−1−2s})⁻¹`
(`shimura_plusCuspForm` at `t = 4`). -/
theorem liftCoeff_eq_hecke {ev : ℕ → ℂ}
    (hev : ∀ p : ℕ, p.Prime → kohnenT ((lam : ℤ) + 1) p H.coeff = ev p • H.coeff) {N : ℕ}
    (hN : 0 < N) :
    liftCoeff H N = liftC lam * H.coeff 4 * heckeAF ((lam : ℤ) + 1) ev N := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  simp only [liftCoeff, hN', ↓reduceIte]
  rw [Int.toNat_natCast, shimura_plusCuspForm plusFundamental_four H hev, mul_assoc]

/-- **The lift of a Kohnen eigenform**: `Φ(z) = C_λ c(4) Σ_{N ≥ 1} a_λ(N) e(Nz)`. -/
theorem hasSum_shkLift_hecke (hk : Even ((lam : ℤ) + 1)) {ev : ℕ → ℂ}
    (hev : ∀ p : ℕ, p.Prime → kohnenT ((lam : ℤ) + 1) p H.coeff = ev p • H.coeff) (z : ℍ) :
    HasSum (fun N : ℕ+ ↦ liftC lam * H.coeff 4 * heckeAF ((lam : ℤ) + 1) ev N *
      cexp (2 * π * I * ((((N : ℕ) : ℤ) : ℂ) * z))) (shkLift H z) := by
  convert hasSum_shkLift_pnat H hk z using 1
  funext N
  rw [liftCoeff_eq_hecke H hev N.pos]

end TauTrack.ShimuraKohnen
