import TauTrack.S73.LevelTwoNewform
import TauTrack.S75.WittVonMangoldt
import TauTrack.Braiding.LevelTwoJoint

/-!
# S75 R2: the von Mangoldt function of `f₂`

`f₂ = η⁸(z)η⁸(2z)Θ_{D₄}` is the level-`2` newform of weight `10` (S73, `LevelTwoNewform.lean`).
Its coefficients `a(n)` are the Euler product `aLift` with local factors `(1 − a_p X + c_p X²)⁻¹`,
`c_2 = 0` and `c_p = p⁹` at odd `p` (S73 §11–§13, S76 `Braiding/LevelTwoJoint.lean`).

* `vm`: **`Λ_{f₂} = g ⋆ D_log a`**, where `g` is the fermionic inverse of `a` (Bell series
  `1 − a_p X + c_p X²`, `CauchyDirichlet.exists_inverse_of_bell_mul_heckePoly`). Then
  `a ⋆ Λ_{f₂} = D_log a` (`aR_mul_vm`), so `−L′/L(f₂, s) = Σ Λ_{f₂}(n) n^{−s}` (`LSeries_vm`).
* `vm_apply_prime`, `vm_apply_prime_pow_add_two`: **`Λ_{f₂}(p) = a_p log p` and
  `Λ_{f₂}(p^{e+2}) = log p · (a(p^{e+2}) − c_p a(p^e))`**, which is `log p · (α_p^k + β_p^k)` for
  the roots of `X² − a_p X + c_p` (Newton's identity through `θ = X d/dX`); and
  `vm_apply_of_not_isPrimePow`: **`Λ_{f₂}` lives on prime powers**. Both come from S75's
  `mul_valDerivation_eq_ofPowerSeries` (the log derivative at `p` is local).
* `abs_vm_le`: `|Λ_{f₂}(n)| ≤ log n · (S ⋆ |a|)(n)`, with `S(d²) = d⁹`; so `Σ Λ_{f₂}(n) n^{−s}`
  converges absolutely on `Re s > 11/2` (`LSeriesSummable_vm`), the half-plane of the
  mean-square bound for `a(n)` (Tau Ceti's `CuspForm.LSeriesSummable_qExpansion_coeff`).

Classical: Hecke's Euler product and the logarithmic derivative of an `L`-function of degree two;
no bound towards Ramanujan–Petersson is used. No novelty is claimed.
-/

open PowerSeries ArithmeticFunction TauTrack TauTrack.CauchyDirichlet LSeries
open scoped LSeries.notation

namespace TauTrack.S75.LevelTwoVM

open TauTrack.S73.LevelTwo TauTrack.Braiding

/-- `a_p`: the trace of Frobenius in the Hecke polynomial at `p`, over `ℝ`. -/
noncomputable def ap (p : ℕ) : ℝ := (ShimuraLift.lamLift S73.RotationAverage.lam p : ℝ)

/-- `c_p`: `0` at `2`, `p⁹` at odd `p`. -/
noncomputable def cp (p : ℕ) : ℝ := (ShimuraLift.cLift p : ℝ)

theorem cp_nonneg (p : ℕ) : 0 ≤ cp p := by
  unfold cp ShimuraLift.cLift
  split_ifs <;> positivity

theorem cp_le (p : ℕ) : cp p ≤ (p : ℝ) ^ 9 := by
  unfold cp ShimuraLift.cLift
  split_ifs <;> push_cast <;> [positivity; exact le_rfl]

/-- The coefficients of `f₂`, over `ℝ`. -/
noncomputable def aR : ArithmeticFunction ℝ := (aLift : ArithmeticFunction ℝ)

theorem aR_apply (n : ℕ) : aR n = (aLift n : ℝ) := intCoe_apply

theorem isMultiplicative_aLift : aLift.IsMultiplicative :=
  isMultiplicative_eulerProduct_ofPowerSeries _ fun q ↦ by simp

theorem isMultiplicative_aR : aR.IsMultiplicative := isMultiplicative_aLift.intCast

theorem bell_aLift_mul (p : Nat.Primes) :
    bell p aLift *
      heckePoly (ShimuraLift.lamLift S73.RotationAverage.lam p) (ShimuraLift.cLift p) = 1 := by
  have h := bell_eulerProduct (fun q : Nat.Primes ↦ PowerSeries.invOfUnit
    (heckePoly (ShimuraLift.lamLift S73.RotationAverage.lam q) (ShimuraLift.cLift q)) 1)
    (fun q ↦ by simp) p
  rw [aLift, h, mul_comm]
  exact mul_invOfUnit _ _ (by simp [heckePoly])

/-- **The local factor of `f₂` at `p`**: `bell_p(a) · (1 − a_p X + c_p X²) = 1`. -/
theorem bell_aR_mul (p : Nat.Primes) : bell p aR * heckePoly (ap p) (cp p) = 1 := by
  obtain ⟨h1, hp1, hrec⟩ := bell_mul_heckePoly_eq_one_iff.mp (bell_aLift_mul p)
  refine bell_mul_heckePoly_eq_one_iff.mpr ⟨?_, ?_, fun e ↦ ?_⟩
  · rw [aR_apply, h1, Int.cast_one]
  · rw [aR_apply, hp1, ap]
  · rw [aR_apply, aR_apply, aR_apply, hrec e, ap, cp]
    push_cast
    ring

/-- The Hecke recursion at `p`, over `ℝ`. -/
theorem aR_rec {p : ℕ} (hp : p.Prime) (e : ℕ) :
    aR (p ^ (e + 2)) = ap p * aR (p ^ (e + 1)) - cp p * aR (p ^ e) :=
  ((bell_mul_heckePoly_eq_one_iff.mp (bell_aR_mul ⟨p, hp⟩)).2.2 e)

theorem aR_prime {p : ℕ} (hp : p.Prime) : aR p = ap p :=
  (bell_mul_heckePoly_eq_one_iff.mp (bell_aR_mul ⟨p, hp⟩)).2.1

theorem exists_gR : ∃ g : ArithmeticFunction ℝ, g.IsMultiplicative ∧ g * aR = 1 ∧
    ∀ p : Nat.Primes, bell p g = heckePoly (ap p) (cp p) :=
  exists_inverse_of_bell_mul_heckePoly isMultiplicative_aR (fun p ↦ ap p) (fun p ↦ cp p)
    bell_aR_mul

/-- The fermionic inverse of `a`: Bell series `1 − a_p X + c_p X²` at every prime. -/
noncomputable def gR : ArithmeticFunction ℝ := exists_gR.choose

theorem isMultiplicative_gR : gR.IsMultiplicative := exists_gR.choose_spec.1

theorem gR_mul_aR : gR * aR = 1 := exists_gR.choose_spec.2.1

theorem bell_gR (p : Nat.Primes) : bell p gR = heckePoly (ap p) (cp p) :=
  exists_gR.choose_spec.2.2 p

/-- **The von Mangoldt function of `f₂`**: `Λ_{f₂} = a⁻¹ ⋆ D_log a`. -/
noncomputable def vm : ArithmeticFunction ℝ := gR * logDerivation aR

/-- **`a ⋆ Λ_{f₂} = D_log a`**: `−L′(f₂, s) = L(f₂, s) · Σ Λ_{f₂}(n) n^{−s}`, coefficientwise. -/
theorem aR_mul_vm : aR * vm = logDerivation aR := by
  rw [vm, ← mul_assoc, mul_comm aR gR, gR_mul_aR, one_mul]

theorem gR_mul_valDerivation {p : ℕ} (hp : p.Prime) :
    gR * valDerivation p aR =
      ofPowerSeries p (heckePoly (ap p) (cp p) * thetaX (bell p aR)) := by
  rw [mul_valDerivation_eq_ofPowerSeries isMultiplicative_aR isMultiplicative_gR gR_mul_aR hp,
    bell_gR ⟨p, hp⟩]

/-- The local term at `p`: `(g ⋆ D_{v_p} a)(pᵏ)` is the `k`-th coefficient of
`(1 − a_p X + c_p X²) · θ(1 − a_p X + c_p X²)⁻¹`. -/
theorem gR_mul_valDerivation_apply_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (gR * valDerivation p aR) (p ^ k) =
      k * aR (p ^ k) - (if 1 ≤ k then ap p * ((k - 1 : ℕ) * aR (p ^ (k - 1))) else 0) +
        (if 2 ≤ k then cp p * ((k - 2 : ℕ) * aR (p ^ (k - 2))) else 0) := by
  rw [gR_mul_valDerivation hp, ofPowerSeries_apply_pow hp.one_lt, mul_comm,
    coeff_mul_heckePoly, coeff_thetaX, coeff_thetaX, coeff_thetaX, coeff_bell, coeff_bell,
    coeff_bell]

/-- **`Λ_{f₂}(p) = a_p log p`.** -/
theorem vm_apply_prime {p : ℕ} (hp : p.Prime) : vm p = Real.log p * ap p := by
  have h := gR_mul_valDerivation_apply_pow hp 1
  simp only [pow_one, le_refl, ite_true, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero,
    sub_zero, show ¬ 2 ≤ 1 by omega, ite_false, add_zero, Nat.cast_one, one_mul] at h
  rw [vm, mul_logDerivation_apply_eq_sum, hp.primeFactors, Finset.sum_singleton, h, aR_prime hp]

/-- **`Λ_{f₂}(p^{e+2}) = log p · (a(p^{e+2}) − c_p a(p^e))`**, that is `log p · (α^{e+2} + β^{e+2})`
for the roots `α, β` of `X² − a_p X + c_p`. -/
theorem vm_apply_prime_pow_add_two {p : ℕ} (hp : p.Prime) (e : ℕ) :
    vm (p ^ (e + 2)) = Real.log p * (aR (p ^ (e + 2)) - cp p * aR (p ^ e)) := by
  have h := gR_mul_valDerivation_apply_pow hp (e + 2)
  simp only [show 1 ≤ e + 2 by omega, show 2 ≤ e + 2 by omega, ite_true,
    show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega] at h
  rw [vm, mul_logDerivation_apply_eq_sum, Nat.primeFactors_prime_pow (by omega) hp,
    Finset.sum_singleton, h]
  have hr := aR_rec hp e
  push_cast
  linear_combination (Real.log p * ((e : ℝ) + 1)) * hr

/-- **`Λ_{f₂}` lives on prime powers.** -/
theorem vm_apply_of_not_isPrimePow {n : ℕ} (hn : ¬ IsPrimePow n) : vm n = 0 := by
  rw [vm, mul_logDerivation_apply_eq_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [gR_mul_valDerivation hpp, S75.ofPowerSeries_apply_eq_zero_of_ne_pow hpp.one_lt, mul_zero]
  rintro k rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hp
  · exact hn ((isPrimePow_nat_iff _).mpr ⟨p, k, hpp, hk, rfl⟩)

/-! ## Absolute convergence on `Re s > 11/2` -/

/-- `S(d²) = d⁹`, and `S = 0` off the squares. -/
noncomputable def sqWeight : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n.sqrt * n.sqrt = n then (n.sqrt : ℝ) ^ 9 else 0, by simp⟩

/-- `|a|`. -/
noncomputable def absA : ArithmeticFunction ℝ := ⟨fun n ↦ |aR n|, by simp⟩

theorem absA_apply (n : ℕ) : absA n = |aR n| := rfl

theorem absA_nonneg (n : ℕ) : 0 ≤ absA n := by
  rw [absA_apply]
  exact abs_nonneg _

theorem sqWeight_mul_self (d : ℕ) : sqWeight (d * d) = (d : ℝ) ^ 9 := by
  show (if (d * d).sqrt * (d * d).sqrt = d * d then ((d * d).sqrt : ℝ) ^ 9 else 0) = _
  rw [Nat.sqrt_eq]
  simp

theorem sqWeight_nonneg (n : ℕ) : 0 ≤ sqWeight n := by
  show 0 ≤ (if n.sqrt * n.sqrt = n then (n.sqrt : ℝ) ^ 9 else 0)
  split_ifs <;> positivity

theorem sqWeight_le (n : ℕ) : sqWeight n ≤ (n : ℝ) ^ ((9 : ℝ) / 2) := by
  show (if n.sqrt * n.sqrt = n then (n.sqrt : ℝ) ^ 9 else 0) ≤ _
  split_ifs with h
  · conv_rhs => rw [← h]
    push_cast
    rw [← sq, ← Real.rpow_natCast (n.sqrt : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((2 : ℕ) : ℝ) * (9 / 2) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  · positivity

theorem mul_absA_nonneg (n : ℕ) : 0 ≤ (sqWeight * absA) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (sqWeight_nonneg _) (absA_nonneg _)

theorem le_mul_apply_of_mem {f g : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n) {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ n.divisorsAntidiagonal) :
    f x.1 * g x.2 ≤ (f * g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ ↦ f x.1 * g x.2)
    (fun x _ ↦ mul_nonneg (hf _) (hg _)) hx

theorem add_le_mul_apply_of_mem {f g : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n) {n : ℕ} {x y : ℕ × ℕ} (hx : x ∈ n.divisorsAntidiagonal)
    (hy : y ∈ n.divisorsAntidiagonal) (hxy : x ≠ y) :
    f x.1 * g x.2 + f y.1 * g y.2 ≤ (f * g) n := by
  rw [ArithmeticFunction.mul_apply]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ × ℕ ↦ f x.1 * g x.2)
    (s := {x, y}) (t := n.divisorsAntidiagonal)
    (by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
    fun z _ _ ↦ mul_nonneg (hf _) (hg _)
  rwa [Finset.sum_pair hxy] at h

/-- **`|Λ_{f₂}(n)| ≤ log n · (S ⋆ |a|)(n)`**: at `pᵏ` the two terms are `d = 1` and `d = p`. -/
theorem abs_vm_le (n : ℕ) : |vm n| ≤ Real.log n * (sqWeight * absA) n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hlog : Real.log p ≤ Real.log ((p ^ k : ℕ) : ℝ) := by
      push_cast
      rw [Real.log_pow]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hS1 : sqWeight 1 = 1 := by simpa using sqWeight_mul_self 1
    have hmem1 : ((1 : ℕ), p ^ k) ∈ (p ^ k).divisorsAntidiagonal := by
      simp [hp.ne_zero]
    have hone : |aR (p ^ k)| ≤ (sqWeight * absA) (p ^ k) := by
      have h := le_mul_apply_of_mem sqWeight_nonneg absA_nonneg hmem1
      dsimp only at h
      rwa [hS1, one_mul, absA_apply] at h
    rcases k with _ | _ | e
    · omega
    · rw [pow_one] at hone hlog ⊢
      rw [vm_apply_prime hp, abs_mul, abs_of_nonneg hlogp, ← aR_prime hp]
      exact mul_le_mul hlog hone (abs_nonneg _) (Real.log_natCast_nonneg _)
    · rw [vm_apply_prime_pow_add_two hp, abs_mul, abs_of_nonneg hlogp]
      have hpair : |aR (p ^ (e + 2))| + (p : ℝ) ^ 9 * |aR (p ^ e)| ≤
          (sqWeight * absA) (p ^ (e + 2)) := by
        have hne : ((1 : ℕ), p ^ (e + 2)) ≠ (p * p, p ^ e) := by
          intro h
          have h1 : 1 = p * p := congrArg Prod.fst h
          have : 2 ≤ p * p := le_trans hp.two_le (Nat.le_mul_self p)
          omega
        have hmem2 : (p * p, p ^ e) ∈ (p ^ (e + 2)).divisorsAntidiagonal := by
          rw [Nat.mem_divisorsAntidiagonal]
          refine ⟨by ring, pow_ne_zero _ hp.ne_zero⟩
        have h := add_le_mul_apply_of_mem sqWeight_nonneg absA_nonneg hmem1 hmem2 hne
        dsimp only at h
        rwa [hS1, one_mul, sqWeight_mul_self, absA_apply, absA_apply] at h
      have htri : |aR (p ^ (e + 2)) - cp p * aR (p ^ e)| ≤
          |aR (p ^ (e + 2))| + (p : ℝ) ^ 9 * |aR (p ^ e)| := by
        refine (abs_sub _ _).trans (add_le_add_right ?_ _)
        rw [abs_mul, abs_of_nonneg (cp_nonneg p)]
        exact mul_le_mul_of_nonneg_right (cp_le p) (abs_nonneg _)
      calc Real.log p * |aR (p ^ (e + 2)) - cp p * aR (p ^ e)|
          ≤ Real.log p * (sqWeight * absA) (p ^ (e + 2)) :=
            mul_le_mul_of_nonneg_left (htri.trans hpair) hlogp
        _ ≤ _ := mul_le_mul_of_nonneg_right hlog (mul_absA_nonneg _)
  · rw [vm_apply_of_not_isPrimePow hn, abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg n) (mul_absA_nonneg n)

/-- A real Dirichlet product, read in `ℂ`, is the convolution of the two sequences. -/
theorem ofReal_mul_eq_convolution (f g : ArithmeticFunction ℝ) :
    (fun n ↦ ((f * g) n : ℂ)) = (fun n ↦ (f n : ℂ)) ⍟ (fun n ↦ (g n : ℂ)) := by
  rw [LSeries.convolution_def]
  ext n
  rw [ArithmeticFunction.mul_apply]
  push_cast
  rfl

/-- **The coefficients of `f₂` converge absolutely on `Re s > 11/2`** (the mean-square bound). -/
theorem LSeriesSummable_aR {s : ℂ} (hs : 11 / 2 < s.re) :
    LSeriesSummable (fun n ↦ (aR n : ℂ)) s := by
  have h := CuspForm.LSeriesSummable_qExpansion_coeff f2 (s := s)
    (by push_cast; linarith)
  rw [show Γ₂.strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma0 2] at h
  convert h using 2 with n
  rw [LevelTwoJoint.coeff_f2, aR_apply]
  push_cast
  rfl

theorem abscissa_aR_le : abscissaOfAbsConv (fun n ↦ (aR n : ℂ)) ≤ ((11 / 2 : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    LSeriesSummable_aR (by simpa using hy)

theorem LSeriesSummable_absA {s : ℂ} (hs : 11 / 2 < s.re) :
    LSeriesSummable (fun n ↦ (absA n : ℂ)) s := by
  refine Summable.of_norm ((LSeriesSummable_aR hs).norm.congr fun n ↦ ?_)
  rw [norm_term_eq, norm_term_eq]
  congr 2
  rw [absA_apply, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]

theorem LSeriesSummable_sqWeight {s : ℂ} (hs : 11 / 2 < s.re) :
    LSeriesSummable (fun n ↦ (sqWeight n : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqWeight_nonneg n), one_mul]
  exact (sqWeight_le n).trans (le_of_eq (by norm_num))

theorem LSeriesSummable_mul_absA {s : ℂ} (hs : 11 / 2 < s.re) :
    LSeriesSummable (fun n ↦ ((sqWeight * absA) n : ℂ)) s := by
  rw [ofReal_mul_eq_convolution]
  exact (LSeriesSummable_sqWeight hs).convolution (LSeriesSummable_absA hs)

/-- **`Σ Λ_{f₂}(n) n^{−s}` converges absolutely on `Re s > 11/2`.** -/
theorem LSeriesSummable_vm {s : ℂ} (hs : 11 / 2 < s.re) :
    LSeriesSummable (fun n ↦ (vm n : ℂ)) s := by
  have habs : abscissaOfAbsConv (fun n ↦ ((sqWeight * absA) n : ℂ)) < s.re :=
    (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 11 / 2) fun y hy ↦
      LSeriesSummable_mul_absA (by simpa using hy)).trans_lt (by exact_mod_cast hs)
  have hlog := LSeriesSummable_logMul_of_lt_re habs
  refine Summable.of_norm_bounded hlog.norm fun n ↦ norm_term_le s ?_
  rw [Complex.norm_real, Real.norm_eq_abs, logMul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_absA_nonneg n),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log n.cast_nonneg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n)]
  exact abs_vm_le n

/-- **`−L′(f₂, s) = L(f₂, s) · Σ Λ_{f₂}(n) n^{−s}`** on `Re s > 11/2`. -/
theorem LSeries_mul_LSeries_vm {s : ℂ} (hs : 11 / 2 < s.re) :
    LSeries (fun n ↦ (aR n : ℂ)) s * LSeries (fun n ↦ (vm n : ℂ)) s =
      -deriv (LSeries fun n ↦ (aR n : ℂ)) s := by
  have hconv : (fun n ↦ (aR n : ℂ)) ⍟ (fun n ↦ (vm n : ℂ)) = logMul (fun n ↦ (aR n : ℂ)) := by
    rw [← ofReal_mul_eq_convolution aR vm, aR_mul_vm]
    ext n
    show ((Real.log n * aR n : ℝ) : ℂ) = Complex.log n * (aR n : ℂ)
    rw [Complex.ofReal_mul, ← Complex.ofReal_natCast, Complex.ofReal_log n.cast_nonneg]
  rw [← LSeries_convolution' (LSeriesSummable_aR hs) (LSeriesSummable_vm hs), hconv,
    LSeries_deriv (abscissa_aR_le.trans_lt (by exact_mod_cast hs)), neg_neg]

end TauTrack.S75.LevelTwoVM
