import TauTrack.Hub.ArithmeticZeta
import TauTrack.S75.BadFibre
import TauTrack.CauchyDirichlet.LogDerivation

/-!
# S75: the von Mangoldt function of a Witt family

`Hub/ArithmeticZeta.lean` attaches to a family `x = (x_p)` of big Witt vectors, one for each
prime, the multiplicative function `ζ_x` with Bell series `E(−x_p)` at `p`, and shows that the
logarithmic derivative at `p` reads off the ghost components on the powers of `p`:
`(ζ_x⁻¹ ⋆ D_{v_p} ζ_x)(pᵏ) = w_k(x_p)`. This file shows that the logarithmic derivative at `p`
lives on the powers of `p` and nowhere else, and sums over the primes with weights `log p`.

* `valDerivation_ofPowerSeries`: on a local factor at `p`, `D_{v_p}` is `θ = X d/dX`.
* `mul_valDerivation_eq_ofPowerSeries`: **the logarithmic derivative at `p` is local**: for
  multiplicative `f`, `g` with `g ⋆ f = 1`, `g ⋆ D_{v_p} f` is the local factor at `p` of the
  power series `bell_p(g) · θ bell_p(f)`. The prime-to-`p` part of `f` drops out.
* `logDeriv_arithmeticZeta_eq_ofPowerSeries`: **`ζ_x⁻¹ ⋆ D_{v_p} ζ_x` is the ghost series of
  `x_p`, read at `p^{−s}`**; so it vanishes off the powers of `p`
  (`logDeriv_arithmeticZeta_apply_eq_zero`).
* `wittVonMangoldt x = ζ_x⁻¹ ⋆ D_log ζ_x` over `ℝ`, the generalised von Mangoldt function, with
  `−ζ_x′/ζ_x = L(Λ_x)` coefficient by coefficient (`LSeries_logDerivation`).
* `wittVonMangoldt_apply_prime_pow`: **`Λ_x(pᵏ) = log p · w_k(x_p)`**, and
  `wittVonMangoldt_apply_of_not_isPrimePow`: **`Λ_x` is supported on prime powers**. When the
  ghost components of `x_p` are the point counts of a scheme `X`, this is the classical
  `−ζ_X′/ζ_X(s) = Σ_p Σ_k #X(𝔽_{pᵏ}) log p · p^{−ks}`.
* `wittVonMangoldt_add`, `wittVonMangoldt_sum`: disjoint unions go to sums.
* `wittVonMangoldt_spec_int`: **`Λ_{[1]} = Λ`**, von Mangoldt's function, through
  `vonMangoldt_eq_logDeriv_zeta`.
* `wittVonMangoldt_cellular`: **for a cellular family `x_p = Σ_{i ∈ s} [p^{e i}]`,
  `Λ_x(n) = Λ(n) · Σ_{i ∈ s} n^{e i}`**; at `n = pᵏ` the sum is the number of points over
  `𝔽_{pᵏ}` of a scheme paved by affine cells of dimensions `e i` (`ℙⁿ`, `LG(N, 2N)`).
* `wittVonMangoldt_hasseWeil_apply_prime_pow`: **for an integral Weierstrass model `E`,
  `Λ_E(pᵏ) = log p · #(E mod p)(𝔽_{pᵏ})` at every prime**, good or bad, from the local Witt
  vectors of `Hub/HasseWeilZeta.lean` carried to `ℝ` by `BigWittVector.map` and
  `S75/BadFibre.lean`'s `logDeriv_hasseWeilZeta_pow`.

Classical: `−ζ′/ζ = L(Λ)` is von Mangoldt's (1895); the logarithmic derivative of the zeta
function of a variety as the generating function of its point counts is Weil's (1949) reading of
the rationality question. The link of the corpus is that both come from one Witt family through
the Bell map, prime by prime. S75, `docs/ZETA-TATE-CONSOLIDATION.md`.
-/

open PowerSeries ArithmeticFunction TauCeti TauCeti.BigWitt TauTrack TauTrack.CauchyDirichlet
open TauTrack.Hub

namespace TauTrack.S75

section Local

variable {R : Type*} [CommRing R]

/-- The local factor `F(p^{−s})` vanishes off the powers of `p`. -/
theorem ofPowerSeries_apply_eq_zero_of_ne_pow {p n : ℕ} (hp : 1 < p) (F : R⟦X⟧)
    (hn : ∀ k, n ≠ p ^ k) : ofPowerSeries p F n = 0 := by
  rw [ofPowerSeries_apply hp, Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hn k hk.symm]
  rfl

/-- **On the local factor at `p`, `D_{v_p}` is `θ = X d/dX`.** -/
theorem valDerivation_ofPowerSeries {p : ℕ} (hp : p.Prime) (F : R⟦X⟧) :
    valDerivation p (ofPowerSeries p F) = ofPowerSeries p (thetaX F) := by
  ext n
  change ((n.factorization p : ℕ) : R) * ofPowerSeries p F n = _
  by_cases hn : ∃ k, n = p ^ k
  · obtain ⟨k, rfl⟩ := hn
    rw [ofPowerSeries_apply_pow hp.one_lt, ofPowerSeries_apply_pow hp.one_lt, coeff_thetaX,
      Nat.factorization_pow_self hp]
  · have hn' : ∀ k, n ≠ p ^ k := fun k hk ↦ hn ⟨k, hk⟩
    rw [ofPowerSeries_apply_eq_zero_of_ne_pow hp.one_lt _ hn',
      ofPowerSeries_apply_eq_zero_of_ne_pow hp.one_lt _ hn', mul_zero]

/-- **The logarithmic derivative at `p` is local.** If `f` and `g` are multiplicative and
`g ⋆ f = 1`, then `g ⋆ D_{v_p} f = (bell_p g · θ bell_p f)(p^{−s})`: writing `f` as its local
factor at `p` times its prime-to-`p` part `f'`, the derivation `D_{v_p}` kills `f'`, and `g ⋆ f'`
is the local factor of `g` at `p`. -/
theorem mul_valDerivation_eq_ofPowerSeries {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) (hgf : g * f = 1) {p : ℕ}
    (hp : p.Prime) :
    g * valDerivation p f = ofPowerSeries p (bell p g * thetaX (bell p f)) := by
  have hPQ : ofPowerSeries p (bell p f) * ofPowerSeries p (bell p g) = 1 := by
    rw [← map_mul, ← bell_mul hp, mul_comm f, hgf, bell_one hp.one_lt, map_one]
  -- `f' = Q ⋆ f` is the prime-to-`p` part of `f`
  have hf' : (ofPowerSeries p (bell p g) * f).IsMultiplicative :=
    (isMultiplicative_ofPowerSeries_of_isPrimePow p hp.isPrimePow _
      (by rw [constantCoeff_bell, hg.map_one])).mul hf
  have hbell : bell p (ofPowerSeries p (bell p g) * f) = 1 := by
    rw [bell_mul hp, bell_ofPowerSeries hp.one_lt, ← bell_mul hp, hgf, bell_one hp.one_lt]
  have hpow : ∀ k, k ≠ 0 → (ofPowerSeries p (bell p g) * f) (p ^ k) = 0 := fun k hk ↦ by
    have h := congrArg (coeff k) hbell
    rwa [coeff_bell, PowerSeries.coeff_one, ite_eq_right hk] at h
  have hdvd : ∀ n, p ∣ n → (ofPowerSeries p (bell p g) * f) n = 0 := by
    intro n hpn
    rcases eq_or_ne n 0 with rfl | hn
    · exact ArithmeticFunction.map_zero
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p, hf'.map_mul_of_coprime
      ((Nat.coprime_ordCompl hp hn).pow_left _),
      hpow _ (hp.factorization_pos_of_dvd hn hpn).ne', zero_mul]
  have hD : valDerivation p (ofPowerSeries p (bell p g) * f) = 0 := by
    ext n
    change ((n.factorization p : ℕ) : R) * (ofPowerSeries p (bell p g) * f) n = 0
    by_cases hpn : p ∣ n
    · rw [hdvd n hpn, mul_zero]
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn, Nat.cast_zero, zero_mul]
  have hfP : ofPowerSeries p (bell p f) * (ofPowerSeries p (bell p g) * f) = f := by
    rw [← mul_assoc, hPQ, one_mul]
  have hgQ : g * (ofPowerSeries p (bell p g) * f) = ofPowerSeries p (bell p g) := by
    rw [mul_left_comm, hgf, mul_one]
  calc g * valDerivation p f
      = g * valDerivation p (ofPowerSeries p (bell p f) * (ofPowerSeries p (bell p g) * f)) := by
        rw [hfP]
    _ = g * (ofPowerSeries p (bell p g) * f) * valDerivation p (ofPowerSeries p (bell p f)) := by
        rw [Derivation.leibniz, hD, smul_zero, zero_add, smul_eq_mul]
        ring
    _ = ofPowerSeries p (bell p g * thetaX (bell p f)) := by
        rw [hgQ, valDerivation_ofPowerSeries hp, map_mul]

/-- **`ζ_x⁻¹ ⋆ D_{v_p} ζ_x` is the ghost series of `x_p`, read at `p^{−s}`.** -/
theorem logDeriv_arithmeticZeta_eq_ofPowerSeries (x : Nat.Primes → BigWittVector ⊤ R) {p : ℕ}
    (hp : p.Prime) :
    arithmeticZeta (-x) * valDerivation p (arithmeticZeta x) =
      ofPowerSeries p (ghostSeries (x ⟨p, hp⟩).coeff) := by
  have h := mul_valDerivation_eq_ofPowerSeries (arithmeticZeta_isMultiplicative x)
    (arithmeticZeta_isMultiplicative (-x)) (arithmeticZeta_neg_mul x) hp
  rw [← bell_logDeriv_arithmeticZeta x hp, h, bell_ofPowerSeries hp.one_lt]

/-- **Support**: `ζ_x⁻¹ ⋆ D_{v_p} ζ_x` vanishes off the powers of `p`. -/
theorem logDeriv_arithmeticZeta_apply_eq_zero (x : Nat.Primes → BigWittVector ⊤ R) {p n : ℕ}
    (hp : p.Prime) (hn : ∀ k, n ≠ p ^ k) :
    (arithmeticZeta (-x) * valDerivation p (arithmeticZeta x)) n = 0 := by
  rw [logDeriv_arithmeticZeta_eq_ofPowerSeries x hp]
  exact ofPowerSeries_apply_eq_zero_of_ne_pow hp.one_lt _ hn

end Local

section VonMangoldt

/-- **`D_log = Σ_p log p · D_{v_p}` through a Dirichlet product**:
`(g ⋆ D_log f)(n) = Σ_{p ∣ n} log p · (g ⋆ D_{v_p} f)(n)`. -/
theorem mul_logDerivation_apply_eq_sum (g f : ArithmeticFunction ℝ) (n : ℕ) :
    (g * logDerivation f) n = ∑ p ∈ n.primeFactors, Real.log p * (g * valDerivation p f) n := by
  simp only [ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  obtain ⟨hab, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  rw [logDerivation_apply_eq_sum, Finset.mul_sum,
    Finset.sum_subset (Nat.primeFactors_mono (Dvd.intro_left _ hab) hn)]
  · exact Finset.sum_congr rfl fun p _ ↦ by ring
  · intro p _ hp
    have h : ab.2.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    change g ab.1 * (Real.log p * (((ab.2.factorization p : ℕ) : ℝ) * f ab.2)) = 0
    rw [h, Nat.cast_zero, zero_mul, mul_zero, mul_zero]

/-- `Λ_x := ζ_x⁻¹ ⋆ D_log ζ_x` over `ℝ`: the generalised von Mangoldt function of `x`. -/
noncomputable def wittVonMangoldt (x : Nat.Primes → BigWittVector ⊤ ℝ) : ArithmeticFunction ℝ :=
  arithmeticZeta (-x) * logDerivation (arithmeticZeta x)

/-- `Λ_x(n) = Σ_{p ∣ n} log p · (ζ_x⁻¹ ⋆ D_{v_p} ζ_x)(n)`. -/
theorem wittVonMangoldt_apply (x : Nat.Primes → BigWittVector ⊤ ℝ) (n : ℕ) :
    wittVonMangoldt x n = ∑ p ∈ n.primeFactors,
      Real.log p * (arithmeticZeta (-x) * valDerivation p (arithmeticZeta x)) n :=
  mul_logDerivation_apply_eq_sum _ _ n

/-- **`Λ_x(pᵏ) = log p · w_k(x_p)`**. -/
theorem wittVonMangoldt_apply_prime_pow (x : Nat.Primes → BigWittVector ⊤ ℝ) {p : ℕ}
    (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    wittVonMangoldt x (p ^ k) = Real.log p * ghostPolynomial k (x ⟨p, hp⟩).coeff := by
  rw [wittVonMangoldt_apply, Nat.primeFactors_prime_pow hk hp, Finset.sum_singleton,
    logDeriv_arithmeticZeta_apply x hp hk]

/-- **`Λ_x` is supported on prime powers.** -/
theorem wittVonMangoldt_apply_of_not_isPrimePow (x : Nat.Primes → BigWittVector ⊤ ℝ) {n : ℕ}
    (hn : ¬ IsPrimePow n) : wittVonMangoldt x n = 0 := by
  rw [wittVonMangoldt_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [logDeriv_arithmeticZeta_apply_eq_zero x hpp, mul_zero]
  rintro k rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hp
  · exact hn ((isPrimePow_nat_iff _).mpr ⟨p, k, hpp, hk, rfl⟩)

/-- The empty scheme: `Λ_0 = 0`. -/
theorem wittVonMangoldt_zero : wittVonMangoldt 0 = 0 := by
  rw [wittVonMangoldt, neg_zero, arithmeticZeta_zero, Derivation.map_one_eq_zero, mul_zero]

/-- **Disjoint unions go to sums**: `Λ_{x + y} = Λ_x + Λ_y`. -/
theorem wittVonMangoldt_add (x y : Nat.Primes → BigWittVector ⊤ ℝ) :
    wittVonMangoldt (x + y) = wittVonMangoldt x + wittVonMangoldt y := by
  unfold wittVonMangoldt
  rw [neg_add, arithmeticZeta_add, arithmeticZeta_add, Derivation.leibniz, smul_eq_mul,
    smul_eq_mul]
  linear_combination (arithmeticZeta (-y) * logDerivation (arithmeticZeta y)) *
      arithmeticZeta_neg_mul x +
    (arithmeticZeta (-x) * logDerivation (arithmeticZeta x)) * arithmeticZeta_neg_mul y

/-- `Λ_{Σᵢ xᵢ} = Σᵢ Λ_{xᵢ}`. -/
theorem wittVonMangoldt_sum {ι : Type*} (s : Finset ι)
    (x : ι → Nat.Primes → BigWittVector ⊤ ℝ) :
    wittVonMangoldt (fun p ↦ ∑ i ∈ s, x i p) = ∑ i ∈ s, wittVonMangoldt (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact wittVonMangoldt_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← wittVonMangoldt_add]
    congr 1
    funext p
    rw [Finset.sum_insert ha, Pi.add_apply]

/-- **`Spec ℤ`: `Λ_{[1]} = Λ`**, von Mangoldt's function. -/
theorem wittVonMangoldt_spec_int :
    wittVonMangoldt (fun _ ↦ teichmuller (1 : ℝ)) =
      (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) := by
  have hμ : arithmeticZeta (-fun _ : Nat.Primes ↦ teichmuller (1 : ℝ)) =
      ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) :=
    left_inv_eq_right_inv (arithmeticZeta_neg_mul _)
      (by rw [arithmeticZeta_spec_int, coe_zeta_mul_coe_moebius])
  rw [wittVonMangoldt, hμ, arithmeticZeta_spec_int, vonMangoldt_eq_logDeriv_zeta]

/-- **Cellular families**: for `x_p = Σ_{i ∈ s} [p^{e i}]`, `Λ_x(n) = Λ(n) · Σ_{i ∈ s} n^{e i}`.
At `n = pᵏ` the sum is the number of `𝔽_{pᵏ}`-points of a scheme paved by affine cells of
dimensions `e i`. -/
theorem wittVonMangoldt_cellular {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ) :
    wittVonMangoldt (fun p : Nat.Primes ↦ ∑ i ∈ s, teichmuller ((p : ℝ) ^ e i)) n =
      ArithmeticFunction.vonMangoldt n * ∑ i ∈ s, (n : ℝ) ^ e i := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rw [wittVonMangoldt_apply_prime_pow _ hp hk.ne', vonMangoldt_apply_pow hk.ne',
      vonMangoldt_apply_prime hp]
    congr 1
    have h := congrArg (coeff k) (ghostSeries_finsetSum s fun i ↦ teichmuller ((p : ℝ) ^ e i))
    rw [ghostSeries, coeff_mk, ite_eq_right hk.ne', map_sum] at h
    change ghostPolynomial k (∑ i ∈ s, teichmuller ((p : ℝ) ^ e i)).coeff = _
    rw [h]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_ghostSeries_teichmuller _ hk.ne', ← pow_mul, ← pow_mul, mul_comm]
  · rw [wittVonMangoldt_apply_of_not_isPrimePow _ hn, vonMangoldt_apply, ite_eq_right hn, zero_mul]

end VonMangoldt

section HasseWeil

variable (E : WeierstrassCurve ℤ)

/-- **`Λ` of `ζ(E, s)`**: for the local Witt vectors of an integral Weierstrass model, read over
`ℝ`, `Λ_E(pᵏ) = log p · #(E mod p)(𝔽_{pᵏ})` at every prime, good or bad reduction
(`logDeriv_hasseWeilZeta_pow`). -/
theorem wittVonMangoldt_hasseWeil_apply_prime_pow (p : ℕ) [hp : Fact p.Prime] {k : ℕ}
    (hk : k ≠ 0) :
    wittVonMangoldt (fun q ↦ BigWittVector.map (Int.castRingHom ℝ) (modelWittFamily E q))
        (p ^ k) =
      Real.log p *
        (((E.map (Int.castRingHom (ZMod p))).baseChange (GaloisField p k)).pointCount : ℝ) := by
  rw [wittVonMangoldt_apply_prime_pow _ hp.out hk]
  congr 1
  have h := logDeriv_hasseWeilZeta_pow E p hk
  rw [hasseWeilZeta, logDeriv_arithmeticZeta_apply _ hp.out hk] at h
  have hc : ghostPolynomial k (BigWittVector.map (Int.castRingHom ℝ)
      (modelWittFamily E ⟨p, hp.out⟩)).coeff =
      Int.castRingHom ℝ (ghostPolynomial k (modelWittFamily E ⟨p, hp.out⟩).coeff) := by
    rw [map_ghostPolynomial]
    rfl
  rw [hc, h]
  simp

end HasseWeil

end TauTrack.S75
