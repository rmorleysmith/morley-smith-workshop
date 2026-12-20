module

public import TauTrack.S56.Sha27ThreeSha
public import TauTrack.S56.EulerCoeffBad
public import TauTrack.S52.BSD11Three
public import TauTrack.RankinSelberg.SymSquare11

/-!
# The rank clause of BSD for 27a3 and 11a1, and BSD for 27a3 without a finiteness input

TauCeti's `WeierstrassCurve.BirchSwinnertonDyer` has two clauses: the order of vanishing of every
continuation of `L(E, s)` at `s = 1` is the rank of `E(ℚ)` (`analyticOrderAt_eq_finrank`), and,
under the instance `[Finite E.sha]`, the leading coefficient is the BSD quotient
(`leadingCoeff_eq_bsdQuotient`). So a separate hypothesis `Finite Ш` is never needed: inside the
second clause it is available, and the first clause does not mention `Ш`.

## 27a3 (`y² + y = x³`, `E27Q`)

* `eqOn_Lf27_of_isContinuationOn`: every continuation of `L(E, s)` agrees with `L(f, s)`,
  `f = η(3z)²η(9z)²`, on its domain, with no input (S56 `modularity_27a3`).
* `Lf27_one_ne_zero_uncond`: `L(f, 1) = Ω/9 ≠ 0` (S56 `centralValue27`, TauCeti
  `minimalRealPeriod_pos`).
* `analyticOrderAt_eq_finrank_27a3`: **the rank clause for 27a3, unconditionally.**
* `birchSwinnertonDyer_27a3_of_torsionBy`: **BSD for 27a3 from the single named input
  `Ш[p] = 0` for primes `p ≥ 5`**; S56's `birchSwinnertonDyer_27a3_of_sha_primes` also took
  `Finite Ш`, which TauCeti's statement already supplies.
* `exists_isContinuationOn_univ_27a3`: `L(E, s)` has a continuation to `ℂ`.
* `bsdQuotient_27a3`: the BSD quotient is `Ω·#Ш/9`.
* `birchSwinnertonDyer_27a3_iff`: **`E27Q.BirchSwinnertonDyer ↔ (Finite Ш → #Ш = 1)`**, the
  exact residue of BSD for 27a3.

## 11a1 (`y² + y = x³ − x² − 10x − 20`, `E11Q`)

* `modularity_11a1_of_traces`: if `a_p(E) = a_p(f)` for every prime `p ≠ 11`
  (`f = η(z)²η(11z)²`), then `E.LFunction n = a_n(f)` for every `n`. The Euler factors of
  `L(E, s)` (S56, all primes) and the Hecke relations of `f` (`LevelEleven/Basic.lean`,
  `newform11_eleven`) are proved; the traces at the good primes are the one input.
* `traces_iff_modularity_11a1`: the trace input is equivalent to S48's input `modularity`.
* `analyticOrderAt_eq_finrank_11a1_of_traces`: **the rank clause for 11a1 from the trace input
  alone** (rank 0 is S52's `finrank_point_curve11a2`, `L(f, 1) ≠ 0` is S48's `Lf_one_ne_zero`).
  No Manin input and no `Ш` input enters the rank clause.
* `birchSwinnertonDyer_11a1_of_traces`: BSD for 11a1 from the traces, Manin's lattice input, and
  `Ш[p] = 0` for every prime `p` (no finiteness input).

## Named inputs kept, all true and none containing its conclusion

* 27a3: `∀ p prime, 5 ≤ p → Ш(E)[p] = 0`, true by Rubin's theorem `[memory]` (K. Rubin, Invent.
  Math. 89 (1987): `Ш` is finite for CM curves with `L(E, 1) ≠ 0`; Cremona's tables give
  `#Ш(27a3) = 1`).
* 11a1: `a_p(E) = a_p(f)` for primes `p ≠ 11`, the Eichler–Shimura relation for `X₀(11)`
  `[memory]` (M. Eichler, Arch. Math. 5 (1954); G. Shimura, J. Math. Soc. Japan 10 (1958));
  Manin's lattice input (S51, true with Manin constant 1 `[memory]`); `Ш(E)[p] = 0` for all
  primes `p` (true, `#Ш(11a1) = 1`, Kolyvagin and Cremona's tables `[memory]`).

(S77, 7 Dec 2026)
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.WorkedExamples PowerSeries

namespace TauTrack.BSDLadder

open TauTrack.S48 TauTrack.S51 TauTrack.S52 TauTrack.S54 TauTrack.S56

/-! ### A finite group with no `p`-torsion for any prime `p` is trivial -/

/-- A finite abelian group with `G[p] = 0` for every prime `p` has one element (Cauchy). -/
theorem natCard_eq_one_of_torsionBy_prime {G : Type*} [AddCommGroup G] [Finite G]
    (h : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy G p = ⊥) : Nat.card G = 1 := by
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hx
    exact hp.one_lt.ne hx
  have hmem : x ∈ AddSubgroup.torsionBy G p := by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← hx]
    exact addOrderOf_nsmul_eq_zero x
  rw [h p hp, AddSubgroup.mem_bot] at hmem
  exact hx0 hmem

/-! ### 27a3 -/

/-- **Every continuation of `L(E, s)` for 27a3 agrees with `L(η(3z)²η(9z)², s)` on its
domain**, with no input. -/
theorem eqOn_Lf27_of_isContinuationOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E27Q.LFunction) F U) : Set.EqOn F Lf27 U := by
  refine eqOn_of_differentiable_of_eq_on_lt_re hF differentiable_Lf27 (c := 2) fun {s} hs => ?_
  rw [LSeries_eta27 hs]
  congr 1
  funext n
  simp [modularity_27a3 n]

/-- **`L(η(3z)²η(9z)², 1) ≠ 0`**: it is `Ω/9` with `Ω > 0`. -/
theorem Lf27_one_ne_zero_uncond : Lf27 1 ≠ 0 := by
  rw [centralValue27]
  have h : (0 : ℝ) < E27Q.minimalRealPeriod / 9 :=
    div_pos E27Q.minimalRealPeriod_pos (by norm_num)
  exact_mod_cast h.ne'

/-- **The rank clause of BSD for 27a3, unconditionally**: every continuation of `L(E, s)` to a
connected open set containing `1` has order `0 = rank E(ℚ)` at `s = 1`. -/
theorem analyticOrderAt_eq_finrank_27a3 ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E27Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ E27Q.toAffine.Point := by
  rw [finrank_point_curve27a3, Nat.cast_zero, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero,
    eqOn_Lf27_of_isContinuationOn hF h₁]
  exact Lf27_one_ne_zero_uncond

/-- **BSD for 27a3 from `Ш[p] = 0` for primes `p ≥ 5`**, with no finiteness input: the rank
clause is unconditional, and inside the leading-coefficient clause TauCeti supplies
`[Finite E.sha]`, which with `Ш[2] = Ш[3] = 0` (S56) and the input gives `#Ш = 1`. -/
theorem birchSwinnertonDyer_27a3_of_torsionBy
    (h : ∀ p : ℕ, p.Prime → 5 ≤ p → AddSubgroup.torsionBy E27Q.sha p = ⊥) :
    E27Q.BirchSwinnertonDyer where
  analyticOrderAt_eq_finrank := analyticOrderAt_eq_finrank_27a3
  leadingCoeff_eq_bsdQuotient := by
    intro hfin F U hF h₁
    exact (birchSwinnertonDyer_27a3_of_sha
      (Sha27Three.natCard_sha_E27Q_eq_one hfin h)).leadingCoeff_eq_bsdQuotient hF h₁

/-- `L(E, s)` for 27a3 **has a continuation to all of `ℂ`**: its coefficients are those of the
cusp form `η(3z)²η(9z)²` (S56 `modularity_27a3`), whose series has an entire extension (TauCeti
`CuspForm.hasEntireExtension_qExpansion_coeff`). -/
theorem exists_isContinuationOn_univ_27a3 :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E27Q.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff eta27Form
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  have ha : (fun n ↦ (UpperHalfPlane.qExpansion 1 eta27Form).coeff n) =
      ((↑) ∘ E27Q.LFunction : ℕ → ℂ) := by
    funext n
    simp [qExpansion_eta27Form_coeff n, modularity_27a3 n]
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

set_option linter.concreteInstances false in
/-- **The BSD quotient of 27a3 is `Ω·#Ш/9`**: regulator 1 (rank 0), Tamagawa product 1,
torsion 3 (S56). -/
theorem bsdQuotient_27a3 [Finite E27Q.sha] :
    E27Q.bsdQuotient = E27Q.minimalRealPeriod * Nat.card E27Q.sha / 9 := by
  have hreg : E27Q.toAffine.regulator = 1 := by
    refine Affine.regulator_eq_one_of_finrank_eq_zero (W := E27Q.toAffine) ?_
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ E27Q.toAffine.Point)
    rw [finrank_point_curve27a3] at hle
    exact Nat.le_zero.1 hle
  rw [bsdQuotient_def, hreg, tamagawaProduct_curve27, card_torsion_curve27]
  push_cast
  ring

/-- **BSD for 27a3 is exactly "if `Ш` is finite, it is trivial"**: the rank clause is a
theorem, and with `L(E, 1) = Ω/9` the leading-coefficient clause reads `Ω/9 = Ω·#Ш/9`. -/
theorem birchSwinnertonDyer_27a3_iff :
    E27Q.BirchSwinnertonDyer ↔ (Finite E27Q.sha → Nat.card E27Q.sha = 1) := by
  constructor
  · intro h hfin
    obtain ⟨F, hF⟩ := exists_isContinuationOn_univ_27a3
    have h1 := h.apply_one_eq_bsdQuotient hF (Set.mem_univ 1) finrank_point_curve27a3
    rw [eqOn_Lf27_of_isContinuationOn hF (Set.mem_univ 1), centralValue27,
      bsdQuotient_27a3] at h1
    have h2 : E27Q.minimalRealPeriod / 9 = E27Q.minimalRealPeriod * Nat.card E27Q.sha / 9 :=
      by exact_mod_cast h1
    have h3 : E27Q.minimalRealPeriod * 1 = E27Q.minimalRealPeriod * (Nat.card E27Q.sha : ℝ) :=
      by linarith
    exact_mod_cast (mul_left_cancel₀ E27Q.minimalRealPeriod_pos.ne' h3).symm
  · intro h
    refine ⟨analyticOrderAt_eq_finrank_27a3, ?_⟩
    intro hfin F U hF h₁
    exact (birchSwinnertonDyer_27a3_of_sha (h hfin)).leadingCoeff_eq_bsdQuotient hF h₁

/-! ### 11a1 -/

/-- The coefficients of `η(z)²η(11z)²`, as an arithmetic function. -/
noncomputable def c11 : ArithmeticFunction ℤ := ⟨newform11, newform11_zero⟩

theorem c11_apply (n : ℕ) : c11 n = newform11 n := rfl

theorem isMultiplicative_c11 : c11.IsMultiplicative :=
  ⟨newform11_one, fun {_ _} hmn ↦ newform11_mul_coprime hmn⟩

/-- `a(11ⁱ) = 1` for `f = η(z)²η(11z)²`: `a₁₁ = 1` and `a(11^{i+1}) = a₁₁·a(11ⁱ)`. -/
theorem newform11_eleven_pow_eq_one (i : ℕ) : newform11 (11 ^ i) = 1 := by
  induction i with
  | zero => simpa using newform11_one
  | succ i ih => rw [newform11_eleven_pow, RankinSelberg.newform11_eleven, ih, one_mul]

/-- **Modularity of 11a1 from the traces at the good primes**: if `a_p(E) = a_p(f)` for every
prime `p ≠ 11`, then the Dirichlet coefficients of `L(E, s)` are those of `η(z)²η(11z)²`. -/
theorem modularity_11a1_of_traces
    (htr : ∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p) (n : ℕ) :
    E11Q.LFunction n = newform11 n := by
  have key : E11Q.LFunction = c11 := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      E11Q.isMultiplicative_LFunction _ isMultiplicative_c11]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases h11 : p = 11
    · subst h11
      rw [LFunction_E11Q_eleven_pow, c11_apply, newform11_eleven_pow_eq_one]
    · induction i using Nat.twoStepInduction with
      | zero =>
        rw [pow_zero, E11Q.isMultiplicative_LFunction.map_one, isMultiplicative_c11.map_one]
      | one => rw [pow_one, LFunction_E11Q_prime p h11, htr p h11, c11_apply]
      | more e ih0 ih1 =>
        rw [LFunction_E11Q_prime_pow_add_two p h11 e, ih0, ih1, htr p h11, c11_apply,
          c11_apply, c11_apply, newform11_prime_pow hp h11 e]
  rw [key, c11_apply]

/-- **The trace input is exactly S48's modularity input** (given the proved Euler factors). -/
theorem traces_iff_modularity_11a1 :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p) ↔
      ∀ n : ℕ, E11Q.LFunction n = newform11 n :=
  ⟨modularity_11a1_of_traces, fun hmod p _ h11 ↦ by
    rw [← LFunction_E11Q_prime p h11, hmod]⟩

/-- Under the trace input, **every continuation of `L(E, s)` for 11a1 agrees with
`L(η(z)²η(11z)², s)` on its domain.** -/
theorem eqOn_Lf_of_traces
    (htr : ∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p)
    {F : ℂ → ℂ} {U : Set ℂ} (hF : LSeries.IsContinuationOn ((↑) ∘ E11Q.LFunction) F U) :
    Set.EqOn F Lf U := by
  refine eqOn_of_differentiable_of_eq_on_lt_re hF differentiable_Lf (c := 2) fun {s} hs => ?_
  rw [LSeries_newform11 hs]
  congr 1
  funext n
  simp [modularity_11a1_of_traces htr n]

/-- **The rank clause of BSD for 11a1 from the trace input alone**: rank 0 (S52) and
`L(f, 1) ≠ 0` (S48) are theorems; neither Manin's input nor `Ш` enters. -/
theorem analyticOrderAt_eq_finrank_11a1_of_traces
    (htr : ∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p)
    ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E11Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ E11Q.toAffine.Point := by
  rw [finrank_point_curve11a2, Nat.cast_zero, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero,
    eqOn_Lf_of_traces htr hF h₁]
  exact Lf_one_ne_zero

/-- **BSD for 11a1** from the trace input, Manin's lattice input and `Ш[p] = 0` for every prime
`p`, with no finiteness input. -/
theorem birchSwinnertonDyer_11a1_of_traces
    (htr : ∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p)
    (hman : IsRealPeriod omegaLattice11 E11Q.minimalRealPeriod)
    (hsha : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy E11Q.sha p = ⊥) :
    E11Q.BirchSwinnertonDyer where
  analyticOrderAt_eq_finrank := analyticOrderAt_eq_finrank_11a1_of_traces htr
  leadingCoeff_eq_bsdQuotient := by
    intro _ F U hF h₁
    exact (birchSwinnertonDyer_11a1_of_three ⟨modularity_11a1_of_traces htr, hman,
      natCard_eq_one_of_torsionBy_prime hsha⟩).leadingCoeff_eq_bsdQuotient hF h₁

end TauTrack.BSDLadder
