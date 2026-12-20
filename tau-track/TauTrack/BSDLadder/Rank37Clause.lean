module

public import TauTrack.BSDLadder.Rank37Derivative
public import TauTrack.S51.AnalyticHalf37
public import TauTrack.S56.EulerCoeffBad

/-!
# The rank clause of BSD for 37a1, from the traces at the good primes

`Rank37Derivative.lean` proves, with no input, that `L(f, s)` has a simple zero at `s = 1` for
`f = newform37 = (θ_C − θ_D)/2`. This file connects `f` with `E = 37a1` (`y² + y = x³ − x`,
`E37Q` of S51), as `RankClause.lean` does for 11a1.

* `LFunction_E37Q_thirtyseven_pow`, `LFunction_E37Q_thirtyseven`: **`a(37ᵉ) = (−1)ᵉ`**, in
  particular `a₃₇(E) = −1`: `y² + y = x³ − x` has 38 affine points over `𝔽₃₇` (non-split
  multiplicative reduction), through S56's bad-prime Euler factor. This discharges the second
  named input `LFunction37_apply_37` of S51's `Modularity37`.
* `qExpansion_newform37_coeff_thirtyseven_pow`, `qExpansion_newform37_coeff_prime_pow_add_two`,
  `isMultiplicative_a37`: the Hecke relations of `f` at every prime (TauCeti's full eigenform
  attached to a newform).
* `modularity37_of_traces`: if `a_p(E) = a_p(f)` for every prime `p ≠ 37`, then
  `E.LFunction n = a_n(f)` for every `n`; `traces_iff_coeffs37` is the converse.
* `modularity37`: S51's `Modularity37` built from the trace input, with `f = newform37`.
* `analyticOrderAt_eq_finrank_37a1_of_traces`: **the rank clause of BSD for 37a1**,
  `ord_{s=1} F = rank E(ℚ) = 1` for every continuation `F` of `L(E, s)` to an open set
  containing 1, from the trace input alone. Rank one is S51's `finrank_point_curve37a1`.
* `traces37_below_41`: the trace input holds at the eleven good primes below 41 (point counts
  over `𝔽_p` against the coefficients of the theta series).

## The named input

`Traces37`: `a_p(E) = a_p(f)` for every prime `p ≠ 37`. True: it is the Eichler–Shimura
relation for the newform of `X₀(37)` (M. Eichler, Arch. Math. 5 (1954); G. Shimura, J. Math.
Soc. Japan 10 (1958) `[memory]`; with B. Mazur and P. Swinnerton-Dyer, Invent. Math. 25 (1974),
for 37a1 itself). It does not contain the conclusion: it says nothing about `L` at `s = 1` or
about `E(ℚ)`. Witness: `traces37_below_41`.

Lane D of the 8 Dec 2026 push.
-/

@[expose] public section

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti TauCeti.WorkedExamples HeckeRing.GL2 ArithmeticFunction Filter

noncomputable section

namespace TauTrack.BSDLadder.Rank37

open TauTrack.S51 TauTrack.S56 TauTrack.BSDLadder.Newform37

/-! ### The Euler factor of 37a1 at 37 -/

theorem curve37a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve37a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg]
  constructor <;> intro h <;> linear_combination h

/-- `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + y = x³ − x}`. -/
theorem frobeniusTrace_curve37a1 (p : ℕ) [Fact p.Prime] :
    (curve37a1.map (Int.castRingHom (ZMod p))).frobeniusTrace =
      (p : ℤ) - Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve37a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

/-- `y² + y = x³ − x` has 38 affine points over `𝔽₃₇`. -/
theorem card_curve37a1_thirtyseven :
    Nat.card {q : ZMod 37 × ZMod 37 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 38 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- **`a₃₇ = −1`**: the reduction of 37a1 at 37 is non-split multiplicative. -/
theorem frobeniusTrace_curve37a1_thirtyseven :
    (curve37a1.map (Int.castRingHom (ZMod 37))).frobeniusTrace = -1 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve37a1, card_curve37a1_thirtyseven]
  norm_num

/-- **`a(37ᵉ) = (−1)ᵉ` for 37a1**: the Euler factor at 37 is `1/(1 + 37^{−s})`. -/
theorem LFunction_E37Q_thirtyseven_pow (e : ℕ) : E37Q.LFunction (37 ^ e) = (-1) ^ e := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  rw [LFunction_baseChange_prime_pow_of_dvd curve37a1 37 (by rw [Δ_curve37a1]; norm_num)
    (by rw [Δ_curve37a1]; norm_num) e, frobeniusTrace_curve37a1_thirtyseven]

/-- **S51's input `LFunction37_apply_37` is a theorem**: `a₃₇(E) = −1`. -/
theorem LFunction_E37Q_thirtyseven : E37Q.LFunction 37 = -1 := by
  simpa using LFunction_E37Q_thirtyseven_pow 1

theorem not_dvd_Δ_curve37a1 {p : ℕ} (hp : p.Prime) (h37 : p ≠ 37) :
    ¬ (p : ℤ) ∣ curve37a1.Δ := by
  rw [Δ_curve37a1]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp (by norm_num) h37 (by norm_num)

/-! ### The Hecke relations of `f` at every prime -/

/-- The coefficients of `f = newform37`, as an arithmetic function. -/
def a37 : ArithmeticFunction ℂ :=
  ⟨fun n ↦ (qExpansion 1 newform37.toCuspForm).coeff n, by
    rw [qExpansion_newform37_coeff_eq40 0 (by norm_num)]
    simp [coeffs37]⟩

theorem a37_apply (n : ℕ) : a37 n = (qExpansion 1 newform37.toCuspForm).coeff n := rfl

theorem coeff_one_newform37 : (qExpansion 1 newform37.toCuspForm).coeff 1 = 1 := by
  rw [qExpansion_newform37_coeff_eq40 1 (by norm_num)]
  simp [coeffs37]

theorem isMultiplicative_a37 : a37.IsMultiplicative := by
  refine ⟨coeff_one_newform37, fun {m n} hmn ↦ ?_⟩
  have h := newform37.toEigenform.qExpansion_coeff_mul
    newform37.toEigenform_qExpansion_coeff_one hmn
  rw [a37_apply, a37_apply, a37_apply]
  simpa only [Newform.toEigenform_toCuspForm] using h

/-- The trivial character of `(ℤ/37)ˣ`, extended by zero, at an integer `p`. -/
theorem ofUnitHom_one_apply_of_coprime {p : ℕ} (hp : Nat.Coprime p 37) :
    (MulChar.ofUnitHom (1 : (ZMod 37)ˣ →* ℂˣ) : DirichletCharacter ℂ 37) p = 1 := by
  rw [← ZMod.coe_unitOfCoprime p hp, MulChar.ofUnitHom_coe]
  simp

theorem ofUnitHom_one_apply_thirtyseven :
    (MulChar.ofUnitHom (1 : (ZMod 37)ˣ →* ℂˣ) : DirichletCharacter ℂ 37) (37 : ℕ) = 0 := by
  refine MulChar.map_nonunit _ ?_
  rw [ZMod.natCast_self]
  exact not_isUnit_zero

/-- **`a_{p^{e+2}} = a_p a_{p^{e+1}} − p a_{p^e}`** for `f` at a prime `p ≠ 37`. -/
theorem qExpansion_newform37_coeff_prime_pow_add_two {p : ℕ} (hp : p.Prime) (h37 : p ≠ 37)
    (e : ℕ) :
    (qExpansion 1 newform37.toCuspForm).coeff (p ^ (e + 2)) =
      (qExpansion 1 newform37.toCuspForm).coeff p *
          (qExpansion 1 newform37.toCuspForm).coeff (p ^ (e + 1)) -
        p * (qExpansion 1 newform37.toCuspForm).coeff (p ^ e) := by
  have h := newform37.toEigenform.qExpansion_coeff_prime_pow_add_two
    newform37.toEigenform_qExpansion_coeff_one hp e
  have hc : Nat.Coprime p 37 :=
    (Nat.coprime_primes hp (by norm_num)).2 h37
  simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, newform37_χ] at h
  rw [h, ofUnitHom_one_apply_of_coprime hc]
  norm_num

/-- **`a(37ᵉ) = (−1)ᵉ` for `f`**, from `U₃₇ f = a₃₇ f` and `a₃₇ = −1`. -/
theorem qExpansion_newform37_coeff_thirtyseven_pow (e : ℕ) :
    (qExpansion 1 newform37.toCuspForm).coeff (37 ^ e) = (-1) ^ e := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one => simp [newform37_coeff_thirty_seven]
  | more e ih0 ih1 =>
    have h := newform37.toEigenform.qExpansion_coeff_prime_pow_add_two
      newform37.toEigenform_qExpansion_coeff_one (by norm_num : Nat.Prime 37) e
    simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, newform37_χ] at h
    rw [h, ofUnitHom_one_apply_thirtyseven, ih1, newform37_coeff_thirty_seven]
    ring

/-! ### Modularity from the traces -/

/-- **The named input**: `a_p(E) = a_p(f)` for every prime `p ≠ 37` (Eichler–Shimura). -/
def Traces37 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 37 →
    ((curve37a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform37.toCuspForm).coeff p

/-- **Modularity of 37a1 from the traces at the good primes**: the Dirichlet coefficients of
`L(E, s)` are those of `f = (θ_C − θ_D)/2`. -/
theorem modularity37_of_traces (htr : Traces37) (n : ℕ) :
    (E37Q.LFunction n : ℂ) = (qExpansion 1 newform37.toCuspForm).coeff n := by
  have key : (E37Q.LFunction : ArithmeticFunction ℂ) = a37 := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ E37Q.isMultiplicative_LFunction.intCast _
      isMultiplicative_a37]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    rw [intCoe_apply, a37_apply]
    by_cases h37 : p = 37
    · subst h37
      rw [LFunction_E37Q_thirtyseven_pow, qExpansion_newform37_coeff_thirtyseven_pow]
      push_cast
      rfl
    · induction i using Nat.twoStepInduction with
      | zero =>
        rw [pow_zero, E37Q.isMultiplicative_LFunction.map_one, coeff_one_newform37]
        push_cast
        rfl
      | one =>
        rw [pow_one, LFunction_baseChange_prime curve37a1 p (not_dvd_Δ_curve37a1 hp h37)]
        exact htr p h37
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve37a1 p (not_dvd_Δ_curve37a1 hp h37) e,
          qExpansion_newform37_coeff_prime_pow_add_two hp h37 e, ← htr p h37, ← ih0, ← ih1]
        push_cast
        rfl
  have h := congrArg (fun g : ArithmeticFunction ℂ ↦ g n) key
  simpa only [intCoe_apply, a37_apply] using h

/-- **The trace input is equivalent to modularity at the level of coefficients.** -/
theorem traces_iff_coeffs37 :
    Traces37 ↔ ∀ n : ℕ, (E37Q.LFunction n : ℂ) = (qExpansion 1 newform37.toCuspForm).coeff n :=
  ⟨modularity37_of_traces, fun hmod p _ h37 ↦ by
    rw [← hmod, LFunction_baseChange_prime curve37a1 p (not_dvd_Δ_curve37a1 Fact.out h37)]⟩

/-- **S51's `Modularity37`, with `f = newform37`**, from the trace input. Its field
`LFunction37_apply_37` is now a theorem. -/
def modularity37 (htr : Traces37) : Modularity37 where
  f := newform37
  hχ := newform37_χ
  coeff n := (modularity37_of_traces htr n).symm
  LFunction37_apply_37 := LFunction_E37Q_thirtyseven

/-! ### The rank clause -/

/-- **The rank clause of BSD for 37a1, from the trace input alone**: every continuation of
`L(E, s)` to an open set containing 1 vanishes there to order exactly `1 = rank E(ℚ)`. -/
theorem analyticOrderAt_eq_finrank_37a1_of_traces (htr : Traces37) ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ E37Q.toAffine.Point := by
  have hev : F =ᶠ[nhds 1] ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁)
      ((modularity37 htr).isContinuation_eqOn hF)
  rw [analyticOrderAt_congr hev, analyticOrderAt_L_newform37, finrank_point_curve37a1,
    Nat.cast_one]

/-- The same, as S51's natural-number order: `ord_{s=1} F = 1`. -/
theorem analyticOrderNatAt_eq_one_37a1_of_traces (htr : Traces37) ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = 1 := by
  rw [(modularity37 htr).analyticOrderNatAt_eq hF h₁]
  exact analyticRank_newform37

/-! ### The witness: the traces at the good primes below 41 -/

theorem card37_two : Nat.card {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_three : Nat.card {q : ZMod 3 × ZMod 3 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 6 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_five : Nat.card {q : ZMod 5 × ZMod 5 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 7 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_seven : Nat.card {q : ZMod 7 × ZMod 7 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_eleven :
    Nat.card {q : ZMod 11 × ZMod 11 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 16 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_thirteen :
    Nat.card {q : ZMod 13 × ZMod 13 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 15 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_seventeen :
    Nat.card {q : ZMod 17 × ZMod 17 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 17 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_nineteen :
    Nat.card {q : ZMod 19 × ZMod 19 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 19 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_twentythree :
    Nat.card {q : ZMod 23 × ZMod 23 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 21 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_twentynine :
    Nat.card {q : ZMod 29 × ZMod 29 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 23 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card37_thirtyone :
    Nat.card {q : ZMod 31 × ZMod 31 // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = 35 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- One prime of the witness: `a_p(E) = p − #affine = a_p(f)` from a point count. -/
theorem trace_eq_coeff_of_card {p : ℕ} [Fact p.Prime] (hp : p < 41) {c : ℕ}
    (hc : Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1} = c)
    (h : (p : ℤ) - c = coeffs37.getD p 0) :
    ((curve37a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform37.toCuspForm).coeff p := by
  rw [frobeniusTrace_curve37a1, hc, h, qExpansion_newform37_coeff_eq40 p hp]

/-- **Witness for `Traces37`**: it holds at the eleven primes `p < 41`, `p ≠ 37`. -/
theorem traces37_below_41 (p : ℕ) [Fact p.Prime] (hp : p < 41) (h37 : p ≠ 37) :
    ((curve37a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform37.toCuspForm).coeff p := by
  have hpr : p.Prime := Fact.out
  interval_cases p <;> first
    | (norm_num at hpr; done)
    | exact absurd rfl h37
    | exact trace_eq_coeff_of_card (by norm_num) card37_two (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_three (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_five (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_seven (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_eleven (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_thirteen (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_seventeen (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_nineteen (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_twentythree (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_twentynine (by decide)
    | exact trace_eq_coeff_of_card (by norm_num) card37_thirtyone (by decide)

end TauTrack.BSDLadder.Rank37
