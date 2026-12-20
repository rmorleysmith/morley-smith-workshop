module

public import TauTrack.BSDLadder.X0FiftyThree
public import TauTrack.BSDLadder.PrimeLevelCurve

/-!
# Modularity of 53a1, and `L(53a1, s)` at `s = 1`

`E = 53a1 : y² + xy + y = x³ − x²` has discriminant `−53` and conductor 53. This file attaches
`E` to the theta newform `f₅₃ = (θ_1 − θ_2)/2 = newform53` (`Newform53.lean`).

**Theorem** (`frobeniusTrace_curve53a1_eq`, `modularity_E53Q`). `a_p(f₅₃)` is the trace of
Frobenius of `E mod p` at every prime `p`, and `aₙ(E) = aₙ(f₅₃)` for every `n`.

## The argument

The weight-20 identity `4h² = φ²·F·(4G³ − 3G²F + 2GF² + F³)` holds in `ℤ⟦q⟧` (`rel53`,
`X0FiftyThree.lean`, by a Kronecker certificate and Sturm's bound); its cubic is
`4x³ + b₂x² + 2b₄x + b₆` for `E` (`b₂ = −3`, `b₄ = 1`, `b₆ = 1`). At an odd prime `p ≠ 53`,
`PrimeLevel.frobeniusTrace_eq_coeff_of_rel` gives `a_p(E mod p) = a_p(f₅₃)`: over `ℤ_p` the
identity is the curve for `x = A/q²`, `2y + x + 1 = B/q³`, the differential `dx/(2y + x + 1)`
pulls back to `f₅₃ dq/q`, and Honda's theorem applies after the substitution
`y ↦ y − x/2` (`HondaParam.frobeniusTrace_eq_of_param_gen`; `a₁ = 1` here, unlike 37a1, 43a1 and
389a1). At `p = 2` and `p = 53` the traces are point counts.

## Main results

* `curve53a1`, `E53Q`, `Δ_curve53a1`: the integral model, its base change to `ℚ`, `Δ = −53`.
* `frobeniusTrace_curve53a1`: `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + xy + y = x³ − x²}`.
* `frobeniusTrace_curve53a1_two`, `frobeniusTrace_curve53a1_53`: `a₂(E) = −1`, and
  **`a₅₃(E) = −1`**: the cubic has 54 affine points over `𝔽₅₃` (non-split multiplicative
  reduction).
* `rel53_curve`: the weight-20 identity with the coefficients `b₂, 2b₄, b₆` of `curve53a1`.
* `frobeniusTrace_curve53a1_eq`: **Eichler–Shimura for 53a1 at every prime**.
* `modularity_E53Q`: **modularity of 53a1**: `aₙ(E) = aₙ(f₅₃)` for all `n`.
* `LFunction_E53Q_eq_halfDiff`: `aₙ(E) = (r_1(2n) − r_2(2n))/2`, representation numbers of the
  two quaternary lattices `I_1⁻¹ I_1`, `I_1⁻¹ I_2`.
* `isContinuation_eqOn_E53Q`, `analyticOrderNatAt_E53Q_eq`: every continuation of `L(E, s)` is
  `L(f₅₃, s)` on its domain; its order at `s = 1` is the analytic rank of `f₅₃`.
* `analyticOrder_odd_E53Q`, `continuation_E53Q_one_eq_zero`: **every continuation of
  `L(53a1, s)` to an open set containing `1` vanishes there, to odd order**.
* `exists_continuation_E53Q_one_eq_zero`: there is a continuation to all of `ℂ`, and it vanishes
  at `1` to odd order.

No named inputs. The equality `ord_{s=1} L(E, s) = 1` (Gross–Zagier: `L′(E, 1) ≠ 0`) is not
proved here.

## Classical links

* Eichler (1954), Shimura (1958): `a_p(f) = a_p(E)` for the curve attached to `f`; the
  parametrization `X₀(53) → E` (Mazur–Swinnerton-Dyer 1974, `[memory]`). The link reached here:
  the Eichler–Shimura congruence relation for 53a1 through Honda's theorem on formal groups
  (T. Honda, Osaka J. Math. 5 (1968), J. Math. Soc. Japan 22 (1970), `[memory]`), with the
  parametrization written by theta series of the maximal order of level 53.

Templates: `Curve43a1.lean`, `Traces43Honda.lean`, `Analytic43.lean`; general statements:
`PrimeLevelCurve.lean`, `HondaParamGeneral.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.BSDLadder.Level53

open TauTrack.BSDLadder

/-! ### The curve -/

/-- The curve 53a1, `y² + xy + y = x³ − x²`, as an integral Weierstrass model. -/
abbrev curve53a1 : WeierstrassCurve ℤ := ⟨1, -1, 1, 0, 0⟩

/-- The discriminant of 53a1 is `−53`. -/
@[simp]
theorem Δ_curve53a1 : curve53a1.Δ = -53 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- **53a1 over `ℚ`**: `y² + xy + y = x³ − x²`. -/
abbrev E53Q : WeierstrassCurve ℚ := curve53a1.baseChange ℚ

theorem curve53a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve53a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y + y = x ^ 3 - x ^ 2 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg]
  constructor <;> intro h <;> linear_combination h

instance fact_prime_53 : Fact (Nat.Prime 53) := ⟨prime_53⟩

/-- The affine points of `y² + xy + y = x³ − x²` over `ℤ/p`. -/
abbrev Pts53 (p : ℕ) : Type :=
  {q : ZMod p × ZMod p // q.2 ^ 2 + q.1 * q.2 + q.2 = q.1 ^ 3 - q.1 ^ 2}

/-- `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + xy + y = x³ − x²}`. -/
theorem frobeniusTrace_curve53a1 (p : ℕ) [Fact p.Prime] :
    (curve53a1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) - Nat.card (Pts53 p) := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve53a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem card53_two : Nat.card (Pts53 2) = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `y² + xy + y = x³ − x²` has 54 affine points over `𝔽₅₃`. -/
theorem card53_53 : Nat.card (Pts53 53) = 54 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `a₂(E) = −1`. -/
theorem frobeniusTrace_curve53a1_two :
    (curve53a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace = -1 := by
  rw [frobeniusTrace_curve53a1, card53_two]
  norm_num

/-- **`a₅₃(E) = −1`**: the reduction of 53a1 at 53 is non-split multiplicative. -/
theorem frobeniusTrace_curve53a1_53 :
    (curve53a1.map (Int.castRingHom (ZMod 53))).frobeniusTrace = -1 := by
  rw [frobeniusTrace_curve53a1, card53_53]
  norm_num

/-! ### Eichler–Shimura and modularity -/

/-- **The weight-20 identity with the coefficients of 53a1**: the cubic of `rel53` is
`4x³ + b₂x² + 2b₄x + b₆` for `curve53a1`. -/
theorem rel53_curve :
    4 * (F53 * Szpiro.Cartier.theta G53 - G53 * Szpiro.Cartier.theta F53) ^ 2 =
      phi53 ^ 2 * (F53 * (4 * G53 ^ 3 + C curve53a1.b₂ * G53 ^ 2 * F53 +
        C (2 * curve53a1.b₄) * G53 * F53 ^ 2 + C curve53a1.b₆ * F53 ^ 3)) := by
  have eb2 : curve53a1.b₂ = -3 := by norm_num [b₂]
  have eb4 : 2 * curve53a1.b₄ = 2 := by norm_num [b₄]
  have eb6 : curve53a1.b₆ = 1 := by norm_num [b₆]
  rw [eb2, eb4, eb6]
  exact rel53

theorem natAbs_Δ_curve53a1 : curve53a1.Δ.natAbs = 53 := by
  rw [Δ_curve53a1]
  rfl

/-- **Eichler–Shimura for 53a1** (Eichler 1954, Shimura 1958): the trace of Frobenius of
`y² + xy + y = x³ − x²` over `𝔽_p` is `a_p(f₅₃)` at every prime `p` (the prime 53 included), for
`f₅₃ = (θ_1 − θ_2)/2`. -/
theorem frobeniusTrace_curve53a1_eq (p : ℕ) [Fact p.Prime] :
    ((curve53a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform53.toCuspForm).coeff p :=
  PrimeLevel.frobeniusTrace_eq_coeff newform53 newform53_χ curve53a1 natAbs_Δ_curve53a1
    coeff_zero_F53 coeff_one_F53 coeff_two_F53 constantCoeff_G53 rel53_curve coeff_phi53_eq
    (by rw [frobeniusTrace_curve53a1_two, PrimeLevel.ac, qExpansion_newform53_coeff_two]; norm_num)
    (by rw [frobeniusTrace_curve53a1_53, PrimeLevel.ac, qExpansion_newform53_coeff_53]; norm_num)
    p

/-- **Modularity of 53a1**: `L(E, s) = L(f₅₃, s)` coefficient by coefficient, for
`E : y² + xy + y = x³ − x²` and `f₅₃ = (θ_1 − θ_2)/2`. -/
theorem modularity_E53Q (n : ℕ) :
    (E53Q.LFunction n : ℂ) = (qExpansion 1 newform53.toCuspForm).coeff n :=
  (PrimeLevel.coeff_eq_LFunction_of_traces newform53 newform53_χ curve53a1 natAbs_Δ_curve53a1
    (fun p _ ↦ frobeniusTrace_curve53a1_eq p) n).symm

open TauTrack.GrossZagier.PrimeLevelDuality.Level53 in
/-- **The coefficients of `L(53a1, s)` by representation numbers**:
`aₙ(E) = (r_1(2n) − r_2(2n))/2` for the quaternary lattices `I_1⁻¹ I_1` and `I_1⁻¹ I_2` of
level 53. -/
theorem LFunction_E53Q_eq_halfDiff (n : ℕ) :
    2 * E53Q.LFunction n = (g_1_1.lattice.representationNumber (2 * n) : ℤ) -
      g_1_2.lattice.representationNumber (2 * n) := by
  have h := modularity_E53Q n
  rw [qExpansion_newform53_coeff] at h
  have h' : ((2 * E53Q.LFunction n : ℤ) : ℂ) =
      (((g_1_1.lattice.representationNumber (2 * n) : ℤ) -
        g_1_2.lattice.representationNumber (2 * n) : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * h
  exact_mod_cast h'

/-! ### `L(53a1, s)` at `s = 1` -/

/-- **`L(E, s)` for 53a1 has a continuation to all of `ℂ`**: its coefficients are those of
`f₅₃` (`modularity_E53Q`), whose series has an entire extension. -/
theorem exists_isContinuationOn_univ_E53Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E53Q.LFunction) F Set.univ :=
  PrimeLevel.exists_isContinuationOn_univ newform53 E53Q modularity_E53Q

/-- Every continuation of `L(53a1, s)` agrees with `L(f₅₃, s)` on its domain. -/
theorem isContinuation_eqOn_E53Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E53Q.LFunction) F U) :
    Set.EqOn F (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform53.toCuspForm) U :=
  PrimeLevel.isContinuation_eqOn newform53 E53Q modularity_E53Q hF

/-- **The order of vanishing at `s = 1` of every continuation of `L(53a1, s)` is the analytic
rank of `f₅₃`.** -/
theorem analyticOrderNatAt_E53Q_eq {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E53Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = newform53.analyticRank (by norm_num : (0 : ℤ) < 2) :=
  PrimeLevel.analyticOrderNatAt_eq newform53 E53Q modularity_E53Q hF h₁

/-- **Every continuation of `L(53a1, s)` to an open set containing `1` vanishes there to odd
order.** -/
theorem analyticOrder_odd_E53Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E53Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    Odd (analyticOrderNatAt F 1) :=
  (PrimeLevel.continuation_odd_of_odd newform53 E53Q modularity_E53Q odd_analyticRank_newform53
    hF h₁).1

/-- **`L(53a1, 1) = 0`**: every continuation of `L(E, s)` to an open set containing `1` vanishes
at `1`. -/
theorem continuation_E53Q_one_eq_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E53Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) : F 1 = 0 :=
  (PrimeLevel.continuation_odd_of_odd newform53 E53Q modularity_E53Q odd_analyticRank_newform53
    hF h₁).2

/-- **`L(53a1, s)` has a continuation to all of `ℂ`, and it vanishes at `s = 1` to odd order.** -/
theorem exists_continuation_E53Q_one_eq_zero :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E53Q.LFunction) F Set.univ ∧ F 1 = 0 ∧
      Odd (analyticOrderNatAt F 1) := by
  obtain ⟨F, hF⟩ := exists_isContinuationOn_univ_E53Q
  exact ⟨F, hF, continuation_E53Q_one_eq_zero hF (Set.mem_univ _),
    analyticOrder_odd_E53Q hF (Set.mem_univ _)⟩

end TauTrack.BSDLadder.Level53
