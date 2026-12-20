module

public import TauTrack.BSDLadder.X0SixtyOne
public import TauTrack.BSDLadder.PrimeLevelCurve

/-!
# Modularity of 61a1, and `L(61a1, s)` at `s = 1`

`E = 61a1 : y² + xy = x³ − 2x + 1` has discriminant `−61` and conductor 61. This file attaches
`E` to the theta newform `f₆₁ = (θ_1 − θ_2)/2 = newform61` (`Newform61.lean`).

**Theorem** (`frobeniusTrace_curve61a1_eq`, `modularity_E61Q`). `a_p(f₆₁)` is the trace of
Frobenius of `E mod p` at every prime `p`, and `aₙ(E) = aₙ(f₆₁)` for every `n`.

## The argument

The weight-20 identity `4h² = φ²·F·(4G³ + G²F − 8GF² + 4F³)` holds in `ℤ⟦q⟧` (`rel61`,
`X0SixtyOne.lean`, by a Kronecker certificate and Sturm's bound); its cubic is
`4x³ + b₂x² + 2b₄x + b₆` for `E` (`b₂ = 1`, `b₄ = −4`, `b₆ = 4`). At an odd prime `p ≠ 61`,
`PrimeLevel.frobeniusTrace_eq_coeff_of_rel` gives `a_p(E mod p) = a_p(f₆₁)`: over `ℤ_p` the
identity is the curve for `x = A/q²`, `2y + x = B/q³`, the differential `dx/(2y + x)`
pulls back to `f₆₁ dq/q`, and Honda's theorem applies after the substitution
`y ↦ y − x/2 + 1/2` (`HondaParam.frobeniusTrace_eq_of_param_gen`; `a₁ = 1`, `a₃ = 0` here). At `p = 2` and `p = 61` the traces are point counts.

## Main results

* `curve61a1`, `E61Q`, `Δ_curve61a1`: the integral model, its base change to `ℚ`, `Δ = −61`.
* `frobeniusTrace_curve61a1`: `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + xy = x³ − 2x + 1}`.
* `frobeniusTrace_curve61a1_two`, `frobeniusTrace_curve61a1_61`: `a₂(E) = −1`, and
  **`a₆₁(E) = −1`**: the cubic has 62 affine points over `𝔽₆₁` (non-split multiplicative
  reduction).
* `rel61_curve`: the weight-20 identity with the coefficients `b₂, 2b₄, b₆` of `curve61a1`.
* `frobeniusTrace_curve61a1_eq`: **Eichler–Shimura for 61a1 at every prime**.
* `modularity_E61Q`: **modularity of 61a1**: `aₙ(E) = aₙ(f₆₁)` for all `n`.
* `LFunction_E61Q_eq_halfDiff`: `aₙ(E) = (r_1(2n) − r_2(2n))/2`, representation numbers of the
  two quaternary lattices `I_1⁻¹ I_1`, `I_1⁻¹ I_2`.
* `isContinuation_eqOn_E61Q`, `analyticOrderNatAt_E61Q_eq`: every continuation of `L(E, s)` is
  `L(f₆₁, s)` on its domain; its order at `s = 1` is the analytic rank of `f₆₁`.
* `analyticOrder_odd_E61Q`, `continuation_E61Q_one_eq_zero`: **every continuation of
  `L(61a1, s)` to an open set containing `1` vanishes there, to odd order**.
* `exists_continuation_E61Q_one_eq_zero`: there is a continuation to all of `ℂ`, and it vanishes
  at `1` to odd order.

No named inputs. The equality `ord_{s=1} L(E, s) = 1` (Gross–Zagier: `L′(E, 1) ≠ 0`) is not
proved here.

## Classical links

* Eichler (1954), Shimura (1958): `a_p(f) = a_p(E)` for the curve attached to `f`; the
  parametrization `X₀(61) → E` (Mazur–Swinnerton-Dyer 1974, `[memory]`). The link reached here:
  the Eichler–Shimura congruence relation for 61a1 through Honda's theorem on formal groups
  (T. Honda, Osaka J. Math. 5 (1968), J. Math. Soc. Japan 22 (1970), `[memory]`), with the
  parametrization written by theta series of the maximal order of level 61.

Templates: `Curve43a1.lean`, `Traces43Honda.lean`, `Analytic43.lean`; general statements:
`PrimeLevelCurve.lean`, `HondaParamGeneral.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.BSDLadder.Level61

open TauTrack.BSDLadder

/-! ### The curve -/

/-- The curve 61a1, `y² + xy = x³ − 2x + 1`, as an integral Weierstrass model. -/
abbrev curve61a1 : WeierstrassCurve ℤ := ⟨1, 0, 0, -2, 1⟩

/-- The discriminant of 61a1 is `−61`. -/
@[simp]
theorem Δ_curve61a1 : curve61a1.Δ = -61 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- **61a1 over `ℚ`**: `y² + xy = x³ − 2x + 1`. -/
abbrev E61Q : WeierstrassCurve ℚ := curve61a1.baseChange ℚ

theorem curve61a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve61a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y = x ^ 3 - 2 * x + 1 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

instance fact_prime_61 : Fact (Nat.Prime 61) := ⟨prime_61⟩

/-- The affine points of `y² + xy = x³ − 2x + 1` over `ℤ/p`. -/
abbrev Pts61 (p : ℕ) : Type :=
  {q : ZMod p × ZMod p // q.2 ^ 2 + q.1 * q.2 = q.1 ^ 3 - 2 * q.1 + 1}

/-- `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + xy = x³ − 2x + 1}`. -/
theorem frobeniusTrace_curve61a1 (p : ℕ) [Fact p.Prime] :
    (curve61a1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) - Nat.card (Pts61 p) := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve61a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem card61_two : Nat.card (Pts61 2) = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `y² + xy = x³ − 2x + 1` has 62 affine points over `𝔽₆₁`. -/
theorem card61_61 : Nat.card (Pts61 61) = 62 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `a₂(E) = −1`. -/
theorem frobeniusTrace_curve61a1_two :
    (curve61a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace = -1 := by
  rw [frobeniusTrace_curve61a1, card61_two]
  norm_num

/-- **`a₆₁(E) = −1`**: the reduction of 61a1 at 61 is non-split multiplicative. -/
theorem frobeniusTrace_curve61a1_61 :
    (curve61a1.map (Int.castRingHom (ZMod 61))).frobeniusTrace = -1 := by
  rw [frobeniusTrace_curve61a1, card61_61]
  norm_num

/-! ### Eichler–Shimura and modularity -/

/-- **The weight-20 identity with the coefficients of 61a1**: the cubic of `rel61` is
`4x³ + b₂x² + 2b₄x + b₆` for `curve61a1`. -/
theorem rel61_curve :
    4 * (F61 * Szpiro.Cartier.theta G61 - G61 * Szpiro.Cartier.theta F61) ^ 2 =
      phi61 ^ 2 * (F61 * (4 * G61 ^ 3 + C curve61a1.b₂ * G61 ^ 2 * F61 +
        C (2 * curve61a1.b₄) * G61 * F61 ^ 2 + C curve61a1.b₆ * F61 ^ 3)) := by
  have eb2 : curve61a1.b₂ = 1 := by norm_num [b₂]
  have eb4 : 2 * curve61a1.b₄ = -8 := by norm_num [b₄]
  have eb6 : curve61a1.b₆ = 4 := by norm_num [b₆]
  rw [eb2, eb4, eb6]
  exact rel61

theorem natAbs_Δ_curve61a1 : curve61a1.Δ.natAbs = 61 := by
  rw [Δ_curve61a1]
  rfl

/-- **Eichler–Shimura for 61a1** (Eichler 1954, Shimura 1958): the trace of Frobenius of
`y² + xy = x³ − 2x + 1` over `𝔽_p` is `a_p(f₆₁)` at every prime `p` (the prime 61 included), for
`f₆₁ = (θ_1 − θ_2)/2`. -/
theorem frobeniusTrace_curve61a1_eq (p : ℕ) [Fact p.Prime] :
    ((curve61a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform61.toCuspForm).coeff p :=
  PrimeLevel.frobeniusTrace_eq_coeff newform61 newform61_χ curve61a1 natAbs_Δ_curve61a1
    coeff_zero_F61 coeff_one_F61 coeff_two_F61 constantCoeff_G61 rel61_curve coeff_phi61_eq
    (by rw [frobeniusTrace_curve61a1_two, PrimeLevel.ac, qExpansion_newform61_coeff_two]; norm_num)
    (by rw [frobeniusTrace_curve61a1_61, PrimeLevel.ac, qExpansion_newform61_coeff_61]; norm_num)
    p

/-- **Modularity of 61a1**: `L(E, s) = L(f₆₁, s)` coefficient by coefficient, for
`E : y² + xy = x³ − 2x + 1` and `f₆₁ = (θ_1 − θ_2)/2`. -/
theorem modularity_E61Q (n : ℕ) :
    (E61Q.LFunction n : ℂ) = (qExpansion 1 newform61.toCuspForm).coeff n :=
  (PrimeLevel.coeff_eq_LFunction_of_traces newform61 newform61_χ curve61a1 natAbs_Δ_curve61a1
    (fun p _ ↦ frobeniusTrace_curve61a1_eq p) n).symm

open TauTrack.GrossZagier.PrimeLevelDuality.Level61 in
/-- **The coefficients of `L(61a1, s)` by representation numbers**:
`aₙ(E) = (r_1(2n) − r_2(2n))/2` for the quaternary lattices `I_1⁻¹ I_1` and `I_1⁻¹ I_2` of
level 61. -/
theorem LFunction_E61Q_eq_halfDiff (n : ℕ) :
    2 * E61Q.LFunction n = (g_1_1.lattice.representationNumber (2 * n) : ℤ) -
      g_1_2.lattice.representationNumber (2 * n) := by
  have h := modularity_E61Q n
  rw [qExpansion_newform61_coeff] at h
  have h' : ((2 * E61Q.LFunction n : ℤ) : ℂ) =
      (((g_1_1.lattice.representationNumber (2 * n) : ℤ) -
        g_1_2.lattice.representationNumber (2 * n) : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * h
  exact_mod_cast h'

/-! ### `L(61a1, s)` at `s = 1` -/

/-- **`L(E, s)` for 61a1 has a continuation to all of `ℂ`**: its coefficients are those of
`f₆₁` (`modularity_E61Q`), whose series has an entire extension. -/
theorem exists_isContinuationOn_univ_E61Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E61Q.LFunction) F Set.univ :=
  PrimeLevel.exists_isContinuationOn_univ newform61 E61Q modularity_E61Q

/-- Every continuation of `L(61a1, s)` agrees with `L(f₆₁, s)` on its domain. -/
theorem isContinuation_eqOn_E61Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E61Q.LFunction) F U) :
    Set.EqOn F (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform61.toCuspForm) U :=
  PrimeLevel.isContinuation_eqOn newform61 E61Q modularity_E61Q hF

/-- **The order of vanishing at `s = 1` of every continuation of `L(61a1, s)` is the analytic
rank of `f₆₁`.** -/
theorem analyticOrderNatAt_E61Q_eq {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E61Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = newform61.analyticRank (by norm_num : (0 : ℤ) < 2) :=
  PrimeLevel.analyticOrderNatAt_eq newform61 E61Q modularity_E61Q hF h₁

/-- **Every continuation of `L(61a1, s)` to an open set containing `1` vanishes there to odd
order.** -/
theorem analyticOrder_odd_E61Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E61Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    Odd (analyticOrderNatAt F 1) :=
  (PrimeLevel.continuation_odd_of_odd newform61 E61Q modularity_E61Q odd_analyticRank_newform61
    hF h₁).1

/-- **`L(61a1, 1) = 0`**: every continuation of `L(E, s)` to an open set containing `1` vanishes
at `1`. -/
theorem continuation_E61Q_one_eq_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E61Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) : F 1 = 0 :=
  (PrimeLevel.continuation_odd_of_odd newform61 E61Q modularity_E61Q odd_analyticRank_newform61
    hF h₁).2

/-- **`L(61a1, s)` has a continuation to all of `ℂ`, and it vanishes at `s = 1` to odd order.** -/
theorem exists_continuation_E61Q_one_eq_zero :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E61Q.LFunction) F Set.univ ∧ F 1 = 0 ∧
      Odd (analyticOrderNatAt F 1) := by
  obtain ⟨F, hF⟩ := exists_isContinuationOn_univ_E61Q
  exact ⟨F, hF, continuation_E61Q_one_eq_zero hF (Set.mem_univ _),
    analyticOrder_odd_E61Q hF (Set.mem_univ _)⟩

end TauTrack.BSDLadder.Level61
