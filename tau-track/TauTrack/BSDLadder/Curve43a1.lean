module

public import TauTrack.BSDLadder.Newform43
public import TauTrack.S56.EulerCoeffBad
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauTrack.BSDLadder.Newform43
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# The curve 43a1, its Euler factors, and modularity from the traces

`E = 43a1 : y² + y = x³ + x²` has discriminant `−43` and conductor 43. This file connects `E`
with the theta newform `f₄₃ = newform43` (`Newform43.lean`), as `Rank37Clause.lean` does for 37a1.

* `curve43a1`, `E43Q`, `Δ_curve43a1`: the integral model, its base change to `ℚ`, `Δ = −43`.
* `frobeniusTrace_curve43a1`: `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + y = x³ + x²}`.
* `frobeniusTrace_curve43a1_two`, `frobeniusTrace_curve43a1_43`: `a₂(E) = −2`, and
  **`a₄₃(E) = −1`**: the cubic has 44 affine points over `𝔽₄₃` (non-split multiplicative
  reduction).
* `LFunction_E43Q_43_pow`: `a(43ᵉ) = (−1)ᵉ` for `E` (S56's bad-prime Euler factor).
* `coeff_prime_pow_add_two`, `coeff_43_pow`, `isMultiplicative_a43`: the Hecke relations of
  `f₄₃` at every prime (TauCeti's full eigenform attached to a newform).
* `Traces43`: the statement `a_p(E) = a_p(f₄₃)` for every prime `p ≠ 43`.
* `coeff_eq_LFunction_of_traces`: **`Traces43 →` modularity**, `aₙ(f₄₃) = aₙ(E)` for every `n`.
* `traces43_two`: the statement at `p = 2`.

`Traces43` is proved in `Traces43Honda.lean` (`traces43`).

Classical sources: M. Eichler, Arch. Math. 5 (1954); G. Shimura, J. Math. Soc. Japan 10 (1958)
(`[memory]`). Template: `Rank37Clause.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti HeckeRing.GL2 ArithmeticFunction Filter

noncomputable section

namespace TauTrack.BSDLadder.Curve43

open TauTrack.S56 TauTrack.BSDLadder.Newform43 TauTrack.BSDLadder.X0FortyThree

/-! ### The curve -/

/-- The curve 43a1, `y² + y = x³ + x²`, as an integral Weierstrass model. -/
abbrev curve43a1 : WeierstrassCurve ℤ := ⟨0, 1, 1, 0, 0⟩

/-- The discriminant of 43a1 is `−43`. -/
@[simp]
theorem Δ_curve43a1 : curve43a1.Δ = -43 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- 43a1 is an elliptic curve over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurve43a1 {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curve43a1.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve43a1, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-43 : ℚ) (by norm_num)).map _

/-- **43a1 over `ℚ`**: `y² + y = x³ + x²`. -/
abbrev E43Q : WeierstrassCurve ℚ := curve43a1.baseChange ℚ

theorem curve43a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve43a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 + x ^ 2 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one]
  constructor <;> intro h <;> linear_combination h

instance fact_prime_43 : Fact (Nat.Prime 43) := ⟨prime_43⟩

/-- The affine points of `y² + y = x³ + x²` over `ℤ/p`. -/
abbrev Pts43 (p : ℕ) : Type :=
  {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2}

/-- `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + y = x³ + x²}`. -/
theorem frobeniusTrace_curve43a1 (p : ℕ) [Fact p.Prime] :
    (curve43a1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) - Nat.card (Pts43 p) := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve43a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem card43_two : Nat.card (Pts43 2) = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `y² + y = x³ + x²` has 44 affine points over `𝔽₄₃`. -/
theorem card43_43 : Nat.card (Pts43 43) = 44 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `a₂(E) = −2`. -/
theorem frobeniusTrace_curve43a1_two :
    (curve43a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace = -2 := by
  rw [frobeniusTrace_curve43a1, card43_two]
  norm_num

/-- **`a₄₃(E) = −1`**: the reduction of 43a1 at 43 is non-split multiplicative. -/
theorem frobeniusTrace_curve43a1_43 :
    (curve43a1.map (Int.castRingHom (ZMod 43))).frobeniusTrace = -1 := by
  rw [frobeniusTrace_curve43a1, card43_43]
  norm_num

theorem not_dvd_Δ_curve43a1 {p : ℕ} (hp : p.Prime) (h43 : p ≠ 43) :
    ¬ (p : ℤ) ∣ curve43a1.Δ := by
  rw [Δ_curve43a1]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp prime_43 h43 (by norm_num)

/-- **`a(43ᵉ) = (−1)ᵉ` for 43a1**: the Euler factor at 43 is `1/(1 + 43^{−s})`. -/
theorem LFunction_E43Q_43_pow (e : ℕ) : E43Q.LFunction (43 ^ e) = (-1) ^ e := by
  rw [LFunction_baseChange_prime_pow_of_dvd curve43a1 43 (by rw [Δ_curve43a1]; norm_num)
    (by rw [Δ_curve43a1]; norm_num) e, frobeniusTrace_curve43a1_43]

/-- `a₄₃(E) = −1`. -/
theorem LFunction_E43Q_43 : E43Q.LFunction 43 = -1 := by
  simpa using LFunction_E43Q_43_pow 1

/-- At every prime, `a_p(E)` is the trace of Frobenius of `E mod p`. -/
theorem LFunction_E43Q_prime_eq_trace (p : ℕ) [Fact p.Prime] :
    E43Q.LFunction p = (curve43a1.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  by_cases h : p = 43
  · subst h
    rw [LFunction_E43Q_43, frobeniusTrace_curve43a1_43]
  · exact LFunction_baseChange_prime curve43a1 p (not_dvd_Δ_curve43a1 Fact.out h)

/-! ### The Hecke relations of `f₄₃` at every prime -/

/-- `aₙ(f₄₃)`. -/
abbrev a43c (n : ℕ) : ℂ := (qExpansion 1 newform43.toCuspForm).coeff n

theorem a43c_zero : a43c 0 = 0 := by
  rw [a43c, qExpansion_newform43_coeff_eq 0 (by norm_num)]
  simp [an43]

theorem a43c_one : a43c 1 = 1 := newform43.toEigenform_qExpansion_coeff_one

/-- The coefficients of `f₄₃`, as an arithmetic function. -/
def a43 : ArithmeticFunction ℂ := ⟨a43c, a43c_zero⟩

theorem a43_apply (n : ℕ) : a43 n = (qExpansion 1 newform43.toCuspForm).coeff n := rfl

theorem a43c_mul_coprime {m n : ℕ} (h : m.Coprime n) : a43c (m * n) = a43c m * a43c n := by
  have hm := newform43.toEigenform.qExpansion_coeff_mul
    newform43.toEigenform_qExpansion_coeff_one h
  simp only [Newform.toEigenform_toCuspForm] at hm
  exact hm

theorem isMultiplicative_a43 : a43.IsMultiplicative :=
  ⟨a43c_one, fun {_ _} hmn ↦ a43c_mul_coprime hmn⟩

/-- The trivial character of `(ℤ/43)ˣ`, extended by zero, at an integer prime to 43. -/
theorem ofUnitHom_one_apply_of_coprime {p : ℕ} (hp : Nat.Coprime p 43) :
    (MulChar.ofUnitHom (1 : (ZMod 43)ˣ →* ℂˣ) : DirichletCharacter ℂ 43) p = 1 := by
  rw [← ZMod.coe_unitOfCoprime p hp, MulChar.ofUnitHom_coe]
  simp

theorem ofUnitHom_one_apply_43 :
    (MulChar.ofUnitHom (1 : (ZMod 43)ˣ →* ℂˣ) : DirichletCharacter ℂ 43) (43 : ℕ) = 0 := by
  refine MulChar.map_nonunit _ ?_
  rw [ZMod.natCast_self]
  exact not_isUnit_zero

/-- **`a_{p^{e+2}} = a_p a_{p^{e+1}} − p a_{p^e}`** for `f₄₃` at a prime `p ≠ 43`. -/
theorem coeff_prime_pow_add_two {p : ℕ} (hp : p.Prime) (h43 : p ≠ 43) (e : ℕ) :
    a43c (p ^ (e + 2)) = a43c p * a43c (p ^ (e + 1)) - p * a43c (p ^ e) := by
  have h := newform43.toEigenform.qExpansion_coeff_prime_pow_add_two
    newform43.toEigenform_qExpansion_coeff_one hp e
  have hc : Nat.Coprime p 43 := (Nat.coprime_primes hp prime_43).2 h43
  simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, newform43_χ] at h
  rw [a43c, h, ofUnitHom_one_apply_of_coprime hc]
  norm_num

/-- **`a(43ᵉ) = (−1)ᵉ` for `f₄₃`**, from `U₄₃ f = a₄₃ f` and `a₄₃ = −1`. -/
theorem coeff_43_pow (e : ℕ) : a43c (43 ^ e) = (-1) ^ e := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using qExpansion_newform43_coeff_43
  | more e ih0 ih1 =>
    have h := newform43.toEigenform.qExpansion_coeff_prime_pow_add_two
      newform43.toEigenform_qExpansion_coeff_one prime_43 e
    simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, newform43_χ] at h
    rw [a43c, h, ofUnitHom_one_apply_43]
    change a43c 43 * a43c (43 ^ (e + 1)) - _ = _
    rw [ih1, show a43c 43 = -1 from qExpansion_newform43_coeff_43]
    ring

/-! ### Modularity from the traces -/

/-- **The trace statement**: `a_p(E) = a_p(f₄₃)` for every prime `p ≠ 43` (Eichler–Shimura). It is
proved in `Traces43Honda.lean`. -/
def Traces43 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 43 →
    ((curve43a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform43.toCuspForm).coeff p

/-- **Modularity of 43a1 from the traces at the good primes**: the coefficients of
`f₄₃ = (θ_2 − θ_3)/2` are the Dirichlet coefficients of `L(E, s)`. -/
theorem coeff_eq_LFunction_of_traces (htr : Traces43) (n : ℕ) :
    (qExpansion 1 newform43.toCuspForm).coeff n = (E43Q.LFunction n : ℂ) := by
  have key : (E43Q.LFunction : ArithmeticFunction ℂ) = a43 := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ E43Q.isMultiplicative_LFunction.intCast _
      isMultiplicative_a43]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    rw [intCoe_apply, a43_apply]
    by_cases h43 : p = 43
    · subst h43
      rw [LFunction_E43Q_43_pow]
      change _ = a43c (43 ^ i)
      rw [coeff_43_pow]
      push_cast
      rfl
    · induction i using Nat.twoStepInduction with
      | zero =>
        rw [pow_zero, E43Q.isMultiplicative_LFunction.map_one]
        change _ = a43c 1
        rw [a43c_one]
        push_cast
        rfl
      | one =>
        rw [pow_one, LFunction_baseChange_prime curve43a1 p (not_dvd_Δ_curve43a1 hp h43)]
        exact htr p h43
      | more e ih0 ih1 =>
        have hrec := coeff_prime_pow_add_two hp h43 e
        simp only [a43c] at hrec
        rw [LFunction_baseChange_prime_pow_add_two curve43a1 p (not_dvd_Δ_curve43a1 hp h43) e,
          hrec, ← htr p h43, ← ih0, ← ih1]
        push_cast
        rfl
  have h := congrArg (fun g : ArithmeticFunction ℂ ↦ g n) key
  simp only [intCoe_apply, a43_apply] at h
  exact h.symm

/-- The trace statement at `p = 2`: `a₂(E) = −2 = a₂(f₄₃)`. -/
theorem traces43_two :
    ((curve43a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform43.toCuspForm).coeff 2 := by
  rw [frobeniusTrace_curve43a1_two, qExpansion_newform43_coeff_two]
  norm_num

end TauTrack.BSDLadder.Curve43
