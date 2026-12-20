module

public import TauTrack.S75.MixedLadder
public import TauTrack.Zeta12.H2FunRho
public import TauTrack.Dedekind.Twelve

/-!
# The cross term `H¹(E_i) ⊗ H¹(E_ρ)` and `L(H²(E_i × E_ρ), s)`

S67 (`Zeta12/MixedProduct.lean`) computed Frobenius on `H¹(E_i) ⊗ H¹(E_ρ)` at every prime `p ≥ 5`:
`det(1 − X·Frob_p) = mixedTensorCharPoly a_p b_p p = ∏ (1 − αᵢβⱼX)` with `a_p = a_p(E_i)` (32a) and
`b_p = a_p(E_ρ)` (27a3). Here these local factors are glued into a Dirichlet series, and
`L(H²(E_i × E_ρ), s)` is split as `ζ(s − 1)² · L(H¹ ⊗ H¹, s)`.

## Formal: the Euler product

* `crossFun`: **the arithmetic function whose Bell series at `p ≥ 5` is `det(1 − X·Frob_p)⁻¹` on
  `H¹(E_i) ⊗ H¹(E_ρ)`** (`bell_crossFun_mul`), and `1` at `p = 2, 3` (`bell_crossFun_two`,
  `bell_crossFun_three`): Mathlib's Euler product of the local series. It is multiplicative
  (`crossFun_isMultiplicative`), with `c(p) = a_p b_p` (`crossFun_prime`); by S67 this vanishes
  unless `p ≡ 1 (mod 12)` (`crossFun_prime_eq_zero`).
* `h2MixedFun = id * id * crossFun`: **at every `p ≥ 5` its Bell series inverts S67's Künneth
  polynomial `h2Mixed = (1 − pX)² · mixedTensorCharPoly`** (`bell_h2MixedFun_mul`), and at `2`, `3`
  it is `(1 − pX)^{−2}`.

The bad factors are `1`: `E_i` has additive, potentially good reduction at `2` and `E_ρ` at `3`,
so inertia has no invariants on `H¹(E_i) ⊗ H¹(E_ρ)` at either prime.

## Analytic: the named input

`L(H¹(E_i) ⊗ H¹(E_ρ), s)` is induced from a Hecke character of `ℚ(ζ₁₂)` (Mackey: the two `H¹`
are induced from `ψ_i` on `ℚ(i)` and `ψ_ρ` on `ℚ(ρ)`, and `ℚ(i)ℚ(ρ) = ℚ(ζ₁₂)`), equivalently it is
the Rankin–Selberg `L(f₃₂ ⊗ f₂₇, s)`. So it continues to `ℂ` (Hecke 1920; Rankin 1939) and does
not vanish on the edge `Re s = 2` of absolute convergence. This is not formalised: it is the named
input `ContinuesToTwo crossFunC`, *a function `L` equal to the Dirichlet series on `Re s > 2`,
continuous at `2` and nonzero there*.

* `continuesToTwo_cRho`: **witness for the shape**. The same statement holds, proved, for the
  transcendental factor `L(η(3z)²η(9z)²Θ_{A₂}(3z), s)` of `E_ρ × E_ρ` (`LSeries_cRho_eq_L`,
  `CuspForm.differentiable_L`, `L_eta27HexForm_two_ne_zero`).
* `hasPoleOfOrder_LH2Mixed`: given the input, **`LH2Mixed(s) = ζ(s − 1)² L(H¹ ⊗ H¹, s)` has a pole
  of order exactly `2` at `s = 2`**.
* `hasPoleOfOrder_LH2MixedTwelve`: over `K = ℚ(ζ₁₂)` the cross term restricts to the four
  conjugates of one Hecke character, so `L(H²/K, s) = ζ_K(s − 1)² L(H¹ ⊗ H¹, s)⁴` (Artin
  formalism, not formalised); with `ζ_K = ζ L(χ₋₄) L(χ₋₃) L(χ₁₂)` (`dedekindZeta_twelve`) **this
  shape again has a pole of order exactly `2`**.

The route to discharge the input is S69's: there `L(ψ) = L(f₁ ⊗ f₂)` over the ideals of `ℤ[ζ₁₂]`
was continued by Rankin–Selberg unfolding at level `144`. Here the pair is `(f₃₂, f₂₇)`, level
`864`, characters `ψ_i ∘ N_{K/ℚ(i)}` and `ψ_ρ ∘ N_{K/ℚ(ρ)}` (`S69/HeckeSplit.lean` has the two norm
maps in coordinates).
-/

@[expose] public section

open Polynomial ArithmeticFunction

namespace TauTrack.HodgeRho

open TauTrack TauTrack.S41 TauTrack.S54 TauTrack.S56 TauTrack.S62 TauTrack.Zeta12

/-! ### The local factors -/

theorem coeff_zero_mixedTensorCharPoly (a b d : ℤ) : (mixedTensorCharPoly a b d).coeff 0 = 1 := by
  simp [mixedTensorCharPoly]

theorem coeff_one_mixedTensorCharPoly (a b d : ℤ) :
    (mixedTensorCharPoly a b d).coeff 1 = -(a * b) := by
  rw [mixedTensorCharPoly]
  simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X]
  norm_num

/-- **`det(1 − X·Frob_p | H¹(E_i) ⊗ H¹(E_ρ))`**, S67's `mixedTensorCharPoly a_p b_p p`. -/
noncomputable def crossPoly (p : ℕ) [Fact p.Prime] : ℤ[X] :=
  mixedTensorCharPoly (curve32 (ZMod p)).frobeniusTrace (curve27 (ZMod p)).frobeniusTrace (p : ℤ)

theorem constantCoeff_crossPoly (p : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff (crossPoly p : PowerSeries ℤ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, crossPoly,
    coeff_zero_mixedTensorCharPoly]

/-- The local series: `det(1 − X·Frob_p)⁻¹` at `p ≥ 5`, `1` at `p = 2, 3`. -/
noncomputable def crossBell (q : Nat.Primes) : PowerSeries ℤ :=
  haveI : Fact (q : ℕ).Prime := ⟨q.prop⟩
  if 5 ≤ (q : ℕ) then PowerSeries.invOfUnit (crossPoly q : PowerSeries ℤ) 1 else 1

theorem constantCoeff_crossBell (q : Nat.Primes) : PowerSeries.constantCoeff (crossBell q) = 1 := by
  unfold crossBell
  split_ifs
  · rw [PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]
  · exact map_one _

/-! ### The Euler product -/

/-- **The coefficients of `L(H¹(E_i) ⊗ H¹(E_ρ), s)`**: the Euler product of the local series. -/
noncomputable def crossFun : ArithmeticFunction ℤ :=
  eulerProduct fun q : Nat.Primes => ofPowerSeries q (crossBell q)

theorem crossFun_isMultiplicative : crossFun.IsMultiplicative :=
  isMultiplicative_eulerProduct_ofPowerSeries _ constantCoeff_crossBell

theorem bell_crossFun (q : Nat.Primes) : TauTrack.bell q crossFun = crossBell q :=
  bell_eulerProduct _ constantCoeff_crossBell q

/-- **At `p ≥ 5` the Bell series of `crossFun` is `det(1 − X·Frob_p | H¹(E_i) ⊗ H¹(E_ρ))⁻¹`.** -/
theorem bell_crossFun_mul (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    TauTrack.bell p crossFun * (crossPoly p : PowerSeries ℤ) = 1 := by
  have h := bell_crossFun ⟨p, hp.out⟩
  simp only [crossBell, h5, ↓reduceIte] at h
  rw [h, mul_comm]
  exact PowerSeries.mul_invOfUnit _ _ (by rw [constantCoeff_crossPoly, Units.val_one])

theorem bell_crossFun_of_lt (p : ℕ) [hp : Fact p.Prime] (h5 : p < 5) :
    TauTrack.bell p crossFun = 1 := by
  have h := bell_crossFun ⟨p, hp.out⟩
  simp only [crossBell, show ¬ 5 ≤ p by omega, ↓reduceIte] at h
  exact h

theorem bell_crossFun_two : TauTrack.bell 2 crossFun = 1 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  bell_crossFun_of_lt 2 (by norm_num)

theorem bell_crossFun_three : TauTrack.bell 3 crossFun = 1 :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  bell_crossFun_of_lt 3 (by norm_num)

/-- **No contribution from `2` and `3`**: `c(2^{k+1}) = c(3^{k+1}) = 0`. -/
theorem crossFun_bad_pow (k : ℕ) : crossFun (2 ^ (k + 1)) = 0 ∧ crossFun (3 ^ (k + 1)) = 0 := by
  constructor
  · have h := congrArg (PowerSeries.coeff (k + 1)) bell_crossFun_two
    rwa [coeff_bell, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at h
  · have h := congrArg (PowerSeries.coeff (k + 1)) bell_crossFun_three
    rwa [coeff_bell, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at h

/-- **`c(p) = a_p(E_i) a_p(E_ρ)`**, the trace of Frobenius on `H¹(E_i) ⊗ H¹(E_ρ)`. -/
theorem crossFun_prime (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) :
    crossFun p = (curve32 (ZMod p)).frobeniusTrace * (curve27 (ZMod p)).frobeniusTrace := by
  have h := congrArg (PowerSeries.coeff 1) (bell_crossFun_mul p h5)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton] at h
  simp only [coeff_bell, Polynomial.coeff_coe, crossPoly, coeff_zero_mixedTensorCharPoly,
    coeff_one_mixedTensorCharPoly, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, pow_zero,
    zero_add, pow_one, crossFun_isMultiplicative.map_one] at h
  linarith

/-- **The trace of the cross term lives on `p ≡ 1 (mod 12)`** (S67's `trace_mul_eq_zero`). -/
theorem crossFun_prime_eq_zero (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (h : p % 12 ≠ 1) :
    crossFun p = 0 := by
  rw [crossFun_prime p h5]
  exact trace_mul_eq_zero p h

/-! ### `L(H²(E_i × E_ρ), s)` as a Dirichlet series -/

/-- **The coefficients of `L(H²(E_i × E_ρ), s)`**: `ζ(s − 1)²` (the classes `E × 0`, `0 × E`)
times the cross term. -/
noncomputable def h2MixedFun : ArithmeticFunction ℤ := idA * idA * crossFun

theorem h2MixedFun_isMultiplicative : h2MixedFun.IsMultiplicative :=
  (idA_isMultiplicative.mul idA_isMultiplicative).mul crossFun_isMultiplicative

/-- **At every `p ≥ 5` the Bell series of `h2MixedFun` inverts S67's Künneth polynomial**
`h2Mixed a_p b_p p = det(1 − X·Frob_p | H²(E_i × E_ρ))`. -/
theorem bell_h2MixedFun_mul (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    TauTrack.bell p h2MixedFun * ((h2Mixed (curve32 (ZMod p)).frobeniusTrace
      (curve27 (ZMod p)).frobeniusTrace (p : ℤ) : ℤ[X]) : PowerSeries ℤ) = 1 := by
  have hid := bell_idA p
  rw [heckePoly_zero] at hid
  have hc := bell_crossFun_mul p h5
  rw [h2Mixed, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, h2MixedFun, bell_mul hp.out,
    bell_mul hp.out]
  rw [crossPoly] at hc
  calc _ = (TauTrack.bell p idA * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X)) *
        (TauTrack.bell p idA * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X)) *
          (TauTrack.bell p crossFun * ((mixedTensorCharPoly (curve32 (ZMod p)).frobeniusTrace
            (curve27 (ZMod p)).frobeniusTrace (p : ℤ) : ℤ[X]) : PowerSeries ℤ)) := by ring
    _ = 1 := by rw [hid, hc, one_mul, one_mul]

/-- At `2` and `3` the Bell series of `h2MixedFun` is `(1 − pX)^{−2}`. -/
theorem bell_h2MixedFun_bad (p : ℕ) [hp : Fact p.Prime] (h5 : p < 5) :
    TauTrack.bell p h2MixedFun * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X) ^ 2 = 1 := by
  have hid := bell_idA p
  rw [heckePoly_zero] at hid
  rw [h2MixedFun, bell_mul hp.out, bell_mul hp.out, bell_crossFun_of_lt p h5, mul_one, sq]
  calc _ = (TauTrack.bell p idA * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X)) *
        (TauTrack.bell p idA * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X)) := by ring
    _ = 1 := by rw [hid, one_mul]

/-! ### The analytic input -/

/-- `c(n)` over `ℂ`. -/
noncomputable def crossFunC (n : ℕ) : ℂ := ((crossFun n : ℤ) : ℂ)

/-- **Finite and nonzero at `s = 2`**: a function `L` equal to the Dirichlet series `Σ c(n)n^{−s}`
on `Re s > 2`, continuous at `s = 2`, with `L(2) ≠ 0`. For the cross term `c = crossFunC` this
is the named input of this file (Hecke, Rankin; not formalised). -/
structure ContinuesToTwo (c : ℕ → ℂ) where
  /-- The continuation. -/
  L : ℂ → ℂ
  eq_LSeries : ∀ s : ℂ, 2 < s.re → L s = LSeries c s
  continuousAt : ContinuousAt L 2
  ne_zero : L 2 ≠ 0

/-- **Witness for the shape of the input**: it holds for the transcendental factor of
`L(H²(E_ρ × E_ρ), s)`, the weight-`3` CM form `η(3z)²η(9z)²Θ_{A₂}(3z)`. -/
noncomputable def continuesToTwo_cRho : ContinuesToTwo cRhoC where
  L := ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm
  eq_LSeries _ hs := (LSeries_cRho_eq_L hs).symm
  continuousAt := (CuspForm.differentiable_L _ eta27HexForm).continuous.continuousAt
  ne_zero := L_eta27HexForm_two_ne_zero

/-- **`L(H²(E_i × E_ρ), s) = ζ(s − 1)² L(H¹(E_i) ⊗ H¹(E_ρ), s)`**, with the cross term continued
by the named input. -/
noncomputable def LH2Mixed (Lc : ContinuesToTwo crossFunC) (s : ℂ) : ℂ :=
  riemannZeta (s - 1) ^ 2 * Lc.L s

/-- **The pole of `L(H²(E_i × E_ρ), s)` at `s = 2` has order exactly `2`.** -/
theorem hasPoleOfOrder_LH2Mixed (Lc : ContinuesToTwo crossFunC) :
    HasPoleOfOrder (LH2Mixed Lc) 2 2 := by
  have e : (1 : ℂ) + 1 = 2 := by norm_num
  have h := hasPoleOfOrder_zeta_sub_pow_mul (G := Lc.L) (w := 1) (by rw [e]; exact Lc.continuousAt)
    (by rw [e]; exact Lc.ne_zero) 2
  rw [e] at h
  exact h

/-! ### Over `ℚ(ζ₁₂)` -/

theorem chiTwelve_ne_one : chiTwelve ≠ 1 := by
  intro h
  have hu : IsUnit ((5 : ℕ) : ZMod 12) := (ZMod.isUnit_iff_coprime 5 12).mpr (by norm_num)
  have h5 : chiTwelve ((5 : ℕ) : ZMod 12) = -1 := by
    rw [chiTwelve_of_coprime (by norm_num), chiFour_of_mod_four_eq_one (by norm_num),
      chiThree_of_mod_three_eq_two (by norm_num)]
    ring
  rw [h, MulChar.one_apply hu] at h5
  norm_num at h5

/-- **The shape of `L(H²(E_i × E_ρ)/ℚ(ζ₁₂), s)`**: `ζ_K(s − 1)² L(H¹ ⊗ H¹, s)⁴` with
`ζ_K = ζ L(χ₋₄) L(χ₋₃) L(χ₁₂)` has a pole of order exactly `2` at `s = 2`; on `Re s > 2` the first
factor is Mathlib's Dedekind zeta of `ℚ(ζ₁₂)`. -/
theorem hasPoleOfOrder_LH2MixedTwelve (Lc : ContinuesToTwo crossFunC) (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {12} ℚ K] :
    HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiFour.LFunction (s - 1) *
      chiThree.LFunction (s - 1) * chiTwelve.LFunction (s - 1)) ^ 2 * Lc.L s ^ 4) 2 2 ∧
      ∀ s : ℂ, 2 < s.re → NumberField.dedekindZeta K (s - 1) = riemannZeta (s - 1) *
        chiFour.LFunction (s - 1) * chiThree.LFunction (s - 1) * chiTwelve.LFunction (s - 1) := by
  refine ⟨?_, fun s hs ↦ dedekindZeta_twelve K (by rw [Complex.sub_re, Complex.one_re]; linarith)⟩
  have e : (1 : ℂ) + 1 = 2 := by norm_num
  have h4 : chiFour ≠ 1 := fun h ↦ by
    have := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ ((3 : ℕ) : ZMod 4)) h
    rw [chiFour_of_mod_four_eq_three (by norm_num),
      MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 4).mpr (by norm_num))] at this
    norm_num at this
  have h3 : chiThree ≠ 1 := fun h ↦ by
    have := congrArg (fun χ : DirichletCharacter ℂ 3 ↦ χ ((2 : ℕ) : ZMod 3)) h
    rw [chiThree_of_mod_three_eq_two (by norm_num),
      MulChar.one_apply ((ZMod.isUnit_iff_coprime 2 3).mpr (by norm_num))] at this
    norm_num at this
  set G : ℂ → ℂ := fun s ↦ (chiFour.LFunction (s - 1) * chiThree.LFunction (s - 1) *
    chiTwelve.LFunction (s - 1)) ^ 2 * Lc.L s ^ 4 with hG
  have hshift {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
      ContinuousAt (fun s ↦ χ.LFunction (s - 1)) 2 :=
    ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      (continuous_sub_right 1)).continuousAt
  have hGc : ContinuousAt G (1 + 1) := by
    rw [e]
    exact ((((hshift h4).mul (hshift h3)).mul (hshift chiTwelve_ne_one)).pow 2).mul
      (Lc.continuousAt.pow 4)
  have hG0 : G (1 + 1) ≠ 0 := by
    rw [e, hG]
    simp only
    norm_num only
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero
      (DirichletCharacter.LFunction_apply_one_ne_zero h4)
      (DirichletCharacter.LFunction_apply_one_ne_zero h3))
      (DirichletCharacter.LFunction_apply_one_ne_zero chiTwelve_ne_one)))
      (pow_ne_zero _ Lc.ne_zero)
  have h := hasPoleOfOrder_zeta_sub_pow_mul hGc hG0 2
  rw [e] at h
  convert h using 2 with s
  rw [hG]
  ring

end TauTrack.HodgeRho
