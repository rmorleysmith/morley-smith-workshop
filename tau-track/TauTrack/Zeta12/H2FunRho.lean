module

public import TauTrack.Zeta12.IdealSumRho
public import TauTrack.Hub.LocalRHBound
public import TauTrack.Dedekind.Twelve
public import TauTrack.S62.WeilFrobenius
public import TauTrack.S56.RungMultiplicativeRho

/-!
# The Hasse–Weil gluing of `L(H²(E_ρ × E_ρ), s)` at every `n`

`S62/H2Package.lean` glues `L(H²(E_i × E_i), s)` as a Dirichlet series: an arithmetic function
`h2Fun` whose Bell series at each prime is the local zeta of `H²`, and whose Dirichlet series is
`ζ(s − 1)³ L(χ₋₄, s − 1) L(η(4z)⁶, s)` on `Re s > 2`. `Zeta12/TatePoleRho.lean` *defined*
`LH2Rho` as the analogous product for `E_ρ : y² + y = x³` and left the Dirichlet-series identity
out (its lines 34–36). Here it is.

## Formal: the Euler product

* `chi3Z`, `chi3IdA`: `χ₋₃(n)` and `n ↦ χ₋₃(n)·n` with integer values; `chiThree_natCast_eq`,
  `legendreSym_three_eq_chi3Z` match them with the corpus's `chiThree` and with `legendreSym 3`.
* `cRho`: the coefficients `c(n)` of `η(3z)²η(9z)²Θ_{A₂}(3z)`. Multiplicative, with the Hecke
  recursion of weight 3 and character `χ₋₃`, from the second rung of the ladder at `ρ`
  (`rung_two`, `RungMultiplicativeRho.lean`): `cRho_isMultiplicative`, `bell_cRho`.
* `h2FunRho = id³ * (χ₋₃·id) * c`, and **`bell_h2FunRho_mul_h2CharPoly`: at every prime `p ≠ 3`
  the Bell series of `h2FunRho` is `det(1 − X·Frob_p | H²(E_ρ × E_ρ))⁻¹`**, with the Künneth
  polynomial of `GaloisRho.lean` (`h2CharPoly_curve27`); at `3` it is `(1 − 3X)^{−3}`
  (`bell_h2FunRho_three`).

## Analytic

* `abs_cRho_prime_pow`: `|c(pᵉ)| ≤ (e + 1)pᵉ`. At a split prime this is local RH for the factor
  `1 − c_pX + p²X²` (`c_p = a_p² − 2p` and Hasse's `a_p² ≤ 4p`) through
  `Hub.abs_le_of_heckeRecur`; at an inert prime `c(p^{2k}) = p^{2k}`.
* `cRhoC_summable`: `Σ c(n) n^{−s}` converges absolutely on `Re s > 2`;
  `LSeries_cRho_eq_L`: it is Mathlib's `L(η(3z)²η(9z)²Θ_{A₂}(3z), s)` there (equal on
  `Re s > 5/2` by `IdealSumRho.lean`, then by analytic continuation on the connected half-plane).
* `LSeries_h2FunRho`, **`LSeries_h2FunRho_eq_LH2Rho`: `L(h2FunRho, s) = LH2Rho(s)
  = ζ(s − 1)³ L(χ₋₃, s − 1) L(η(3z)²η(9z)²Θ_{A₂}(3z), s)` on `Re s > 2`.**

So `hasPoleOfOrder_LH2Rho` is now a statement about the continuation of the Dirichlet series
whose Euler factors are the local zetas of `H²(E_ρ × E_ρ)` away from `3`. As in S62, the
`H²` meaning of `h2CharPoly` is Künneth by hand; no étale cohomology is formalised.

Credits: Hecke (the CM form and its Euler product), Deuring (the zeta of a CM curve). S75, task
T2.3 (`docs/ZETA-TATE-CONSOLIDATION.md`).
-/

@[expose] public section

open Polynomial ArithmeticFunction PowerSeries

namespace TauTrack.Zeta12

open TauTrack TauTrack.S41 TauTrack.S54 TauTrack.S56 TauTrack.S62

/-! ### `χ₋₃` with integer values -/

/-- `χ₋₃(n) = (n/3)`: `1`, `−1`, `0` for `n ≡ 1, 2, 0 (mod 3)`. -/
def chi3Z (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

theorem chi3Z_mul (m n : ℕ) : chi3Z (m * n) = chi3Z m * chi3Z n := by
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> rcases hn with hn | hn | hn <;>
    simp [chi3Z, Nat.mul_mod, hm, hn]

theorem chi3Z_one : chi3Z 1 = 1 := by simp [chi3Z]

theorem chi3Z_sq_mul_self (n : ℕ) : chi3Z n ^ 3 = chi3Z n := by
  unfold chi3Z
  split_ifs <;> norm_num

theorem chiThree_natCast_eq (n : ℕ) : chiThree (n : ZMod 3) = (chi3Z n : ℂ) := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · rw [chiThree_of_mod_three_eq_zero h]; simp [chi3Z, h]
  · rw [chiThree_of_mod_three_eq_one h]; simp [chi3Z, h]
  · rw [chiThree_of_mod_three_eq_two h]; simp [chi3Z, h]

theorem legendreSym_three_eq_chi3Z {p : ℕ} (h : p % 3 = 1 ∨ p % 3 = 2) :
    legendreSym 3 p = chi3Z p := by
  rw [legendreSym_three_of_mod h]
  rcases h with h | h <;> simp [chi3Z, h]

/-- `n ↦ χ₋₃(n)·n`, the coefficients of `L(χ₋₃, s − 1)`. -/
def chi3IdA : ArithmeticFunction ℤ := ⟨fun n ↦ chi3Z n * n, by simp [chi3Z]⟩

@[simp] theorem chi3IdA_apply (n : ℕ) : chi3IdA n = chi3Z n * n := rfl

theorem chi3IdA_isMultiplicative : chi3IdA.IsMultiplicative :=
  ⟨by simp [chi3Z_one], fun {m n} _ ↦ by simp only [chi3IdA_apply, chi3Z_mul, Nat.cast_mul]; ring⟩

theorem bell_chi3IdA (p : ℕ) :
    TauTrack.bell p chi3IdA * TauTrack.heckePoly (chi3Z p * p) 0 = 1 :=
  TauTrack.bell_mul_heckePoly_of_isMultiplicative chi3IdA_isMultiplicative fun e ↦ by
    simp only [chi3IdA_apply, zero_mul, sub_zero, pow_succ, chi3Z_mul]; push_cast; ring

/-! ### The coefficients of `η(3z)²η(9z)²Θ_{A₂}(3z)` -/

/-- The coefficients `c(n)` of `η(3z)²η(9z)²Θ_{A₂}(3z)`. -/
noncomputable def cRho : ArithmeticFunction ℤ :=
  ⟨fun n ↦ coeff n eta27HexSeries, coeff_eta27HexSeries_of_mod_three (N := 0) (by norm_num)⟩

theorem cRho_apply (n : ℕ) : cRho n = coeff n eta27HexSeries := rfl

theorem cRho_isMultiplicative : cRho.IsMultiplicative := by
  refine ⟨?_, fun {m n} h ↦ ?_⟩
  · have h1 := rung_two 1
    rw [rung_at_one] at h1
    rw [cRho_apply]
    omega
  · have := rung_mul_coprime 2 h
    rw [rung_two, rung_two, rung_two] at this
    rw [cRho_apply, cRho_apply, cRho_apply]
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination this)

theorem cRho_three_pow (e : ℕ) : cRho (3 ^ (e + 1)) = 0 := by
  have := rung_three_pow 2 e
  rw [rung_two] at this
  rw [cRho_apply]
  omega

theorem cRho_split_rec (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 1) (e : ℕ) :
    cRho (p ^ (e + 2)) = cRho p * cRho (p ^ (e + 1)) - (p : ℤ) ^ 2 * cRho (p ^ e) := by
  have := rung_split_pow p h3 2 e
  rw [rung_two, rung_two, rung_two, rung_two] at this
  simp only [cRho_apply]
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination this)

theorem cRho_inert_even (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 2) (k : ℕ) :
    cRho (p ^ (2 * k)) = (p : ℤ) ^ (2 * k) := by
  have := rung_inert_even p h3 2 k
  rw [rung_two] at this
  rw [cRho_apply]
  have e : (-(p : ℤ)) ^ (k * 2) = (p : ℤ) ^ (2 * k) := by
    rw [mul_comm k 2, pow_mul, neg_sq, ← pow_mul]
  omega

theorem cRho_inert_odd {p : ℕ} (h3 : p % 3 = 2) (k : ℕ) : cRho (p ^ (2 * k + 1)) = 0 := by
  have := rung_inert_odd h3 2 k
  rw [rung_two] at this
  rw [cRho_apply]
  omega

/-- **The Bell series of `c` is `1/(1 − c_pX + χ₋₃(p)p²X²)`** at every prime. -/
theorem bell_cRho (p : ℕ) [hp : Fact p.Prime] :
    TauTrack.bell p cRho * TauTrack.heckePoly (cRho p) (chi3Z p * (p : ℤ) ^ 2) = 1 := by
  refine TauTrack.bell_mul_heckePoly_of_isMultiplicative cRho_isMultiplicative fun e ↦ ?_
  by_cases hp3 : p = 3
  · subst hp3
    have hc : chi3Z 3 = 0 := by decide
    rw [hc, zero_mul, zero_mul, sub_zero, cRho_three_pow, show (3 : ℕ) ^ (e + 1) = 3 ^ (0 + 1) *
      3 ^ e by ring]
    have h1 : cRho (3 ^ (0 + 1)) = 0 := cRho_three_pow 0
    rw [show (3 : ℕ) ^ (0 + 1) = 3 by norm_num] at h1
    rw [show (3 : ℕ) ^ (0 + 1) = 3 by norm_num, h1, zero_mul]
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := fun h0 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  rcases h3 with h3 | h3
  · rw [cRho_split_rec p h3 e]
    simp [chi3Z, h3]
  · have hp0 : cRho p = 0 := by simpa using cRho_inert_odd h3 0
    have hc : chi3Z p = -1 := by simp [chi3Z, h3]
    rw [hp0, hc, zero_mul, zero_sub]
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 2 = 2 * (k + 1) by ring, show k + k = 2 * k by ring,
        cRho_inert_even p h3, cRho_inert_even p h3]
      ring
    · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, cRho_inert_odd h3, cRho_inert_odd h3]
      ring

/-! ### `L(H²(E_ρ × E_ρ), s)` as an arithmetic function -/

/-- **The coefficients of `L(H²(E_ρ × E_ρ), s)`**: `id³ * (χ₋₃·id) * c`. -/
noncomputable def h2FunRho : ArithmeticFunction ℤ := idA ^ 3 * chi3IdA * cRho

theorem h2FunRho_isMultiplicative : h2FunRho.IsMultiplicative :=
  ((idA_isMultiplicative.pow : (idA ^ 3).IsMultiplicative).mul chi3IdA_isMultiplicative).mul
    cRho_isMultiplicative

/-- **The gluing, prime by prime**: the Bell series of `h2FunRho` at `p` is the inverse of
`(1 − pX)³ (1 − χ₋₃(p)pX) (1 − c_pX + χ₋₃(p)p²X²)`. -/
theorem bell_h2FunRho (p : ℕ) [hp : Fact p.Prime] :
    TauTrack.bell p h2FunRho *
      ((1 - PowerSeries.C (p : ℤ) * PowerSeries.X) ^ 3 *
        (1 - PowerSeries.C (chi3Z p * p) * PowerSeries.X) *
        TauTrack.heckePoly (cRho p) (chi3Z p * (p : ℤ) ^ 2)) = 1 := by
  have hr := bell_cRho p
  have hi := bell_idA p
  have hc := bell_chi3IdA p
  rw [heckePoly_zero] at hi hc
  rw [h2FunRho, TauTrack.bell_mul hp.out, TauTrack.bell_mul hp.out, pow_succ, pow_succ, pow_one,
    TauTrack.bell_mul hp.out, TauTrack.bell_mul hp.out]
  calc _ = (TauTrack.bell p idA * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X)) ^ 3 *
        (TauTrack.bell p chi3IdA * (1 - PowerSeries.C (chi3Z p * p) * PowerSeries.X)) *
        (TauTrack.bell p cRho * TauTrack.heckePoly (cRho p) (chi3Z p * (p : ℤ) ^ 2)) := by ring
    _ = 1 := by rw [hi, hc, hr]; ring

/-- **The local zeta of `H²(E_ρ × E_ρ)` at every `p ≠ 3` is the `p`-part of `h2FunRho`**:
`bell_p(h2FunRho) · det(1 − X·Frob_p | H²) = 1`. -/
theorem bell_h2FunRho_mul_h2CharPoly (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) :
    TauTrack.bell p h2FunRho *
      ((h2CharPoly ((curve27 (ZMod p)).frobeniusTrace) (p : ℤ) : ℤ[X]) : PowerSeries ℤ) = 1 := by
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := fun h0 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  rw [h2CharPoly_curve27 p hp3, legendreSym_three_eq_chi3Z h3, ← bell_h2FunRho p]
  congr 1
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, TauTrack.heckePoly, cRho_apply]

/-- At `p = 3` only the three rational classes remain: `bell_3(h2FunRho) · (1 − 3X)³ = 1`. -/
theorem bell_h2FunRho_three :
    TauTrack.bell 3 h2FunRho * (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X) ^ 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := bell_h2FunRho 3
  have hc : cRho 3 = 0 := by simpa using cRho_three_pow 0
  have hχ : chi3Z 3 = 0 := by decide
  rw [hc, hχ] at h
  simpa [TauTrack.heckePoly] using h

/-! ### The bound `|c(n)| ≤ n·d(n)` -/

/-- **`|c(pᵉ)| ≤ (e + 1)pᵉ`.** At a split prime: local RH for `1 − c_pX + p²X²`. -/
theorem abs_cRho_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    |cRho (p ^ e)| ≤ (e + 1) * (p : ℤ) ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : (0 : ℤ) ≤ (e + 1) * (p : ℤ) ^ e := by positivity
  by_cases hp3 : p = 3
  · subst hp3
    rcases e with _ | e
    · simp [cRho_isMultiplicative.map_one]
    · rw [cRho_three_pow]; simpa using hpos
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := fun h0 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  rcases h3 with h3 | h3
  · -- `c_p = a_p² − 2p`, and Hasse: `a_p² ≤ 4p`
    have htr := trace_H2_curve27 p hp3
    rw [legendreSym_three_eq_chi3Z (Or.inl h3)] at htr
    have hχ : chi3Z p = 1 := by simp [chi3Z, h3]
    rw [hχ] at htr
    have ha := TauTrack.S62.Weil.sq_coeff_eta27_le p
    rw [← frobeniusTrace_curve27_eq_coeff] at ha
    have hcp : cRho p = (curve27 (ZMod p)).frobeniusTrace ^ 2 - 2 * p := by
      rw [cRho_apply]; linarith
    refine TauTrack.Hub.abs_le_of_heckeRecur (f := fun e ↦ cRho (p ^ e)) (s := cRho p) (r := p)
      (by simp [cRho_isMultiplicative.map_one]) (by simp) (fun e ↦ cRho_split_rec p h3 e) ?_ e
    rw [hcp]
    nlinarith [sq_nonneg (curve27 (ZMod p)).frobeniusTrace]
  · rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, cRho_inert_even p h3, abs_of_nonneg (by positivity)]
      nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℤ) ≤ p) (2 * k)]
    · rw [cRho_inert_odd h3]; simpa using hpos

/-- **`|c(n)| ≤ n·d(n)`**, the coefficients of `ζ(s − 1)²`. -/
theorem abs_cRho_le (n : ℕ) : |cRho n| ≤ (idA * idA) n :=
  abs_le_of_primePow cRho_isMultiplicative (idA_isMultiplicative.mul idA_isMultiplicative)
    (fun p e hp _ ↦ by rw [idA_mul_idA_prime_pow hp]; exact abs_cRho_prime_pow hp e) n

/-! ### The analytic identity -/

/-- `c(n)` over `ℂ`. -/
noncomputable def cRhoC (n : ℕ) : ℂ := ((cRho n : ℤ) : ℂ)

/-- **`Σ c(n) n^{−s}` converges absolutely on `Re s > 2`.** -/
theorem cRhoC_summable {s : ℂ} (hs : 2 < s.re) : LSeriesSummable cRhoC s := by
  have hI := LSeriesSummable_id hs
  have h2 := LSeriesSummable_mul (f := (idA : ArithmeticFunction ℂ)) (g := idA)
    (by simpa [intCoe_apply] using hI) (by simpa [intCoe_apply] using hI)
  refine LSeriesSummable_of_norm_le h2 fun n ↦ ?_
  rw [← intCoe_mul, intCoe_apply, cRhoC, Complex.norm_intCast, Complex.norm_intCast]
  exact_mod_cast (abs_cRho_le n).trans (le_abs_self _)

open Filter Topology in
/-- **The Dirichlet series of `c` is Mathlib's `L(η(3z)²η(9z)²Θ_{A₂}(3z), s)` on `Re s > 2`.** -/
theorem LSeries_cRho_eq_L {s : ℂ} (hs : 2 < s.re) :
    LSeries cRhoC s = ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm s := by
  have hab : LSeries.abscissaOfAbsConv cRhoC ≤ (2 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      cRhoC_summable (by simpa using hy)
  have hf : AnalyticOnNhd ℂ (LSeries cRhoC) {s : ℂ | 2 < s.re} :=
    (LSeries_analyticOnNhd _).mono fun z (hz : 2 < z.re) ↦
      lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr hz)
  have hg : AnalyticOnNhd ℂ (ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm)
      {s : ℂ | 2 < s.re} := fun z _ ↦ (CuspForm.differentiable_L _ _).analyticAt z
  have h3 : LSeries cRhoC =ᶠ[𝓝 (3 : ℂ)]
      ModularForm.L (by norm_num : (0 : ℤ) < 3) eta27HexForm := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (3 : ℂ) ∈ {b : ℂ | (5 / 2 : ℝ) < b.re} by norm_num)] with z hz
    exact LSeries_eta27Hex hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 2).isPreconnected
    (show (3 : ℂ) ∈ {s : ℂ | 2 < s.re} by norm_num) h3 hs

theorem LSeries_chi3Id_eq {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (n : ℂ) * chiThree n) s = chiThree.LFunction (s - 1) := by
  rw [LSeries_mul_self, DirichletCharacter.LFunction_eq_LSeries _ (by simp; linarith)]

theorem LSeriesSummable_chi3Id {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n ↦ (n : ℂ) * chiThree n) s := by
  rw [LSeriesSummable_mul_self]
  exact chiThree.LSeriesSummable_of_one_lt_re (by simp; linarith)

/-- **`L(H²(E_ρ × E_ρ), s) = ζ(s − 1)³ · L(χ₋₃, s − 1) · L(c, s)`** on `Re s > 2`. -/
theorem LSeries_h2FunRho {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (h2FunRho n : ℂ)) s =
      riemannZeta (s - 1) ^ 3 * chiThree.LFunction (s - 1) * LSeries cRhoC s := by
  set I : ArithmeticFunction ℂ := ↑idA
  set Ch : ArithmeticFunction ℂ := ↑chi3IdA
  set R : ArithmeticFunction ℂ := ↑cRho
  have hcoe : (↑h2FunRho : ArithmeticFunction ℂ) = I * I * I * Ch * R := by
    rw [h2FunRho, intCoe_mul, intCoe_mul, pow_succ, pow_succ, pow_one, intCoe_mul, intCoe_mul]
  have hI : (fun n ↦ I n) = fun n : ℕ ↦ (n : ℂ) := by
    funext n; simp [I, intCoe_apply]
  have hCh : (fun n ↦ Ch n) = fun n : ℕ ↦ (n : ℂ) * chiThree n := by
    funext n
    simp only [Ch, intCoe_apply, chi3IdA_apply, chiThree_natCast_eq]
    push_cast; ring
  have hR : (fun n ↦ R n) = cRhoC := by
    funext n; simp [R, intCoe_apply, cRhoC]
  have sI : LSeriesSummable (fun n ↦ I n) s := hI ▸ LSeriesSummable_id hs
  have sCh : LSeriesSummable (fun n ↦ Ch n) s := hCh ▸ LSeriesSummable_chi3Id hs
  have sR : LSeriesSummable (fun n ↦ R n) s := hR ▸ cRhoC_summable hs
  have h : (fun n ↦ (h2FunRho n : ℂ)) = fun n ↦ (I * I * I * Ch * R) n := by
    funext n; rw [← hcoe, intCoe_apply]
  have s2 := LSeriesSummable_mul sI sI
  have s3 := LSeriesSummable_mul s2 sI
  have s4 := LSeriesSummable_mul s3 sCh
  rw [h, LSeries_mul' s4 sR, LSeries_mul' s3 sCh, LSeries_mul' s2 sI, LSeries_mul' sI sI, hI, hCh,
    hR, LSeries_id_eq hs, LSeries_chi3Id_eq hs]
  ring

/-- **`LH2Rho` continues the Dirichlet series of `h2FunRho`**, whose Euler factors are the local
zetas of `H²(E_ρ × E_ρ)` (`bell_h2FunRho_mul_h2CharPoly`): the identity that
`TatePoleRho.lean` left as a reading. -/
theorem LSeries_h2FunRho_eq_LH2Rho {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (h2FunRho n : ℂ)) s = LH2Rho s := by
  rw [LSeries_h2FunRho hs, LH2Rho, LSeries_cRho_eq_L hs]

end TauTrack.Zeta12
