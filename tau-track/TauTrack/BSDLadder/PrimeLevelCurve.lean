module

public import TauTrack.BSDLadder.HondaParamGeneral
public import TauTrack.S56.EulerCoeffBad
public import TauTrack.S51.AnalyticHalf37
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# Modularity of a curve of prime conductor from a weight-20 identity

`Curve43a1.lean`, `Traces43Honda.lean` and `Analytic43.lean` attach the curve 43a1 to its newform.
The arguments use only: a newform `f` of prime level `N`, weight 2 and trivial nebentypus; a
Weierstrass equation `E` over `ℤ` with `|Δ| = N`; and the weight-20 identity of a parametrization.
This file states them for these data.

For a newform `f : Newform N 2` with `f.χ = 1`, `N` prime, write `aₙ = ac f n` for its
coefficients.

* `ac_mul_coprime`, `coeff_prime_pow_add_two`, `coeff_level_pow`, `isMultiplicative_aAF`: the
  Hecke relations of `f` at every prime (TauCeti's full eigenform attached to a newform);
  `a(Nᵉ) = a(N)ᵉ`.
* `R_prime_mul`, `R_prime_mul_prime_mul`, `even_R`: for integers `R(n)` with `R(n) = 2aₙ`, the
  Hecke relations over `ℤ` at a prime `p ≠ N`, and `2 ∣ R(p)` (so `a_p ∈ ℤ`).
* `frobeniusTrace_eq_coeff_of_rel`: **Eichler–Shimura at an odd prime `p ≠ N`** from the
  weight-20 identity (`HondaParam.frobeniusTrace_eq_of_rel`).
* `coeff_eq_LFunction_of_traces`: **modularity from the traces**: if `a_p(E) = a_p(f)` at every
  prime, then `aₙ(f) = aₙ(E)` for every `n`.
* `modularity_of_rel`: **modularity from the weight-20 identity** and the traces at `2` and `N`.
* `isContinuation_eqOn`, `analyticOrderNatAt_eq`, `exists_isContinuationOn_univ`: for a curve
  over `ℚ` whose `L`-coefficients are those of `f`, every continuation of `L(E, s)` is `L(f, s)`
  on its domain, its order at `s = 1` is the analytic rank of `f`, and a continuation to `ℂ`
  exists.

Classical sources: M. Eichler, Arch. Math. 5 (1954); G. Shimura, J. Math. Soc. Japan 10 (1958);
T. Honda, Osaka J. Math. 5 (1968) (`[memory]`). Templates: `Curve43a1.lean`,
`Traces43Honda.lean`, `Analytic43.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti HeckeRing.GL2 ArithmeticFunction Filter

noncomputable section

namespace TauTrack.BSDLadder.PrimeLevel

open TauTrack.S56

variable {N : ℕ} [NeZero N] (f : Newform N 2)

/-! ### The Hecke relations of a newform of prime level and trivial nebentypus -/

/-- `aₙ(f)`. -/
abbrev ac (n : ℕ) : ℂ := (qExpansion 1 f.toCuspForm).coeff n

theorem ac_zero : ac f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero _ one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)

theorem ac_one : ac f 1 = 1 := f.toEigenform_qExpansion_coeff_one

/-- The coefficients of `f`, as an arithmetic function. -/
def aAF : ArithmeticFunction ℂ := ⟨ac f, ac_zero f⟩

theorem aAF_apply (n : ℕ) : aAF f n = (qExpansion 1 f.toCuspForm).coeff n := rfl

theorem ac_mul_coprime {m n : ℕ} (h : m.Coprime n) : ac f (m * n) = ac f m * ac f n := by
  have hm := f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one h
  simp only [Newform.toEigenform_toCuspForm] at hm
  exact hm

theorem isMultiplicative_aAF : (aAF f).IsMultiplicative :=
  ⟨ac_one f, fun {_ _} hmn ↦ ac_mul_coprime f hmn⟩

omit [NeZero N] in
/-- The trivial character of `(ℤ/N)ˣ`, extended by zero, at an integer prime to `N`. -/
theorem ofUnitHom_one_apply_of_coprime {p : ℕ} (hp : Nat.Coprime p N) :
    (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N) p = 1 := by
  rw [← ZMod.coe_unitOfCoprime p hp, MulChar.ofUnitHom_coe]
  simp

omit [NeZero N] in
theorem ofUnitHom_one_apply_self (hN : 1 < N) :
    (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N) (N : ℕ) = 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  refine MulChar.map_nonunit _ ?_
  rw [ZMod.natCast_self]
  exact not_isUnit_zero

section Hecke

variable (hχ : f.χ = 1) (hN : N.Prime)
include hχ hN

/-- **`a_{p^{e+2}} = a_p a_{p^{e+1}} − p a_{p^e}`** at a prime `p ≠ N`. -/
theorem coeff_prime_pow_add_two {p : ℕ} (hp : p.Prime) (hpN : p ≠ N) (e : ℕ) :
    ac f (p ^ (e + 2)) = ac f p * ac f (p ^ (e + 1)) - p * ac f (p ^ e) := by
  have h := f.toEigenform.qExpansion_coeff_prime_pow_add_two
    f.toEigenform_qExpansion_coeff_one hp e
  have hc : Nat.Coprime p N := (Nat.coprime_primes hp hN).2 hpN
  simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, hχ] at h
  rw [ac, h, ofUnitHom_one_apply_of_coprime hc]
  norm_num

/-- **`a(Nᵉ) = a(N)ᵉ`**, from `U_N f = a_N f`. -/
theorem coeff_level_pow (e : ℕ) : ac f (N ^ e) = ac f N ^ e := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more e ih0 ih1 =>
    have h := f.toEigenform.qExpansion_coeff_prime_pow_add_two
      f.toEigenform_qExpansion_coeff_one hN e
    simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, hχ] at h
    rw [ac, h, ofUnitHom_one_apply_self hN.one_lt]
    change ac f N * ac f (N ^ (e + 1)) - _ = _
    rw [ih1]
    ring

variable {p : ℕ} (hp : p.Prime)
include hp

omit hχ hN in
theorem ac_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : ac f (p * m) = ac f p * ac f m :=
  ac_mul_coprime f ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)

theorem ac_prime_mul_prime_mul (hpN : p ≠ N) (m : ℕ) :
    ac f (p * (p * m)) = ac f p * ac f (p * m) - p * ac f m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ac_zero]
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hc (k : ℕ) : Nat.Coprime (p ^ k) m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm')
  rw [show p * (p * (p ^ e * m')) = p ^ (e + 2) * m' by ring,
    show p * (p ^ e * m') = p ^ (e + 1) * m' by ring, ac_mul_coprime f (hc _),
    ac_mul_coprime f (hc _), ac_mul_coprime f (hc _), coeff_prime_pow_add_two f hχ hN hp hpN e]
  ring

variable {R : ℕ → ℤ} (hR : ∀ n, (R n : ℂ) = 2 * ac f n)
include hR

omit hχ hN in
theorem R_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : 2 * R (p * m) = R p * R m := by
  have h : ((2 * R (p * m) : ℤ) : ℂ) = ((R p * R m : ℤ) : ℂ) := by
    push_cast
    rw [hR, hR, hR, ac_prime_mul f hp hm]
    ring
  exact_mod_cast h

theorem R_prime_mul_prime_mul (hpN : p ≠ N) (m : ℕ) :
    2 * R (p * (p * m)) = R p * R (p * m) - 2 * p * R m := by
  have h : ((2 * R (p * (p * m)) : ℤ) : ℂ) =
      ((R p * R (p * m) - 2 * p * R m : ℤ) : ℂ) := by
    push_cast
    rw [hR, hR, hR, hR, ac_prime_mul_prime_mul f hχ hN hp hpN]
    ring
  exact_mod_cast h

/-- **`a_p(f)` is an integer**: `R(p)² = 2R(p²) + 4p` is even, so `R(p) = 2a_p` is even. -/
theorem even_R (hpN : p ≠ N) : Even (R p) := by
  have h1 : R 1 = 2 := by
    have := hR 1
    rw [ac_one, mul_one] at this
    exact_mod_cast this
  have h := R_prime_mul_prime_mul f hχ hN hp hR hpN 1
  simp only [mul_one, h1] at h
  have hsq : Even (R p * R p) := ⟨R (p * p) + 2 * p, by linear_combination -h⟩
  exact (Int.even_mul.mp hsq).elim id id

end Hecke

/-! ### Eichler–Shimura at an odd good prime, and modularity -/

section Curve

variable (hχ : f.χ = 1) [hN : Fact N.Prime] (E : WeierstrassCurve ℤ)
include hχ

omit [NeZero N] hχ in
theorem not_dvd_Δ (hΔ : E.Δ.natAbs = N) {p : ℕ} (hp : p.Prime) (hpN : p ≠ N) :
    ¬ (p : ℤ) ∣ E.Δ :=
  not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp hN.out hpN (by rw [hΔ, pow_one])

omit [NeZero N] hχ in
theorem isElliptic_map (hΔ : E.Δ.natAbs = N) {p : ℕ} (hp : p.Prime) (hpN : p ≠ N) :
    (E.map (Int.castRingHom (ZMod p))).IsElliptic := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ E hΔ hp hpN

/-- **Eichler–Shimura at an odd prime `p ≠ N`**, from the weight-20 identity of a
parametrization of `E` by series `F = 4q² + ⋯`, `G = 4 + ⋯`, `φ = 2f`. -/
theorem frobeniusTrace_eq_coeff_of_rel (hΔ : E.Δ.natAbs = N) {F G φ : ℤ⟦X⟧}
    (hF_0 : coeff 0 F = 0) (hF_1 : coeff 1 F = 0) (hF_2 : coeff 2 F = 4)
    (hG_0 : constantCoeff G = 4)
    (hrel : 4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      φ ^ 2 * (F * (4 * G ^ 3 + C E.b₂ * G ^ 2 * F + C (2 * E.b₄) * G * F ^ 2 +
        C E.b₆ * F ^ 3)))
    (hφ : ∀ m, ((coeff m φ : ℤ) : ℂ) = 2 * ac f m)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpN : p ≠ N) :
    ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = ac f p := by
  have : (E.map (Int.castRingHom (ZMod p))).IsElliptic := isElliptic_map E hΔ hp.out hpN
  obtain ⟨a, ha⟩ := even_R f hχ hN.out hp.out (R := fun n ↦ coeff n φ) hφ hpN
  have ha' : coeff p φ = 2 * a := by rw [ha]; ring
  have hφ_0 : coeff 0 φ = 0 := by
    have := hφ 0
    rw [ac_zero, mul_zero] at this
    exact_mod_cast this
  have hφ_1 : coeff 1 φ = 2 := by
    have := hφ 1
    rw [ac_one, mul_one] at this
    exact_mod_cast this
  have key := HondaParam.frobeniusTrace_eq_of_rel hp2 E hF_0 hF_1 hF_2 hG_0 hφ_0 hφ_1 hrel ha'
    (R_prime_mul_prime_mul f hχ hN.out hp.out (R := fun n ↦ coeff n φ) hφ hpN)
    (fun m hm ↦ R_prime_mul f hp.out (R := fun n ↦ coeff n φ) hφ hm)
  rw [key]
  have hc := hφ p
  rw [ha'] at hc
  push_cast at hc
  linear_combination hc / 2

/-- **Modularity from the traces**: if the trace of Frobenius of `E mod p` is `a_p(f)` at every
prime `p` (the level `N = |Δ|` included), then `aₙ(f) = aₙ(E)` for every `n`. -/
theorem coeff_eq_LFunction_of_traces (hΔ : E.Δ.natAbs = N)
    (htr : ∀ (p : ℕ) [Fact p.Prime],
      ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = ac f p) (n : ℕ) :
    ac f n = ((E.baseChange ℚ).LFunction n : ℂ) := by
  have hdvd : (N : ℤ) ∣ E.Δ := Int.natCast_dvd.mpr (hΔ ▸ dvd_rfl)
  have h12 : ¬ (N : ℤ) ^ 12 ∣ E.Δ := by
    intro h
    have h' : N ^ 12 ∣ E.Δ.natAbs := by
      have := Int.natCast_dvd.mp (by exact_mod_cast h : ((N ^ 12 : ℕ) : ℤ) ∣ E.Δ)
      exact this
    rw [hΔ] at h'
    have := Nat.le_of_dvd hN.out.pos h'
    have h2 := hN.out.two_le
    have : N ^ 12 = N * N ^ 11 := by ring
    nlinarith [Nat.one_lt_pow (n := 11) (by norm_num) hN.out.one_lt]
  have key : ((E.baseChange ℚ).LFunction : ArithmeticFunction ℂ) = aAF f := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
      (E.baseChange ℚ).isMultiplicative_LFunction.intCast _ (isMultiplicative_aAF f)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    rw [intCoe_apply, aAF_apply]
    by_cases hpN : p = N
    · subst hpN
      rw [LFunction_baseChange_prime_pow_of_dvd E p hdvd h12 i]
      change _ = ac f (p ^ i)
      rw [coeff_level_pow f hχ hN.out, ← htr p]
      push_cast
      rfl
    · induction i using Nat.twoStepInduction with
      | zero =>
        rw [pow_zero, (E.baseChange ℚ).isMultiplicative_LFunction.map_one]
        change _ = ac f 1
        rw [ac_one]
        push_cast
        rfl
      | one =>
        rw [pow_one, LFunction_baseChange_prime E p (not_dvd_Δ E hΔ hp hpN)]
        exact htr p
      | more e ih0 ih1 =>
        have hrec := coeff_prime_pow_add_two f hχ hN.out hp hpN e
        simp only [ac] at hrec
        have htp : ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
            (qExpansion 1 f.toCuspForm).coeff p := htr p
        rw [LFunction_baseChange_prime_pow_add_two E p (not_dvd_Δ E hΔ hp hpN) e,
          hrec, ← htp, ← ih0, ← ih1]
        push_cast
        rfl
  have h := congrArg (fun g : ArithmeticFunction ℂ ↦ g n) key
  simp only [intCoe_apply, aAF_apply] at h
  exact h.symm

/-- **Modularity from the weight-20 identity**: for a Weierstrass equation `E` over `ℤ` with
`|Δ| = N` prime, a newform `f` of level `N` with trivial nebentypus, and series
`F = 4q² + ⋯`, `G = 4 + ⋯`, `φ = 2f` in `ℤ⟦q⟧` with
`4(F·θG − G·θF)² = φ²·F·(4G³ + b₂G²F + 2b₄GF² + b₆F³)`: if the traces of Frobenius of `E` at `2`
and at `N` are `a₂(f)` and `a_N(f)`, then the trace at every prime `p` is `a_p(f)`. -/
theorem frobeniusTrace_eq_coeff (hΔ : E.Δ.natAbs = N) {F G φ : ℤ⟦X⟧}
    (hF_0 : coeff 0 F = 0) (hF_1 : coeff 1 F = 0) (hF_2 : coeff 2 F = 4)
    (hG_0 : constantCoeff G = 4)
    (hrel : 4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      φ ^ 2 * (F * (4 * G ^ 3 + C E.b₂ * G ^ 2 * F + C (2 * E.b₄) * G * F ^ 2 +
        C E.b₆ * F ^ 3)))
    (hφ : ∀ m, ((coeff m φ : ℤ) : ℂ) = 2 * ac f m)
    (h2 : ((E.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℂ) = ac f 2)
    (hbad : ((E.map (Int.castRingHom (ZMod N))).frobeniusTrace : ℂ) = ac f N)
    (p : ℕ) [Fact p.Prime] :
    ((E.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = ac f p := by
  by_cases hpN : p = N
  · subst hpN
    exact hbad
  rcases eq_or_ne p 2 with rfl | hp2
  · exact h2
  · exact frobeniusTrace_eq_coeff_of_rel f hχ E hΔ hF_0 hF_1 hF_2 hG_0 hrel hφ hp2 hpN

/-- **Modularity from the weight-20 identity**: `aₙ(E) = aₙ(f)` for every `n`. -/
theorem modularity_of_rel (hΔ : E.Δ.natAbs = N) {F G φ : ℤ⟦X⟧}
    (hF_0 : coeff 0 F = 0) (hF_1 : coeff 1 F = 0) (hF_2 : coeff 2 F = 4)
    (hG_0 : constantCoeff G = 4)
    (hrel : 4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      φ ^ 2 * (F * (4 * G ^ 3 + C E.b₂ * G ^ 2 * F + C (2 * E.b₄) * G * F ^ 2 +
        C E.b₆ * F ^ 3)))
    (hφ : ∀ m, ((coeff m φ : ℤ) : ℂ) = 2 * ac f m)
    (h2 : ((E.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℂ) = ac f 2)
    (hbad : ((E.map (Int.castRingHom (ZMod N))).frobeniusTrace : ℂ) = ac f N) (n : ℕ) :
    ((E.baseChange ℚ).LFunction n : ℂ) = ac f n :=
  (coeff_eq_LFunction_of_traces f hχ E hΔ
    (fun p _ ↦ frobeniusTrace_eq_coeff f hχ E hΔ hF_0 hF_1 hF_2 hG_0 hrel hφ h2 hbad p)
    n).symm

end Curve

/-! ### The `L`-function of a modular curve -/

section Analytic

variable (E : WeierstrassCurve ℚ) (hmod : ∀ n, (E.LFunction n : ℂ) = ac f n)
include hmod

/-- Every continuation of `L(E, s)` agrees with `L(f, s)` on its domain. -/
theorem isContinuation_eqOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) :
    Set.EqOn F (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF (CuspForm.differentiable_L _ _)
    (c := 2) fun {s} hs => ?_
  have h := CuspForm.LSeries_qExpansion_coeff_eq (by norm_num : (0 : ℤ) < 2)
    f.toCuspForm (s := s) (by norm_num; linarith)
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow,
    one_mul] at h
  rw [← h]
  congr 1
  funext n
  simp [hmod n]

/-- **The order of vanishing at `s = 1` of every continuation of `L(E, s)` is the analytic rank
of `f`.** -/
theorem analyticOrderNatAt_eq {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = f.analyticRank (by norm_num : (0 : ℤ) < 2) := by
  rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num]
  have hev : F =ᶠ[nhds 1] ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) (isContinuation_eqOn f E hmod hF)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev]

/-- **`L(E, s)` has a continuation to all of `ℂ`**: its coefficients are those of `f`, whose
series has an entire extension (TauCeti `CuspForm.hasEntireExtension_qExpansion_coeff`). -/
theorem exists_isContinuationOn_univ :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff f.toCuspForm
  rw [show ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    ).strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma1 N] at h
  have ha : (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) = ((↑) ∘ E.LFunction : ℕ → ℂ) := by
    funext n
    rw [Function.comp_apply, hmod n]
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **If the analytic rank of `f` is odd, every continuation of `L(E, s)` to an open set
containing `1` vanishes there to odd order**, and in particular vanishes. -/
theorem continuation_odd_of_odd (hodd : Odd (f.analyticRank (by norm_num : (0 : ℤ) < 2)))
    {F : ℂ → ℂ} {U : Set ℂ} (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : Odd (analyticOrderNatAt F 1) ∧ F 1 = 0 := by
  refine ⟨by rw [analyticOrderNatAt_eq f E hmod hF h₁]; exact hodd, ?_⟩
  rw [isContinuation_eqOn f E hmod hF h₁]
  have h := (f.analyticRank_pos_iff (by norm_num : (0 : ℤ) < 2)).1 hodd.pos
  rwa [show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num] at h

end Analytic

end TauTrack.BSDLadder.PrimeLevel
