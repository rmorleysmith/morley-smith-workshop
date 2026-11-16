module

public import TauTrack.Dedekind.LocalFactor
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Tactic

/-!
# The Bell series as a ring homomorphism

For a prime `p`, `f ↦ bell p f = ∑_k f(p^k) X^k` is a ring homomorphism from the arithmetic
functions under Dirichlet convolution to the power series (`bellHom`).

* `bell_prod`: the Bell series of a finite convolution product is the product of the Bell series.
* `bell_moebius`: the Bell series of the Möbius function is `1 − X`: prime by prime, Möbius
  inversion is the inverse `1 − X` of the geometric series `1 + X + X² + …` of `ζ`.
* `eq_of_bell_eq`: a multiplicative function is determined by its Bell series at all primes.
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack

theorem bell_one {p : ℕ} (hp : 1 < p) : bell p (1 : ArithmeticFunction ℂ) = 1 := by
  ext k
  rw [coeff_bell, ArithmeticFunction.one_apply, PowerSeries.coeff_one]
  have h : p ^ k = 1 ↔ k = 0 := by
    rw [Nat.pow_eq_one]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact Or.inr
  simp only [h]

theorem bell_zero (p : ℕ) : bell p (0 : ArithmeticFunction ℂ) = 0 := by
  ext k
  simp

theorem bell_add (p : ℕ) (f g : ArithmeticFunction ℂ) :
    bell p (f + g) = bell p f + bell p g := by
  ext k
  simp

/-- **The Bell series at a prime is a ring homomorphism** from the arithmetic functions under
Dirichlet convolution to the power series. -/
noncomputable def bellHom {p : ℕ} (hp : p.Prime) : ArithmeticFunction ℂ →+* PowerSeries ℂ where
  toFun := bell p
  map_one' := bell_one hp.one_lt
  map_mul' := bell_mul hp
  map_zero' := bell_zero p
  map_add' := bell_add p

@[simp]
theorem bellHom_apply {p : ℕ} (hp : p.Prime) (f : ArithmeticFunction ℂ) :
    bellHom hp f = bell p f := rfl

theorem bell_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ArithmeticFunction ℂ) : bell p (∏ i ∈ s, f i) = ∏ i ∈ s, bell p (f i) :=
  map_prod (bellHom hp) f s

/-- **The Bell series of the Möbius function is `1 − X`.** -/
theorem bell_moebius {p : ℕ} (hp : p.Prime) :
    bell p ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) =
      1 - PowerSeries.X := by
  ext k
  rw [coeff_bell, ArithmeticFunction.intCoe_apply, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [ArithmeticFunction.moebius_apply_prime_pow hp hk.ne']
    by_cases h1 : k = 1
    · subst h1
      simp
    · simp [h1, hk.ne']

/-- A multiplicative arithmetic function is determined by its Bell series at all primes. -/
theorem eq_of_bell_eq {f g : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (h : ∀ p : ℕ, p.Prime → bell p f = bell p g) : f = g := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hf _ hg).mpr
    fun p k hp => ?_
  have := congrArg (PowerSeries.coeff k) (h p hp)
  simpa only [coeff_bell] using this

/-! ## Characters as arithmetic functions -/

/-- A Dirichlet character as an arithmetic function. -/
noncomputable abbrev charAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n => χ n

theorem bell_charAF {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    bell p (charAF χ) = geomSeries (χ p) := by
  ext k
  rw [coeff_bell]
  simp [geomSeries, toArithmeticFunction, hp.ne_zero]

theorem bell_zeta {p : ℕ} (hp : p.Prime) :
    bell p ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) = geomSeries 1 := by
  ext k
  rw [coeff_bell]
  simp [geomSeries, hp.ne_zero]

theorem LSeriesSummable_charAF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (fun n => charAF χ n) s :=
  (LSeriesSummable_congr _ fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
    ZMod.LSeriesSummable_of_one_lt_re χ hs

theorem LSeries_charAF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries (fun n => charAF χ n) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

theorem LSeriesSummable_zetaC {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s :=
  ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs

theorem LSeries_zetaC {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s =
      riemannZeta s := by
  simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, ← ArithmeticFunction.natCoe_apply]

end TauTrack
