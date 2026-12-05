import TauTrack.S73.DirichletCoalgebra
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra

/-!
# Euler factors as characters of the Hopf algebra of symmetric functions

S73 (`docs/S73-PLAN.md` §8.7), round 4: the Hopf algebra behind the corpus's Euler factors.

TauCeti's symmetric functions `Λ = SymmetricFunction R` form a Hopf algebra with
`Δh_n = ∑_{a + b = n} h_a ⊗ h_b` and antipode `h_n ↦ (−1)ⁿe_n`.

* `hCoalgHom`: **`e_k ↦ h_k` is a coalgebra map** from the Cauchy coalgebra of
  `S73/DirichletCoalgebra.lean` to `Λ`. This is the same mechanism as the Bell map, which is the
  dual of `e_k ↦ e_{p^k}` into the divisor coalgebra.
* `hSeries`: so **`f ↦ ∑ f(h_n) Xⁿ` is a ring map** from the convolution algebra of `Λ` to the
  power series. Convolution of characters of `Λ` is multiplication of their series: the Euler
  factor of a product of `L`-functions is the product of the Euler factors.
* `hSeries_antipode_mul`, `coeff_hSeries_antipode`: **the antipode is the inverse Euler factor.**
  For a character `χ`, `χ ∘ S` is the convolution inverse, with series `∑ (−1)ⁿχ(e_n) Xⁿ`. This is
  the classical `H(X) E(−X) = 1`.
* `heckeChar a c`: the character with `e₁ ↦ a`, `e₂ ↦ c` and `e_n ↦ 0` for `n ≥ 3`. Its
  antipode series is `1 − aX + cX²` (`hSeries_antipode_heckeChar`), so its series is the Hecke
  Euler factor `1/(1 − aX + cX²)` (`hSeries_heckeChar_mul_heckePoly`).
* `apply_prime_pow_eq_heckeChar`: **a Hecke eigenform's coefficient at `p^k` is `h_k` of its
  Satake parameters.** If the Bell series of `f` at `p` is `1/(1 − aX + cX²)` (Bell.lean's
  multiplicative sieve), then `f(p^k) = heckeChar a c (h_k)`, the complete homogeneous
  symmetric function in `α, β` with `α + β = a`, `αβ = c`. The fermionic inverse of
  `CauchyDirichlet/Bell.lean` is the antipode, `e_k` in place of `h_k`. Witness:
  `heckeChar_one_zero_hs`, from `ζ` (`h_k(1, 0) = 1`).

Credits: symmetric functions as a Hopf algebra and `H(X)E(−X) = 1` (Macdonald, *Symmetric
functions and Hall polynomials*, I.5, from memory; Geissinger 1977); Euler factors as
characters through the Satake isomorphism (Satake 1963). The Hopf algebra, its coproduct and its
antipode are TauCeti's (`RingTheory/MvPolynomial/Symmetric/Stable/`).
-/

namespace TauTrack.S73.EulerHopf

open TauCeti TauCeti.SymmetricFunction TensorProduct Coalgebra WithConv Finset PowerSeries
open TauTrack.S73.DirichletCoalgebra TauTrack.S73.DirichletCoalgebra.DecompCoalg

noncomputable section

variable (R : Type*) [CommRing R]

/-- The complete homogeneous symmetric function `h_n` in `Λ`. -/
abbrev hs (n : ℕ) : SymmetricFunction R := DirectSum.of _ n (stableHsymm R n)

/-- The elementary symmetric function `e_n` in `Λ`. -/
abbrev es (n : ℕ) : SymmetricFunction R := DirectSum.of _ n (stableEsymm R n)

theorem hs_zero : hs R 0 = 1 := by
  simp [hs, stableHsymm_zero, of_stableSymmetricOne]

theorem es_zero : es R 0 = 1 := by
  simp [es, stableEsymm_zero, of_stableSymmetricOne]

theorem counit_hs (n : ℕ) : counit (R := R) (hs R n) = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp [hs_zero]
  · simp [hs, counit_of_ne_zero]

/-- Sums over the factorisations in `Multiplicative ℕ` are sums over `antidiagonal`. -/
theorem sum_mulAntidiagonal_mult {M : Type*} [AddCommMonoid M] (k : Multiplicative ℕ)
    (F : ℕ → ℕ → M) :
    ∑ p ∈ mulAntidiagonal k, F p.1.toAdd p.2.toAdd = ∑ q ∈ antidiagonal k.toAdd, F q.1 q.2 := by
  refine sum_nbij' (fun p => (p.1.toAdd, p.2.toAdd))
    (fun q => (Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_mulAntidiagonal] at hp
    simp [← hp]
  · intro q hq
    rw [mem_antidiagonal] at hq
    rw [mem_mulAntidiagonal, ← ofAdd_add, hq, ofAdd_toAdd]
  · intro p _
    rfl
  · intro q _
    rfl
  · intro p _
    rfl

/-- **`e_k ↦ h_k` is a coalgebra map** from the Cauchy coalgebra to the symmetric functions:
`Δh_n = ∑_{a + b = n} h_a ⊗ h_b` (TauCeti's `comul_of_stableHsymm`) and `ε(h_n) = [n = 0]`. -/
def hCoalgHom : DecompCoalg (Multiplicative ℕ) R →ₗc[R] SymmetricFunction R where
  toLinearMap := lift fun k => hs R k.toAdd
  counit_comp := hom_ext fun k => by
    by_cases hk : k = 1
    · subst hk
      simp [counit_hs]
    · simp [hk]
  map_comp_comul := hom_ext fun k => by
    simp only [LinearMap.comp_apply, comul_e, lift_e, map_sum, TensorProduct.map_tmul,
      comul_of_stableHsymm]
    exact sum_mulAntidiagonal_mult k fun a b => hs R a ⊗ₜ[R] hs R b

@[simp]
theorem hCoalgHom_e (k : Multiplicative ℕ) : hCoalgHom R (e k) = hs R k.toAdd :=
  lift_e _ _

variable {R}

/-! ## The series of a linear form on `Λ` -/

section Series

variable {A : Type*} [Semiring A] [Algebra R A]

/-- **The `h`-series is a ring map** from the convolution algebra of `Λ` to the power series:
`f ↦ ∑ f(h_n) Xⁿ`. It is the dual of `hCoalgHom` followed by `cauchyEquiv`. -/
def hSeries : WithConv (SymmetricFunction R →ₗ[R] A) →+* PowerSeries A :=
  (cauchyEquiv (R := R)).toRingHom.comp (hCoalgHom R).convPrecomp.toRingHom

theorem coeff_hSeries (f : WithConv (SymmetricFunction R →ₗ[R] A)) (n : ℕ) :
    coeff n (hSeries f) = f.ofConv (hs R n) := by
  simp [hSeries, coeff_cauchyEquiv, CoalgHom.convPrecomp_apply_ofConv]

end Series

/-! ## Characters: the antipode is the inverse Euler factor -/

section Antipode

variable {A : Type*} [Ring A] [Algebra R A]

/-- For an algebra map `χ : Λ → A`, `χ ∘ S` is the convolution inverse of `χ`. -/
theorem conv_antipode_mul (χ : SymmetricFunction R →ₐ[R] A) :
    toConv (χ.toLinearMap ∘ₗ HopfAlgebraStruct.antipode R) * toConv χ.toLinearMap = 1 := by
  have h := congrArg (AlgHom.convPostcomp χ (C := SymmetricFunction R))
    (LinearMap.antipode_mul_id (R := R) (C := SymmetricFunction R))
  rw [map_mul, map_one] at h
  have h1 : χ.convPostcomp (toConv (HopfAlgebraStruct.antipode R)) =
      toConv (χ.toLinearMap ∘ₗ HopfAlgebraStruct.antipode R) := rfl
  have h2 : χ.convPostcomp (toConv (LinearMap.id : SymmetricFunction R →ₗ[R] _)) =
      toConv χ.toLinearMap := rfl
  rwa [h1, h2] at h

/-- **The antipode gives the inverse Euler factor**: the series of `χ ∘ S` is the inverse of the
series of `χ`. -/
theorem hSeries_antipode_mul (χ : SymmetricFunction R →ₐ[R] A) :
    hSeries (toConv (χ.toLinearMap ∘ₗ HopfAlgebraStruct.antipode R)) *
      hSeries (toConv χ.toLinearMap) = 1 := by
  rw [← map_mul, conv_antipode_mul, map_one]

/-- The series of `χ ∘ S` is `∑ (−1)ⁿ χ(e_n) Xⁿ`, from TauCeti's `S(h_n) = (−1)ⁿe_n`. -/
theorem coeff_hSeries_antipode (χ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    coeff n (hSeries (toConv (χ.toLinearMap ∘ₗ HopfAlgebraStruct.antipode R))) =
      (-1) ^ n * χ (es R n) := by
  rw [coeff_hSeries]
  simp [antipode_of_stableHsymm]

end Antipode

/-! ## Hecke characters and Satake parameters -/

section Hecke

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The character of `Λ` with `e₁ ↦ a`, `e₂ ↦ c` and `e_n ↦ 0` for `n ≥ 3`: evaluation at a pair
`α, β` with `α + β = a`, `αβ = c`, without choosing `α, β`. -/
def heckeChar (a c : A) : SymmetricFunction R →ₐ[R] A :=
  (MvPolynomial.aeval fun r => if r = 0 then a else if r = 1 then c else 0).comp
    (esymmAlgEquiv R).symm.toAlgHom

theorem heckeChar_es_succ (a c : A) (r : ℕ) :
    heckeChar (R := R) a c (es R (r + 1)) = if r = 0 then a else if r = 1 then c else 0 := by
  simp [heckeChar]

/-- **The antipode series of the Hecke character is `1 − aX + cX²`.** -/
theorem hSeries_antipode_heckeChar (a c : A) :
    hSeries (toConv ((heckeChar (R := R) a c).toLinearMap ∘ₗ HopfAlgebraStruct.antipode R)) =
      TauTrack.heckePoly a c := by
  ext n
  rw [coeff_hSeries_antipode, TauTrack.heckePoly]
  rcases n with _ | r
  · simp [es_zero]
  · rw [heckeChar_es_succ]
    rcases r with _ | _ | r
    · simp
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]

/-- **The series of the Hecke character is the Euler factor `1/(1 − aX + cX²)`.** -/
theorem hSeries_heckeChar_mul_heckePoly (a c : A) :
    hSeries (toConv (heckeChar (R := R) a c).toLinearMap) * TauTrack.heckePoly a c = 1 := by
  rw [← hSeries_antipode_heckeChar (R := R) a c, mul_comm, hSeries_antipode_mul]

/-- **A Hecke eigenform's coefficient at `p^k` is `h_k` of its Satake parameters.** If the Bell
series of `f` at `p` is inverse to `1 − aX + cX²`, then `f(p^k)` is the value of the Hecke
character on `h_k`. -/
theorem apply_prime_pow_eq_heckeChar {f : ArithmeticFunction A} {p : ℕ} {a c : A}
    (hf : TauTrack.bell p f * TauTrack.heckePoly a c = 1) (k : ℕ) :
    f (p ^ k) = heckeChar (R := R) a c (hs R k) := by
  have h := hSeries_heckeChar_mul_heckePoly (R := R) a c
  have e : TauTrack.bell p f = hSeries (toConv (heckeChar (R := R) a c).toLinearMap) := by
    calc TauTrack.bell p f
        = TauTrack.bell p f * (hSeries (toConv (heckeChar (R := R) a c).toLinearMap) *
            TauTrack.heckePoly a c) := by rw [h, mul_one]
      _ = (TauTrack.bell p f * TauTrack.heckePoly a c) *
            hSeries (toConv (heckeChar (R := R) a c).toLinearMap) := by ring
      _ = _ := by rw [hf, one_mul]
  have := congrArg (coeff k) e
  rw [TauTrack.coeff_bell, coeff_hSeries] at this
  exact this

/-- Witness for `apply_prime_pow_eq_heckeChar`: the Bell series of `ζ` at `2` is `1/(1 − X)`, so
`h_k(1, 0) = 1` for every `k`. -/
theorem heckeChar_one_zero_hs (k : ℕ) : heckeChar (R := ℤ) (1 : ℤ) 0 (hs ℤ k) = 1 := by
  have hf : TauTrack.bell 2 (ArithmeticFunction.zeta : ArithmeticFunction ℤ) *
      TauTrack.heckePoly 1 0 = 1 := by
    rw [TauTrack.bell_mul_heckePoly_eq_one_iff]
    refine ⟨by simp, by simp, fun e => by simp⟩
  rw [← apply_prime_pow_eq_heckeChar hf k]
  simp

end Hecke

end

end TauTrack.S73.EulerHopf
