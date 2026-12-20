module

public import TauTrack.HodgeRho.PsiCrossCone
public import TauTrack.HodgeRho.PairWeight
import all Mathlib.Tactic.Linter.Style
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.Geometry.Symplectic.AlmostComplex
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Data
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.HodgeRho.PairWeight
import all TauTrack.HodgeRho.PsiCross
import all TauTrack.HodgeRho.PsiCrossCone
import all TauTrack.S54.Gauss32
import all TauTrack.S56.LadderGauss
import all TauTrack.S56.RungMultiplicativeRho
import all TauTrack.S69.F1Form
import all TauTrack.S69.HeckeSplit
import all TauTrack.S69.PsiIdeal
import all TauTrack.Siegel.Hodge

/-!
# The squares `α²`, `β²` of the CM characters of `ℚ(ζ₁₂)` as ideal weights

`K = ℚ(ζ₁₂)` carries two CM characters pulled back from its imaginary quadratic subfields:
`α = ψ_i ∘ N_{K/ℚ(i)}` and `β = ψ_ρ ∘ N_{K/ℚ(ρ)}`, with `ψ_i` Hecke's character of
`E_i : y² = x³ − x` and `ψ_ρ` that of `E_ρ : y² + y = x³`. Their product is the cross character
`Ψ = αβ` (`PsiCross.lean`). Here the squares `α²` and `β²`, of infinity types `σ₁²σ₅²` and
`σ₁²σ₇²`, are built in the same way, together with their coordinate formulas on the mixed space.

* **On elements** (`alphaSqC`, `betaSqC`): `α²(π) = χ_i(N₁π)²` and `β²(π) = χ_ρ(N₂π)²`, both
  multiplicative, `1` on units and constant on associates (`alphaSqC_mul`,
  `alphaSqC_unit_mul`, `alphaSqC_associated`, and the same for `β²`), with
  **`α²β² = Ψ²`** (`alphaSqC_mul_betaSqC`). The bad primes are now separate: `α²(π) = 0` when
  `N(π)` is even and **`|α²(π)| = N(π)`** otherwise (`alphaSqC_eq_zero_of_not_coprime`,
  `norm_alphaSqC`); `β²(π) = 0` when `3 ∣ N(π)` and **`|β²(π)| = N(π)`** otherwise
  (`betaSqC_eq_zero_of_not_coprime`, `norm_betaSqC`).
* **On ideals** (`alphaSqHom`, `betaSqHom`): completely multiplicative maps
  `Ideal (𝓞 K) →*₀ ℂ` through the generator, vanishing exactly on the ideals of norm not prime to
  `2`, resp. `3` (`alphaSqHom_eq_zero_iff`, `betaSqHom_eq_zero_iff`), of modulus the norm
  otherwise (`norm_alphaSqHom`, `norm_betaSqHom`).
* **As TauCeti weights** (`alphaRaw`, `betaRaw`, `alphaZero`, `betaZero`): multiplicative ideal
  weights with bad primes above `2`, resp. `3`, and their unitary twists
  `α²₀ = α² · N^{−1}`, `β²₀ = β² · N^{−1}`, with
  `n · Σ_{N𝔞 = n} α²₀(𝔞) = Σ_{N𝔞 = n} α²(𝔞)` (`natCast_mul_normCoeff_alphaZero`, and the same
  for `β²`).
* **The second place** (`s₅`, `twist_embedding_place5`, `twist_not_embedding_place5`): the bit
  matching Mathlib's embedding at `place5` to `τ₅`; its negation matches it to `τ̄₅ = σ₇`.
* **The weights on lattice points** (`pairWeight_alpha_coord`, `pairWeight_beta_coord`): at
  `π = c₀ + c₁ζ + c₂ζ² + c₃ζ³`, the pair weights at `(place1, place5)` with bits `(s₀, s₅)` and
  `(s₀, !s₅)` are `σ₁(π)^k σ₅(π)^l` and `σ₁(π)^k σ₇(π)^l`.
* **The residue characters mod `12`** (`chiA`, `chiB`, `alphaSqC_coord`, `betaSqC_coord`):
  **`α²(π) = χ_A(π mod 12) · (σ₁(π) σ₅(π))²`** and
  **`β²(π) = χ_B(π mod 12) · (σ₁(π) σ₇(π))²`** for every `π`. The unit `χ_i(N₁π)/N₁π` depends
  on `N₁π mod (2 + 2i)` and the unit `χ_ρ(N₂π)/N₂π` on `N₂π mod 3` (`prim_div_congr`), and the
  parity of `N(π)`, resp. its class mod `3`, depends on `π mod 12` only
  (`isCoprime_normC_congr_of_dvd`). Unlike `Ψ`, `α²` survives at the primes above `3` and `β²`
  at the primes above `2`.

So `α²` and `β²` have the shape `a_ι · pairWeight` of a `PairDictionary` with `k = l = 2`, once
`τ₁` and `τ₅` are matched to Mathlib's embeddings by `s₀` and `s₅`.

Classical sources: Hecke (1918, 1920) for Grössencharaktere as a finite character times an
infinity type; Deuring (1953) for `L(E, s) = L(ψ, s)` of a CM curve, and for base change of
`ψ_i`, `ψ_ρ` to `K` by composition with the norm.
-/

@[expose] public section

open NumberField Ideal NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ComplexConjugate

namespace TauTrack.HodgeRho.PsiCross

open TauTrack TauTrack.S56 TauTrack.S69 TauTrack.S69.CycloTwelve TauTrack.S69.HeckeSplit
  TauTrack.S69.PsiIdeal TauTrack.Zeta12.JacobiHecke

local notation "ℤ[i]" => GaussianInt

/-! ### `α²` and `β²` on `𝓞 K` -/

/-- **`α²(π) = χ_i(N₁π)²`**, `N₁π = π σ₅(π) ∈ ℤ[i]`. -/
noncomputable def alphaSqC (x : 𝓞 Kz) : ℂ := chiI (n1 x) ^ 2

/-- **`β²(π) = χ_ρ(N₂π)²`**, `N₂π = π σ₇(π) ∈ ℤ[ω]`. -/
noncomputable def betaSqC (x : 𝓞 Kz) : ℂ := chiR (n2 x) ^ 2

theorem alphaSqC_mul (x y : 𝓞 Kz) : alphaSqC (x * y) = alphaSqC x * alphaSqC y := by
  rw [alphaSqC, alphaSqC, alphaSqC, n1_mul, chiI_mul, mul_pow]

theorem betaSqC_mul (x y : 𝓞 Kz) : betaSqC (x * y) = betaSqC x * betaSqC y := by
  rw [betaSqC, betaSqC, betaSqC, n2_mul, chiR_mul, mul_pow]

/-- **`α²β² = Ψ²`**. -/
theorem alphaSqC_mul_betaSqC (x : 𝓞 Kz) : alphaSqC x * betaSqC x = psiC x ^ 2 := by
  rw [alphaSqC, betaSqC, psiC, mul_pow]

theorem alphaSqC_one : alphaSqC 1 = 1 := by rw [alphaSqC, n1_one, chiI_one, one_pow]

theorem betaSqC_one : betaSqC 1 = 1 := by rw [betaSqC, n2_one, chiR_one, one_pow]

theorem n1_unit (u : (𝓞 Kz)ˣ) : n1 u * star (n1 u) = 1 := by
  rw [mul_star_eq]
  change ((normC (coords (u : 𝓞 Kz)) : ℤ) : ℤ[i]) = 1
  rw [normC_coords_unit]
  simp

theorem n2_unit (u : (𝓞 Kz)ˣ) : n2 u * star (n2 u) = 1 := by
  rw [mul_star_eqE]
  change ((ladderRho.nrm (n2 u) : ℤ) : Zω) = 1
  rw [nrm_n2, normC_coords_unit]
  simp

theorem alphaSqC_unit (u : (𝓞 Kz)ˣ) : alphaSqC u = 1 := by
  rw [alphaSqC, chiI_unit (n1_unit u), one_pow]

theorem betaSqC_unit (u : (𝓞 Kz)ˣ) : betaSqC u = 1 := by
  rw [betaSqC, chiR_unit (n2_unit u), one_pow]

theorem alphaSqC_unit_mul (u : (𝓞 Kz)ˣ) (x : 𝓞 Kz) : alphaSqC (u * x) = alphaSqC x := by
  rw [alphaSqC_mul, alphaSqC_unit, one_mul]

theorem betaSqC_unit_mul (u : (𝓞 Kz)ˣ) (x : 𝓞 Kz) : betaSqC (u * x) = betaSqC x := by
  rw [betaSqC_mul, betaSqC_unit, one_mul]

theorem alphaSqC_associated {x y : 𝓞 Kz} (h : Associated x y) : alphaSqC x = alphaSqC y := by
  obtain ⟨u, rfl⟩ := h
  rw [mul_comm, alphaSqC_unit_mul]

theorem betaSqC_associated {x y : 𝓞 Kz} (h : Associated x y) : betaSqC x = betaSqC y := by
  obtain ⟨u, rfl⟩ := h
  rw [mul_comm, betaSqC_unit_mul]

/-- `α²(π) = 0` when `N(π)` is even. -/
theorem alphaSqC_eq_zero_of_not_coprime {x : 𝓞 Kz} (h : ¬ IsCoprime (normC (coords x)) 2) :
    alphaSqC x = 0 := by
  rw [alphaSqC, chiI, prim_of_not_coprime _ (by rwa [nrm_n1]), map_zero, zero_pow two_ne_zero]

/-- `β²(π) = 0` when `3 ∣ N(π)`. -/
theorem betaSqC_eq_zero_of_not_coprime {x : 𝓞 Kz} (h : ¬ IsCoprime (normC (coords x)) 3) :
    betaSqC x = 0 := by
  rw [betaSqC, chiR, prim_of_not_coprime _ (by rwa [nrm_n2]), map_zero, zero_pow two_ne_zero]

/-- **`|α²(π)| = N(π)`** for `π` of odd norm. -/
theorem norm_alphaSqC {x : 𝓞 Kz} (h : IsCoprime (normC (coords x)) 2) :
    ‖alphaSqC x‖ = normC (coords x) := by
  rw [alphaSqC, norm_pow, sq_norm_chiI (by rwa [nrm_n1]), nrm_n1]

/-- **`|β²(π)| = N(π)`** for `π` of norm prime to `3`. -/
theorem norm_betaSqC {x : 𝓞 Kz} (h : IsCoprime (normC (coords x)) 3) :
    ‖betaSqC x‖ = normC (coords x) := by
  rw [betaSqC, norm_pow, sq_norm_chiR (by rwa [nrm_n2]), nrm_n2]

/-! ### `α²` and `β²` on ideals -/

theorem isCoprime_normC_iff_nat (x : 𝓞 Kz) (q : ℕ) :
    IsCoprime (normC (coords x)) q ↔ Nat.Coprime (absNorm (span {x})) q := by
  rw [← coord_coords x, absNorm_span_coord, coords_coord, ← Nat.isCoprime_iff_coprime,
    Int.toNat_of_nonneg (normC_nonneg _)]

theorem not_isUnit_two : ¬ IsUnit (2 : ℤ) := by
  rw [Int.isUnit_iff]
  norm_num

theorem not_isUnit_three : ¬ IsUnit (3 : ℤ) := by
  rw [Int.isUnit_iff]
  norm_num

theorem not_isCoprime_normC_coords_zero {d : ℤ} (hd : ¬ IsUnit d) :
    ¬ IsCoprime (normC (coords (0 : 𝓞 Kz))) d := by
  rw [coords_zero]
  simpa [normC, normI, isCoprime_zero_left] using hd

/-- A prime whose norm is not prime to `n` divides `(n)`. -/
theorem dvd_span_natCast_of_not_coprime (n : ℕ) (P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz))
    (h : ¬ Nat.Coprime (absNorm P.asIdeal) n) : P.asIdeal ∣ span {(n : 𝓞 Kz)} := by
  have := P.isMaximal
  obtain ⟨q, k, -, hq, hqp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal
  rw [hN] at h
  obtain ⟨r, hr⟩ : q ∣ n := by
    by_contra hd
    exact h (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hqp).mpr hd))
  rw [Ideal.dvd_iff_le, span_singleton_le_iff_mem, hr, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hq

/-- `α²` of the generator. -/
noncomputable def alphaSqI (I : Ideal (𝓞 Kz)) : ℂ := alphaSqC (Submodule.IsPrincipal.generator I)

/-- `β²` of the generator. -/
noncomputable def betaSqI (I : Ideal (𝓞 Kz)) : ℂ := betaSqC (Submodule.IsPrincipal.generator I)

theorem alphaSqI_span (x : 𝓞 Kz) : alphaSqI (span {x}) = alphaSqC x := by
  apply alphaSqC_associated
  rw [← span_singleton_eq_span_singleton, Ideal.span_singleton_generator]

theorem betaSqI_span (x : 𝓞 Kz) : betaSqI (span {x}) = betaSqC x := by
  apply betaSqC_associated
  rw [← span_singleton_eq_span_singleton, Ideal.span_singleton_generator]

/-- **`α²` on the ideals of `ℤ[ζ₁₂]`**, completely multiplicative. -/
noncomputable def alphaSqHom : Ideal (𝓞 Kz) →*₀ ℂ where
  toFun := alphaSqI
  map_zero' := by
    show alphaSqI 0 = 0
    rw [show (0 : Ideal (𝓞 Kz)) = span {0} from (Ideal.span_singleton_eq_bot.mpr rfl).symm,
      alphaSqI_span, alphaSqC_eq_zero_of_not_coprime (not_isCoprime_normC_coords_zero
        not_isUnit_two)]
  map_one' := by rw [one_eq_top, ← span_singleton_one, alphaSqI_span, alphaSqC_one]
  map_mul' I J := by
    obtain ⟨x, rfl⟩ := exists_span I
    obtain ⟨y, rfl⟩ := exists_span J
    rw [span_singleton_mul_span_singleton, alphaSqI_span, alphaSqI_span, alphaSqI_span,
      alphaSqC_mul]

/-- **`β²` on the ideals of `ℤ[ζ₁₂]`**, completely multiplicative. -/
noncomputable def betaSqHom : Ideal (𝓞 Kz) →*₀ ℂ where
  toFun := betaSqI
  map_zero' := by
    show betaSqI 0 = 0
    rw [show (0 : Ideal (𝓞 Kz)) = span {0} from (Ideal.span_singleton_eq_bot.mpr rfl).symm,
      betaSqI_span, betaSqC_eq_zero_of_not_coprime (not_isCoprime_normC_coords_zero
        not_isUnit_three)]
  map_one' := by rw [one_eq_top, ← span_singleton_one, betaSqI_span, betaSqC_one]
  map_mul' I J := by
    obtain ⟨x, rfl⟩ := exists_span I
    obtain ⟨y, rfl⟩ := exists_span J
    rw [span_singleton_mul_span_singleton, betaSqI_span, betaSqI_span, betaSqI_span,
      betaSqC_mul]

theorem alphaSqHom_span (x : 𝓞 Kz) : alphaSqHom (Ideal.span {x}) = alphaSqC x := alphaSqI_span x

theorem betaSqHom_span (x : 𝓞 Kz) : betaSqHom (Ideal.span {x}) = betaSqC x := betaSqI_span x

/-- **`α²(𝔞) = 0` exactly when `N𝔞` is even.** -/
theorem alphaSqHom_eq_zero_iff (I : Ideal (𝓞 Kz)) :
    alphaSqHom I = 0 ↔ ¬ Nat.Coprime (absNorm I) 2 := by
  obtain ⟨x, rfl⟩ := exists_span I
  rw [alphaSqHom_span, ← isCoprime_normC_iff_nat]
  constructor
  · intro h0 hc
    have := norm_alphaSqC hc
    rw [h0, norm_zero] at this
    have h0' : normC (coords x) = 0 := by exact_mod_cast this.symm
    rw [h0', isCoprime_zero_left] at hc
    exact not_isUnit_two hc
  · exact alphaSqC_eq_zero_of_not_coprime

/-- **`β²(𝔞) = 0` exactly when `3 ∣ N𝔞`.** -/
theorem betaSqHom_eq_zero_iff (I : Ideal (𝓞 Kz)) :
    betaSqHom I = 0 ↔ ¬ Nat.Coprime (absNorm I) 3 := by
  obtain ⟨x, rfl⟩ := exists_span I
  rw [betaSqHom_span, ← isCoprime_normC_iff_nat]
  constructor
  · intro h0 hc
    have := norm_betaSqC hc
    rw [h0, norm_zero] at this
    have h0' : normC (coords x) = 0 := by exact_mod_cast this.symm
    rw [h0', isCoprime_zero_left] at hc
    exact not_isUnit_three hc
  · exact betaSqC_eq_zero_of_not_coprime

/-- `|α²(𝔞)| = N𝔞` on the ideals of odd norm. -/
theorem norm_alphaSqHom {I : Ideal (𝓞 Kz)} (h : Nat.Coprime (absNorm I) 2) :
    ‖alphaSqHom I‖ = absNorm I := by
  obtain ⟨x, rfl⟩ := exists_span I
  rw [alphaSqHom_span, norm_alphaSqC ((isCoprime_normC_iff_nat x 2).mpr h), ← coord_coords x,
    absNorm_span_coord, coords_coord]
  exact_mod_cast (Int.toNat_of_nonneg (normC_nonneg _)).symm

/-- `|β²(𝔞)| = N𝔞` on the ideals of norm prime to `3`. -/
theorem norm_betaSqHom {I : Ideal (𝓞 Kz)} (h : Nat.Coprime (absNorm I) 3) :
    ‖betaSqHom I‖ = absNorm I := by
  obtain ⟨x, rfl⟩ := exists_span I
  rw [betaSqHom_span, norm_betaSqC ((isCoprime_normC_iff_nat x 3).mpr h), ← coord_coords x,
    absNorm_span_coord, coords_coord]
  exact_mod_cast (Int.toNat_of_nonneg (normC_nonneg _)).symm

/-- The primes killed by `α²` lie above `2`. -/
theorem dvd_two_of_alphaSqHom_eq_zero (P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz))
    (h : alphaSqHom P.asIdeal = 0) : P.asIdeal ∣ span {(2 : 𝓞 Kz)} := by
  have := dvd_span_natCast_of_not_coprime 2 P ((alphaSqHom_eq_zero_iff _).mp h)
  rwa [Nat.cast_ofNat] at this

/-- The primes killed by `β²` lie above `3`. -/
theorem dvd_three_of_betaSqHom_eq_zero (P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz))
    (h : betaSqHom P.asIdeal = 0) : P.asIdeal ∣ span {(3 : 𝓞 Kz)} := by
  have := dvd_span_natCast_of_not_coprime 3 P ((betaSqHom_eq_zero_iff _).mp h)
  rwa [Nat.cast_ofNat] at this

/-! ### TauCeti weights -/

/-- **`α²` as a TauCeti multiplicative ideal weight**: values of modulus `N𝔞`, bad primes those
above `2`. -/
noncomputable def alphaRaw : TauCeti.MultiplicativeIdealWeight Kz where
  toMonoidWithZeroHom := alphaSqHom
  finite_setOf_apply_eq_zero := by
    refine (Ideal.finite_factors (I := span {(2 : 𝓞 Kz)}) ?_).subset
      fun P hP ↦ dvd_two_of_alphaSqHom_eq_zero P hP
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    norm_num

/-- **`β²` as a TauCeti multiplicative ideal weight**: values of modulus `N𝔞`, bad primes those
above `3`. -/
noncomputable def betaRaw : TauCeti.MultiplicativeIdealWeight Kz where
  toMonoidWithZeroHom := betaSqHom
  finite_setOf_apply_eq_zero := by
    refine (Ideal.finite_factors (I := span {(3 : 𝓞 Kz)}) ?_).subset
      fun P hP ↦ dvd_three_of_betaSqHom_eq_zero P hP
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    norm_num

theorem alphaRaw_apply (I : Ideal (𝓞 Kz)) : alphaRaw I = alphaSqHom I := rfl

theorem betaRaw_apply (I : Ideal (𝓞 Kz)) : betaRaw I = betaSqHom I := rfl

theorem absNorm_asIdeal_ne_zero (P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz)) :
    (absNorm P.asIdeal : ℝ) ≠ 0 := by
  have : absNorm P.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact P.ne_bot
  exact_mod_cast this

theorem norm_alphaRaw_prime (P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz))
    (hP : P ∉ alphaRaw.badPrimes) :
    ‖TauCeti.MultiplicativeIdealWeight.normTwist 1 alphaRaw P.asIdeal‖ = 1 := by
  rw [TauCeti.MultiplicativeIdealWeight.mem_badPrimes, alphaRaw_apply] at hP
  have hc : Nat.Coprime (absNorm P.asIdeal) 2 := by
    by_contra h
    exact hP ((alphaSqHom_eq_zero_iff _).mpr h)
  rw [TauCeti.MultiplicativeIdealWeight.normTwist_apply, alphaRaw_apply, Complex.cpow_neg_one,
    norm_mul, norm_alphaSqHom hc, norm_inv, Complex.norm_natCast,
    mul_inv_cancel₀ (absNorm_asIdeal_ne_zero P)]

theorem norm_betaRaw_prime (P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz))
    (hP : P ∉ betaRaw.badPrimes) :
    ‖TauCeti.MultiplicativeIdealWeight.normTwist 1 betaRaw P.asIdeal‖ = 1 := by
  rw [TauCeti.MultiplicativeIdealWeight.mem_badPrimes, betaRaw_apply] at hP
  have hc : Nat.Coprime (absNorm P.asIdeal) 3 := by
    by_contra h
    exact hP ((betaSqHom_eq_zero_iff _).mpr h)
  rw [TauCeti.MultiplicativeIdealWeight.normTwist_apply, betaRaw_apply, Complex.cpow_neg_one,
    norm_mul, norm_betaSqHom hc, norm_inv, Complex.norm_natCast,
    mul_inv_cancel₀ (absNorm_asIdeal_ne_zero P)]

/-- **`α²₀ = α² · N^{−1}`, a unitary ideal weight on `ℤ[ζ₁₂]`.** -/
noncomputable def alphaZero : TauCeti.UnitaryIdealWeight Kz :=
  ⟨TauCeti.MultiplicativeIdealWeight.normTwist 1 alphaRaw, fun P hP ↦
    norm_alphaRaw_prime P (by
      rwa [TauCeti.MultiplicativeIdealWeight.badPrimes_normTwist] at hP)⟩

/-- **`β²₀ = β² · N^{−1}`, a unitary ideal weight on `ℤ[ζ₁₂]`.** -/
noncomputable def betaZero : TauCeti.UnitaryIdealWeight Kz :=
  ⟨TauCeti.MultiplicativeIdealWeight.normTwist 1 betaRaw, fun P hP ↦
    norm_betaRaw_prime P (by
      rwa [TauCeti.MultiplicativeIdealWeight.badPrimes_normTwist] at hP)⟩

theorem alphaZero_apply (I : Ideal (𝓞 Kz)) :
    alphaZero.val I = alphaSqHom I * (absNorm I : ℂ)⁻¹ := by
  show TauCeti.MultiplicativeIdealWeight.normTwist 1 alphaRaw I = _
  rw [TauCeti.MultiplicativeIdealWeight.normTwist_apply, alphaRaw_apply, Complex.cpow_neg_one]

theorem betaZero_apply (I : Ideal (𝓞 Kz)) :
    betaZero.val I = betaSqHom I * (absNorm I : ℂ)⁻¹ := by
  show TauCeti.MultiplicativeIdealWeight.normTwist 1 betaRaw I = _
  rw [TauCeti.MultiplicativeIdealWeight.normTwist_apply, betaRaw_apply, Complex.cpow_neg_one]

/-- **`n · Σ_{N𝔞 = n} α²₀(𝔞) = Σ_{N𝔞 = n} α²(𝔞)`.** -/
theorem natCast_mul_normCoeff_alphaZero (n : ℕ) :
    (n : ℂ) * TauCeti.normCoeff Kz alphaZero.toIdealArithmeticFunction n =
      TauCeti.normCoeff Kz alphaRaw.toIdealArithmeticFunction n := by
  have h := TauCeti.MultiplicativeIdealWeight.normCoeff_normTwist 1 alphaRaw n
  rw [Complex.cpow_neg_one] at h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, zero_mul, ArithmeticFunction.map_zero]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    show (n : ℂ) * TauCeti.normCoeff Kz
      (TauCeti.MultiplicativeIdealWeight.normTwist 1 alphaRaw).toIdealArithmeticFunction n = _
    rw [h, mul_comm, mul_assoc, inv_mul_cancel₀ hn', mul_one]

/-- **`n · Σ_{N𝔞 = n} β²₀(𝔞) = Σ_{N𝔞 = n} β²(𝔞)`.** -/
theorem natCast_mul_normCoeff_betaZero (n : ℕ) :
    (n : ℂ) * TauCeti.normCoeff Kz betaZero.toIdealArithmeticFunction n =
      TauCeti.normCoeff Kz betaRaw.toIdealArithmeticFunction n := by
  have h := TauCeti.MultiplicativeIdealWeight.normCoeff_normTwist 1 betaRaw n
  rw [Complex.cpow_neg_one] at h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, zero_mul, ArithmeticFunction.map_zero]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    show (n : ℂ) * TauCeti.normCoeff Kz
      (TauCeti.MultiplicativeIdealWeight.normTwist 1 betaRaw).toIdealArithmeticFunction n = _
    rw [h, mul_comm, mul_assoc, inv_mul_cancel₀ hn', mul_one]

/-! ### The place of `τ₅` -/

open Classical in
/-- **Whether Mathlib's embedding at `place5` is `τ̄₅`** rather than `τ₅`. -/
noncomputable def s₅ : Bool := if (place5 : InfinitePlace Kz).embedding = tau5 then false else true

/-- `τ_{s₅}` of Mathlib's embedding at `place5` is `τ₅`. -/
theorem twist_embedding_place5 (y : Kz) :
    twist s₅ ((place5 : InfinitePlace Kz).embedding y) = tau5 y := by
  have hp : (place5 : InfinitePlace Kz) = InfinitePlace.mk tau5 := rfl
  unfold s₅
  split_ifs with h
  · rw [h]
    rfl
  · rcases embedding_mk_eq tau5 with e | e
    · exact absurd (hp ▸ e) h
    · rw [hp, e, ComplexEmbedding.conjugate_coe_eq]
      simp [twist]

theorem twist_not (s : Bool) (z : ℂ) : twist (!s) z = conj (twist s z) := by
  cases s <;> simp [twist]

/-- `τ_{!s₅}` of Mathlib's embedding at `place5` is `τ̄₅`. -/
theorem twist_not_embedding_place5 (y : Kz) :
    twist (!s₅) ((place5 : InfinitePlace Kz).embedding y) = conj (tau5 y) := by
  rw [twist_not, twist_embedding_place5]

/-! ### The pair weights on lattice points -/

/-- **The pair weight of `α²` at `π = c₀ + c₁ζ + c₂ζ² + c₃ζ³`** is `σ₁(π)^k σ₅(π)^l`. -/
theorem pairWeight_alpha_coord (k l : ℕ) (c : Fin 4 → ℤ) :
    pairWeight place1 place5 s₀ s₅ k l (mixedEmbedding Kz (coord c : Kz)) =
      sig c F1Form.w24 1 ^ k * sig c F1Form.w24 5 ^ l := by
  rw [pairWeight, mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex,
    twist_embedding_place1, twist_embedding_place5, tau1_coord, tau5_coord]

/-- **The pair weight of `β²` at `π = c₀ + c₁ζ + c₂ζ² + c₃ζ³`** is `σ₁(π)^k σ₇(π)^l`. -/
theorem pairWeight_beta_coord (k l : ℕ) (c : Fin 4 → ℤ) :
    pairWeight place1 place5 s₀ (!s₅) k l (mixedEmbedding Kz (coord c : Kz)) =
      sig c F1Form.w24 1 ^ k * sig c F1Form.w24 7 ^ l := by
  rw [pairWeight, mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex,
    twist_embedding_place1, twist_not_embedding_place5, tau1_coord, conj_tau5_coord]

/-! ### The residue characters mod `12` -/

theorem normC_ne_zero_of_isCoprime {c : Fin 4 → ℤ} {d : ℤ} (h : IsCoprime (normC c) d)
    (hd : ¬ IsUnit d) : normC c ≠ 0 := by
  intro h0
  rw [h0, isCoprime_zero_left] at h
  exact hd h

theorem toComplex_toGI_ne_zero_of_ne {c : Fin 4 → ℤ} (h : normC c ≠ 0) :
    GaussianInt.toComplex (toGI (normI c)) ≠ 0 := by
  intro h0
  have e := sq_norm_toComplex (toGI (normI c))
  rw [h0, norm_zero, nrm_toGI_normI] at e
  exact h (by exact_mod_cast (by rw [← e]; norm_num : ((normC c : ℤ) : ℝ) = 0))

theorem embRhoC_toZw_ne_zero_of_ne {c : Fin 4 → ℤ} (h : normC c ≠ 0) :
    embRhoC (toZw (normRho c)) ≠ 0 := by
  intro h0
  have e := PsiLSeries.norm_embR (toZw (normRho c))
  rw [← embRhoC_apply, h0, norm_zero, nrm_toZw_normRho] at e
  exact h (by exact_mod_cast (by rw [← e]; norm_num : ((normC c : ℤ) : ℝ) = 0))

/-- **Coprimality of `N(π)` to a divisor of `12` depends on `π mod 12` only.** -/
theorem isCoprime_normC_congr_of_dvd {c c' : Fin 4 → ℤ}
    (h : ∀ k, (c k : ZMod 12) = (c' k : ZMod 12)) {d : ℤ} (hd : d ∣ 12)
    (hc : IsCoprime (normC c) d) : IsCoprime (normC c') d := by
  obtain ⟨z, hz⟩ := dvd_trans hd (normC_congr h)
  have e : normC c' = normC c + d * z := by linarith
  rw [e]
  exact hc.add_mul_left_left z

theorem chiI_toGI_eq_zero {c : Fin 4 → ℤ} (h : ¬ IsCoprime (normC c) 2) :
    chiI (toGI (normI c)) = 0 := by
  rw [chiI, prim_of_not_coprime _ (by rwa [nrm_toGI_normI]), map_zero]

theorem chiR_toZw_eq_zero {c : Fin 4 → ℤ} (h : ¬ IsCoprime (normC c) 3) :
    chiR (toZw (normRho c)) = 0 := by
  rw [chiR, prim_of_not_coprime _ (by rwa [nrm_toZw_normRho]), map_zero]

/-- **The character `χ_A` mod `12`**: the square of the unit `χ_i(N₁ξ)/N₁ξ` at the lift `ξ` of
`β`; it is `0` when `N(ξ)` is even. -/
noncomputable def chiA (β : Fin 4 → ZMod 12) : ℂ := unitI (toGI (normI (liftC β))) ^ 2

/-- **The character `χ_B` mod `12`**: the square of the unit `χ_ρ(N₂ξ)/N₂ξ` at the lift `ξ` of
`β`; it is `0` when `3 ∣ N(ξ)`. -/
noncomputable def chiB (β : Fin 4 → ZMod 12) : ℂ := unitR (toZw (normRho (liftC β))) ^ 2

/-- **`α²(π) = χ_A(π mod 12) · (σ₁(π) σ₅(π))²`.** -/
theorem alphaSqC_coord (c : Fin 4 → ℤ) :
    alphaSqC (coord c) = chiA (fun k ↦ (c k : ZMod 12)) *
      (sig c F1Form.w24 1 * sig c F1Form.w24 5) ^ 2 := by
  set c₀ := liftC (fun k ↦ (c k : ZMod 12)) with hc₀
  have hz : ∀ k, (c₀ k : ZMod 12) = (c k : ZMod 12) := cast_liftC c
  have hz' : ∀ k, (c k : ZMod 12) = (c₀ k : ZMod 12) := fun k ↦ (hz k).symm
  have hchi : chiA (fun k ↦ (c k : ZMod 12)) = unitI (toGI (normI c₀)) ^ 2 := rfl
  have e : alphaSqC (coord c) = chiI (toGI (normI c)) ^ 2 := by
    rw [alphaSqC, n1, coords_coord]
  by_cases h : IsCoprime (normC c) 2
  · have h₀ := isCoprime_normC_congr_of_dvd hz' (by norm_num) h
    have hne := toComplex_toGI_ne_zero_of_ne (normC_ne_zero_of_isCoprime h not_isUnit_two)
    have hne₀ := toComplex_toGI_ne_zero_of_ne (normC_ne_zero_of_isCoprime h₀ not_isUnit_two)
    have eI : unitI (toGI (normI c)) = unitI (toGI (normI c₀)) := by
      unfold unitI chiI
      exact prim_div_congr ladderGauss GaussianInt.toComplex (a := toGI (normI c₀))
        (a' := toGI (normI c)) h₀ h (gauss_c_dvd hz) hne₀ hne
    have hI : chiI (toGI (normI c)) =
        unitI (toGI (normI c)) * GaussianInt.toComplex (toGI (normI c)) :=
      (div_mul_cancel₀ _ hne).symm
    rw [e, hI, eI, toComplex_toGI_normI, hchi]
    ring
  · have h₀ : ¬ IsCoprime (normC c₀) 2 := fun h' ↦
      h (isCoprime_normC_congr_of_dvd hz (by norm_num) h')
    rw [e, hchi, unitI, chiI_toGI_eq_zero h, chiI_toGI_eq_zero h₀, zero_div]
    ring

/-- **`β²(π) = χ_B(π mod 12) · (σ₁(π) σ₇(π))²`.** -/
theorem betaSqC_coord (c : Fin 4 → ℤ) :
    betaSqC (coord c) = chiB (fun k ↦ (c k : ZMod 12)) *
      (sig c F1Form.w24 1 * sig c F1Form.w24 7) ^ 2 := by
  set c₀ := liftC (fun k ↦ (c k : ZMod 12)) with hc₀
  have hz : ∀ k, (c₀ k : ZMod 12) = (c k : ZMod 12) := cast_liftC c
  have hz' : ∀ k, (c k : ZMod 12) = (c₀ k : ZMod 12) := fun k ↦ (hz k).symm
  have hchi : chiB (fun k ↦ (c k : ZMod 12)) = unitR (toZw (normRho c₀)) ^ 2 := rfl
  have e : betaSqC (coord c) = chiR (toZw (normRho c)) ^ 2 := by
    rw [betaSqC, n2, coords_coord]
  by_cases h : IsCoprime (normC c) 3
  · have h₀ := isCoprime_normC_congr_of_dvd hz' (by norm_num) h
    have hne := embRhoC_toZw_ne_zero_of_ne (normC_ne_zero_of_isCoprime h not_isUnit_three)
    have hne₀ := embRhoC_toZw_ne_zero_of_ne (normC_ne_zero_of_isCoprime h₀ not_isUnit_three)
    have eR : unitR (toZw (normRho c)) = unitR (toZw (normRho c₀)) := by
      unfold unitR chiR
      exact prim_div_congr ladderRho embRhoC (a := toZw (normRho c₀))
        (a' := toZw (normRho c)) (by rwa [nrm_toZw_normRho]) (by rwa [nrm_toZw_normRho])
        (rho_c_dvd hz) hne₀ hne
    have hR : chiR (toZw (normRho c)) = unitR (toZw (normRho c)) * embRhoC (toZw (normRho c)) :=
      (div_mul_cancel₀ _ hne).symm
    rw [e, hR, eR, embRhoC_toZw_normRho, hchi]
    ring
  · have h₀ : ¬ IsCoprime (normC c₀) 3 := fun h' ↦
      h (isCoprime_normC_congr_of_dvd hz (by norm_num) h')
    rw [e, hchi, unitR, chiR_toZw_eq_zero h, chiR_toZw_eq_zero h₀, zero_div]
    ring

end TauTrack.HodgeRho.PsiCross
