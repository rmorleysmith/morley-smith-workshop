module

public import TauTrack.HodgeRho.CrossEdge
import all Mathlib.Tactic.Linter.Style
import all Mathlib.Tactic.Widget.LibraryRewrite
import all TauCeti.FieldTheory.FunctionField.Divisor.Principal
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Data
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauCeti.Topology.PathComponent
import all TauTrack.HodgeRho.CrossEdge
import all TauTrack.S54.Gauss32
import all TauTrack.S56.LadderGauss
import all TauTrack.S56.LadderMul
import all TauTrack.S56.RungMultiplicative
import all TauTrack.S56.RungMultiplicativeRho
import all TauTrack.S69.F1Form
import all TauTrack.S69.HeckeSplit
import all TauTrack.S69.PsiIdeal
import all TauTrack.S69.ThetaCoeffs
import all TauTrack.Siegel.Hodge

/-!
# The cross character `Ψ₀` on the ideals of `ℤ[ζ₁₂]`

`L(H¹(E_i) ⊗ H¹(E_ρ), s)` is the `L`-function of one Hecke character of `K = ℚ(ζ₁₂)`
(`CrossTerm.lean`, Mackey). Here that character is built as a TauCeti `UnitaryIdealWeight`, the
algebraic half of `CrossHeckeInput` (`CrossEdge.lean`).

* **Primary associates in a `LadderRing`** (`prim`): `ε·g ≡ 1` modulo the conductor, for `g` of
  norm prime to the rational conductor `f`, and `0` otherwise. It is completely multiplicative
  (`prim_mul`), commutes with conjugation (`prim_star`), kills units (`prim_unit`), fixes
  primary elements (`prim_primary`) and keeps the norm (`prim_mul_star`). In `ℤ[i]` (conductor
  `2 + 2i`) this is Hecke's character `ψ_i` of `E_i : y² = x³ − x` (32a2); in `ℤ[ω]` (conductor
  `3`) it is `ψ_ρ` of `E_ρ : y² + y = x³` (27a3).
* **The two characters in `ℂ`** (`chiI`, `chiR`): `|χ_i(α)|² = N(α)`, `|χ_ρ(β)|² = N(β)` on
  elements prime to the conductor (`sq_norm_chiI`, `sq_norm_chiR`).
* **`Ψ(π) = χ_i(N₁π) χ_ρ(N₂π)`** (`psiC`) with S69's norm maps `N₁ : 𝓞 K → ℤ[i]`,
  `N₂ : 𝓞 K → ℤ[ω]`: multiplicative and unit-invariant (`psiC_mul`, `psiC_unit_mul`), zero
  exactly on the elements of norm not prime to `6` (`psiC_eq_zero_of_not_coprime`), and
  **`|Ψ(π)| = N(π)`** otherwise (`norm_psiC`).
* **On ideals** (`psiCHom`): `Ψ((π)) = Ψ(π)` on the principal ideal ring `𝓞 K`, killing only the
  primes above `2` and `3` (`psiRaw`, a `MultiplicativeIdealWeight`).
* **`Ψ₀ = Ψ · N^{−1}`** (`psiZero`): TauCeti's norm twist by `1`, **a `UnitaryIdealWeight`**
  (`norm_psiRaw_prime`), with `n · Σ_{N𝔞 = n} Ψ₀(𝔞) = Σ_{N𝔞 = n} Ψ(𝔞)`
  (`natCast_mul_normCoeff_psiZero`).

The coefficient identity `Σ_{N𝔞 = n} Ψ(𝔞) = c(n)` is `PsiCrossLocal.lean`.

Classical sources: Hecke (1918, 1920) for Grössencharaktere and their `L`-functions; Deuring
(1953) for `L(E, s) = L(ψ, s)` of a CM curve; the primary normalisations of `ψ_i` and `ψ_ρ` are
Gauss's (`a_p = −2m`, S54 `gauss32`) and Jacobi's (`4p = a² + 27d²`, S54 `gauss27`).
-/

@[expose] public section

open NumberField Ideal
open scoped nonZeroDivisors

namespace TauTrack.HodgeRho.PsiCross

open TauTrack TauTrack.S56 TauTrack.S69 TauTrack.S69.CycloTwelve TauTrack.S69.HeckeSplit
  TauTrack.S69.PsiIdeal

local notation "ℤ[i]" => GaussianInt

open Lean.Parser.Tactic in
/-- Unfold the coordinates in `ℤ[ω]`. -/
local macro "qs" loc:(location)? : tactic =>
  `(tactic| simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_id] $[$loc]?)

/-! ### Primary associates in a `LadderRing` -/

section Prim

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [StarRing R] (L : LadderRing R)

/-- **The primary associate** of `g`: the unique `εg ≡ 1` modulo the conductor, `ε` a unit, when
the norm of `g` is prime to `f`; `0` otherwise. -/
noncomputable def prim (g : R) : R :=
  if h : IsCoprime (L.nrm g) L.f then (L.exists_primary g h).choose * g else 0

theorem prim_spec {g : R} (h : IsCoprime (L.nrm g) L.f) :
    ∃ u : R, u * star u = 1 ∧ prim L g = u * g ∧ L.Primary (prim L g) := by
  obtain ⟨-, -, hus, hprim⟩ := (L.exists_primary g h).choose_spec
  exact ⟨_, hus, by simp only [prim, h, ↓reduceDIte],
    by simp only [prim, h, ↓reduceDIte]; exact hprim⟩

theorem prim_of_not_coprime {g : R} (h : ¬ IsCoprime (L.nrm g) L.f) : prim L g = 0 := by
  simp only [prim, h, ↓reduceDIte]

theorem nrm_star (g : R) : L.nrm (star g) = L.nrm g :=
  L.nrm_eq (by rw [star_star, mul_comm, L.mul_star])

theorem nrm_unit {u : R} (hu : u * star u = 1) : L.nrm u = 1 :=
  L.nrm_eq (N := 1) (by rw [hu]; simp)

/-- Two primary elements that are associates are equal. -/
theorem eq_of_primary {a b u : R} (ha : L.Primary a) (hb : L.Primary b) (hu : u * star u = 1)
    (hab : a = u * b) : a = b := by
  have hw : L.Primary u := L.primary_of_mul (a := b) (b := u) (by rwa [mul_comm, ← hab]) hb
  rw [hab, L.primary_unit u hu hw, one_mul]

/-- A primary associate of `g` is `prim g`. -/
theorem prim_eq {g a u : R} (h : IsCoprime (L.nrm g) L.f) (ha : L.Primary a)
    (hu : u * star u = 1) (hag : a = u * g) : prim L g = a := by
  obtain ⟨v, hv, hpv, hprim⟩ := prim_spec L h
  refine eq_of_primary L hprim ha (u := v * star u) ?_ ?_
  · rw [star_mul', star_star]
    linear_combination (v * star v) * hu + hv
  · rw [hpv, hag]
    linear_combination (-(v * g)) * hu

theorem prim_primary {a : R} (ha : L.Primary a) : prim L a = a :=
  prim_eq L (L.coprime_of_primary a ha) ha (u := 1) (by rw [star_one, one_mul]) (by rw [one_mul])

theorem prim_one : prim L 1 = 1 := prim_primary L L.primary_one

/-- **`prim` is completely multiplicative.** -/
theorem prim_mul (g h : R) : prim L (g * h) = prim L g * prim L h := by
  by_cases hg : IsCoprime (L.nrm g) L.f
  · by_cases hh : IsCoprime (L.nrm h) L.f
    · obtain ⟨u, hu, hug, hpg⟩ := prim_spec L hg
      obtain ⟨v, hv, hvh, hph⟩ := prim_spec L hh
      refine prim_eq L (by rw [L.nrm_mul]; exact hg.mul_left hh) (L.primary_mul hpg hph)
        (u := u * v) ?_ (by rw [hug, hvh]; ring)
      rw [star_mul']
      linear_combination (u * star u) * hv + hu
    · rw [prim_of_not_coprime L (by rw [L.nrm_mul]; exact fun h' ↦ hh h'.of_mul_left_right),
        prim_of_not_coprime L hh, mul_zero]
  · rw [prim_of_not_coprime L (by rw [L.nrm_mul]; exact fun h' ↦ hg h'.of_mul_left_left),
      prim_of_not_coprime L hg, zero_mul]

theorem prim_pow (g : R) (n : ℕ) : prim L (g ^ n) = prim L g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, prim_one]
  | succ n ih => rw [pow_succ, prim_mul, ih, pow_succ]

/-- **`prim` commutes with conjugation**, since the conductor divides its conjugate. -/
theorem prim_star (g : R) : prim L (star g) = star (prim L g) := by
  by_cases hg : IsCoprime (L.nrm g) L.f
  · obtain ⟨u, hu, hug, hpg⟩ := prim_spec L hg
    refine prim_eq L (by rwa [nrm_star]) (L.primary_star hpg) (u := star u)
      (by rw [star_star, mul_comm, hu]) (by rw [hug, star_mul'])
  · rw [prim_of_not_coprime L hg, prim_of_not_coprime L (by rwa [nrm_star]), star_zero]

/-- **Units are invisible**: `prim u = 1`. -/
theorem prim_unit {u : R} (hu : u * star u = 1) : prim L u = 1 := by
  have hc : IsCoprime (L.nrm u) L.f := by rw [nrm_unit L hu]; exact isCoprime_one_left
  obtain ⟨v, hv, hpv, hprim⟩ := prim_spec L hc
  refine L.primary_unit _ ?_ hprim
  rw [hpv, star_mul']
  linear_combination (v * star v) * hu + hv

theorem prim_unit_mul {u : R} (hu : u * star u = 1) (g : R) : prim L (u * g) = prim L g := by
  rw [prim_mul, prim_unit L hu, one_mul]

/-- `prim` of a monomial `u xʲ yᵐ` in primary `x`, `y`. -/
theorem prim_mono {u x y : R} (hu : u * star u = 1) (hx : L.Primary x) (hy : L.Primary y)
    (j m : ℕ) : prim L (u * x ^ j * y ^ m) = x ^ j * y ^ m := by
  rw [mul_assoc, prim_unit_mul L hu, prim_mul, prim_pow, prim_pow, prim_primary L hx,
    prim_primary L hy]

/-- **`prim` keeps the norm**: `prim g · conj(prim g) = N(g)`. -/
theorem prim_mul_star {g : R} (h : IsCoprime (L.nrm g) L.f) :
    prim L g * star (prim L g) = (L.nrm g : R) := by
  obtain ⟨u, hu, hug, -⟩ := prim_spec L h
  rw [hug, star_mul', ← L.mul_star]
  linear_combination (g * star g) * hu

theorem nrm_prim {g : R} (h : IsCoprime (L.nrm g) L.f) : L.nrm (prim L g) = L.nrm g :=
  L.nrm_eq (prim_mul_star L h)

end Prim

/-! ### The two characters in `ℂ` -/

/-- `ℤ[ω] → ℂ`, `ω ↦ e^{2πi/3}` (S69's `embR` at `w = e^{2πi/24}`). -/
noncomputable def embRhoC : Zω →+* ℂ where
  toFun := ThetaCoeffs.embR F1Form.w24
  map_one' := by simp only [ThetaCoeffs.embR]; qs; simp
  map_mul' := ThetaCoeffs.embR_mul F1Form.w24 Eta26Form.w24_rel
  map_zero' := by simp only [ThetaCoeffs.embR]; qs; simp
  map_add' β γ := by simp only [ThetaCoeffs.embR]; qs; push_cast; ring

theorem embRhoC_apply (β : Zω) : embRhoC β = ThetaCoeffs.embR F1Form.w24 β := rfl

/-- **`χ_i(α)`**: the primary associate of `α ∈ ℤ[i]` (`≡ 1 mod (2 + 2i)`), in `ℂ`. -/
noncomputable def chiI (α : ℤ[i]) : ℂ := GaussianInt.toComplex (prim ladderGauss α)

/-- **`χ_ρ(β)`**: the primary associate of `β ∈ ℤ[ω]` (`≡ 1 mod 3`), in `ℂ`. -/
noncomputable def chiR (β : Zω) : ℂ := embRhoC (prim ladderRho β)

theorem chiI_mul (α α' : ℤ[i]) : chiI (α * α') = chiI α * chiI α' := by
  rw [chiI, prim_mul, map_mul]; rfl

theorem chiR_mul (β β' : Zω) : chiR (β * β') = chiR β * chiR β' := by
  rw [chiR, prim_mul, map_mul]; rfl

theorem chiI_one : chiI 1 = 1 := by rw [chiI, prim_one, map_one]

theorem chiR_one : chiR 1 = 1 := by rw [chiR, prim_one, map_one]

theorem chiI_unit {u : ℤ[i]} (hu : u * star u = 1) : chiI u = 1 := by
  rw [chiI, prim_unit _ hu, map_one]

theorem chiR_unit {u : Zω} (hu : u * star u = 1) : chiR u = 1 := by
  rw [chiR, prim_unit _ hu, map_one]

theorem sq_norm_toComplex (α : ℤ[i]) : ‖GaussianInt.toComplex α‖ ^ 2 = ladderGauss.nrm α := by
  rw [Complex.sq_norm, ← GaussianInt.intCast_real_norm, Zsqrtd.norm_def]
  show ((α.re * α.re - (-1) * α.im * α.im : ℤ) : ℝ) = ((α.re ^ 2 + α.im ^ 2 : ℤ) : ℝ)
  congr 1
  ring

/-- **`|χ_i(α)|² = N(α)`** for `α` of odd norm. -/
theorem sq_norm_chiI {α : ℤ[i]} (h : IsCoprime (ladderGauss.nrm α) ladderGauss.f) :
    ‖chiI α‖ ^ 2 = ladderGauss.nrm α := by
  rw [chiI, sq_norm_toComplex, nrm_prim _ h]

/-- **`|χ_ρ(β)|² = N(β)`** for `β` of norm prime to `3`. -/
theorem sq_norm_chiR {β : Zω} (h : IsCoprime (ladderRho.nrm β) ladderRho.f) :
    ‖chiR β‖ ^ 2 = ladderRho.nrm β := by
  rw [chiR, embRhoC_apply, PsiLSeries.norm_embR, nrm_prim _ h]

/-! ### `Ψ` on `𝓞 K` -/

/-- **`Ψ(π) = χ_i(N₁π) χ_ρ(N₂π)`**, `N₁π = π σ₅(π) ∈ ℤ[i]`, `N₂π = π σ₇(π) ∈ ℤ[ω]`. -/
noncomputable def psiC (x : 𝓞 Kz) : ℂ := chiI (n1 x) * chiR (n2 x)

theorem psiC_mul (x y : 𝓞 Kz) : psiC (x * y) = psiC x * psiC y := by
  rw [psiC, psiC, psiC, n1_mul, n2_mul, chiI_mul, chiR_mul]
  ring

theorem n1_one : n1 1 = 1 := by
  rw [n1, coords_one]; ext <;> simp [toGI, normI]

theorem n2_one : n2 1 = 1 := by
  rw [n2, coords_one]; ext <;> simp [toZw, normRho]

theorem psiC_one : psiC 1 = 1 := by rw [psiC, n1_one, n2_one, chiI_one, chiR_one, one_mul]

theorem psiC_unit (u : (𝓞 Kz)ˣ) : psiC u = 1 := by
  have hu := normC_coords_unit u
  have h1 : n1 u * star (n1 u) = 1 := by
    rw [mul_star_eq]; change ((normC (coords (u : 𝓞 Kz)) : ℤ) : ℤ[i]) = 1; rw [hu]; simp
  have h2 : n2 u * star (n2 u) = 1 := by
    rw [mul_star_eqE]; change ((ladderRho.nrm (n2 u) : ℤ) : Zω) = 1; rw [nrm_n2, hu]; simp
  rw [psiC, chiI_unit h1, chiR_unit h2, one_mul]

theorem psiC_unit_mul (u : (𝓞 Kz)ˣ) (x : 𝓞 Kz) : psiC (u * x) = psiC x := by
  rw [psiC_mul, psiC_unit, one_mul]

theorem psiC_associated {x y : 𝓞 Kz} (h : Associated x y) : psiC x = psiC y := by
  obtain ⟨u, rfl⟩ := h
  rw [mul_comm, psiC_unit_mul]

theorem isCoprime_six_iff (N : ℤ) : IsCoprime N 6 ↔ IsCoprime N 2 ∧ IsCoprime N 3 := by
  rw [show (6 : ℤ) = 2 * 3 by norm_num, IsCoprime.mul_right_iff]

theorem psiC_eq_zero_of_not_coprime {x : 𝓞 Kz} (h : ¬ IsCoprime (normC (coords x)) 6) :
    psiC x = 0 := by
  rw [isCoprime_six_iff, not_and_or] at h
  rcases h with h | h
  · rw [psiC, chiI, prim_of_not_coprime _ (by rwa [nrm_n1]), map_zero, zero_mul]
  · rw [psiC, chiR, prim_of_not_coprime _ (by rwa [nrm_n2]), map_zero, mul_zero]

/-- **`|Ψ(π)| = N(π)`** for `π` of norm prime to `6`. -/
theorem norm_psiC {x : 𝓞 Kz} (h : IsCoprime (normC (coords x)) 6) :
    ‖psiC x‖ = normC (coords x) := by
  obtain ⟨h2, h3⟩ := (isCoprime_six_iff _).mp h
  have e1 := sq_norm_chiI (α := n1 x) (by rwa [nrm_n1])
  have e2 := sq_norm_chiR (β := n2 x) (by rwa [nrm_n2])
  rw [nrm_n1] at e1
  rw [nrm_n2] at e2
  have hN : (0 : ℝ) ≤ normC (coords x) := by exact_mod_cast normC_nonneg _
  have hsq : ‖psiC x‖ ^ 2 = ((normC (coords x) : ℤ) : ℝ) ^ 2 := by
    rw [psiC, norm_mul, mul_pow, e1, e2, sq]
  exact (pow_left_inj₀ (norm_nonneg _) hN two_ne_zero).mp hsq

/-! ### `Ψ` on ideals -/

/-- `Ψ` of the generator. -/
noncomputable def psiCI (I : Ideal (𝓞 Kz)) : ℂ := psiC (Submodule.IsPrincipal.generator I)

theorem psiCI_span (x : 𝓞 Kz) : psiCI (span {x}) = psiC x := by
  apply psiC_associated
  rw [← span_singleton_eq_span_singleton, Ideal.span_singleton_generator]

theorem coords_zero : coords (0 : 𝓞 Kz) = 0 := by
  rw [← coords_coord (0 : Fin 4 → ℤ)]
  simp [coord]

/-- **`Ψ` on the ideals of `ℤ[ζ₁₂]`**, completely multiplicative. -/
noncomputable def psiCHom : Ideal (𝓞 Kz) →*₀ ℂ where
  toFun := psiCI
  map_zero' := by
    show psiCI 0 = 0
    rw [show (0 : Ideal (𝓞 Kz)) = span {0} from (Ideal.span_singleton_eq_bot.mpr rfl).symm,
      psiCI_span, psiC_eq_zero_of_not_coprime]
    rw [coords_zero]
    simp [normC, normI, isCoprime_zero_left]
    decide
  map_one' := by rw [one_eq_top, ← span_singleton_one, psiCI_span, psiC_one]
  map_mul' I J := by
    obtain ⟨x, rfl⟩ := exists_span I
    obtain ⟨y, rfl⟩ := exists_span J
    rw [span_singleton_mul_span_singleton, psiCI_span, psiCI_span, psiCI_span, psiC_mul]

theorem psiCHom_span (x : 𝓞 Kz) : psiCHom (span {x}) = psiC x := psiCI_span x

theorem psiCHom_eq_zero_iff (I : Ideal (𝓞 Kz)) :
    psiCHom I = 0 ↔ ¬ Nat.Coprime (absNorm I) 6 := by
  obtain ⟨x, rfl⟩ := exists_span I
  rw [psiCHom_span, ← isCoprime_normC_iff]
  constructor
  · intro h0 hc
    have := norm_psiC hc
    rw [h0, norm_zero] at this
    have h0' : normC (coords x) = 0 := by exact_mod_cast this.symm
    rw [h0', isCoprime_zero_left, Int.isUnit_iff] at hc
    omega
  · exact psiC_eq_zero_of_not_coprime

/-- `|Ψ(𝔞)| = N𝔞` on the ideals of norm prime to `6`. -/
theorem norm_psiCHom {I : Ideal (𝓞 Kz)} (h : Nat.Coprime (absNorm I) 6) :
    ‖psiCHom I‖ = absNorm I := by
  obtain ⟨x, rfl⟩ := exists_span I
  rw [psiCHom_span, norm_psiC ((isCoprime_normC_iff x).mpr h), ← coord_coords x,
    absNorm_span_coord, coords_coord]
  exact_mod_cast (Int.toNat_of_nonneg (normC_nonneg _)).symm

/-- The primes killed by `Ψ` lie above `2` or `3`. -/
theorem dvd_six_of_psiCHom_eq_zero (P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz))
    (h : psiCHom P.asIdeal = 0) : P.asIdeal ∣ span {(6 : 𝓞 Kz)} := by
  rw [psiCHom_eq_zero_iff] at h
  have := P.isMaximal
  obtain ⟨q, n, hn, hq, hqp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal
  rw [hN] at h
  have hq6 : q ∣ 6 := by
    by_contra hd
    exact h (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hqp).mpr hd))
  obtain ⟨r, hr⟩ := hq6
  rw [Ideal.dvd_iff_le, span_singleton_le_iff_mem]
  have e : (6 : 𝓞 Kz) = (r : 𝓞 Kz) * (q : 𝓞 Kz) := by
    rw [← Nat.cast_mul, mul_comm, ← hr]; norm_num
  rw [e]
  exact Ideal.mul_mem_left _ _ hq

/-- **`Ψ` as a TauCeti multiplicative ideal weight**: values `Ψ(π)` of modulus `N(π)`, bad
primes those above `2` and `3`. -/
noncomputable def psiRaw : TauCeti.MultiplicativeIdealWeight Kz where
  toMonoidWithZeroHom := psiCHom
  finite_setOf_apply_eq_zero := by
    refine (Ideal.finite_factors (I := span {(6 : 𝓞 Kz)}) ?_).subset
      fun P hP ↦ dvd_six_of_psiCHom_eq_zero P hP
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    norm_num

theorem psiRaw_apply (I : Ideal (𝓞 Kz)) : psiRaw I = psiCHom I := rfl

theorem norm_psiRaw_prime (P : IsDedekindDomain.HeightOneSpectrum (𝓞 Kz))
    (hP : P ∉ psiRaw.badPrimes) :
    ‖TauCeti.MultiplicativeIdealWeight.normTwist 1 psiRaw P.asIdeal‖ = 1 := by
  rw [TauCeti.MultiplicativeIdealWeight.mem_badPrimes, psiRaw_apply] at hP
  have hc : Nat.Coprime (absNorm P.asIdeal) 6 := by
    by_contra h
    exact hP ((psiCHom_eq_zero_iff _).mpr h)
  have hN0 : (absNorm P.asIdeal : ℝ) ≠ 0 := by
    have : absNorm P.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact P.ne_bot
    exact_mod_cast this
  rw [TauCeti.MultiplicativeIdealWeight.normTwist_apply, psiRaw_apply, Complex.cpow_neg_one,
    norm_mul, norm_psiCHom hc, norm_inv, Complex.norm_natCast, mul_inv_cancel₀ hN0]

/-- **`Ψ₀ = Ψ · N^{−1}`, a unitary ideal weight on `ℤ[ζ₁₂]`.** -/
noncomputable def psiZero : TauCeti.UnitaryIdealWeight Kz :=
  ⟨TauCeti.MultiplicativeIdealWeight.normTwist 1 psiRaw, fun P hP ↦
    norm_psiRaw_prime P (by
      rwa [TauCeti.MultiplicativeIdealWeight.badPrimes_normTwist] at hP)⟩

theorem psiZero_apply (I : Ideal (𝓞 Kz)) :
    psiZero.val I = psiCHom I * (absNorm I : ℂ)⁻¹ := by
  show TauCeti.MultiplicativeIdealWeight.normTwist 1 psiRaw I = _
  rw [TauCeti.MultiplicativeIdealWeight.normTwist_apply, psiRaw_apply, Complex.cpow_neg_one]

/-- **`n · Σ_{N𝔞 = n} Ψ₀(𝔞) = Σ_{N𝔞 = n} Ψ(𝔞)`.** -/
theorem natCast_mul_normCoeff_psiZero (n : ℕ) :
    (n : ℂ) * TauCeti.normCoeff Kz psiZero.toIdealArithmeticFunction n =
      TauCeti.normCoeff Kz psiRaw.toIdealArithmeticFunction n := by
  have h := TauCeti.MultiplicativeIdealWeight.normCoeff_normTwist 1 psiRaw n
  rw [Complex.cpow_neg_one] at h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, zero_mul, ArithmeticFunction.map_zero]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    show (n : ℂ) * TauCeti.normCoeff Kz
      (TauCeti.MultiplicativeIdealWeight.normTwist 1 psiRaw).toIdealArithmeticFunction n = _
    rw [h, mul_comm, mul_assoc, inv_mul_cancel₀ hn', mul_one]

end TauTrack.HodgeRho.PsiCross
