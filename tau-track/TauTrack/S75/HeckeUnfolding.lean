module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.MellinKernel.Principal
public import TauCeti.NumberTheory.LFunctions.Theta.UnitCone
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.UnitaryWeight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
public import TauCeti.RingTheory.DedekindDomain.Ideal.UnitsAway
public import TauCeti.RingTheory.FractionalIdeal.Norm
public import TauCeti.NumberTheory.NumberField.Countable
public import TauCeti.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic

/-!
# Unfolding Hecke's twisted theta integral (S75, stage H3)

Let `χ` be a Grössencharacter of `K` presented modulo `𝔪`, with conductor `𝔣`, unitary part
`χ_u`, harmonic exponents `P_w` and `w_K` roots of unity. TauCeti's
`Grossencharacter.hasMellin_heckeMellinKernel_sub` reduces the Mellin transform of the centred
Hecke kernel `Θ_χ(D, J, ·) - ε(χ) C_K` to the cone integral

  `I(J, s) = ∫_{cone D} N(y) ^ (s/2) N(y ^ (p/2)) (θ_χ(J, y) - ε(χ)) dy/y`.

For `Re s > 1` and a fractional ideal `J` prime to `𝔣` we evaluate it:

  `I(J, s) = w_K · ∏_w Γ_ℝ(mult_w s + P_w) · χ_u(J) N(J) ^ (-s) · Σ_{𝔟 ∈ [J]⁻¹} χ_u(𝔟) N𝔟 ^ (-s)`

(`heckeCone_integral_eq`, with the `HasSum` form `heckeCone_hasSum_integral`). Here `𝔟` runs over
the nonzero integral ideals in the class `[J]⁻¹`, and `χ_u(𝔟)` is the unitary ideal weight
`χ.toHeckeCharacter.unitaryIdealWeight = χ.primitive.unitaryWeight`, which is `0` unless `𝔟` is
prime to `𝔣`. The hypothesis on `J` makes `χ_u(J)` defined; every class has such ideals.

The proof unfolds in five steps.
1. The centred theta series is the sum of the cone integrands over the nonzero `a ∈ J`
   (`heckeCone_archNorm_cpow_mul_heckeTheta_sub_eq_tsum`).
2. Each such `a` is `u g` for a unique unit `u` and ideal `𝔟 ∈ [J]⁻¹`, with `g` TauCeti's cone
   generator of `𝔟 J` (`heckeConeEquiv`).
3. The coefficient `χ_f(a) N(a ^ p)` gains `∏_w |u_w| ^ P_w` under `a ↦ u a`, as the archimedean
   weight does, so each unit orbit unfolds to `w_K` copies of the weighted gamma integral
   (`heckeCone_hasSum_unitOrbit`).
4. At a cone generator the coefficient is `χ_u(J) χ_u(𝔟) ∏_w |g_w| ^ P_w`
   (`heckeCone_coeff_coneGen`). This combines TauCeti's
   `finiteCharacterK_mul_harmonicFactor_eq_unitaryPart_idealCharacter_mul_norm` with the
   identity of the unitary ideal character and the unitary ideal weight on integral ideals
   (`heckeCone_idealCharacter_unitaryPart_eq`).
5. The same unfolding of the absolute values (`heckeCone_hasSum_unitOrbit_norm`) gives absolute
   convergence for `Re s > 1` (`heckeCone_summable_integral_norm`), so sum and integral commute.

With `hasMellin_heckeMellinKernel_sub` the factors `w_K` and `N(J) ^ (± s)` cancel
(`heckeCone_hasMellin_heckeMellinKernel_sub`):

  `∫_0^∞ (Θ_χ(D, J, u) - ε(χ) C_K) u ^ (s/2 + Tr p / (2n)) du/u =
    mellinConst χ s · χ_u(J) · Σ_{𝔟 ∈ [J]⁻¹} χ_u(𝔟) N𝔟 ^ (-s)`,

where, after the powers of `2` cancel (`mellinConst_eq`),

  `mellinConst χ s = (|d_K| N(𝔣)) ^ (s/2) ∏_{w real} Γ_ℝ(s + P_w) ∏_{w complex} Γ_ℂ(s + P_w/2)`.

For a ray class character `P_w = 1` at the real places of the infinite part of the conductor and
`P_w = 0` elsewhere, so the archimedean factor is `Γ_ℝ(s) ^ (r₁ - #S) Γ_ℝ(s + 1) ^ #S Γ_ℂ(s) ^ r₂`.
The partial series is the `LSeries` of the norm coefficients of `χ_u` restricted to the class
`[J]⁻¹` (`heckeCone_tsum_eq_LSeries`, `heckeCone_hasMellin_LSeries`); the class restrictions
add up to the whole weight (`sum_classWeight`).

## Main results

* `heckeCone_hasSum_integral`, `heckeCone_integral_eq`: the unfolded cone integral.
* `heckeCone_hasMellin_heckeMellinKernel_sub`, `heckeCone_hasMellin_LSeries`: the Mellin
  transform of the centred Hecke kernel at one ideal.
* `HeckeCone.mellinConst_eq`: the constant in `Γ_ℝ` / `Γ_ℂ` form.
* `heckeCone_coeff_coneGen`, `heckeCone_idealCharacter_unitaryPart_eq`: the coefficients.
* `heckeCone_summable_integral_norm`: absolute convergence.

The unfolding follows, with the twist added, TauCeti's private `unitCone_integral_eq_tsum`,
`tsum_unit_setIntegral_archGaussian` and the public
`summable_setIntegral_norm_archGaussian_mul_archNorm_rpow_unitCone`
(`TauCeti/NumberTheory/LFunctions/DedekindZeta/CompletedPartialZeta.lean`);
`heckeCone_covolume_sq_cpow` is a public copy of the private `covolume_sq_idealLattice_cpow`
there, and `heckeCone_idealCharacter_unitaryPart_eq` follows
`Grossencharacter.coe_idealCharacter_integralIdealsAwayHom` (the Tau Ceti contributors).

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der
  Primzahlen*, Math. Z. 6 (1920), 11–51.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5 and §8.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone TauCeti
  TauCeti.LFunctions TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped nonZeroDivisors Topology

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-! ### Unit orbits of nonzero ideal elements -/

section Orbits


/-- The nonzero integral ideals in the class `[J]⁻¹`, the index set of the partial series. -/
abbrev HeckeConeIdeal (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Type _ :=
  {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K J)⁻¹}

omit [NumberField K] in
/-- A unit multiple of an element of `J` lies in `J`. -/
theorem heckeCone_units_mul_mem {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (u : (𝓞 K)ˣ) {a : K}
    (ha : a ∈ (J : Submodule (𝓞 K) K)) : (u : K) * a ∈ (J : Submodule (𝓞 K) K) := by
  have h := Submodule.smul_mem (J : Submodule (𝓞 K) K) (u : 𝓞 K) ha
  rwa [Algebra.smul_def, ← RingOfIntegers.coe_eq_algebraMap] at h

omit [NumberField K] in
/-- A unit of `𝓞 K` is nonzero in `K`. -/
theorem heckeCone_units_coe_ne_zero (u : (𝓞 K)ˣ) : (u : K) ≠ 0 := by
  exact RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero

omit [NumberField K] in
/-- The mixed embedding of `u a` is `u • σ(a)`. -/
theorem heckeCone_mixedEmbedding_units_mul (u : (𝓞 K)ˣ) (a : K) :
    mixedEmbedding K ((u : K) * a) = u • mixedEmbedding K a := by
  rw [unitSMul_smul, map_mul]

/-- **Unit-orbit parametrisation of the nonzero elements of `J`**: `(𝔟, u) ↦ u · g_𝔟`, where
`g_𝔟 = coneGen J 𝔟` generates `𝔟 J` and lies in Mathlib's fundamental cone. It is TauCeti's
`idealLatticeNeZeroEquiv` read in `K` rather than in the mixed space. -/
def heckeConeEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    HeckeConeIdeal J × (𝓞 K)ˣ ≃ {a : (J : Submodule (𝓞 K) K) // a ≠ 0} :=
  Equiv.ofBijective
    (fun p ↦ ⟨⟨(p.2 : K) * coneGen J p.1, heckeCone_units_mul_mem p.2 (coneGen_mem J p.1)⟩,
      fun h ↦ mul_ne_zero (heckeCone_units_coe_ne_zero p.2) (coneGen_ne_zero J p.1)
        (congrArg Subtype.val h)⟩)
    ⟨fun p q h ↦ by
      apply (idealLatticeNeZeroEquiv J).injective
      have h' : (p.2 : K) * coneGen J p.1 = (q.2 : K) * coneGen J q.1 :=
        congrArg (fun x : {a : (J : Submodule (𝓞 K) K) // a ≠ 0} ↦ ((x : _) : K)) h
      refine Subtype.ext (Subtype.ext ?_)
      simp only [coe_idealLatticeNeZeroEquiv, ← heckeCone_mixedEmbedding_units_mul, h'],
    fun a ↦ by
      obtain ⟨𝔟, u, hu⟩ := exists_unit_smul_coneGen_eq J (a.1.2 : (a.1 : K) ∈ _)
        (fun h ↦ a.2 (Subtype.ext h))
      refine ⟨(𝔟, u), Subtype.ext (Subtype.ext ?_)⟩
      rw [← hu, Units.smul_def, Algebra.smul_def, ← RingOfIntegers.coe_eq_algebraMap]⟩

@[simp]
theorem coe_heckeConeEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (p : HeckeConeIdeal J × (𝓞 K)ˣ) :
    ((heckeConeEquiv J p : (J : Submodule (𝓞 K) K)) : K) = (p.2 : K) * coneGen J p.1 :=
  rfl

end Orbits

/-! ### One unit orbit -/

section Orbit

namespace HeckeCone

/-- The factor `∏_w |x_w| ^ P_w` by which `x` scales the harmonic polynomial in absolute value. -/
def absHarmonic (χ : Grossencharacter K 𝔪) (x : mixedSpace K) : ℝ :=
  ∏ w : InfinitePlace K, normAtPlace w x ^ χ.harmonicExponent w

theorem absHarmonic_def (χ : Grossencharacter K 𝔪) (x : mixedSpace K) :
    absHarmonic χ x = ∏ w : InfinitePlace K, normAtPlace w x ^ χ.harmonicExponent w :=
  rfl

theorem absHarmonic_nonneg (χ : Grossencharacter K 𝔪) (x : mixedSpace K) :
    0 ≤ absHarmonic χ x :=
  Finset.prod_nonneg fun w _ ↦ pow_nonneg (normAtPlace_nonneg w x) _

theorem absHarmonic_pos (χ : Grossencharacter K 𝔪) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) : 0 < absHarmonic χ x :=
  Finset.prod_pos fun w _ ↦ pow_pos ((normAtPlace_nonneg w x).lt_of_ne'
    (mixedEmbedding.norm_ne_zero_iff.mp hx w)) _

/-- The gamma product `∏_w Γ_ℝ(mult_w s + P_w)` of the weighted gamma integral. -/
def gammaProd (χ : Grossencharacter K 𝔪) (s : ℂ) : ℂ :=
  ∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)

theorem gammaProd_def (χ : Grossencharacter K 𝔪) (s : ℂ) :
    gammaProd χ s = ∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w) :=
  rfl

/-- The cone integrand of one coefficient `c` at one lattice point `a`. -/
def integrand (χ : Grossencharacter K 𝔪) (s : ℂ) (c : K → ℂ) (a : K) (y : realSpace K) : ℂ :=
  (archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) * (c a * archGaussian y (mixedEmbedding K a)))

theorem integrand_def (χ : Grossencharacter K 𝔪) (s : ℂ) (c : K → ℂ) (a : K) (y : realSpace K) :
    integrand χ s c a y = (archNorm y : ℂ) ^ (s / 2) *
      ((χ.archWeight y : ℂ) * (c a * archGaussian y (mixedEmbedding K a))) :=
  rfl

end HeckeCone

open HeckeCone

theorem heckeCone_norm_ne_zero {g : K} (hg : g ≠ 0) :
    mixedEmbedding.norm (mixedEmbedding K g) ≠ 0 := by
  rw [norm_eq_norm]
  simpa using hg

theorem heckeCone_exponent_pos (χ : Grossencharacter K 𝔪) {s : ℂ} (hs : 0 < s.re)
    (w : InfinitePlace K) : 0 < (mult w : ℝ) * s.re + χ.harmonicExponent w := by
  have := mult_pos (w := w)
  positivity

/-- Each lattice point gives an integrable cone integrand, for `0 < Re s`. -/
theorem heckeCone_integrable_integrand (χ : Grossencharacter K 𝔪) {s : ℂ} (hs : 0 < s.re)
    (c : K → ℂ) {a : K} (ha : a ≠ 0) : Integrable (integrand χ s c a) (archHaar K) := by
  have h := (χ.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow
    (heckeCone_norm_ne_zero ha) (heckeCone_exponent_pos χ hs)).const_mul (c a)
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  simp only [integrand_def]
  ring

/-- Unit translation of a lattice point is unit scaling of the parameter, as soon as the
coefficient transforms like the weight. -/
theorem heckeCone_integrand_units_mul (χ : Grossencharacter K 𝔪) (s : ℂ) (c : K → ℂ)
    (hc : ∀ (u : (𝓞 K)ˣ) (a : K), c ((u : K) * a) = absHarmonic χ (mixedEmbedding K (u : K)) * c a)
    (u : (𝓞 K)ˣ) (a : K) (y : realSpace K) :
    integrand χ s c ((u : K) * a) y = integrand χ s c a (unitScale u y) := by
  simp only [integrand_def, hc, heckeCone_mixedEmbedding_units_mul, archGaussian_unit_smul,
    χ.archWeight_unitScale, archNorm_unitScale, absHarmonic_def, ofReal_mul]
  ring

/-- The cone integrand is the coefficient times the weighted Gaussian of TauCeti's gamma
integral. -/
theorem heckeCone_integrand_eq (χ : Grossencharacter K 𝔪) (s : ℂ) (c : K → ℂ) (a : K)
    (y : realSpace K) :
    integrand χ s c a y = c a * (archGaussian y (mixedEmbedding K a) * (χ.archWeight y : ℂ) *
      (archNorm y : ℂ) ^ (s / 2)) := by
  rw [integrand_def]
  ring

/-- **The sum over one unit orbit.** Let `c : K → ℂ` transform under the units like the twisted
theta coefficients, `c(u a) = ∏_w |u_w| ^ P_w · c(a)`. For `g ≠ 0` and `0 < Re s`, the cone
integrals of the orbit `u g` sum to `w · c(g) · ∏_w Γ_ℝ(mult_w s + P_w) · (∏_w |g_w| ^ P_w)⁻¹ ·
|N(g)| ^ (-s)`: the weight gains what the coefficient gains, so the orbit sum unfolds to `w`
copies of the weighted gamma integral (TauCeti's
`integral_archGaussian_mul_archWeight_mul_archNorm_cpow`). -/
theorem heckeCone_hasSum_unitOrbit (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (c : K → ℂ)
    (hc : ∀ (u : (𝓞 K)ˣ) (a : K), c ((u : K) * a) = absHarmonic χ (mixedEmbedding K (u : K)) * c a)
    {g : K} (hg : g ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun u : (𝓞 K)ˣ ↦ ∫ y in unitCone D, integrand χ s c ((u : K) * g) y ∂archHaar K)
      ((Units.torsionOrder K : ℂ) * (c g * (gammaProd χ s *
        (absHarmonic χ (mixedEmbedding K g) : ℂ)⁻¹ *
          (mixedEmbedding.norm (mixedEmbedding K g) : ℂ) ^ (-s)))) := by
  set x := mixedEmbedding K g
  have hs' := heckeCone_exponent_pos χ hs
  have h := hD.hasSum_integral_unitCone_unitScale
    (χ.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow (heckeCone_norm_ne_zero hg) hs')
  rw [χ.integral_archGaussian_mul_archWeight_mul_archNorm_cpow x hs', nsmul_eq_mul] at h
  convert h.mul_left (c g) using 1
  · funext u
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [integrand_def, hc, heckeCone_mixedEmbedding_units_mul, archGaussian_unit_smul,
      χ.archWeight_unitScale, archNorm_unitScale, absHarmonic_def, ofReal_mul]
    ring
  · simp only [gammaProd_def, absHarmonic_def, x]
    ring

end Orbit

/-! ### The twisted theta coefficients -/

section Coefficients

namespace HeckeCone

/-- The coefficient `χ_f(a) N(a ^ p)` of the twisted theta series at `a ∈ K`, with the finite
character of the primitive presentation, as in TauCeti's `heckeTheta`. -/
def coeff (χ : Grossencharacter K 𝔪) (a : K) : ℂ :=
  χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a)

theorem coeff_def (χ : Grossencharacter K 𝔪) (a : K) :
    coeff χ a = χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) :=
  rfl

@[simp]
theorem coeff_zero (χ : Grossencharacter K 𝔪) : coeff χ 0 = 0 := by
  simp [coeff_def]

/-- The coefficients transform under the units like the archimedean weight:
`c(u a) = ∏_w |u_w| ^ P_w · c(a)` (TauCeti's `finiteCharacter_mul_harmonicFactor_unit`). -/
theorem coeff_units_mul (χ : Grossencharacter K 𝔪) (u : (𝓞 K)ˣ) (a : K) :
    coeff χ ((u : K) * a) = absHarmonic χ (mixedEmbedding K (u : K)) * coeff χ a := by
  have hu : χ.primitive.finiteCharacterField (u : K) * χ.harmonicFactor (mixedEmbedding K u) =
      absHarmonic χ (mixedEmbedding K (u : K)) := by
    rw [Grossencharacter.finiteCharacterField_algebraMap,
      ← Grossencharacter.harmonicFactor_congr χ.toHeckeCharacter_primitive,
      χ.primitive.finiteCharacter_mul_harmonicFactor_unit u, absHarmonic_def]
    simp_rw [Grossencharacter.harmonicExponent_congr χ.toHeckeCharacter_primitive]
  have hcoe : (u : K) = ((unitsToPrimeToSubgroup χ.conductor u : Kˣ) : K) := by simp
  have hmul : χ.primitive.finiteCharacterField ((u : K) * a) =
      χ.primitive.finiteCharacterField (u : K) * χ.primitive.finiteCharacterField a := by
    rw [hcoe, Grossencharacter.finiteCharacterField_coe_mul,
      Grossencharacter.finiteCharacterField_coe]
  rw [coeff_def, coeff_def, hmul, map_mul, χ.harmonicFactor_mul, ← hu]
  ring

/-- The norms of the coefficients transform in the same way. -/
theorem norm_coeff_units_mul (χ : Grossencharacter K 𝔪) (u : (𝓞 K)ˣ) (a : K) :
    (‖coeff χ ((u : K) * a)‖ : ℂ) =
      absHarmonic χ (mixedEmbedding K (u : K)) * (‖coeff χ a‖ : ℂ) := by
  rw [coeff_units_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (absHarmonic_nonneg _ _),
    ofReal_mul]

/-- A coefficient is bounded by the absolute harmonic factor. -/
theorem norm_coeff_le (χ : Grossencharacter K 𝔪) (a : K) :
    ‖coeff χ a‖ ≤ absHarmonic χ (mixedEmbedding K a) := by
  rw [coeff_def, norm_mul, χ.norm_harmonicFactor, ← absHarmonic_def]
  exact mul_le_of_le_one_left (absHarmonic_nonneg _ _)
    (χ.primitive.norm_finiteCharacterField_le _)

end HeckeCone

open HeckeCone

/-- **The weighted centred twisted theta series as a sum over the nonzero ideal elements.** On the
positive orthant, `N(y) ^ (s/2) · N(y ^ (p/2)) · (θ_χ(J, y) - ε(χ))` is the sum over the nonzero
`a ∈ J` of the cone integrands; the term at `a = 0` vanishes since `χ_f(0) = 0`. -/
theorem heckeCone_archNorm_cpow_mul_heckeTheta_sub_eq_tsum (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) (y : realSpace K) :
    (archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) =
      ∑' a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0}, integrand χ s (coeff χ) a y := by
  have hsupp : Function.support (fun a : (J : Submodule (𝓞 K) K) ↦
      coeff χ a * archGaussian y (mixedEmbedding K a)) ⊆ {a | a ≠ 0} := by
    intro a ha
    simp only [Set.mem_ofPred_eq]
    rintro rfl
    exact ha (by simp)
  rw [Grossencharacter.heckeTheta_def, add_sub_cancel_left]
  simp only [← coeff_def]
  rw [← tsum_subtype_eq_of_support_subset hsupp, ← tsum_mul_left, ← tsum_mul_left]
  rfl

end Coefficients

/-! ### Absolute convergence -/

section Convergence

open HeckeCone

/-- **The absolute weighted gamma integral.** For `x` of nonzero norm and `0 < Re s`, the
integral of `‖e^{-π Σ y_w |x_w|²} · N(y ^ (p/2)) · N(y) ^ (s/2)‖` against `dy/y` is
`‖∏_w Γ_ℝ(mult_w σ + P_w)‖ · (∏_w |x_w| ^ P_w)⁻¹ · N(x) ^ (-σ)` with `σ = Re s`: the integrand
is the positive real one at `σ`, whose value is TauCeti's
`integral_archGaussian_mul_archWeight_mul_archNorm_cpow`. -/
theorem heckeCone_integral_norm_archGaussian (χ : Grossencharacter K 𝔪) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ y, ‖archGaussian y x * (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ (s / 2)‖ ∂archHaar K =
      ‖gammaProd χ (s.re : ℂ)‖ * (absHarmonic χ x)⁻¹ *
        mixedEmbedding.norm x ^ (-s.re) := by
  have hσ : 0 < (s.re : ℂ).re := by simpa using hs
  have hNx : 0 < mixedEmbedding.norm x := (mixedEmbedding.norm_nonneg x).lt_of_ne' hx
  have hval := χ.integral_archGaussian_mul_archWeight_mul_archNorm_cpow x
    (heckeCone_exponent_pos χ hσ)
  have hae : (fun y ↦ ((‖archGaussian y x * (χ.archWeight y : ℂ) *
      (archNorm y : ℂ) ^ (s / 2)‖ : ℝ) : ℂ)) =ᵐ[archHaar K]
      fun y ↦ archGaussian y x * (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) := by
    filter_upwards [ae_archHaar_pos] with y hy
    have hN := archNorm_pos hy
    have hW := χ.archWeight_nonneg fun w ↦ (hy w).le
    rw [norm_mul, norm_mul, archGaussian_apply, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real, Real.norm_of_nonneg hW,
      norm_cpow_eq_rpow_re_of_pos hN, div_ofNat_re, ← ofReal_ofNat, ← ofReal_div,
      ← ofReal_cpow hN.le]
    push_cast
    ring
  have hcast := integral_congr_ae hae
  rw [integral_complex_ofReal, hval] at hcast
  have hnorm := congrArg Norm.norm hcast
  rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hnorm
  rw [hnorm, norm_mul, norm_mul, norm_inv, Complex.norm_real, ← absHarmonic_def,
    Real.norm_of_nonneg (absHarmonic_nonneg χ x), norm_cpow_eq_rpow_re_of_pos hNx, neg_re,
    ofReal_re, gammaProd_def]

/-- **The absolute sum over one unit orbit.** For `g ≠ 0` and `0 < Re s`, the cone integrals of
`‖integrand(u g)‖` sum over the units to
`w · ‖c(g)‖ · ‖Γ(σ)‖ · (∏_w |g_w| ^ P_w)⁻¹ · N(g) ^ (-σ)`, with `σ = Re s`. -/
theorem heckeCone_hasSum_unitOrbit_norm (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) {g : K} (hg : g ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun u : (𝓞 K)ˣ ↦
        ∫ y in unitCone D, ‖integrand χ s (coeff χ) ((u : K) * g) y‖ ∂archHaar K)
      ((Units.torsionOrder K : ℝ) * (‖coeff χ g‖ * (‖gammaProd χ (s.re : ℂ)‖ *
        (absHarmonic χ (mixedEmbedding K g))⁻¹ *
          mixedEmbedding.norm (mixedEmbedding K g) ^ (-s.re)))) := by
  have h := hD.hasSum_integral_unitCone_unitScale
    (heckeCone_integrable_integrand χ hs (coeff χ) hg).norm
  rw [nsmul_eq_mul] at h
  convert h using 1
  · funext u
    simp only [heckeCone_integrand_units_mul χ s (coeff χ) (coeff_units_mul χ)]
  · congr 1
    simp only [heckeCone_integrand_eq, norm_mul (coeff χ g)]
    rw [integral_const_mul, heckeCone_integral_norm_archGaussian χ (heckeCone_norm_ne_zero hg) hs]

end Convergence

/-! ### The coefficients at the cone generators -/

section Characters

namespace HeckeCone

/-- The modulus `𝔣 · 1` of the unitary part of `χ`: its finite conductor and no real places. This
is the domain modulus of `χ.toHeckeCharacter.unitaryPart.idealCharacter`. -/
abbrev unitaryModulus (χ : Grossencharacter K 𝔪) : Modulus K :=
  ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
    χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩

/-- The unitary modulus has the primes of the conductor of `χ` as its support. -/
theorem support_unitaryModulus (χ : Grossencharacter K 𝔪) :
    (unitaryModulus χ).support = χ.conductor.support := by
  ext v
  simp only [Modulus.mem_support_iff, HeckeCharacter.finiteConductor_unitaryPart,
    χ.finitePart_conductor]

/-- The support of the unitary modulus as the set of primes dividing the finite conductor. -/
theorem coe_support_unitaryModulus (χ : Grossencharacter K 𝔪) :
    ((unitaryModulus χ).support : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) =
      {v | v.asIdeal ∣ χ.toHeckeCharacter.finiteConductor} := by
  ext v
  simp only [Finset.mem_coe, Modulus.mem_support_iff, HeckeCharacter.finiteConductor_unitaryPart,
    Set.mem_ofPred_eq]

end HeckeCone

open HeckeCone

/-- **The unitary ideal character on integral ideals is the unitary ideal weight.** On the nonzero
integral ideals prime to `𝔣`, the ideal character of `ψ.unitaryPart` agrees with
`ψ.unitaryIdealWeight`: both are multiplicative, and at a prime both evaluate the local component
of `ψ.unitaryPart` on a uniformizer. This is the unitary analogue of TauCeti's
`Grossencharacter.coe_idealCharacter_integralIdealsAwayHom`. -/
theorem heckeCone_idealCharacter_unitaryPart_eq (ψ : HeckeCharacter K)
    (I : integralIdealsPrimeTo
      (⟨ψ.unitaryPart.finiteConductor, ψ.unitaryPart.finiteConductor_ne_bot, ∅⟩ : Modulus K)) :
    (ψ.unitaryPart.idealCharacter (NumberFieldArithmetic.integralIdealsAwayHom K _ I) : ℂ) =
      ψ.unitaryIdealWeight.val I := by
  let g : integralIdealsPrimeTo
      (⟨ψ.unitaryPart.finiteConductor, ψ.unitaryPart.finiteConductor_ne_bot, ∅⟩ : Modulus K) →* ℂ :=
    (ψ.unitaryIdealWeight.val.toMonoidWithZeroHom : Ideal (𝓞 K) →* ℂ).comp (Submonoid.subtype _)
  refine DFunLike.congr_fun (NumberFieldArithmetic.integralIdealsAway_hom_ext
    (f := (Units.coeHom ℂ).comp (ψ.unitaryPart.idealCharacter.comp
      (NumberFieldArithmetic.integralIdealsAwayHom K _))) (g := g) fun v hv ↦ ?_) I
  have hv' : ¬ v.asIdeal ∣ ψ.finiteConductor := fun h ↦
    (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp hv).2 v
      ((Modulus.mem_support_iff _ v).mpr (by simpa using h)) dvd_rfl
  obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Units.coeHom_apply,
    ψ.unitaryPart.idealCharacter_apply_prime _ v
      (NumberFieldArithmetic.coe_integralIdealsAwayHom _ _) u hu]
  simp only [g, MonoidHom.coe_comp, Function.comp_apply, Submonoid.coe_subtype,
    MonoidHom.coe_ofClass, MultiplicativeIdealWeight.coe_toMonoidWithZeroHom,
    ψ.unitaryIdealWeight_apply_prime v hv' u hu]

/-- An integral ideal whose fractional ideal is prime to a modulus is prime to it. -/
theorem heckeCone_mem_integralIdealsPrimeTo {m : Modulus K} {𝔟 : (Ideal (𝓞 K))⁰}
    (h : FractionalIdeal.mk0 K 𝔟 ∈ idealsPrimeTo m) :
    (𝔟 : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo m := by
  refine (NumberFieldArithmetic.mem_integralIdealsAway_iff_count_eq_zero (K := K)).mpr
    ⟨fun h0 ↦ nonZeroDivisors.coe_ne_zero 𝔟 (by rw [h0, Ideal.zero_eq_bot]), fun v hv ↦ ?_⟩
  simpa only [FractionalIdeal.coe_mk0] using NumberFieldArithmetic.mem_idealsAway_iff.mp h v hv

/-- The principal ideal of a cone generator is `𝔟 J`. -/
theorem heckeCone_toPrincipalIdeal_coneGen (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (𝔟 : HeckeConeIdeal J) :
    toPrincipalIdeal (𝓞 K) K (Units.mk0 (coneGen J 𝔟) (coneGen_ne_zero J 𝔟)) =
      FractionalIdeal.mk0 K 𝔟.val * J := by
  apply Units.ext
  rw [coe_toPrincipalIdeal, Units.val_mul, FractionalIdeal.coe_mk0, Units.val_mk0,
    mul_eq_spanSingleton_coneGen]

/-- **The coefficient at a cone generator.** Let `J` be prime to the conductor `𝔣` of `χ` and
let `g` be the cone generator of `𝔟 J`, for `𝔟` integral in the class `[J]⁻¹`. Then
`χ_f(g) N(g ^ p) = χ_u(J) · χ_u(𝔟) · ∏_w |g_w| ^ P_w`, where `χ_u` is the unitary ideal character
and `χ_u(𝔟)` is read as `0` when `𝔟` is not prime to `𝔣` (`unitaryIdealWeight`). -/
theorem heckeCone_coeff_coneGen (χ : Grossencharacter K 𝔪) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ idealsPrimeTo (unitaryModulus χ)) (𝔟 : HeckeConeIdeal J) :
    coeff χ (coneGen J 𝔟) =
      (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        χ.toHeckeCharacter.unitaryIdealWeight.val (𝔟.val : Ideal (𝓞 K)) *
        (absHarmonic χ (mixedEmbedding K (coneGen J 𝔟)) : ℂ) := by
  set G := Units.mk0 (coneGen J 𝔟) (coneGen_ne_zero J 𝔟)
  have hprinc := heckeCone_toPrincipalIdeal_coneGen J 𝔟
  by_cases h𝔟 : (𝔟.val : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo (unitaryModulus χ)
  · let B := NumberFieldArithmetic.integralIdealsAwayHom K (unitaryModulus χ).support ⟨_, h𝔟⟩
    have hB : (B : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = FractionalIdeal.mk0 K 𝔟.val :=
      Units.ext (by rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0])
    have hmem : toPrincipalIdeal (𝓞 K) K G ∈ idealsPrimeTo (unitaryModulus χ) := by
      rw [hprinc, ← hB]
      exact mul_mem B.2 hJ
    have ha : G ∈ primeToSubgroup χ.conductor := by
      have h := NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mp hmem
      rwa [support_unitaryModulus] at h
    let a : primeToSubgroup χ.conductor := ⟨G, ha⟩
    have hkey := χ.finiteCharacterK_mul_harmonicFactor_eq_unitaryPart_idealCharacter_mul_norm a hmem
    have hsplit : (⟨toPrincipalIdeal (𝓞 K) K (a : Kˣ), hmem⟩ : idealsPrimeTo (unitaryModulus χ)) =
        B * ⟨J, hJ⟩ :=
      Subtype.ext (by rw [Subgroup.coe_mul, hB, ← hprinc])
    have hfin : χ.primitive.finiteCharacterField (coneGen J 𝔟) =
        χ.primitive.finiteCharacterK a :=
      χ.primitive.finiteCharacterField_coe a
    have hga : ((a : Kˣ) : K) = coneGen J 𝔟 := rfl
    rw [hga] at hkey
    rw [coeff_def, hfin, hkey, hsplit, map_mul, Units.val_mul,
      heckeCone_idealCharacter_unitaryPart_eq, χ.norm_harmonicFactor, ← absHarmonic_def]
    ring
  · have hW : χ.toHeckeCharacter.unitaryIdealWeight.val (𝔟.val : Ideal (𝓞 K)) = 0 := by
      refine χ.toHeckeCharacter.unitaryIdealWeight_apply_of_not_isPrimeTo fun hp ↦ h𝔟 ?_
      rw [NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo, coe_support_unitaryModulus]
      exact hp
    have hc : χ.primitive.finiteCharacterField (coneGen J 𝔟) = 0 := by
      refine χ.primitive.finiteCharacterField_eq_zero fun y hy ↦ h𝔟 ?_
      have hyG : (y : Kˣ) = G := Units.ext hy
      have hmem := χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart y
      rw [hyG, hprinc] at hmem
      refine heckeCone_mem_integralIdealsPrimeTo ?_
      have h' : FractionalIdeal.mk0 K 𝔟.val =
          FractionalIdeal.mk0 K 𝔟.val * J * J⁻¹ := by rw [mul_inv_cancel_right]
      rw [h']
      exact mul_mem hmem (inv_mem hJ)
    rw [coeff_def, hc, hW]
    ring

end Characters

/-! ### The unfolded cone integral -/

section Unfolding

open HeckeCone

/-- The norm of a cone generator as a complex power: `N(g) ^ (-s) = N(J) ^ (-s) N(𝔟) ^ (-s)`. -/
theorem heckeCone_norm_coneGen_cpow (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔟 : HeckeConeIdeal J)
    (s : ℂ) :
    (mixedEmbedding.norm (mixedEmbedding K (coneGen J 𝔟)) : ℂ) ^ (-s) =
      ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ (-s) *
        (Ideal.absNorm (𝔟.val : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  rw [norm_mixedEmbedding_coneGen, ofReal_mul, Complex.ofReal_mul_cpow (Nat.cast_nonneg _),
    ofReal_natCast, ofReal_ratCast, mul_comm]

/-- **Absolute convergence of the unfolded series** (twisted form of TauCeti's
`summable_setIntegral_norm_archGaussian_mul_archNorm_rpow_unitCone`). For `Re s > 1`, the cone
integrals of the absolute values of the integrands are summable over the nonzero `a ∈ J`. -/
theorem heckeCone_summable_integral_norm (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0} ↦
      ∫ y in unitCone D, ‖integrand χ s (coeff χ) ((a : (J : Submodule (𝓞 K) K)) : K) y‖
        ∂archHaar K := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hNJ : 0 < ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) :=
    Rat.cast_pos.mpr (FractionalIdeal.absNorm_pos J.ne_zero)
  rw [← (heckeConeEquiv J).summable_iff]
  refine (summable_prod_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨fun 𝔟 ↦ (heckeCone_hasSum_unitOrbit_norm χ hD (coneGen_ne_zero J 𝔟) hs0).summable, ?_⟩
  let C : ℝ := (Units.torsionOrder K : ℝ) * ‖gammaProd χ (s.re : ℂ)‖ *
    ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) ^ (-s.re)
  refine Summable.of_nonneg_of_le
    (fun 𝔟 ↦ tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun 𝔟 ↦ ?_)
    ((((TauCeti.summable_absNorm_rpow_ideal_iff (K := K)).mpr hs).subtype
      fun 𝔟 ↦ ClassGroup.mk0 𝔟 = (ClassGroup.mk K J)⁻¹).mul_left C)
  refine ((heckeCone_hasSum_unitOrbit_norm χ hD (coneGen_ne_zero J 𝔟) hs0).tsum_eq).trans_le ?_
  have hA := absHarmonic_pos χ (heckeCone_norm_ne_zero (coneGen_ne_zero J 𝔟))
  have hq : ‖coeff χ (coneGen J 𝔟)‖ * (absHarmonic χ (mixedEmbedding K (coneGen J 𝔟)))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (norm_coeff_le χ _) hA.le
  have hpos : 0 ≤ (Units.torsionOrder K : ℝ) * ‖gammaProd χ (s.re : ℂ)‖ *
      ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) ^ (-s.re) *
      (Ideal.absNorm (𝔟.val : Ideal (𝓞 K)) : ℝ) ^ (-s.re) := by
    have := Real.rpow_nonneg hNJ.le (-s.re)
    positivity
  rw [norm_mixedEmbedding_coneGen, Real.mul_rpow (Nat.cast_nonneg _) hNJ.le]
  calc _ = ((Units.torsionOrder K : ℝ) * ‖gammaProd χ (s.re : ℂ)‖ *
          ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) ^ (-s.re) *
          (Ideal.absNorm (𝔟.val : Ideal (𝓞 K)) : ℝ) ^ (-s.re)) *
        (‖coeff χ (coneGen J 𝔟)‖ * (absHarmonic χ (mixedEmbedding K (coneGen J 𝔟)))⁻¹) := by
        ring
    _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hq hpos
    _ = _ := by rw [mul_one]; rfl

/-- **Unfolding Hecke's twisted theta integral (`HasSum` form).** Let `D` be a unit fundamental
domain, `J` a fractional ideal prime to the conductor `𝔣` of `χ`, and `Re s > 1`. Then the cone
integral of TauCeti's `hasMellin_heckeMellinKernel_sub` is the sum over the integral ideals `𝔟` in
the class `[J]⁻¹` of
`w · ∏_w Γ_ℝ(mult_w s + P_w) · χ_u(J) · N(J) ^ (-s) · χ_u(𝔟) N(𝔟) ^ (-s)`,
with `χ_u(𝔟) = 0` off the ideals prime to `𝔣`. -/
theorem heckeCone_hasSum_integral (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ idealsPrimeTo (unitaryModulus χ)) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun 𝔟 : HeckeConeIdeal J ↦ (Units.torsionOrder K : ℂ) * gammaProd χ s *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ (-s) *
        (χ.toHeckeCharacter.unitaryIdealWeight.val (𝔟.val : Ideal (𝓞 K)) *
          (Ideal.absNorm (𝔟.val : Ideal (𝓞 K)) : ℂ) ^ (-s)))
      (∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
        ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hint := hasSum_integral_of_summable_integral_norm
    (F := fun a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0} ↦
      integrand χ s (coeff χ) ((a : (J : Submodule (𝓞 K) K)) : K))
    (fun a ↦ (heckeCone_integrable_integrand χ hs0 (coeff χ)
      (fun h ↦ a.2 (Subtype.ext h))).restrict) (heckeCone_summable_integral_norm χ hD J hs)
  have heq : (∫ y in unitCone D, ∑' a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0},
        integrand χ s (coeff χ) ((a : (J : Submodule (𝓞 K) K)) : K) y ∂archHaar K) =
      ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
        ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K :=
    integral_congr_ae (ae_of_all _ fun y ↦
      (heckeCone_archNorm_cpow_mul_heckeTheta_sub_eq_tsum χ J s y).symm)
  rw [heq, ← (heckeConeEquiv J).hasSum_iff] at hint
  refine hint.prod_fiberwise fun 𝔟 ↦ ?_
  convert heckeCone_hasSum_unitOrbit χ hD (coeff χ) (coeff_units_mul χ) (coneGen_ne_zero J 𝔟) hs0
    using 1
  · rfl
  have hA : (absHarmonic χ (mixedEmbedding K (coneGen J 𝔟)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (absHarmonic_pos χ (heckeCone_norm_ne_zero (coneGen_ne_zero J 𝔟))).ne'
  rw [heckeCone_coeff_coneGen χ J hJ 𝔟, heckeCone_norm_coneGen_cpow]
  linear_combination (-(Units.torsionOrder K : ℂ) * gammaProd χ s *
    (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
    ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ (-s) *
    χ.toHeckeCharacter.unitaryIdealWeight.val (𝔟.val : Ideal (𝓞 K)) *
    (Ideal.absNorm (𝔟.val : Ideal (𝓞 K)) : ℂ) ^ (-s)) * mul_inv_cancel₀ hA

/-- **Unfolding Hecke's twisted theta integral.** For `J` prime to the conductor `𝔣` of `χ` and
`Re s > 1`,
`∫_{cone} N(y) ^ (s/2) N(y ^ (p/2)) (θ_χ(J, y) - ε(χ)) dy/y =
  w · ∏_w Γ_ℝ(mult_w s + P_w) · χ_u(J) · N(J) ^ (-s) · Σ_{𝔟 ∈ [J]⁻¹} χ_u(𝔟) N(𝔟) ^ (-s)`. -/
theorem heckeCone_integral_eq (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ idealsPrimeTo (unitaryModulus χ)) {s : ℂ} (hs : 1 < s.re) :
    ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
        ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K =
      (Units.torsionOrder K : ℂ) * gammaProd χ s *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ (-s) *
        ∑' 𝔟 : HeckeConeIdeal J, χ.toHeckeCharacter.unitaryIdealWeight.val (𝔟.val : Ideal (𝓞 K)) *
          (Ideal.absNorm (𝔟.val : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  rw [← tsum_mul_left]
  exact (heckeCone_hasSum_integral χ hD J hJ hs).tsum_eq.symm

end Unfolding

/-! ### The Mellin transform of the centred Hecke kernel -/

section Mellin

namespace HeckeCone

open scoped Classical in
/-- The constant of the Mellin transform of the centred Hecke kernel:
`2 ^ r₂ · 2 ^ (-Σ_{w complex} P_w / 2) · (2⁻¹ ^ s) ^ r₂ · |d_K| ^ (s/2) · N(𝔣) ^ (s/2) ·
∏_w Γ_ℝ(mult_w s + P_w)`. -/
def mellinConst (χ : Grossencharacter K 𝔪) (s : ℂ) : ℂ :=
  (2 : ℂ) ^ nrComplexPlaces K *
    ((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
      (χ.harmonicExponent w : ℝ)) / 2) : ℝ) *
    (((2⁻¹ : ℝ) : ℂ) ^ s) ^ nrComplexPlaces K * ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
    ((Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℕ) : ℂ) ^ (s / 2) * gammaProd χ s

open scoped Classical in
theorem mellinConst_def (χ : Grossencharacter K 𝔪) (s : ℂ) :
    mellinConst χ s = (2 : ℂ) ^ nrComplexPlaces K *
      ((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
        (χ.harmonicExponent w : ℝ)) / 2) : ℝ) *
      (((2⁻¹ : ℝ) : ℂ) ^ s) ^ nrComplexPlaces K * ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
      ((Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℕ) : ℂ) ^ (s / 2) * gammaProd χ s :=
  rfl

/-- One complex place: `2 · 2 ^ (-p/2) · 2⁻¹ ^ s · Γ_ℝ(2s + p) = Γ_ℂ(s + p/2)`, from TauCeti's
`two_mul_Gammaℝ_two_mul`. -/
theorem two_mul_rpow_mul_Gammaℝ_eq_Gammaℂ (s : ℂ) (p : ℕ) :
    2 * (((2 : ℝ) ^ (-(p : ℝ) / 2) : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) ^ s * Gammaℝ (2 * s + p) =
      Gammaℂ (s + p / 2) := by
  have h := Complex.two_mul_Gammaℝ_two_mul (s + p / 2)
  rw [show 2 * (s + (p : ℂ) / 2) = 2 * s + p by ring, cpow_add _ _ two_ne_zero] at h
  have hA : ((2⁻¹ : ℝ) : ℂ) ^ s * (2 : ℂ) ^ s = 1 := by
    rw [← ofReal_ofNat, ← Complex.ofReal_mul_cpow (by positivity)]
    norm_num
  have hB : (((2 : ℝ) ^ (-(p : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ ((p : ℂ) / 2) = 1 := by
    rw [ofReal_cpow zero_le_two, ofReal_ofNat, ← cpow_add _ _ two_ne_zero]
    rw [show (((-(p : ℝ) / 2 : ℝ)) : ℂ) + (p : ℂ) / 2 = 0 by push_cast; ring, cpow_zero]
  calc _ = ((((2 : ℝ) ^ (-(p : ℝ) / 2) : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) ^ s) *
        (2 * Gammaℝ (2 * s + p)) := by ring
    _ = _ := by
      rw [h]
      linear_combination Gammaℂ (s + p / 2) *
        ((((2⁻¹ : ℝ) : ℂ) ^ s * (2 : ℂ) ^ s) * hB + hA)

open scoped Classical in
/-- **The Mellin constant in Γ_ℝ / Γ_ℂ form.** The powers of `2` cancel:
`mellinConst χ s = |d_K| ^ (s/2) · N(𝔣) ^ (s/2) · ∏_{w real} Γ_ℝ(s + P_w) ·
∏_{w complex} Γ_ℂ(s + P_w / 2)`. -/
theorem mellinConst_eq (χ : Grossencharacter K 𝔪) (s : ℂ) :
    mellinConst χ s = ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
      ((Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℕ) : ℂ) ^ (s / 2) *
      (∏ w : {w : InfinitePlace K // w.IsReal}, Gammaℝ (s + χ.harmonicExponent w)) *
      ∏ w : {w : InfinitePlace K // w.IsComplex}, Gammaℂ (s + χ.harmonicExponent w / 2) := by
  have hreal : ∏ w : {w : InfinitePlace K // w.IsReal},
      Gammaℝ (mult (w : InfinitePlace K) * s + χ.harmonicExponent w) =
        ∏ w : {w : InfinitePlace K // w.IsReal}, Gammaℝ (s + χ.harmonicExponent w) :=
    Finset.prod_congr rfl fun w _ ↦ by rw [mult_isReal, Nat.cast_one, one_mul]
  have hsum : (∏ w : {w : InfinitePlace K // w.IsComplex},
      (((2 : ℝ) ^ (-(χ.harmonicExponent w : ℝ) / 2) : ℝ) : ℂ)) =
      (((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
        (χ.harmonicExponent w : ℝ)) / 2) : ℝ) : ℂ) := by
    rw [← ofReal_prod, ← Real.rpow_sum_of_pos two_pos]
    simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div]
  have hcx : (2 : ℂ) ^ nrComplexPlaces K *
      (((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
        (χ.harmonicExponent w : ℝ)) / 2) : ℝ) : ℂ) *
      (((2⁻¹ : ℝ) : ℂ) ^ s) ^ nrComplexPlaces K *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        Gammaℝ (mult (w : InfinitePlace K) * s + χ.harmonicExponent w) =
      ∏ w : {w : InfinitePlace K // w.IsComplex}, Gammaℂ (s + χ.harmonicExponent w / 2) := by
    rw [← Finset.prod_congr rfl fun (w : {w : InfinitePlace K // w.IsComplex}) _ ↦
      two_mul_rpow_mul_Gammaℝ_eq_Gammaℂ s (χ.harmonicExponent w), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, hsum]
    simp only [mult_isComplex, Nat.cast_ofNat]
  rw [mellinConst_def, gammaProd_def, prod_eq_prod_mul_prod, hreal, ← hcx]
  ring

end HeckeCone

open HeckeCone

open scoped Classical in
/-- `(V_{σ(I)} ^ 2) ^ (s/2) = N(I) ^ s · (2⁻¹ ^ s) ^ r₂ · |d_K| ^ (s/2)`, from
`covolume_idealLattice`. A public copy of TauCeti's private `covolume_sq_idealLattice_cpow`
(`DedekindZeta/CompletedPartialZeta.lean`). -/
theorem heckeCone_covolume_sq_cpow (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) :
    (ZLattice.covolume (idealLattice K I) ^ 2 : ℂ) ^ (s / 2) =
      ((FractionalIdeal.absNorm I.val : ℝ) : ℂ) ^ s *
        (((2⁻¹ : ℝ) : ℂ) ^ s) ^ nrComplexPlaces K *
        (((|discr K| : ℤ) : ℂ)) ^ (s / 2) := by
  set N_I : ℝ := (FractionalIdeal.absNorm I.val : ℝ)
  set D_K : ℝ := ((|discr K| : ℤ) : ℝ)
  have hNI_pos : 0 < N_I := Rat.cast_pos.mpr (FractionalIdeal.absNorm_pos I.ne_zero)
  have hDK_pos : 0 < D_K := Int.cast_pos.mpr (abs_pos.mpr (discr_ne_zero K))
  have hV_pos : 0 < ZLattice.covolume (idealLattice K I) := ZLattice.covolume_pos (idealLattice K I)
  have h1 : (ZLattice.covolume (idealLattice K I) ^ 2 : ℂ) ^ (s / 2) =
      (ZLattice.covolume (idealLattice K I) : ℂ) ^ s := by
    rw [TauCeti.ofReal_pow_cpow hV_pos.le 2 (s / 2), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  have hcov : ZLattice.covolume (idealLattice K I) = N_I * 2⁻¹ ^ nrComplexPlaces K * √D_K := by
    rw [covolume_idealLattice]
    simp [N_I, D_K]
  rw [h1, hcov, ofReal_mul,
    Complex.ofReal_mul_cpow (mul_nonneg hNI_pos.le (by positivity)),
    ofReal_mul, Complex.ofReal_mul_cpow hNI_pos.le, ofReal_pow,
    TauCeti.ofReal_pow_cpow (by positivity) (nrComplexPlaces K) s, cpow_nat_mul,
    Real.sqrt_eq_rpow, ← cpow_mul_ofReal_nonneg hDK_pos.le, ofReal_intCast |discr K|]
  congr 2
  push_cast
  ring

open scoped Classical in
/-- `(heckeScale J) ^ (s/2) = N(J) ^ s · (2⁻¹ ^ s) ^ r₂ · |d_K| ^ (s/2) · N(𝔣) ^ (s/2)`. -/
theorem heckeCone_heckeScale_cpow (χ : Grossencharacter K 𝔪) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (s : ℂ) :
    (χ.heckeScale J : ℂ) ^ (s / 2) =
      ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s *
        (((2⁻¹ : ℝ) : ℂ) ^ s) ^ nrComplexPlaces K * ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
        ((Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℕ) : ℂ) ^ (s / 2) := by
  rw [Grossencharacter.heckeScale_def, ofReal_mul,
    Complex.ofReal_mul_cpow (sq_nonneg _), ofReal_pow, heckeCone_covolume_sq_cpow,
    ofReal_natCast, ofReal_ratCast]

open scoped Classical in
/-- **The Mellin transform of the centred Hecke kernel at one ideal.** For a unit fundamental
domain `D`, a fractional ideal `J` prime to the conductor `𝔣` of `χ`, and `Re s > 1`,
`∫_0^∞ (Θ_χ(D, J, u) - ε(χ) C_K) u ^ (s/2 + Tr p / (2n)) du/u =
  mellinConst χ s · χ_u(J) · Σ_{𝔟 ∈ [J]⁻¹} χ_u(𝔟) N(𝔟) ^ (-s)`.
The factors `w` and `N(J) ^ (± s)` cancel between TauCeti's `hasMellin_heckeMellinKernel_sub` and
`heckeCone_integral_eq`. -/
theorem heckeCone_hasMellin_heckeMellinKernel_sub (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ idealsPrimeTo (unitaryModulus χ)) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u ↦ χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K)
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (mellinConst χ s * (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        ∑' 𝔟 : HeckeConeIdeal J, χ.toHeckeCharacter.unitaryIdealWeight.val (𝔟.val : Ideal (𝓞 K)) *
          (Ideal.absNorm (𝔟.val : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
  have h := χ.hasMellin_heckeMellinKernel_sub J hD hs
  rw [heckeCone_integral_eq χ hD J hJ hs, heckeCone_heckeScale_cpow] at h
  convert h using 1
  have hw : (Units.torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)
  have hs' : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hNJ : ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero hs').mpr
      (Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_pos J.ne_zero).ne')
  rw [mellinConst_def, cpow_neg]
  field_simp

end Mellin

/-! ### The class-restricted Dirichlet series -/

section ClassSeries

namespace HeckeCone

open scoped Classical in
/-- The restriction of a unitary ideal weight to one ideal class: `χ(𝔟)` on the integral ideals in
the class `c`, and `0` on the others. Summed over the classes, it is the whole weight
(`sum_classWeight`). -/
def classWeight (W : UnitaryIdealWeight K) (c : ClassGroup (𝓞 K)) : IdealArithmeticFunction K :=
  fun 𝔟 ↦ if ClassGroup.mk0 𝔟 = c then W.val 𝔟 else 0

open scoped Classical in
theorem classWeight_apply (W : UnitaryIdealWeight K) (c : ClassGroup (𝓞 K))
    (𝔟 : (Ideal (𝓞 K))⁰) :
    classWeight W c 𝔟 = if ClassGroup.mk0 𝔟 = c then W.val 𝔟 else 0 :=
  rfl

open scoped Classical in
/-- The class restrictions of a weight add up to the weight. -/
theorem sum_classWeight (W : UnitaryIdealWeight K) :
    ∑ c : ClassGroup (𝓞 K), classWeight W c = W.toIdealArithmeticFunction := by
  funext 𝔟
  rw [Finset.sum_apply]
  simp only [classWeight_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    UnitaryIdealWeight.toIdealArithmeticFunction_apply]

open scoped Classical in
/-- A class restriction is bounded by `1`. -/
theorem norm_classWeight_le (W : UnitaryIdealWeight K) (c : ClassGroup (𝓞 K))
    (𝔟 : (Ideal (𝓞 K))⁰) : ‖classWeight W c 𝔟‖ ≤ 1 := by
  rw [classWeight_apply]
  split_ifs
  · exact UnitaryIdealWeight.norm_le_one W _
  · simp

end HeckeCone

open HeckeCone

/-- **The partial series as a Dirichlet series.** For `Re s > 1`, the sum over the integral ideals
in the class `[J]⁻¹` is the `LSeries` of the norm coefficients of the class restriction. -/
theorem heckeCone_tsum_eq_LSeries (W : UnitaryIdealWeight K) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {s : ℂ} (hs : 1 < s.re) :
    ∑' 𝔟 : HeckeConeIdeal J, W.val (𝔟.val : Ideal (𝓞 K)) *
        (Ideal.absNorm (𝔟.val : Ideal (𝓞 K)) : ℂ) ^ (-s) =
      LSeries (normCoeff K (classWeight W (ClassGroup.mk K J)⁻¹)) s := by
  have hsum : Summable (idealTerm K (classWeight W (ClassGroup.mk K J)⁻¹) s) :=
    summable_idealTerm_of_bounded_of_one_lt_re (norm_classWeight_le W _) hs
  rw [LSeries_normCoeff K hsum]
  have hsupp : Function.support (idealTerm K (classWeight W (ClassGroup.mk K J)⁻¹) s) ⊆
      {𝔟 | ClassGroup.mk0 𝔟 = (ClassGroup.mk K J)⁻¹} := by
    intro 𝔟 h𝔟
    by_contra hc
    have hc' : ¬ ClassGroup.mk0 𝔟 = (ClassGroup.mk K J)⁻¹ := hc
    exact h𝔟 (by simp only [idealTerm_def, classWeight_apply, hc', ite_false, zero_div])
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun 𝔟 ↦ ?_
  have h𝔟 := 𝔟.2
  simp only [idealTerm_def, classWeight_apply, h𝔟, ite_true, cpow_neg, div_eq_mul_inv]


open scoped Classical in
/-- **The Mellin transform of the centred Hecke kernel, `LSeries` form** (for stage H4). For a
unit fundamental domain `D`, `J` prime to the conductor `𝔣` of `χ`, and `Re s > 1`, the Mellin
transform at `s/2 + Tr p / (2n)` is `mellinConst χ s · χ_u(J)` times the `LSeries` of the norm
coefficients of `χ_u` restricted to the class `[J]⁻¹`. Summed over the classes
(`sum_classWeight`) these restrictions give the whole weight `χ.primitive.unitaryWeight`. -/
theorem heckeCone_hasMellin_LSeries (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ idealsPrimeTo (unitaryModulus χ)) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u ↦ χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K)
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (mellinConst χ s * (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        LSeries (normCoeff K
          (classWeight χ.toHeckeCharacter.unitaryIdealWeight (ClassGroup.mk K J)⁻¹)) s) := by
  rw [← heckeCone_tsum_eq_LSeries _ J hs]
  exact heckeCone_hasMellin_heckeMellinKernel_sub χ hD J hJ hs

end ClassSeries

end TauTrack.S75
