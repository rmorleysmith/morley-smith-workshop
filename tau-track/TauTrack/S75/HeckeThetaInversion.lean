module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Theta
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.GaussSum
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Inverse
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic

/-!
# Hecke's theta inversion for a ramified Größencharakter

For a Größencharakter `χ` of a number field `K` (any infinity type, any conductor), with finite
conductor `𝔣`, an integral ideal `𝔞` prime to `𝔣` and `y₀ ∈ 𝔣^∨` with `y₀ 𝔣 𝔡 + 𝔣 = 𝓞 K`, we prove
Hecke's inversion formula for the twisted theta series `θ_χ(𝔞, y)` of TauCeti
(`Grossencharacter.heckeTheta`):

`θ_χ(𝔞, y) = 2^{r₂} (N𝔣 N𝔞 √|d_K|)⁻¹ (-i)^{Tr p} N(y)^{-1/2} ∏_w y_w^{-P_w} ∏_w (mult w)^{P_w}
  τ(χ, y₀) conj N(y₀^p) θ_{χ⁻¹}(J, y*)`,

with `J = y₀⁻¹ (𝔣𝔞)^∨ = y₀⁻¹ (𝔣𝔞𝔡)⁻¹` (in the class of `(𝔞𝔣𝔡)⁻¹`) and
`y*_w = (mult w · |y₀|_w)² / y_w` (`heckeTheta_inv`). The right-hand side is the theta series of
`Grossencharacter.inverse χ`: its finite character is `conj χ_f` and its harmonic polynomial is
`conj N(x^p)` (`finiteCharacterField_inverse_primitive`, `heckeTheta_inverse_eq`).

The proof follows Hecke (1920) and Neukirch, *Algebraic Number Theory*, VII §§6–8:

* `heckeTheta_mk0_eq_tsum_residueCharacter`: the theta series over `𝔞` through the residue
  character modulo `𝔣`;
* `tsum_ideal_eq_sum_tsum_coset`: the coset split `𝔞 = ⊔_{x mod 𝔣} (b_x + 𝔣𝔞)`;
* `tsum_harmonicFactor_mul_archGaussian_add_eq_tsum_dual`: shifted Poisson summation on the
  lattice of `𝔣𝔞`, with the dual lattice and the phase read through the trace;
* `sum_residueCharacter_mul_numberFieldTraceChar`: the finite Fourier sum collapses to the Gauss
  sum, `∑_x χ_f(x) e^{2πi Tr(b_x μ)} = conj χ_f(a) τ(χ, y₀)` when `μ ≡ a y₀`;
* `tsum_dual_eq_heckeTheta_inverse`: the dual series is the theta series of the inverse
  character on `J`;
* `exists_mem_dual_spanSingleton_mul_add_eq_one`: a parameter `y₀` exists.

TauCeti supplies the analytic and arithmetic inputs: shifted harmonic Poisson summation
`Grossencharacter.tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual`, the dual lattice of an
ideal lattice `idealLatticeEquivMixedDual` (`mixedDual_idealLattice`), the inner product through
the trace `mixedInner_mixedEmbedding_traceToEuclidean`, the Gauss sum and its twist
`Grossencharacter.gaussSum_smul`, the additive character `Ideal.traceAddChar_mk` and
`Ideal.mem_dual_iff_forall_numberFieldTraceChar_eq_one`, and the finite character of the
inverse `Grossencharacter.finiteCharacterK_eq_prod_finiteComponent_inv`. Mathlib supplies
`covolume_idealLattice` and `IsDedekindDomain.exists_add_spanSingleton_mul_eq`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate nonZeroDivisors Real

attribute [local instance] Fintype.ofFinite

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-! ### Integral ideals, their fractional ideals and their lattices -/

theorem mem_mk0_iff (𝔟 : (Ideal (𝓞 K))⁰) (x : K) :
    x ∈ ((FractionalIdeal.mk0 K 𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Submodule (𝓞 K) K) ↔
      ∃ r ∈ (𝔟 : Ideal (𝓞 K)), algebraMap (𝓞 K) K r = x := by
  rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]

/-- The points of a nonzero integral ideal are the points of its fractional ideal. -/
def idealEquivFrac (𝔟 : (Ideal (𝓞 K))⁰) :
    (𝔟 : Ideal (𝓞 K)) ≃
      ((FractionalIdeal.mk0 K 𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Submodule (𝓞 K) K) :=
  Equiv.ofBijective (fun r ↦ ⟨algebraMap (𝓞 K) K r, (mem_mk0_iff 𝔟 _).2 ⟨r, r.2, rfl⟩⟩)
    ⟨fun r s h ↦ by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (FaithfulSMul.algebraMap_injective (𝓞 K) K h), fun x ↦ by
        obtain ⟨r, hr, h⟩ := (mem_mk0_iff 𝔟 _).1 x.2
        exact ⟨⟨r, hr⟩, Subtype.ext h⟩⟩

@[simp]
theorem coe_idealEquivFrac (𝔟 : (Ideal (𝓞 K))⁰) (r : (𝔟 : Ideal (𝓞 K))) :
    (idealEquivFrac 𝔟 r : K) = algebraMap (𝓞 K) K r := rfl

/-- The points of a nonzero integral ideal are the points of its lattice in the mixed space. -/
def idealEquivLattice (𝔟 : (Ideal (𝓞 K))⁰) :
    (𝔟 : Ideal (𝓞 K)) ≃ idealLattice K (FractionalIdeal.mk0 K 𝔟) :=
  (idealEquivFrac 𝔟).trans (idealLatticeEquiv _)

@[simp]
theorem coe_idealEquivLattice (𝔟 : (Ideal (𝓞 K))⁰) (r : (𝔟 : Ideal (𝓞 K))) :
    (idealEquivLattice 𝔟 r : mixedSpace K) = mixedEmbedding K (algebraMap (𝓞 K) K r) := by
  rw [idealEquivLattice, Equiv.trans_apply, coe_idealLatticeEquiv, coe_idealEquivFrac]

/-! ### The change of pairing on the harmonic Gaussian -/

open scoped Classical in
/-- **The harmonic polynomial under `traceToEuclidean`**: doubling and conjugating the complex
coordinates multiplies `N(x^p)` by `∏_w (mult w)^{P_w}` and conjugates it. -/
theorem infinityType_harmonicFactor_traceToEuclidean (t : ContinuousInfinityType K)
    (x : mixedSpace K) :
    t.harmonicFactor (traceToEuclidean K x) =
      (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ t.harmonicExponent w) *
        conj (t.harmonicFactor x) := by
  rw [ContinuousInfinityType.harmonicFactor_def, ContinuousInfinityType.harmonicFactor_def,
    InfinitePlace.prod_eq_prod_mul_prod, map_mul, map_prod, map_prod]
  simp only [traceToEuclidean_apply_isReal, traceToEuclidean_apply_isComplex]
  have hr : ∀ w : {w : InfinitePlace K // w.IsReal},
      ((x.1 w : ℝ) : ℂ) ^ (t.realParity w).val =
        ((mult w.1 : ℕ) : ℂ) ^ t.harmonicExponent w.1 *
          conj (((x.1 w : ℝ) : ℂ) ^ (t.realParity w).val) := fun w ↦ by
    rw [mult_isReal w, map_pow, conj_ofReal]; simp
  have hc : ∀ w : {w : InfinitePlace K // w.IsComplex},
      TauCeti.complexHarmonicMonomial (t.complexAngularFrequency w) (2 * conj (x.2 w)) =
        ((mult w.1 : ℕ) : ℂ) ^ t.harmonicExponent w.1 *
          conj (TauCeti.complexHarmonicMonomial (t.complexAngularFrequency w) (x.2 w)) :=
    fun w ↦ by
      rw [TauCeti.complexHarmonicMonomial_mul, TauCeti.complexHarmonicMonomial_conj,
        TauCeti.complexHarmonicMonomial_neg, mult_isComplex w,
        t.harmonicExponent_of_isComplex w.2,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, TauCeti.complexHarmonicMonomial_ofReal]
      push_cast
      ring
  rw [Finset.prod_congr rfl fun w _ ↦ hr w, Finset.prod_congr rfl fun w _ ↦ hc w,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- `traceToEuclidean` on the argument of the Gaussian multiplies the parameter by
`(mult w)²`. -/
theorem archGaussian_traceToEuclidean (y : realSpace K) (x : mixedSpace K) :
    archGaussian y (traceToEuclidean K x) =
      archGaussian ((fun w ↦ (mult w : ℝ) ^ 2) * y) x := by
  simp only [archGaussian_apply, normAtPlace_traceToEuclidean, Pi.mul_apply]
  congr 4 with w
  ring

/-! ### The inverse character -/

/-- The theta constant `ε(χ) ∈ {0, 1}` is real. -/
theorem conj_heckeEpsilon (χ : Grossencharacter K 𝔪) : conj χ.heckeEpsilon = χ.heckeEpsilon := by
  rcases χ.heckeEpsilon_eq_zero_or_eq_one with h | h <;> simp [h]

/-- When `ε(χ) ≠ 0` the harmonic polynomial is `1`, so `ε(χ) N(x^p) = ε(χ)`. -/
theorem heckeEpsilon_mul_harmonicFactor (χ : Grossencharacter K 𝔪) (x : mixedSpace K) :
    χ.heckeEpsilon * χ.harmonicFactor x = χ.heckeEpsilon := by
  rcases χ.heckeEpsilon_eq_zero_or_eq_one with h | h
  · simp [h]
  rw [χ.harmonicFactor_eq_one_of_harmonicDegree_eq_zero (χ.heckeEpsilon_eq_one_iff.mp h).2,
    mul_one]

/-- **The finite character of the inverse is the conjugate finite character**, on all of `K`. -/
theorem finiteCharacterField_inverse_primitive (χ : Grossencharacter K 𝔪) (x : K) :
    χ.inverse.primitive.finiteCharacterField x = conj (χ.primitive.finiteCharacterField x) := by
  have hfp : χ.inverse.conductor.finitePart = χ.conductor.finitePart := by
    simp [HeckeCharacter.finiteConductor_inv]
  have hmem (z : Kˣ) :
      z ∈ primeToSubgroup χ.conductor ↔ z ∈ primeToSubgroup χ.inverse.conductor := by
    simp only [mem_primeToSubgroup, hfp]
  by_cases hx : ∃ z : primeToSubgroup χ.conductor, ((z : Kˣ) : K) = x
  · obtain ⟨z, rfl⟩ := hx
    have h2 := χ.inverse.primitive.finiteCharacterField_coe ⟨z, (hmem z).1 z.2⟩
    simp only at h2
    rw [h2, χ.primitive.finiteCharacterField_coe,
      Grossencharacter.finiteCharacterK_eq_prod_finiteComponent_inv,
      Grossencharacter.finiteCharacterK_eq_prod_finiteComponent_inv]
    have hn := χ.primitive.norm_finiteCharacterK z
    rw [Grossencharacter.finiteCharacterK_eq_prod_finiteComponent_inv] at hn
    rw [← Complex.inv_eq_conj hn]
    simp only [Grossencharacter.toHeckeCharacter_primitive,
      Grossencharacter.toHeckeCharacter_inverse,
      HeckeCharacter.finiteComponent_inv_apply, HeckeCharacter.finiteConductor_inv]
    simp
  · rw [χ.primitive.finiteCharacterField_eq_zero (not_exists.mp hx), map_zero]
    refine χ.inverse.primitive.finiteCharacterField_eq_zero fun z hz ↦ hx ⟨⟨z, (hmem z).2 z.2⟩, hz⟩

/-- **The theta series of the inverse character**: its finite character and harmonic polynomial
are the conjugates of those of `χ`, and its theta constant is `ε(χ)`. -/
theorem heckeTheta_inverse_eq (χ : Grossencharacter K 𝔪) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (y : realSpace K) :
    χ.inverse.heckeTheta J y = χ.heckeEpsilon + ∑' α : (J : Submodule (𝓞 K) K),
      conj (χ.primitive.finiteCharacterField α) * conj (χ.harmonicFactor (mixedEmbedding K α)) *
        archGaussian y (mixedEmbedding K α) := by
  have h := Grossencharacter.toHeckeCharacter_inverse χ
  rw [Grossencharacter.heckeTheta_def, Grossencharacter.heckeEpsilon_of_toHeckeCharacter_eq_inv h]
  simp only [finiteCharacterField_inverse_primitive,
    Grossencharacter.harmonicFactor_of_toHeckeCharacter_eq_inv h]

/-! ### The theta series through the residue character -/

/-- The residue character has values of norm at most `1`. -/
theorem norm_residueCharacter_le (χ : Grossencharacter K 𝔪) (x : 𝓞 K ⧸ 𝔪.finitePart) :
    ‖χ.residueCharacter x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · rw [← hx.unit_spec, ← MulChar.coe_equivToUnitHom]
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity (MulChar.apply_mem_rootsOfUnity _)).le
  · rw [MulChar.map_nonunit _ hx, norm_zero]
    exact zero_le_one

/-- At `0` the residue character times the harmonic polynomial is the theta constant `ε(χ)`:
both are `1` exactly when `𝔣 = 𝓞 K` and the polynomial is constant. -/
theorem residueCharacter_zero_mul_harmonicFactor_zero (χ : Grossencharacter K 𝔪) :
    χ.primitive.residueCharacter (0 : 𝓞 K ⧸ χ.conductor.finitePart) *
      χ.harmonicFactor 0 = χ.heckeEpsilon := by
  rw [χ.harmonicFactor_zero_right, Grossencharacter.heckeEpsilon_def]
  by_cases h𝔣 : χ.conductor.finitePart = ⊤
  · have h𝔣' : χ.toHeckeCharacter.finiteConductor = ⊤ := by
      rwa [Grossencharacter.finitePart_conductor] at h𝔣
    have : Subsingleton (𝓞 K ⧸ χ.conductor.finitePart) := Ideal.Quotient.subsingleton_iff.mpr h𝔣
    rw [Subsingleton.elim (0 : 𝓞 K ⧸ χ.conductor.finitePart) 1, MulChar.map_one]
    simp [h𝔣']
  · have h𝔣' : χ.toHeckeCharacter.finiteConductor ≠ ⊤ := by
      rwa [Grossencharacter.finitePart_conductor] at h𝔣
    have : Nontrivial (𝓞 K ⧸ χ.conductor.finitePart) := Ideal.Quotient.nontrivial_iff.mpr h𝔣
    rw [MulChar.map_zero]
    simp [h𝔣']

/-- **Hecke's theta series of an integral ideal through the residue character**:
`θ_χ(𝔞, y) = ∑_{r ∈ 𝔞} χ_f(r mod 𝔣) N(r^p) e^{-π ∑ y_w |r_w|²}`. The theta constant `ε(χ)` is
absorbed into the term at `r = 0`. -/
theorem heckeTheta_mk0_eq_tsum_residueCharacter (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    χ.heckeTheta (FractionalIdeal.mk0 K 𝔞) y = ∑' r : (𝔞 : Ideal (𝓞 K)),
      χ.primitive.residueCharacter (Ideal.Quotient.mk χ.conductor.finitePart r) *
        χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K r)) *
          archGaussian y (mixedEmbedding K (algebraMap (𝓞 K) K r)) := by
  classical
  have hL : Summable fun r : (𝔞 : Ideal (𝓞 K)) ↦
      ‖χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K r)) *
        archGaussian y (mixedEmbedding K (algebraMap (𝓞 K) K r))‖ := by
    have := (idealEquivLattice 𝔞).summable_iff.mpr (χ.summable_harmonicFactor_mul_archGaussian
      (idealLattice K (FractionalIdeal.mk0 K 𝔞)) y hy).norm
    simpa only [Function.comp_def, coe_idealEquivLattice] using this
  have hsum : Summable fun r : (𝔞 : Ideal (𝓞 K)) ↦
      χ.primitive.residueCharacter (Ideal.Quotient.mk χ.conductor.finitePart r) *
        χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K r)) *
          archGaussian y (mixedEmbedding K (algebraMap (𝓞 K) K r)) := by
    refine Summable.of_norm_bounded hL fun r ↦ ?_
    rw [mul_assoc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_residueCharacter_le χ.primitive _)
  rw [Grossencharacter.heckeTheta_def, ← (idealEquivFrac 𝔞).tsum_eq,
    hsum.tsum_eq_add_tsum_ite 0]
  simp only [coe_idealEquivFrac, ZeroMemClass.coe_zero, map_zero, archGaussian_zero, mul_one]
  congr 1
  · exact (residueCharacter_zero_mul_harmonicFactor_zero χ).symm
  refine tsum_congr fun r ↦ ?_
  split_ifs with hr
  · simp [hr]
  · have hr' : (r : 𝓞 K) ≠ 0 := fun h ↦ hr (Subtype.ext h)
    rw [Grossencharacter.finiteCharacterField_algebraMap,
      χ.primitive.finiteCharacter_eq_residueCharacter hr']

/-- **The harmonic polynomial of `χ` under `traceToEuclidean`**:
`N((T x)^p) = ∏_w (mult w)^{P_w} · conj N(x^p)`. -/
theorem harmonicFactor_traceToEuclidean (χ : Grossencharacter K 𝔪) (x : mixedSpace K) :
    χ.harmonicFactor (traceToEuclidean K x) =
      (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ χ.harmonicExponent w) *
        conj (χ.harmonicFactor x) := by
  simp only [Grossencharacter.harmonicFactor_eq_infinityType,
    Grossencharacter.harmonicExponent_eq_infinityType]
  exact infinityType_harmonicFactor_traceToEuclidean _ x

/-! ### The coset decomposition -/

/-- **Coset decomposition of an integral ideal prime to `𝔣`.** If `𝔞 + 𝔣 = 𝓞 K` and `b` picks
representatives in `𝔞` of the classes modulo `𝔣`, then `𝔞` is the disjoint union of the cosets
`b x + 𝔣𝔞` (`𝔞 ∩ 𝔣 = 𝔣𝔞`), and a series over `𝔞` weighted by a function of the class modulo `𝔣`
splits into finitely many shifted series over the lattice of `𝔣𝔞`. -/
theorem tsum_ideal_eq_sum_tsum_coset {𝔣 : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ 𝔣)]
    (𝔞 𝔣𝔞 : (Ideal (𝓞 K))⁰) (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ 𝔣 = ⊤)
    (h𝔣𝔞 : (𝔣𝔞 : Ideal (𝓞 K)) = 𝔣 * 𝔞)
    (b : 𝓞 K ⧸ 𝔣 → 𝓞 K) (hb : ∀ x, b x ∈ (𝔞 : Ideal (𝓞 K)))
    (hb' : ∀ x, Ideal.Quotient.mk 𝔣 (b x) = x) (c : 𝓞 K ⧸ 𝔣 → ℂ) (g : mixedSpace K → ℂ)
    (hg : ∀ x, Summable fun m : idealLattice K (FractionalIdeal.mk0 K 𝔣𝔞) ↦
      g (mixedEmbedding K (algebraMap (𝓞 K) K (b x)) + m)) :
    ∑' r : (𝔞 : Ideal (𝓞 K)),
        c (Ideal.Quotient.mk 𝔣 r) * g (mixedEmbedding K (algebraMap (𝓞 K) K r)) =
      ∑ x, c x * ∑' m : idealLattice K (FractionalIdeal.mk0 K 𝔣𝔞),
        g (mixedEmbedding K (algebraMap (𝓞 K) K (b x)) + m) := by
  classical
  have hfa𝔞 : ∀ ℓ ∈ (𝔣𝔞 : Ideal (𝓞 K)), ℓ ∈ (𝔞 : Ideal (𝓞 K)) := fun ℓ hℓ ↦
    Ideal.mul_le_right (h𝔣𝔞 ▸ hℓ)
  have hfa𝔣 : ∀ ℓ ∈ (𝔣𝔞 : Ideal (𝓞 K)), ℓ ∈ 𝔣 := fun ℓ hℓ ↦ Ideal.mul_le_left (h𝔣𝔞 ▸ hℓ)
  let ι (x : 𝓞 K ⧸ 𝔣) (ℓ : (𝔣𝔞 : Ideal (𝓞 K))) : (𝔞 : Ideal (𝓞 K)) :=
    ⟨b x + ℓ, add_mem (hb x) (hfa𝔞 ℓ ℓ.2)⟩
  have hι (x) : Function.Injective (ι x) := fun ℓ ℓ' h ↦
    Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  have hιmk (x) (ℓ : (𝔣𝔞 : Ideal (𝓞 K))) : Ideal.Quotient.mk 𝔣 (ι x ℓ) = x := by
    simp only [ι, map_add, hb', Ideal.Quotient.eq_zero_iff_mem.mpr (hfa𝔣 ℓ ℓ.2), add_zero]
  have hrange (x) (r : (𝔞 : Ideal (𝓞 K))) (hr : Ideal.Quotient.mk 𝔣 r = x) :
      r ∈ Set.range (ι x) := by
    have hmem : (r : 𝓞 K) - b x ∈ (𝔣𝔞 : Ideal (𝓞 K)) := by
      rw [h𝔣𝔞, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr (by rwa [sup_comm]))]
      exact ⟨Ideal.Quotient.eq.mp (hr.trans (hb' x).symm), Ideal.sub_mem _ r.2 (hb x)⟩
    exact ⟨⟨_, hmem⟩, Subtype.ext (by simp [ι])⟩
  let F (x : 𝓞 K ⧸ 𝔣) (r : (𝔞 : Ideal (𝓞 K))) : ℂ :=
    if Ideal.Quotient.mk 𝔣 r = x then c x * g (mixedEmbedding K (algebraMap (𝓞 K) K r)) else 0
  have hFsupp (x) : ∀ r ∉ Set.range (ι x), F x r = 0 := fun r hr ↦
    ite_eq_right_iff.mpr fun h ↦ (hr (hrange x r h)).elim
  have hFι (x) (ℓ : (𝔣𝔞 : Ideal (𝓞 K))) : F x (ι x ℓ) =
      c x * g (mixedEmbedding K (algebraMap (𝓞 K) K (b x)) + idealEquivLattice 𝔣𝔞 ℓ) := by
    simp only [F, hιmk, ite_true, coe_idealEquivLattice, ι, map_add]
  have hFsum (x) : Summable (F x) := by
    rw [← (hι x).summable_iff (hFsupp x)]
    have := ((idealEquivLattice 𝔣𝔞).summable_iff.mpr (hg x)).mul_left (c x)
    simpa only [Function.comp_def, hFι] using this
  have hsplit (r : (𝔞 : Ideal (𝓞 K))) :
      c (Ideal.Quotient.mk 𝔣 r) * g (mixedEmbedding K (algebraMap (𝓞 K) K r)) =
        ∑ x, F x r := by
    simp only [F, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [tsum_congr hsplit, Summable.tsum_finsetSum fun x _ ↦ hFsum x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← (hι x).tsum_eq fun r hr ↦ by_contra fun h ↦ hr (hFsupp x r h)]
  simp only [hFι, tsum_mul_left]
  rw [(idealEquivLattice 𝔣𝔞).tsum_eq
    (fun m ↦ g (mixedEmbedding K (algebraMap (𝓞 K) K (b x)) + m))]

/-! ### Poisson summation on one coset, read through the trace dual -/

open scoped Classical in
/-- **Shifted Poisson summation on an ideal lattice, with the dual read through the trace.**
For fractional ideals `L` and its trace dual `L^∨`, and a shift `b ∈ K`,
`∑_{m ∈ σ(L)} N((σb + m)^p) e^{-π⟨y(σb + m), σb + m⟩}` is
`covol(σL)⁻¹ (-i)^{Tr p} N(y)^{-1/2} ∏_w y_w^{-P_w} ∏_w (mult w)^{P_w}` times
`∑_{μ ∈ L^∨} conj N(μ^p) e^{-π ∑_w (mult w)² y_w⁻¹ |μ_w|²} e^{2πi Tr(bμ)}`. -/
theorem tsum_harmonicFactor_mul_archGaussian_add_eq_tsum_dual (χ : Grossencharacter K 𝔪)
    (L Ld : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hLd : (Ld : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (L : FractionalIdeal (𝓞 K)⁰ K))
    (y : realSpace K) (b : K) :
    ∑' m : idealLattice K L, χ.harmonicFactor (mixedEmbedding K b + m) *
        archGaussian y (mixedEmbedding K b + m) =
      (ZLattice.covolume (idealLattice K L) : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
        (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ χ.harmonicExponent w) *
        ∑' μ : (Ld : Submodule (𝓞 K) K), conj (χ.harmonicFactor (mixedEmbedding K μ)) *
          archGaussian ((fun w ↦ (mult w : ℝ) ^ 2) * y⁻¹) (mixedEmbedding K μ) *
          (numberFieldTraceChar K (b * μ) : ℂ) := by
  have hterm (μ : (Ld : Submodule (𝓞 K) K)) :
      χ.harmonicFactor (traceToEuclidean K (mixedEmbedding K μ)) *
          archGaussian y⁻¹ (traceToEuclidean K (mixedEmbedding K μ)) *
          cexp (2 * π * I * mixedInner K (mixedEmbedding K b)
            (traceToEuclidean K (mixedEmbedding K μ))) =
        (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ χ.harmonicExponent w) *
          (conj (χ.harmonicFactor (mixedEmbedding K μ)) *
            archGaussian ((fun w ↦ (mult w : ℝ) ^ 2) * y⁻¹) (mixedEmbedding K μ) *
            (numberFieldTraceChar K (b * μ) : ℂ)) := by
    rw [harmonicFactor_traceToEuclidean, archGaussian_traceToEuclidean,
      mixedInner_mixedEmbedding_traceToEuclidean, numberFieldTraceChar_apply,
      Real.fourierChar_apply]
    have : cexp (2 * π * I * ((Algebra.trace ℚ K (b * μ) : ℚ) : ℝ)) =
        cexp (((2 * π * ((Algebra.trace ℚ K (b * μ) : ℚ) : ℝ) : ℝ) : ℂ) * I) := by
      congr 1; push_cast; ring
    rw [this]
    ring
  rw [χ.tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual,
    ← (idealLatticeEquivMixedDual hLd).tsum_eq, ← (idealLatticeEquiv Ld).tsum_eq]
  simp only [coe_idealLatticeEquivMixedDual, coe_idealLatticeEquiv]
  rw [tsum_congr hterm, tsum_mul_left, ← mul_assoc]

/-- The dual series converges absolutely, against any bounded coefficient. -/
theorem summable_conj_harmonicFactor_mul_archGaussian_mul (χ : Grossencharacter K 𝔪)
    (Ld : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {y : realSpace K} (hy : ∀ w, 0 < y w)
    (φ : K → ℂ) (hφ : ∀ μ, ‖φ μ‖ ≤ 1) :
    Summable fun μ : (Ld : Submodule (𝓞 K) K) ↦
      conj (χ.harmonicFactor (mixedEmbedding K μ)) * archGaussian y (mixedEmbedding K μ) *
        φ μ := by
  have hL := (idealLatticeEquiv Ld).summable_iff.mpr (χ.summable_harmonicFactor_mul_archGaussian
      (idealLattice K Ld) y hy).norm
  simp only [Function.comp_def, coe_idealLatticeEquiv] at hL
  refine Summable.of_norm_bounded hL fun μ ↦ ?_
  simp only [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_right (by positivity) (hφ μ)

/-! ### The finite Fourier transform of the residue character -/

/-- **The coset sum collapses to the Gauss sum.** Let `b` pick representatives in `𝔞` of the
classes modulo `𝔣`. If `μ ≡ a y₀` modulo the trace dual of `𝔞`, with `a ∈ 𝓞 K`, then
`∑_{x mod 𝔣} χ_f(x) e^{2πi Tr(b_x μ)} = conj χ_f(a) · τ(χ, y₀)`: the phase only sees `μ` through
`a y₀` on `𝔞`, and `τ(χ, a y₀) = conj χ_f(a) τ(χ, y₀)` (Neukirch VII (6.4), TauCeti's
`gaussSum_smul`, for the primitive presentation). -/
theorem sum_residueCharacter_mul_numberFieldTraceChar (χ : Grossencharacter K 𝔪)
    {𝔞 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) (b : 𝓞 K ⧸ χ.conductor.finitePart → 𝓞 K)
    (hb : ∀ x, b x ∈ 𝔞) (hb' : ∀ x, Ideal.Quotient.mk χ.conductor.finitePart (b x) = x)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K)) (μ : K) (a : 𝓞 K)
    (hμ : μ - algebraMap (𝓞 K) K a * y₀ ∈
      FractionalIdeal.dual ℤ ℚ (𝔞 : FractionalIdeal (𝓞 K)⁰ K)) :
    ∑ x, χ.primitive.residueCharacter x *
        (numberFieldTraceChar K (algebraMap (𝓞 K) K (b x) * μ) : ℂ) =
      conj (χ.primitive.residueCharacter (Ideal.Quotient.mk χ.conductor.finitePart a)) *
        χ.primitive.gaussSum y₀ := by
  rw [← χ.primitive.gaussSum_smul (by simp) a y₀, Grossencharacter.gaussSum_def, gaussSum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  conv_rhs => arg 2; rw [← hb' x]
  rw [Ideal.traceAddChar_mk]
  congr 2
  have h1 := (Ideal.mem_dual_iff_forall_numberFieldTraceChar_eq_one 𝔞 h𝔞 _).mp hμ (b x) (hb x)
  have h2 : algebraMap (𝓞 K) K (b x) * μ =
      (μ - algebraMap (𝓞 K) K a * y₀) * algebraMap (𝓞 K) K (b x) +
        ((a • y₀ : (FractionalIdeal.dual ℤ ℚ
          (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K) *
          algebraMap (𝓞 K) K (b x) := by
    simp only [Submodule.coe_smul, Algebra.smul_def]
    ring
  rw [h2, AddChar.map_add_eq_mul, h1, one_mul]

/-! ### The dual side -/

omit [NumberField K] in
/-- **An integral element of `B 𝔞` congruent to `1` modulo `𝔣`**, when `B + 𝔣 = 1` and
`𝔞 + 𝔣 = 𝓞 K`. -/
theorem exists_algebraMap_mem_mul_sub_one_mem {𝔣 𝔞 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ⊔ 𝔣 = ⊤)
    {B : FractionalIdeal (𝓞 K)⁰ K} (hB : B + (𝔣 : FractionalIdeal (𝓞 K)⁰ K) = 1) :
    ∃ d : 𝓞 K, algebraMap (𝓞 K) K d ∈ B * (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ∧ d - 1 ∈ 𝔣 := by
  have h1 : (1 : K) ∈ B + (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := hB ▸ FractionalIdeal.one_mem_one _
  obtain ⟨β, hβ, f₁, hf₁, hβf⟩ := (FractionalIdeal.mem_add _ _ _).mp h1
  obtain ⟨f₁', hf₁', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hf₁
  obtain ⟨a₁, ha₁, f₂, hf₂, haf⟩ :=
    Submodule.mem_sup.mp (h𝔞 ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ 𝔞 ⊔ 𝔣)
  refine ⟨(1 - f₁') * a₁, ?_, ?_⟩
  · have hβ' : β = algebraMap (𝓞 K) K (1 - f₁') := by
      rw [map_sub, map_one]; linear_combination hβf
    rw [map_mul, ← hβ']
    exact FractionalIdeal.mul_mem_mul hβ ((FractionalIdeal.mem_coeIdeal _).mpr ⟨a₁, ha₁, rfl⟩)
  · have : (1 - f₁') * a₁ - 1 = -f₁' * a₁ - f₂ := by linear_combination haf
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (neg_mem hf₁')) hf₂

/-- **The residue character on the dual side.** If `d ≡ 1 mod 𝔣` and `a = α d` is integral, with
`α ≠ 0` in `K`, then `χ_f(a mod 𝔣) = χ_f(α)`: `d` is prime to `𝔣`, with `χ_f(d) = 1`. -/
theorem residueCharacter_mk_eq_finiteCharacterField (χ : Grossencharacter K 𝔪) {d a : 𝓞 K}
    (hd : d - 1 ∈ χ.conductor.finitePart) {α : K} (hα : α ≠ 0)
    (ha : algebraMap (𝓞 K) K a = α * algebraMap (𝓞 K) K d) :
    χ.primitive.residueCharacter (Ideal.Quotient.mk χ.conductor.finitePart a) =
      χ.primitive.finiteCharacterField α := by
  by_cases h𝔣 : χ.conductor.finitePart = ⊤
  · have : Subsingleton (𝓞 K ⧸ χ.conductor.finitePart) := Ideal.Quotient.subsingleton_iff.mpr h𝔣
    rw [Subsingleton.elim (Ideal.Quotient.mk χ.conductor.finitePart a) 1, MulChar.map_one,
      χ.primitive.finiteCharacterField_eq_one_of_finitePart_eq_top h𝔣 hα]
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h𝔣 (Ideal.eq_top_of_isUnit_mem _ (by simpa using neg_mem hd) isUnit_one)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero] at ha
    exact ha.elim hα ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hd0)
  have hmk : Ideal.Quotient.mk χ.conductor.finitePart d = 1 := by
    rw [← map_one (Ideal.Quotient.mk χ.conductor.finitePart)]
    exact Ideal.Quotient.eq.mpr hd
  have hχd : χ.primitive.finiteCharacter d = 1 :=
    χ.primitive.finiteCharacter_eq_one_of_mk_eq_one hd0 hmk
  have hcop : χ.conductor.IsCoprimeTo (Ideal.span {d}) := by
    by_contra h
    rw [← χ.primitive.finiteCharacter_eq_zero_iff, hχd] at h
    exact one_ne_zero h
  obtain ⟨x, hx⟩ := Modulus.isCoprimeTo_span_singleton_iff.mp hcop
  have hxd : (χ.primitive.finiteCharacterK x : ℂ) = 1 := by
    rw [← χ.primitive.finiteCharacter_eq_finiteCharacterK x hx.symm, hχd]
  rw [← χ.primitive.finiteCharacter_eq_residueCharacter ha0,
    ← Grossencharacter.finiteCharacterField_algebraMap, ha, mul_comm,
    ← RingOfIntegers.coe_eq_algebraMap, ← hx, Grossencharacter.finiteCharacterField_coe_mul, hxd,
    one_mul]

/-- **The dual series is the theta series of the inverse character.** Write the points of the
trace dual `(𝔣𝔞)^∨ = (𝔣𝔞𝔡)⁻¹` as `μ = y₀ α` with `α ∈ J = y₀⁻¹ (𝔣𝔞)^∨`. The coset sum at `μ`
is `conj χ_f(α) τ(χ, y₀)` (`sum_residueCharacter_mul_numberFieldTraceChar`, through an element
`d ≡ 1 mod 𝔣` of `J⁻¹ = y₀ 𝔣 𝔡 𝔞`), and the archimedean factors of `y₀` come out, so the dual
series is `conj N(y₀^p) τ(χ, y₀) θ_{χ̄}(J, |y₀|² y)`. -/
theorem tsum_dual_eq_heckeTheta_inverse (χ : Grossencharacter K 𝔪) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (b : 𝓞 K ⧸ χ.conductor.finitePart → 𝓞 K) (hb : ∀ x, b x ∈ (𝔞 : Ideal (𝓞 K)))
    (hb' : ∀ x, Ideal.Quotient.mk χ.conductor.finitePart (b x) = x)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (Jd J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJd : (Jd : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ * Jd)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    ∑' μ : (Jd : Submodule (𝓞 K) K), conj (χ.harmonicFactor (mixedEmbedding K μ)) *
        archGaussian y (mixedEmbedding K μ) *
        ∑ x, χ.primitive.residueCharacter x *
          (numberFieldTraceChar K (algebraMap (𝓞 K) K (b x) * μ) : ℂ) =
      conj (χ.harmonicFactor (mixedEmbedding K y₀)) * χ.primitive.gaussSum y₀ *
        χ.inverse.heckeTheta J (fun w ↦ normAtPlace w (mixedEmbedding K y₀) ^ 2 * y w) := by
  classical
  have h𝔞0 : (𝔞 : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔞
  have h𝔣0 : χ.conductor.finitePart ≠ ⊥ := χ.conductor.finitePart_ne_bot
  have hy₀0 : (y₀ : K) ≠ 0 := by
    intro h0
    apply J.ne_zero
    rw [hJ, h0, inv_zero, map_zero, zero_mul]
  set y' : realSpace K := fun w ↦ normAtPlace w (mixedEmbedding K y₀) ^ 2 * y w with hy'def
  have hy' : ∀ w, 0 < y' w := fun w ↦ by
    have : 0 < normAtPlace w (mixedEmbedding K y₀) := by
      rw [normAtPlace_apply]; exact w.pos_iff.mpr hy₀0
    exact mul_pos (pow_pos this 2) (hy w)
  -- the points of `(𝔣𝔞)^∨` are the `y₀ α`, `α ∈ J`
  have hJd' : (Jd : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * J := by
    rw [hJ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hy₀0, map_one, one_mul]
  have hmem (x : K) : x ∈ (Jd : Submodule (𝓞 K) K) ↔
      ∃ c ∈ (J : Submodule (𝓞 K) K), x = (y₀ : K) * c := by
    rw [FractionalIdeal.mem_coeToSubmodule, hJd', FractionalIdeal.mem_singleton_mul]
    rfl
  let e : (J : Submodule (𝓞 K) K) ≃ (Jd : Submodule (𝓞 K) K) :=
    Equiv.ofBijective (fun α ↦ ⟨(y₀ : K) * α, (hmem _).2 ⟨α, α.2, rfl⟩⟩)
      ⟨fun α β h ↦ by
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext (mul_left_cancel₀ hy₀0 h), fun μ ↦ by
          obtain ⟨c, hc, h⟩ := (hmem μ).1 μ.2
          exact ⟨⟨c, hc⟩, Subtype.ext h.symm⟩⟩
  have he (α : (J : Submodule (𝓞 K) K)) : (e α : K) = (y₀ : K) * α := rfl
  -- an element `d ≡ 1 mod 𝔣` of `J⁻¹ = y₀ 𝔣 𝔡 𝔞`
  obtain ⟨d, hdB, hd1⟩ := exists_algebraMap_mem_mul_sub_one_mem h𝔞 hy₀
  have hJB : (J : FractionalIdeal (𝓞 K)⁰ K) *
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) *
          ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) = 1 := by
    have hD : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    have hf : (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr h𝔣0
    have ha : ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞0
    have hs : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy₀0
    rw [hJ, hJd, FractionalIdeal.dual_eq_mul_inv ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
      FractionalIdeal.coeIdeal_mul,
      coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K),
      ← FractionalIdeal.spanSingleton_inv]
    calc _ = ((FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K))⁻¹ *
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) *
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹) *
          (((χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) *
              ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ *
            ((χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) *
              ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))) := by ring
      _ = 1 := by
        simp only [inv_mul_cancel₀ hs, mul_inv_cancel₀ hD, inv_mul_cancel₀ (mul_ne_zero hf ha),
          one_mul]
  have hint (α : (J : Submodule (𝓞 K) K)) :
      ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = α * algebraMap (𝓞 K) K d := by
    have h := FractionalIdeal.mul_mem_mul α.2 hdB
    rw [hJB] at h
    exact (FractionalIdeal.mem_one_iff _).mp h
  have hJdmem (x : K) (hx : x ∈ (Jd : Submodule (𝓞 K) K)) : x ∈ FractionalIdeal.dual ℤ ℚ
      ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rwa [FractionalIdeal.mem_coeToSubmodule, hJd] at hx
  -- the term at `y₀ α`
  have hterm (α : (J : Submodule (𝓞 K) K)) :
      conj (χ.harmonicFactor (mixedEmbedding K (e α))) *
          archGaussian y (mixedEmbedding K (e α)) *
          ∑ x, χ.primitive.residueCharacter x *
            (numberFieldTraceChar K (algebraMap (𝓞 K) K (b x) * (e α)) : ℂ) =
        conj (χ.harmonicFactor (mixedEmbedding K y₀)) * χ.primitive.gaussSum y₀ *
          (conj (χ.primitive.finiteCharacterField α) *
              conj (χ.harmonicFactor (mixedEmbedding K α)) *
              archGaussian y' (mixedEmbedding K α) +
            if α = 0 then χ.heckeEpsilon else 0) := by
    obtain ⟨a, ha⟩ := hint α
    have hμ : (e α : K) - algebraMap (𝓞 K) K a * y₀ ∈
        FractionalIdeal.dual ℤ ℚ ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [Ideal.mem_dual_iff_forall_numberFieldTraceChar_eq_one _ h𝔞0]
      intro c hc
      have h1 := (Ideal.mem_dual_iff_forall_numberFieldTraceChar_eq_one _
        (fun h ↦ (Ideal.mul_eq_bot.mp h).elim h𝔣0 h𝔞0) _).mp (hJdmem _ (e α).2) ((1 - d) * c)
        (Ideal.mul_mem_mul (by simpa using neg_mem hd1) hc)
      convert h1 using 2
      rw [he, ha, map_mul, map_sub, map_one]
      ring
    rw [sum_residueCharacter_mul_numberFieldTraceChar χ h𝔞0 b hb hb' y₀ _ a hμ, he, map_mul,
      χ.harmonicFactor_mul, map_mul, archGaussian_mul, ← hy'def]
    by_cases hα : α = 0
    · subst hα
      have ha0 : a = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by
        rw [ha, ZeroMemClass.coe_zero, zero_mul, map_zero])
      have hε := congrArg conj (residueCharacter_zero_mul_harmonicFactor_zero χ)
      rw [map_mul, conj_heckeEpsilon] at hε
      simp only [ha0, ZeroMemClass.coe_zero, map_zero, archGaussian_zero, ite_true,
        Grossencharacter.finiteCharacterField_zero]
      linear_combination (conj (χ.harmonicFactor (mixedEmbedding K y₀)) *
        χ.primitive.gaussSum y₀) * hε
    · have hα' : (α : K) ≠ 0 := fun h ↦ hα (Subtype.ext h)
      rw [residueCharacter_mk_eq_finiteCharacterField χ hd1 hα' ha, ite_eq_right_iff.mpr
        (fun h ↦ absurd h hα), add_zero]
      ring
  have hg : Summable fun α : (J : Submodule (𝓞 K) K) ↦
      conj (χ.primitive.finiteCharacterField α) *
        conj (χ.harmonicFactor (mixedEmbedding K α)) * archGaussian y' (mixedEmbedding K α) := by
    refine (summable_conj_harmonicFactor_mul_archGaussian_mul χ J hy'
      (fun α ↦ conj (χ.primitive.finiteCharacterField α)) fun α ↦ ?_).congr fun α ↦ by ring
    rw [Complex.norm_conj]
    exact χ.primitive.norm_finiteCharacterField_le α
  rw [← e.tsum_eq, tsum_congr hterm, tsum_mul_left, hg.tsum_add (hasSum_ite_eq 0 _).summable,
    tsum_ite_eq, heckeTheta_inverse_eq, add_comm]

/-! ### A Gauss sum parameter -/

/-- **A primitive Gauss sum parameter exists** (as in Neukirch VII §6): for a nonzero integral ideal
`𝔣` there is `y₀ ∈ 𝔣^∨ = (𝔣𝔡)⁻¹` with `y₀ 𝔣 𝔡 + 𝔣 = 𝓞 K`, i.e. `y₀ 𝔣 𝔡` integral and prime to `𝔣`.
This is the hypothesis of TauCeti's `norm_gaussSum` and of `heckeTheta_inv`. -/
theorem exists_mem_dual_spanSingleton_mul_add_eq_one {𝔣 : Ideal (𝓞 K)} (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ y₀ : (FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K),
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * 𝔣 *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + 𝔣 = 1 := by
  have hf : (𝔣 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔣
  have hd : (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq
    (FractionalIdeal.coeIdeal_le_one (I := 𝔣)) hf (mul_ne_zero hf hd)
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ x * 𝔣 *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [← hx, mul_assoc]
    exact le_sup_right
  have hmem : x ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.le_dual_iff ℤ ℚ hf,
      ← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)),
      ← coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_eq_one_div,
      FractionalIdeal.le_div_iff_mul_le hd]
    exact hle
  exact ⟨⟨x, hmem⟩, by rw [← hx, add_comm, mul_assoc]⟩

/-! ### The inversion formula -/

open scoped Classical in
/-- **Theta of an ideal prime to the conductor, as a dual series.** Split `𝔞` into the cosets
`b_x + 𝔣𝔞` (`tsum_ideal_eq_sum_tsum_coset`), apply shifted Poisson summation on each
(`tsum_harmonicFactor_mul_archGaussian_add_eq_tsum_dual`) and exchange the finite sum over the
classes with the dual series: `θ_χ(𝔞, y)` is `covol(σ(𝔣𝔞))⁻¹ (-i)^{Tr p} N(y)^{-1/2}
∏_w y_w^{-P_w} ∏_w (mult w)^{P_w}` times
`∑_{μ ∈ (𝔣𝔞)^∨} conj N(μ^p) e^{-π ∑_w (mult w)² y_w⁻¹ |μ_w|²} ∑_x χ_f(x) e^{2πi Tr(b_x μ)}`. -/
theorem heckeTheta_mk0_eq_tsum_dual (χ : Grossencharacter K 𝔪) (𝔞 𝔣𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (h𝔣𝔞 : (𝔣𝔞 : Ideal (𝓞 K)) = χ.conductor.finitePart * 𝔞)
    (b : 𝓞 K ⧸ χ.conductor.finitePart → 𝓞 K) (hb : ∀ x, b x ∈ (𝔞 : Ideal (𝓞 K)))
    (hb' : ∀ x, Ideal.Quotient.mk χ.conductor.finitePart (b x) = x)
    (Jd : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJd : (Jd : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    χ.heckeTheta (FractionalIdeal.mk0 K 𝔞) y =
      (ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K 𝔣𝔞)) : ℂ)⁻¹ *
        (-I) ^ χ.harmonicDegree * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ χ.harmonicExponent w) *
        ∑' μ : (Jd : Submodule (𝓞 K) K), conj (χ.harmonicFactor (mixedEmbedding K μ)) *
          archGaussian ((fun w ↦ (mult w : ℝ) ^ 2) * y⁻¹) (mixedEmbedding K μ) *
          ∑ x, χ.primitive.residueCharacter x *
            (numberFieldTraceChar K (algebraMap (𝓞 K) K (b x) * μ) : ℂ) := by
  have hLd : (Jd : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ
      ((FractionalIdeal.mk0 K 𝔣𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coe_mk0, h𝔣𝔞, hJd]
  have hy' : ∀ w, 0 < ((fun w ↦ (mult w : ℝ) ^ 2) * y⁻¹ : realSpace K) w := fun w ↦ by
    simp only [Pi.mul_apply, Pi.inv_apply]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr w.mult_pos) 2) (inv_pos.mpr (hy w))
  have hS (x : 𝓞 K ⧸ χ.conductor.finitePart) : Summable fun μ : (Jd : Submodule (𝓞 K) K) ↦
      conj (χ.harmonicFactor (mixedEmbedding K μ)) *
        archGaussian ((fun w ↦ (mult w : ℝ) ^ 2) * y⁻¹) (mixedEmbedding K μ) *
        (χ.primitive.residueCharacter x *
          (numberFieldTraceChar K (algebraMap (𝓞 K) K (b x) * μ) : ℂ)) :=
    summable_conj_harmonicFactor_mul_archGaussian_mul χ Jd hy' (fun μ ↦
      χ.primitive.residueCharacter x * (numberFieldTraceChar K (algebraMap (𝓞 K) K (b x) * μ) : ℂ))
      fun μ ↦ by
        rw [norm_mul, Circle.norm_coe, mul_one]
        exact norm_residueCharacter_le χ.primitive x
  rw [heckeTheta_mk0_eq_tsum_residueCharacter χ 𝔞 hy]
  conv_lhs => enter [1, r]; rw [mul_assoc]
  rw [tsum_ideal_eq_sum_tsum_coset 𝔞 𝔣𝔞 h𝔞 h𝔣𝔞 b hb hb' χ.primitive.residueCharacter
    (fun z ↦ χ.harmonicFactor z * archGaussian y z)
    (fun x ↦ χ.summable_harmonicFactor_mul_archGaussian_add _ y hy _)]
  simp only [tsum_harmonicFactor_mul_archGaussian_add_eq_tsum_dual χ _ Jd hLd y]
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun x _ ↦ hS x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have : ∑' μ : (Jd : Submodule (𝓞 K) K), conj (χ.harmonicFactor (mixedEmbedding K μ)) *
        archGaussian ((fun w ↦ (mult w : ℝ) ^ 2) * y⁻¹) (mixedEmbedding K μ) *
        (χ.primitive.residueCharacter x *
          (numberFieldTraceChar K (algebraMap (𝓞 K) K (b x) * μ) : ℂ)) =
      χ.primitive.residueCharacter x * ∑' μ : (Jd : Submodule (𝓞 K) K),
        conj (χ.harmonicFactor (mixedEmbedding K μ)) *
          archGaussian ((fun w ↦ (mult w : ℝ) ^ 2) * y⁻¹) (mixedEmbedding K μ) *
          (numberFieldTraceChar K (algebraMap (𝓞 K) K (b x) * μ) : ℂ) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun μ ↦ by ring
  rw [this]
  ring

/-- **Hecke's theta inversion formula for a Größencharakter** (Hecke 1920; Neukirch VII (8.3)).
Let `𝔣` be the finite part of the conductor of `χ`, `𝔞` an integral ideal prime to `𝔣`, and
`y₀ ∈ 𝔣^∨` an element with `y₀ 𝔣 𝔡 + 𝔣 = 𝓞 K` (so that the Gauss sum `τ(χ, y₀)` is primitive,
`|τ(χ, y₀)|² = N𝔣`). Put `J = y₀⁻¹ (𝔣𝔞)^∨ = y₀⁻¹ (𝔣𝔞𝔡)⁻¹`, a fractional ideal in the class of
`(𝔞𝔣𝔡)⁻¹`. Then
`θ_χ(𝔞, y) = 2^{r₂} (N𝔣 N𝔞 √|d_K|)⁻¹ (-i)^{Tr p} N(y)^{-1/2} ∏_w y_w^{-P_w} ∏_w (mult w)^{P_w}
  τ(χ, y₀) conj N(y₀^p) θ_{χ⁻¹}(J, y*)`, with `y*_w = (mult w · |y₀|_w)² / y_w`. The right-hand
theta series is the one of `Grossencharacter.inverse χ`, whose finite character is `conj χ_f` and
whose harmonic polynomial is `conj N(x^p)` (`heckeTheta_inverse_eq`). -/
theorem heckeTheta_inv (χ : Grossencharacter K 𝔪) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    χ.heckeTheta (FractionalIdeal.mk0 K 𝔞) y =
      (2 : ℂ) ^ nrComplexPlaces K / ((Ideal.absNorm χ.conductor.finitePart *
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) * ((√|discr K| : ℝ) : ℂ)) *
      (-I) ^ χ.harmonicDegree * (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
      ((∏ w : InfinitePlace K, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
      (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ χ.harmonicExponent w) *
      χ.primitive.gaussSum y₀ * conj (χ.harmonicFactor (mixedEmbedding K y₀)) *
      χ.inverse.heckeTheta J (fun w ↦ (mult w * w (y₀ : K)) ^ 2 / y w) := by
  classical
  have h𝔣0 : χ.conductor.finitePart ≠ ⊥ := χ.conductor.finitePart_ne_bot
  have h𝔞0 : (𝔞 : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔞
  obtain ⟨𝔣𝔞, h𝔣𝔞⟩ : ∃ 𝔣𝔞 : (Ideal (𝓞 K))⁰,
      (𝔣𝔞 : Ideal (𝓞 K)) = χ.conductor.finitePart * 𝔞 :=
    ⟨⟨_, mul_mem (mem_nonZeroDivisors_of_ne_zero h𝔣0) 𝔞.2⟩, rfl⟩
  -- representatives of the classes modulo `𝔣` inside `𝔞`
  obtain ⟨a₁, ha₁, f₂, hf₂, haf⟩ := Submodule.mem_sup.mp
    (h𝔞 ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart)
  let b (x : 𝓞 K ⧸ χ.conductor.finitePart) : 𝓞 K := a₁ * (Ideal.Quotient.mk_surjective x).choose
  have hb (x) : b x ∈ (𝔞 : Ideal (𝓞 K)) := Ideal.mul_mem_right _ _ ha₁
  have hb' (x) : Ideal.Quotient.mk χ.conductor.finitePart (b x) = x := by
    have h1 : Ideal.Quotient.mk χ.conductor.finitePart a₁ = 1 := by
      rw [← map_one (Ideal.Quotient.mk χ.conductor.finitePart), Ideal.Quotient.eq]
      have : a₁ - 1 = -f₂ := by linear_combination haf
      rw [this]
      exact neg_mem hf₂
    simp only [b, map_mul, h1, one_mul, (Ideal.Quotient.mk_surjective x).choose_spec]
  let Jd : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 (FractionalIdeal.dual ℤ ℚ
      ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ (FractionalIdeal.coeIdeal_ne_zero.mpr
      fun h ↦ (Ideal.mul_eq_bot.mp h).elim h𝔣0 h𝔞0))
  have hy' : ∀ w, 0 < ((fun w ↦ (mult w : ℝ) ^ 2) * y⁻¹ : realSpace K) w := fun w ↦ by
    simp only [Pi.mul_apply, Pi.inv_apply]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr w.mult_pos) 2) (inv_pos.mpr (hy w))
  have hpar : (fun w ↦ normAtPlace w (mixedEmbedding K y₀) ^ 2 *
      ((fun w ↦ (mult w : ℝ) ^ 2) * y⁻¹ : realSpace K) w) =
        fun w ↦ (mult w * w (y₀ : K)) ^ 2 / y w := by
    funext w
    simp only [normAtPlace_apply, Pi.mul_apply, Pi.inv_apply]
    ring
  rw [heckeTheta_mk0_eq_tsum_dual χ 𝔞 𝔣𝔞 h𝔞 h𝔣𝔞 b hb hb' Jd rfl hy,
    tsum_dual_eq_heckeTheta_inverse χ 𝔞 h𝔞 b hb hb' y₀ hy₀ Jd J rfl hJ hy', hpar,
    covolume_idealLattice, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_natCast, h𝔣𝔞, map_mul, inv_pow]
  push_cast
  generalize (2 : ℂ) ^ nrComplexPlaces K = T
  simp only [mul_inv, inv_inv]
  ring

end TauTrack.S75
