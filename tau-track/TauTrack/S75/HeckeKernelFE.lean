module

public import TauTrack.S75.HeckeThetaInversion
public import TauTrack.S75.HeckeUnfolding
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.MellinKernel.Principal
public import TauCeti.NumberTheory.LSeries.MellinGrowth
public import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
import Mathlib.Tactic

/-!
# The functional equation of Hecke's kernel for a ramified Größencharakter (S75, stage H2)

Let `χ` be a Grössencharacter of a number field `K` of degree `n`, presented modulo `𝔪`, with
finite conductor `𝔣`, harmonic exponents `P_w`, harmonic degree `Tr p = Σ_w P_w` and
`q = Tr p / (2n)`. Fix an integral ideal `𝔞` comaximal with `𝔣`, a parameter `y₀ ∈ (𝔣𝔡)⁻¹` with
`y₀ 𝔣 𝔡 + 𝔣 = 1`, and the dual ideal `J = y₀⁻¹ (𝔣𝔞)^∨ = (y₀ 𝔣 𝔡 𝔞)⁻¹`. Stage H1
(`heckeTheta_inv`) inverts the twisted theta series pointwise. Integrating it over the norm-one
surface gives the inversion of Hecke's Mellin kernel (Hecke 1920; Neukirch,
*Algebraic Number Theory*, VII §8):

  `Θ_χ(D, 𝔞, 1/u) = W(χ, y₀) u ^ k Θ_{χ⁻¹}(D, J, u)` for `u > 0` (`heckeMellinKernel_inv`),

with the following data.
* Weight `k = 1/2 + Tr p / n` (`heckeKernelWeight`).
* Level `N = 1`: the radial scales and the dual parameter satisfy
  `S_χ(𝔞) S_{χ⁻¹}(J) N(z) = 1` (`heckeScale_mul_heckeScale_mul_archNorm`).
* The same fundamental domain `D' = D` on both sides. The substitution `x ↦ c x⁻¹`, with `c` the
  surface part of the dual parameter `z = ((mult w · |y₀|_w)²)_w`, preserves the surface measure
  and carries `D` to `c D⁻¹`; the kernel does not depend on the domain.
* Root number `W(χ, y₀) = (-i) ^ Tr p · τ(χ, y₀) · conj N(y₀ ^ p) / (√N𝔣 · |N(y₀ ^ p)|)`
  (`heckeKernelRoot`), where `τ` is TauCeti's Gauss sum of the primitive character and
  `N(y ^ p)` its harmonic factor. It has absolute value one (`norm_heckeKernelRoot`).

The kernels on `(0, ∞)` form a pair `heckeKernelFEPair : FEPairWithLevel ℂ` with constant terms
`f₀ = ε(χ) C_K` and `g₀ = ε(χ⁻¹) C_K = ε(χ) C_K`. Its completed function `Λ` gives the following.
* `heckeKernelFEPair_Λ_eq_LSeries`: on `Re s > 1`, `Λ(s/2 + q)` is the gamma factor times
  `χ_u(𝔞) Σ_{𝔟 ∈ [𝔞]⁻¹} χ_u(𝔟) N𝔟 ^ (-s)` (stage H3). `heckeKernelFEPair_symm_Λ_eq_LSeries` is the
  same for `χ⁻¹` on the class of `J`, which is prime to `𝔣`
  (`mem_idealsPrimeTo_unitaryModulus_inverse`).
* `heckeKernelFEPair_Λ_half_add_eq`: `Λ(s/2 + q) = W(χ, y₀) Λ^∨((1 - s)/2 + q)` for
  `s ≠ -2q, 1 + 2q`, and at every `s` when `ε(χ) = 0`. `heckeKernelFEPair_entireΛ_eq` is the
  pole-cleared form.
* `differentiable_heckeKernelFEPair_Λ_iff`: `Λ` is entire exactly when `𝔣 ≠ 1` or `Tr p ≠ 0`,
  by TauCeti's `heckeEpsilon_eq_zero_iff`; `heckeEpsilon_ofRayClassCharacter_eq_zero` covers a
  ray class character whose conductor contains a real place.
* `orderLE_heckeKernelFEPair_Λ` and `orderLE_heckeKernelFEPair_Λ_half_add`: when `ε(χ) = 0`,
  `Λ` and `s ↦ Λ(s/2 + q)` are entire of order at most one. The input is the decay
  `exp(-c u ^ (1/n))` of the centred kernel.

For an unramified character with `Tr p = 0`, `ε(χ) = 1`. Then the `Λ` of each class has poles
at `s = 0, 1`; for a nontrivial character they cancel in the sum over the classes (stage H4).
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate nonZeroDivisors Pointwise Topology

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-! ### The data of the inversion -/

/-- The dual parameter `z = ((mult w · |y₀|_w)²)_w`. In Hecke's inversion `y* = z / y`
(`heckeTheta_inv`); its surface part translates the domain of surface parameters. -/
def heckeDualParam (y₀ : K) : realSpace K := fun w ↦ ((mult w : ℝ) * w y₀) ^ 2

omit [NumberField K] in
theorem heckeDualParam_apply (y₀ : K) (w : InfinitePlace K) :
    heckeDualParam y₀ w = ((mult w : ℝ) * w y₀) ^ 2 := rfl

omit [NumberField K] in
theorem heckeDualParam_pos {y₀ : K} (hy₀ : y₀ ≠ 0) (w : InfinitePlace K) :
    0 < heckeDualParam y₀ w :=
  pow_pos (mul_pos (Nat.cast_pos.mpr w.mult_pos) (w.pos_iff.mpr hy₀)) 2

/-- `N(z) = 16^{r₂} |N(y₀)|²`. -/
theorem archNorm_heckeDualParam (y₀ : K) :
    archNorm (heckeDualParam y₀) = 16 ^ nrComplexPlaces K * |(Algebra.norm ℚ y₀ : ℝ)| ^ 2 := by
  have h : heckeDualParam y₀ =
      (fun w : InfinitePlace K ↦ (mult w : ℝ) ^ 2) * normAtAllPlaces (mixedEmbedding K y₀) ^ 2 := by
    funext w
    simp only [heckeDualParam_apply, Pi.mul_apply, Pi.pow_apply, normAtAllPlaces_apply,
      normAtPlace_apply]
    ring
  rw [h, map_mul, map_pow, archNorm_mult_sq, archNorm_normAtAllPlaces, norm_eq_norm,
    Rat.cast_abs]

/-- The weight `k = 1/2 + Tr p / n` of Hecke's kernel pair, `n = [K : ℚ]`. -/
def heckeKernelWeight (χ : Grossencharacter K 𝔪) : ℝ :=
  1 / 2 + (χ.harmonicDegree : ℝ) / (Module.finrank ℚ K : ℝ)

theorem heckeKernelWeight_pos (χ : Grossencharacter K 𝔪) : 0 < heckeKernelWeight χ := by
  rw [heckeKernelWeight]
  positivity

/-- **The root number of Hecke's kernel pair**:
`W(χ, y₀) = (-i)^{Tr p} τ(χ, y₀) / √N𝔣 · conj N(y₀^p) / |N(y₀^p)|`. -/
def heckeKernelRoot (χ : Grossencharacter K 𝔪)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K)) : ℂ :=
  (-I) ^ χ.harmonicDegree * χ.primitive.gaussSum y₀ *
    conj (χ.harmonicFactor (mixedEmbedding K y₀)) /
    ((√(Ideal.absNorm χ.conductor.finitePart : ℝ) *
      ‖χ.harmonicFactor (mixedEmbedding K y₀)‖ : ℝ) : ℂ)

/-! ### The radial scales -/

/-- The parameter `y₀` is nonzero: otherwise `J = 0`. -/
theorem ne_zero_of_eq_spanSingleton_inv_mul {y₀ : K} {B : FractionalIdeal (𝓞 K)⁰ K}
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ y₀⁻¹ * B) :
    y₀ ≠ 0 := by
  intro h0
  apply J.ne_zero
  rw [hJ, h0, inv_zero, map_zero, zero_mul]

open scoped Classical in
/-- **The two radial scales and the dual parameter multiply to `1`**:
`S_χ(𝔞) · S_{χ⁻¹}(J) · N(z) = 1`, with `S = covol² N𝔣`. So Hecke's kernel pair has level `1`. -/
theorem heckeScale_mul_heckeScale_mul_archNorm (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) {y₀ : K} (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ y₀⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    χ.heckeScale (FractionalIdeal.mk0 K 𝔞) * χ.inverse.heckeScale J *
      archNorm (heckeDualParam y₀) = 1 := by
  have hy₀ := ne_zero_of_eq_spanSingleton_inv_mul J hJ
  have h𝔣0 : χ.conductor.finitePart ≠ ⊥ := χ.conductor.finitePart_ne_bot
  have h𝔞0 : (𝔞 : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔞
  let 𝔣' : (Ideal (𝓞 K))⁰ := ⟨χ.conductor.finitePart, mem_nonZeroDivisors_of_ne_zero h𝔣0⟩
  let I₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K 𝔞 * FractionalIdeal.mk0 K 𝔣'
  have hI₀ : (I₀ : FractionalIdeal (𝓞 K)⁰ K) =
      ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    simp only [I₀, Units.val_mul, FractionalIdeal.coe_mk0, 𝔣', ← FractionalIdeal.coeIdeal_mul,
      mul_comm]
  let Jd : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0
    (FractionalIdeal.dual ℤ ℚ (I₀ : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ I₀.ne_zero)
  have hcovJd := covolume_idealLattice_dual (I := I₀) (J := Jd) rfl
  have hcovI₀ : ZLattice.covolume (idealLattice K I₀) =
      Ideal.absNorm χ.conductor.finitePart *
        ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K 𝔞)) :=
    covolume_idealLattice_mul_mk0 _ 𝔣'
  have hcovJ : ZLattice.covolume (idealLattice K J) =
      |(Algebra.norm ℚ y₀ : ℝ)|⁻¹ * ZLattice.covolume (idealLattice K Jd) := by
    have hJ' : (J : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ y₀⁻¹ * (Jd : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [hJ, Units.val_mk0, hI₀]
    rw [covolume_idealLattice, covolume_idealLattice, hJ', map_mul,
      FractionalIdeal.absNorm_span_singleton, Algebra.norm_inv]
    push_cast
    rw [abs_inv]
    ring
  have hN : (0 : ℝ) < Ideal.absNorm χ.conductor.finitePart :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr 𝔣'.2)
  have hny : (0 : ℝ) < |(Algebra.norm ℚ y₀ : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr ((Algebra.norm_ne_zero_iff).mpr hy₀))
  have hV := ZLattice.covolume_pos (idealLattice K (FractionalIdeal.mk0 K 𝔞))
  rw [Grossencharacter.heckeScale_def, Grossencharacter.heckeScale_def,
    Grossencharacter.toHeckeCharacter_inverse, HeckeCharacter.finiteConductor_inv,
    archNorm_heckeDualParam, hcovJ, hcovJd, hcovI₀, ← Grossencharacter.finitePart_conductor]
  have h16 : (16 : ℝ) ^ nrComplexPlaces K = ((4 : ℝ) ^ nrComplexPlaces K) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h16]
  field_simp

/-! ### Archimedean weights -/

/-- Radial scaling multiplies the archimedean weight by `t^{Tr p/(2n)}`. -/
theorem archWeight_surfaceScale (χ : Grossencharacter K 𝔪) {x : realSpace K}
    (hx : ∀ w, 0 ≤ x w) {t : ℝ} (ht : 0 ≤ t) :
    χ.archWeight (surfaceScale x t) =
      χ.archWeight x * t ^ ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) := by
  simp only [Grossencharacter.archWeight_def, surfaceScale_apply,
    Real.mul_rpow (hx _) (Real.rpow_nonneg ht _), Finset.prod_mul_distrib, ← Real.rpow_mul ht]
  congr 1
  have hexponent (w : InfinitePlace K) :
      (1 / (Module.finrank ℚ K : ℝ)) * ((χ.harmonicExponent w : ℝ) / 2) =
        (χ.harmonicExponent w : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) := by ring
  rw [← Real.rpow_sum_of_nonneg ht (fun _ _ ↦ by positivity),
    Grossencharacter.harmonicDegree_def, Nat.cast_sum,
    Finset.sum_congr rfl (fun w _ ↦ hexponent w), Finset.sum_div]

/-- The weight of the translation `c = z / N(z)^{1/n}`:
`w(c) = ∏_w mult_w^{P_w} · |N(y₀^p)| · N(z)^{-Tr p/(2n)}`. -/
theorem archWeight_surfacePart_heckeDualParam (χ : Grossencharacter K 𝔪) {y₀ : K}
    (hy₀ : y₀ ≠ 0) :
    χ.archWeight (surfacePart (heckeDualParam y₀)) =
      (∏ w : InfinitePlace K, (mult w : ℝ) ^ χ.harmonicExponent w) *
        ‖χ.harmonicFactor (mixedEmbedding K y₀)‖ *
        (archNorm (heckeDualParam y₀))⁻¹ ^
          ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) := by
  have hz := heckeDualParam_pos hy₀
  rw [surfacePart_def, archWeight_surfaceScale χ (fun w ↦ (hz w).le)
    (inv_nonneg.mpr (archNorm_pos hz).le)]
  congr 1
  rw [Grossencharacter.archWeight_def, Grossencharacter.norm_harmonicFactor,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [heckeDualParam_apply, normAtPlace_apply, ← mul_pow]
  have hm : 0 ≤ (mult w : ℝ) * w y₀ := by positivity
  rw [← Real.rpow_natCast ((mult w : ℝ) * w y₀) 2, ← Real.rpow_mul hm, ← Real.rpow_natCast]
  congr 1
  ring

/-- `∏_w (x_w t^{1/n})^{-P_w} = w(x)^{-2} t^{-Tr p/n}`. -/
theorem prod_inv_surfaceScale_pow (χ : Grossencharacter K 𝔪) {x : realSpace K}
    (hx : ∀ w, 0 < x w) {t : ℝ} (ht : 0 < t) :
    ∏ w : InfinitePlace K, (surfaceScale x t w)⁻¹ ^ χ.harmonicExponent w =
      (χ.archWeight x ^ 2)⁻¹ *
        t ^ (-((χ.harmonicDegree : ℝ) / (Module.finrank ℚ K : ℝ))) := by
  rw [χ.archWeight_sq (fun w ↦ (hx w).le)]
  simp only [surfaceScale_apply, mul_inv, mul_pow, Finset.prod_mul_distrib, inv_pow,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← Grossencharacter.harmonicDegree_def]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, Real.rpow_neg ht.le]
  congr 2
  ring

/-! ### Hecke's inversion on the norm-one surface -/

open scoped Classical in
/-- **Hecke's inversion at a point of the norm-one surface.** Write `c = z / N(z)^{1/n}` for the
surface part of the dual parameter `z = ((mult_w |y₀|_w)²)_w`. If `N(z) = t v`, the weighted theta
series of `χ` on `𝔞` at the parameter `x t^{1/n}` is the weighted theta series of `χ⁻¹` on `J` at
`(c x⁻¹) v^{1/n}`, times `t^{-k} / w(c)` and the constant of `heckeTheta_inv`. -/
theorem archWeight_mul_heckeTheta_surfaceScale_eq (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {x : realSpace K} (hx : x ∈ normOneSurface K) {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (htv : archNorm (heckeDualParam (y₀ : K)) = t * v) :
    (χ.archWeight x : ℂ) * χ.heckeTheta (FractionalIdeal.mk0 K 𝔞) (surfaceScale x t) =
      (2 : ℂ) ^ nrComplexPlaces K / ((Ideal.absNorm χ.conductor.finitePart *
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) * ((√|discr K| : ℝ) : ℂ)) *
      (-I) ^ χ.harmonicDegree *
      (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ χ.harmonicExponent w) *
      χ.primitive.gaussSum y₀ * conj (χ.harmonicFactor (mixedEmbedding K y₀)) *
      ((t ^ (-heckeKernelWeight χ) /
        χ.archWeight (surfacePart (heckeDualParam (y₀ : K))) : ℝ) : ℂ) *
      ((χ.inverse.archWeight (surfacePart (heckeDualParam (y₀ : K)) * x⁻¹) : ℂ) *
        χ.inverse.heckeTheta J
          (surfaceScale (surfacePart (heckeDualParam (y₀ : K)) * x⁻¹) v)) := by
  have hy₀0 := ne_zero_of_eq_spanSingleton_inv_mul J hJ
  have hxpos := (mem_normOneSurface.mp hx).1
  have hz := heckeDualParam_pos hy₀0
  have hZ := archNorm_pos hz
  set c := surfacePart (heckeDualParam (y₀ : K)) with hc
  have hcpos : ∀ w, 0 < c w := (mem_normOneSurface.mp (surfacePart_mem_normOneSurface hz)).1
  have hy : ∀ w, 0 < surfaceScale x t w := surfaceScale_pos hxpos ht
  have hn : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hstar : (fun w ↦ ((mult w : ℝ) * w (y₀ : K)) ^ 2 / surfaceScale x t w) =
      surfaceScale (c * x⁻¹) v := by
    funext w
    have h1 := Real.rpow_pos_of_pos ht (1 / (Module.finrank ℚ K : ℝ))
    have h2 := Real.rpow_pos_of_pos hv (1 / (Module.finrank ℚ K : ℝ))
    have h3 := hxpos w
    rw [surfaceScale_apply, surfaceScale_apply, Pi.mul_apply, Pi.inv_apply, hc,
      surfacePart_apply _ hZ.le, htv, Real.mul_rpow ht.le hv.le, heckeDualParam_apply]
    field_simp
  have hawc : χ.inverse.archWeight (c * x⁻¹) = χ.archWeight c * (χ.archWeight x)⁻¹ := by
    rw [Grossencharacter.archWeight_of_toHeckeCharacter_eq_inv
      (Grossencharacter.toHeckeCharacter_inverse χ), χ.archWeight_mul (fun w ↦ (hcpos w).le),
      χ.archWeight_inv]
  have hax := χ.archWeight_pos hxpos
  have hac := χ.archWeight_pos hcpos
  have hreal : χ.archWeight x * ((√t)⁻¹ * ((χ.archWeight x ^ 2)⁻¹ *
      t ^ (-((χ.harmonicDegree : ℝ) / (Module.finrank ℚ K : ℝ))))) =
      t ^ (-heckeKernelWeight χ) / χ.archWeight c * (χ.archWeight c * (χ.archWeight x)⁻¹) := by
    rw [heckeKernelWeight, neg_add, Real.rpow_add ht, Real.rpow_neg ht.le (1 / 2),
      ← Real.sqrt_eq_rpow]
    field_simp
  rw [heckeTheta_inv χ 𝔞 h𝔞 y₀ hy₀ J hJ hy, hstar,
    archNorm_surfaceScale_of_mem_normOneSurface hx ht.le, prod_inv_surfaceScale_pow χ hxpos ht,
    hawc]
  have hC : (χ.archWeight x : ℂ) * (((√t)⁻¹ : ℝ) * ((χ.archWeight x ^ 2)⁻¹ *
      t ^ (-((χ.harmonicDegree : ℝ) / (Module.finrank ℚ K : ℝ))) : ℝ)) =
      ((t ^ (-heckeKernelWeight χ) / χ.archWeight c : ℝ) : ℂ) *
        ((χ.archWeight c * (χ.archWeight x)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hreal
  linear_combination (2 : ℂ) ^ nrComplexPlaces K / ((Ideal.absNorm χ.conductor.finitePart *
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) * ((√|discr K| : ℝ) : ℂ)) *
      (-I) ^ χ.harmonicDegree *
      (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ χ.harmonicExponent w) *
      χ.primitive.gaussSum y₀ * conj (χ.harmonicFactor (mixedEmbedding K y₀)) *
      χ.inverse.heckeTheta J (surfaceScale (c * x⁻¹) v) * hC

/-! ### The constants -/

open scoped Classical in
/-- `√S_χ(𝔞)` times the constant of `heckeTheta_inv` is `1/√N𝔣`: the covolume of `σ(𝔞)` is
`N𝔞 2^{-r₂} √|d_K|`. -/
theorem sqrt_heckeScale_mul_thetaConst (χ : Grossencharacter K 𝔪) (𝔞 : (Ideal (𝓞 K))⁰) :
    √(χ.heckeScale (FractionalIdeal.mk0 K 𝔞)) *
      (2 ^ nrComplexPlaces K / ((Ideal.absNorm χ.conductor.finitePart *
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) * √|discr K|)) =
      (√(Ideal.absNorm χ.conductor.finitePart : ℝ))⁻¹ := by
  have h𝔣0 : χ.conductor.finitePart ≠ ⊥ := χ.conductor.finitePart_ne_bot
  have hN : (0 : ℝ) < Ideal.absNorm χ.conductor.finitePart :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero h𝔣0))
  have hNa : (0 : ℝ) < Ideal.absNorm (𝔞 : Ideal (𝓞 K)) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr 𝔞.2)
  have hd : 0 < √|(discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hsN := Real.sq_sqrt hN.le
  have hsN' := Real.sqrt_pos.mpr hN
  rw [Grossencharacter.heckeScale_def, covolume_idealLattice, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm, ← Grossencharacter.finitePart_conductor,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  push_cast
  field_simp
  rw [hsN]
  have h2 : ((1 : ℝ) / 2) ^ nrComplexPlaces K * 2 ^ nrComplexPlaces K = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (Ideal.absNorm χ.conductor.finitePart : ℝ) * h2

open scoped Classical in
/-- **The constant of the kernel inversion**: with `t = 1/(u S_χ(𝔞))`,
`S_χ(𝔞)^{-q} · C_𝔞 · ∏ mult_w^{P_w} · t^{-k} / w(c) = u^k S_{χ⁻¹}(J)^{-q} / (√N𝔣 |N(y₀^p)|)`,
`q = Tr p/(2n)`. It rests on `S_χ(𝔞) S_{χ⁻¹}(J) N(z) = 1` and `√S_χ(𝔞) C_𝔞 = 1/√N𝔣`. -/
theorem heckeKernel_const_eq (χ : Grossencharacter K 𝔪) (𝔞 : (Ideal (𝓞 K))⁰) {y₀ : K}
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ y₀⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {u : ℝ} (hu : 0 < u) :
    χ.heckeScale (FractionalIdeal.mk0 K 𝔞) ^
        (-(χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) *
      (2 ^ nrComplexPlaces K / ((Ideal.absNorm χ.conductor.finitePart *
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) * √|discr K|)) *
      (∏ w : InfinitePlace K, (mult w : ℝ) ^ χ.harmonicExponent w) *
      ((1 / u / χ.heckeScale (FractionalIdeal.mk0 K 𝔞)) ^ (-heckeKernelWeight χ) /
        χ.archWeight (surfacePart (heckeDualParam y₀))) =
      u ^ heckeKernelWeight χ *
        χ.inverse.heckeScale J ^ (-(χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) /
        (√(Ideal.absNorm χ.conductor.finitePart : ℝ) *
          ‖χ.harmonicFactor (mixedEmbedding K y₀)‖) := by
  have hy₀ := ne_zero_of_eq_spanSingleton_inv_mul J hJ
  have hS := heckeScale_mul_heckeScale_mul_archNorm χ 𝔞 J hJ
  have hz := heckeDualParam_pos hy₀
  have hZ := archNorm_pos hz
  set S₁ := χ.heckeScale (FractionalIdeal.mk0 K 𝔞)
  set S₂ := χ.inverse.heckeScale J
  set Z := archNorm (heckeDualParam y₀)
  set q : ℝ := (χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) with hq
  have h1 : 0 < S₁ := χ.heckeScale_pos _
  have h2 : 0 < S₂ := χ.inverse.heckeScale_pos _
  have hZinv : Z⁻¹ = S₁ * S₂ := (eq_inv_of_mul_eq_one_left hS).symm
  have hk : heckeKernelWeight χ = 1 / 2 + q + q := by
    rw [heckeKernelWeight, hq]
    field_simp
    ring
  have hneg : -(χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) = -q := by
    rw [hq, neg_div]
  have hh : 0 < ‖χ.harmonicFactor (mixedEmbedding K y₀)‖ := by
    rw [Grossencharacter.norm_harmonicFactor]
    exact Finset.prod_pos fun w _ ↦ pow_pos (by rw [normAtPlace_apply]; exact w.pos_iff.mpr hy₀) _
  have hM : 0 < ∏ w : InfinitePlace K, (mult w : ℝ) ^ χ.harmonicExponent w :=
    Finset.prod_pos fun w _ ↦ pow_pos (Nat.cast_pos.mpr w.mult_pos) _
  have hC := sqrt_heckeScale_mul_thetaConst χ 𝔞
  have hN : (0 : ℝ) < Ideal.absNorm χ.conductor.finitePart :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero χ.conductor.finitePart_ne_bot))
  have hsN := Real.sqrt_pos.mpr hN
  have ht : 1 / u / S₁ = (u * S₁)⁻¹ := by rw [mul_inv, one_div, div_eq_mul_inv]
  have e1 : (u * S₁)⁻¹ ^ (-heckeKernelWeight χ) =
      u ^ (1 / 2 + q + q) * (S₁ ^ (1 / 2 : ℝ) * S₁ ^ q * S₁ ^ q) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow hu.le h1.le, hk, Real.rpow_add h1, Real.rpow_add h1]
  rw [archWeight_surfacePart_heckeDualParam χ hy₀, ← hq, hZinv, hneg, ht, e1,
    Real.rpow_neg h1.le q, Real.rpow_neg h2.le q, Real.mul_rpow h1.le h2.le,
    ← Real.sqrt_eq_rpow, hk]
  set C := 2 ^ nrComplexPlaces K / ((Ideal.absNorm χ.conductor.finitePart *
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) * √|(discr K : ℝ)|)
  have ha := Real.rpow_pos_of_pos h1 q
  have hb := Real.rpow_pos_of_pos h2 q
  have hU := Real.rpow_pos_of_pos hu (1 / 2 + q + q)
  field_simp
  rw [mul_comm C, hC, inv_mul_cancel₀ hsN.ne']

/-! ### The inversion of Hecke's kernel -/

open scoped Classical in
/-- **The transformation law of Hecke's kernel for a ramified Größencharakter** (Hecke 1920;
Neukirch VII (8.3)–(8.4)). Let `𝔞` be an integral ideal prime to the finite conductor `𝔣` of `χ`,
`y₀ ∈ 𝔣^∨` with `y₀ 𝔣 𝔡 + 𝔣 = 𝓞 K`, and `J = y₀⁻¹ (𝔣𝔞)^∨`. For every unit fundamental domain
`D` and `u > 0`,
`Θ_χ(D, 𝔞, 1/u) = W(χ, y₀) u^k Θ_{χ⁻¹}(D, J, u)`, `k = 1/2 + Tr p/n`,
with the root number `W(χ, y₀) = (-i)^{Tr p} τ(χ, y₀)/√N𝔣 · conj N(y₀^p)/|N(y₀^p)|`
(`heckeKernelRoot`). The level is `1`: the radial scales `covol² N𝔣` of `𝔞` and `J` and the
dual parameter multiply to `1` (`heckeScale_mul_heckeScale_mul_archNorm`). The proof integrates
`heckeTheta_inv` over the norm-one surface, substitutes `x ↦ c x⁻¹` (which preserves `d*x`), and
uses that the kernel does not depend on the unit fundamental domain. -/
theorem heckeMellinKernel_inv (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {u : ℝ} (hu : 0 < u) :
    χ.heckeMellinKernel D (FractionalIdeal.mk0 K 𝔞) (1 / u) =
      (heckeKernelRoot χ y₀ * ((u ^ heckeKernelWeight χ : ℝ) : ℂ)) *
        χ.inverse.heckeMellinKernel D J u := by
  have hy₀0 := ne_zero_of_eq_spanSingleton_inv_mul J hJ
  have hz := heckeDualParam_pos hy₀0
  have hZ := archNorm_pos hz
  let c : normOneSurface K :=
    ⟨surfacePart (heckeDualParam (y₀ : K)), surfacePart_mem_normOneSurface hz⟩
  have hS := heckeScale_mul_heckeScale_mul_archNorm χ 𝔞 J hJ
  have hS₁ := χ.heckeScale_pos (FractionalIdeal.mk0 K 𝔞)
  have hS₂ := χ.inverse.heckeScale_pos J
  have ht : 0 < 1 / u / χ.heckeScale (FractionalIdeal.mk0 K 𝔞) := by positivity
  have hv : 0 < u / χ.inverse.heckeScale J := by positivity
  have htv : archNorm (heckeDualParam (y₀ : K)) =
      1 / u / χ.heckeScale (FractionalIdeal.mk0 K 𝔞) * (u / χ.inverse.heckeScale J) := by
    field_simp
    linear_combination hS
  have hD' := hD.inv.mul c.property
  rw [← χ.inverse.heckeMellinKernel_eq_of_isUnitFundamentalDomain J hD' hD hu,
    Grossencharacter.heckeMellinKernel_def, Grossencharacter.heckeMellinKernel_def]
  let T : normOneSurface K ≃ₜ normOneSurface K := (surfaceInv K).trans (surfaceMul c)
  have hT (x : normOneSurface K) :
      (T x : realSpace K) = (c : realSpace K) * (x : realSpace K)⁻¹ := by
    simp only [T, Homeomorph.trans_apply, surfaceMul_apply, surfaceInv_apply]
  let g : normOneSurface K → ℂ := fun x ↦ (χ.inverse.archWeight (x : realSpace K) : ℂ) *
    χ.inverse.heckeTheta J (surfaceScale (x : realSpace K) (u / χ.inverse.heckeScale J))
  have hpt (x : normOneSurface K) :
      (χ.archWeight (x : realSpace K) : ℂ) * χ.heckeTheta (FractionalIdeal.mk0 K 𝔞)
        (surfaceScale (x : realSpace K) (1 / u / χ.heckeScale (FractionalIdeal.mk0 K 𝔞))) =
      (2 : ℂ) ^ nrComplexPlaces K / ((Ideal.absNorm χ.conductor.finitePart *
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) * ((√|discr K| : ℝ) : ℂ)) *
      (-I) ^ χ.harmonicDegree *
      (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ χ.harmonicExponent w) *
      χ.primitive.gaussSum y₀ * conj (χ.harmonicFactor (mixedEmbedding K y₀)) *
      (((1 / u / χ.heckeScale (FractionalIdeal.mk0 K 𝔞)) ^ (-heckeKernelWeight χ) /
        χ.archWeight (surfacePart (heckeDualParam (y₀ : K))) : ℝ) : ℂ) * g (T x) := by
    rw [archWeight_mul_heckeTheta_surfaceScale_eq χ 𝔞 h𝔞 y₀ hy₀ J hJ x.property ht hv htv]
    simp only [g, hT]
    rfl
  have hpre : T ⁻¹' (Subtype.val ⁻¹' (((c : realSpace K) * ·) '' D⁻¹)) =
      Subtype.val ⁻¹' D := by
    ext x
    simp only [Set.mem_preimage, hT]
    rw [(Function.Injective.mem_set_image (f := ((c : realSpace K) * ·))
      fun a b hab ↦ funext fun w ↦ mul_left_cancel₀
        ((mem_normOneSurface.mp c.property).1 w).ne' (congrFun hab w)), Set.mem_inv, inv_inv]
  have hmp : MeasurePreserving T (surfaceHaar K) (surfaceHaar K) :=
    (measurePreserving_surfaceMul c).comp measurePreserving_surfaceInv
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, ← hpre,
    hmp.setIntegral_preimage_emb T.measurableEmbedding g]
  have hinv := Grossencharacter.toHeckeCharacter_inverse χ
  simp only [Grossencharacter.harmonicExponent_of_toHeckeCharacter_eq_inv hinv,
    Grossencharacter.harmonicDegree_of_toHeckeCharacter_eq_inv hinv]
  have hR := heckeKernel_const_eq χ 𝔞 J hJ hu
  have hRc : ((χ.heckeScale (FractionalIdeal.mk0 K 𝔞) ^
        (-(χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ))) : ℝ) : ℂ) *
      ((2 : ℂ) ^ nrComplexPlaces K / ((Ideal.absNorm χ.conductor.finitePart *
        Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℕ) * ((√|discr K| : ℝ) : ℂ))) *
      (∏ w : InfinitePlace K, ((mult w : ℕ) : ℂ) ^ χ.harmonicExponent w) *
      (((1 / u / χ.heckeScale (FractionalIdeal.mk0 K 𝔞)) ^ (-heckeKernelWeight χ) /
        χ.archWeight (surfacePart (heckeDualParam (y₀ : K))) : ℝ) : ℂ) =
      ((u ^ heckeKernelWeight χ : ℝ) : ℂ) *
        ((χ.inverse.heckeScale J ^ (-(χ.harmonicDegree : ℝ) /
          (2 * (Module.finrank ℚ K : ℝ))) : ℝ) : ℂ) /
        ((√(Ideal.absNorm χ.conductor.finitePart : ℝ) *
          ‖χ.harmonicFactor (mixedEmbedding K y₀)‖ : ℝ) : ℂ) := by
    exact_mod_cast hR
  rw [heckeKernelRoot]
  linear_combination ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
      (((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
        (χ.harmonicExponent w : ℝ)) / 2) : ℝ) : ℂ) * (-I) ^ χ.harmonicDegree *
      χ.primitive.gaussSum y₀ * conj (χ.harmonicFactor (mixedEmbedding K y₀)) *
      ∫ x in Subtype.val ⁻¹' (((c : realSpace K) * ·) '' D⁻¹), g x ∂surfaceHaar K) * hRc

/-! ### The root number has absolute value one -/

/-- `|N(y₀^p)| ≠ 0` for `y₀ ≠ 0`. -/
theorem norm_harmonicFactor_pos (χ : Grossencharacter K 𝔪) {y₀ : K} (hy₀ : y₀ ≠ 0) :
    0 < ‖χ.harmonicFactor (mixedEmbedding K y₀)‖ := by
  rw [Grossencharacter.norm_harmonicFactor]
  exact Finset.prod_pos fun w _ ↦ pow_pos (by rw [normAtPlace_apply]; exact w.pos_iff.mpr hy₀) _

/-- **`|W(χ, y₀)| = 1`.** Under the hypothesis `y₀ 𝔣 𝔡 + 𝔣 = 𝓞 K` the Gauss sum is primitive,
`|τ(χ, y₀)| = √N𝔣` (TauCeti's `norm_gaussSum`), and `conj N(y₀^p) / |N(y₀^p)|` has absolute
value one. -/
theorem norm_heckeKernelRoot (χ : Grossencharacter K 𝔪)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (hy₀0 : (y₀ : K) ≠ 0) :
    ‖heckeKernelRoot χ y₀‖ = 1 := by
  have hτ := χ.primitive.norm_gaussSum (by
    rw [Grossencharacter.toHeckeCharacter_primitive, Grossencharacter.finitePart_conductor]) hy₀
  have hh := norm_harmonicFactor_pos χ hy₀0
  have hN : (0 : ℝ) < Ideal.absNorm χ.conductor.finitePart :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero χ.conductor.finitePart_ne_bot))
  have hsN := Real.sqrt_pos.mpr hN
  rw [heckeKernelRoot, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul,
    Complex.norm_conj, hτ, Complex.norm_of_nonneg (by positivity)]
  field_simp

theorem heckeKernelRoot_ne_zero (χ : Grossencharacter K 𝔪)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (hy₀0 : (y₀ : K) ≠ 0) : heckeKernelRoot χ y₀ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_heckeKernelRoot χ y₀ hy₀ hy₀0]; exact one_ne_zero)

/-! ### Hecke's kernel pair -/

/-- The theta constant of the inverse character is `ε(χ)`. -/
theorem heckeEpsilon_inverse (χ : Grossencharacter K 𝔪) :
    χ.inverse.heckeEpsilon = χ.heckeEpsilon :=
  Grossencharacter.heckeEpsilon_of_toHeckeCharacter_eq_inv
    (Grossencharacter.toHeckeCharacter_inverse χ)

/-- **Hecke's kernel pair of a ramified Größencharakter**: the kernel `Θ_χ(D, 𝔞, ·)` of `χ` on an
integral ideal `𝔞` prime to `𝔣` and the kernel `Θ_{χ⁻¹}(D, J, ·)` of the inverse character on
`J = y₀⁻¹ (𝔣𝔞)^∨`, as a functional-equation pair of level `1`, weight `k = 1/2 + Tr p/n`, root
number `W(χ, y₀)` and constant terms `ε(χ) a₀` (`a₀ = mellinConstant K`). The law is
`heckeMellinKernel_inv`; integrability and decay are TauCeti's kernel lemmas. -/
def heckeKernelFEPair (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) : FEPairWithLevel ℂ where
  f := (Ioi 0).indicator (χ.heckeMellinKernel D (FractionalIdeal.mk0 K 𝔞))
  g := (Ioi 0).indicator (χ.inverse.heckeMellinKernel D J)
  k := heckeKernelWeight χ
  ε := heckeKernelRoot χ y₀
  f₀ := χ.heckeEpsilon * mellinConstant K
  g₀ := χ.inverse.heckeEpsilon * mellinConstant K
  N := 1
  hN := one_pos
  hf_int := ((χ.continuousOn_heckeMellinKernel _ hD.measurableSet hD.isBounded).congr
    fun _ ht ↦ indicator_of_mem ht _).locallyIntegrableOn measurableSet_Ioi
  hg_int := ((χ.inverse.continuousOn_heckeMellinKernel J hD.measurableSet hD.isBounded).congr
    fun _ ht ↦ indicator_of_mem ht _).locallyIntegrableOn measurableSet_Ioi
  hf_nonpos _ ht := indicator_of_notMem (notMem_Ioi.mpr ht) _
  hg_nonpos _ ht := indicator_of_notMem (notMem_Ioi.mpr ht) _
  hk := heckeKernelWeight_pos χ
  hε := heckeKernelRoot_ne_zero χ y₀ hy₀ (ne_zero_of_eq_spanSingleton_inv_mul J hJ)
  h_feq t ht := by
    rw [one_mul, indicator_of_mem (mem_Ioi.mpr (one_div_pos.mpr ht)), indicator_of_mem ht,
      heckeMellinKernel_inv χ 𝔞 h𝔞 y₀ hy₀ J hJ hD ht, smul_eq_mul]
  hf_top r := (χ.isBigO_heckeMellinKernel_sub_rpow (FractionalIdeal.mk0 K 𝔞) hD r).congr'
    ((eventually_gt_atTop 0).mono fun _ ht ↦ by simp only [indicator_of_mem (mem_Ioi.mpr ht)])
    EventuallyEq.rfl
  hg_top r := (χ.inverse.isBigO_heckeMellinKernel_sub_rpow J hD r).congr'
    ((eventually_gt_atTop 0).mono fun _ ht ↦ by simp only [indicator_of_mem (mem_Ioi.mpr ht)])
    EventuallyEq.rfl

section Projections

variable (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)

@[simp]
theorem heckeKernelFEPair_f : (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).f =
    (Ioi 0).indicator (χ.heckeMellinKernel D (FractionalIdeal.mk0 K 𝔞)) := rfl

@[simp]
theorem heckeKernelFEPair_g : (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).g =
    (Ioi 0).indicator (χ.inverse.heckeMellinKernel D J) := rfl

@[simp]
theorem heckeKernelFEPair_k : (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).k =
    heckeKernelWeight χ := rfl

@[simp]
theorem heckeKernelFEPair_ε : (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).ε =
    heckeKernelRoot χ y₀ := rfl

@[simp]
theorem heckeKernelFEPair_f₀ : (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).f₀ =
    χ.heckeEpsilon * mellinConstant K := rfl

@[simp]
theorem heckeKernelFEPair_g₀ : (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).g₀ =
    χ.inverse.heckeEpsilon * mellinConstant K := rfl

@[simp]
theorem heckeKernelFEPair_N : (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).N = 1 := rfl

/-- When `ε(χ) = 0`, both constant terms vanish. -/
theorem heckeKernelFEPair_f₀_eq_zero (hε : χ.heckeEpsilon = 0) :
    (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).f₀ = 0 := by
  simp [hε]

theorem heckeKernelFEPair_g₀_eq_zero (hε : χ.heckeEpsilon = 0) :
    (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).g₀ = 0 := by
  simp [heckeEpsilon_inverse, hε]

end Projections

/-! ### `Λ` as a Mellin transform -/

/-- For a pair of weight `k = 1/2 + 2q`, `q = Tr p/(2n)`, whose constant terms vanish unless
`Tr p = 0`, the completed function at `s/2 + q` is the Mellin transform of `f - f₀` on
`Re s > 1`. (For `Tr p = 0` this is the half-plane `Re(s/2) > k = 1/2`; otherwise the Mellin
integral converges everywhere.) -/
theorem hasMellin_Λ_half_add (P : FEPairWithLevel ℂ) (χ : Grossencharacter K 𝔪)
    (hk : P.k = heckeKernelWeight χ) (h0 : χ.harmonicDegree = 0 ∨ (P.f₀ = 0 ∧ P.g₀ = 0))
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (P.f · - P.f₀)
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (P.Λ (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))) := by
  rcases h0 with h | ⟨hf, hg⟩
  · apply P.hasMellin
    rw [hk, heckeKernelWeight, h]
    simp only [CharP.cast_eq_zero, zero_div, add_zero, ofReal_zero, div_ofNat_re]
    linarith
  · simpa [hf] using P.hasMellin_of_constants_eq_zero hf hg
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))

/-- The constant terms of Hecke's pair vanish unless `Tr p = 0`. -/
theorem heckeKernelFEPair_harmonicDegree_eq_zero_or (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) :
    χ.harmonicDegree = 0 ∨ ((heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).f₀ = 0 ∧
      (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).g₀ = 0) := by
  by_cases h : χ.harmonicDegree = 0
  · exact .inl h
  · have hε := χ.heckeEpsilon_eq_zero_of_harmonicDegree_ne_zero h
    exact .inr ⟨heckeKernelFEPair_f₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε,
      heckeKernelFEPair_g₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε⟩

/-- An integral ideal comaximal with the conductor lies in the group of fractional ideals prime to
the unitary modulus of stage H3. -/
theorem mk0_mem_idealsPrimeTo_unitaryModulus (χ : Grossencharacter K 𝔪) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤) :
    FractionalIdeal.mk0 K 𝔞 ∈ idealsPrimeTo (HeckeCone.unitaryModulus χ) := by
  have h𝔟 : (𝔞 : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo (HeckeCone.unitaryModulus χ) := by
    refine Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr
      ⟨nonZeroDivisors.coe_ne_zero 𝔞, ?_⟩)
    simpa [HeckeCharacter.finiteConductor_unitaryPart] using h𝔞
  let B := NumberFieldArithmetic.integralIdealsAwayHom K
    (HeckeCone.unitaryModulus χ).support ⟨_, h𝔟⟩
  have hB : (B : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = FractionalIdeal.mk0 K 𝔞 :=
    Units.ext (by rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0])
  rw [← hB]
  exact B.2

/-- **The dual ideal is prime to the conductor.** By `hy₀`, `B = y₀ 𝔣 𝔡` is integral and
comaximal with `𝔣`, and `J⁻¹ = B 𝔞`. -/
theorem mem_idealsPrimeTo_unitaryModulus_inverse (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    J ∈ idealsPrimeTo (HeckeCone.unitaryModulus χ.inverse) := by
  have hy₀0 : (y₀ : K) ≠ 0 := ne_zero_of_eq_spanSingleton_inv_mul J hJ
  have hcond : χ.inverse.conductor.finitePart = χ.conductor.finitePart := by
    rw [Grossencharacter.finitePart_conductor, Grossencharacter.finitePart_conductor,
      Grossencharacter.toHeckeCharacter_inverse, HeckeCharacter.finiteConductor_inv]
  have hB1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [← hy₀]
    exact le_add_right le_rfl
  obtain ⟨b, hb⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hB1
  have hprod : (J : FractionalIdeal (𝓞 K)⁰ K) * ((b : FractionalIdeal (𝓞 K)⁰ K) *
      ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) = 1 := by
    have hX : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    have hs : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) ≠ 0 := by
      rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    have hF : (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr χ.conductor.finitePart_ne_bot
    have hA : ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.coe_ne_zero 𝔞)
    rw [hJ, hb, FractionalIdeal.dual_eq_mul_inv ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
      coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), FractionalIdeal.coeIdeal_mul, map_inv₀]
    field_simp
  have hb0 : b ∈ (Ideal (𝓞 K))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    rintro rfl
    rw [Submodule.zero_eq_bot, FractionalIdeal.coeIdeal_bot, zero_mul, mul_zero] at hprod
    exact zero_ne_one hprod
  have hb𝔣 : b ⊔ χ.inverse.conductor.finitePart = ⊤ := by
    rw [hcond, ← FractionalIdeal.coeIdeal_inj (K := K), FractionalIdeal.coeIdeal_sup, hb,
      FractionalIdeal.coeIdeal_top, hy₀]
  have hJeq : J = (FractionalIdeal.mk0 K ⟨b, hb0⟩ * FractionalIdeal.mk0 K 𝔞)⁻¹ :=
    eq_inv_of_mul_eq_one_left (Units.ext (by
      rw [Units.val_mul, Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
        Units.val_one, hprod]))
  rw [hJeq]
  exact inv_mem (mul_mem (mk0_mem_idealsPrimeTo_unitaryModulus χ.inverse ⟨b, hb0⟩ hb𝔣)
    (mk0_mem_idealsPrimeTo_unitaryModulus χ.inverse 𝔞 (hcond ▸ h𝔞)))

open scoped Classical in
/-- **`Λ` of Hecke's pair is the completed partial `L`-series** on `Re s > 1` (with stage H3):
`Λ(s/2 + q) = (|d_K| N𝔣)^{s/2} ∏ Γ-factors · χ_u(𝔞) · Σ_{𝔟 ∈ [𝔞]⁻¹} χ_u(𝔟) N𝔟^{-s}`,
`q = Tr p/(2n)`, where `mellinConst χ s` is the gamma factor of `HeckeCone.mellinConst_eq`. -/
theorem heckeKernelFEPair_Λ_eq_LSeries (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).Λ
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) =
      HeckeCone.mellinConst χ s *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter
          ⟨_, mk0_mem_idealsPrimeTo_unitaryModulus χ 𝔞 h𝔞⟩ : ℂ) *
        LSeries (normCoeff K (HeckeCone.classWeight χ.toHeckeCharacter.unitaryIdealWeight
          (ClassGroup.mk K (FractionalIdeal.mk0 K 𝔞))⁻¹)) s := by
  have h3 := heckeCone_hasMellin_LSeries χ hD (FractionalIdeal.mk0 K 𝔞)
    (mk0_mem_idealsPrimeTo_unitaryModulus χ 𝔞 h𝔞) hs
  have hP := hasMellin_Λ_half_add (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD) χ rfl
    (heckeKernelFEPair_harmonicDegree_eq_zero_or χ 𝔞 h𝔞 y₀ hy₀ J hJ hD) hs
  have hP' : HasMellin (fun u ↦ χ.heckeMellinKernel D (FractionalIdeal.mk0 K 𝔞) u -
      χ.heckeEpsilon * mellinConstant K) _ _ :=
    (hasMellin_congr fun t (ht : t ∈ Ioi 0) ↦ by
      simp only [heckeKernelFEPair_f, heckeKernelFEPair_f₀, indicator_of_mem ht]).mp hP
  exact hP'.2.symm.trans h3.2

/-- The kernel restricted to `(0, ∞)` decays like `exp(-c u^{1/n})` after its constant is
removed (TauCeti's `exists_isBigO_heckeMellinKernel_sub_exp`). -/
theorem exists_isBigO_indicator_heckeMellinKernel_sub_exp (χ : Grossencharacter K 𝔪)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) :
    ∃ c > 0, (fun u ↦ (Ioi 0).indicator (χ.heckeMellinKernel D I) u -
        χ.heckeEpsilon * mellinConstant K) =O[atTop]
      (fun u ↦ Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
  obtain ⟨c, hc, h⟩ := χ.exists_isBigO_heckeMellinKernel_sub_exp I hD
  refine ⟨c, hc, h.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [indicator_of_mem (mem_Ioi.mpr hu)]

section KernelFE

variable (χ : Grossencharacter K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤)
    (y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K))
    (hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * 𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)

open scoped Classical in
/-- **The dual side**: `Λ` of the swapped pair is the completed partial `L`-series of `χ⁻¹` on
the class of `J` (with stage H3 for `χ⁻¹`), on `Re s > 1`. -/
theorem heckeKernelFEPair_symm_Λ_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).symm.Λ
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) =
      HeckeCone.mellinConst χ.inverse s *
        (χ.inverse.toHeckeCharacter.unitaryPart.idealCharacter
          ⟨J, mem_idealsPrimeTo_unitaryModulus_inverse χ 𝔞 h𝔞 y₀ hy₀ J hJ⟩ : ℂ) *
        LSeries (normCoeff K (HeckeCone.classWeight
          χ.inverse.toHeckeCharacter.unitaryIdealWeight (ClassGroup.mk K J)⁻¹)) s := by
  have hdeg := Grossencharacter.harmonicDegree_of_toHeckeCharacter_eq_inv
    (Grossencharacter.toHeckeCharacter_inverse χ)
  have h3 := heckeCone_hasMellin_LSeries χ.inverse hD J
    (mem_idealsPrimeTo_unitaryModulus_inverse χ 𝔞 h𝔞 y₀ hy₀ J hJ) hs
  rw [hdeg] at h3
  have hP := hasMellin_Λ_half_add (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).symm χ
    (FEPairWithLevel.symm_k _)
    ((heckeKernelFEPair_harmonicDegree_eq_zero_or χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).imp_right
      fun h ↦ ⟨(FEPairWithLevel.symm_f₀ _).trans h.2, (FEPairWithLevel.symm_g₀ _).trans h.1⟩) hs
  have hP' : HasMellin (fun u ↦ χ.inverse.heckeMellinKernel D J u -
      χ.inverse.heckeEpsilon * mellinConstant K) _ _ :=
    (hasMellin_congr fun t (ht : t ∈ Ioi 0) ↦ by
      simp only [FEPairWithLevel.symm_f, FEPairWithLevel.symm_f₀, heckeKernelFEPair_g,
        heckeKernelFEPair_g₀, indicator_of_mem ht]).mp hP
  exact hP'.2.symm.trans h3.2

/-- **The functional equation of Hecke's pair** in the `s/2 + q` normalization
(`q = Tr p/(2n)`, `k = 1/2 + 2q`, level `N = 1`): `s ↔ 1 - s` exchanges `χ` on the class of
`𝔞` with `χ⁻¹` on the class of `J`, with root number `W(χ)`. Away from the two possible poles
`s = -2q` and `s = 1 + 2q` (only present when `ε(χ) ≠ 0`). -/
theorem heckeKernelFEPair_Λ_half_add_eq {s : ℂ}
    (h0 : s ≠ -(((χ.harmonicDegree : ℝ) / (Module.finrank ℚ K : ℝ) : ℝ) : ℂ))
    (h1 : s ≠ 1 + (((χ.harmonicDegree : ℝ) / (Module.finrank ℚ K : ℝ) : ℝ) : ℂ)) :
    (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).Λ
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) =
      heckeKernelRoot χ y₀ * (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).symm.Λ
        ((1 - s) / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) := by
  rw [FEPairWithLevel.Λ_eq]
  · simp only [heckeKernelFEPair_k, heckeKernelFEPair_N, heckeKernelFEPair_ε, ofReal_one,
      one_cpow, mul_one, smul_eq_mul]
    congr 2
    rw [heckeKernelWeight]
    push_cast
    ring
  · intro h
    apply h0
    push_cast at h ⊢
    linear_combination 2 * h
  · intro h
    apply h1
    rw [heckeKernelFEPair_k, heckeKernelWeight] at h
    push_cast at h ⊢
    linear_combination 2 * h

/-- The pole-cleared completion satisfies the functional equation at every point. -/
theorem heckeKernelFEPair_entireΛ_eq (s : ℂ) :
    (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).entireΛ s =
      heckeKernelRoot χ y₀ * (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).symm.entireΛ
        (heckeKernelWeight χ - s) := by
  rw [FEPairWithLevel.entireΛ_eq]
  simp only [heckeKernelFEPair_k, heckeKernelFEPair_N, heckeKernelFEPair_ε, ofReal_one,
    one_cpow, mul_one, smul_eq_mul]

/-! ### Constant terms, entireness and growth -/

/-- **When the constant terms vanish** (TauCeti's characterisation of `ε(χ)`): exactly when `χ`
is ramified at a finite place or has nonzero harmonic degree. -/
theorem heckeKernelFEPair_constants_eq_zero_iff :
    ((heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).f₀ = 0 ∧
        (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).g₀ = 0) ↔
      χ.conductor.finitePart ≠ ⊤ ∨ χ.harmonicDegree ≠ 0 := by
  rw [Grossencharacter.finitePart_conductor, ← χ.heckeEpsilon_eq_zero_iff]
  simp [heckeEpsilon_inverse, mellinConstant_ne_zero]

/-- A character ramified at some finite place has `ε(χ) = 0`. -/
theorem heckeEpsilon_eq_zero_of_finitePart_ne_top (χ : Grossencharacter K 𝔪)
    (h : χ.conductor.finitePart ≠ ⊤) : χ.heckeEpsilon = 0 :=
  χ.heckeEpsilon_eq_zero_of_finiteConductor_ne_top
    (by rwa [Grossencharacter.finitePart_conductor] at h)

/-- **`Λ` is entire exactly when `ε(χ) = 0`**, i.e. when `χ` is ramified at a finite place or
has nonzero harmonic degree. -/
theorem differentiable_heckeKernelFEPair_Λ_iff :
    Differentiable ℂ (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).Λ ↔
      χ.conductor.finitePart ≠ ⊤ ∨ χ.harmonicDegree ≠ 0 :=
  (FEPairWithLevel.differentiable_Λ_iff _).trans
    (heckeKernelFEPair_constants_eq_zero_iff χ 𝔞 h𝔞 y₀ hy₀ J hJ hD)

theorem differentiable_heckeKernelFEPair_Λ (hε : χ.heckeEpsilon = 0) :
    Differentiable ℂ (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).Λ :=
  (FEPairWithLevel.differentiable_Λ_iff _).mpr
    ⟨heckeKernelFEPair_f₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε,
      heckeKernelFEPair_g₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε⟩

theorem differentiable_heckeKernelFEPair_symm_Λ (hε : χ.heckeEpsilon = 0) :
    Differentiable ℂ (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).symm.Λ :=
  (FEPairWithLevel.differentiable_Λ_iff _).mpr
    ⟨(FEPairWithLevel.symm_f₀ _).trans (heckeKernelFEPair_g₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε),
      (FEPairWithLevel.symm_g₀ _).trans (heckeKernelFEPair_f₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε)⟩

/-- **Growth**: when `ε(χ) = 0`, `Λ` is entire of order at most one. -/
theorem orderLE_heckeKernelFEPair_Λ (hε : χ.heckeEpsilon = 0) :
    OrderLE (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).Λ 1 := by
  obtain ⟨c₁, hc₁, h₁⟩ :=
    exists_isBigO_indicator_heckeMellinKernel_sub_exp χ (FractionalIdeal.mk0 K 𝔞) hD
  obtain ⟨c₂, hc₂, h₂⟩ := exists_isBigO_indicator_heckeMellinKernel_sub_exp χ.inverse J hD
  have hα : 0 < (Module.finrank ℚ K : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  refine FEPairWithLevel.orderLE_Λ_of_constants_eq_zero _
    (heckeKernelFEPair_f₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε)
    (heckeKernelFEPair_g₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε) hc₁ hα hc₂ hα ?_ ?_
  · simpa [hε] using h₁
  · simpa [heckeEpsilon_inverse, hε] using h₂

/-- **Growth in the `s/2 + q` normalization**: when `ε(χ) = 0`, `s ↦ Λ(s/2 + q)` is entire of
order at most one. -/
theorem orderLE_heckeKernelFEPair_Λ_half_add (hε : χ.heckeEpsilon = 0) :
    OrderLE (fun s ↦ (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).Λ
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))) 1 := by
  obtain ⟨c₁, hc₁, h₁⟩ :=
    exists_isBigO_indicator_heckeMellinKernel_sub_exp χ (FractionalIdeal.mk0 K 𝔞) hD
  obtain ⟨c₂, hc₂, h₂⟩ := exists_isBigO_indicator_heckeMellinKernel_sub_exp χ.inverse J hD
  have hα : 0 < (Module.finrank ℚ K : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  have hb := FEPairWithLevel.exists_norm_Λ_le_exp_mul_log_of_constants_eq_zero
    (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD)
    (heckeKernelFEPair_f₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε)
    (heckeKernelFEPair_g₀_eq_zero χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε) hc₁ hα hc₂ hα
    (by simpa [hε] using h₁) (by simpa [heckeEpsilon_inverse, hε] using h₂)
  obtain ⟨C, -, hC⟩ := exists_norm_comp_mul_add_le_exp_mul_log hb (1 / 2)
    (((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ)
  refine orderLE_one_of_norm_le_exp_mul_log (C := C) fun s ↦ ?_
  have := hC s
  rwa [one_div, ← div_eq_inv_mul] at this

/-- When `ε(χ) = 0` the functional equation holds at every point. -/
theorem heckeKernelFEPair_Λ_half_add_eq_of_heckeEpsilon_eq_zero (hε : χ.heckeEpsilon = 0)
    (s : ℂ) :
    (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).Λ
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) =
      heckeKernelRoot χ y₀ * (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).symm.Λ
        ((1 - s) / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) := by
  have hF := differentiable_heckeKernelFEPair_Λ χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε
  have hG := differentiable_heckeKernelFEPair_symm_Λ χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hε
  have hFG : (fun s : ℂ ↦ (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).Λ
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))) =
      fun s ↦ heckeKernelRoot χ y₀ * (heckeKernelFEPair χ 𝔞 h𝔞 y₀ hy₀ J hJ hD).symm.Λ
        ((1 - s) / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) := by
    refine Continuous.ext_on ((dense_compl_singleton
      (-(((χ.harmonicDegree : ℝ) / (Module.finrank ℚ K : ℝ) : ℝ) : ℂ))).sdiff_singleton
      (1 + (((χ.harmonicDegree : ℝ) / (Module.finrank ℚ K : ℝ) : ℝ) : ℂ))) ?_ ?_ ?_
    · exact hF.continuous.comp (by fun_prop)
    · exact continuous_const.mul (hG.continuous.comp (by fun_prop))
    · intro z hz
      simp only [Set.mem_sdiff, mem_compl_iff, mem_singleton_iff] at hz
      exact heckeKernelFEPair_Λ_half_add_eq χ 𝔞 h𝔞 y₀ hy₀ J hJ hD hz.1 hz.2
  exact congrFun hFG s

end KernelFE

/-- For a ray class character `η`, a real place in the infinite part of the conductor forces
harmonic degree `≥ 1`, hence `ε = 0` (by TauCeti's
`harmonicExponent_ofRayClassCharacter_eq_one_iff`). -/
theorem heckeEpsilon_ofRayClassCharacter_eq_zero (η : RayClassCharacter 𝔪)
    {w : InfinitePlace K} (hw : w.IsReal)
    (hmem : ⟨w, hw⟩ ∈ ((HeckeCharacter.ofRayClassCharacter 𝔪 η).conductor
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)).infinitePart) :
    (Grossencharacter.ofRayClassCharacter η).heckeEpsilon = 0 := by
  refine Grossencharacter.heckeEpsilon_eq_zero_of_harmonicDegree_ne_zero _ fun h ↦ ?_
  rw [Grossencharacter.harmonicDegree_def, Finset.sum_eq_zero_iff] at h
  have h1 := h w (Finset.mem_univ _)
  rw [(Grossencharacter.harmonicExponent_ofRayClassCharacter_eq_one_iff η hw).mpr hmem] at h1
  exact one_ne_zero h1

end TauTrack.S75
