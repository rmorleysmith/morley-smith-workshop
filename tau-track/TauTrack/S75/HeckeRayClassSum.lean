module

public import TauTrack.S75.HeckeUnfolding
public import TauTrack.S75.RayExplicit
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Harmonic
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
public import TauCeti.Analysis.MellinTransform.Basic
import Mathlib.Tactic

/-!
# The class sum of Hecke kernels for a ray class character (S75, stage H4a)

Stage H3 (`S75/HeckeUnfolding.lean`) computed, for a Grössencharacter `χ` presented modulo `𝔪`
with conductor `𝔣`, unitary part `χ_u` and harmonic exponents `P_w`, and for one fractional ideal
`J` prime to `𝔣`, the Mellin transform of the centred Hecke kernel:

  `M[Θ_χ(D, J, ·) - ε(χ) C_K](s/2 + Tr p/(2n)) = mellinConst χ s · χ_u(J) · L_{[J]⁻¹}(s)`

on `Re s > 1`, where `L_{[J]⁻¹}` is the Dirichlet series of `χ_u` restricted to the integral ideals
of the class `[J]⁻¹`. This file sums over the classes.

1. **Representatives prime to a modulus.** Every ideal class contains an invertible fractional
   ideal prime to any modulus `m` (`exists_mem_idealsPrimeTo_mk_eq`). It is read off TauCeti's
   ray-class exact sequence: the forgetful map from the ray class group of `m` onto the class
   group is surjective (`rayClassToClassGroup_surjective`), and a ray class is a class of ideals
   prime to `m`. We fix a choice `classRepPrimeTo m`.
2. **The class sum.** For representatives `J_c` of the classes `c`, all prime to `𝔣`, the kernel

     `Θ_χ^Σ(u) = Σ_c χ_u(J_c)⁻¹ (Θ_χ(D, J_c, u) - ε(χ) C_K)` (`heckeClassSumKernel`)

   has Mellin transform `mellinConst χ s · L(s, χ_u)` on `Re s > 1`
   (`heckeClassSumKernel_hasMellin`): the values `χ_u(J_c)` cancel, `c ↦ c⁻¹` permutes the
   classes, and the class restrictions of the weight add up to the whole weight
   (`LSeries_normCoeff_eq_sum_classWeight`).
3. **The bridge to a primitive ray class character.** Let `ψ` be primitive of conductor
   `𝔣 · ∞_S` and `χ = ofRayClassCharacter ψ` its presentation (infinity type `0`). Then
   - `χ_u = ψ` as ideal weights, by primitivity (`unitaryIdealWeight_rayGrossencharacter`), and
     the finite conductor of `χ` is `𝔣` (`finiteConductor_rayGrossencharacter`);
   - `P_w = 1` at the real places of `S` and `0` elsewhere (`harmonicExponent_rayGrossencharacter`),
     so the harmonic degree is `#S`;
   - hence `mellinConst χ s = (|d_K| N𝔣) ^ (s/2) Γ_ℝ(s) ^ (r₁ - #S) Γ_ℝ(s + 1) ^ #S Γ_ℂ(s) ^ r₂`,
     the gamma factor `rayGammaFactor` of `S75/RayExplicit.lean`
     (`mellinConst_rayGrossencharacter`);
   - and the class-summed kernel has Mellin transform `rayGammaFactor … s · L(s, ψ)` on `Re s > 1`
     (`heckeClassSumKernel_hasMellin_rayGammaFactor`), with `L(s, ψ)` the Dirichlet series of
     `ψ.character.toUnitaryIdealWeight`, the one in `IsRayCompletion.eqOn_LSeries`.

Here `S` is the Finset `ψ.conductor.infinitePart` of real places, and `#S` its card. The
`ε`-term is carried along: `ε(χ) = 1` exactly when `ψ` has conductor one
(`heckeEpsilon_rayGrossencharacter`).

## Main results

* `exists_mem_idealsPrimeTo_mk_eq`, `classRepPrimeTo`: representatives prime to a modulus.
* `LSeries_normCoeff_eq_sum_classWeight`: the `L`-series as the sum of its class restrictions.
* `heckeClassSumKernel`, `heckeClassSumKernel_hasMellin`: the class-summed kernel and its Mellin
  transform.
* `rayGrossencharacter ψ`: the presentation `Grossencharacter.ofRayClassCharacter ψ.character`.
* `unitaryIdealWeight_rayGrossencharacter`, `finiteConductor_rayGrossencharacter`,
  `harmonicExponent_rayGrossencharacter`, `harmonicDegree_rayGrossencharacter`: the data of a
  primitive ray class character as a Grössencharacter.
* `mellinConst_rayGrossencharacter`: the Mellin constant is the ray gamma factor;
  `rayConductor_pos`: its conductor `|d_K| N𝔣` is positive.
* `heckeClassSumKernel_hasMellin_rayGammaFactor`: the class-summed kernel of a primitive ray
  class character has Mellin transform `rayGammaFactor … s · L(s, ψ)`.

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der
  Primzahlen*, Math. Z. 1 (1918), 357–376; Math. Z. 6 (1920), 11–51.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6 and §8.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone TauCeti TauCeti.LFunctions
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

open HeckeCone

/-! ### Representatives prime to a modulus -/

section Representatives

/-- **Every ideal class has a representative prime to a modulus.** The ray class group of `m`
maps onto the class group (`rayClassToClassGroup_surjective`), and every ray class is the class
of an invertible fractional ideal prime to `m` (`rayClassMk_surjective`). -/
theorem exists_mem_idealsPrimeTo_mk_eq (m : Modulus K) (c : ClassGroup (𝓞 K)) :
    ∃ J ∈ idealsPrimeTo m, ClassGroup.mk K J = c := by
  obtain ⟨r, hr⟩ := rayClassToClassGroup_surjective m c
  obtain ⟨I, rfl⟩ := rayClassMk_surjective m r
  exact ⟨I, I.2, by rw [← hr, rayClassToClassGroup_rayClassMk]⟩

/-- A chosen representative of the class `c`, prime to the modulus `m`. -/
def classRepPrimeTo (m : Modulus K) (c : ClassGroup (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (exists_mem_idealsPrimeTo_mk_eq m c).choose

theorem classRepPrimeTo_mem (m : Modulus K) (c : ClassGroup (𝓞 K)) :
    classRepPrimeTo m c ∈ idealsPrimeTo m :=
  (exists_mem_idealsPrimeTo_mk_eq m c).choose_spec.1

@[simp]
theorem mk_classRepPrimeTo (m : Modulus K) (c : ClassGroup (𝓞 K)) :
    ClassGroup.mk K (classRepPrimeTo m c) = c :=
  (exists_mem_idealsPrimeTo_mk_eq m c).choose_spec.2

/-- **A system of representatives prime to a modulus**, in the form used by the class sum. -/
theorem exists_classReps_primeTo (m : Modulus K) :
    ∃ J : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ∀ c, J c ∈ idealsPrimeTo m ∧ ClassGroup.mk K (J c) = c :=
  ⟨classRepPrimeTo m, fun c ↦ ⟨classRepPrimeTo_mem m c, mk_classRepPrimeTo m c⟩⟩

end Representatives

/-! ### The class sum -/

section ClassSum

open scoped Classical in
/-- Each ideal term of a unitary weight is the sum of the ideal terms of its class restrictions. -/
theorem idealTerm_eq_sum_classWeight (W : UnitaryIdealWeight K) (s : ℂ) (𝔟 : (Ideal (𝓞 K))⁰) :
    idealTerm K W.toIdealArithmeticFunction s 𝔟 =
      ∑ c : ClassGroup (𝓞 K), idealTerm K (classWeight W c) s 𝔟 := by
  rw [← sum_classWeight W]
  simp only [idealTerm_def, Finset.sum_apply, Finset.sum_div]

open scoped Classical in
/-- **The `L`-series of a unitary weight is the sum of its class restrictions** on `Re s > 1`. -/
theorem LSeries_normCoeff_eq_sum_classWeight (W : UnitaryIdealWeight K) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (normCoeff K W.toIdealArithmeticFunction) s =
      ∑ c : ClassGroup (𝓞 K), LSeries (normCoeff K (classWeight W c)) s := by
  have hsum (c : ClassGroup (𝓞 K)) : Summable (idealTerm K (classWeight W c) s) :=
    summable_idealTerm_of_bounded_of_one_lt_re (norm_classWeight_le W c) hs
  have hW : Summable (idealTerm K W.toIdealArithmeticFunction s) :=
    summable_idealTerm_of_bounded_of_one_lt_re
      (fun 𝔟 ↦ by
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact UnitaryIdealWeight.norm_le_one W _) hs
  rw [LSeries_normCoeff K hW]
  simp_rw [LSeries_normCoeff K (hsum _), idealTerm_eq_sum_classWeight W s]
  exact Summable.tsum_finsetSum fun c _ ↦ hsum c

/-- **The class-summed centred Hecke kernel**
`Θ_χ^Σ(u) = Σ_c χ_u(J_c)⁻¹ (Θ_χ(D, J_c, u) - ε(χ) C_K)`, for representatives `J_c` prime to the
conductor of `χ`. -/
def heckeClassSumKernel (χ : Grossencharacter K 𝔪) (D : Set (realSpace K))
    (J : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : ∀ c, J c ∈ idealsPrimeTo (unitaryModulus χ)) (u : ℝ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K), (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J c, hJ c⟩ : ℂ)⁻¹ *
    (χ.heckeMellinKernel D (J c) u - χ.heckeEpsilon * mellinConstant K)

theorem heckeClassSumKernel_def (χ : Grossencharacter K 𝔪) (D : Set (realSpace K))
    (J : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : ∀ c, J c ∈ idealsPrimeTo (unitaryModulus χ)) (u : ℝ) :
    heckeClassSumKernel χ D J hJ u =
      ∑ c : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J c, hJ c⟩ : ℂ)⁻¹ *
          (χ.heckeMellinKernel D (J c) u - χ.heckeEpsilon * mellinConstant K) :=
  rfl

/-- **The Mellin transform of the class-summed kernel.** For a unit fundamental domain `D`,
representatives `J_c` of the classes `c` prime to the conductor of `χ`, and `Re s > 1`,
`∫_0^∞ Θ_χ^Σ(u) u ^ (s/2 + Tr p/(2n)) du/u = mellinConst χ s · L(s, χ_u)`, with `L(s, χ_u)` the
Dirichlet series of the unitary ideal weight of `χ`. -/
theorem heckeClassSumKernel_hasMellin (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (J : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : ∀ c, J c ∈ idealsPrimeTo (unitaryModulus χ))
    (hJc : ∀ c, ClassGroup.mk K (J c) = c) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (heckeClassSumKernel χ D J hJ)
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (mellinConst χ s * LSeries
        (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction) s) := by
  classical
  set W := χ.toHeckeCharacter.unitaryIdealWeight
  set x : ClassGroup (𝓞 K) → ℂ :=
    fun c ↦ (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J c, hJ c⟩ : ℂ)
  have hterm : ∀ c ∈ (Finset.univ : Finset (ClassGroup (𝓞 K))),
      HasMellin (fun u ↦ (x c)⁻¹ *
          (χ.heckeMellinKernel D (J c) u - χ.heckeEpsilon * mellinConstant K))
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
        ((x c)⁻¹ * (mellinConst χ s * x c *
          LSeries (normCoeff K (classWeight W (ClassGroup.mk K (J c))⁻¹)) s)) := by
    intro c _
    have h := heckeCone_hasMellin_LSeries χ hD (J c) (hJ c) hs
    have h' := hasMellin_const_smul h.1 (x c)⁻¹
    rw [h.2] at h'
    simpa only [smul_eq_mul] using h'
  have hsum := HasMellin.finsetSum hterm
  have hfun : (fun u ↦ ∑ c ∈ (Finset.univ : Finset (ClassGroup (𝓞 K))), (x c)⁻¹ *
      (χ.heckeMellinKernel D (J c) u - χ.heckeEpsilon * mellinConstant K)) =
      heckeClassSumKernel χ D J hJ := rfl
  rw [hfun] at hsum
  convert hsum using 1
  have hx0 (c : ClassGroup (𝓞 K)) : x c ≠ 0 := Units.ne_zero _
  have hval (c : ClassGroup (𝓞 K)) : (x c)⁻¹ * (mellinConst χ s * x c *
      LSeries (normCoeff K (classWeight W (ClassGroup.mk K (J c))⁻¹)) s) =
      mellinConst χ s * LSeries (normCoeff K (classWeight W c⁻¹)) s := by
    rw [hJc c, mul_comm (mellinConst χ s) (x c), mul_assoc (x c), inv_mul_cancel_left₀ (hx0 c)]
  simp_rw [hval, ← Finset.mul_sum]
  rw [LSeries_normCoeff_eq_sum_classWeight W hs]
  congr 1
  exact (Equiv.sum_comp (Equiv.inv (ClassGroup (𝓞 K)))
    fun c ↦ LSeries (normCoeff K (classWeight W c)) s).symm

end ClassSum

/-! ### A primitive ray class character as a Grössencharacter -/

section RayClass

/-- The presentation of a primitive ray class character `ψ` as a Grössencharacter modulo its
conductor, with infinity type `0` (TauCeti's `Grossencharacter.ofRayClassCharacter`). -/
abbrev rayGrossencharacter (ψ : PrimitiveRayClassCharacter K) : Grossencharacter K ψ.conductor :=
  Grossencharacter.ofRayClassCharacter ψ.character

/-- The Hecke character of the presentation has conductor `ψ.conductor`. -/
theorem conductor_ofRayClassCharacter_character (ψ : PrimitiveRayClassCharacter K) :
    (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character).conductor
        (HeckeCharacter.isFiniteOrder_ofRayClassCharacter ψ.character) = ψ.conductor := by
  rw [HeckeCharacter.conductor_ofRayClassCharacter, ψ.conductor_character]

/-- **The unitary ideal weight of the presentation is `ψ`**, by primitivity. -/
@[simp]
theorem unitaryIdealWeight_rayGrossencharacter (ψ : PrimitiveRayClassCharacter K) :
    (rayGrossencharacter ψ).toHeckeCharacter.unitaryIdealWeight =
      ψ.character.toUnitaryIdealWeight := by
  rw [Grossencharacter.toHeckeCharacter_ofRayClassCharacter,
    HeckeCharacter.unitaryIdealWeight_ofRayClassCharacter_of_isPrimitive ψ.isPrimitive]

/-- **The finite conductor of the presentation is the finite part `𝔣` of `ψ.conductor`.** -/
@[simp]
theorem finiteConductor_rayGrossencharacter (ψ : PrimitiveRayClassCharacter K) :
    (rayGrossencharacter ψ).toHeckeCharacter.finiteConductor = ψ.conductor.finitePart := by
  rw [Grossencharacter.toHeckeCharacter_ofRayClassCharacter, ← HeckeCharacter.finitePart_conductor
    (HeckeCharacter.isFiniteOrder_ofRayClassCharacter ψ.character),
    conductor_ofRayClassCharacter_character]

/-- The unitary modulus of the presentation has the support of `ψ.conductor`. -/
theorem support_unitaryModulus_rayGrossencharacter (ψ : PrimitiveRayClassCharacter K) :
    (unitaryModulus (rayGrossencharacter ψ)).support = ψ.conductor.support := by
  ext v
  simp only [Modulus.mem_support_iff, HeckeCharacter.finiteConductor_unitaryPart,
    finiteConductor_rayGrossencharacter]

/-- Being prime to the unitary modulus of the presentation is being prime to `ψ.conductor`. -/
theorem idealsPrimeTo_unitaryModulus_rayGrossencharacter (ψ : PrimitiveRayClassCharacter K) :
    idealsPrimeTo (unitaryModulus (rayGrossencharacter ψ)) = idealsPrimeTo ψ.conductor := by
  simp only [idealsPrimeTo, support_unitaryModulus_rayGrossencharacter]

theorem mem_idealsPrimeTo_unitaryModulus_rayGrossencharacter (ψ : PrimitiveRayClassCharacter K)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    J ∈ idealsPrimeTo (unitaryModulus (rayGrossencharacter ψ)) ↔ J ∈ idealsPrimeTo ψ.conductor := by
  rw [idealsPrimeTo_unitaryModulus_rayGrossencharacter]

/-- The analytic conductor `|d_K| N𝔣` of `ψ` is positive (`IsRayCompletion.conductor_pos`). -/
theorem rayConductor_pos (ψ : PrimitiveRayClassCharacter K) :
    0 < |(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ) :=
  mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))

open scoped Classical in
/-- **The harmonic exponent at a real place** is `1` on the infinite part `S` of the conductor
and `0` off it. -/
theorem harmonicExponent_rayGrossencharacter (ψ : PrimitiveRayClassCharacter K)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (rayGrossencharacter ψ).harmonicExponent w.val =
      if w ∈ ψ.conductor.infinitePart then 1 else 0 := by
  have h := Grossencharacter.harmonicExponent_ofRayClassCharacter_eq_one_iff ψ.character w.2
  rw [HeckeCharacter.conductor_ofRayClassCharacter, ψ.conductor_character] at h
  have hle :=
    (Grossencharacter.ofRayClassCharacter ψ.character).harmonicExponent_le_one_of_isReal w.2
  show (Grossencharacter.ofRayClassCharacter ψ.character).harmonicExponent w.val = _
  split_ifs with hS
  · exact h.mpr hS
  · have h1 := mt h.mp hS
    omega

/-- The harmonic exponent at a complex place is `0`. -/
theorem harmonicExponent_rayGrossencharacter_of_isComplex (ψ : PrimitiveRayClassCharacter K)
    {w : InfinitePlace K} (hw : w.IsComplex) :
    (rayGrossencharacter ψ).harmonicExponent w = 0 :=
  Grossencharacter.harmonicExponent_ofRayClassCharacter_of_isComplex ψ.character hw

/-- **The harmonic degree is the number `#S` of real places in the conductor.** -/
theorem harmonicDegree_rayGrossencharacter (ψ : PrimitiveRayClassCharacter K) :
    (rayGrossencharacter ψ).harmonicDegree = ψ.conductor.infinitePart.card := by
  classical
  rw [Grossencharacter.harmonicDegree_def, sum_eq_sum_add_sum]
  have hcx : ∑ w : {w : InfinitePlace K // w.IsComplex},
      (rayGrossencharacter ψ).harmonicExponent w.val = 0 :=
    Finset.sum_eq_zero fun w _ ↦ harmonicExponent_rayGrossencharacter_of_isComplex ψ w.2
  rw [hcx, add_zero]
  simp_rw [harmonicExponent_rayGrossencharacter ψ]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]

open scoped Classical in
/-- **The `ε`-term**: `ε(χ) = 1` exactly when `ψ` has conductor one. -/
theorem heckeEpsilon_rayGrossencharacter (ψ : PrimitiveRayClassCharacter K) :
    (rayGrossencharacter ψ).heckeEpsilon = if ψ.conductor = Modulus.one K then 1 else 0 := by
  rw [Grossencharacter.heckeEpsilon_def, finiteConductor_rayGrossencharacter,
    harmonicDegree_rayGrossencharacter]
  refine if_congr ?_ rfl rfl
  rw [Finset.card_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact Modulus.ext (h1.trans Modulus.one_finitePart.symm)
      (h2.trans Modulus.one_infinitePart.symm)
  · rintro h
    rw [h, Modulus.one_finitePart, Modulus.one_infinitePart]
    exact ⟨rfl, rfl⟩

/-- **The Mellin constant of a primitive ray class character is the ray gamma factor**:
`mellinConst χ s = (|d_K| N𝔣) ^ (s/2) Γ_ℝ(s) ^ (r₁ - #S) Γ_ℝ(s + 1) ^ #S Γ_ℂ(s) ^ r₂`. -/
theorem mellinConst_rayGrossencharacter (ψ : PrimitiveRayClassCharacter K) (s : ℂ) :
    mellinConst (rayGrossencharacter ψ) s =
      rayGammaFactor (nrRealPlaces K - ψ.conductor.infinitePart.card)
        ψ.conductor.infinitePart.card (nrComplexPlaces K)
        (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) s := by
  classical
  set S := ψ.conductor.infinitePart
  have hreal : ∏ w : {w : InfinitePlace K // w.IsReal},
      Gammaℝ (s + ((rayGrossencharacter ψ).harmonicExponent w.val : ℂ)) =
        Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card := by
    have h1 : ∀ w ∈ S, Gammaℝ (s + ((rayGrossencharacter ψ).harmonicExponent w.val : ℂ)) =
        Gammaℝ (s + 1) := by
      intro w hw
      have hw' : w ∈ ψ.conductor.infinitePart := hw
      simp only [harmonicExponent_rayGrossencharacter, hw', ite_true, Nat.cast_one]
    have h0 : ∀ w ∈ Sᶜ, Gammaℝ (s + ((rayGrossencharacter ψ).harmonicExponent w.val : ℂ)) =
        Gammaℝ s := by
      intro w hw
      have hw' : w ∉ ψ.conductor.infinitePart := Finset.mem_compl.mp hw
      simp only [harmonicExponent_rayGrossencharacter, hw', ite_false, Nat.cast_zero, add_zero]
    rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl h1, Finset.prod_congr rfl h0,
      Finset.prod_const, Finset.prod_const, Finset.card_compl]
    ring
  have hcx : ∏ w : {w : InfinitePlace K // w.IsComplex},
      Gammaℂ (s + ((rayGrossencharacter ψ).harmonicExponent w.val : ℂ) / 2) =
        Gammaℂ s ^ nrComplexPlaces K := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ Gammaℂ s) fun w _ ↦ by
        rw [harmonicExponent_rayGrossencharacter_of_isComplex ψ w.2, Nat.cast_zero, zero_div,
          add_zero],
      Finset.prod_const, Finset.card_univ]
  have hQ : (((|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ) : ℝ)) : ℂ) ^ (s / 2) =
      ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
        ((Ideal.absNorm ψ.conductor.finitePart : ℕ) : ℂ) ^ (s / 2) := by
    rw [ofReal_mul, ofReal_mul_cpow (abs_nonneg _), ← Int.cast_abs,
      ofReal_intCast, ofReal_natCast]
  rw [mellinConst_eq, finiteConductor_rayGrossencharacter, hreal, hcx, rayGammaFactor, hQ]
  ring

/-- **The class-summed kernel of a primitive ray class character.** Let `ψ` be primitive of
conductor `𝔣 · ∞_S`, `D` a unit fundamental domain, and `J_c` representatives of the classes `c`
prime to `𝔣`. On `Re s > 1` the class-summed centred kernel of `χ = ofRayClassCharacter ψ` has
Mellin transform at `s/2 + #S/(2n)` equal to

  `(|d_K| N𝔣) ^ (s/2) Γ_ℝ(s) ^ (r₁ - #S) Γ_ℝ(s + 1) ^ #S Γ_ℂ(s) ^ r₂ · L(s, ψ)`,

with `L(s, ψ)` the Dirichlet series of `ψ.character.toUnitaryIdealWeight`. -/
theorem heckeClassSumKernel_hasMellin_rayGammaFactor (ψ : PrimitiveRayClassCharacter K)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : ∀ c, J c ∈ idealsPrimeTo ψ.conductor) (hJc : ∀ c, ClassGroup.mk K (J c) = c)
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin
      (heckeClassSumKernel (rayGrossencharacter ψ) D J fun c ↦
        (mem_idealsPrimeTo_unitaryModulus_rayGrossencharacter ψ).mpr (hJ c))
      (s / 2 + ((ψ.conductor.infinitePart.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (rayGammaFactor (nrRealPlaces K - ψ.conductor.infinitePart.card)
          ψ.conductor.infinitePart.card (nrComplexPlaces K)
          (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) s *
        LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s) := by
  have h := heckeClassSumKernel_hasMellin (rayGrossencharacter ψ) hD J
    (fun c ↦ (mem_idealsPrimeTo_unitaryModulus_rayGrossencharacter ψ).mpr (hJ c)) hJc hs
  rwa [mellinConst_rayGrossencharacter, unitaryIdealWeight_rayGrossencharacter,
    harmonicDegree_rayGrossencharacter] at h

/-- The chosen representatives `classRepPrimeTo ψ.conductor` satisfy the hypotheses of
`heckeClassSumKernel_hasMellin_rayGammaFactor`. -/
theorem heckeClassSumKernel_hasMellin_rayGammaFactor_classRep (ψ : PrimitiveRayClassCharacter K)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    HasMellin
      (heckeClassSumKernel (rayGrossencharacter ψ) D (classRepPrimeTo ψ.conductor) fun c ↦
        (mem_idealsPrimeTo_unitaryModulus_rayGrossencharacter ψ).mpr
          (classRepPrimeTo_mem ψ.conductor c))
      (s / 2 + ((ψ.conductor.infinitePart.card : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (rayGammaFactor (nrRealPlaces K - ψ.conductor.infinitePart.card)
          ψ.conductor.infinitePart.card (nrComplexPlaces K)
          (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) s *
        LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s) :=
  heckeClassSumKernel_hasMellin_rayGammaFactor ψ hD _ (classRepPrimeTo_mem ψ.conductor)
    (mk_classRepPrimeTo ψ.conductor) hs

end RayClass

end TauTrack.S75
