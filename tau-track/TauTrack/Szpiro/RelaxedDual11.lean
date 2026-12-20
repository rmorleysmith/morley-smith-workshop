module

public import TauTrack.Szpiro.SelmerDual11
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import all Mathlib.Geometry.Manifold.StructureGroupoid
import all Mathlib.RingTheory.DedekindDomain.SelmerGroup
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Tactic.ITauto
import all Mathlib.Tactic.Inclusion.Core.ToSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.WorkedExamples
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Unramified
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.NumberTheory.DedekindDomain.Kummer.SelmerGroup
import all TauCeti.NumberTheory.NumberField.Global.Places.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison
import all TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
import all TauTrack.BSDLadder.ShaTwoCremona
import all TauTrack.S54.Gauss32
import all TauTrack.S56.Sha27ThreeRelaxed
import all TauTrack.Szpiro.KummerDual11
import all TauTrack.Szpiro.SelmerDual11
import Mathlib.Analysis.Convex.Between
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.Basic
import Mathlib.Control.ULiftable
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.VectorMeasure.Relations
import Mathlib.Probability.Independence.Kernel.Indep
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Topology.Homotopy.HomotopyGroup
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.GroupTheory.AlmostConjugate
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Radical
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauTrack.Szpiro.KummerDual11
import all TauTrack.S56.Sha27ThreeMuEquiv

/-!
# The `φ̂`-Selmer group of 11a1 relaxed at `{5, 11}` has 25 classes

**Theorem.** Let `φ̂ : E₁ → E₃` be the dual of Vélu's 5-isogeny `11a3 → 11a1`, and let
`Sel_φ̂^S` be its Selmer group with the local conditions at `S = {5, 11}` dropped (TauCeti's
`SelmerStructure.relaxedAt`). Then `#Sel_φ̂^S = 25` (`natCard_relaxedSelmerDual`): under
`ε_* : H¹(ℚ, E₁[φ̂]) ≅ H¹(ℚ, μ₅) ≅ ℚˣ/ℚˣ⁵` it is the group `ℚ(S, 5) = ⟨5, 11⟩ ≅ (ℤ/5)²`.

## The argument

* **At most 25.** The argument for `Sel_φ̂` (`SelmerDual11`) used only the conditions at the
  primes outside `S`, so a relaxed class `c` has `ε_* c = κ(5^i 11^j)` with `i, j < 5`
  (`exists_h1WeilDual_eq_kummerMap_of_localOutside`).
* **The 25 classes are there.** Let `x_{ij} = ε_*⁻¹ κ(5^i 11^j)`.
  - At a prime `v ∉ S`, `κ(5^i 11^j)` is unramified (`5^i 11^j` is a `v`-adic unit), hence so is
    `x_{ij}`; both curves have good reduction at `v` and `5 ∉ v`, so the local condition is the
    unramified subgroup (TauCeti `localKummerCondition_eq_unramifiedKerCohomology`, Silverman X.4).
  - At the real place, `5^i 11^j > 0` has a real fifth root, so `x_{ij}` restricts to `0`.
* **They are distinct.** If `x_{ij} = x_{i'j'}`, then `5^{i+5−i'} 11^{j+5−j'}` is a fifth power in
  `ℚ`, so by the 11-adic lemma `5 ∣ i + 5 − i'` and `5 ∣ j + 5 − j'`.

## Classical links

* `ℚ(S, 5)` is the `5`-Selmer group of the field `ℚ` with respect to `S` in the sense of
  Schaefer–Stoll; its order `5^{#S}` comes from `𝓞_{ℚ,S}ˣ ≅ ±1 × ℤ^{#S}` and `h(ℚ) = 1`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.Szpiro.SelmerDual

open TauTrack.S52 TauTrack.BSDLadder.Velu11 TauTrack.Szpiro.Places TauTrack.Szpiro.LocalCondition
open TauTrack.Szpiro.Reduction TauTrack.Szpiro.KernelPoint TauCeti.Isogeny Rat.HeightOneSpectrum
open TauCeti.WorkedExamples (curve11a2 curve11a3)

attribute [-instance] DivisionRing.toRatAlgebra

/-! ## The classes `5^i 11^j` -/

theorem prod_five_eleven (z : (({5, 11} : Finset ℕ) : Type) → ℤ) :
    ∏ p : (({5, 11} : Finset ℕ) : Type), ((p : ℕ) : ℚ) ^ z p =
      (5 : ℚ) ^ z ⟨5, by simp⟩ * (11 : ℚ) ^ z ⟨11, by simp⟩ := by
  rw [Fintype.prod_eq_mul ⟨5, by simp⟩ ⟨11, by simp⟩ (fun h ↦ by simp at h)]
  · rfl
  · rintro ⟨x, hx⟩ ⟨h1, h2⟩
    exfalso
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl

/-- **`[5^i 11^j] ∈ ℚ({5, 11}, 5)`**: `5^i 11^j` is a `{5, 11}`-unit. -/
theorem mk_mem_selmerGroup (i j : ℕ) :
    (QuotientGroup.mk (fiveUnit ^ i * elevenUnit ^ j) : ℚˣ ⧸ (powMonoidHom 5 : ℚˣ →* ℚˣ).range) ∈
      selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := S511) (n := 5) := by
  have hu : fiveUnit ^ i * elevenUnit ^ j ∈ Set.unit S511 ℚ := by
    rw [S511_eq]
    refine (TauCeti.mem_sUnits_rat_iff_eq_sign_mul_prod (S := ({5, 11} : Finset ℕ))
      (by norm_num)).2 ⟨1, fun p ↦ if (p : ℕ) = 5 then (i : ℤ) else j, ?_⟩
    rw [prod_five_eleven]
    simp
  exact (selmerGroup.fromSUnit ℚ S511 5 ⟨_, hu⟩).property

/-- **`ε⁻¹ : μ₅ → E₁(ℚˢ)[φ̂]`**, `G_ℚ`-equivariant. -/
noncomputable def weilDualInv :
    KummerCoeff ℚ phi11.degree →+[AbsoluteGaloisGroup ℚ] (Hom.ofIsogeny phi11.dual).KerCoeff :=
  { (AddEquiv.ofBijective weilDual.toAddMonoidHom weilDual_bijective).symm.toAddMonoidHom with
    map_smul' := AddEquiv.symm_map_smul_of_map_smul _ fun σ Q ↦ weilDual.map_smul σ Q }

theorem h1WeilDual_symm_apply (y : H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ phi11.degree)) :
    h1WeilDual.symm y = explicitCoeff1 _ _ weilDualInv continuous_of_discreteTopology y :=
  by rfl

/-- **`x_{ij} = ε_*⁻¹ κ(5^i 11^j)`.** -/
noncomputable def classOf (k : Fin 5 × Fin 5) :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11.dual).KerCoeff :=
  h1WeilDual.symm (kummerMap ℚ phi11.degree isUnit_degree_phi11
    (fiveUnit ^ (k.1 : ℕ) * elevenUnit ^ (k.2 : ℕ))).toAdd

/-! ## Distinctness -/

/-- **The 25 classes are distinct**: `5^{i+5−i'} 11^{j+5−j'}` is not a fifth power unless
`i = i'` and `j = j'`. -/
theorem classOf_injective : Function.Injective classOf := by
  rintro ⟨a, c⟩ ⟨a', c'⟩ h
  have h1 : kummerMap ℚ phi11.degree isUnit_degree_phi11 (fiveUnit ^ (a : ℕ) *
      elevenUnit ^ (c : ℕ)) = kummerMap ℚ phi11.degree isUnit_degree_phi11
      (fiveUnit ^ (a' : ℕ) * elevenUnit ^ (c' : ℕ)) := by
    have := h1WeilDual.symm.injective h
    exact this
  have h2 : kummerMap ℚ phi11.degree isUnit_degree_phi11 ((fiveUnit ^ (a : ℕ) *
      elevenUnit ^ (c : ℕ)) * (fiveUnit ^ (a' : ℕ) * elevenUnit ^ (c' : ℕ))⁻¹) = 1 := by
    rw [map_mul, map_inv, h1, mul_inv_cancel]
  obtain ⟨b, hb⟩ := (kummerMap_eq_one_iff _ _).1 h2
  rw [degree_phi11] at hb
  have hq : (b : ℚ) ^ 5 * (5 ^ (a' : ℕ) * 11 ^ (c' : ℕ)) = 5 ^ (a : ℕ) * 11 ^ (c : ℕ) := by
    have := congrArg Units.val hb
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, coe_fiveUnit,
      coe_elevenUnit] at this
    rw [this]
    field_simp
  have e1 : (5 : ℚ) ^ ((a : ℕ) + 5 - a') * 5 ^ (a' : ℕ) = 5 ^ (a : ℕ) * 5 ^ 5 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e2 : (11 : ℚ) ^ ((c : ℕ) + 5 - c') * 11 ^ (c' : ℕ) = 11 ^ (c : ℕ) * 11 ^ 5 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hq' : ((b : ℚ) * 55) ^ 5 = 5 ^ ((a : ℕ) + 5 - a') * 11 ^ ((c : ℕ) + 5 - c') := by
    have hne : (5 : ℚ) ^ (a' : ℕ) * 11 ^ (c' : ℕ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    calc ((b : ℚ) * 55) ^ 5 * (5 ^ (a' : ℕ) * 11 ^ (c' : ℕ))
        = (b : ℚ) ^ 5 * (5 ^ (a' : ℕ) * 11 ^ (c' : ℕ)) * (5 ^ 5 * 11 ^ 5) := by ring
      _ = 5 ^ (a : ℕ) * 5 ^ 5 * (11 ^ (c : ℕ) * 11 ^ 5) := by rw [hq]; ring
      _ = 5 ^ ((a : ℕ) + 5 - a') * 11 ^ ((c : ℕ) + 5 - c') *
            (5 ^ (a' : ℕ) * 11 ^ (c' : ℕ)) := by rw [← e1, ← e2]; ring
  have hd := five_dvd_of_rat_pow_five_eq hq'
  have ha := a.isLt
  have ha' := a'.isLt
  have hc := c.isLt
  have hc' := c'.isLt
  have haa : (a : ℕ) = a' := by omega
  have hcc : (c : ℕ) = c' := by omega
  rw [Fin.ext haa, Fin.ext hcc]

/-! ## The local conditions -/

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`Sel_φ̂^{5,11}`**: the `φ̂`-Selmer group of 11a1 relaxed at the places 5 and 11. -/
noncomputable abbrev relaxedSelmerDual :
    AddSubgroup (H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11.dual).KerCoeff) :=
  ((phi11.dual.selmerStructure τ).relaxedAt (Sum.inl '' S511)).selmerGroup

/-- A relaxed class satisfies the local conditions at every prime `v ∉ {5, 11}`. -/
theorem localOutside_of_mem_relaxedSelmerDual
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11.dual).KerCoeff}
    (hc : c ∈ relaxedSelmerDual τ) : LocalOutside τ c := by
  intro v hv
  rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff] at hc
  have h := hc (.inl v) (by
    rintro ⟨w, hw, hwv⟩
    exact hv (Sum.inl_injective hwv ▸ hw))
  rwa [Isogeny.selmerStructure_localization, Isogeny.selmerStructure_localCondition] at h

/-- Every relaxed class is one of the `x_{ij}`. -/
theorem exists_classOf_eq_of_mem_relaxedSelmerDual
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11.dual).KerCoeff}
    (hc : c ∈ relaxedSelmerDual τ) : ∃ k, classOf k = c := by
  obtain ⟨k, hk⟩ := exists_h1WeilDual_eq_kummerMap_of_localOutside τ
    (localOutside_of_mem_relaxedSelmerDual τ hc)
  exact ⟨k, by rw [classOf, ← hk, AddEquiv.symm_apply_apply]⟩

theorem subset_range_classOf :
    ((relaxedSelmerDual τ : AddSubgroup _) : Set (H1 (AbsoluteGaloisGroup ℚ)
      (Hom.ofIsogeny phi11.dual).KerCoeff)) ⊆ Set.range classOf := fun _ hc ↦
  exists_classOf_eq_of_mem_relaxedSelmerDual τ hc

instance finite_relaxedSelmerDual : Finite (relaxedSelmerDual τ) :=
  ((Set.finite_range classOf).subset (subset_range_classOf τ)).to_subtype

/-- **`#Sel_φ̂^{5,11} ≤ 25`.** -/
theorem natCard_relaxedSelmerDual_le : Nat.card (relaxedSelmerDual τ) ≤ 25 :=
  calc Nat.card (relaxedSelmerDual τ)
      = Nat.card ((relaxedSelmerDual τ : AddSubgroup _) : Set _) := rfl
    _ ≤ Nat.card (Set.range classOf) := Nat.card_mono (Set.finite_range _) (subset_range_classOf τ)
    _ ≤ Nat.card (Fin 5 × Fin 5) := Finite.card_range_le _
    _ = 25 := by simp

/-- `κ(5^i 11^j)` is unramified at every prime `v ∉ {5, 11}`. -/
theorem kummerMap_mem_unramifiedOutside (i j : ℕ) :
    (kummerMap ℚ phi11.degree isUnit_degree_phi11 (fiveUnit ^ i * elevenUnit ^ j)).toAdd ∈
      unramifiedOutsideKummerCohomology (R := 𝓞 ℚ) (fun v ↦ τ (.inl v)) S511 phi11.degree := by
  rw [kummerMap_mem_unramifiedOutsideKummerCohomology_iff]
  · rw [degree_phi11]
    exact mk_mem_selmerGroup i j
  · intro v hv
    rw [degree_phi11]
    exact five_notMem_of_notMem_S511 hv

/-- `(ε⁻¹)_* κ(5^i 11^j)` restricts to an unramified class at every prime `v ∉ {5, 11}`. -/
theorem kerRes_explicitCoeff1_mem_unramified (i j : ℕ) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ S511) :
    phi11.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v))
      (explicitCoeff1 _ _ weilDualInv continuous_of_discreteTopology
        (kummerMap ℚ phi11.degree isUnit_degree_phi11 (fiveUnit ^ i * elevenUnit ^ j)).toAdd) ∈
      (phi11.dual.baseChange (v.adicCompletion ℚ)).unramifiedKerCohomology := by
  have hur := (mem_unramifiedOutsideKummerCohomology_iff.1
    (kummerMap_mem_unramifiedOutside τ i j)) v hv
  exact S56.Sha27Three.kerRes_explicitCoeff1_mem_unramifiedKerCohomology phi11.dual
    (v.adicCompletion ℚ) (τ (.inl v)) isUnit_degree_phi11 isUnit_degree_phi11_L weilDualInv hur

/-- The same class satisfies the local Kummer condition at `v ∉ {5, 11}`, which there is the
unramified subgroup (good reduction of both curves, `5 ∉ v`). -/
theorem kerRes_explicitCoeff1_mem_localKummerCondition (i j : ℕ) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ S511) :
    phi11.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v))
      (explicitCoeff1 _ _ weilDualInv continuous_of_discreteTopology
        (kummerMap ℚ phi11.degree isUnit_degree_phi11 (fiveUnit ^ i * elevenUnit ^ j)).toAdd) ∈
      (phi11.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
  have hv' := hv
  simp only [S511, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv'
  let _ := isIntegral_adicCompletion curve11a2 v
  have := isElliptic_integralModel_E11Q hv'.2
  let _ := isIntegral_adicCompletion curve11a3 v
  have := isElliptic_integralModel_E3 hv'.2
  rw [(phi11.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition_eq_unramifiedKerCohomology
    (degree_baseChange_dual_phi11_ne_zero_residueField hv'.1)]
  exact kerRes_explicitCoeff1_mem_unramified τ i j hv

/-- `(ε⁻¹)_* κ(a)` restricts to `0` at a field `L ⊇ ℚ` in which `a` is a fifth power. -/
theorem kerRes_explicitCoeff1_eq_zero_of_pow (L : Type*) [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) (a : ℚˣ) {b : L}
    (hb : b ^ 5 = algebraMap ℚ L a) :
    phi11.dual.kerRes τ
      (explicitCoeff1 _ _ weilDualInv continuous_of_discreteTopology
        (kummerMap ℚ phi11.degree isUnit_degree_phi11 a).toAdd) = 0 := by
  have hres := S56.Sha27Three.explicitMap1_explicitCoeff1_conj (absoluteGaloisGroupMap τ)
    (kummerCoeffBaseChange phi11.degree τ) (kummerCoeffBaseChange_smul phi11.degree τ)
    (S56.Sha27Three.kummerCoeffBaseChange_bijective τ isUnit_degree_phi11 isUnit_degree_phi11_L)
    (phi11.dual.kerCoeffBaseChange τ) (phi11.dual.kerCoeffBaseChange_smul τ) weilDualInv
    (kummerMap ℚ phi11.degree isUnit_degree_phi11 a).toAdd
  rw [explicitMap1_kummerMap] at hres
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num), eq_comm, map_eq_zero] at hb
    exact a.ne_zero hb
  have hpow : kummerMap L phi11.degree isUnit_degree_phi11_L
      (Units.map (algebraMap ℚ L : ℚ →* L) a) = 1 := by
    rw [kummerMap_eq_one_iff]
    refine ⟨Units.mk0 b hb0, ?_⟩
    rw [degree_phi11]
    ext
    simp [hb]
  rw [hpow, toAdd_one, map_zero] at hres
  rw [kerRes_eq_explicitMap1]
  exact hres

/-- A positive rational number is a fifth power in the (real) completion of `ℚ` at its infinite
place. -/
theorem exists_pow_five_eq_completion (w : NumberField.InfinitePlace ℚ) {a : ℚ} (ha : 0 < a) :
    ∃ b : w.Completion, b ^ 5 = algebraMap ℚ w.Completion a := by
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
    (NumberField.IsTotallyReal.isReal w)
  have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.le
  refine ⟨e.symm ((a : ℝ) ^ ((1 : ℝ) / 5)), ?_⟩
  rw [← map_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha']
  norm_num

/-- **`x_{ij}` lies in `Sel_φ̂^{5,11}`.** -/
theorem classOf_mem_relaxedSelmerDual (k : Fin 5 × Fin 5) : classOf k ∈ relaxedSelmerDual τ := by
  rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff]
  intro i hi
  rw [Isogeny.selmerStructure_localization, Isogeny.selmerStructure_localCondition, classOf,
    h1WeilDual_symm_apply]
  rcases i with v | w
  · have hv : v ∉ S511 := fun h ↦ hi ⟨v, h, rfl⟩
    exact kerRes_explicitCoeff1_mem_localKummerCondition τ k.1 k.2 hv
  · have hpos : (0 : ℚ) < ((fiveUnit ^ (k.1 : ℕ) * elevenUnit ^ (k.2 : ℕ) : ℚˣ) : ℚ) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_fiveUnit, coe_elevenUnit]
      positivity
    obtain ⟨b, hb⟩ := exists_pow_five_eq_completion w hpos
    rw [kerRes_explicitCoeff1_eq_zero_of_pow w.Completion (τ (.inr w)) _ hb]
    exact zero_mem _

/-- **`#Sel_φ̂^{5,11} = 25`.** -/
theorem natCard_relaxedSelmerDual : Nat.card (relaxedSelmerDual τ) = 25 := by
  refine le_antisymm (natCard_relaxedSelmerDual_le τ) ?_
  let g : Fin 5 × Fin 5 → relaxedSelmerDual τ := fun k ↦
    ⟨classOf k, classOf_mem_relaxedSelmerDual τ k⟩
  have hg : Function.Injective g := fun k k' h ↦ classOf_injective (congrArg Subtype.val h)
  calc 25 = Nat.card (Fin 5 × Fin 5) := by simp
    _ ≤ Nat.card (relaxedSelmerDual τ) := Nat.card_le_card_of_injective g hg

end TauTrack.Szpiro.SelmerDual
