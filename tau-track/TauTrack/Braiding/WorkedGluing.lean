module

public import TauTrack.Braiding.Gluing
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankSixteen
public import TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic
public import TauTrack.Hub.CodeTheta
import all TauCeti.Algebra.Module.ZLattice.Integral
import all TauCeti.Algebra.Module.ZLattice.RationalModel
import all TauCeti.Algebra.Module.ZLattice.RealModel
import all TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import all TauCeti.InformationTheory.Coding.EuclideanDual
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.ConstructionA.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus
import all TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import all TauTrack.Braiding.Gluing
import all TauTrack.Braiding.LatticeTheta
import all TauTrack.Hub.CodeTheta
import Mathlib.Tactic.Basify.Attr
import Mathlib.Tactic.Determinant.Bird.Cert
import Mathlib.Tactic.Determinant.Echelon.Cert
import Mathlib.Tactic.Echelon.Bareiss
import Mathlib.Tactic.Echelon.Core
import Mathlib.Tactic.Echelon.Rat
import Mathlib.Tactic.Echelon.Reflection
import Mathlib.Tactic.Matrix.Cert
import Mathlib.Tactic.Matrix.ListMatrix
import Mathlib.Tactic.Matrix.OfLists
import Mathlib.Tactic.Matrix.Parsing
import Mathlib.Tactic.Simproc.IsIndecomposable

/-!
# Worked gluings: `Dₙ ⊂ Dₙ⁺` (`E₈`, `D₁₆⁺`) and Construction A (S76)

The gluing theorem of `Gluing.lean` (`Θ_M = Σ_{h ∈ H} θ_h` for even `L ≤ M`, `H = M/L ≤ A_L`) is
run on two families that Tau Ceti builds as rational lattices on `ℚⁿ`, sublattice and overlattice
carrying the same form. Tau Ceti proves the rational side (isotropic, Lagrangian glue); here is the
theta side.

* `realModelSub`: a sublattice `K` of the carrier of a rational lattice `M`, placed in the real
  model space of `M`. It is discrete, full when `d • M ⊆ K` for some `d ≠ 0`, and even when `M`
  is (`discreteTopology_realModelSub`, `isZLattice_realModelSub`, `isEven_realModelSub`).
* **Spinor glue.** For `8 ∣ n`, `n > 0`, the glue subgroup of `Dₙ ⊂ Dₙ⁺` is `{0, [s]}`,
  `s = (½, …, ½)`, with `[s] ≠ 0` (`mem_glueSubgroup_dn`, `spinorGlue_ne_zero`), so
  `Θ_{Dₙ⁺} = Θ_{Dₙ} + θ_{s + Dₙ}` (`thetaSeries_dnPlus`). With Tau Ceti's theorems on even
  unimodular lattices: `E₄ = Θ_{D₈} + θ_{s + D₈}` (`E₄_eq_d8`) and `E₄² = Θ_{D₁₆} + θ_{s + D₁₆}`
  (`E₄_sq_eq_d16`).
* **Code glue.** For an additive code `C ⊆ (ℤ/m)^ι` with `A(C)` even, `A(C)` is `A(0) = m ℤ^ι`
  glued along `C`: the glue classes are the classes of the codewords, injectively
  (`codeGlue_injective`, `exists_codeGlue_eq`), so `Θ_{A(C)} = Σ_{c ∈ C} θ_{c̃ + A(0)}`
  (`thetaSeries_codeLattice`). For the Hamming code: `E₄ = Σ_{c ∈ H₈} θ_{c̃ + 2ℤ⁸}`
  (`E₄_eq_hamming8_glue`).

Classical: `E₈ = D₈⁺`, `D₁₆⁺`, and `Θ = θ_0 + θ_s` over `Dₙ` (Conway–Sloane, *Sphere Packings,
Lattices and Groups*, Ch. 4 §7–8 `[memory]`); Construction A as gluing along the code, whose glue
cosets give the weight enumerator (Conway–Sloane Ch. 7; Broué–Enguehard 1972 `[memory]`;
`Hub/CodeTheta` computes the enumerator directly). Not done here: the identification of the glue
subgroups with Tau Ceti's `checkerboardSpinorSubgroup` and code subgroup through
`ratModelDiscriminantGroupEquiv`, and the coset values `θ_{c̃ + A(0)} = A^{n − wt c} B^{wt c}`.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti TauCeti.IntegralLattice ZLattice Module
open scoped UpperHalfPlane

/-! ## A sublattice in the real model space of a rational lattice -/

section RealModelSub

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (M : IntegralLattice V) (hM : M.IsPosDef)

/-- A sublattice `K` of the carrier of `M`, placed in the real model space of `M`. -/
noncomputable def realModelSub (K : Submodule ℤ V) : Submodule ℤ (M.RealModelSpace hM) :=
  K.map ((M.realModelMap hM).restrictScalars ℤ)

variable {M hM} {K : Submodule ℤ V}

theorem realModelMap_mem_realModelSub {x : V} (hx : x ∈ K) :
    M.realModelMap hM x ∈ realModelSub M hM K :=
  ⟨x, hx, rfl⟩

theorem mem_realModelSub_iff {y : M.RealModelSpace hM} :
    y ∈ realModelSub M hM K ↔ ∃ x ∈ K, M.realModelMap hM x = y :=
  Submodule.mem_map

theorem realModelMap_mem_realModelSub_iff {x : V} :
    M.realModelMap hM x ∈ realModelSub M hM K ↔ x ∈ K := by
  refine ⟨fun h ↦ ?_, realModelMap_mem_realModelSub⟩
  obtain ⟨y, hy, hxy⟩ := mem_realModelSub_iff.mp h
  rwa [← M.realModelMap_injective hM hxy]

theorem realModelSub_le (hK : K ≤ M.carrier) : realModelSub M hM K ≤ M.realModel hM :=
  Submodule.map_mono hK

theorem discreteTopology_realModelSub (hK : K ≤ M.carrier) :
    DiscreteTopology (realModelSub M hM K) :=
  DiscreteTopology.of_continuous_injective (f := Submodule.inclusion (realModelSub_le hK))
    (continuous_inclusion (realModelSub_le hK)) (Submodule.inclusion_injective _)

/-- A sublattice of finite index is full: if `d • M ⊆ K` with `d ≠ 0`, then `K` spans. -/
theorem isZLattice_realModelSub [DiscreteTopology (realModelSub M hM K)] {d : ℤ} (hd : d ≠ 0)
    (hdK : ∀ x ∈ M.carrier, d • x ∈ K) : IsZLattice ℝ (realModelSub M hM K) := by
  refine ⟨eq_top_iff.mpr ?_⟩
  rw [← IsZLattice.span_top (K := ℝ) (L := M.realModel hM)]
  refine Submodule.span_le.mpr fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := (M.mem_realModel_iff hM).mp hy
  have hmem : M.realModelMap hM (d • x) ∈ realModelSub M hM K :=
    realModelMap_mem_realModelSub (hdK x hx)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have h2 : M.realModelMap hM x = (d : ℝ)⁻¹ • M.realModelMap hM (d • x) := by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, inv_mul_cancel₀ hd', one_smul]
  rw [SetLike.mem_coe, h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

theorem isEven_realModelSub (hK : K ≤ M.carrier) (hE : M.IsEven) :
    IsEven (realModelSub M hM K) := fun x hx ↦
  (M.isEven_realModel_iff hM).mpr hE x (realModelSub_le hK hx)

end RealModelSub

/-- The class of `m ∈ M` in `A_L` vanishes exactly when `m ∈ L`. -/
theorem glueHom_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L M : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : IsEven L) (hMd : M ≤ dual L) (m : M) : glueHom hL hMd m = 0 ↔ (m : E) ∈ L := by
  rw [glueHom_apply, AddEquivClass.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  rfl

/-! ## `Dₙ ⊂ Dₙ⁺` -/

section Checkerboard

variable (n : ℕ) (hn : 8 ∣ n)

theorem even_of_eight_dvd (h : 8 ∣ n) : Even n := even_iff_two_dvd.mpr (dvd_trans (by norm_num) h)

/-- `2s = (1, …, 1)` lies in `Dₙ` for even `n`. -/
theorem two_smul_checkerboardSpinor_mem (he : Even n) :
    (2 : ℤ) • checkerboardSpinor n ∈ checkerboardCarrier n := by
  obtain ⟨k, hk⟩ := he
  refine ⟨fun i ↦ ⟨1, ?_⟩, k, ?_⟩
  · simp [checkerboardSpinor]
  · simp only [Pi.smul_apply, checkerboardSpinor, zsmul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk]
    push_cast
    ring

/-- The spinor `s` is not in `Dₙ` in positive rank: its coordinates are `½`. -/
theorem checkerboardSpinor_notMem [NeZero n] : checkerboardSpinor n ∉ checkerboardCarrier n := by
  rintro ⟨h, -⟩
  obtain ⟨z, hz⟩ := h 0
  have h2 : ((2 * z : ℤ) : ℚ) = 1 := by
    push_cast
    rw [← hz, checkerboardSpinor]
    norm_num
  have : 2 * z = 1 := by exact_mod_cast h2
  omega

theorem checkerboardCarrier_le_plus :
    checkerboardCarrier n ≤ (checkerboardPlusLattice n hn).carrier := fun x hx ↦ by
  rw [checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff n (even_of_eight_dvd n hn),
    checkerboardLattice_carrier]
  exact Or.inl hx

theorem mem_plus_iff (x : Fin n → ℚ) :
    x ∈ (checkerboardPlusLattice n hn).carrier ↔
      x ∈ checkerboardCarrier n ∨ x - checkerboardSpinor n ∈ checkerboardCarrier n := by
  rw [checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff n (even_of_eight_dvd n hn),
    checkerboardLattice_carrier]

theorem two_smul_mem_checkerboardCarrier (x : Fin n → ℚ)
    (hx : x ∈ (checkerboardPlusLattice n hn).carrier) : (2 : ℤ) • x ∈ checkerboardCarrier n := by
  rcases (mem_plus_iff n hn x).mp hx with h | h
  · exact Submodule.smul_mem _ _ h
  · have := Submodule.add_mem _ (Submodule.smul_mem _ (2 : ℤ) h)
      (two_smul_checkerboardSpinor_mem n (even_of_eight_dvd n hn))
    rwa [← smul_add, sub_add_cancel] at this

/-- The real model space of `Dₙ⁺`. -/
abbrev DnPlusSpace : Type :=
  (checkerboardPlusLattice n hn).RealModelSpace (isPosDef_checkerboardPlusLattice n hn)

/-- `Dₙ⁺` in its real model space. -/
noncomputable abbrev dnPlus : Submodule ℤ (DnPlusSpace n hn) :=
  (checkerboardPlusLattice n hn).realModel (isPosDef_checkerboardPlusLattice n hn)

/-- `Dₙ` in the real model space of `Dₙ⁺`. -/
noncomputable abbrev dnSub : Submodule ℤ (DnPlusSpace n hn) :=
  realModelSub _ (isPosDef_checkerboardPlusLattice n hn) (checkerboardCarrier n)

instance : DiscreteTopology (dnSub n hn) :=
  discreteTopology_realModelSub (checkerboardCarrier_le_plus n hn)

instance : IsZLattice ℝ (dnSub n hn) :=
  isZLattice_realModelSub two_ne_zero (two_smul_mem_checkerboardCarrier n hn)

theorem dnSub_le : dnSub n hn ≤ dnPlus n hn := realModelSub_le (checkerboardCarrier_le_plus n hn)

theorem isEven_dnPlus : IsEven (dnPlus n hn) :=
  (isEven_realModel_iff _ _).mpr (isEven_checkerboardPlusLattice n hn)

theorem isEven_dnSub : IsEven (dnSub n hn) :=
  fun x hx ↦ isEven_dnPlus n hn x (dnSub_le n hn hx)

/-- The spinor `s = (½, …, ½)` in the real model space. -/
noncomputable abbrev spinorVec : DnPlusSpace n hn :=
  (checkerboardPlusLattice n hn).realModelMap (isPosDef_checkerboardPlusLattice n hn)
    (checkerboardSpinor n)

theorem spinorVec_mem_dnPlus : spinorVec n hn ∈ dnPlus n hn := by
  rw [realModelMap_mem_realModel_iff, mem_plus_iff, sub_self]
  exact Or.inr (Submodule.zero_mem _)

/-- The class map `Dₙ⁺ → A_{Dₙ}`. -/
theorem dn_le_dual : dnPlus n hn ≤ dual (dnSub n hn) :=
  le_dual_of_le (isEven_dnPlus n hn).isIntegral (dnSub_le n hn)

/-- The spinor class `[s] ∈ A_{Dₙ}`, the image of `s ∈ Dₙ⁺`. -/
noncomputable def spinorGlue : latticeModule (isEven_dnSub n hn) :=
  glueHom (isEven_dnSub n hn) (dn_le_dual n hn) ⟨spinorVec n hn, spinorVec_mem_dnPlus n hn⟩

/-- **The glue subgroup of `Dₙ ⊂ Dₙ⁺` is `{0, [s]}`.** -/
theorem mem_glueSubgroup_dn (h : latticeModule (isEven_dnSub n hn))
    (hh : h ∈ glueSubgroup (isEven_dnSub n hn) (dn_le_dual n hn)) :
    h = 0 ∨ h = spinorGlue n hn := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := hh
  obtain ⟨x, hx, rfl⟩ := ((checkerboardPlusLattice n hn).mem_realModel_iff _).mp hm
  rcases (mem_plus_iff n hn x).mp hx with h | h
  · exact Or.inl (glueHom_eq_zero_of_mem _ _ (realModelMap_mem_realModelSub h))
  · refine Or.inr ?_
    rw [spinorGlue, ← sub_eq_zero, ← map_sub]
    refine glueHom_eq_zero_of_mem _ _ ?_
    show _ - _ ∈ dnSub n hn
    rw [← map_sub]
    exact realModelMap_mem_realModelSub h

theorem spinorGlue_mem : spinorGlue n hn ∈ glueSubgroup (isEven_dnSub n hn) (dn_le_dual n hn) :=
  ⟨_, rfl⟩

/-- **The spinor class is not zero**: `s ∉ Dₙ` in positive rank. -/
theorem spinorGlue_ne_zero [NeZero n] : spinorGlue n hn ≠ 0 := by
  intro h
  exact checkerboardSpinor_notMem n
    (realModelMap_mem_realModelSub_iff.mp ((glueHom_eq_zero_iff _ _ _).mp h))

/-- A sum over the glue subgroup of `Dₙ ⊂ Dₙ⁺` has two terms, at `0` and `[s]`. -/
theorem sum_glueSubgroup_dn [NeZero n]
    [Fintype (glueSubgroup (isEven_dnSub n hn) (dn_le_dual n hn))]
    (f : latticeModule (isEven_dnSub n hn) → ℂ) :
    ∑ h : glueSubgroup (isEven_dnSub n hn) (dn_le_dual n hn), f h = f 0 + f (spinorGlue n hn) := by
  refine (Finset.sum_eq_add (f := fun h : glueSubgroup (isEven_dnSub n hn) (dn_le_dual n hn) ↦
    f h) ⟨0, zero_mem _⟩ ⟨spinorGlue n hn, spinorGlue_mem n hn⟩ ?_ ?_ ?_ ?_)
  · intro h
    exact spinorGlue_ne_zero n hn (congrArg Subtype.val h).symm
  · intro c _ hc
    exfalso
    rcases mem_glueSubgroup_dn n hn c.1 c.2 with e | e
    · exact hc.1 (Subtype.ext e)
    · exact hc.2 (Subtype.ext e)
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Worked gluing**: `Θ_{Dₙ⁺} = Θ_{Dₙ} + θ_{s + Dₙ}` for `8 ∣ n`, `n > 0`, from
`thetaSeries_eq_sum_glueSubgroup` and the glue subgroup `{0, [s]}`. -/
theorem thetaSeries_dnPlus [NeZero n] (τ : ℍ) :
    thetaSeries (dnPlus n hn) τ =
      thetaSeries (dnSub n hn) τ + thetaCoset (dnSub n hn) (spinorVec n hn) τ := by
  classical
  have hL := isEven_dnSub n hn
  have : Fintype (glueSubgroup hL (le_dual_of_le (isEven_dnPlus n hn).isIntegral
      (dnSub_le n hn))) := Fintype.ofFinite _
  rw [thetaSeries_eq_sum_glueSubgroup hL (isEven_dnPlus n hn) (dnSub_le n hn),
    sum_glueSubgroup_dn n hn (thetaVec hL τ), thetaVec_zero]
  rw [thetaVec, spinorGlue, glueHom_apply, AddEquiv.symm_apply_apply, thetaCosetClass_mk,
    Submodule.coe_inclusion]

/-! ## `E₈ = D₈⁺` and `D₁₆⁺` -/

theorem isUnimodular_dnPlus : IsUnimodular (dnPlus n hn) :=
  (isUnimodular_realModel_iff _ _).mpr (isUnimodular_checkerboardPlusLattice n hn)

theorem finrank_dnPlusSpace : finrank ℝ (DnPlusSpace n hn) = n := by
  rw [RealModelSpace.finrank_eq, finrank_checkerboardPlusLattice]

/-- **`E₄ = Θ_{D₈} + θ_{s + D₈}`**: the rank-8 case, with Tau Ceti's theorem that an even unimodular
lattice of rank `8` has theta series `E₄`. -/
theorem E₄_eq_d8 (τ : ℍ) :
    ModularForm.E₄ τ = thetaSeries (dnSub 8 dvd_rfl) τ +
      thetaCoset (dnSub 8 dvd_rfl) (spinorVec 8 dvd_rfl) τ := by
  rw [← thetaSeries_dnPlus, (isEven_dnPlus 8 dvd_rfl).thetaSeries_eq_E₄
    (isUnimodular_dnPlus 8 dvd_rfl) (finrank_dnPlusSpace 8 dvd_rfl)]

/-- **`E₄² = Θ_{D₁₆} + θ_{s + D₁₆}`**, from Tau Ceti's `Θ_{D₁₆⁺} = E₄²`. -/
theorem E₄_sq_eq_d16 (τ : ℍ) :
    (ModularForm.E₄ ^ 2 : ℍ → ℂ) τ = thetaSeries (dnSub (8 * 2) (dvd_mul_right 8 2)) τ +
      thetaCoset (dnSub (8 * 2) (dvd_mul_right 8 2)) (spinorVec (8 * 2) (dvd_mul_right 8 2)) τ := by
  rw [← thetaSeries_dnPlus, thetaSeries_realModel_checkerboardPlusLattice_sixteen]

end Checkerboard


/-! ## Construction A: `A(C)` is `A(0)` glued along `C` -/

section ConstructionA

variable (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι] (C : AddSubgroup (ι → ZMod m))
  (hC : AddSubgroup.toZModSubmodule m C ≤ (AddSubgroup.toZModSubmodule m C).euclideanDual)

/-- The lift `(val cᵢ)ᵢ ∈ ℚ^ι` of a word `c`. -/
def codeLift (c : ι → ZMod m) : ι → ℚ := fun i ↦ ((c i).val : ℚ)

omit [Fintype ι] in
theorem codeLift_eq_intCast (c : ι → ZMod m) :
    codeLift m c = fun i ↦ (((c i).val : ℤ) : ℚ) := by
  ext i
  simp [codeLift]

omit [Fintype ι] in
theorem codeLift_mem {c : ι → ZMod m} (hc : c ∈ C) : codeLift m c ∈ ConstructionA.lattice m C := by
  rw [codeLift_eq_intCast, ConstructionA.intCast_mem_lattice]
  convert hc using 1
  funext i
  simp

omit [Fintype ι] in
theorem codeLift_sub_mem_bot_iff (c c' : ι → ZMod m) :
    codeLift m c - codeLift m c' ∈ ConstructionA.lattice m (⊥ : AddSubgroup (ι → ZMod m)) ↔
      c = c' := by
  have : codeLift m c - codeLift m c' = fun i ↦ ((((c i).val : ℤ) - (c' i).val : ℤ) : ℚ) := by
    ext i
    simp [codeLift]
  rw [this, ConstructionA.intCast_mem_lattice, AddSubgroup.mem_bot, funext_iff, funext_iff]
  simp [sub_eq_zero]

omit [NeZero m] [Fintype ι] in
theorem zsmul_mem_lattice_bot {x : ι → ℚ} (hx : x ∈ ConstructionA.lattice m C) :
    (m : ℤ) • x ∈ ConstructionA.lattice m (⊥ : AddSubgroup (ι → ZMod m)) := by
  obtain ⟨z, -, rfl⟩ := (ConstructionA.mem_lattice m).mp hx
  have : ((m : ℤ) • fun i ↦ (z i : ℚ)) = fun i ↦ (((m : ℤ) * z i : ℤ) : ℚ) := by
    ext i
    simp
  rw [this, ConstructionA.intCast_mem_lattice, AddSubgroup.mem_bot]
  ext i
  simp

theorem lattice_bot_le_carrier :
    ConstructionA.lattice m (⊥ : AddSubgroup (ι → ZMod m)) ≤
      (ConstructionA.integralLattice m C hC).carrier := by
  rw [ConstructionA.integralLattice_carrier, ConstructionA.lattice_le_lattice_iff]
  exact bot_le

/-- The real model space of `A(C)`. -/
abbrev CodeSpace : Type _ :=
  (ConstructionA.integralLattice m C hC).RealModelSpace
    (ConstructionA.isPosDef_integralLattice m C hC)

/-- `A(C)` in its real model space. -/
noncomputable abbrev codeLattice : Submodule ℤ (CodeSpace m C hC) :=
  (ConstructionA.integralLattice m C hC).realModel (ConstructionA.isPosDef_integralLattice m C hC)

/-- `A(0) = m ℤ^ι` in the real model space of `A(C)`. -/
noncomputable abbrev codeZero : Submodule ℤ (CodeSpace m C hC) :=
  realModelSub _ (ConstructionA.isPosDef_integralLattice m C hC)
    (ConstructionA.lattice m (⊥ : AddSubgroup (ι → ZMod m)))

instance : DiscreteTopology (codeZero m C hC) :=
  discreteTopology_realModelSub (lattice_bot_le_carrier m C hC)

instance : IsZLattice ℝ (codeZero m C hC) :=
  isZLattice_realModelSub (d := m) (by exact_mod_cast NeZero.ne m) fun x hx ↦
    zsmul_mem_lattice_bot m C (by rwa [ConstructionA.integralLattice_carrier] at hx)

theorem codeZero_le : codeZero m C hC ≤ codeLattice m C hC :=
  realModelSub_le (lattice_bot_le_carrier m C hC)

/-- The lift of a codeword, in the real model space. -/
noncomputable abbrev codeVec (c : ι → ZMod m) : CodeSpace m C hC :=
  (ConstructionA.integralLattice m C hC).realModelMap
    (ConstructionA.isPosDef_integralLattice m C hC) (codeLift m c)

theorem codeVec_mem {c : ι → ZMod m} (hc : c ∈ C) : codeVec m C hC c ∈ codeLattice m C hC := by
  rw [realModelMap_mem_realModel_iff, ConstructionA.integralLattice_carrier]
  exact codeLift_mem m C hc

variable (hE : (ConstructionA.integralLattice m C hC).IsEven)
include hE

theorem isEven_codeLattice : IsEven (codeLattice m C hC) :=
  (isEven_realModel_iff _ _).mpr hE

theorem isEven_codeZero : IsEven (codeZero m C hC) :=
  fun x hx ↦ isEven_codeLattice m C hC hE x (codeZero_le m C hC hx)

theorem code_le_dual : codeLattice m C hC ≤ dual (codeZero m C hC) :=
  le_dual_of_le (isEven_codeLattice m C hC hE).isIntegral (codeZero_le m C hC)

/-- The glue class `[c] ∈ A_{A(0)}` of a codeword. -/
noncomputable def codeGlue {c : ι → ZMod m} (hc : c ∈ C) :
    latticeModule (isEven_codeZero m C hC hE) :=
  glueHom _ (code_le_dual m C hC hE) ⟨codeVec m C hC c, codeVec_mem m C hC hc⟩

theorem codeGlue_injective {c c' : ι → ZMod m} (hc : c ∈ C) (hc' : c' ∈ C)
    (h : codeGlue m C hC hE hc = codeGlue m C hC hE hc') : c = c' := by
  rw [codeGlue, codeGlue, ← sub_eq_zero, ← map_sub, glueHom_eq_zero_iff] at h
  rw [← codeLift_sub_mem_bot_iff m, ← realModelMap_mem_realModelSub_iff (M := _)
    (hM := ConstructionA.isPosDef_integralLattice m C hC), map_sub]
  exact h

/-- Every glue class is the class of a codeword. -/
theorem exists_codeGlue_eq (h : latticeModule (isEven_codeZero m C hC hE))
    (hh : h ∈ glueSubgroup (isEven_codeZero m C hC hE) (code_le_dual m C hC hE)) :
    ∃ c, ∃ hc : c ∈ C, codeGlue m C hC hE hc = h := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := hh
  obtain ⟨x, hx, rfl⟩ := ((ConstructionA.integralLattice m C hC).mem_realModel_iff _).mp hy
  rw [ConstructionA.integralLattice_carrier] at hx
  obtain ⟨c, hc, z, rfl⟩ := ConstructionA.exists_eq_val_add_mul m hx
  refine ⟨c, hc, ?_⟩
  rw [codeGlue, ← sub_eq_zero, ← map_sub, glueHom_eq_zero_iff]
  show _ - _ ∈ codeZero m C hC
  rw [← map_sub, realModelMap_mem_realModelSub_iff]
  have : codeLift m c - (fun i ↦ ((c i).val : ℚ) + m * z i) =
      fun i ↦ ((-((m : ℤ) * z i) : ℤ) : ℚ) := by
    ext i
    simp [codeLift]
  rw [this, ConstructionA.intCast_mem_lattice, AddSubgroup.mem_bot]
  ext i
  simp

/-- **Worked gluing for codes**: the theta series of `A(C)` is the sum over the codewords of the
coset theta series of `A(0) = m ℤ^ι`, `Θ_{A(C)} = Σ_{c ∈ C} θ_{c̃ + A(0)}`, from
`thetaSeries_eq_sum_glueSubgroup`: the glue subgroup is the code. -/
theorem thetaSeries_codeLattice (S : Finset (ι → ZMod m)) (hS : ∀ c, c ∈ S ↔ c ∈ C) (τ : ℍ) :
    thetaSeries (codeLattice m C hC) τ =
      ∑ c ∈ S, thetaCoset (codeZero m C hC) (codeVec m C hC c) τ := by
  classical
  have hL := isEven_codeZero m C hC hE
  have : Fintype (glueSubgroup hL (le_dual_of_le (isEven_codeLattice m C hC hE).isIntegral
      (codeZero_le m C hC))) := Fintype.ofFinite _
  rw [thetaSeries_eq_sum_glueSubgroup hL (isEven_codeLattice m C hC hE) (codeZero_le m C hC)]
  symm
  refine Finset.sum_bij (fun c hc ↦ ⟨codeGlue m C hC hE ((hS c).mp hc), ⟨_, rfl⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun c hc c' hc' h ↦ codeGlue_injective m C hC hE ((hS c).mp hc)
      ((hS c').mp hc') (congrArg Subtype.val h)) (fun ⟨h, hh⟩ _ ↦ ?_) fun c hc ↦ ?_
  · obtain ⟨c, hc, rfl⟩ := exists_codeGlue_eq m C hC hE h hh
    exact ⟨c, (hS c).mpr hc, rfl⟩
  · show _ = thetaVec hL τ (codeGlue m C hC hE ((hS c).mp hc))
    rw [thetaVec, codeGlue, glueHom_apply, AddEquiv.symm_apply_apply, thetaCosetClass_mk,
      Submodule.coe_inclusion]

end ConstructionA

/-- **`E₈` glued from `A(0) = 2ℤ⁸` along the Hamming code**: `E₄ = Σ_{c ∈ H₈} θ_{c̃ + 2ℤ⁸}`, in the
real model of `A(H₈)` (`Hub/CodeTheta`'s `e8Hamming`), with Tau Ceti's rank-8 theorem. -/
theorem E₄_eq_hamming8_glue (τ : ℍ) :
    ModularForm.E₄ τ = ∑ c ∈ Hub.CodeTheta.hamming8Words,
      thetaCoset (codeZero 2 Hub.CodeTheta.hamming8.toAddSubgroup
        Hub.CodeTheta.isSelfOrthogonal_hamming8)
        (codeVec 2 _ Hub.CodeTheta.isSelfOrthogonal_hamming8 c) τ := by
  have hE := Hub.CodeTheta.isEven_isUnimodular_e8Hamming
  rw [← thetaSeries_codeLattice 2 _ _ hE.1 _ Hub.CodeTheta.mem_hamming8Words,
    (isEven_codeLattice 2 _ _ hE.1).thetaSeries_eq_E₄
      ((isUnimodular_realModel_iff _ _).mpr hE.2)
      (by rw [RealModelSpace.finrank_eq, finrank_carrier, Module.finrank_fin_fun])]

end TauTrack.Braiding
