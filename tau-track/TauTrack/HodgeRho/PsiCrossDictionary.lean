module

public import TauTrack.HodgeRho.PsiCrossCancel
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.NormLeOneLipschitz

/-!
# The geometric half of the lattice model: Mathlib's fundamental cone and `z₁^k |z₂|^{2j}`

`PsiCrossCancel.lean` derived `HasCancellation Ψ₀`, `HasCancellation Ψ₀²` from a `LatticeModel`
of `Ψ`, `Ψ²`: a body `D`, a weight `P` and an identity between the ideal sums and weighted
lattice-point counts. Here the body and the weight are fixed and every geometric field is
proved, so the input left is the identity alone, Hecke's dictionary between ideals and lattice
points.

* **Mean zero by a symmetry** (`setIntegral_eq_zero_of_comp_eq_mul`): if a measure-preserving
  `T` preserves `D` and `P ∘ T = u · P` with `u ≠ 1`, then `∫_D P = 0`.
* **Rotation at a complex place** (`rotateAt`, `measurePreserving_rotateAt`,
  `rotateAt_mem_normLeOne_iff`): `z_{w₀} ↦ u z_{w₀}` for `|u| = 1` preserves volume and every
  `‖x_w‖`, hence Mathlib's `normLeOne K` (the fundamental cone cut at norm `1`), which is a
  preimage under `x ↦ (‖x_w‖)_w`.
* **The weight** (`crossWeight`): `P(x) = τ_s(x_{w₁})^k · (x_{w₂} x̄_{w₂})^j`, `τ_s` the identity
  or complex conjugation; smooth (`contDiff_crossWeight`), Lipschitz on `normLeOne K`,
  homogeneous of degree `k + 2j`, and of mean zero over `normLeOne K`
  (`integral_crossWeight_eq_zero`: rotate `z_{w₁}` by `e^{πi/k}`, `P ↦ −P`).
* **The dictionary** (`CrossDictionary`, `CrossDictionary.toLatticeModel`): an identity
  `Σ_{N𝔞 ≤ x} w(𝔞) = Σ_ι a_ι Σ_{v ∈ x^{1/n} normLeOne K ∩ (ξ_ι + L)} P(v)` is a lattice model of
  degree `k + 2j`; the body's boundedness and measurability are Mathlib's, its
  Lipschitz-parametrizable frontier Tau Ceti's.
* `hasPoleOfOrder_LH2Mixed_of_dictionaries`: the double pole of `L(H²(E_i × E_ρ), s)` at `s = 2`
  from dictionaries for `Ψ` (`k = 2`, `j = 1`) and `Ψ²` (`k = 4`, `j = 2`).

For `Ψ` the dictionary is Hecke's construction: `ℤ[ζ₁₂]` has class number one and twelve roots of
unity, so `Σ_{N𝔞 ≤ x} Ψ(𝔞) = (1/12) Σ_{α ∈ x^{1/4} normLeOne ∩ 𝒪} Ψ(α)`; with `τ` the embedding
restricting to the characters' embeddings of `ℤ[i]` and `ℤ[ω]`,
`Ψ(α) = χ(α mod 12) τ(α)² τσ₅(α) τσ₇(α)` and `τσ₇ = conj ∘ τσ₅`, so `ξ_ι` runs over the classes
mod `12`, `a_ι = χ(ξ_ι)/12`, `L` is the image of `12 𝒪`, `w₁ ∋ τ`, `w₂ ∋ τσ₅`, and `s` records
whether Mathlib's embedding at `w₁` is `τ` or `τ̄`.

Classical sources: Hecke (1918, 1920); Lang, *Algebraic Number Theory*, Ch. VI §3.
-/

@[expose] public section

open NumberField MeasureTheory Bornology Module NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped Pointwise nonZeroDivisors ComplexConjugate

namespace TauTrack.HodgeRho.PsiCross

open TauCeti

/-- **Mean zero by a symmetry.** If `T` preserves volume and the set `D`, and `P ∘ T = u · P` with
`u ≠ 1`, then `∫_D P = 0`. -/
theorem setIntegral_eq_zero_of_comp_eq_mul {E : Type*} [MeasureSpace E] {T : E → E}
    (hT : MeasurePreserving T volume volume) {D : Set E} (hDm : MeasurableSet D)
    (hD : ∀ x, T x ∈ D ↔ x ∈ D) {P : E → ℂ} (hPm : AEStronglyMeasurable P volume)
    {u : ℂ} (hu : u ≠ 1) (hP : ∀ x, P (T x) = u * P x) : ∫ x in D, P x = 0 := by
  have hi : AEStronglyMeasurable (D.indicator P) volume := hPm.indicator hDm
  have h1 : ∫ x, D.indicator P x = ∫ x, D.indicator P (T x) := by
    conv_lhs => rw [← hT.map_eq]
    exact integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hi)
  have h2 : ∀ x, D.indicator P (T x) = u * D.indicator P x := fun x ↦ by
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem ((hD x).mpr hx), Set.indicator_of_mem hx, hP]
    · rw [Set.indicator_of_notMem (fun h ↦ hx ((hD x).mp h)), Set.indicator_of_notMem hx,
        mul_zero]
  simp_rw [h2, integral_const_mul] at h1
  rw [← integral_indicator hDm]
  have h3 : (1 - u) * ∫ x, D.indicator P x = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hu.symm)

variable {K : Type*} [Field K] [NumberField K]

-- the mixed space's norm and the rotation use decidable equality of places
open scoped Classical

/-- Rotate the coordinate of the mixed space at the complex place `w₀` by `u ∈ S¹`. -/
noncomputable def rotateAt (w₀ : {w : InfinitePlace K // IsComplex w}) (u : Circle)
    (x : mixedSpace K) : mixedSpace K :=
  (x.1, fun w ↦ if w = w₀ then (u : ℂ) * x.2 w else x.2 w)

theorem measurePreserving_rotateAt (w₀ : {w : InfinitePlace K // IsComplex w}) (u : Circle) :
    MeasurePreserving (rotateAt w₀ u) (volume : Measure (mixedSpace K)) volume := by
  have hrot : MeasurePreserving (fun z : ℂ ↦ (u : ℂ) * z) volume volume := by
    convert (rotation u).measurePreserving using 1
    funext z
    simp [rotation_apply]
  have hf : ∀ w : {w : InfinitePlace K // IsComplex w}, MeasurePreserving
      (fun z : ℂ ↦ if w = w₀ then (u : ℂ) * z else z) volume volume := fun w ↦ by
    by_cases h : w = w₀
    · simpa [h] using hrot
    · simp only [h, ↓reduceIte]
      exact MeasurePreserving.id volume
  exact (MeasurePreserving.id volume).prod (volume_preserving_pi hf)

omit [NumberField K] in
theorem normAtAllPlaces_rotateAt (w₀ : {w : InfinitePlace K // IsComplex w}) (u : Circle)
    (x : mixedSpace K) : normAtAllPlaces (rotateAt w₀ u x) = normAtAllPlaces x := by
  funext w
  rw [normAtAllPlaces_apply, normAtAllPlaces_apply]
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw]
    rfl
  · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw]
    simp only [rotateAt]
    split_ifs <;> simp

theorem rotateAt_mem_normLeOne_iff (w₀ : {w : InfinitePlace K // IsComplex w}) (u : Circle)
    (x : mixedSpace K) : rotateAt w₀ u x ∈ normLeOne K ↔ x ∈ normLeOne K := by
  rw [normLeOne_eq_preimage, Set.mem_preimage, Set.mem_preimage, normAtAllPlaces_rotateAt]

/-- `z` or its complex conjugate. -/
def twist (s : Bool) (z : ℂ) : ℂ := if s then conj z else z

theorem twist_mul (s : Bool) (z z' : ℂ) : twist s (z * z') = twist s z * twist s z' := by
  cases s <;> simp [twist]

theorem twist_ofReal_mul (s : Bool) (c : ℝ) (z : ℂ) : twist s (c * z) = c * twist s z := by
  cases s <;> simp [twist]

theorem contDiff_twist (s : Bool) : ContDiff ℝ 1 (twist s) := by
  cases s
  · have h : twist false = id := by
      funext z
      simp [twist]
    rw [h]
    exact contDiff_id
  · have h : twist true = Complex.conjCLE := by
      funext z
      simp [twist]
    rw [h]
    exact Complex.conjCLE.contDiff

/-- **The cross weight** `τ_s(x_{w₁})^k (x_{w₂} x̄_{w₂})^j` on the mixed space. -/
noncomputable def crossWeight (w₁ w₂ : {w : InfinitePlace K // IsComplex w}) (s : Bool)
    (k j : ℕ) (x : mixedSpace K) : ℂ :=
  twist s (x.2 w₁) ^ k * (x.2 w₂ * conj (x.2 w₂)) ^ j

theorem contDiff_crossWeight (w₁ w₂ : {w : InfinitePlace K // IsComplex w}) (s : Bool)
    (k j : ℕ) : ContDiff ℝ 1 (crossWeight w₁ w₂ s k j) := by
  have h1 : ∀ w, ContDiff ℝ 1 (fun x : mixedSpace K ↦ x.2 w) := fun w ↦ by fun_prop
  have hc : ContDiff ℝ 1 (fun x : mixedSpace K ↦ conj (x.2 w₂)) :=
    (Complex.conjCLE.contDiff : ContDiff ℝ 1 Complex.conjCLE).comp (h1 w₂)
  exact (((contDiff_twist s).comp (h1 w₁)).pow k).mul (((h1 w₂).mul hc).pow j)

omit [NumberField K] in
theorem crossWeight_smul (w₁ w₂ : {w : InfinitePlace K // IsComplex w}) (s : Bool) (k j : ℕ)
    (c : ℝ) (x : mixedSpace K) :
    crossWeight w₁ w₂ s k j (c • x) = (c : ℂ) ^ (k + 2 * j) * crossWeight w₁ w₂ s k j x := by
  simp only [crossWeight, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, twist_ofReal_mul,
    map_mul, Complex.conj_ofReal]
  ring

omit [NumberField K] in
theorem crossWeight_rotateAt {w₁ w₂ : {w : InfinitePlace K // IsComplex w}} (hne : w₂ ≠ w₁)
    (s : Bool) (k j : ℕ) (u : Circle) (x : mixedSpace K) :
    crossWeight w₁ w₂ s k j (rotateAt w₁ u x) =
      twist s u ^ k * crossWeight w₁ w₂ s k j x := by
  simp only [crossWeight, rotateAt, ↓reduceIte, hne, twist_mul]
  ring

theorem twist_exp_pow (s : Bool) {k : ℕ} (hk : k ≠ 0) :
    twist s (Circle.exp (Real.pi / k)) ^ k = -1 := by
  have hu : ((Circle.exp (Real.pi / k) : ℂ)) ^ k = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_natCast_mul]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have : (k : ℂ) * (((Real.pi / k : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [this, Complex.exp_pi_mul_I]
  cases s
  · simpa [twist] using hu
  · simp only [twist, ↓reduceIte, ← map_pow, hu, map_neg, map_one]

/-- **The cross weight has mean zero** over `normLeOne K`: rotating `z_{w₁}` by `e^{πi/k}`
preserves the body and changes the sign of the weight. -/
theorem integral_crossWeight_eq_zero {w₁ w₂ : {w : InfinitePlace K // IsComplex w}}
    (hne : w₂ ≠ w₁) (s : Bool) {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    ∫ x in normLeOne K, crossWeight w₁ w₂ s k j x = 0 :=
  setIntegral_eq_zero_of_comp_eq_mul (measurePreserving_rotateAt w₁ (Circle.exp (Real.pi / k)))
    (measurableSet_normLeOne K) (rotateAt_mem_normLeOne_iff w₁ _)
    (contDiff_crossWeight w₁ w₂ s k j).continuous.aestronglyMeasurable
    (by rw [twist_exp_pow s hk]; norm_num) (crossWeight_rotateAt hne s k j _)

theorem exists_lipschitzOnWith_crossWeight (w₁ w₂ : {w : InfinitePlace K // IsComplex w})
    (s : Bool) (k j : ℕ) : ∃ Lp : NNReal, LipschitzOnWith Lp (crossWeight w₁ w₂ s k j)
      (normLeOne K) := by
  obtain ⟨R, hR⟩ := (isBounded_normLeOne (K := K)).subset_closedBall 0
  obtain ⟨Lp, hLp⟩ := (contDiff_crossWeight w₁ w₂ s k j).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  exact ⟨Lp, hLp.mono hR⟩

/-- **Hecke's dictionary**, the input left: for every `x ≥ 1` the ideal partial sum of `w` is a
fixed combination of `crossWeight`-weighted counts of the points of cosets of a lattice `L` in
the dilates `x^{1/n} • normLeOne K` of Mathlib's fundamental cone cut at norm one. -/
structure CrossDictionary (w : (Ideal (𝓞 K))⁰ → ℂ) (k j : ℕ) where
  /-- the place of the holomorphic factor -/
  w₁ : {w : InfinitePlace K // IsComplex w}
  /-- the place of the absolute value -/
  w₂ : {w : InfinitePlace K // IsComplex w}
  ne : w₂ ≠ w₁
  /-- whether Mathlib's embedding at `w₁` is conjugate to the character's -/
  s : Bool
  /-- the cosets -/
  ι : Type
  [fintype : Fintype ι]
  /-- the coset representatives -/
  ξ : ι → mixedSpace K
  /-- the coefficients -/
  a : ι → ℂ
  /-- the lattice -/
  L : Submodule ℤ (mixedSpace K)
  [discrete : DiscreteTopology L]
  [isZLattice : IsZLattice ℝ L]
  summatory : ∀ x : ℝ, 1 ≤ x → idealSummatory K w x = ∑ i, a i *
    ∑ᶠ v ∈ (x ^ (1 / (finrank ℚ K : ℝ))) • normLeOne K ∩ (ξ i +ᵥ (L : Set (mixedSpace K))),
      crossWeight w₁ w₂ s k j v

/-- **A dictionary is a lattice model** of degree `k + 2j`: the body `normLeOne K` and the weight
`crossWeight` satisfy every geometric field. -/
noncomputable def CrossDictionary.toLatticeModel {w : (Ideal (𝓞 K))⁰ → ℂ} {k j : ℕ}
    (M : CrossDictionary w k j) (hk : k ≠ 0) : LatticeModel w (k + 2 * j) where
  ι := M.ι
  fintype := M.fintype
  ξ := M.ξ
  a := M.a
  L := M.L
  discrete := M.discrete
  isZLattice := M.isZLattice
  D := normLeOne K
  isBounded := isBounded_normLeOne K
  measurableSet := measurableSet_normLeOne K
  lipschitz_frontier := isLipschitzParametrizable_frontier_normLeOne K
  P := crossWeight M.w₁ M.w₂ M.s k j
  continuous := (contDiff_crossWeight _ _ _ _ _).continuous
  lipschitzOn := exists_lipschitzOnWith_crossWeight _ _ _ _ _
  homogeneous := fun c _ y ↦ crossWeight_smul _ _ _ _ _ c y
  integral_eq_zero := integral_crossWeight_eq_zero M.ne M.s hk j
  summatory := M.summatory

/-- **Witness**: the fields of `CrossDictionary` are consistent; on a field with two distinct
complex places the zero weight has the empty dictionary. -/
noncomputable def CrossDictionary.zero {w₁ w₂ : {w : InfinitePlace K // IsComplex w}}
    (hne : w₂ ≠ w₁) (k j : ℕ) : CrossDictionary (K := K) 0 k j where
  w₁ := w₁
  w₂ := w₂
  ne := hne
  s := false
  ι := Empty
  ξ := Empty.elim
  a := Empty.elim
  L := mixedEmbedding.integerLattice K
  summatory := fun x _ ↦ by simp

/-- `ℚ(ζ₁₂)` has two complex places (S69's `nrComplexPlaces_Kz`). -/
theorem exists_ne_complexPlace_Kz :
    ∃ w₁ w₂ : {w : InfinitePlace S69.CycloTwelve.Kz // IsComplex w}, w₂ ≠ w₁ := by
  have h : 1 < InfinitePlace.nrComplexPlaces S69.CycloTwelve.Kz := by
    rw [S69.CycloTwelve.nrComplexPlaces_Kz]
    norm_num
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h
  exact ⟨a, b, hab.symm⟩

theorem nonempty_crossDictionary_zero_Kz (k j : ℕ) :
    Nonempty (CrossDictionary (K := S69.CycloTwelve.Kz) 0 k j) := by
  obtain ⟨w₁, w₂, h⟩ := exists_ne_complexPlace_Kz
  exact ⟨CrossDictionary.zero h k j⟩

/-- **The double pole of `L(H²(E_i × E_ρ), s)` at `s = 2` from Hecke's dictionaries** for `Ψ`
(weight `z₁² |z₂|²`) and `Ψ²` (weight `z₁⁴ |z₂|⁴`). -/
theorem hasPoleOfOrder_LH2Mixed_of_dictionaries
    (M₁ : CrossDictionary psiRaw.toIdealArithmeticFunction 2 1)
    (M₂ : CrossDictionary (psiRaw ^ 2).toIdealArithmeticFunction 4 2) :
    S41.HasPoleOfOrder (LH2Mixed (crossHeckeInput_of_latticeModels
      (M₁.toLatticeModel two_ne_zero) (M₂.toLatticeModel four_ne_zero)).continuesToTwo) 2 2 :=
  hasPoleOfOrder_LH2Mixed_of_latticeModels _ _

end TauTrack.HodgeRho.PsiCross
