module

public import TauTrack.HodgeRho.PsiCrossDictionary

/-!
# Holomorphic weights at two complex places: `z₁^k z₂^l` on Mathlib's fundamental cone

`PsiCrossDictionary.lean` fixed the body and the weight of a lattice model for the infinity type
`σ₁²σ₅σ₇` of `Ψ`: the weight `z₁^k |z₂|^{2j}` (`crossWeight`). The squares of the CM characters
`α = ψ_i ∘ N_{K/ℚ(i)}` and `β = ψ_ρ ∘ N_{K/ℚ(ρ)}` of `K = ℚ(ζ₁₂)` have infinity types `σ₁²σ₅²` and
`σ₁²σ₇²`, holomorphic at both complex places. Here is the weight for them.

* **The pair weight** (`pairWeight`): `P(x) = τ_s(x_{w₁})^k · τ_t(x_{w₂})^l`, `τ_s` the identity
  or complex conjugation; smooth (`contDiff_pairWeight`), Lipschitz on `normLeOne K`
  (`exists_lipschitzOnWith_pairWeight`), homogeneous of degree `k + l` (`pairWeight_smul`), and
  of mean zero over `normLeOne K` when `k ≠ 0` (`integral_pairWeight_eq_zero`: rotating `z_{w₁}`
  by `e^{πi/k}` keeps the body and changes the sign of the weight, `pairWeight_rotateAt`).
* **The dictionary** (`PairDictionary`, `PairDictionary.toLatticeModel`): an identity
  `Σ_{N𝔞 ≤ x} w(𝔞) = Σ_ι a_ι Σ_{v ∈ x^{1/n} normLeOne K ∩ (ξ_ι + L)} P(v)` is a lattice model of
  degree `k + l` (`PsiCrossCancel.lean`); `PairDictionary.zero` is the witness that the fields
  are consistent.

Classical sources: Hecke, *Eine neue Art von Zetafunktionen …* II (1920), for Grössencharaktere
of arbitrary infinity type; Lang, *Algebraic Number Theory*, Ch. VI §3.
-/

@[expose] public section

open NumberField MeasureTheory Bornology Module NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped Pointwise nonZeroDivisors ComplexConjugate

namespace TauTrack.HodgeRho.PsiCross

open TauCeti

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

/-- **The pair weight** `τ_s(x_{w₁})^k τ_t(x_{w₂})^l` on the mixed space. -/
noncomputable def pairWeight (w₁ w₂ : {w : InfinitePlace K // IsComplex w}) (s t : Bool)
    (k l : ℕ) (x : mixedSpace K) : ℂ :=
  twist s (x.2 w₁) ^ k * twist t (x.2 w₂) ^ l

theorem contDiff_pairWeight (w₁ w₂ : {w : InfinitePlace K // IsComplex w}) (s t : Bool)
    (k l : ℕ) : ContDiff ℝ 1 (pairWeight w₁ w₂ s t k l) := by
  have h1 : ∀ w, ContDiff ℝ 1 (fun x : mixedSpace K ↦ x.2 w) := fun w ↦ by fun_prop
  exact (((contDiff_twist s).comp (h1 w₁)).pow k).mul (((contDiff_twist t).comp (h1 w₂)).pow l)

omit [NumberField K] in
theorem pairWeight_smul (w₁ w₂ : {w : InfinitePlace K // IsComplex w}) (s t : Bool) (k l : ℕ)
    (c : ℝ) (x : mixedSpace K) :
    pairWeight w₁ w₂ s t k l (c • x) = (c : ℂ) ^ (k + l) * pairWeight w₁ w₂ s t k l x := by
  simp only [pairWeight, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, twist_ofReal_mul]
  ring

omit [NumberField K] in
theorem pairWeight_rotateAt {w₁ w₂ : {w : InfinitePlace K // IsComplex w}} (hne : w₂ ≠ w₁)
    (s t : Bool) (k l : ℕ) (u : Circle) (x : mixedSpace K) :
    pairWeight w₁ w₂ s t k l (rotateAt w₁ u x) = twist s u ^ k * pairWeight w₁ w₂ s t k l x := by
  simp only [pairWeight, rotateAt, ↓reduceIte, hne, twist_mul]
  ring

/-- **The pair weight has mean zero** over `normLeOne K` when `k ≠ 0`: rotating `z_{w₁}` by
`e^{πi/k}` preserves the body and changes the sign of the weight. -/
theorem integral_pairWeight_eq_zero {w₁ w₂ : {w : InfinitePlace K // IsComplex w}}
    (hne : w₂ ≠ w₁) (s t : Bool) {k : ℕ} (hk : k ≠ 0) (l : ℕ) :
    ∫ x in normLeOne K, pairWeight w₁ w₂ s t k l x = 0 :=
  setIntegral_eq_zero_of_comp_eq_mul (measurePreserving_rotateAt w₁ (Circle.exp (Real.pi / k)))
    (measurableSet_normLeOne K) (rotateAt_mem_normLeOne_iff w₁ _)
    (contDiff_pairWeight w₁ w₂ s t k l).continuous.aestronglyMeasurable
    (by rw [twist_exp_pow s hk]; norm_num) (pairWeight_rotateAt hne s t k l _)

theorem exists_lipschitzOnWith_pairWeight (w₁ w₂ : {w : InfinitePlace K // IsComplex w})
    (s t : Bool) (k l : ℕ) : ∃ Lp : NNReal, LipschitzOnWith Lp (pairWeight w₁ w₂ s t k l)
      (normLeOne K) := by
  obtain ⟨R, hR⟩ := (isBounded_normLeOne (K := K)).subset_closedBall 0
  obtain ⟨Lp, hLp⟩ := (contDiff_pairWeight w₁ w₂ s t k l).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  exact ⟨Lp, hLp.mono hR⟩

/-- **Hecke's dictionary for a holomorphic pair weight**: for every `x ≥ 1` the ideal partial sum
of `w` is a fixed combination of `pairWeight`-weighted counts of the points of cosets of a
lattice `L` in the dilates `x^{1/n} • normLeOne K`. -/
structure PairDictionary (w : (Ideal (𝓞 K))⁰ → ℂ) (k l : ℕ) where
  /-- the place of the first factor -/
  w₁ : {w : InfinitePlace K // IsComplex w}
  /-- the place of the second factor -/
  w₂ : {w : InfinitePlace K // IsComplex w}
  ne : w₂ ≠ w₁
  /-- whether Mathlib's embedding at `w₁` is conjugate to the character's -/
  s : Bool
  /-- whether Mathlib's embedding at `w₂` is conjugate to the character's -/
  t : Bool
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
      pairWeight w₁ w₂ s t k l v

/-- **A pair dictionary is a lattice model** of degree `k + l`. -/
noncomputable def PairDictionary.toLatticeModel {w : (Ideal (𝓞 K))⁰ → ℂ} {k l : ℕ}
    (M : PairDictionary w k l) (hk : k ≠ 0) : LatticeModel w (k + l) where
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
  P := pairWeight M.w₁ M.w₂ M.s M.t k l
  continuous := (contDiff_pairWeight _ _ _ _ _ _).continuous
  lipschitzOn := exists_lipschitzOnWith_pairWeight _ _ _ _ _ _
  homogeneous := fun c _ y ↦ pairWeight_smul _ _ _ _ _ _ c y
  integral_eq_zero := integral_pairWeight_eq_zero M.ne M.s M.t hk l
  summatory := M.summatory

/-- **Witness**: the fields of `PairDictionary` are consistent; on a field with two distinct
complex places the zero weight has the empty dictionary. -/
noncomputable def PairDictionary.zero {w₁ w₂ : {w : InfinitePlace K // IsComplex w}}
    (hne : w₂ ≠ w₁) (k l : ℕ) : PairDictionary (K := K) 0 k l where
  w₁ := w₁
  w₂ := w₂
  ne := hne
  s := false
  t := false
  ι := Empty
  ξ := Empty.elim
  a := Empty.elim
  L := mixedEmbedding.integerLattice K
  summatory := fun x _ ↦ by simp

end TauTrack.HodgeRho.PsiCross
