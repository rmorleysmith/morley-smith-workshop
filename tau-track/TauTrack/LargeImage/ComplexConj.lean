module

public import TauTrack.LargeImage.QuadraticImage
public import TauTrack.Kolyvagin.RhoBar
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Complex conjugation in `G_ℚ`

For an embedding `j : ℚˢ → ℂ`, complex conjugation preserves `j(ℚˢ)`, since `ℚˢ/ℚ` is normal, and
so defines `τ ∈ G_ℚ` with `j ∘ τ = conj ∘ j` (`exists_complexConj`, Mathlib's
`AlgEquiv.restrictNormal`). Every such `τ`:

* has `τ * τ = 1` (`complexConj_mul_self`);
* moves the image of every totally imaginary number field `K`: otherwise `j ∘ σ₀` would be a real
  embedding of `K` (`complexConj_not_mem_fixingSubgroup`);
* inverts roots of unity, `|ζ| = 1` (`complexConj_apply_eq_inv`), so `ω(τ) = −1`;
* acts on `E[p]`, `p` odd, as no scalar `δ` with `δ² = 1` (`complexConj_ne_smul`): by
  `det ρ̄ = ω` (`det_galRep`) its determinant is `−1`, while `det(δ · 1) = δ² = 1`.

An embedding exists (`exists_complexConj_embedding`), so all hypotheses on `τ` are witnessed.

These are the hypotheses on `τ` in Kolyvagin's step C (lane E): `τ² = 1`, `τ ∉ G_K`, and `τ` neither
`1` nor `−1` on `E[p]`. The scalar `δ • P` uses `TauTrack.Kolyvagin.torsionCoeffModule`.
-/

@[expose] public section

open TauCeti WeierstrassCurve NumberField ComplexConjugate

namespace TauTrack.LargeImage

local notation "Qbar" => AlgebraicClosure ℚ

/-- **An embedding `ℚˢ → ℂ`**: `ℚˢ` is algebraic over `ℚ` and `ℂ` is algebraically closed. -/
theorem exists_complexConj_embedding : Nonempty (SeparableClosure ℚ →ₐ[ℚ] ℂ) :=
  ⟨IsAlgClosed.lift⟩

/-- **Complex conjugation through `j`** is an element `τ` of `G_ℚ`: `j(ℚˢ)` is stable under
conjugation because `ℚˢ/ℚ` is normal. -/
theorem exists_complexConj (j : SeparableClosure ℚ →ₐ[ℚ] ℂ) :
    ∃ τ : AbsoluteGaloisGroup ℚ, ∀ x, j (τ x) = starRingEnd ℂ (j x) := by
  let : Algebra (SeparableClosure ℚ) ℂ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ (SeparableClosure ℚ) ℂ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  exact ⟨(Complex.conjAe.restrictScalars ℚ).restrictNormal (SeparableClosure ℚ),
    fun x ↦ (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes (SeparableClosure ℚ) x⟩

variable {j : SeparableClosure ℚ →ₐ[ℚ] ℂ} {τ : AbsoluteGaloisGroup ℚ}

/-- **`τ² = 1`**. -/
theorem complexConj_mul_self (hτ : ∀ x, j (τ x) = starRingEnd ℂ (j x)) : τ * τ = 1 := by
  have hj : Function.Injective j := j.toRingHom.injective
  exact AlgEquiv.ext fun x ↦ hj (by
    rw [AlgEquiv.mul_apply, hτ, hτ, Complex.conj_conj, AlgEquiv.one_apply])

/-- **`τ` moves a totally imaginary `K`**: if `τ` fixed `σ₀(K)`, then `j ∘ σ₀` would be a real
embedding of `K`. -/
theorem complexConj_not_mem_fixingSubgroup (hτ : ∀ x, j (τ x) = starRingEnd ℂ (j x))
    {K : Type*} [Field K] [NumberField K] (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hK : ∀ w : NumberField.InfinitePlace K, w.IsComplex) :
    τ ∉ σ₀.fieldRange.fixingSubgroup := by
  intro hmem
  set φ : K →+* ℂ := (j.comp σ₀).toRingHom
  have hφ : ComplexEmbedding.IsReal φ := by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq]
    have hx : τ (σ₀ x) = σ₀ x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem _ ⟨x, rfl⟩
    change starRingEnd ℂ (j (σ₀ x)) = j (σ₀ x)
    rw [← hτ, hx]
  exact InfinitePlace.not_isReal_iff_isComplex.2 (hK (InfinitePlace.mk φ))
    (InfinitePlace.isReal_mk_iff.2 hφ)

/-- **`τ` inverts roots of unity**, which have absolute value 1. -/
theorem complexConj_apply_eq_inv (hτ : ∀ x, j (τ x) = starRingEnd ℂ (j x)) {n : ℕ} (hn : n ≠ 0)
    {ζ : SeparableClosure ℚ} (hζ : ζ ^ n = 1) : τ ζ = ζ⁻¹ := by
  have hj : Function.Injective j := j.toRingHom.injective
  refine hj ?_
  rw [hτ, map_inv₀, Complex.inv_eq_conj
    (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) hn)]

/-- **`τ` is no scalar `δ` with `δ² = 1` on `E[p]`**, `p` odd: its determinant is `ω(τ) = −1`, while
`det(δ · 1) = δ² = 1`. -/
theorem complexConj_ne_smul (hτ : ∀ x, j (τ x) = starRingEnd ℂ (j x)) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (δ : ZMod p) (hδ : δ * δ = 1) :
    ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P := by
  by_contra! h
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set τ₀ : Gal(Qbar/ℚ) := (absoluteGaloisGroupRestrictEquiv ℚ).symm τ
  have hτ₀ : absoluteGaloisGroupRestrictEquiv ℚ τ₀ = τ := ContinuousMulEquiv.apply_symm_apply _ _
  have hω : ((omegaG p τ₀ : (ZMod p)ˣ) : ZMod p) = -1 := by
    rw [omegaG_eq_of (p := p) τ₀ (p - 1) fun ζ hζ ↦ ?_, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hp0),
      ZMod.natCast_self, Nat.cast_one, zero_sub]
    set ζ' : SeparableClosure ℚ :=
      ⟨ζ, mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable ℚ ζ)⟩
    have hζ' : ζ' ^ p = 1 := Subtype.ext (by simpa [ζ'] using hζ)
    have e : τ₀ ζ = ((τ ζ' : SeparableClosure ℚ) : Qbar) := by
      rw [← hτ₀, coe_absoluteGaloisGroupRestrictEquiv_apply]
    rw [e, complexConj_apply_eq_inv hτ hp0 hζ', IntermediateField.coe_inv]
    exact (eq_inv_of_mul_eq_one_left (by rw [pow_sub_one_mul hp0, hζ])).symm
  have hlin : (galRep W p τ₀ : torsQ W p →ₗ[ZMod p] torsQ W p) = δ • LinearMap.id := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨P, rfl⟩ := (sepTorsEquiv W p).surjective y
    rw [LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe, ← sepTorsEquiv_smul, hτ₀,
      h, ZMod.map_smul (sepTorsEquiv W p)]
  have h2 : Module.finrank (ZMod p) (torsQ W p) = 2 := by
    classical
    obtain ⟨b⟩ := nonempty_basis_torsionBy (W⁄Qbar) p (Nat.cast_ne_zero.2 hp0)
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdet : ((LinearEquiv.det (galRep W p τ₀) : (ZMod p)ˣ) : ZMod p) = δ * δ := by
    rw [LinearEquiv.coe_det, hlin, LinearMap.det_smul, LinearMap.det_id, h2, mul_one, sq]
  rw [det_galRep, hω, hδ] at hdet
  exact two_ne_zero_zmod hp (by linear_combination -hdet)

end TauTrack.LargeImage
