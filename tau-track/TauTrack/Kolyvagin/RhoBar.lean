module

public import TauTrack.Kolyvagin.Surjective
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# The hypothesis "`ρ̄_p` is surjective" and its squares over a quadratic field

**Definition.** For `W` over `ℚ` and a prime `p`, `RhoBarSurjective W p` says that every additive
automorphism of `E(ℚˢ)[p]` is the action of some `σ ∈ G_ℚ`: the mod-`p` representation
`ρ̄_p : G_ℚ → Aut(E[p]) ≅ GL₂(𝔽_p)` is surjective. It is the hypothesis (h2) of Kolyvagin's
theorem in `docs/CS-KOLYVAGIN-K1.md`.

**Theorem** (`exists_smul_eq_sq_of_rhoBarSurjective`). If `ρ̄_p` is surjective and `K` is a
quadratic field, then for every additive automorphism `A` of `E(Kˢ)[p]` the square `A²` is the
action of some `g ∈ G_K`. With `Surjective.lean` this gives, over `K`: an element of `G_K` acting
as `−1` (Sah), irreducibility of `E[p]`, Schur's lemma, and the joint image of two independent
classes.

**Also.** `E(Fˢ)[p]` is a two-dimensional `𝔽_p`-space when `p` is invertible in `F`
(`finrank_torsionCoeff`), with a basis `torsionCoeffBasis`.

## The argument

The two separable closures are identified by an isomorphism `e : ℚˢ ≃ ℚ-alg Kˢ`, which carries
`E(ℚˢ)[p]` onto `E(Kˢ)[p]` equivariantly along `G_K → G_ℚ` (TauCeti's `torsionCoeffBaseChange`).
Transport `A`, realize it by `σ ∈ G_ℚ`, and lift `σ²` to `G_K`: an automorphism of `ℚˢ` lifts to
`G_K` once it fixes the image `F` of `K`, and `σ²` fixes `F` because `σ` restricts to an element of
`Gal(F/ℚ)`, a group of order `2`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti

/-- **`ρ̄_p` is surjective**: every additive automorphism of `E(kˢ)[p]` is the action of an
element of `G_k`. For `k = ℚ` this is the hypothesis (h2) of Kolyvagin's theorem. -/
def RhoBarSurjective {k : Type*} [Field k] (W : WeierstrassCurve k) (p : ℕ) : Prop :=
  ∀ A : W.TorsionCoeff p ≃+ W.TorsionCoeff p,
    ∃ σ : AbsoluteGaloisGroup k, ∀ P : W.TorsionCoeff p, σ • P = A P

section Module

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]

/-- `E(Fˢ)[p]` as an `𝔽_p`-vector space. -/
noncomputable instance torsionCoeffModule : Module (ZMod p) (W.TorsionCoeff p) :=
  AddSubgroup.torsionBy.zmodModule

theorem finrank_torsionCoeff [W.IsElliptic] (hp : IsUnit (p : F)) :
    Module.finrank (ZMod p) (W.TorsionCoeff p) = 2 := by
  have hcard := W.natCard_torsionCoeff hp
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : Finite (W.TorsionCoeff p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : Module.Finite (ZMod p) (W.TorsionCoeff p) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hcard
  exact Nat.pow_right_injective hp1 hcard

/-- A basis of `E(Fˢ)[p]` over `𝔽_p`. -/
noncomputable def torsionCoeffBasis [W.IsElliptic] (hp : IsUnit (p : F)) :
    Module.Basis (Fin 2) (ZMod p) (W.TorsionCoeff p) :=
  have : Finite (W.TorsionCoeff p) :=
    Nat.finite_of_card_ne_zero (by
      rw [W.natCard_torsionCoeff hp]
      exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have : Module.Finite (ZMod p) (W.TorsionCoeff p) := Module.Finite.of_finite
  Module.finBasisOfFinrankEq _ _ (finrank_torsionCoeff W p hp)

end Module

section Quadratic

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsSeparable k K]

theorem isSepClosure_separableClosure : IsSepClosure k (SeparableClosure K) where
  sep_closed := inferInstance
  separable := Algebra.IsSeparable.trans k K _

/-- The canonical embedding `kˢ → Kˢ` is bijective. -/
theorem lift_bijective (τ : SeparableClosure k →ₐ[k] SeparableClosure K) :
    Function.Bijective τ := by
  have := isSepClosure_separableClosure (k := k) (K := K)
  have : Algebra.IsSeparable k (SeparableClosure K) := IsSepClosure.separable
  exact (Normal.toIsAlgebraic.algHom_bijective₂ τ
    (IsSepClosed.lift : SeparableClosure K →ₐ[k] SeparableClosure k)).1

omit [Algebra.IsSeparable k K] in
/-- An element of `G_k` fixing the image of `K` in `kˢ` comes from `G_K`. -/
theorem exists_absoluteGaloisGroupMap_eq (τ : SeparableClosure k →ₐ[k] SeparableClosure K)
    (hτ : Function.Bijective τ) (σ : AbsoluteGaloisGroup k)
    (hσ : ∀ x : K, ∀ y, τ y = algebraMap K _ x → σ y = y) :
    ∃ g : AbsoluteGaloisGroup K, absoluteGaloisGroupMap τ g = σ := by
  let e := AlgEquiv.ofBijective τ hτ
  let f : SeparableClosure K ≃+* SeparableClosure K :=
    e.symm.toRingEquiv.trans (σ.toRingEquiv.trans e.toRingEquiv)
  have hf : ∀ x : K, f (algebraMap K _ x) = algebraMap K _ x := fun x => by
    change e (σ (e.symm (algebraMap K _ x))) = _
    rw [hσ x _ (e.apply_symm_apply _), AlgEquiv.apply_symm_apply]
  refine ⟨AlgEquiv.ofRingEquiv hf, AlgEquiv.ext fun y => hτ.1 ?_⟩
  rw [absoluteGaloisGroupMap_commutes]
  change e (σ (e.symm (e y))) = e (σ y)
  rw [AlgEquiv.symm_apply_apply]

/-- **The square of every `σ ∈ G_k` fixes the image of a quadratic extension.** -/
theorem sq_fixes (hK : Module.finrank k K = 2) (τ : SeparableClosure k →ₐ[k] SeparableClosure K)
    (hτ : Function.Bijective τ) (σ : AbsoluteGaloisGroup k) (x : K) (y : SeparableClosure k)
    (hy : τ y = algebraMap K _ x) : (σ * σ) y = y := by
  let e := AlgEquiv.ofBijective τ hτ
  let φ : K →ₐ[k] SeparableClosure k :=
    e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k K (SeparableClosure K))
  let F : IntermediateField k (SeparableClosure k) := φ.fieldRange
  have hF : Module.finrank k F = 2 := by
    rw [← hK]
    exact (AlgEquiv.ofInjectiveField φ).symm.toLinearEquiv.finrank_eq
  have : Algebra.IsQuadraticExtension k F := ⟨hF⟩
  have : Algebra.IsSeparable k F := Algebra.IsSeparable.of_algHom k K
    ((AlgEquiv.ofInjectiveField φ).symm.toAlgHom.comp (IsScalarTower.toAlgHom k F F))
  have : IsGalois k F := ⟨⟩
  have : FiniteDimensional k F := Module.finite_of_finrank_eq_succ hF
  have hcard : Nat.card (F ≃ₐ[k] F) = 2 := by rw [IsGalois.card_aut_eq_finrank, hF]
  have : Finite (F ≃ₐ[k] F) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hsq : (σ * σ).restrictNormal F = 1 := by
    change AlgEquiv.restrictNormalHom F (σ * σ) = 1
    rw [map_mul, ← sq, ← hcard]
    exact pow_card_eq_one'
  have hyF : y ∈ F := ⟨x, by
    change e.symm (algebraMap K _ x) = y
    rw [← hy]
    exact e.symm_apply_apply y⟩
  have := AlgEquiv.restrictNormal_commutes (σ * σ) F ⟨y, hyF⟩
  rw [hsq] at this
  simpa using this.symm

variable (p : ℕ)

/-- **Squares over a quadratic extension.** If `ρ̄_p` is surjective over `k` and `K/k` is
separable quadratic, the square of every additive automorphism of `E(Kˢ)[p]` is the action of an
element of `G_K`. -/
theorem exists_smul_eq_sq_of_rhoBarSurjective (hK : Module.finrank k K = 2)
    {W : WeierstrassCurve k} (h : RhoBarSurjective W p)
    (A : (W⁄K).TorsionCoeff p ≃+ (W⁄K).TorsionCoeff p) :
    ∃ g : AbsoluteGaloisGroup K, ∀ P, g • P = A (A P) := by
  have := isSepClosure_separableClosure (k := k) (K := K)
  have : Algebra.IsSeparable k (SeparableClosure K) := IsSepClosure.separable
  let τ : SeparableClosure k →ₐ[k] SeparableClosure K := IsSepClosed.lift
  have hτ := lift_bijective τ
  let b : W.TorsionCoeff p ≃+ (W⁄K).TorsionCoeff p :=
    AddEquiv.ofBijective (W.torsionCoeffBaseChange τ p) (W.torsionCoeffBaseChange_bijective p hτ)
  obtain ⟨σ, hσ⟩ := h (b.trans (A.trans b.symm))
  obtain ⟨g, hg⟩ := exists_absoluteGaloisGroupMap_eq τ hτ (σ * σ)
    (fun x y hy => sq_fixes hK τ hτ σ x y hy)
  refine ⟨g, fun P => ?_⟩
  obtain ⟨Q, rfl⟩ := b.surjective P
  have hb : ∀ R, b R = W.torsionCoeffBaseChange τ p R := fun _ => rfl
  rw [hb, ← torsionCoeffBaseChange_smul, hg, mul_smul, hσ, hσ, ← hb]
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

end Quadratic

end TauTrack.Kolyvagin
