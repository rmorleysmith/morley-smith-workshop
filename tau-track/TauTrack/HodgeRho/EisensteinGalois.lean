import TauTrack.HodgeRho.EisensteinHom

/-!
# The Galois twin of `eisCM`, through `Hom.map`

`EisensteinHom.lean` built `eisCM W hζ : CMAction EisInt W`, `ω ↦ [ρ]`, for a root `ζ` of
`X² + X + 1`, with `[ρ](x, y) = (ζx, y)`. Here it is moved along homomorphisms of the base field
with TauCeti's `Hom.map`, the endomorphism-level twin of `tate_eisCM_galois`
(`σ ∘ T_ℓ[α]_ζ = T_ℓ[α]_{σζ} ∘ σ`).

* `rhoIsogeny_map`, `rhoHom_map`, `eisHom_map`, **`eisCM_map`: `[α]_ζ` carried along `f : L →+* L′`
  is `[α]_{f(ζ)}`** on `W.map f`. The isogenies are compared on the pullbacks of `x` and `y`
  (`ζx ↦ f(ζ)x`, `y ↦ y`), which determine them (`CoordinateRing.algHom_ext`).
* `rhoHom_other_root`, `eisHom_other_root`: **the other root gives the conjugate action**,
  `[ρ]_{ζ²} = −1 − [ρ]_ζ` and `[α]_{ζ²} = [ᾱ]_ζ`. On tautological points this is
  `[ζ²]G = −G − [ζ]G` for the generic point `G`.
* **`eisHom_map_galois`: for `W` over `F` and `σ ∈ Gal(L/F)`, `σ([α]_ζ) = [α]_{σζ}`** in
  `End(W⁄L)`, up to the identification `(W⁄L).map σ = W⁄L` (`map_baseChange`); hence
  `eisHom_map_galois_eq` and `eisHom_map_galois_ne`: **`σ` acts on `End(W⁄L) ⊇ ℤ[ρ]` as the
  identity if `σζ = ζ` and as complex conjugation `α ↦ ᾱ` if not**: the rule `galClassRho` that
  `EtaleRho.lean` reads on classes, now on endomorphisms.

Classical: Silverman, *AEC* III.4 (`End(E)`), II.2 and III.10 (`Aut(E) = μ₆` for `j = 0`);
*Advanced Topics*, II.2.2 (`σ([α]) = [σα]` for CM curves).
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine Polynomial QuadraticAlgebra
open scoped WeierstrassCurve

namespace TauTrack.HodgeRho

section BaseChange

variable {L L' : Type*} [Field L] [Field L'] (W : WeierstrassCurve L) [IsJZeroNF W] [W.IsElliptic]
  {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) (f : L →+* L')

/-- `f(ζ)` is again a root of `X² + X + 1`. -/
theorem sq_add_ringHom (hζ : ζ ^ 2 + ζ + 1 = 0) (f : L →+* L') : f ζ ^ 2 + f ζ + 1 = 0 := by
  rw [← map_pow, ← map_add, ← map_one f, ← map_add, hζ, map_zero]

omit [W.IsElliptic] in
/-- **`[ρ]_ζ` carried along `f` is `[ρ]_{f(ζ)}`**, as isogenies. -/
theorem rhoIsogeny_map :
    (rhoIsogeny W hζ).map f = rhoIsogeny (W.map f) (sq_add_ringHom hζ f) := by
  ext1
  apply CoordinateRing.algHom_ext
  · rw [Isogeny.map_pullback, CoordinatePullback.map_of_X, rhoIsogeny_pullback_X,
      rhoIsogeny_pullback_X, map_mul, FunctionField.map_algebraMap, FunctionField.map_genericX]
  · rw [Isogeny.map_pullback, CoordinatePullback.map_root, rhoIsogeny_pullback_root,
      rhoIsogeny_pullback_root, FunctionField.map_genericY]

omit [W.IsElliptic] in
/-- **`[ρ]_ζ` carried along `f` is `[ρ]_{f(ζ)}`.** -/
theorem rhoHom_map : (rhoHom W hζ).map f = rhoHom (W.map f) (sq_add_ringHom hζ f) := by
  rw [rhoHom, Hom.ofIsogeny_map, rhoIsogeny_map]
  rfl

/-- **`[α]_ζ` carried along `f` is `[α]_{f(ζ)}`.** -/
theorem eisHom_map (α : EisInt) :
    (eisHom W hζ α).map f = eisHom (W.map f) (sq_add_ringHom hζ f) α := by
  rw [eisHom_apply, eisHom_apply, Hom.map_add, Hom.map_zsmul, Hom.map_zsmul, Hom.one_def,
    Hom.id_map, rhoHom_map]
  rfl

/-- **The `CMAction` carried along `f`**: `(eisCM_ζ α).map f = eisCM_{f(ζ)} α`. -/
theorem eisCM_map (α : EisInt) :
    (eisCM W hζ α).map f = eisCM (W.map f) (sq_add_ringHom hζ f) α := by
  rw [eisCM_apply, eisCM_apply, eisHom_map]

end BaseChange

/-! ### The other root -/

section OtherRoot

variable {L : Type*} [Field L] (W : WeierstrassCurve L) [IsJZeroNF W] [W.IsElliptic] {ζ : L}
  (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- `ζ² = −1 − ζ` is the other root. -/
theorem other_root_eq (hζ : ζ ^ 2 + ζ + 1 = 0) : (-1 - ζ) ^ 2 + (-1 - ζ) + 1 = 0 := by
  linear_combination hζ

/-- `cubeAut` depends on the root only. -/
theorem cubeAut_congr {K : Type*} [Field K] [DecidableEq K] (V : WeierstrassCurve K)
    [IsJZeroNF V] {ξ ξ' : K} (hξ : ξ ^ 2 + ξ + 1 = 0) (hξ' : ξ' ^ 2 + ξ' + 1 = 0) (e : ξ = ξ') :
    cubeAut V hξ = cubeAut V hξ' := by
  subst e
  rfl

/-- `[ζ²] = −1 − [ζ]` on points: `[ζ²]P + [ζ]P + P = 0`. -/
theorem cubeAut_other_root {K : Type*} [Field K] [DecidableEq K] (V : WeierstrassCurve K)
    [IsJZeroNF V] (h3 : (3 : K) ≠ 0) {ξ : K} (hξ : ξ ^ 2 + ξ + 1 = 0) (P : V.toAffine.Point) :
    cubeAut V (other_root_eq hξ) P = -P - cubeAut V hξ P := by
  have h := cubeAut_cubeAut_add V h3 hξ P
  have e : cubeAut V (other_root_eq hξ) P = cubeAut V hξ (cubeAut V hξ P) := by
    rcases P with _ | ⟨x, y, hP⟩
    · rw [← Point.zero_def, cubeAut_zero, cubeAut_zero, cubeAut_zero]
    · rw [cubeAut_some, cubeAut_some, cubeAut_some, Point.some.injEq]
      exact ⟨by linear_combination (-x) * hξ, rfl⟩
  rw [e, eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
  exact h

/-- **`[ρ]_{ζ²} = −1 − [ρ]_ζ`**, compared on tautological points. -/
theorem rhoHom_other_root : rhoHom W (other_root_eq hζ) = -1 - rhoHom W hζ := by
  classical
  have h3 : (3 : W.toAffine.FunctionField) ≠ 0 := by
    intro h0
    apply three_ne_zero_of_isElliptic W
    apply (algebraMap L W.toAffine.FunctionField).injective
    rw [map_ofNat, h0, map_zero]
  have hid : (Hom.id W.toAffine).tautologicalPoint = genericPoint W.toAffine := by
    rw [Hom.id_def, Hom.tautologicalPoint_ofIsogeny]
    exact CoordinatePullback.tautologicalPoint_id _
  apply Hom.ext_tautologicalPoint
  rw [Hom.tautologicalPoint_sub, Hom.tautologicalPoint_neg, Hom.one_def, hid,
    tautologicalPoint_rhoHom, tautologicalPoint_rhoHom,
    cubeAut_congr _ _ (other_root_eq (sq_add_algebraMap W.toAffine.FunctionField hζ))
      (by rw [map_sub, map_neg, map_one])]
  exact cubeAut_other_root (W⁄W.toAffine.FunctionField) h3 (sq_add_algebraMap _ hζ)
    (genericPoint W.toAffine)

/-- **The other root gives the conjugate action**: `[α]_{ζ²} = [ᾱ]_ζ`. -/
theorem eisHom_other_root (α : EisInt) :
    eisHom W (other_root_eq hζ) α = eisHom W hζ (star α) := by
  rw [eisHom_apply, eisHom_apply, rhoHom_other_root W hζ, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star]
  module

end OtherRoot

/-! ### Galois -/

section Galois

variable {F L : Type*} [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F) [IsJZeroNF W]
  [W.IsElliptic] {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)

omit [IsJZeroNF W] [W.IsElliptic] in
/-- `eisHom` does not depend on how the curve is written, only on the curve. -/
theorem eisHom_heq {K : Type*} [Field K] {V V' : WeierstrassCurve K} [IsJZeroNF V] [IsJZeroNF V']
    [V.IsElliptic] [V'.IsElliptic] (e : V = V') {ξ : K} (hξ : ξ ^ 2 + ξ + 1 = 0) (α : EisInt) :
    HEq (eisHom V hξ α) (eisHom V' hξ α) := by
  subst e
  rfl

/-- **The Galois twin: `σ([α]_ζ) = [α]_{σζ}`** in `End(W⁄L)`, for `σ ∈ Gal(L/F)`, where
`(W⁄L).map σ = W⁄L` because `W` is defined over `F`. -/
theorem eisHom_map_galois (σ : L ≃ₐ[F] L) (α : EisInt) :
    HEq ((eisHom (W⁄L) hζ α).map (σ.toAlgHom : L →+* L))
      (eisHom (W⁄L) (sq_add_ringHom hζ (σ.toAlgHom : L →+* L)) α) := by
  rw [eisHom_map]
  exact eisHom_heq (W.map_baseChange σ.toAlgHom) _ α

/-- **If `σ` fixes `ζ`, it fixes every `[α]`.** -/
theorem eisHom_map_galois_eq (σ : L ≃ₐ[F] L) (hσ : σ ζ = ζ) (α : EisInt) :
    HEq ((eisHom (W⁄L) hζ α).map (σ.toAlgHom : L →+* L)) (eisHom (W⁄L) hζ α) := by
  refine (eisHom_map_galois W hζ σ α).trans ?_
  have e : (σ.toAlgHom : L →+* L) ζ = ζ := hσ
  have : ∀ {ξ : L} (hξ : ξ ^ 2 + ξ + 1 = 0), ξ = ζ →
      HEq (eisHom (W⁄L) hξ α) (eisHom (W⁄L) hζ α) := by
    rintro ξ hξ rfl
    rfl
  exact this _ e

/-- **If `σ` moves `ζ`, it conjugates: `σ([α]) = [ᾱ]`.** -/
theorem eisHom_map_galois_ne (σ : L ≃ₐ[F] L) (hσ : σ ζ ≠ ζ) (α : EisInt) :
    HEq ((eisHom (W⁄L) hζ α).map (σ.toAlgHom : L →+* L)) (eisHom (W⁄L) hζ (star α)) := by
  refine (eisHom_map_galois W hζ σ α).trans ?_
  have hσζ : σ ζ = -1 - ζ := by
    have h1 : (σ ζ - ζ) * (σ ζ + ζ + 1) = 0 := by
      have := sq_add_algEquiv_apply hζ σ
      linear_combination this - hζ
    linear_combination (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hσ)
  have e : (σ.toAlgHom : L →+* L) ζ = -1 - ζ := hσζ
  have : ∀ {ξ : L} (hξ : ξ ^ 2 + ξ + 1 = 0), ξ = -1 - ζ →
      HEq (eisHom (W⁄L) hξ α) (eisHom (W⁄L) hζ (star α)) := by
    rintro ξ hξ rfl
    rw [eisHom_other_root]
  exact this _ e

end Galois

end TauTrack.HodgeRho
