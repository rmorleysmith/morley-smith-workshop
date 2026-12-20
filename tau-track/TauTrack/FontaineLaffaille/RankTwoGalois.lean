module

public import TauTrack.FontaineLaffaille.RankTwo

/-!
# Fontaine–Laffaille in rank two: the Galois action on `T*` over the crystalline period

`σ ∈ G_{ℚ_p}` acts on `T*(M) = Hom(M, crisPeriod)` by `f ↦ f ≫ crisPeriodGal σ`. Precomposition
commutes with it, so every map `T*` makes out of a morphism of Fontaine–Laffaille modules is
`G_{ℚ_p}`-equivariant.

* **`exists_galois_retraction_of_ker_le_fil`**: FLSplit's splitting read on the Galois side, with
  the realization in Lean. Under exactly the hypotheses of `exists_comp_eq_id_of_ker_le_fil`
  (`q : E ⟶ B` onto a single-jump object, strict in degree `b`, kernel in `Fil^{b+1}`), the map
  `T*(q) : T*(B) → T*(E)` has a `G_{ℚ_p}`-equivariant additive retraction `r` (`f ↦ s ≫ f`), so
  `T*(E) = T*(q)(T*(B)) ⊕ ker r` with both summands `G_{ℚ_p}`-stable. This replaces, for the
  realization `Hom(−, crisPeriod)`, the cited reading "an extension with Galois sub `T*(B)` from a
  crystalline lattice of this shape splits".
* For the extension `0 → M_0(u₀) → M → M_j(u) → 0` of `RankTwo`, on `T*(M)`:
  - `extIncl_comp_gal_of_inertia`: inertia acts trivially on the quotient `T*(M_0(u₀))`;
    `extIncl_comp_gal_of_frob`: a Frobenius lift acts on it by `u₀` (so the quotient is
    `unr(u₀)`);
  - `extProj_comp_gal_of_inertia`: on the sub `T*(M_j(u))` inertia acts by `kummerRed σ π ^ j`,
    which is `ω(σ)^j` (`kummerRed_eq_omega`);
  - **`exists_gal_eq_add_extProj_comp`**: for `σ` in inertia, `σ f − f` lies in the sub: inertia
    acts on `T*(M)` by `(ω^j, *; 0, 1)`, the shape of an extension of `1` by `ω^j`. Whether `*` is
    a non-split class (for `c ≠ 0`) is not proved here.

Classical: Fontaine–Laffaille (1982); for `j = 1` the peu ramifié classes of Serre (1987).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime] {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-! ## FLSplit on the Galois side -/

/-- **FLSplit read through `T* = Hom(−, crisPeriod)`.** Under the hypotheses of
`exists_comp_eq_id_of_ker_le_fil`, `T*(q)` has an additive retraction `r` commuting with every
`σ ∈ G_{ℚ_p}`; then `f = q ≫ r f + (f − q ≫ r f)` splits `T*(E)` into `G_{ℚ_p}`-stable pieces. -/
theorem exists_galois_retraction_of_ker_le_fil
    {E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)}
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Projective (ZMod p) V]
    (ψ : V →ₗ[ZMod p] V) (hψ : Function.Bijective ψ) (b : ℤ)
    (q : E ⟶ concentrated (0 : ZMod p) ψ b)
    (hsurj : ∀ v : V, ∃ x ∈ E.fil b, q.hom x = v)
    (hker : ∀ x : E, q.hom x = 0 → x ∈ E.fil (b + 1)) :
    ∃ r : (E ⟶ crisPeriod hϖ) →+ (concentrated (0 : ZMod p) ψ b ⟶ crisPeriod hϖ),
      (∀ g, r (q ≫ g) = g) ∧
      (∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) f,
        r (f ≫ crisPeriodGal σ hϖ) = r f ≫ crisPeriodGal σ hϖ) ∧
      (∀ f, r (f - q ≫ r f) = 0) := by
  obtain ⟨s, hs⟩ := exists_comp_eq_id_of_ker_le_fil (fun x ↦ zero_smul _ x) ψ hψ b q hsurj hker
  have hr : ∀ g : concentrated (0 : ZMod p) ψ b ⟶ crisPeriod hϖ,
      Preadditive.leftComp (crisPeriod hϖ) s (q ≫ g) = g := fun g ↦ by
    show s ≫ q ≫ g = g
    rw [← Category.assoc, hs, Category.id_comp]
  refine ⟨Preadditive.leftComp (crisPeriod hϖ) s, hr, fun σ f ↦ ?_, fun f ↦ ?_⟩
  · show s ≫ f ≫ crisPeriodGal σ hϖ = (s ≫ f) ≫ crisPeriodGal σ hϖ
    rw [Category.assoc]
  · rw [map_sub, hr, sub_self]

/-! ## The extension `0 → M_0(u₀) → M → M_j(u) → 0` -/

section ext

variable {j : ℕ} (hj1 : 1 ≤ j) {u₀ u c : ZMod p} (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)

/-- Restriction to `M_0(u₀)` is `G_{ℚ_p}`-equivariant. -/
theorem extIncl_comp_gal (f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ) :
    extIncl j hj1 u₀ u c ≫ (f ≫ crisPeriodGal σ hϖ) =
      (extIncl j hj1 u₀ u c ≫ f) ≫ crisPeriodGal σ hϖ :=
  (Category.assoc _ _ _).symm

/-- Inflation from `M_j(u)` is `G_{ℚ_p}`-equivariant. -/
theorem extProj_comp_gal
    (g : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) j ⟶
      crisPeriod hϖ) :
    (extProj j hj1 u₀ u c ≫ g) ≫ crisPeriodGal σ hϖ =
      extProj j hj1 u₀ u c ≫ (g ≫ crisPeriodGal σ hϖ) :=
  Category.assoc _ _ _

/-- **Inertia acts trivially on the quotient `T*(M_0(u₀))`.** -/
theorem extIncl_comp_gal_of_inertia (hσ : σ ∈ inertiaSubgroup ℚ_[p]) (hu₀ : u₀ ≠ 0)
    (f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ) :
    extIncl j hj1 u₀ u c ≫ f ≫ crisPeriodGal σ hϖ = extIncl j hj1 u₀ u c ≫ f := by
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  have h := hom_rankOne_cris_inertia hϖ σ hπ hσ hu₀ (j := 0) (Nat.zero_le _)
    (extIncl j hj1 u₀ u c ≫ f)
  rw [pow_zero, one_smul] at h
  refine hom_ext (LinearMap.ext_ring ?_)
  rw [← Category.assoc]
  exact h

/-- **A Frobenius lift acts on the quotient `T*(M_0(u₀))` by `u₀`.** -/
theorem extIncl_comp_gal_of_frob
    (hfrob : ∀ x : 𝒪[PadicAlgCl p],
      residue 𝒪[PadicAlgCl p] (galInteger σ x) = residue 𝒪[PadicAlgCl p] x ^ p)
    (hu₀ : u₀ ≠ 0) (f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ) :
    (extIncl j hj1 u₀ u c ≫ f ≫ crisPeriodGal σ hϖ).hom 1 =
      u₀ • (extIncl j hj1 u₀ u c ≫ f).hom 1 := by
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  have h := hom_rankOne_cris_frob hϖ σ hπ hfrob hu₀ (j := 0) (Nat.zero_le _)
    (extIncl j hj1 u₀ u c ≫ f)
  rw [pow_zero, one_mul] at h
  rw [← Category.assoc]
  exact h

/-- **Inertia acts on the sub `T*(M_j(u))` by `kummerRed σ π ^ j = ω(σ)^j`**: on the generator
`e_j` of `M`, for morphisms inflated from `M_j(u)`. -/
theorem extProj_comp_gal_of_inertia {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) (hσ : σ ∈ inertiaSubgroup ℚ_[p]) (hu : u ≠ 0)
    (hj : j ≤ p - 2)
    (g : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) j ⟶
      crisPeriod hϖ) :
    ((extProj j hj1 u₀ u c ≫ g) ≫ crisPeriodGal σ hϖ).hom ((0 : ZMod p), (1 : ZMod p)) =
      kummerRed σ π ^ j • (extProj j hj1 u₀ u c ≫ g).hom ((0 : ZMod p), (1 : ZMod p)) :=
  hom_rankOne_cris_inertia hϖ σ hπ hσ hu hj g

/-- **For `σ` in inertia, `σ f − f` lies in the sub `T*(M_j(u))`**: inertia acts on `T*(M)` by
an upper triangular matrix with diagonal `(ω^j, 1)` (`extProj_comp_gal_of_inertia`,
`extIncl_comp_gal_of_inertia`). -/
theorem exists_gal_eq_add_extProj_comp (hσ : σ ∈ inertiaSubgroup ℚ_[p]) (hu₀ : u₀ ≠ 0)
    (f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ) :
    ∃ g : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) j ⟶
        crisPeriod hϖ,
      f ≫ crisPeriodGal σ hϖ = f + extProj j hj1 u₀ u c ≫ g := by
  obtain ⟨g, hg⟩ := (extIncl_comp_eq_zero_iff hj1 (f ≫ crisPeriodGal σ hϖ - f)).1 (by
    rw [Preadditive.comp_sub, extIncl_comp_gal_of_inertia hϖ hj1 σ hσ hu₀ f, sub_self])
  exact ⟨g, by rw [← hg]; abel⟩

end ext

end TauTrack.FontaineLaffaille
