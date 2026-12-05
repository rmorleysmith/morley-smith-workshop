import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.Primitive
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Low-degree cobar complex: `Ext¹` between one-dimensional comodules

S73 (`docs/S73-PLAN.md` §8.8), round 4. For grouplike elements `g, h` of an `R`-coalgebra `C`,
the one-dimensional right comodules `R_g`, `R_h` (coaction `1 ↦ 1 ⊗ g`) have the cobar complex

  `R --d⁰--> C --d¹--> C ⊗ C`,  `d⁰ r = r • (g − h)`,  `d¹ x = g ⊗ x − Δ x + x ⊗ h`.

* `cobarD1_comp_cobarD0`: `d¹ ∘ d⁰ = 0` (this is where `g` and `h` grouplike is used).
* `ker_cobarD1`: the 1-cocycles are Mathlib's `(g, h)`-skew-primitive elements.
* `sub_mem_skewPrimitive`: `g − h` is `(g, h)`-skew-primitive.
* `Ext1 R g h`: the cocycles modulo `R ∙ (g − h)`. An extension `0 → R_g → E → R_h → 0` with
  basis `e₁ ∈ R_g`, `e₂ ↦ 1` has coaction `e₂ ↦ e₂ ⊗ h + e₁ ⊗ a`, coassociativity says exactly
  that `a` is `(g, h)`-skew-primitive, and changing `e₂` to `e₂ + r e₁` changes `a` by
  `r • (g − h)`. So `Ext1 R g h` is `Ext¹_C(R_h, R_g)`, the TODO of Mathlib's
  `Mathlib/RingTheory/Coalgebra/Primitive.lean`.
* `Ext1.map`: a coalgebra map `f : C → D` with `f g = g'`, `f h = h'` induces
  `Ext1 R g h → Ext1 R g' h'` (corestriction of comodules). For `C = 𝒪(G)` and a group map
  `G' → G`, this is restriction `H¹(G) → H¹(G')` (`TauTrack/S73/GroupExt.lean`).
* `ext1OneEquiv`: in a bialgebra, `g = h = 1` gives `g − h = 0`, so
  `Ext¹(R, R) ≅ Prim(B)`, the primitive elements.

Credits: the cobar construction (Adams 1956; Eilenberg–Moore), comodule `Ext` and its
computation by skew-primitives (Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, §1.9 and
§4, from memory); Mathlib's skew-primitive and grouplike API (Hawkins).
-/

namespace TauTrack.S73.CobarExt

open TensorProduct Coalgebra

noncomputable section

section Coalgebra

variable (R : Type*) [CommRing R] {C : Type*} [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- The cobar differential `d⁰ : R → C`, `r ↦ r • (g − h)`. -/
def cobarD0 (g h : C) : R →ₗ[R] C := LinearMap.toSpanSingleton R C (g - h)

omit [Coalgebra R C] in
@[simp]
theorem cobarD0_apply (g h : C) (r : R) : cobarD0 R g h r = r • (g - h) := rfl

/-- The cobar differential `d¹ : C → C ⊗ C`, `x ↦ g ⊗ x − Δ x + x ⊗ h`. -/
def cobarD1 (g h : C) : C →ₗ[R] C ⊗[R] C :=
  TensorProduct.mk R C C g - comul + (TensorProduct.mk R C C).flip h

@[simp]
theorem cobarD1_apply (g h x : C) :
    cobarD1 R g h x = g ⊗ₜ[R] x - comul x + x ⊗ₜ[R] h := rfl

variable {R}

/-- **`d¹ ∘ d⁰ = 0`** for grouplike `g`, `h`. -/
theorem cobarD1_comp_cobarD0 {g h : C} (hg : IsGroupLikeElem R g) (hh : IsGroupLikeElem R h) :
    cobarD1 R g h ∘ₗ cobarD0 R g h = 0 := by
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, cobarD0_apply, one_smul, cobarD1_apply, map_sub,
    hg.comul_eq_tmul_self, hh.comul_eq_tmul_self, LinearMap.zero_apply]
  abel

/-- **The 1-cocycles are the skew-primitive elements.** -/
theorem ker_cobarD1 {g h : C} (hg : counit (R := R) g = 1) (hh : counit (R := R) h = 1) :
    LinearMap.ker (cobarD1 R g h) = skewPrimitive R g h := by
  ext x
  rw [LinearMap.mem_ker, cobarD1_apply, mem_skewPrimitive,
    isSkewPrimitiveElem_iff_comul_eq_tmul_add_tmul hg hh, sub_add_eq_add_sub, sub_eq_zero,
    eq_comm]

omit [Coalgebra R C] in
/-- The 1-coboundaries are the multiples of `g − h`. -/
theorem range_cobarD0 (g h : C) : LinearMap.range (cobarD0 R g h) = R ∙ (g - h) :=
  LinearMap.range_toSpanSingleton _

/-- **`g − h` is `(g, h)`-skew-primitive** (first half of the TODO in Mathlib's
`Coalgebra/Primitive.lean`). -/
theorem sub_mem_skewPrimitive {g h : C} (hg : IsGroupLikeElem R g) (hh : IsGroupLikeElem R h) :
    g - h ∈ skewPrimitive R g h := by
  rw [← ker_cobarD1 hg.counit_eq_one hh.counit_eq_one, LinearMap.mem_ker]
  simpa using LinearMap.congr_fun (cobarD1_comp_cobarD0 hg hh) 1

variable (R) in
/-- The 1-coboundaries inside the 1-cocycles. -/
def boundaries (g h : C) : Submodule R (skewPrimitive R g h) :=
  (R ∙ (g - h)).comap (skewPrimitive R g h).subtype

theorem mem_boundaries {g h : C} (x : skewPrimitive R g h) :
    x ∈ boundaries R g h ↔ ∃ r : R, r • (g - h) = x := by
  rw [boundaries, Submodule.mem_comap, Submodule.mem_span_singleton]
  rfl

variable (R) in
/-- **`Ext¹_C(R_h, R_g)`** by the cobar complex: `(g, h)`-skew-primitives modulo
`R ∙ (g − h)`. -/
abbrev Ext1 (g h : C) : Type _ := skewPrimitive R g h ⧸ boundaries R g h

/-- The class of a cocycle. -/
abbrev Ext1.mk {g h : C} : skewPrimitive R g h →ₗ[R] Ext1 R g h := (boundaries R g h).mkQ

theorem Ext1.mk_eq_zero_iff {g h : C} (x : skewPrimitive R g h) :
    Ext1.mk x = 0 ↔ ∃ r : R, r • (g - h) = x := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_boundaries]

variable {D : Type*} [AddCommGroup D] [Module R D] [Coalgebra R D]

/-- A coalgebra map on cocycles. -/
def skewMap (f : C →ₗc[R] D) {g h : C} {g' h' : D} (hg : f g = g') (hh : f h = h') :
    skewPrimitive R g h →ₗ[R] skewPrimitive R g' h' :=
  (f : C →ₗ[R] D).restrict fun x hx => by
    subst hg hh
    exact IsSkewPrimitiveElem.map f hx

@[simp]
theorem coe_skewMap (f : C →ₗc[R] D) {g h : C} {g' h' : D} (hg : f g = g') (hh : f h = h')
    (x : skewPrimitive R g h) : (skewMap f hg hh x : D) = f x := rfl

/-- **Functoriality of `Ext¹`** along a coalgebra map `f` with `f g = g'`, `f h = h'`. -/
def Ext1.map (f : C →ₗc[R] D) {g h : C} {g' h' : D} (hg : f g = g') (hh : f h = h') :
    Ext1 R g h →ₗ[R] Ext1 R g' h' :=
  (boundaries R g h).mapQ (boundaries R g' h') (skewMap f hg hh) fun x hx => by
    rw [Submodule.mem_comap, mem_boundaries] at *
    obtain ⟨r, hr⟩ := hx
    refine ⟨r, ?_⟩
    rw [coe_skewMap, ← hr, map_smul, map_sub, ← hg, ← hh]

@[simp]
theorem Ext1.map_mk (f : C →ₗc[R] D) {g h : C} {g' h' : D} (hg : f g = g') (hh : f h = h')
    (x : skewPrimitive R g h) : Ext1.map f hg hh (Ext1.mk x) = Ext1.mk (skewMap f hg hh x) :=
  rfl

theorem Ext1.map_comp {E : Type*} [AddCommGroup E] [Module R E] [Coalgebra R E]
    (f₂ : D →ₗc[R] E) (f₁ : C →ₗc[R] D) {g h : C} {g' h' : D} {g'' h'' : E}
    (hg : f₁ g = g') (hh : f₁ h = h') (hg' : f₂ g' = g'') (hh' : f₂ h' = h'') :
    Ext1.map (f₂.comp f₁) (by rw [CoalgHom.comp_apply, hg, hg'])
        (by rw [CoalgHom.comp_apply, hh, hh']) =
      Ext1.map f₂ hg' hh' ∘ₗ Ext1.map f₁ hg hh :=
  Submodule.linearMap_qext _ rfl

theorem Ext1.map_id {g h : C} :
    Ext1.map (CoalgHom.id R C) (g' := g) (h' := h) rfl rfl = LinearMap.id :=
  Submodule.linearMap_qext _ rfl

end Coalgebra

section Bialgebra

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Bialgebra R B]

theorem boundaries_one : boundaries R (1 : B) 1 = ⊥ := by
  rw [boundaries, sub_self, Submodule.span_singleton_eq_bot.2 rfl, Submodule.comap_bot,
    Submodule.ker_subtype]

/-- **`Ext¹(R, R)` of a bialgebra is its space of primitive elements.** -/
def ext1OneEquiv : Ext1 R (1 : B) 1 ≃ₗ[R] skewPrimitive R (1 : B) 1 :=
  Submodule.quotEquivOfEqBot _ boundaries_one

@[simp]
theorem ext1OneEquiv_mk (x : skewPrimitive R (1 : B) 1) : ext1OneEquiv (Ext1.mk x) = x :=
  rfl

/-- **Bialgebra maps act on `Ext¹(R, R)`.** -/
abbrev Ext1.mapOne {B' : Type*} [Ring B'] [Bialgebra R B'] (f : B →ₐc[R] B') :
    Ext1 R (1 : B) 1 →ₗ[R] Ext1 R (1 : B') 1 :=
  Ext1.map (f : B →ₗc[R] B') (map_one f) (map_one f)

end Bialgebra

end

end TauTrack.S73.CobarExt
