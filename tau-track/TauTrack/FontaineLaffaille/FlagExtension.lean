import TauTrack.FontaineLaffaille.FlagDevissage

/-!
# Extensions of flagged modules are flagged: sub-objects of Fontaine–Laffaille modules

`FlagDevissage` builds a rank-one flag from the bottom: `E` is a strict extension of a rank-one
`M_b(u')` by a flagged `A`. Closing the class under arbitrary extensions `0 → A → E → B → 0`
needs a sub-object of `E` that is not given by the sequence: the pullback `π⁻¹(B')` of the
penultimate step `B' ⊆ B` of the flag of `B`. This file builds it.

* `IsPhiStable E S`, **`subObj E S hS`**: a submodule `S` of a filtered Frobenius module that is
  stable under every `φ_i` is a filtered Frobenius module, with `Fil^i S = S ∩ Fil^i E` and `φ_i`
  restricted (exhaustive because the filtration is a directed union, separated because it sits
  inside `E`'s); `subObjIncl : subObj E S hS ⟶ E`.
* `pullbackSub π ιB = π⁻¹(ιB(B'))` for a strict injection `ιB : B' ⟶ B`, and
  `isPhiStable_pullbackSub`: it is `φ`-stable, since `π x = ιB y` with `x ∈ Fil^i` forces
  `y ∈ Fil^i B'` and `π(φ_i x) = ιB(φ_i y)`.
* `pullbackIncl`, `pullbackProj`, **`IsStrictExact.isStrictExact_pullback`**: for a strict
  `0 → A → E → B → 0`, `0 → A → π⁻¹(B') → B' → 0` is strict exact.
* **`IsStrictExact.isStrictExact_subObjIncl`**: for a strict `0 → B' → B → M_b(u') → 0`,
  `0 → π⁻¹(B') → E → M_b(u') → 0` is strict exact.
* `invOfStrictBijective`, **`HasRankOneFlag.of_strict_bijective`**: a bijective strict morphism
  is an isomorphism, and flags transport along it.
* **`HasRankOneFlag.of_isStrictExact`**: if `0 → A → E → B → 0` is strict exact and `A`, `B`
  have rank-one flags of lengths `m`, `l`, then `E` has one of length `m + l` (induction on the
  flag of `B`, through the pullbacks).
* **`IsStrictExact.exists_comp_eq_of_flag_ends`**: hence `T*` is exact on every strict sequence
  whose ends are flagged; the hypothesis on the middle term in `exists_comp_eq_of_flag` is
  discharged. `HasRankOneFlag.nat_card_hom_cris_of_isStrictExact`: `#T*(E) = p^{m+l}`.

Classical: Fontaine–Laffaille (1982): `MF_tor^{[0, p−2]}` is abelian, its sub-objects are the
`φ`-stable submodules with induced filtration, and the category of objects with a composition
series by rank-one objects is closed under extensions.
-/

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

universe u

/-! ## Sub-objects -/

section sub

variable {W : Type u} [CommRing W] {σ : W →+* W} {ϖ : W}

/-- A submodule stable under every divided Frobenius `φ_i`. -/
def IsPhiStable (E : FilteredFrobeniusModule.{u} σ ϖ) (S : Submodule W E) : Prop :=
  ∀ (i : ℤ) (x : E) (hx : x ∈ E.fil i), x ∈ S → E.phi i ⟨x, hx⟩ ∈ S

variable (E : FilteredFrobeniusModule.{u} σ ϖ) (S : Submodule W E) (hS : IsPhiStable E S)

/-- `Fil^i S = S ∩ Fil^i E`. -/
abbrev subFil (i : ℤ) : Submodule W S := (E.fil i).comap S.subtype

/-- `φ_i` restricted to `S ∩ Fil^i E`, landing in `S`. -/
def subPhi (i : ℤ) : subFil E S i →ₛₗ[σ] S where
  toFun x := ⟨E.phi i ⟨(x : S), x.2⟩, hS i _ x.2 (x : S).2⟩
  map_add' x y := Subtype.ext (by
    show E.phi i ⟨((x + y : subFil E S i) : S), _⟩ = E.phi i ⟨(x : S), _⟩ + E.phi i ⟨(y : S), _⟩
    rw [← map_add]
    rfl)
  map_smul' c x := Subtype.ext (by
    show E.phi i ⟨((c • x : subFil E S i) : S), _⟩ = σ c • E.phi i ⟨(x : S), _⟩
    rw [← map_smulₛₗ]
    rfl)

/-- **The sub-object on a `φ`-stable submodule.** -/
def subObj : FilteredFrobeniusModule.{u} σ ϖ where
  toModuleCat := ModuleCat.of W S
  fil := subFil E S
  fil_antitone _ _ hij := Submodule.comap_mono (E.fil_antitone hij)
  iSup_fil := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    have hx : (x : E) ∈ ⨆ i, E.fil i := E.iSup_fil ▸ Submodule.mem_top
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ E.fil_antitone.directed_le).1 hx
    exact Submodule.mem_iSup_of_mem (p := subFil E S) i hi
  iInf_fil := by
    rw [← Submodule.comap_iInf, E.iInf_fil, Submodule.comap_bot, Submodule.ker_subtype]
  phi := subPhi E S hS
  phi_succ i x hx := Subtype.ext (E.phi_succ i (x : E) hx)

/-- The underlying element of `E`. -/
abbrev subVal {E : FilteredFrobeniusModule.{u} σ ϖ} {S : Submodule W E} {hS : IsPhiStable E S}
    (x : subObj E S hS) : E :=
  S.subtype x

theorem subVal_mem (x : subObj E S hS) : subVal x ∈ S := (show S from x).2

/-- An element of `S` as an element of the sub-object. -/
abbrev subMk (x : E) (hx : x ∈ S) : subObj E S hS := (⟨x, hx⟩ : S)

theorem subVal_injective : Function.Injective (subVal (E := E) (S := S) (hS := hS)) :=
  S.subtype_injective

theorem mem_subObj_fil {i : ℤ} {x : subObj E S hS} :
    x ∈ (subObj E S hS).fil i ↔ subVal x ∈ E.fil i :=
  Iff.rfl

theorem subVal_phi (i : ℤ) (x : subObj E S hS) (hx : x ∈ (subObj E S hS).fil i) :
    subVal ((subObj E S hS).phi i ⟨x, hx⟩) = E.phi i ⟨subVal x, hx⟩ := rfl

/-- The inclusion `S ⟶ E`. -/
def subObjIncl : subObj E S hS ⟶ E where
  hom := S.subtype
  map_fil _ _ hx := hx
  hom_phi _ _ _ := rfl

theorem subObjIncl_hom_apply (x : subObj E S hS) : (subObjIncl E S hS).hom x = subVal x := rfl

end sub

/-! ## The pullback of a strict sub of the quotient -/

section pullback

variable {W : Type u} [CommRing W]

theorem apply_ofInjective_symm {M N : Type*} [AddCommGroup M] [Module W M] [AddCommGroup N]
    [Module W N] (f : M →ₗ[W] N) (hf : Function.Injective f) (z : LinearMap.range f) :
    f ((LinearEquiv.ofInjective f hf).symm z) = z := by
  have h := LinearEquiv.ofInjective_apply f (h := hf) ((LinearEquiv.ofInjective f hf).symm z)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

variable {A E B B' : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
  {ι : A ⟶ E} {π : E ⟶ B} {ιB : B' ⟶ B}

/-- `π⁻¹(ιB(B'))`. -/
def pullbackSub (π : E ⟶ B) (ιB : B' ⟶ B) : Submodule W E :=
  (LinearMap.range ιB.hom).comap π.hom

/-- `π⁻¹(ιB(B'))` is `φ`-stable when `ιB` is strict: `π x = ιB y` with `x ∈ Fil^i` gives
`y ∈ Fil^i B'` and `π(φ_i x) = ιB(φ_i y)`. -/
theorem isPhiStable_pullbackSub (π : E ⟶ B) (ιB : B' ⟶ B)
    (hs : ∀ i y, ιB.hom y ∈ B.fil i → y ∈ B'.fil i) : IsPhiStable E (pullbackSub π ιB) := by
  rintro i x hx ⟨y, hy⟩
  have hyf : y ∈ B'.fil i := hs i y (hy ▸ π.map_fil i hx)
  refine ⟨B'.phi i ⟨y, hyf⟩, ?_⟩
  show ιB.hom (B'.phi i ⟨y, hyf⟩) = π.hom (E.phi i ⟨x, hx⟩)
  rw [ιB.hom_phi, π.hom_phi]
  congr 1
  exact Subtype.ext hy

variable (hι : ∀ i y, ιB.hom y ∈ B.fil i → y ∈ B'.fil i) (hιB : Function.Injective ιB.hom)

/-- `π` on `π⁻¹(ιB(B'))`, read in `B'` as a linear map. -/
noncomputable def pullbackProjₗ (π : E ⟶ B) (ιB : B' ⟶ B)
    (hι : ∀ i y, ιB.hom y ∈ B.fil i → y ∈ B'.fil i) (hιB : Function.Injective ιB.hom) :
    (subObj E (pullbackSub π ιB) (isPhiStable_pullbackSub π ιB hι)).toModuleCat →ₗ[W] B' :=
  (LinearEquiv.ofInjective ιB.hom hιB).symm.toLinearMap.comp (π.hom.restrict fun _ hx ↦ hx)

theorem ιB_pullbackProjₗ (x : subObj E (pullbackSub π ιB) (isPhiStable_pullbackSub π ιB hι)) :
    ιB.hom (pullbackProjₗ π ιB hι hιB x) = π.hom (subVal x) :=
  apply_ofInjective_symm ιB.hom hιB _

/-- `π` on `π⁻¹(ιB(B'))`, read in `B'`. -/
noncomputable def pullbackProj (π : E ⟶ B) (ιB : B' ⟶ B)
    (hι : ∀ i y, ιB.hom y ∈ B.fil i → y ∈ B'.fil i) (hιB : Function.Injective ιB.hom) :
    subObj E (pullbackSub π ιB) (isPhiStable_pullbackSub π ιB hι) ⟶ B' where
  hom := pullbackProjₗ π ιB hι hιB
  map_fil i x hx := hι i _ ((ιB_pullbackProjₗ hι hιB x).symm ▸ π.map_fil i hx)
  hom_phi i x hx := hιB (by
    rw [ιB_pullbackProjₗ, ιB.hom_phi, subVal_phi]
    refine (π.hom_phi i (subVal x) hx).trans ?_
    congr 1
    exact Subtype.ext (ιB_pullbackProjₗ hι hιB x).symm)

theorem ιB_pullbackProj (x : subObj E (pullbackSub π ιB) (isPhiStable_pullbackSub π ιB hι)) :
    ιB.hom ((pullbackProj π ιB hι hιB).hom x) = π.hom (subVal x) :=
  ιB_pullbackProjₗ hι hιB x

/-- `ι` lands in `π⁻¹(ιB(B'))`. -/
def pullbackIncl (h : IsStrictExact ι π) :
    A ⟶ subObj E (pullbackSub π ιB) (isPhiStable_pullbackSub π ιB hι) where
  hom := LinearMap.codRestrict _ ι.hom fun t ↦ ⟨0, by
    rw [map_zero]
    exact (h.comp_eq_zero t).symm⟩
  map_fil i _ ht := ι.map_fil i ht
  hom_phi i t ht := Subtype.ext (ι.hom_phi i t ht)

theorem subVal_pullbackIncl (h : IsStrictExact ι π) (t : A) :
    subVal ((pullbackIncl hι h).hom t) = ι.hom t := rfl

/-- **`0 → A → π⁻¹(B') → B' → 0` is strict exact.** -/
theorem IsStrictExact.isStrictExact_pullback (h : IsStrictExact ι π) :
    IsStrictExact (pullbackIncl hι h) (pullbackProj π ιB hι hιB) where
  injective _ _ e := h.injective (congrArg subVal e)
  comp_eq_zero t := hιB (by
    rw [ιB_pullbackProj, subVal_pullbackIncl, map_zero]
    exact h.comp_eq_zero t)
  exact x hx := by
    have h0 : π.hom (subVal x) = 0 := by
      rw [← ιB_pullbackProj hι hιB x, hx, map_zero]
    obtain ⟨t, ht⟩ := h.exact _ h0
    exact ⟨t, subVal_injective _ _ _ ht⟩
  fil_sub i t ht := h.fil_sub i t ht
  fil_quot i y hy := by
    obtain ⟨x, hx, hxy⟩ := h.fil_quot i (ιB.hom y) (ιB.map_fil i hy)
    refine ⟨subMk E _ _ x ⟨y, hxy.symm⟩, hx, hιB ?_⟩
    rw [ιB_pullbackProj]
    exact hxy

/-- **`0 → π⁻¹(B') → E → C → 0` is strict exact** for a strict `0 → B' → B → C → 0` (with
`C = M_b(u')` in the application). -/
theorem IsStrictExact.isStrictExact_subObjIncl {C : FilteredFrobeniusModule.{u} (RingHom.id W)
    (0 : W)} {πB : B ⟶ C} (h : IsStrictExact ι π) (hB : IsStrictExact ιB πB) :
    IsStrictExact (subObjIncl E (pullbackSub π ιB)
      (isPhiStable_pullbackSub π ιB hB.fil_sub)) (π ≫ πB) where
  injective := subVal_injective _ _ _
  comp_eq_zero x := by
    obtain ⟨y, hy⟩ := subVal_mem _ _ _ x
    show πB.hom (π.hom (subVal x)) = 0
    rw [← hy]
    exact hB.comp_eq_zero y
  exact x hx := by
    obtain ⟨y, hy⟩ := hB.exact (π.hom x) hx
    exact ⟨subMk E _ _ x ⟨y, hy⟩, rfl⟩
  fil_sub _ _ ht := ht
  fil_quot i v hv := by
    obtain ⟨y, hy, hyv⟩ := hB.fil_quot i v hv
    obtain ⟨x, hx, hxy⟩ := h.fil_quot i y hy
    refine ⟨x, hx, ?_⟩
    show πB.hom (π.hom x) = v
    rw [hxy, hyv]

end pullback

/-! ## Strict bijections -/

section iso

variable {W : Type u} [CommRing W] {A E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}

theorem apply_ofBijective_symm (f : A ⟶ E) (hf : Function.Bijective f.hom) (y : E) :
    f.hom ((LinearEquiv.ofBijective f.hom hf).symm y) = y := by
  have h := (LinearEquiv.ofBijective f.hom hf).apply_symm_apply y
  rwa [LinearEquiv.ofBijective_apply] at h

/-- **A bijective strict morphism has an inverse morphism.** -/
noncomputable def invOfStrictBijective (f : A ⟶ E) (hf : Function.Bijective f.hom)
    (hs : ∀ i t, f.hom t ∈ E.fil i → t ∈ A.fil i) : E ⟶ A where
  hom := (LinearEquiv.ofBijective f.hom hf).symm.toLinearMap
  map_fil i y hy := hs i _ ((apply_ofBijective_symm f hf y).symm ▸ hy)
  hom_phi i y hy := hf.1 (by
    refine (apply_ofBijective_symm f hf _).trans (Eq.symm ?_)
    refine (f.hom_phi i _ _).trans ?_
    congr 1
    exact Subtype.ext (apply_ofBijective_symm f hf y))

theorem invOfStrictBijective_apply (f : A ⟶ E) (hf : Function.Bijective f.hom)
    (hs : ∀ i t, f.hom t ∈ E.fil i → t ∈ A.fil i) (y : E) :
    f.hom ((invOfStrictBijective f hf hs).hom y) = y :=
  apply_ofBijective_symm f hf y

theorem invOfStrictBijective_apply_self (f : A ⟶ E) (hf : Function.Bijective f.hom)
    (hs : ∀ i t, f.hom t ∈ E.fil i → t ∈ A.fil i) (t : A) :
    (invOfStrictBijective f hf hs).hom (f.hom t) = t :=
  hf.1 (invOfStrictBijective_apply f hf hs _)

/-- Transporting a strict sequence along a strict bijection `f : A → E` of its middle term. -/
theorem IsStrictExact.comp_strictBijective {A' C : FilteredFrobeniusModule.{u} (RingHom.id W)
    (0 : W)} {ι : A' ⟶ A} {π : A ⟶ C} (h : IsStrictExact ι π) (f : A ⟶ E)
    (hf : Function.Bijective f.hom) (hs : ∀ i t, f.hom t ∈ E.fil i → t ∈ A.fil i) :
    IsStrictExact (ι ≫ f) (invOfStrictBijective f hf hs ≫ π) where
  injective := hf.1.comp h.injective
  comp_eq_zero t := by
    show π.hom ((invOfStrictBijective f hf hs).hom (f.hom (ι.hom t))) = 0
    rw [invOfStrictBijective_apply_self]
    exact h.comp_eq_zero t
  exact x hx := by
    obtain ⟨t, ht⟩ := h.exact _ hx
    refine ⟨t, ?_⟩
    show f.hom (ι.hom t) = x
    rw [ht, invOfStrictBijective_apply]
  fil_sub i t ht := h.fil_sub i t (hs i _ ht)
  fil_quot i y hy := by
    obtain ⟨a, ha, hay⟩ := h.fil_quot i y hy
    refine ⟨f.hom a, f.map_fil i ha, ?_⟩
    show π.hom ((invOfStrictBijective f hf hs).hom (f.hom a)) = y
    rw [invOfStrictBijective_apply_self, hay]

end iso

/-! ## Closure under extensions -/

section closure

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Flags transport along strict bijections.** -/
theorem HasRankOneFlag.of_strict_bijective
    {A E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {n : ℕ}
    (hA : HasRankOneFlag A n) (f : A ⟶ E) (hf : Function.Bijective f.hom)
    (hs : ∀ i t, f.hom t ∈ E.fil i → t ∈ A.fil i) : HasRankOneFlag E n := by
  cases hA with
  | zero h0 =>
    refine HasRankOneFlag.zero ⟨fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hf.2 x
    obtain ⟨b, rfl⟩ := hf.2 y
    rw [Subsingleton.elim a b]
  | succ hb hu' ι π h hA' =>
    exact HasRankOneFlag.succ hb hu' (ι ≫ f) (invOfStrictBijective f hf hs ≫ π)
      (h.comp_strictBijective f hf hs) hA'

/-- **An extension of flagged modules is flagged**: for a strict `0 → A → E → B → 0` with rank-one
flags of lengths `m` on `A` and `l` on `B`, `E` has one of length `m + l`. Induction on the flag
of `B`: if `0 → B' → B → M_b(u') → 0` is its last step, `π⁻¹(B') ⊆ E` is an extension of `B'` by
`A` (`isStrictExact_pullback`), and `E` is an extension of `M_b(u')` by it
(`isStrictExact_subObjIncl`). -/
theorem HasRankOneFlag.of_isStrictExact
    {A B : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {m l : ℕ}
    (hA : HasRankOneFlag A m) (hB : HasRankOneFlag B l) :
    ∀ {E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {ι : A ⟶ E}
      {π : E ⟶ B}, IsStrictExact ι π → HasRankOneFlag E (m + l) := by
  induction hB with
  | zero h0 =>
    intro E ι π h
    exact hA.of_strict_bijective ι ⟨h.injective, fun x ↦ h.exact x (Subsingleton.elim _ _)⟩
      h.fil_sub
  | succ hb hu' ιB πB hB _ ih =>
    intro E ι π h
    exact HasRankOneFlag.succ hb hu' _ _ (h.isStrictExact_subObjIncl hB)
      (ih (h.isStrictExact_pullback hB.fil_sub hB.injective))

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))

/-- **`#T*(E) = p^{m+l}`** for an extension of flagged modules. -/
theorem HasRankOneFlag.nat_card_hom_cris_of_isStrictExact
    {A E B : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {ι : A ⟶ E}
    {π : E ⟶ B} (h : IsStrictExact ι π) {m l : ℕ} (hA : HasRankOneFlag A m)
    (hB : HasRankOneFlag B l) : Nat.card (E ⟶ crisPeriod hϖ) = p ^ (m + l) :=
  (hA.of_isStrictExact hB h).nat_card_hom_cris hϖ

/-- **`T*` is exact on strict sequences with flagged ends**: restriction `T*(E) → T*(A)` is onto
(`exists_comp_eq_of_flag`, its hypothesis on `E` now a theorem). -/
theorem IsStrictExact.exists_comp_eq_of_flag_ends
    {A E B : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {ι : A ⟶ E}
    {π : E ⟶ B} (h : IsStrictExact ι π) {m l : ℕ} (hA : HasRankOneFlag A m)
    (hB : HasRankOneFlag B l) (g : A ⟶ crisPeriod hϖ) : ∃ f : E ⟶ crisPeriod hϖ, ι ≫ f = g :=
  h.exists_comp_eq_of_flag hϖ hA (hA.of_isStrictExact hB h) hB g

end closure

end TauTrack.FontaineLaffaille
