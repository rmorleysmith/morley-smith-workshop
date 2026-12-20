module

public import TauTrack.FontaineLaffaille.RankTwoNonsplit
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic

/-!
# Dévissage in length two: `T*` on every strict extension of rank-one objects

A *strict short exact sequence* `0 → A → E → B → 0` of filtered Frobenius modules over
`(W, id, 0)` (`IsStrictExact`) is exact as modules and on every `Fil^i`. For `A = M_a(u)`,
`B = M_b(u')` (one jump each) a lift `e₂ ∈ Fil^b E` of `1 ∈ B` has `φ_b e₂ = ι(c) + u' e₂`
(`IsStrictExact.exists_lift`); `c` is the extension class.

* **`IsStrictExact.homEquiv`** (the morphism criterion): for every target `X`, morphisms
  `E ⟶ X` are the pairs `(g, y)`, `g : M_a(u) ⟶ X`, `y ∈ Fil^b X` with
  `φ_b y = c · g(1) + u' y`. The key step (`IsStrictExact.mem_fil_parts`): `Fil^i E` splits
  along `ι(A) ⊕ W e₂`, since `e₂ ∈ Fil^b` and `π(Fil^i) = 0` for `i > b`.
* **`IsStrictExact.nat_card_hom_cris`**: on the crystalline period, for jumps `a, b ≤ p − 2`
  and `u, u' ≠ 0`, `#T*(E) = p²`, with no condition on the order of `a` and `b`.
* Exactness of `0 → T*(B) → T*(E) → T*(A) → 0`: `IsStrictExact.comp_injective`,
  **`IsStrictExact.comp_eq_zero_iff`** (any target) and **`IsStrictExact.exists_comp_eq_cris`**
  (restriction is onto on the crystalline period).
* The classification of the extensions: **`IsStrictExact.exists_section_of_lt`** (`b < a`:
  `E` splits), `IsStrictExact.exists_section_of_eq` (`a = b`, `u' − u` a unit: `E` splits),
  **`IsStrictExact.exists_section_iff_of_lt`** (`a < b`: `E` splits iff `c = 0`). So only
  `a < b` (the orientation of `extModule`) and `a = b`, `u = u'` can carry nonzero classes.
* **`IsStrictExact.isoExtModule`**: for `a = 0 < b = j`, `E ≅ extModule j u u' c`, so every such
  extension is one of the models of `RankTwo`.
* `isStrictExact_ext`: the witness, `0 → M_0(u₀) → extModule j u₀ u c → M_j(u) → 0`.

Classical: Fontaine–Laffaille (1982), exactness of `T*` on `MF_tor^{[0, p−2]}` by dévissage.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

universe u

section strict

variable {W : Type u} [CommRing W]

/-- **A strict short exact sequence** `0 → A → E → B → 0` of filtered Frobenius modules over
`(W, id, 0)`: exact as modules and on every `Fil^i` (`ι` and `π` are strict). -/
structure IsStrictExact {A E B : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (ι : A ⟶ E) (π : E ⟶ B) : Prop where
  injective : Function.Injective ι.hom
  comp_eq_zero : ∀ t, π.hom (ι.hom t) = 0
  exact : ∀ x, π.hom x = 0 → ∃ t, ι.hom t = x
  fil_sub : ∀ i t, ι.hom t ∈ E.fil i → t ∈ A.fil i
  fil_quot : ∀ i y, y ∈ B.fil i → ∃ x ∈ E.fil i, π.hom x = y

/-- **The witness**: `0 → M_0(u₀) → extModule j u₀ u c → M_j(u) → 0` is strict exact. -/
theorem isStrictExact_ext {j : ℕ} (hj : 1 ≤ j) (u₀ u c : W) :
    IsStrictExact (extIncl j hj u₀ u c) (extProj j hj u₀ u c) where
  injective _ _ h := congrArg Prod.fst h
  comp_eq_zero _ := rfl
  exact x hx := ⟨x.1, Prod.ext rfl (show (0 : W) = x.2 from hx.symm)⟩
  fil_sub i t ht := by
    rw [mem_concentrated_fil_iff]
    by_cases hi : i ≤ 0
    · exact Or.inl hi
    · right
      by_cases hij : i ≤ j
      · exact (mem_extFil_iff_of_pos (by omega) hij).1 ht
      · exact congrArg Prod.fst ((mem_extFil_iff_of_lt (by omega)).1 ht)
  fil_quot i y hy := by
    refine ⟨((0 : W), y), ?_, rfl⟩
    rcases (mem_concentrated_fil_iff _ _).1 hy with hi | rfl
    · by_cases hi0 : i ≤ 0
      · exact mem_extFil_of_nonpos hi0 _
      · exact (mem_extFil_iff_of_pos (by omega) hi).2 rfl
    · exact zero_mem (extFil j i)

/-- A morphism out of a rank-one object is determined by the image of `1`. -/
theorem rankOne_hom_apply {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} {v : W}
    {k : ℤ} (g : concentrated (0 : W) (v • LinearMap.id : W →ₗ[W] W) k ⟶ X) (w : W) :
    g.hom w = w • g.hom (1 : W) := by
  rw [← map_smul]
  congr 1
  exact (mul_one w).symm

theorem phi_add_of_eq (M : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)) {i : ℤ}
    {x y z : M} (hx : x ∈ M.fil i) (hy : y ∈ M.fil i) (hz : z ∈ M.fil i) (h : x = y + z) :
    M.phi i ⟨x, hx⟩ = M.phi i ⟨y, hy⟩ + M.phi i ⟨z, hz⟩ := by
  subst h
  rw [← map_add]
  rfl

theorem phi_smul_of_mem (M : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)) {i : ℤ}
    (s : W) {y : M} (hy : y ∈ M.fil i) (hsy : s • y ∈ M.fil i) :
    M.phi i ⟨s • y, hsy⟩ = s • M.phi i ⟨y, hy⟩ :=
  (M.phi i).map_smul s ⟨y, hy⟩

variable {A E B : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} {ι : A ⟶ E} {π : E ⟶ B}

theorem IsStrictExact.hom_surjective (h : IsStrictExact ι π) : Function.Surjective π.hom := by
  intro y
  have hy : y ∈ ⨆ i, B.fil i := B.iSup_fil ▸ Submodule.mem_top
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ B.fil_antitone.directed_le).1 hy
  obtain ⟨x, -, hx⟩ := h.fil_quot i y hi
  exact ⟨x, hx⟩

/-- `g ↦ π ≫ g` is injective: `π` is onto. -/
theorem IsStrictExact.comp_injective (h : IsStrictExact ι π)
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} {g g' : B ⟶ X}
    (hg : π ≫ g = π ≫ g') : g = g' := by
  refine hom_ext (LinearMap.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := h.hom_surjective y
  exact congrArg (fun f ↦ f.hom x) hg

/-! ## Extensions of `M_b(u')` by `M_a(u)` -/

section rankOne

variable {E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} {a b : ℤ} {u u' : W}
  {ι : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ E}
  {π : E ⟶ concentrated (0 : W) (u' • LinearMap.id : W →ₗ[W] W) b}

/-- **The extension class**: a lift `e₂ ∈ Fil^b E` of `1` has `φ_b e₂ = ι(c) + u' e₂`. -/
theorem IsStrictExact.exists_lift (h : IsStrictExact ι π) :
    ∃ e₂ : E, ∃ he₂ : e₂ ∈ E.fil b, π.hom e₂ = (1 : W) ∧ ∃ c : W,
      E.phi b ⟨e₂, he₂⟩ = ι.hom c + u' • e₂ := by
  obtain ⟨e₂, he₂, hπ⟩ := h.fil_quot b (1 : W) ((mem_concentrated_fil_iff _ b).2 (Or.inl le_rfl))
  refine ⟨e₂, he₂, hπ, ?_⟩
  obtain ⟨c, hc⟩ := h.exact (E.phi b ⟨e₂, he₂⟩ - u' • e₂) (by
    rw [map_sub, π.hom_phi b e₂ he₂, concentrated_phi_self, map_smul, hπ]
    simp)
  exact ⟨c, by rw [hc, sub_add_cancel]⟩

/-- With a particular solution `part g` of `φ_b y = c · g(1) + u' y` for every `g`, the pairs
`(g, y)` are in bijection with `T*(M_a(u)) × Sol(b, u')`: `(g, y) ↦ (g, y − part g)`. -/
noncomputable def pairSolEquivProd {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (c : W) (part : (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) → X)
    (hpart : ∀ g, ∃ h : part g ∈ X.fil b,
      X.phi b ⟨part g, h⟩ = c • g.hom (1 : W) + u' • part g) :
    {q : (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) × X //
      ∃ hy : q.2 ∈ X.fil b, X.phi b ⟨q.2, hy⟩ = c • q.1.hom (1 : W) + u' • q.2} ≃
      (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) ×
        {y : X // ∃ hy : y ∈ X.fil b, X.phi b ⟨y, hy⟩ = u' • y} where
  toFun q := (q.1.1, solShiftEquiv X (hpart q.1.1) ⟨q.1.2, q.2⟩)
  invFun r := ⟨(r.1, ((solShiftEquiv X (hpart r.1)).symm r.2).1),
    ((solShiftEquiv X (hpart r.1)).symm r.2).2⟩
  left_inv q := Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val ((solShiftEquiv X (hpart q.1.1)).symm_apply_apply ⟨q.1.2, q.2⟩)))
  right_inv r := Prod.ext rfl ((solShiftEquiv X (hpart r.1)).apply_symm_apply r.2)

variable (h : IsStrictExact ι π) {e₂ : E} (hπe₂ : π.hom e₂ = (1 : W))
include h hπe₂

theorem IsStrictExact.exists_eq_add (x : E) : ∃ t : W, ι.hom t + π.hom x • e₂ = x := by
  obtain ⟨t, ht⟩ := h.exact (x - π.hom x • e₂) (by
    rw [map_sub, map_smul, hπe₂]
    exact sub_eq_zero.2 (mul_one _).symm)
  exact ⟨t, by rw [ht, sub_add_cancel]⟩

/-- The `ι(A)`-coordinate of `x = ι(t) + π(x) e₂`. -/
noncomputable def IsStrictExact.coord (x : E) : W := (h.exists_eq_add hπe₂ x).choose

theorem IsStrictExact.coord_spec (x : E) : ι.hom (h.coord hπe₂ x) + π.hom x • e₂ = x :=
  (h.exists_eq_add hπe₂ x).choose_spec

theorem IsStrictExact.coord_unique {x : E} {t s : W} (hx : ι.hom t + s • e₂ = x) :
    h.coord hπe₂ x = t ∧ π.hom x = s := by
  have hs : π.hom x = s := by
    rw [← hx, map_add, h.comp_eq_zero, zero_add, map_smul, hπe₂]
    exact mul_one s
  refine ⟨h.injective ?_, hs⟩
  have := (h.coord_spec hπe₂ x).trans hx.symm
  rw [hs] at this
  exact add_right_cancel this

theorem IsStrictExact.coord_incl (t : W) : h.coord hπe₂ (ι.hom t) = t :=
  (h.coord_unique hπe₂ (by rw [zero_smul, add_zero])).1

theorem IsStrictExact.coord_lift : h.coord hπe₂ e₂ = 0 :=
  (h.coord_unique hπe₂ (by rw [map_zero, zero_add, one_smul])).1

/-- The coordinate as a linear map. -/
noncomputable def IsStrictExact.coordₗ : E →ₗ[W] W where
  toFun := h.coord hπe₂
  map_add' x y := (h.coord_unique hπe₂ (x := x + y)
    (t := h.coord hπe₂ x + h.coord hπe₂ y) (s := π.hom x + π.hom y) (by
      rw [map_add, add_smul]
      conv_rhs => rw [← h.coord_spec hπe₂ x, ← h.coord_spec hπe₂ y]
      abel)).1
  map_smul' r x := (h.coord_unique hπe₂ (x := r • x) (t := r • h.coord hπe₂ x)
    (s := r • π.hom x) (by
      rw [map_smul, smul_assoc, ← smul_add, h.coord_spec hπe₂ x])).1

/-- The linear map `ι(t) + s e₂ ↦ g(t) + s y`. -/
noncomputable def IsStrictExact.devLinear
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) (y : X) : E →ₗ[W] X :=
  g.hom ∘ₗ h.coordₗ hπe₂ + LinearMap.toSpanSingleton W X y ∘ₗ π.hom

theorem IsStrictExact.devLinear_apply {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) (y : X) (x : E) :
    h.devLinear hπe₂ g y x = g.hom (h.coord hπe₂ x) + π.hom x • y :=
  rfl

theorem IsStrictExact.devLinear_incl {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) (y : X) (t : W) :
    h.devLinear hπe₂ g y (ι.hom t) = g.hom t := by
  rw [h.devLinear_apply hπe₂, h.coord_incl hπe₂, h.comp_eq_zero, zero_smul, add_zero]

theorem IsStrictExact.devLinear_lift {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) (y : X) :
    h.devLinear hπe₂ g y e₂ = y := by
  rw [h.devLinear_apply hπe₂, h.coord_lift hπe₂, map_zero, hπe₂, zero_add, one_smul]

variable (he₂ : e₂ ∈ E.fil b)
include he₂

/-- **`Fil^i E` splits along `ι(A) ⊕ W e₂`**: for `x ∈ Fil^i E` both parts lie in `Fil^i`, and
`π(x) = 0` unless `i ≤ b`. -/
theorem IsStrictExact.mem_fil_parts {i : ℤ} {x : E} (hx : x ∈ E.fil i) :
    ι.hom (h.coord hπe₂ x) ∈ E.fil i ∧ π.hom x • e₂ ∈ E.fil i ∧ (i ≤ b ∨ π.hom x = 0) := by
  have hib : i ≤ b ∨ π.hom x = 0 := (mem_concentrated_fil_iff _ b).1 (π.map_fil i hx)
  have h2 : π.hom x • e₂ ∈ E.fil i := by
    rcases hib with hib | h0
    · exact E.fil_antitone hib (Submodule.smul_mem _ _ he₂)
    · rw [h0, zero_smul]
      exact zero_mem _
  refine ⟨?_, h2, hib⟩
  rw [eq_sub_of_add_eq (h.coord_spec hπe₂ x)]
  exact sub_mem hx h2

theorem IsStrictExact.devLinear_mem_fil
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) {y : X} (hy : y ∈ X.fil b)
    {i : ℤ} {x : E} (hx : x ∈ E.fil i) : h.devLinear hπe₂ g y x ∈ X.fil i := by
  obtain ⟨h1, -, hib⟩ := h.mem_fil_parts hπe₂ he₂ hx
  rw [h.devLinear_apply hπe₂]
  refine add_mem (g.map_fil i (h.fil_sub i _ h1)) ?_
  rcases hib with hib | h0
  · exact X.fil_antitone hib (Submodule.smul_mem _ _ hy)
  · rw [h0, zero_smul]
    exact zero_mem _

theorem IsStrictExact.devLinear_phi {c : W} (hc : E.phi b ⟨e₂, he₂⟩ = ι.hom c + u' • e₂)
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) {y : X} (hy : y ∈ X.fil b)
    (hφy : X.phi b ⟨y, hy⟩ = c • g.hom (1 : W) + u' • y) (i : ℤ) (x : E) (hx : x ∈ E.fil i) :
    h.devLinear hπe₂ g y (E.phi i ⟨x, hx⟩) =
      X.phi i ⟨h.devLinear hπe₂ g y x, h.devLinear_mem_fil hπe₂ he₂ g hy hx⟩ := by
  obtain ⟨h1, h2, hib⟩ := h.mem_fil_parts hπe₂ he₂ hx
  have ht := h.fil_sub i _ h1
  have hg1 : g.hom (h.coord hπe₂ x) ∈ X.fil i := g.map_fil i ht
  have hy2 : π.hom x • y ∈ X.fil i := by
    rcases hib with hib | h0
    · exact X.fil_antitone hib (Submodule.smul_mem _ _ hy)
    · rw [h0, zero_smul]
      exact zero_mem _
  rw [phi_add_of_eq E hx h1 h2 (h.coord_spec hπe₂ x).symm, map_add,
    phi_add_of_eq X (h.devLinear_mem_fil hπe₂ he₂ g hy hx) hg1 hy2 (h.devLinear_apply hπe₂ g y x)]
  congr 1
  · rw [← ι.hom_phi i _ ht, h.devLinear_incl hπe₂, g.hom_phi i _ ht]
  · rcases hib with hib | h0
    · rcases hib.lt_or_eq with hlt | rfl
      · have hE : π.hom x • e₂ ∈ E.fil (i + 1) :=
          E.fil_antitone (by omega) (Submodule.smul_mem _ _ he₂)
        have hX : π.hom x • y ∈ X.fil (i + 1) :=
          X.fil_antitone (by omega) (Submodule.smul_mem _ _ hy)
        rw [phi_eq_zero_of_mem_succ E h2 hE, map_zero, phi_eq_zero_of_mem_succ X hy2 hX]
      · rw [phi_smul_of_mem E _ he₂ h2, hc, phi_smul_of_mem X _ hy hy2, hφy, map_smul, map_add,
          map_smul, h.devLinear_incl hπe₂, h.devLinear_lift hπe₂, rankOne_hom_apply g c]
    · have hE : (⟨π.hom x • e₂, h2⟩ : E.fil i) = 0 :=
        Subtype.ext (show π.hom x • e₂ = 0 by rw [h0, zero_smul])
      have hX : (⟨π.hom x • y, hy2⟩ : X.fil i) = 0 :=
        Subtype.ext (show π.hom x • y = 0 by rw [h0, zero_smul])
      rw [hE, hX, map_zero, map_zero, map_zero]

/-- The morphism `E ⟶ X` with `ι ≫ f = g` and `f(e₂) = y`. -/
noncomputable def IsStrictExact.devLift {c : W} (hc : E.phi b ⟨e₂, he₂⟩ = ι.hom c + u' • e₂)
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) (y : X)
    (hy : ∃ hy : y ∈ X.fil b, X.phi b ⟨y, hy⟩ = c • g.hom (1 : W) + u' • y) : E ⟶ X where
  hom := h.devLinear hπe₂ g y
  map_fil _ _ hx := h.devLinear_mem_fil hπe₂ he₂ g hy.1 hx
  hom_phi i x hx := h.devLinear_phi hπe₂ he₂ hc g hy.1 hy.2 i x hx

/-- **The morphism criterion**: morphisms `E ⟶ X` are the pairs `(g, y)` with
`g : M_a(u) ⟶ X`, `y ∈ Fil^b X` and `φ_b y = c · g(1) + u' y`, via `f ↦ (ι ≫ f, f(e₂))`. -/
noncomputable def IsStrictExact.homEquiv {c : W} (hc : E.phi b ⟨e₂, he₂⟩ = ι.hom c + u' • e₂)
    (X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)) :
    (E ⟶ X) ≃ {q : (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ X) × X //
      ∃ hy : q.2 ∈ X.fil b, X.phi b ⟨q.2, hy⟩ = c • q.1.hom (1 : W) + u' • q.2} where
  toFun f := ⟨(ι ≫ f, f.hom e₂), f.map_fil b he₂, by
    show X.phi b ⟨f.hom e₂, f.map_fil b he₂⟩ = c • f.hom (ι.hom (1 : W)) + u' • f.hom e₂
    rw [← f.hom_phi b e₂ he₂, hc, map_add, map_smul]
    exact congrArg (· + u' • f.hom e₂) (rankOne_hom_apply (ι ≫ f) c)⟩
  invFun q := h.devLift hπe₂ he₂ hc q.1.1 q.1.2 q.2
  left_inv f := hom_ext (LinearMap.ext fun x ↦ by
    show f.hom (ι.hom (h.coord hπe₂ x)) + π.hom x • f.hom e₂ = f.hom x
    rw [← map_smul, ← map_add, h.coord_spec hπe₂ x])
  right_inv q := Subtype.ext (Prod.ext
    (hom_ext (LinearMap.ext fun t ↦ h.devLinear_incl hπe₂ q.1.1 q.1.2 t))
    (h.devLinear_lift hπe₂ q.1.1 q.1.2))

end rankOne

/-! ## Exactness and the splitting criteria -/

section exact

variable {E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} {a b : ℤ} {u u' : W}
  {ι : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a ⟶ E}
  {π : E ⟶ concentrated (0 : W) (u' • LinearMap.id : W →ₗ[W] W) b}

/-- **Exactness in the middle**, for any target: `f : E ⟶ X` kills `M_a(u)` iff it factors
through `π`. -/
theorem IsStrictExact.comp_eq_zero_iff (h : IsStrictExact ι π)
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} (f : E ⟶ X) :
    ι ≫ f = 0 ↔
      ∃ g : concentrated (0 : W) (u' • LinearMap.id : W →ₗ[W] W) b ⟶ X, f = π ≫ g := by
  obtain ⟨e₂, he₂, hπe₂, c, hc⟩ := h.exists_lift
  constructor
  · intro hf
    have hf0 : ∀ t, f.hom (ι.hom t) = 0 := fun t ↦ congrArg (fun k ↦ k.hom t) hf
    refine ⟨(homRankOneEquiv X u' b).symm ⟨f.hom e₂, f.map_fil b he₂, ?_⟩, ?_⟩
    · rw [← f.hom_phi b e₂ he₂, hc, map_add, hf0, zero_add, map_smul]
    · refine hom_ext (LinearMap.ext fun x ↦ ?_)
      show f.hom x = π.hom x • f.hom e₂
      conv_lhs => rw [← h.coord_spec hπe₂ x]
      rw [map_add, hf0, zero_add, map_smul]
  · rintro ⟨g, rfl⟩
    exact hom_ext (LinearMap.ext fun t ↦
      show g.hom (π.hom (ι.hom t)) = 0 by rw [h.comp_eq_zero, map_zero])

/-- **The extension splits when the sub has the higher jump** (`b < a`): `e₂ + ι(c/u')` is a
Frobenius-fixed lift, since `φ_b` kills `ι(A) ⊆ Fil^{b+1}`. -/
theorem IsStrictExact.exists_section_of_lt (h : IsStrictExact ι π) (hab : b < a)
    (hu' : IsUnit u') :
    ∃ s : concentrated (0 : W) (u' • LinearMap.id : W →ₗ[W] W) b ⟶ E, s ≫ π = 𝟙 _ := by
  obtain ⟨e₂, he₂, hπe₂, c, hc⟩ := h.exists_lift
  obtain ⟨v, rfl⟩ := hu'
  set l : W := ((v⁻¹ : Wˣ) : W) * c with hl
  have hl1 : ι.hom l ∈ E.fil (b + 1) := E.fil_antitone (by omega)
    (ι.map_fil a ((mem_concentrated_fil_iff _ a).2 (Or.inl le_rfl)))
  have hlb : ι.hom l ∈ E.fil b := E.fil_antitone (by omega) hl1
  have he : e₂ + ι.hom l ∈ E.fil b := add_mem he₂ hlb
  have hvl : (v : W) • l = c := by
    rw [hl, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have hφ : E.phi b ⟨e₂ + ι.hom l, he⟩ = (v : W) • (e₂ + ι.hom l) := by
    rw [phi_add_of_eq E he he₂ hlb rfl, hc, phi_eq_zero_of_mem_succ E hlb hl1, add_zero,
      smul_add, ← map_smul, hvl, add_comm]
  refine ⟨(homRankOneEquiv E (v : W) b).symm ⟨_, he, hφ⟩, hom_ext (LinearMap.ext fun w ↦ ?_)⟩
  show π.hom (w • (e₂ + ι.hom l)) = w
  rw [map_smul, map_add, hπe₂, h.comp_eq_zero, add_zero]
  exact mul_one w

/-- **Equal jumps and distinct Frobenius eigenvalues split** (`a = b`, `u' − u` a unit):
`e₂ + ι(c/(u' − u))` is a Frobenius eigenvector. -/
theorem IsStrictExact.exists_section_of_eq (h : IsStrictExact ι π) (hab : a = b)
    (hu : IsUnit (u' - u)) :
    ∃ s : concentrated (0 : W) (u' • LinearMap.id : W →ₗ[W] W) b ⟶ E, s ≫ π = 𝟙 _ := by
  subst hab
  obtain ⟨e₂, he₂, hπe₂, c, hc⟩ := h.exists_lift
  obtain ⟨v, hv⟩ := hu
  set l : W := ((v⁻¹ : Wˣ) : W) * c with hl
  have hla : l ∈ (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) a).fil a :=
    (mem_concentrated_fil_iff _ a).2 (Or.inl le_rfl)
  have hlb : ι.hom l ∈ E.fil a := ι.map_fil a hla
  have he : e₂ + ι.hom l ∈ E.fil a := add_mem he₂ hlb
  have hkey : c + u * l = u' * l := by
    have : (v : W) * l = c := by rw [hl, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hv] at this
    linear_combination -this
  have hφ : E.phi a ⟨e₂ + ι.hom l, he⟩ = u' • (e₂ + ι.hom l) := by
    rw [phi_add_of_eq E he he₂ hlb rfl, hc, ← ι.hom_phi a l hla, concentrated_phi_self,
      LinearMap.smul_apply, LinearMap.id_apply, smul_add, ← map_smul, add_right_comm, ← map_add,
      add_comm]
    congr 2
  refine ⟨(homRankOneEquiv E u' a).symm ⟨_, he, hφ⟩, hom_ext (LinearMap.ext fun w ↦ ?_)⟩
  show π.hom (w • (e₂ + ι.hom l)) = w
  rw [map_smul, map_add, hπe₂, h.comp_eq_zero, add_zero]
  exact mul_one w

/-- **For `a < b` the extension splits iff its class vanishes**: a section's image of `1` is a
lift in `Fil^b`, and the lift is unique since `ι(A) ∩ Fil^b = 0`; so `φ_b e₂ = u' e₂`. -/
theorem IsStrictExact.exists_section_iff_of_lt (h : IsStrictExact ι π) (hab : a < b) {e₂ : E}
    (he₂ : e₂ ∈ E.fil b) (hπe₂ : π.hom e₂ = (1 : W)) {c : W}
    (hc : E.phi b ⟨e₂, he₂⟩ = ι.hom c + u' • e₂) :
    (∃ s : concentrated (0 : W) (u' • LinearMap.id : W →ₗ[W] W) b ⟶ E, s ≫ π = 𝟙 _) ↔
      c = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    have hs1 : π.hom (s.hom (1 : W)) = (1 : W) := congrArg (fun k ↦ k.hom (1 : W)) hs
    have h1b : (1 : W) ∈ (concentrated (0 : W) (u' • LinearMap.id : W →ₗ[W] W) b).fil b :=
      (mem_concentrated_fil_iff _ b).2 (Or.inl le_rfl)
    have hmem : s.hom (1 : W) ∈ E.fil b := s.map_fil b h1b
    have hφs : E.phi b ⟨s.hom (1 : W), hmem⟩ = u' • s.hom (1 : W) := by
      rw [← s.hom_phi b _ h1b, concentrated_phi_self, LinearMap.smul_apply, LinearMap.id_apply,
        map_smul]
    obtain ⟨t, ht⟩ := h.exact (s.hom (1 : W) - e₂) (by rw [map_sub, hs1, hπe₂, sub_self])
    have ht0 : t = 0 := by
      have := h.fil_sub b t (by rw [ht]; exact sub_mem hmem he₂)
      exact ((mem_concentrated_fil_iff _ a).1 this).resolve_left (by omega)
    rw [ht0, map_zero] at ht
    have hse : s.hom (1 : W) = e₂ := (sub_eq_zero.1 ht.symm)
    subst hse
    have e : ι.hom c + u' • s.hom (1 : W) = u' • s.hom (1 : W) := hc.symm.trans hφs
    exact h.injective ((add_eq_right.1 e).trans (map_zero _).symm)
  · intro hc0
    have hφ : E.phi b ⟨e₂, he₂⟩ = u' • e₂ := by rw [hc, hc0, map_zero, zero_add]
    refine ⟨(homRankOneEquiv E u' b).symm ⟨e₂, he₂, hφ⟩, hom_ext (LinearMap.ext fun w ↦ ?_)⟩
    show π.hom (w • e₂) = w
    rw [map_smul, hπe₂]
    exact mul_one w

/-- **Every strict extension of `M_j(u')` by `M_0(u)` is an `extModule`** (`1 ≤ j`): with a lift
`e₂` and its class `c`, `E ≅ extModule j u u' c`, `(t, s) ↦ ι(t) + s e₂`; the inverse comes from
the morphism criterion. -/
noncomputable def IsStrictExact.isoExtModule {j : ℕ} (hj : 1 ≤ j)
    {E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} {u u' : W}
    {ι : concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) 0 ⟶ E}
    {π : E ⟶ concentrated (0 : W) (u' • LinearMap.id : W →ₗ[W] W) j}
    (h : IsStrictExact ι π) {e₂ : E} (he₂ : e₂ ∈ E.fil j) (hπe₂ : π.hom e₂ = (1 : W)) {c : W}
    (hc : E.phi j ⟨e₂, he₂⟩ = ι.hom c + u' • e₂) : extModule j hj u u' c ≅ E := by
  have h1 : (1 : W) ∈ (concentrated (0 : W) (u • LinearMap.id : W →ₗ[W] W) 0).fil 0 :=
    (mem_concentrated_fil_iff _ 0).2 (Or.inl le_rfl)
  have hφ0 : E.phi 0 ⟨ι.hom (1 : W), ι.map_fil 0 h1⟩ = u • ι.hom (1 : W) := by
    rw [← ι.hom_phi 0 _ h1, concentrated_phi_self, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul]
  have hφ1 : E.phi j ⟨e₂, he₂⟩ = c • ι.hom (1 : W) + u' • e₂ := by
    rw [hc, rankOne_hom_apply ι c]
  have m1 : ((0 : W), (1 : W)) ∈ (extModule j hj u u' c).fil j :=
    (mem_extFil_iff_of_pos (by omega) le_rfl).2 rfl
  set F := (homExtEquiv hj E).symm ⟨(ι.hom (1 : W), e₂), ι.map_fil 0 h1, he₂, hφ0, hφ1⟩
  set G := (h.homEquiv hπe₂ he₂ hc (extModule j hj u u' c)).symm
    ⟨(extIncl j hj u u' c, ((0 : W), (1 : W))), m1, by
      show extPhi j u u' c j ((0 : W), (1 : W)) = c • ((1 : W), (0 : W)) + u' • ((0 : W), (1 : W))
      rw [extPhi_self_apply hj]
      ext <;> simp⟩
  have hF : ∀ m : extModule j hj u u' c, F.hom m = ι.hom m.1 + m.2 • e₂ := fun m ↦
    (extLift_apply _ _ m).trans (by rw [← rankOne_hom_apply ι m.1])
  have hG : ∀ x : E, G.hom x = (h.coord hπe₂ x, π.hom x) := fun x ↦ by
    show ((h.coord hπe₂ x, (0 : W)) : W × W) + π.hom x • ((0 : W), (1 : W)) = _
    ext <;> simp
  refine ⟨F, G, hom_ext (LinearMap.ext fun m ↦ ?_), hom_ext (LinearMap.ext fun x ↦ ?_)⟩
  · show G.hom (F.hom m) = m
    have hu := h.coord_unique hπe₂ (hF m).symm
    exact (hG (F.hom m)).trans (Prod.ext hu.1 hu.2)
  · show F.hom (G.hom x) = x
    exact (hF (G.hom x)).trans (by rw [hG x]; exact h.coord_spec hπe₂ x)

end exact

end strict

/-! ## On the crystalline period -/

section count

variable {p : ℕ} [hp : Fact p.Prime] {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

variable {E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {a b : ℕ}
  {u u' : ZMod p}
  {ι : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (a : ℤ) ⟶ E}
  {π : E ⟶ concentrated (0 : ZMod p) (u' • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (b : ℤ)}

/-- **`#T*(E) = p²` for every strict extension `0 → M_a(u) → E → M_b(u') → 0`** with jumps
`a, b ≤ p − 2` and `u, u' ≠ 0`, in either order of the jumps: the morphism criterion and the
particular solution `exists_crisPart` give `T*(E) ≃ T*(M_a(u)) × Sol(b, u')`. -/
theorem IsStrictExact.nat_card_hom_cris (h : IsStrictExact ι π) (hu : u ≠ 0) (hu' : u' ≠ 0)
    (ha : a ≤ p - 2) (hb : b ≤ p - 2) : Nat.card (E ⟶ crisPeriod hϖ) = p ^ 2 := by
  obtain ⟨e₂, he₂, hπe₂, c, hc⟩ := h.exists_lift
  have hp2 := hp.out.two_le
  choose part hpart using fun g : concentrated (0 : ZMod p)
      (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (a : ℤ) ⟶ crisPeriod hϖ ↦
    exists_crisPart hϖ (j := b) (by omega) u' c (g.hom (1 : ZMod p))
  rw [Nat.card_congr ((h.homEquiv hπe₂ he₂ hc (crisPeriod hϖ)).trans
      (pairSolEquivProd c part hpart)), Nat.card_prod, nat_card_hom_rankOne_cris hϖ hu ha,
    nat_card_sol_cris hϖ hu' hb, sq]

/-- **Restriction to `M_a(u)` is onto on the crystalline period** (exactness on the right):
every `g : M_a(u) ⟶ crisPeriod` extends along `ι`. -/
theorem IsStrictExact.exists_comp_eq_cris (h : IsStrictExact ι π) (hb : b < p)
    (g : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (a : ℤ) ⟶
      crisPeriod hϖ) :
    ∃ f : E ⟶ crisPeriod hϖ, ι ≫ f = g := by
  obtain ⟨e₂, he₂, hπe₂, c, hc⟩ := h.exists_lift
  obtain ⟨y, hy⟩ := exists_crisPart hϖ hb u' c (g.hom (1 : ZMod p))
  exact ⟨(h.homEquiv hπe₂ he₂ hc _).symm ⟨(g, y), hy⟩,
    congrArg (fun q ↦ q.1.1) ((h.homEquiv hπe₂ he₂ hc _).apply_symm_apply ⟨(g, y), hy⟩)⟩

end count

end TauTrack.FontaineLaffaille
