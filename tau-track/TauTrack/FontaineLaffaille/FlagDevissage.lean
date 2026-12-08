import TauTrack.FontaineLaffaille.RankTwoDevissage

/-!
# Dévissage in every length: `T*` on Fontaine–Laffaille modules with a rank-one flag

`RankTwoDevissage` treats `0 → M_a(u) → E → M_b(u') → 0`. Here the sub `A` is arbitrary and the
quotient is rank one; induction on the length then reaches every module with a rank-one flag.

* **`IsStrictExact.homEquivQ`** (the morphism criterion over any sub): for a strict
  `0 → A → E → M_b(u') → 0` with lift `e₂ ∈ Fil^b E` of `1` and class `c ∈ A`
  (`φ_b e₂ = ι(c) + u' e₂`, `IsStrictExact.exists_lift_quot`), morphisms `E ⟶ X` are the pairs
  `(g, y)`, `g : A ⟶ X`, `y ∈ Fil^b X`, `φ_b y = g(c) + u' y`.
* **`IsStrictExact.nat_card_hom_cris_quot`**: on the crystalline period, `b ≤ p − 2`, `u' ≠ 0`:
  `#T*(E) = #T*(A) · p`; **`IsStrictExact.exists_comp_eq_cris_quot`**: restriction to `A` is
  onto.
* **`IsStrictExact.comp_eq_zero_iff_gen`**: exactness in the middle for every strict sequence
  `0 → A → E → B → 0` and every target: `f` kills `A` iff it factors through `π`.
* `IsStrictExact.nat_card_eq_mul`: `#E = #A · #B` for every strict sequence of finite modules.
* **`HasRankOneFlag E n`**: `E` is an iterated strict extension, `n` steps, each time by a
  rank-one quotient `M_b(u')` with `b ≤ p − 2`, `u' ≠ 0`, starting from `0`.
  - Witnesses: `hasRankOneFlag_concentrated` (`M_b(u)`, length one), `hasRankOneFlag_extModule`
    (the rank-two extensions of `RankTwo`, length two).
  - **`HasRankOneFlag.nat_card_hom_cris`**: `#T*(E) = p^n`; `HasRankOneFlag.nat_card`:
    `#E = p^n`; so `#T*(E) = #E` (**`HasRankOneFlag.nat_card_hom_cris_eq`**).
  - **`IsStrictExact.exists_comp_eq_of_flag`**: for a strict `0 → A → E → B → 0` of flagged
    modules, `0 → T*(B) → T*(E) → T*(A) → 0` is exact (with `comp_injective` and
    `comp_eq_zero_iff_gen`); `IsStrictExact.flag_length_add`: the lengths add.

The count is `#T*(E) = #E = p^{dim E}`, the length of `E` as a `W`-module. It is not the length
in the category of Fontaine–Laffaille modules: a simple object can have rank two (Serre's level-two
character `ω₂`), and such objects have no rank-one flag, so they are outside this induction.

Classical: Fontaine–Laffaille (1982), exactness of `T*` on `MF_tor^{[0, p−2]}` and
`length_{ℤ_p} T*(M) = length_W M`, by dévissage to rank one.
-/

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

universe u

/-! ## Extensions of a rank-one quotient by any sub -/

section quot

variable {W : Type u} [CommRing W]
  {A E : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} {b : ℤ} {u' : W}
  {ι : A ⟶ E} {π : E ⟶ concentrated (0 : W) (u' • LinearMap.id : W →ₗ[W] W) b}

/-- **The extension class over any sub**: a lift `e₂ ∈ Fil^b E` of `1` has
`φ_b e₂ = ι(c) + u' e₂` with `c ∈ A`. -/
theorem IsStrictExact.exists_lift_quot (h : IsStrictExact ι π) :
    ∃ e₂ : E, ∃ he₂ : e₂ ∈ E.fil b, π.hom e₂ = (1 : W) ∧ ∃ c : A,
      E.phi b ⟨e₂, he₂⟩ = ι.hom c + u' • e₂ := by
  obtain ⟨e₂, he₂, hπ⟩ := h.fil_quot b (1 : W) ((mem_concentrated_fil_iff _ b).2 (Or.inl le_rfl))
  refine ⟨e₂, he₂, hπ, ?_⟩
  obtain ⟨c, hc⟩ := h.exact (E.phi b ⟨e₂, he₂⟩ - u' • e₂) (by
    rw [map_sub, π.hom_phi b e₂ he₂, concentrated_phi_self, map_smul, hπ]
    simp)
  exact ⟨c, by rw [hc, sub_add_cancel]⟩

/-- With a particular solution `part g` of `φ_b y = g(c) + u' y` for every `g`, the pairs
`(g, y)` are in bijection with `T*(A) × Sol(b, u')`: `(g, y) ↦ (g, y − part g)`. -/
noncomputable def pairSolEquivProdQuot {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (c : A) (part : (A ⟶ X) → X)
    (hpart : ∀ g, ∃ h : part g ∈ X.fil b, X.phi b ⟨part g, h⟩ = g.hom c + u' • part g) :
    {q : (A ⟶ X) × X // ∃ hy : q.2 ∈ X.fil b, X.phi b ⟨q.2, hy⟩ = q.1.hom c + u' • q.2} ≃
      (A ⟶ X) × {y : X // ∃ hy : y ∈ X.fil b, X.phi b ⟨y, hy⟩ = u' • y} where
  toFun q := (q.1.1, solShiftEquiv X (hpart q.1.1) ⟨q.1.2, q.2⟩)
  invFun r := ⟨(r.1, ((solShiftEquiv X (hpart r.1)).symm r.2).1),
    ((solShiftEquiv X (hpart r.1)).symm r.2).2⟩
  left_inv q := Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val ((solShiftEquiv X (hpart q.1.1)).symm_apply_apply ⟨q.1.2, q.2⟩)))
  right_inv r := Prod.ext rfl ((solShiftEquiv X (hpart r.1)).apply_symm_apply r.2)

variable (h : IsStrictExact ι π) {e₂ : E} (hπe₂ : π.hom e₂ = (1 : W))
include h hπe₂

theorem IsStrictExact.exists_eq_add_quot (x : E) : ∃ t : A, ι.hom t + π.hom x • e₂ = x := by
  obtain ⟨t, ht⟩ := h.exact (x - π.hom x • e₂) (by
    rw [map_sub, map_smul, hπe₂]
    exact sub_eq_zero.2 (mul_one _).symm)
  exact ⟨t, by rw [ht, sub_add_cancel]⟩

/-- The `A`-coordinate of `x = ι(t) + π(x) e₂`. -/
noncomputable def IsStrictExact.coordQ (x : E) : A := (h.exists_eq_add_quot hπe₂ x).choose

theorem IsStrictExact.coordQ_spec (x : E) : ι.hom (h.coordQ hπe₂ x) + π.hom x • e₂ = x :=
  (h.exists_eq_add_quot hπe₂ x).choose_spec

theorem IsStrictExact.coordQ_unique {x : E} {t : A} {s : W} (hx : ι.hom t + s • e₂ = x) :
    h.coordQ hπe₂ x = t ∧ π.hom x = s := by
  have hs : π.hom x = s := by
    rw [← hx, map_add, h.comp_eq_zero, zero_add, map_smul, hπe₂]
    exact mul_one s
  refine ⟨h.injective ?_, hs⟩
  have := (h.coordQ_spec hπe₂ x).trans hx.symm
  rw [hs] at this
  exact add_right_cancel this

theorem IsStrictExact.coordQ_incl (t : A) : h.coordQ hπe₂ (ι.hom t) = t :=
  (h.coordQ_unique hπe₂ (by rw [zero_smul, add_zero])).1

theorem IsStrictExact.coordQ_lift : h.coordQ hπe₂ e₂ = 0 :=
  (h.coordQ_unique hπe₂ (by rw [map_zero, zero_add, one_smul])).1

/-- The coordinate as a linear map. -/
noncomputable def IsStrictExact.coordQₗ : E →ₗ[W] A where
  toFun := h.coordQ hπe₂
  map_add' x y := (h.coordQ_unique hπe₂ (x := x + y)
    (t := h.coordQ hπe₂ x + h.coordQ hπe₂ y) (s := π.hom x + π.hom y) (by
      rw [map_add, add_smul]
      conv_rhs => rw [← h.coordQ_spec hπe₂ x, ← h.coordQ_spec hπe₂ y]
      abel)).1
  map_smul' r x := (h.coordQ_unique hπe₂ (x := r • x) (t := r • h.coordQ hπe₂ x)
    (s := r • π.hom x) (by
      rw [map_smul, smul_assoc, ← smul_add, h.coordQ_spec hπe₂ x])).1

/-- The linear map `ι(t) + s e₂ ↦ g(t) + s y`. -/
noncomputable def IsStrictExact.devQ {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : A ⟶ X) (y : X) : E →ₗ[W] X :=
  g.hom ∘ₗ h.coordQₗ hπe₂ + LinearMap.toSpanSingleton W X y ∘ₗ π.hom

theorem IsStrictExact.devQ_apply {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : A ⟶ X) (y : X) (x : E) :
    h.devQ hπe₂ g y x = g.hom (h.coordQ hπe₂ x) + π.hom x • y :=
  rfl

theorem IsStrictExact.devQ_incl {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : A ⟶ X) (y : X) (t : A) : h.devQ hπe₂ g y (ι.hom t) = g.hom t := by
  rw [h.devQ_apply hπe₂, h.coordQ_incl hπe₂, h.comp_eq_zero, zero_smul, add_zero]

theorem IsStrictExact.devQ_lift {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : A ⟶ X) (y : X) : h.devQ hπe₂ g y e₂ = y := by
  rw [h.devQ_apply hπe₂, h.coordQ_lift hπe₂, map_zero, hπe₂, zero_add, one_smul]

variable (he₂ : e₂ ∈ E.fil b)
include he₂

/-- **`Fil^i E` splits along `ι(A) ⊕ W e₂`**: both parts of `x ∈ Fil^i E` lie in `Fil^i`, and
`π(x) = 0` unless `i ≤ b`. -/
theorem IsStrictExact.mem_fil_partsQ {i : ℤ} {x : E} (hx : x ∈ E.fil i) :
    ι.hom (h.coordQ hπe₂ x) ∈ E.fil i ∧ π.hom x • e₂ ∈ E.fil i ∧ (i ≤ b ∨ π.hom x = 0) := by
  have hib : i ≤ b ∨ π.hom x = 0 := (mem_concentrated_fil_iff _ b).1 (π.map_fil i hx)
  have h2 : π.hom x • e₂ ∈ E.fil i := by
    rcases hib with hib | h0
    · exact E.fil_antitone hib (Submodule.smul_mem _ _ he₂)
    · rw [h0, zero_smul]
      exact zero_mem _
  refine ⟨?_, h2, hib⟩
  rw [eq_sub_of_add_eq (h.coordQ_spec hπe₂ x)]
  exact sub_mem hx h2

theorem IsStrictExact.devQ_mem_fil {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
    (g : A ⟶ X) {y : X} (hy : y ∈ X.fil b) {i : ℤ} {x : E} (hx : x ∈ E.fil i) :
    h.devQ hπe₂ g y x ∈ X.fil i := by
  obtain ⟨h1, -, hib⟩ := h.mem_fil_partsQ hπe₂ he₂ hx
  rw [h.devQ_apply hπe₂]
  refine add_mem (g.map_fil i (h.fil_sub i _ h1)) ?_
  rcases hib with hib | h0
  · exact X.fil_antitone hib (Submodule.smul_mem _ _ hy)
  · rw [h0, zero_smul]
    exact zero_mem _

theorem IsStrictExact.devQ_phi {c : A} (hc : E.phi b ⟨e₂, he₂⟩ = ι.hom c + u' • e₂)
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} (g : A ⟶ X) {y : X}
    (hy : y ∈ X.fil b) (hφy : X.phi b ⟨y, hy⟩ = g.hom c + u' • y) (i : ℤ) (x : E)
    (hx : x ∈ E.fil i) :
    h.devQ hπe₂ g y (E.phi i ⟨x, hx⟩) =
      X.phi i ⟨h.devQ hπe₂ g y x, h.devQ_mem_fil hπe₂ he₂ g hy hx⟩ := by
  obtain ⟨h1, h2, hib⟩ := h.mem_fil_partsQ hπe₂ he₂ hx
  have ht := h.fil_sub i _ h1
  have hg1 : g.hom (h.coordQ hπe₂ x) ∈ X.fil i := g.map_fil i ht
  have hy2 : π.hom x • y ∈ X.fil i := by
    rcases hib with hib | h0
    · exact X.fil_antitone hib (Submodule.smul_mem _ _ hy)
    · rw [h0, zero_smul]
      exact zero_mem _
  rw [phi_add_of_eq E hx h1 h2 (h.coordQ_spec hπe₂ x).symm, map_add,
    phi_add_of_eq X (h.devQ_mem_fil hπe₂ he₂ g hy hx) hg1 hy2 (h.devQ_apply hπe₂ g y x)]
  congr 1
  · rw [← ι.hom_phi i _ ht, h.devQ_incl hπe₂, g.hom_phi i _ ht]
  · rcases hib with hib | h0
    · rcases hib.lt_or_eq with hlt | rfl
      · have hE : π.hom x • e₂ ∈ E.fil (i + 1) :=
          E.fil_antitone (by omega) (Submodule.smul_mem _ _ he₂)
        have hX : π.hom x • y ∈ X.fil (i + 1) :=
          X.fil_antitone (by omega) (Submodule.smul_mem _ _ hy)
        rw [phi_eq_zero_of_mem_succ E h2 hE, map_zero, phi_eq_zero_of_mem_succ X hy2 hX]
      · rw [phi_smul_of_mem E _ he₂ h2, hc, phi_smul_of_mem X _ hy hy2, hφy, map_smul, map_add,
          map_smul, h.devQ_incl hπe₂, h.devQ_lift hπe₂]
    · have hE : (⟨π.hom x • e₂, h2⟩ : E.fil i) = 0 :=
        Subtype.ext (show π.hom x • e₂ = 0 by rw [h0, zero_smul])
      have hX : (⟨π.hom x • y, hy2⟩ : X.fil i) = 0 :=
        Subtype.ext (show π.hom x • y = 0 by rw [h0, zero_smul])
      rw [hE, hX, map_zero, map_zero, map_zero]

/-- The morphism `E ⟶ X` with `ι ≫ f = g` and `f(e₂) = y`. -/
noncomputable def IsStrictExact.devQLift {c : A} (hc : E.phi b ⟨e₂, he₂⟩ = ι.hom c + u' • e₂)
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} (g : A ⟶ X) (y : X)
    (hy : ∃ hy : y ∈ X.fil b, X.phi b ⟨y, hy⟩ = g.hom c + u' • y) : E ⟶ X where
  hom := h.devQ hπe₂ g y
  map_fil _ _ hx := h.devQ_mem_fil hπe₂ he₂ g hy.1 hx
  hom_phi i x hx := h.devQ_phi hπe₂ he₂ hc g hy.1 hy.2 i x hx

/-- **The morphism criterion over any sub**: morphisms `E ⟶ X` are the pairs `(g, y)` with
`g : A ⟶ X`, `y ∈ Fil^b X` and `φ_b y = g(c) + u' y`, via `f ↦ (ι ≫ f, f(e₂))`. -/
noncomputable def IsStrictExact.homEquivQ {c : A} (hc : E.phi b ⟨e₂, he₂⟩ = ι.hom c + u' • e₂)
    (X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)) :
    (E ⟶ X) ≃ {q : (A ⟶ X) × X //
      ∃ hy : q.2 ∈ X.fil b, X.phi b ⟨q.2, hy⟩ = q.1.hom c + u' • q.2} where
  toFun f := ⟨(ι ≫ f, f.hom e₂), f.map_fil b he₂, by
    show X.phi b ⟨f.hom e₂, f.map_fil b he₂⟩ = f.hom (ι.hom c) + u' • f.hom e₂
    rw [← f.hom_phi b e₂ he₂, hc, map_add, map_smul]⟩
  invFun q := h.devQLift hπe₂ he₂ hc q.1.1 q.1.2 q.2
  left_inv f := hom_ext (LinearMap.ext fun x ↦ by
    show f.hom (ι.hom (h.coordQ hπe₂ x)) + π.hom x • f.hom e₂ = f.hom x
    rw [← map_smul, ← map_add, h.coordQ_spec hπe₂ x])
  right_inv q := Subtype.ext (Prod.ext
    (hom_ext (LinearMap.ext fun t ↦ h.devQ_incl hπe₂ q.1.1 q.1.2 t))
    (h.devQ_lift hπe₂ q.1.1 q.1.2))

/-- `E ≃ A × W`, `x ↦ (coordQ x, π x)`, as types. -/
noncomputable def IsStrictExact.equivProdQ : E ≃ A × W where
  toFun x := (h.coordQ hπe₂ x, π.hom x)
  invFun q := ι.hom q.1 + q.2 • e₂
  left_inv x := h.coordQ_spec hπe₂ x
  right_inv _ := Prod.ext (h.coordQ_unique hπe₂ rfl).1 (h.coordQ_unique hπe₂ rfl).2

end quot

/-! ## Exactness in the middle, any strict sequence -/

section general

variable {W : Type u} [CommRing W] {A E B : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)}
  {ι : A ⟶ E} {π : E ⟶ B}

/-- The factorisation of `f` through `π` when `f ∘ ι = 0`, as a linear map. -/
noncomputable def IsStrictExact.descLinear (h : IsStrictExact ι π)
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} (f : E ⟶ X)
    (hf : ∀ t, f.hom (ι.hom t) = 0) : B →ₗ[W] X :=
  (LinearMap.ker π.hom).liftQ f.hom (by
    intro x hx
    obtain ⟨t, rfl⟩ := h.exact x hx
    exact hf t) ∘ₗ (π.hom.quotKerEquivOfSurjective h.hom_surjective).symm.toLinearMap

theorem IsStrictExact.descLinear_apply (h : IsStrictExact ι π)
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} (f : E ⟶ X)
    (hf : ∀ t, f.hom (ι.hom t) = 0) (x : E) : h.descLinear f hf (π.hom x) = f.hom x := by
  have e : (π.hom.quotKerEquivOfSurjective h.hom_surjective).symm (π.hom x) =
      Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [IsStrictExact.descLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, e,
    Submodule.liftQ_apply]

/-- **Exactness in the middle, for every strict sequence and every target**: `f : E ⟶ X` kills
`A` iff it factors through `π`. -/
theorem IsStrictExact.comp_eq_zero_iff_gen (h : IsStrictExact ι π)
    {X : FilteredFrobeniusModule.{u} (RingHom.id W) (0 : W)} (f : E ⟶ X) :
    ι ≫ f = 0 ↔ ∃ g : B ⟶ X, f = π ≫ g := by
  constructor
  · intro hf
    have hf0 : ∀ t, f.hom (ι.hom t) = 0 := fun t ↦ congrArg (fun k ↦ k.hom t) hf
    have hd := h.descLinear_apply f hf0
    refine ⟨⟨h.descLinear f hf0, fun i y hy ↦ ?_, fun i y hy ↦ ?_⟩,
      hom_ext (LinearMap.ext fun x ↦ (hd x).symm)⟩
    · obtain ⟨x, hx, rfl⟩ := h.fil_quot i y hy
      rw [Submodule.mem_comap, hd]
      exact f.map_fil i hx
    · obtain ⟨x, hx, rfl⟩ := h.fil_quot i y hy
      have e : B.phi i ⟨π.hom x, hy⟩ = π.hom (E.phi i ⟨x, hx⟩) := (π.hom_phi i x hx).symm
      rw [e, hd, f.hom_phi i x hx]
      exact congrArg (X.phi i) (Subtype.ext (hd x).symm)
  · rintro ⟨g, rfl⟩
    exact hom_ext (LinearMap.ext fun t ↦
      show g.hom (π.hom (ι.hom t)) = 0 by rw [h.comp_eq_zero, map_zero])

/-- **`#E = #A · #B`** for every strict sequence: `ker π ≅ A` and `π` is onto. -/
theorem IsStrictExact.nat_card_eq_mul (h : IsStrictExact ι π) :
    Nat.card E = Nat.card A * Nat.card B := by
  have hker : Nat.card π.hom.toAddMonoidHom.ker = Nat.card A := by
    refine (Nat.card_congr (Equiv.ofBijective (fun t : A ↦
      (⟨ι.hom t, h.comp_eq_zero t⟩ : π.hom.toAddMonoidHom.ker)) ⟨fun s t hst ↦ ?_, ?_⟩)).symm
    · exact h.injective (congrArg Subtype.val hst)
    · rintro ⟨x, hx⟩
      obtain ⟨t, rfl⟩ := h.exact x hx
      exact ⟨t, rfl⟩
  rw [← AddSubgroup.card_ker_mul_card_of_surjective (f := π.hom.toAddMonoidHom)
    h.hom_surjective, hker]

end general

/-! ## On the crystalline period: the flag induction -/

section count

variable {p : ℕ} [hp : Fact p.Prime]

/-- **A rank-one flag of length `n`**: `E` is `0` (`n = 0`), or a strict extension of a rank-one
`M_b(u')` (`b ≤ p − 2`, `u' ≠ 0`) by a module with a rank-one flag of length `n − 1`. -/
inductive HasRankOneFlag :
    FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p) → ℕ → Prop
  | zero {E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} :
      Subsingleton E → HasRankOneFlag E 0
  | succ {A E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {n b : ℕ}
      {u' : ZMod p} (hb : b ≤ p - 2) (hu' : u' ≠ 0) (ι : A ⟶ E)
      (π : E ⟶ concentrated (0 : ZMod p) (u' • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (b : ℤ))
      (h : IsStrictExact ι π) : HasRankOneFlag A n → HasRankOneFlag E (n + 1)

/-- **`#E = p^n`** for a module with a rank-one flag of length `n`. -/
theorem HasRankOneFlag.nat_card {E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)}
    {n : ℕ} (hE : HasRankOneFlag E n) : Nat.card E = p ^ n := by
  induction hE with
  | zero hs =>
    rw [pow_zero]
    exact Nat.card_of_subsingleton (0 : _)
  | succ hb hu' ι π h _ ih =>
    obtain ⟨e₂, -, hπe₂, -⟩ := h.exists_lift_quot
    rw [Nat.card_congr (h.equivProdQ hπe₂), Nat.card_prod, ih, pow_succ]
    exact congrArg _ (Nat.card_zmod p)

/-- The zero module, with its (empty) jump at `b`. -/
abbrev zeroFL (b : ℤ) : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p) :=
  concentrated (0 : ZMod p) (0 : PUnit.{1} →ₗ[ZMod p] PUnit.{1}) b

/-- The zero map `0 ⟶ M_b(u)`. -/
def zeroFLHom (b : ℤ) (u : ZMod p) :
    zeroFL (p := p) b ⟶ concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) b
    where
  hom := 0
  map_fil _ _ _ := zero_mem _
  hom_phi _ _ _ := (map_zero _).symm

/-- The witness for length one: `0 → 0 → M_b(u) → M_b(u) → 0` is strict exact. -/
theorem isStrictExact_zeroFL (b : ℤ) (u : ZMod p) :
    IsStrictExact (zeroFLHom (p := p) b u)
      (𝟙 (concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) b)) where
  injective _ _ _ := rfl
  comp_eq_zero _ := rfl
  exact _ hx := ⟨PUnit.unit, hx.symm⟩
  fil_sub _ _ _ := (mem_concentrated_fil_iff _ _).2 (Or.inr rfl)
  fil_quot _ y hy := ⟨y, hy, rfl⟩

/-- **Witness**: `M_b(u)` has a rank-one flag of length one (`b ≤ p − 2`, `u ≠ 0`). -/
theorem hasRankOneFlag_concentrated {b : ℕ} (hb : b ≤ p - 2) {u : ZMod p} (hu : u ≠ 0) :
    HasRankOneFlag
      (concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (b : ℤ)) 1 :=
  HasRankOneFlag.succ hb hu _ _ (isStrictExact_zeroFL (b : ℤ) u)
    (HasRankOneFlag.zero ⟨fun _ _ ↦ rfl⟩)

/-- **Witness**: every `extModule` of `RankTwo` (`1 ≤ j ≤ p − 2`, `u₀, u ≠ 0`) has a rank-one
flag of length two. -/
theorem hasRankOneFlag_extModule {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p - 2) {u₀ u : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (c : ZMod p) : HasRankOneFlag (extModule j hj u₀ u c) 2 :=
  HasRankOneFlag.succ hjp hu (extIncl j hj u₀ u c) (extProj j hj u₀ u c)
    (isStrictExact_ext hj u₀ u c) (hasRankOneFlag_concentrated (b := 0) (Nat.zero_le _) hu₀)

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

variable {A E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {b : ℕ}
  {u' : ZMod p} {ι : A ⟶ E}
  {π : E ⟶ concentrated (0 : ZMod p) (u' • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (b : ℤ)}

/-- **`#T*(E) = #T*(A) · p`** for a strict extension of `M_b(u')` (`b ≤ p − 2`, `u' ≠ 0`) by any
`A`: the morphism criterion with the particular solution `exists_crisPart` for `x₀ = g(c)`. -/
theorem IsStrictExact.nat_card_hom_cris_quot (h : IsStrictExact ι π) (hu' : u' ≠ 0)
    (hb : b ≤ p - 2) :
    Nat.card (E ⟶ crisPeriod hϖ) = Nat.card (A ⟶ crisPeriod hϖ) * p := by
  obtain ⟨e₂, he₂, hπe₂, c, hc⟩ := h.exists_lift_quot
  have hp2 := hp.out.two_le
  choose part hpart using fun g : A ⟶ crisPeriod hϖ ↦
    exists_crisPart hϖ (j := b) (by omega) u' 1 (g.hom c)
  have hpart' : ∀ g : A ⟶ crisPeriod hϖ, ∃ hy : part g ∈ (crisPeriod hϖ).fil (b : ℤ),
      (crisPeriod hϖ).phi b ⟨part g, hy⟩ = g.hom c + u' • (id (part g) : crisPeriod hϖ) :=
        fun g ↦ by
    obtain ⟨h1, h2⟩ := hpart g
    exact ⟨h1, h2.trans (congrArg (· + u' • (id (part g) : crisPeriod hϖ))
      (one_smul (ZMod p) (g.hom c)))⟩
  rw [Nat.card_congr ((h.homEquivQ hπe₂ he₂ hc (crisPeriod hϖ)).trans
      (pairSolEquivProdQuot c part hpart')), Nat.card_prod, nat_card_sol_cris hϖ hu' hb]

/-- **Restriction to `A` is onto on the crystalline period**: every `g : A ⟶ crisPeriod` extends
along `ι`, for a rank-one quotient `M_b(u')` with `b < p`. -/
theorem IsStrictExact.exists_comp_eq_cris_quot (h : IsStrictExact ι π) (hb : b < p)
    (g : A ⟶ crisPeriod hϖ) : ∃ f : E ⟶ crisPeriod hϖ, ι ≫ f = g := by
  obtain ⟨e₂, he₂, hπe₂, c, hc⟩ := h.exists_lift_quot
  obtain ⟨y, hy, hφ⟩ := exists_crisPart hϖ hb u' 1 (g.hom c)
  have hy' : ∃ hy : y ∈ (crisPeriod hϖ).fil (b : ℤ),
      (crisPeriod hϖ).phi b ⟨y, hy⟩ = g.hom c + u' • (id y : crisPeriod hϖ) :=
    ⟨hy, hφ.trans (congrArg (· + u' • (id y : crisPeriod hϖ)) (one_smul (ZMod p) (g.hom c)))⟩
  exact ⟨(h.homEquivQ hπe₂ he₂ hc _).symm ⟨(g, y), hy'⟩,
    congrArg (fun q ↦ q.1.1) ((h.homEquivQ hπe₂ he₂ hc _).apply_symm_apply ⟨(g, y), hy'⟩)⟩

omit hϖ in
/-- Morphisms out of `0`: exactly one. -/
theorem nat_card_hom_of_subsingleton
    {E X : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} [Subsingleton E] :
    Nat.card (E ⟶ X) = 1 := by
  have : Subsingleton (E ⟶ X) := ⟨fun f g ↦ hom_ext (LinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero, map_zero])⟩
  exact Nat.card_of_subsingleton (0 : E ⟶ X)

/-- **`#T*(E) = p^n`** for a module with a rank-one flag of length `n` (Fontaine–Laffaille's
length formula, by induction on the flag). -/
theorem HasRankOneFlag.nat_card_hom_cris {n : ℕ} (hE : HasRankOneFlag E n) :
    Nat.card (E ⟶ crisPeriod hϖ) = p ^ n := by
  induction hE with
  | zero hs =>
    rw [pow_zero]
    exact nat_card_hom_of_subsingleton
  | succ hb hu' ι π h _ ih => rw [h.nat_card_hom_cris_quot hϖ hu' hb, ih, pow_succ]

/-- **`#T*(E) = #E`** on modules with a rank-one flag. -/
theorem HasRankOneFlag.nat_card_hom_cris_eq {n : ℕ} (hE : HasRankOneFlag E n) :
    Nat.card (E ⟶ crisPeriod hϖ) = Nat.card E := by
  rw [hE.nat_card_hom_cris hϖ, hE.nat_card]

omit hϖ in
/-- **The lengths add** along a strict sequence of flagged modules. -/
theorem IsStrictExact.flag_length_add
    {A E B : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {ι : A ⟶ E}
    {π : E ⟶ B} (h : IsStrictExact ι π) {m n l : ℕ} (hA : HasRankOneFlag A m)
    (hE : HasRankOneFlag E n) (hB : HasRankOneFlag B l) : n = m + l := by
  have e := h.nat_card_eq_mul
  rw [hA.nat_card, hE.nat_card, hB.nat_card, ← pow_add] at e
  exact Nat.pow_right_injective hp.out.two_le e

/-- **`T*` is exact on strict sequences of flagged modules**: restriction
`T*(E) → T*(A)` is onto. With `comp_injective` (`T*(B) → T*(E)` injective) and
`comp_eq_zero_iff_gen` (exactness in the middle), `0 → T*(B) → T*(E) → T*(A) → 0` is exact. The
proof counts: the kernel of the restriction is `T*(B)`, and `#T*(E) = #T*(A) · #T*(B)`. -/
theorem IsStrictExact.exists_comp_eq_of_flag
    {A E B : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)} {ι : A ⟶ E}
    {π : E ⟶ B} (h : IsStrictExact ι π) {m n l : ℕ} (hA : HasRankOneFlag A m)
    (hE : HasRankOneFlag E n) (hB : HasRankOneFlag B l) (g : A ⟶ crisPeriod hϖ) :
    ∃ f : E ⟶ crisPeriod hϖ, ι ≫ f = g := by
  have hn := h.flag_length_add hA hE hB
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have : Finite (A ⟶ crisPeriod hϖ) :=
    Nat.finite_of_card_ne_zero (by rw [hA.nat_card_hom_cris hϖ]; exact pow_ne_zero _ hp0)
  set r := Preadditive.leftComp (crisPeriod hϖ) ι
  have hker : Nat.card r.ker = p ^ l := by
    rw [← hB.nat_card_hom_cris hϖ]
    refine (Nat.card_congr (Equiv.ofBijective (fun g' : B ⟶ crisPeriod hϖ ↦
      (⟨π ≫ g', ?_⟩ : r.ker)) ⟨fun g₁ g₂ hg ↦ ?_, ?_⟩)).symm
    · exact ((h.comp_eq_zero_iff_gen (π ≫ g')).2 ⟨g', rfl⟩)
    · exact h.comp_injective (congrArg Subtype.val hg)
    · rintro ⟨f, hf⟩
      obtain ⟨g', rfl⟩ := (h.comp_eq_zero_iff_gen f).1 hf
      exact ⟨g', rfl⟩
  have hcard := AddSubgroup.card_ker_mul_card_range r
  rw [hker, hE.nat_card_hom_cris hϖ, hn, pow_add, mul_comm] at hcard
  have hrange : Nat.card r.range = Nat.card (A ⟶ crisPeriod hϖ) := by
    rw [hA.nat_card_hom_cris hϖ]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos l) hcard
  have htop := AddSubgroup.eq_top_of_card_eq _ hrange
  obtain ⟨f, hf⟩ := (AddSubgroup.eq_top_iff' _).1 htop g
  exact ⟨f, hf⟩

end count

end TauTrack.FontaineLaffaille
