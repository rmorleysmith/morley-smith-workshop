module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination

/-!
# What Kolyvagin's argument uses from a surjective mod-`p` representation

**Theorem.** Let `p` be an odd prime, `M` a two-dimensional `𝔽_p`-space and `Γ` a group acting on
`M` by additive maps such that the square `A²` of every additive automorphism `A` of `M` is the
action of some `g ∈ Γ`. Then:

* (*Sah's element*) some `g ∈ Γ` acts as `−1` (`exists_smul_eq_neg`);
* (*irreducibility*) the only `Γ`-stable subspaces of `M` are `0` and `M`
  (`eq_bot_or_eq_top_of_smul_mem`);
* (*Schur*) every additive endomorphism of `M` commuting with `Γ` is a scalar
  (`exists_eq_smul_of_commute`);
* (*joint image*) a `Γ`-stable subspace `W ⊆ M × M` on which no nonzero relation
  `a x + c y = 0` holds is all of `M × M` (`eq_top_of_forall_relation`).

For `E/ℚ` with `ρ̄_p : G_ℚ → Aut(E[p])` surjective and `K` quadratic, `Γ = G_K`: the square of
every `σ ∈ G_ℚ` fixes `K`. The first item gives `H¹(K(E[p])/K, E[p]) = 0` by Sah's
lemma; the last two give the joint Chebotarev step of Kolyvagin's argument: for linearly independent
classes `c₁, c₂ ∈ H¹(K, E[p])` the restriction `(c₁, c₂) : G_{K(E[p])} → E[p]²` is onto
(Gross, *Kolyvagin's work on modular elliptic curves*, 1991).

## The argument

Fix a basis `e₀, e₁` of `M`. The squares `u = (e₁ ↦ e₁ + e₀)`, `l = (e₀ ↦ e₀ + e₁)` and `−1`
(squares of the shears by `1/2` and of the rotation `e₀ ↦ e₁ ↦ −e₀`) are actions of elements of
`Γ`. For `x = a e₀ + c e₁` one has `u x − x = c e₀` and `l x − x = a e₁`, which give
irreducibility, and an endomorphism `f` commuting with `u` and `l` has
`f e₀ = f((u − 1) e₁) ∈ 𝔽_p e₀` and `f e₁ = (l − 1) f e₀`, so it is a scalar. For the joint image,
`{x : (x, 0) ∈ W}` and the second projection of `W` are stable. If the projection is `0`, the
relation `y = 0` holds; if the kernel is `M`, then `W = M × M`; otherwise `W` is the graph of a
`Γ`-equivariant map, a scalar `a`, and `x − a y = 0` holds.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open Module

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]

section Basis

variable (b : Basis (Fin 2) (ZMod p) M)

/-- The shear `e₀ ↦ e₀`, `e₁ ↦ e₁ + h e₀`. -/
noncomputable def shearUp (h : ZMod p) : M →ₗ[ZMod p] M := b.constr (ZMod p) ![b 0, b 1 + h • b 0]

/-- The shear `e₀ ↦ e₀ + h e₁`, `e₁ ↦ e₁`. -/
noncomputable def shearDown (h : ZMod p) : M →ₗ[ZMod p] M :=
  b.constr (ZMod p) ![b 0 + h • b 1, b 1]

/-- The rotation `e₀ ↦ e₁`, `e₁ ↦ −e₀`. -/
noncomputable def rotation : M →ₗ[ZMod p] M := b.constr (ZMod p) ![b 1, -b 0]

@[simp] theorem shearUp_zero_apply (h : ZMod p) : shearUp b h (b 0) = b 0 := by
  simp [shearUp]

@[simp] theorem shearUp_one_apply (h : ZMod p) : shearUp b h (b 1) = b 1 + h • b 0 := by
  simp [shearUp]

@[simp] theorem shearDown_zero_apply (h : ZMod p) : shearDown b h (b 0) = b 0 + h • b 1 := by
  simp [shearDown]

@[simp] theorem shearDown_one_apply (h : ZMod p) : shearDown b h (b 1) = b 1 := by
  simp [shearDown]

@[simp] theorem rotation_zero_apply : rotation b (b 0) = b 1 := by
  simp [rotation]

@[simp] theorem rotation_one_apply : rotation b (b 1) = -b 0 := by
  simp [rotation]

theorem shearUp_comp (h h' : ZMod p) : (shearUp b h).comp (shearUp b h') = shearUp b (h + h') := by
  refine b.ext fun i => ?_
  fin_cases i <;> simp [add_smul]; abel

theorem shearDown_comp (h h' : ZMod p) :
    (shearDown b h).comp (shearDown b h') = shearDown b (h + h') := by
  refine b.ext fun i => ?_
  fin_cases i <;> simp [add_smul]; abel

theorem shearUp_zero : shearUp b 0 = LinearMap.id := by
  refine b.ext fun i => ?_
  fin_cases i <;> simp

theorem shearDown_zero : shearDown b 0 = LinearMap.id := by
  refine b.ext fun i => ?_
  fin_cases i <;> simp

theorem rotation_comp_rotation : (rotation b).comp (rotation b) = -LinearMap.id := by
  refine b.ext fun i => ?_
  fin_cases i <;> simp

/-- The shear `shearUp h` as a linear automorphism. -/
noncomputable def shearUpEquiv (h : ZMod p) : M ≃ₗ[ZMod p] M :=
  LinearEquiv.ofLinearMap (shearUp b h) (shearUp b (-h))
    (by rw [shearUp_comp, add_neg_cancel, shearUp_zero])
    (by rw [shearUp_comp, neg_add_cancel, shearUp_zero])

/-- The shear `shearDown h` as a linear automorphism. -/
noncomputable def shearDownEquiv (h : ZMod p) : M ≃ₗ[ZMod p] M :=
  LinearEquiv.ofLinearMap (shearDown b h) (shearDown b (-h))
    (by rw [shearDown_comp, add_neg_cancel, shearDown_zero])
    (by rw [shearDown_comp, neg_add_cancel, shearDown_zero])

/-- The rotation as a linear automorphism, with inverse `−rotation`. -/
noncomputable def rotationEquiv : M ≃ₗ[ZMod p] M :=
  LinearEquiv.ofLinearMap (rotation b) (-rotation b)
    (by rw [LinearMap.comp_neg, rotation_comp_rotation, neg_neg])
    (by rw [LinearMap.neg_comp, rotation_comp_rotation, neg_neg])

/-- Coordinates in the basis `e₀, e₁`. -/
theorem eq_repr (x : M) : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Fin.sum_univ_two]

theorem shearUp_one_sub (x : M) : shearUp b 1 x - x = b.repr x 1 • b 0 := by
  conv_lhs => rw [eq_repr b x]
  simp only [map_add, map_smul, shearUp_zero_apply, shearUp_one_apply, one_smul, smul_add]
  abel

theorem shearDown_one_sub (x : M) : shearDown b 1 x - x = b.repr x 0 • b 1 := by
  conv_lhs => rw [eq_repr b x]
  simp only [map_add, map_smul, shearDown_zero_apply, shearDown_one_apply, one_smul, smul_add]
  abel

end Basis

theorem zmod_inv_mul_cancel {a : ZMod p} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  exact inv_mul_cancel₀ ha

variable {Γ : Type*} [Group Γ] [DistribMulAction Γ M]

theorem two_inv_add_two_inv (hp : p ≠ 2) : (2 : ZMod p)⁻¹ + 2⁻¹ = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  rw [← two_mul]
  exact mul_inv_cancel₀ h2

variable (hsq : ∀ A : M ≃+ M, ∃ g : Γ, ∀ m, g • m = A (A m))

include hsq in
/-- **Sah's element.** Some `g ∈ Γ` acts as `−1`. -/
theorem exists_smul_eq_neg (b : Basis (Fin 2) (ZMod p) M) :
    ∃ g : Γ, ∀ m : M, g • m = -m := by
  obtain ⟨g, hgm⟩ := hsq (rotationEquiv b).toAddEquiv
  refine ⟨g, fun m => ?_⟩
  rw [hgm]
  change rotation b (rotation b m) = -m
  rw [← LinearMap.comp_apply, rotation_comp_rotation]
  rfl

include hsq in
theorem exists_smul_eq_shearUp (hp : p ≠ 2) (b : Basis (Fin 2) (ZMod p) M) :
    ∃ g : Γ, ∀ m, g • m = shearUp b 1 m := by
  obtain ⟨g, hgm⟩ := hsq (shearUpEquiv b 2⁻¹).toAddEquiv
  refine ⟨g, fun m => ?_⟩
  rw [hgm]
  change shearUp b 2⁻¹ (shearUp b 2⁻¹ m) = _
  rw [← LinearMap.comp_apply, shearUp_comp, two_inv_add_two_inv hp]

include hsq in
theorem exists_smul_eq_shearDown (hp : p ≠ 2) (b : Basis (Fin 2) (ZMod p) M) :
    ∃ g : Γ, ∀ m, g • m = shearDown b 1 m := by
  obtain ⟨g, hgm⟩ := hsq (shearDownEquiv b 2⁻¹).toAddEquiv
  refine ⟨g, fun m => ?_⟩
  rw [hgm]
  change shearDown b 2⁻¹ (shearDown b 2⁻¹ m) = _
  rw [← LinearMap.comp_apply, shearDown_comp, two_inv_add_two_inv hp]

include hsq in
/-- **Irreducibility.** A `Γ`-stable subspace of `M` is `0` or `M`. -/
theorem eq_bot_or_eq_top_of_smul_mem (hp : p ≠ 2) (b : Basis (Fin 2) (ZMod p) M)
    (N : Submodule (ZMod p) M) (hN : ∀ g : Γ, ∀ m ∈ N, g • m ∈ N) : N = ⊥ ∨ N = ⊤ := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff N).1 hbot
  obtain ⟨gu, hu⟩ := exists_smul_eq_shearUp hsq hp b
  obtain ⟨gl, hl⟩ := exists_smul_eq_shearDown hsq hp b
  have hU : ∀ y ∈ N, b.repr y 1 • b 0 ∈ N := fun y hy => by
    rw [← shearUp_one_sub, ← hu]
    exact N.sub_mem (hN gu y hy) hy
  have hL : ∀ y ∈ N, b.repr y 0 • b 1 ∈ N := fun y hy => by
    rw [← shearDown_one_sub, ← hl]
    exact N.sub_mem (hN gl y hy) hy
  have hb0b1 : b 0 ∈ N → b 1 ∈ N := fun h0 => by
    simpa using hL (b 0) h0
  have hb1b0 : b 1 ∈ N → b 0 ∈ N := fun h1 => by
    simpa using hU (b 1) h1
  have hboth : b 0 ∈ N ∧ b 1 ∈ N := by
    by_cases hc : b.repr x 1 = 0
    · have ha : b.repr x 0 ≠ 0 := by
        intro ha
        apply hx0
        rw [eq_repr b x, ha, hc, zero_smul, zero_smul, add_zero]
      have h1 : b 1 ∈ N := by
        have := N.smul_mem (b.repr x 0)⁻¹ (hL x hx)
        rwa [smul_smul, zmod_inv_mul_cancel ha, one_smul] at this
      exact ⟨hb1b0 h1, h1⟩
    · have h0 : b 0 ∈ N := by
        have := N.smul_mem (b.repr x 1)⁻¹ (hU x hx)
        rwa [smul_smul, zmod_inv_mul_cancel hc, one_smul] at this
      exact ⟨h0, hb0b1 h0⟩
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hboth.1
  · exact hboth.2

include hsq in
/-- **Schur.** An additive endomorphism of `M` commuting with `Γ` is a scalar. -/
theorem exists_eq_smul_of_commute (hp : p ≠ 2) (b : Basis (Fin 2) (ZMod p) M) (f : M →+ M)
    (hf : ∀ g : Γ, ∀ m, f (g • m) = g • f m) : ∃ a : ZMod p, ∀ m, f m = a • m := by
  obtain ⟨gu, hu⟩ := exists_smul_eq_shearUp hsq hp b
  obtain ⟨gl, hl⟩ := exists_smul_eq_shearDown hsq hp b
  have hfU : ∀ y, f (b.repr y 1 • b 0) = b.repr (f y) 1 • b 0 := fun y => by
    rw [← shearUp_one_sub, ← shearUp_one_sub, ← hu, ← hu, map_sub, hf gu]
  have hfL : ∀ y, f (b.repr y 0 • b 1) = b.repr (f y) 0 • b 1 := fun y => by
    rw [← shearDown_one_sub, ← shearDown_one_sub, ← hl, ← hl, map_sub, hf gl]
  set a := b.repr (f (b 1)) 1
  have h0 : f (b 0) = a • b 0 := by simpa using hfU (b 1)
  have h1 : f (b 1) = a • b 1 := by
    have := hfL (b 0)
    simp only [Basis.repr_self, Finsupp.single_eq_same, one_smul] at this
    rw [this, h0, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  refine ⟨a, fun m => ?_⟩
  have hlin : f.toZModLinearMap p = a • LinearMap.id := by
    refine b.ext fun i => ?_
    fin_cases i
    · simpa using h0
    · simpa using h1
  exact congrArg (fun φ : M →ₗ[ZMod p] M => φ m) hlin

include hsq in
/-- **Joint image.** A `Γ`-stable subspace of `M × M` on which no nonzero relation `a x + c y = 0`
holds is everything. -/
theorem eq_top_of_forall_relation (hp : p ≠ 2) (b : Basis (Fin 2) (ZMod p) M)
    (W : Submodule (ZMod p) (M × M)) (hW : ∀ g : Γ, ∀ w ∈ W, g • w ∈ W)
    (hrel : ∀ a c : ZMod p, (∀ w ∈ W, a • w.1 + c • w.2 = 0) → a = 0 ∧ c = 0) : W = ⊤ := by
  -- The kernel `{x : (x, 0) ∈ W}` and the second projection are stable.
  have hker := eq_bot_or_eq_top_of_smul_mem hsq hp b (W.comap (LinearMap.inl _ _ _))
    (fun g m hm => by
      simp only [Submodule.mem_comap, LinearMap.inl_apply] at hm ⊢
      simpa using hW g _ hm)
  have hsnd := eq_bot_or_eq_top_of_smul_mem hsq hp b (W.map (LinearMap.snd _ _ _))
    (fun g m hm => by
      obtain ⟨w, hw, rfl⟩ := hm
      exact ⟨g • w, hW g w hw, rfl⟩)
  rcases hsnd with hsnd | hsnd
  · exfalso
    have := hrel 0 1 fun w hw => by
      have : w.2 ∈ W.map (LinearMap.snd _ _ _) := ⟨w, hw, rfl⟩
      rw [hsnd, Submodule.mem_bot] at this
      simp [this]
    exact one_ne_zero this.2
  have hsurj₂ : ∀ y : M, ∃ w ∈ W, w.2 = y := fun y => by
    have : y ∈ W.map (LinearMap.snd _ _ _) := hsnd ▸ Submodule.mem_top
    obtain ⟨w, hw, rfl⟩ := this
    exact ⟨w, hw, rfl⟩
  rcases hker with hker | hker
  · exfalso
    -- `W` is the graph of a map `y ↦ x`; it is additive, equivariant, hence a scalar.
    have huniq : ∀ w ∈ W, ∀ w' ∈ W, w.2 = w'.2 → w = w' := fun w hw w' hw' h => by
      have hmem : (w - w').1 ∈ W.comap (LinearMap.inl _ _ _) := by
        simp only [Submodule.mem_comap, LinearMap.inl_apply]
        have : ((w - w').1, (0 : M)) = w - w' := by
          ext
          · rfl
          · simp [h]
        rw [this]
        exact W.sub_mem hw hw'
      rw [hker, Submodule.mem_bot, Prod.fst_sub, sub_eq_zero] at hmem
      exact Prod.ext hmem h
    choose φ hφW hφ using hsurj₂
    let F : M →+ M :=
      { toFun := fun y => (φ y).1
        map_zero' := by
          have := huniq (φ 0) (hφW 0) 0 W.zero_mem (by rw [hφ]; rfl)
          rw [this]; rfl
        map_add' := fun y y' => by
          have := huniq (φ (y + y')) (hφW _) (φ y + φ y') (W.add_mem (hφW y) (hφW y'))
            (by rw [hφ, Prod.snd_add, hφ, hφ])
          rw [this]; rfl }
    have hFg : ∀ g : Γ, ∀ m, F (g • m) = g • F m := fun g m => by
      have := huniq (φ (g • m)) (hφW _) (g • φ m) (hW g _ (hφW m))
        (by rw [hφ, Prod.smul_snd, hφ])
      change (φ (g • m)).1 = g • (φ m).1
      rw [this]; rfl
    obtain ⟨a, ha⟩ := exists_eq_smul_of_commute hsq hp b F hFg
    have := hrel 1 (-a) fun w hw => by
      have hw' := huniq w hw (φ w.2) (hφW _) (hφ _).symm
      have : w.1 = a • w.2 := by
        rw [congrArg Prod.fst hw']
        exact ha w.2
      rw [this, one_smul, neg_smul, add_neg_cancel]
    exact one_ne_zero this.1
  · rw [eq_top_iff]
    rintro ⟨x, y⟩ -
    obtain ⟨w, hw, rfl⟩ := hsurj₂ y
    have hx : (x - w.1, (0 : M)) ∈ W := by
      have : x - w.1 ∈ W.comap (LinearMap.inl _ _ _) := hker ▸ Submodule.mem_top
      simpa using this
    have hxy : (x, w.2) = (x - w.1, (0 : M)) + w := by
      ext <;> simp
    rw [hxy]
    exact W.add_mem hx hw

end TauTrack.Kolyvagin
