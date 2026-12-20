module

public import TauTrack.HodgeRho.EisensteinCM
public import TauTrack.Zeta12.GaloisRho

/-!
# The `ℓ`-adic realisation of `NS(E_ρ × E_ρ)` and the genuine Galois action on classes

S75's `EtaleRealisation.lean` for `E_ρ`, curves `y² + a₃y = x³ + a₆` with complex multiplication by
`ℤ[ρ]`. Zeta12's `GaloisRho.lean` has the classes: `NSRho`, the Hodge classes of `E_ρ × E_ρ` in
S42's coordinates (`x₃₄ = x₁₂`, `x₂₃ = x₁₂ + x₁₄`, rank `4`), and complex conjugation `conjRho`,
which sends the graph `Γ_α` to `Γ_ᾱ`. There the Galois action is modelled by a rule
(`frobClassRho`). Here it is derived from the action of `Gal(L/F)` on the Tate module, through the
Eisenstein action `tateEis` of `EisensteinCM.lean`.

The realisation. The graph part of a class is the Eisenstein integer `α(x) = x₁₄ − x₁₂ω`
(`classEis`; on the graph of `a + bρ` it is `a + bω`, `classEis_graphClass`), and

`cl(x) = (x₁₃, x₂₄, T_ℓ[α(x)]) ∈ ℤ_ℓ × ℤ_ℓ × End_{ℤ_ℓ}(T_ℓ E)`,

the Künneth components `H⁰ ⊗ H²(1)`, `H² ⊗ H⁰(1)`, `H¹ ⊗ H¹(1) ≅ End(T_ℓ E)` of the cycle class
(Weil pairing, Silverman *AEC* III.8). That identification of the target with étale cohomology is
classical and not formalised; the target, the map and the action on it are. `Gal(L/F)` acts
trivially on the first two factors and by `M ↦ σMσ⁻¹` on the third (`galoisActRho`).

* `classEis_conjRho`: **conjugation of classes conjugates the Eisenstein integer.**
* `cycleClassRho_galClassRho`: **`cl(g_σ x) = σ · cl(x)`**, `g_σ` the identity if `σζ = ζ` and
  `conjRho` if not: Zeta12's modelled action, derived from `σ ∘ T_ℓ[α]_ζ = T_ℓ[α]_{σζ} ∘ σ`
  (`tate_eisCM_galois`) and `T_ℓ[α]_{ζ²} = T_ℓ[ᾱ]_ζ` (`tateEis_other_root`).
* `cycleClassRho_injOn`: **`cl` is injective on `NSRho`**, from `tateEis_injective`.
* `mem_etaleInvRho_iff`: **a class is Galois-invariant exactly when its `ℓ`-adic realisation is.**
* `etaleInvRho_eq_fixedRho`, `etaleInvRho_eq_NSRho`: the invariant classes are Zeta12's real
  classes `fixedRho` (rank `3`) if some `σ` moves `ζ`, and all of `NSRho` (rank `4`) if none does.
* The arithmetic ladder (S75's `ArithmeticLadder.lean`): `endOverRho F ζ`, the `α ∈ ℤ[ρ]` fixed by
  every `σ`; `tateEis_galois_iff`: **`T_ℓ[α]` is Galois-equivariant iff `α ∈ End_F`**;
  `finrank_etaleInvRho`: **`ρ_F(E_ρ × E_ρ) = 2 + rank End_F(E_ρ)`**.
* `fourCurvesRho_galoisAct`: the four curves `E × 0`, `0 × E`, `Δ`, `Γ_ρ` under a `σ` moving `ζ`:
  three fixed, and `Γ_ρ ↦ Γ_{ρ̄} = 3[E × 0] + 3[0 × E] − Δ − Γ_ρ`, a different class.

Classical: Deuring's CM theory; Tate's conjecture for CM products; Silverman, *AEC* III.7.
-/

@[expose] public section

open TauCeti WeierstrassCurve QuadraticAlgebra Sum
open scoped WeierstrassCurve
open TauTrack.S42 TauTrack.S43 TauTrack.S51 TauTrack.Zeta12 TauCeti.Hodge
  TauCeti.Hodge.StandardWeightOne

namespace TauTrack.HodgeRho

/-! ### The Eisenstein integer of a class -/

/-- **The Eisenstein integer of a class**: `α(x) = x₁₄ − x₁₂·ω`. -/
def classEis (x : StandardWeightOne.Lattice (Fin 3)) : EisInt :=
  ⟨x (inl 2), -x (inl 0)⟩

/-- **On the graph of `a + bρ` it is `a + bω`** (S51's coordinates `(a, b, c, d)` of `α`). -/
theorem classEis_graphClass (v : Fin 4 → ℤ) : classEis (graphClass v) = ⟨v 0, v 1⟩ := by
  rw [graphClass_eq]
  ext <;> simp [classEis]

theorem classEis_graphRho : classEis classGraphRho = ω := by
  rw [classGraphRho, classEis_graphClass]
  rfl

theorem classEis_diag : classEis classDiag = 1 := by
  rw [← graphClass_one, classEis_graphClass]
  rfl

theorem classEis_classEx0 : classEis classEx0 = 0 := by
  rw [classEx0_eq]
  ext <;> simp [classEis]

theorem classEis_class0xE : classEis class0xE = 0 := by
  rw [class0xE_eq]
  ext <;> simp [classEis]

/-- **Conjugation of classes conjugates the Eisenstein integer**: `α(x̄) = ᾱ(x)`. -/
theorem classEis_conjRho (x : StandardWeightOne.Lattice (Fin 3)) :
    classEis (conjRho x) = star (classEis x) := by
  ext <;> simp [classEis, conjRho_apply]
  ring

/-! ### The action on classes -/

section Classes

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

open Classical in
/-- **The action of `σ` on classes**: the identity if `σ` fixes `ζ`, `conjRho` if not. -/
noncomputable def galClassRho (σ : L ≃ₐ[F] L) (ζ : L) :
    StandardWeightOne.Lattice (Fin 3) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) :=
  if σ ζ = ζ then LinearMap.id else conjRho

theorem galClassRho_mem (σ : L ≃ₐ[F] L) (ζ : L) {x : StandardWeightOne.Lattice (Fin 3)}
    (hx : x ∈ NSRho) : galClassRho σ ζ x ∈ NSRho := by
  unfold galClassRho
  split_ifs
  · exact hx
  · exact conjRho_mem hx

variable (F) in
/-- **The Galois-invariant classes**: those of `NSRho` fixed by `g_σ` for every `σ ∈ Gal(L/F)`. -/
noncomputable def etaleInvRho (ζ : L) : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  NSRho ⊓ ⨅ σ : L ≃ₐ[F] L, LinearMap.ker (galClassRho σ ζ - LinearMap.id)

theorem mem_etaleInvRho (ζ : L) (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ etaleInvRho F ζ ↔ x ∈ NSRho ∧ ∀ σ : L ≃ₐ[F] L, galClassRho σ ζ x = x := by
  simp [etaleInvRho, Submodule.mem_iInf, sub_eq_zero]

/-- **If some `σ` moves `ζ`, the invariant classes are the real classes** `fixedRho`. -/
theorem etaleInvRho_eq_fixedRho {ζ : L} (σ₀ : L ≃ₐ[F] L) (h₀ : σ₀ ζ ≠ ζ) :
    etaleInvRho F ζ = fixedRho := by
  ext x
  rw [mem_etaleInvRho, fixedRho, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    simpa [galClassRho, h₀] using h σ₀
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun σ ↦ ?_⟩
    unfold galClassRho
    split_ifs
    · rfl
    · exact h

/-- **If every `σ` fixes `ζ`, every class is invariant.** -/
theorem etaleInvRho_eq_NSRho {ζ : L} (h : ∀ σ : L ≃ₐ[F] L, σ ζ = ζ) : etaleInvRho F ζ = NSRho := by
  ext x
  rw [mem_etaleInvRho]
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun σ ↦ by simp [galClassRho, h σ]⟩⟩

theorem finrank_fixedRho : Module.finrank ℤ fixedRho = 3 := by
  rw [← galoisInvRho_primesNotThree, finrank_galoisInvRho_primesNotThree]

theorem finrank_etaleInvRho_of_moves {ζ : L} (σ₀ : L ≃ₐ[F] L) (h₀ : σ₀ ζ ≠ ζ) :
    Module.finrank ℤ (etaleInvRho F ζ) = 3 := by
  rw [etaleInvRho_eq_fixedRho σ₀ h₀, finrank_fixedRho]

theorem finrank_etaleInvRho_of_fixes {ζ : L} (h : ∀ σ : L ≃ₐ[F] L, σ ζ = ζ) :
    Module.finrank ℤ (etaleInvRho F ζ) = 4 := by
  rw [etaleInvRho_eq_NSRho h, finrank_NSRho]

end Classes

/-! ### The realisation -/

/-- A conjugate `ζ′ ≠ ζ` of a root `ζ` of `X² + X + 1` is the other root `−1 − ζ`. -/
theorem eq_other_root {L : Type*} [Field L] {ζ ζ' : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hζ' : ζ' ^ 2 + ζ' + 1 = 0) (hne : ζ' ≠ ζ) : ζ' = -1 - ζ := by
  have h : (ζ' - ζ) * (ζ' + ζ + 1) = 0 := by linear_combination hζ' - hζ
  have h2 : ζ' + ζ + 1 = 0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  linear_combination h2

section Realisation

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [IsJZeroNF W] [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
  {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- **The `ℓ`-adic realisation of a class**: `cl(x) = (x₁₃, x₂₄, T_ℓ[α(x)])`. -/
noncomputable def cycleClassRho (x : StandardWeightOne.Lattice (Fin 3)) :
    ℤ_[ℓ] × ℤ_[ℓ] × Module.End ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point) :=
  ((x (inl 1) : ℤ_[ℓ]), (x (inr 1) : ℤ_[ℓ]), tateEis W ℓ hζ (classEis x))

omit [IsJZeroNF W] [W.IsElliptic] in
/-- **The Galois action on the realisation**: trivial on the two point classes, conjugation by
the `ℓ`-adic representation on `End(T_ℓ E)`. -/
noncomputable def galoisActRho (σ : L ≃ₐ[F] L)
    (c : ℤ_[ℓ] × ℤ_[ℓ] × Module.End ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point)) :
    ℤ_[ℓ] × ℤ_[ℓ] × Module.End ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point) :=
  (c.1, c.2.1,
    W.tateModuleGaloisRepresentation ℓ σ * c.2.2 * W.tateModuleGaloisRepresentation ℓ σ⁻¹)

/-- **The realisation is Galois-equivariant**: `cl(g_σ x) = σ · cl(x)`. -/
theorem cycleClassRho_galClassRho (σ : L ≃ₐ[F] L) (x : StandardWeightOne.Lattice (Fin 3)) :
    cycleClassRho W ℓ hζ (galClassRho σ ζ x) = galoisActRho W ℓ σ (cycleClassRho W ℓ hζ x) := by
  have hinv :
      W.tateModuleGaloisRepresentation ℓ σ * W.tateModuleGaloisRepresentation ℓ σ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  unfold galClassRho
  split_ifs with h
  · have hc := tate_eisCM_galois W ℓ hζ σ hζ h (classEis x)
    simp only [cycleClassRho, galoisActRho, LinearMap.id_apply]
    rw [hc, mul_assoc, hinv, mul_one]
  · have hσ' := sq_add_algEquiv_apply hζ σ
    have hneg : σ ζ = -1 - ζ := eq_other_root hζ hσ' h
    have hζ' : (-1 - ζ) ^ 2 + (-1 - ζ) + 1 = 0 := hneg ▸ hσ'
    have hc := tate_eisCM_galois W ℓ hζ σ hζ' hneg (classEis x)
    simp only [cycleClassRho, galoisActRho]
    rw [hc, mul_assoc, hinv, mul_one, tateEis_other_root W ℓ hζ hζ', classEis_conjRho]
    simp [conjRho_apply]

/-- **The realisation is injective on `NSRho`.** -/
theorem cycleClassRho_injOn [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0)
    {x y : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NSRho) (hy : y ∈ NSRho)
    (h : cycleClassRho W ℓ hζ x = cycleClassRho W ℓ hζ y) : x = y := by
  simp only [cycleClassRho, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : x (inl 1) = y (inl 1) := by exact_mod_cast h1
  have h2' : x (inr 1) = y (inr 1) := by exact_mod_cast h2
  have h3' := tateEis_injective W ℓ hℓ hζ h3
  have h20 : x (inl 2) = y (inl 2) := congrArg QuadraticAlgebra.re h3'
  have h00 : x (inl 0) = y (inl 0) := neg_injective (congrArg QuadraticAlgebra.im h3')
  rw [mem_NSRho] at hx hy
  funext j
  rcases j with j | j <;> fin_cases j
  · exact h00
  · exact h1'
  · exact h20
  · exact hx.1.trans (h00.trans hy.1.symm)
  · exact h2'
  · exact hx.2.trans ((congrArg₂ (· + ·) h00 h20).trans hy.2.symm)

/-- **A class is Galois-invariant exactly when its `ℓ`-adic realisation is.** -/
theorem mem_etaleInvRho_iff [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0)
    {x : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NSRho) :
    x ∈ etaleInvRho F ζ ↔ ∀ σ : L ≃ₐ[F] L,
      galoisActRho W ℓ σ (cycleClassRho W ℓ hζ x) = cycleClassRho W ℓ hζ x := by
  rw [mem_etaleInvRho]
  simp only [hx, true_and]
  refine forall_congr' fun σ ↦ ?_
  rw [← cycleClassRho_galClassRho]
  exact ⟨fun h ↦ by rw [h], cycleClassRho_injOn W ℓ hζ hℓ (galClassRho_mem σ ζ hx) hx⟩

/-- **A Galois element that fixes `ζ` fixes the realisation of every class.** -/
theorem cycleClassRho_fixed_of_apply_eq (σ : L ≃ₐ[F] L) (hσ : σ ζ = ζ)
    (x : StandardWeightOne.Lattice (Fin 3)) :
    galoisActRho W ℓ σ (cycleClassRho W ℓ hζ x) = cycleClassRho W ℓ hζ x := by
  rw [← cycleClassRho_galClassRho]
  simp [galClassRho, hσ]

end Realisation

/-! ### The arithmetic ladder: `ρ_F = 2 + rank End_F` -/

section Ladder

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]

/-- **`End_F(E_ρ)` inside `ℤ[ρ]`**: the `α` with `σ(α) = α` for every `σ ∈ Gal(L/F)`, where `σ`
acts on `ℤ[ρ] ⊂ L` through `ζ`: trivially if `σ` fixes `ζ`, by conjugation if not. -/
def endOverRho (ζ : L) : Submodule ℤ EisInt where
  carrier := {α | ∀ σ : L ≃ₐ[F] L, σ ζ = ζ ∨ star α = α}
  add_mem' := by
    intro α β hα hβ σ
    rcases hα σ with h | h
    · exact Or.inl h
    · rcases hβ σ with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by rw [star_add, h, h'])
  zero_mem' := fun _ ↦ Or.inr (star_zero _)
  smul_mem' := by
    intro n α hα σ
    rcases hα σ with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [star_zsmul, h])

theorem mem_endOverRho (ζ : L) (α : EisInt) :
    α ∈ endOverRho F ζ ↔ ∀ σ : L ≃ₐ[F] L, σ ζ = ζ ∨ star α = α :=
  Iff.rfl

/-- `ᾱ = α` exactly for the rational integers. -/
theorem star_eq_self_iff (α : EisInt) : star α = α ↔ α.im = 0 := by
  constructor
  · intro h
    have := congrArg QuadraticAlgebra.im h
    simp only [im_star] at this
    omega
  · intro h
    ext <;> simp [h]

/-- If some `σ` moves `ζ`, `End_F = ℤ`. -/
theorem mem_endOverRho_of_moves {ζ : L} (σ₀ : L ≃ₐ[F] L) (h₀ : σ₀ ζ ≠ ζ) (α : EisInt) :
    α ∈ endOverRho F ζ ↔ α.im = 0 := by
  rw [mem_endOverRho, ← star_eq_self_iff]
  exact ⟨fun h ↦ (h σ₀).resolve_left h₀, fun h _ ↦ Or.inr h⟩

theorem endOverRho_eq_top {ζ : L} (h : ∀ σ : L ≃ₐ[F] L, σ ζ = ζ) : endOverRho F ζ = ⊤ :=
  eq_top_iff.mpr fun _ _ σ ↦ Or.inl (h σ)

theorem finrank_endOverRho_of_fixes {ζ : L} (h : ∀ σ : L ≃ₐ[F] L, σ ζ = ζ) :
    Module.finrank ℤ (endOverRho F ζ) = 2 := by
  rw [endOverRho_eq_top F h, finrank_top, QuadraticAlgebra.finrank_eq_two]

theorem finrank_endOverRho_of_moves {ζ : L} (σ₀ : L ≃ₐ[F] L) (h₀ : σ₀ ζ ≠ ζ) :
    Module.finrank ℤ (endOverRho F ζ) = 1 := by
  let e : endOverRho F ζ ≃ₗ[ℤ] ℤ :=
    { toFun α := α.1.re
      map_add' _ _ := rfl
      map_smul' n α := by simp
      invFun n := ⟨⟨n, 0⟩, (mem_endOverRho_of_moves F σ₀ h₀ _).mpr rfl⟩
      left_inv α := by
        apply Subtype.ext
        exact QuadraticAlgebra.ext rfl ((mem_endOverRho_of_moves F σ₀ h₀ _).mp α.2).symm
      right_inv _ := rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- **`g_σ` fixes a class of `NSRho` iff `σ` fixes `ζ` or `ᾱ = α`.** -/
theorem galClassRho_eq_self_iff (σ : L ≃ₐ[F] L) {ζ : L} {x : StandardWeightOne.Lattice (Fin 3)}
    (hx : x ∈ NSRho) :
    galClassRho σ ζ x = x ↔ σ ζ = ζ ∨ star (classEis x) = classEis x := by
  unfold galClassRho
  split_ifs with h
  · simp [h]
  · simp only [h, false_or]
    rw [star_eq_self_iff]
    obtain ⟨h1, h2⟩ := (mem_NSRho x).mp hx
    constructor
    · intro hc
      have := congrFun hc (inl 0)
      simp only [conjRho_apply, Sum.elim_inl, Matrix.cons_val_zero] at this
      simp [classEis]
      omega
    · intro hc
      simp only [classEis, neg_eq_zero] at hc
      funext j
      rcases j with j | j <;> fin_cases j <;> simp [conjRho_apply, hc, h1, h2]

variable {F} in
/-- **A class is Galois-invariant iff its Eisenstein integer lies in `End_F`.** -/
theorem mem_etaleInvRho_iff_endOver {ζ : L} (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ etaleInvRho F ζ ↔ x ∈ NSRho ∧ classEis x ∈ endOverRho F ζ := by
  rw [mem_etaleInvRho]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun σ ↦ (galClassRho_eq_self_iff F σ hx).mp (h σ)⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun σ ↦ (galClassRho_eq_self_iff F σ hx).mpr (h σ)⟩

/-- The class with fibre coordinates `(a, b)` and Eisenstein integer `α`. -/
def eisClass (a b : ℤ) (α : EisInt) : StandardWeightOne.Lattice (Fin 3) :=
  Sum.elim ![-α.im, a, α.re] ![-α.im, b, -α.im + α.re]

theorem eisClass_mem (a b : ℤ) (α : EisInt) : eisClass a b α ∈ NSRho :=
  (mem_NSRho _).mpr ⟨rfl, rfl⟩

theorem classEis_eisClass (a b : ℤ) (α : EisInt) : classEis (eisClass a b α) = α :=
  QuadraticAlgebra.ext rfl (neg_neg _)

/-- **The invariant classes are `ℤ² × End_F`**: S51's `hodgeClassesProdEquiv` over `F`. -/
noncomputable def etaleInvRhoEquiv (ζ : L) :
    etaleInvRho F ζ ≃ₗ[ℤ] (Fin 2 → ℤ) × endOverRho F ζ where
  toFun x := (![x.1 (inl 1), x.1 (inr 1)],
    ⟨classEis x.1, ((mem_etaleInvRho_iff_endOver x.1).mp x.2).2⟩)
  map_add' x y := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i; fin_cases i <;> rfl
    · exact QuadraticAlgebra.ext rfl (neg_add _ _)
  map_smul' n x := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i; fin_cases i <;> rfl
    · ext <;> simp [classEis]
  invFun v := ⟨eisClass (v.1 0) (v.1 1) v.2.1, by
    rw [mem_etaleInvRho_iff_endOver, classEis_eisClass]
    exact ⟨eisClass_mem _ _ _, v.2.2⟩⟩
  left_inv x := by
    have hx := ((mem_etaleInvRho_iff_endOver x.1).mp x.2).1
    obtain ⟨h1, h2⟩ := (mem_NSRho x.1).mp hx
    apply Subtype.ext
    funext j
    rcases j with j | j <;> fin_cases j <;> simp [eisClass, classEis, h1, h2]
  right_inv v := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i; fin_cases i <;> rfl
    · exact classEis_eisClass (v.1 0) (v.1 1) v.2.1

/-- **The arithmetic ladder: `ρ_F(E_ρ × E_ρ) = 2 + rank End_F(E_ρ)`.** -/
theorem finrank_etaleInvRho (ζ : L) :
    Module.finrank ℤ (etaleInvRho F ζ) = 2 + Module.finrank ℤ (endOverRho F ζ) := by
  rw [(etaleInvRhoEquiv F ζ).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

end Ladder

section LadderRealisation

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [IsJZeroNF W] [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
  {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- **`T_ℓ[α]` is Galois-equivariant iff `α ∈ End_F`**: among the endomorphisms from `ℤ[ρ]`, those
commuting with `Gal(L/F)` on the Tate module are those defined over `F` (the shape of Tate's
isogeny theorem, Faltings 1983, for this sublattice). -/
theorem tateEis_galois_iff [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0) (α : EisInt) :
    (∀ σ : L ≃ₐ[F] L, W.tateModuleGaloisRepresentation ℓ σ * tateEis W ℓ hζ α *
        W.tateModuleGaloisRepresentation ℓ σ⁻¹ = tateEis W ℓ hζ α) ↔
      α ∈ endOverRho F ζ := by
  rw [mem_endOverRho]
  refine forall_congr' fun σ ↦ ?_
  have hc := congrArg (fun c ↦ c.2.2) (cycleClassRho_galClassRho W ℓ hζ σ (eisClass 0 0 α))
  simp only [cycleClassRho, galoisActRho, classEis_eisClass] at hc
  rw [← hc, (tateEis_injective W ℓ hℓ hζ).eq_iff]
  unfold galClassRho
  split_ifs with h
  · simp [h, classEis_eisClass]
  · rw [classEis_conjRho, classEis_eisClass]
    simp [h]

end LadderRealisation

/-! ### The four curves under the realisation -/

theorem graphRhoBar_ne_classGraphRho :
    (3 : ℤ) • classEx0 + (3 : ℤ) • class0xE - classDiag - classGraphRho ≠ classGraphRho := by
  intro h
  have := congrFun h (inl 0)
  rw [classEx0_eq, class0xE_eq, ← graphClass_one, classGraphRho, graphClass_eq,
    graphClass_eq] at this
  simp [rhoHom] at this

section FourCurves

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [IsJZeroNF W] [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
  {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- **The four curves under Galois, `ℓ`-adically.** For `σ` moving `ζ`, the realisations of
`E × 0`, `0 × E` and `Δ` are fixed, and that of `Γ_ρ` goes to that of
`Γ_{ρ̄} = 3[E × 0] + 3[0 × E] − Δ − Γ_ρ`, which is different. -/
theorem fourCurvesRho_galoisAct [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0) (σ : L ≃ₐ[F] L)
    (hσ : σ ζ ≠ ζ) :
    galoisActRho W ℓ σ (cycleClassRho W ℓ hζ classEx0) = cycleClassRho W ℓ hζ classEx0 ∧
      galoisActRho W ℓ σ (cycleClassRho W ℓ hζ class0xE) = cycleClassRho W ℓ hζ class0xE ∧
      galoisActRho W ℓ σ (cycleClassRho W ℓ hζ classDiag) = cycleClassRho W ℓ hζ classDiag ∧
      galoisActRho W ℓ σ (cycleClassRho W ℓ hζ classGraphRho) = cycleClassRho W ℓ hζ
        ((3 : ℤ) • classEx0 + (3 : ℤ) • class0xE - classDiag - classGraphRho) ∧
      galoisActRho W ℓ σ (cycleClassRho W ℓ hζ classGraphRho) ≠
        cycleClassRho W ℓ hζ classGraphRho := by
  have hg (x : StandardWeightOne.Lattice (Fin 3)) :
      galoisActRho W ℓ σ (cycleClassRho W ℓ hζ x) = cycleClassRho W ℓ hζ (conjRho x) := by
    rw [← cycleClassRho_galClassRho]
    simp [galClassRho, hσ]
  refine ⟨by rw [hg, conjRho_classEx0], by rw [hg, conjRho_class0xE],
    by rw [hg, conjRho_classDiag], by rw [hg, conjRho_graphRho], ?_⟩
  have hmem : (3 : ℤ) • classEx0 + (3 : ℤ) • class0xE - classDiag - classGraphRho ∈ NSRho :=
    conjRho_graphRho ▸ conjRho_mem classGraphRho_mem
  rw [hg, conjRho_graphRho]
  exact fun h ↦ graphRhoBar_ne_classGraphRho
    (cycleClassRho_injOn W ℓ hζ hℓ hmem classGraphRho_mem h)

end FourCurves

end TauTrack.HodgeRho
