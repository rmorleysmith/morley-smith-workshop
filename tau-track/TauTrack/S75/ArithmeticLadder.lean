import TauTrack.S75.TateGaussEtale

/-!
# The arithmetic ladder: `ρ_F(E_i × E_i) = 2 + rank End_F(E_i)`, read `ℓ`-adically

S51 puts every product of two elliptic curves on a ladder, `ρ(E × E′) = 2 + rank Hom(E, E′)`
(`finrank_hodgeClasses_prod`, from `hodgeClassesProdEquiv`: a Hodge class is two fibre coordinates
and a homomorphism). §6.4–§6.5 of the account realise `NS(E_i × E_i)` `ℓ`-adically, with the
genuine action of `Gal(L/F)` on the Tate module (`cycleClass`, `galoisAct`, `etaleInv`). This file
reads S51's ladder over a field `F`: the Galois-invariant classes are the two fibres and the
endomorphisms defined over `F`.

* `endOver F ι`: **`End_F(E_i)` inside `ℤ[i]`**: the `α` that every `σ ∈ Gal(L/F)` fixes, either
  because `σ` fixes `ι` or because `ᾱ = α`.
* `tateGauss_galois_iff`: **`T_ℓ[α]` commutes with the Galois action exactly when
  `α ∈ End_F`**. Among the endomorphisms from `ℤ[i]`, the Galois-equivariant ones on the Tate module
  are those defined over `F`: the shape of Tate's isogeny theorem (Tate 1966 over finite fields,
  Faltings 1983 over number fields), for this sublattice.
* `mem_etaleInv_iff_endOver`, `etaleInvEquiv`: **a class is Galois-invariant iff its Gaussian
  integer lies in `End_F`**, and the invariant classes are `ℤ² × End_F`: S51's
  `hodgeClassesProdEquiv` over `F`.
* `finrank_etaleInv`: **`ρ_F = 2 + rank End_F`**, the arithmetic ladder.
* `finrank_endOver_of_moves`, `finrank_endOver_of_fixes`: `rank End_F = 1` if some `σ` moves `ι`,
  `2` if none does. So over `ℚ` the product `E_i × E_i` stands on the middle rung (`3`, as a curve
  without complex multiplication would, S51's `finrank_hodgeClasses_three`), and over `ℚ(i)` on the
  top rung (`4`).
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve Sum
open scoped WeierstrassCurve
open TauTrack.S41 TauTrack.S42 TauTrack.S51 TauTrack.S62 TauCeti.Hodge
  TauCeti.Hodge.StandardWeightOne

namespace TauTrack.S75

/-! ### `ℤ[i]` as `ℤ²` -/

/-- `a + bi ↦ (a, b)`. -/
def gaussEquiv : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun α := ![α.re, α.im]
  map_add' α β := by ext i; fin_cases i <;> rfl
  map_smul' n α := by
    ext i
    fin_cases i
    · simp [zsmul_eq_mul, Zsqrtd.re_mul]
    · simp [zsmul_eq_mul, Zsqrtd.im_mul]
  invFun v := ⟨v 0, v 1⟩
  left_inv α := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

instance : Module.Free ℤ GaussianInt := Module.Free.of_equiv gaussEquiv.symm

instance : Module.Finite ℤ GaussianInt := Module.Finite.equiv gaussEquiv.symm

theorem finrank_gaussianInt : Module.finrank ℤ GaussianInt = 2 := by
  rw [gaussEquiv.finrank_eq, Module.finrank_fin_fun]

/-! ### `End_F(E_i)` -/

section Classes

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]

/-- **`End_F(E_i)` inside `ℤ[i]`**: the Gaussian integers `α` with `σ(α) = α` for every
`σ ∈ Gal(L/F)`, where `σ` acts on `ℤ[i] ⊂ L` through `ι`: trivially if `σ` fixes `ι`, by
conjugation if not. -/
def endOver (ι : L) : Submodule ℤ GaussianInt where
  carrier := {α | ∀ σ : L ≃ₐ[F] L, σ ι = ι ∨ star α = α}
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

theorem mem_endOver (ι : L) (α : GaussianInt) :
    α ∈ endOver F ι ↔ ∀ σ : L ≃ₐ[F] L, σ ι = ι ∨ star α = α :=
  Iff.rfl

/-- If every `σ` fixes `ι`, `End_F = ℤ[i]`. -/
theorem endOver_eq_top {ι : L} (h : ∀ σ : L ≃ₐ[F] L, σ ι = ι) : endOver F ι = ⊤ :=
  eq_top_iff.mpr fun _ _ σ ↦ Or.inl (h σ)

/-- If some `σ` moves `ι`, `End_F = ℤ`: the `α` with `ᾱ = α`. -/
theorem mem_endOver_of_moves {ι : L} (σ₀ : L ≃ₐ[F] L) (h₀ : σ₀ ι ≠ ι) (α : GaussianInt) :
    α ∈ endOver F ι ↔ α.im = 0 := by
  rw [mem_endOver]
  constructor
  · intro h
    have h' := (h σ₀).resolve_left h₀
    have him := congrArg Zsqrtd.im h'
    simp only [Zsqrtd.im_star] at him
    omega
  · intro h σ
    refine Or.inr (Zsqrtd.ext rfl ?_)
    simp only [Zsqrtd.im_star, h, neg_zero]

theorem finrank_endOver_of_fixes {ι : L} (h : ∀ σ : L ≃ₐ[F] L, σ ι = ι) :
    Module.finrank ℤ (endOver F ι) = 2 := by
  rw [endOver_eq_top F h, finrank_top, finrank_gaussianInt]

theorem finrank_endOver_of_moves {ι : L} (σ₀ : L ≃ₐ[F] L) (h₀ : σ₀ ι ≠ ι) :
    Module.finrank ℤ (endOver F ι) = 1 := by
  let e : endOver F ι ≃ₗ[ℤ] ℤ :=
    { toFun α := α.1.re
      map_add' _ _ := rfl
      map_smul' n α := by simp [zsmul_eq_mul, Zsqrtd.re_mul]
      invFun n := ⟨⟨n, 0⟩, (mem_endOver_of_moves F σ₀ h₀ _).mpr rfl⟩
      left_inv α := by
        apply Subtype.ext
        exact Zsqrtd.ext rfl ((mem_endOver_of_moves F σ₀ h₀ _).mp α.2).symm
      right_inv _ := rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-! ### Classes and their Gaussian integers -/

/-- The class of a Gaussian integer `α = a + bi` with no fibre part: `x₁₄ = x₂₃ = a`,
`x₁₂ = x₃₄ = −b`. -/
def gaussClass (α : GaussianInt) : StandardWeightOne.Lattice (Fin 3) :=
  Sum.elim ![-α.im, 0, α.re] ![-α.im, 0, α.re]

theorem gaussClass_mem_NS (α : GaussianInt) : gaussClass α ∈ NS := by
  rw [NS, mem_hodgeClasses_omegaI]
  exact ⟨rfl, rfl⟩

theorem classGauss_gaussClass (α : GaussianInt) : classGauss (gaussClass α) = α :=
  Zsqrtd.ext rfl (neg_neg _)

/-- **On `NS`, conjugation fixes a class iff it fixes its Gaussian integer.** -/
theorem conjClass_eq_self_iff {x : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NS) :
    conjClass x = x ↔ star (classGauss x) = classGauss x := by
  rw [NS, mem_hodgeClasses_omegaI] at hx
  constructor
  · intro h
    have h0 := congrFun h (inl 0)
    change -x (inl 0) = x (inl 0) at h0
    refine Zsqrtd.ext rfl ?_
    change -(-x (inl 0)) = -x (inl 0)
    omega
  · intro h
    have him := congrArg Zsqrtd.im h
    change -(-x (inl 0)) = -x (inl 0) at him
    funext j
    rcases j with j | j <;> fin_cases j
    · change -x (inl 0) = x (inl 0); omega
    · rfl
    · rfl
    · change -x (inr 0) = x (inr 0); omega
    · rfl
    · rfl

/-- **`g_σ` fixes a class of `NS` iff `σ` fixes `ι` or `ᾱ = α`.** -/
theorem galClass_eq_self_iff (σ : L ≃ₐ[F] L) {ι : L} {x : StandardWeightOne.Lattice (Fin 3)}
    (hx : x ∈ NS) :
    galClass σ ι x = x ↔ σ ι = ι ∨ star (classGauss x) = classGauss x := by
  unfold galClass
  split_ifs with h
  · simp [h]
  · rw [conjClass_eq_self_iff hx]
    simp [h]

variable {F} in
/-- **A class is Galois-invariant iff its Gaussian integer is in `End_F`.** -/
theorem mem_etaleInv_iff_endOver {ι : L} (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ etaleInv F ι ↔ x ∈ NS ∧ classGauss x ∈ endOver F ι := by
  rw [mem_etaleInv]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun σ ↦ (galClass_eq_self_iff F σ hx).mp (h σ)⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun σ ↦ (galClass_eq_self_iff F σ hx).mpr (h σ)⟩

/-- **The invariant classes are `ℤ² × End_F`**: the fibre coordinates `(x₁₃, x₂₄)` and the
Gaussian integer. S51's `hodgeClassesProdEquiv`, over `F`. -/
noncomputable def etaleInvEquiv (ι : L) :
    etaleInv F ι ≃ₗ[ℤ] (Fin 2 → ℤ) × endOver F ι where
  toFun x := (![x.1 (inl 1), x.1 (inr 1)],
    ⟨classGauss x.1, ((mem_etaleInv_iff_endOver x.1).mp x.2).2⟩)
  map_add' x y := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i; fin_cases i <;> rfl
    · exact Zsqrtd.ext rfl (neg_add _ _)
  map_smul' n x := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i; fin_cases i <;> rfl
    · refine Zsqrtd.ext ?_ ?_
      · simp [classGauss, zsmul_eq_mul]
      · simp [classGauss, zsmul_eq_mul]
  invFun v := ⟨Sum.elim ![-v.2.1.im, v.1 0, v.2.1.re] ![-v.2.1.im, v.1 1, v.2.1.re], by
    rw [mem_etaleInv_iff_endOver]
    refine ⟨?_, ?_⟩
    · rw [NS, mem_hodgeClasses_omegaI]
      exact ⟨rfl, rfl⟩
    · have : classGauss (Sum.elim ![-v.2.1.im, v.1 0, v.2.1.re] ![-v.2.1.im, v.1 1, v.2.1.re]) =
          v.2.1 := Zsqrtd.ext rfl (neg_neg _)
      rw [this]
      exact v.2.2⟩
  left_inv x := by
    have hx := ((mem_etaleInv_iff_endOver x.1).mp x.2).1
    rw [NS, mem_hodgeClasses_omegaI] at hx
    apply Subtype.ext
    funext j
    rcases j with j | j <;> fin_cases j
    · exact neg_neg _
    · rfl
    · rfl
    · exact (neg_neg _).trans hx.1
    · rfl
    · exact hx.2
  right_inv v := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i; fin_cases i <;> rfl
    · exact Zsqrtd.ext rfl (neg_neg _)

/-- **The arithmetic ladder: `ρ_F = 2 + rank End_F`.** -/
theorem finrank_etaleInv (ι : L) :
    Module.finrank ℤ (etaleInv F ι) = 2 + Module.finrank ℤ (endOver F ι) := by
  rw [(etaleInvEquiv F ι).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

/-- **The two rungs**: `3 = 2 + 1` if some `σ` moves `ι`, `4 = 2 + 2` if none does. -/
theorem finrank_etaleInv_rungs (ι : L) :
    ((∃ σ₀ : L ≃ₐ[F] L, σ₀ ι ≠ ι) →
        Module.finrank ℤ (etaleInv F ι) = 2 + 1 ∧ Module.finrank ℤ (etaleInv F ι) = 3) ∧
      ((∀ σ : L ≃ₐ[F] L, σ ι = ι) →
        Module.finrank ℤ (etaleInv F ι) = 2 + 2 ∧ Module.finrank ℤ (etaleInv F ι) = 4) := by
  refine ⟨fun ⟨σ₀, h₀⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [finrank_etaleInv, finrank_endOver_of_moves F σ₀ h₀]
    exact ⟨rfl, rfl⟩
  · rw [finrank_etaleInv, finrank_endOver_of_fixes F h]
    exact ⟨rfl, rfl⟩

end Classes

/-! ### The Tate module: Galois-equivariant endomorphisms -/

section Realisation

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (ha₆ : W.a₆ = 0)
  (ℓ : ℕ) [Fact ℓ.Prime] {ι : L} (hι : ι ^ 2 = -1)

/-- **`T_ℓ[α]` is Galois-equivariant iff `α ∈ End_F`.** The realisation of `D_α` (`gaussClass`)
carries `T_ℓ[α]` in its `End(T_ℓ E)` component (`cycleClass_galClass`), and `α ↦ T_ℓ[α]` is
injective (`tateGauss_injective`). -/
theorem tateGauss_galois_iff [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0) (α : GaussianInt) :
    (∀ σ : L ≃ₐ[F] L, W.tateModuleGaloisRepresentation ℓ σ * tateGauss W ha₆ ℓ ι hι α *
        W.tateModuleGaloisRepresentation ℓ σ⁻¹ = tateGauss W ha₆ ℓ ι hι α) ↔
      α ∈ endOver F ι := by
  rw [mem_endOver]
  refine forall_congr' fun σ ↦ ?_
  have hc := congrArg (fun c ↦ c.2.2) (cycleClass_galClass W ha₆ ℓ hι σ (gaussClass α))
  simp only [cycleClass, galoisAct, classGauss_gaussClass] at hc
  rw [← hc, (tateGauss_injective W ha₆ ℓ hι hℓ).eq_iff]
  unfold galClass
  split_ifs with h
  · simp [h, classGauss_gaussClass]
  · rw [classGauss_conjClass, classGauss_gaussClass]
    simp [h]

end Realisation

/-! ### `y² = x³ − x` over `ℚ` -/

/-- **Over `ℚ`: `End_ℚ(E_i) = ℤ` and `ρ_ℚ = 2 + 1`, the order of the pole of `L(H², s)` at `s = 2`;
`T_ℓ[α]` is `Gal(ℚ̄/ℚ)`-equivariant exactly for `α ∈ ℤ`.** The middle rung of S51's ladder, where
over `ℂ` the same surface stands on the top rung. -/
theorem ladder_rat_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ι : AlgebraicClosure ℚ} (hι : ι ^ 2 = -1) :
    Module.finrank ℤ (endOver ℚ ι) = 1 ∧
      Module.finrank ℤ (etaleInv ℚ ι) = 2 + Module.finrank ℤ (endOver ℚ ι) ∧
      HasPoleOfOrder LH2 2 (2 + Module.finrank ℤ (endOver ℚ ι)) ∧
      ∀ α : GaussianInt,
        (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (CurveX3SubX.curve ℚ).tateModuleGaloisRepresentation ℓ σ *
              tateGauss (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ ι hι α *
              (CurveX3SubX.curve ℚ).tateModuleGaloisRepresentation ℓ σ⁻¹ =
            tateGauss (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ ι hι α) ↔
          α.im = 0 := by
  obtain ⟨σ₀, h₀⟩ := exists_algEquiv_apply_eq_neg hι
  have h₀' : σ₀ ι ≠ ι := h₀ ▸ ne_neg_of_sq_eq_neg_one hι
  have hℓ : (ℓ : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine ⟨finrank_endOver_of_moves ℚ σ₀ h₀', finrank_etaleInv ℚ ι, ?_, fun α ↦ ?_⟩
  · rw [← finrank_etaleInv]
    exact (tate_EiEi_rat_etale ℓ hι).1
  · rw [tateGauss_galois_iff _ _ ℓ hι hℓ, mem_endOver_of_moves ℚ σ₀ h₀']

end TauTrack.S75
