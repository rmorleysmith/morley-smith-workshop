module

public import TauTrack.S75.GaussianCM
public import TauTrack.S62.GaloisTate
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import all TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX

/-!
# The `ℓ`-adic realisation of `NS(E_i × E_i)` and the genuine Galois action on classes

S62 models the Galois action on `NS(E_i × E_i)` by a rule (`frobClass`, `autClass`): a Galois
element acts on classes as the identity or as S51's conjugation `conjClass`, according to whether
it fixes `√−1`. This file derives the rule from the action of `Gal(L/F)` on the Tate module of the
curve over a separably closed field `L`, through TauCeti's complex multiplication.

The realisation. A class `x ∈ NS` has coordinates `(x₁₂, x₁₃, x₂₄, x₁₄)` (S42) and decomposes as
`x₁₃[E × 0] + x₂₄[0 × E] + (graph part)`, where the graph part is read off the Gaussian integer
`α(x) = x₁₄ − x₁₂·i` (`classGauss`; the graph of `α` has `α(Γ_α) = α`, S51's `graphClass`). Set

`cl(x) = (x₁₃, x₂₄, T_ℓ[α(x)]) ∈ ℤ_ℓ × ℤ_ℓ × End_{ℤ_ℓ}(T_ℓ E)`,

the Künneth components of the cycle class: `H²(E × E, ℤ_ℓ(1)) = H⁰ ⊗ H²(1) ⊕ H² ⊗ H⁰(1) ⊕
H¹ ⊗ H¹(1)`, with `H¹ ⊗ H¹(1) ≅ End(T_ℓ E)` by the Weil pairing (Silverman, *AEC* III.8) and the
Künneth formula in étale cohomology. That identification of the target with étale cohomology is
classical and is not formalised here; the target, the map and the action on it are.

`Gal(L/F)` acts on the target trivially on the first two factors (Tate-twisted classes of points)
and by conjugation `M ↦ σ M σ⁻¹` on `End(T_ℓ E)` (`galoisAct`).

* `cycleClass_galClass`: **`cl(g_σ x) = σ · cl(x)`**, where `g_σ = galClass σ ι` is the identity
  if `σ(ι) = ι` and `conjClass` if not. This is S62's modelled action, now derived from
  `σ ∘ T_ℓ[α]_ι = T_ℓ[α]_{σι} ∘ σ` (`tate_gaussCM_galois`) and `T_ℓ[α]_{−ι} = T_ℓ[ᾱ]_ι`.
* `tateGauss_injective`: **`α ↦ T_ℓ[α]` is injective** (norm trick: `T_ℓ[αᾱ] = N(α)` on a nonzero
  torsion-free `ℤ_ℓ`-module).
* `cycleClass_injOn`: **`cl` is injective on `NS`**.
* `mem_etaleInv_iff`: a class is fixed by every `g_σ` exactly when **its `ℓ`-adic realisation is
  `Gal(L/F)`-invariant**.
* `etaleInv_eq_fixedHodge`: if some `σ` moves `ι`, the invariant classes are S51's `fixedHodge`.
* `tate_EiEi_rat_etale`: **for `y² = x³ − x` over `ℚ`, `L = ℚ̄`: the order of the pole of
  `L(H²(E_i × E_i), s)` at `s = 2` is the rank of the classes in `NS` whose `ℓ`-adic realisation
  is fixed by `Gal(ℚ̄/ℚ)`**, both `3`, for every prime `ℓ`.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny WeierstrassCurve Sum Polynomial
open scoped WeierstrassCurve
open TauTrack.S41 TauTrack.S42 TauTrack.S51 TauTrack.S62 TauCeti.Hodge
  TauCeti.Hodge.StandardWeightOne

namespace TauTrack.S75

/-! ### The Gaussian integer of a class -/

/-- **The Gaussian integer of a class**: `α(x) = x₁₄ − x₁₂·i`. On the graph of `a + bi` it is
`a + bi` (S51's `graphClass`). -/
def classGauss (x : StandardWeightOne.Lattice (Fin 3)) : GaussianInt :=
  ⟨x (inl 2), -x (inl 0)⟩

/-- **Conjugation of classes conjugates the Gaussian integer.** -/
theorem classGauss_conjClass (x : StandardWeightOne.Lattice (Fin 3)) :
    classGauss (conjClass x) = star (classGauss x) := by
  ext
  · rfl
  · change -(-x (inl 0)) = -(-x (inl 0))
    rfl

/-- `conjClass` preserves `NS`. -/
theorem conjClass_mem_NS {x : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NS) :
    conjClass x ∈ NS := by
  rw [NS, mem_hodgeClasses_omegaI] at hx ⊢
  exact ⟨congrArg Neg.neg hx.1, hx.2⟩

section Classes

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : L}

open Classical in
/-- **The action of `σ` on classes**: the identity if `σ` fixes `ι`, conjugation if not. -/
noncomputable def galClass (σ : L ≃ₐ[F] L) (ι : L) :
    StandardWeightOne.Lattice (Fin 3) →ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) :=
  if σ ι = ι then LinearMap.id else conjClass

theorem galClass_mem_NS (σ : L ≃ₐ[F] L) {x : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NS) :
    galClass σ ι x ∈ NS := by
  unfold galClass
  split_ifs
  · exact hx
  · exact conjClass_mem_NS hx

variable (F) in
/-- **The Galois-invariant classes**: those fixed by `g_σ` for every `σ ∈ Gal(L/F)`. -/
noncomputable def etaleInv (ι : L) : Submodule ℤ (StandardWeightOne.Lattice (Fin 3)) :=
  NS ⊓ ⨅ σ : L ≃ₐ[F] L, LinearMap.ker (galClass σ ι - LinearMap.id)

theorem mem_etaleInv (ι : L) (x : StandardWeightOne.Lattice (Fin 3)) :
    x ∈ etaleInv F ι ↔ x ∈ NS ∧ ∀ σ : L ≃ₐ[F] L, galClass σ ι x = x := by
  simp [etaleInv, Submodule.mem_iInf, sub_eq_zero]

/-- **If some `σ` moves `ι`, the invariant classes are S51's real classes** `fixedHodge`. -/
theorem etaleInv_eq_fixedHodge (σ₀ : L ≃ₐ[F] L) (h₀ : σ₀ ι ≠ ι) : etaleInv F ι = fixedHodge := by
  ext x
  rw [mem_etaleInv, fixedHodge, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    simpa [galClass, h₀] using h σ₀
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun σ ↦ ?_⟩
    unfold galClass
    split_ifs
    · rfl
    · exact h

end Classes

section Realisation

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (ha₆ : W.a₆ = 0)
  (ℓ : ℕ) [Fact ℓ.Prime] {ι : L} (hι : ι ^ 2 = -1)

/-- **The `ℓ`-adic realisation of a class**: `cl(x) = (x₁₃, x₂₄, T_ℓ[α(x)])`, the Künneth
components `H⁰ ⊗ H²(1)`, `H² ⊗ H⁰(1)`, `H¹ ⊗ H¹(1) ≅ End(T_ℓ E)` of its cycle class. -/
noncomputable def cycleClass (x : StandardWeightOne.Lattice (Fin 3)) :
    ℤ_[ℓ] × ℤ_[ℓ] × Module.End ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point) :=
  ((x (inl 1) : ℤ_[ℓ]), (x (inr 1) : ℤ_[ℓ]), tateGauss W ha₆ ℓ ι hι (classGauss x))

/-- **The Galois action on the realisation**: trivial on the two Tate-twisted point classes,
conjugation by the `ℓ`-adic representation on `End(T_ℓ E)`. -/
noncomputable def galoisAct (σ : L ≃ₐ[F] L)
    (c : ℤ_[ℓ] × ℤ_[ℓ] × Module.End ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point)) :
    ℤ_[ℓ] × ℤ_[ℓ] × Module.End ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point) :=
  (c.1, c.2.1,
    W.tateModuleGaloisRepresentation ℓ σ * c.2.2 * W.tateModuleGaloisRepresentation ℓ σ⁻¹)

/-- **The realisation is Galois-equivariant**: `cl(g_σ x) = σ · cl(x)`. -/
theorem cycleClass_galClass (σ : L ≃ₐ[F] L) (x : StandardWeightOne.Lattice (Fin 3)) :
    cycleClass W ha₆ ℓ hι (galClass σ ι x) = galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι x) := by
  have hinv :
      W.tateModuleGaloisRepresentation ℓ σ * W.tateModuleGaloisRepresentation ℓ σ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  unfold galClass
  split_ifs with h
  · have hc := tate_gaussCM_galois W ha₆ ℓ hι σ hι h (classGauss x)
    simp only [cycleClass, galoisAct, LinearMap.id_apply]
    rw [hc, mul_assoc, hinv, mul_one]
  · have hneg : σ ι = -ι :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq_algEquiv_apply hι σ, hι])).resolve_left h
    have hι' : (-ι) ^ 2 = -1 := by rw [neg_sq, hι]
    have hc := tate_gaussCM_galois W ha₆ ℓ hι σ hι' hneg (classGauss x)
    simp only [cycleClass, galoisAct]
    rw [hc, mul_assoc, hinv, mul_one, tate_gaussCM_neg W ha₆ ℓ hι hι', classGauss_conjClass]
    rfl

/-- **`α ↦ T_ℓ[α]` is injective** over a separably closed field in which `ℓ` is invertible:
`T_ℓ[α] = 0` gives `N(α) = T_ℓ[αᾱ] = 0` on the nonzero torsion-free `ℤ_ℓ`-module `T_ℓ E`. -/
theorem tateGauss_injective [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0) :
    Function.Injective (tateGauss W ha₆ ℓ ι hι) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  have hN : tateGauss W ha₆ ℓ ι hι (Zsqrtd.norm α : GaussianInt) = 0 := by
    rw [Zsqrtd.norm_eq_mul_conj, map_mul, hα, zero_mul]
  rw [map_intCast] at hN
  have hrank : Module.finrank ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point) = 2 := by
    obtain rfl : ‹DecidableEq L› = Classical.decEq L := Subsingleton.elim _ _
    exact (W⁄L).finrank_tateModule hℓ
  have : Nontrivial (TateModule ℓ (W⁄L).toAffine.Point) :=
    Module.nontrivial_of_finrank_pos (R := ℤ_[ℓ]) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : TateModule ℓ (W⁄L).toAffine.Point)
  have h1 : ((Zsqrtd.norm α : ℤ) : ℤ_[ℓ]) • v = 0 := by
    have := LinearMap.congr_fun hN v
    rwa [intCast_apply_eq_smul, LinearMap.zero_apply, ← Int.cast_smul_eq_zsmul ℤ_[ℓ]] at this
  have h2 : ((Zsqrtd.norm α : ℤ) : ℤ_[ℓ]) = 0 := (smul_eq_zero.mp h1).resolve_right hv
  have h3 : Zsqrtd.norm α = 0 := by exact_mod_cast h2
  exact GaussianInt.norm_eq_zero.mp h3

/-- **The realisation is injective on `NS`.** -/
theorem cycleClass_injOn [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0)
    {x y : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NS) (hy : y ∈ NS)
    (h : cycleClass W ha₆ ℓ hι x = cycleClass W ha₆ ℓ hι y) : x = y := by
  simp only [cycleClass, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : x (inl 1) = y (inl 1) := by exact_mod_cast h1
  have h2' : x (inr 1) = y (inr 1) := by exact_mod_cast h2
  have h3' := tateGauss_injective W ha₆ ℓ hι hℓ h3
  have h20 : x (inl 2) = y (inl 2) := congrArg Zsqrtd.re h3'
  have h00 : x (inl 0) = y (inl 0) := neg_injective (congrArg Zsqrtd.im h3')
  rw [NS, mem_hodgeClasses_omegaI] at hx hy
  funext j
  rcases j with j | j <;> fin_cases j
  · exact h00
  · exact h1'
  · exact h20
  · exact hx.1.symm.trans (h00.trans hy.1)
  · exact h2'
  · exact hx.2.symm.trans (h20.trans hy.2)

/-- **A class is Galois-invariant exactly when its `ℓ`-adic realisation is.** -/
theorem mem_etaleInv_iff [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0)
    {x : StandardWeightOne.Lattice (Fin 3)} (hx : x ∈ NS) :
    x ∈ etaleInv F ι ↔
      ∀ σ : L ≃ₐ[F] L, galoisAct W ℓ σ (cycleClass W ha₆ ℓ hι x) = cycleClass W ha₆ ℓ hι x := by
  rw [mem_etaleInv]
  simp only [hx, true_and]
  refine forall_congr' fun σ ↦ ?_
  rw [← cycleClass_galClass]
  exact ⟨fun h ↦ by rw [h], cycleClass_injOn W ha₆ ℓ hι hℓ (galClass_mem_NS σ hx) hx⟩

end Realisation

/-! ### `y² = x³ − x` over `ℚ̄` -/

section Rat

/-- `y² = x³ − x` is in short normal form. -/
@[no_expose] instance isShortNF_curveX3SubX : (CurveX3SubX.curve ℚ).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- `ℚ̄` contains a square root of `−1`. -/
theorem exists_sq_eq_neg_one : ∃ ι : AlgebraicClosure ℚ, ι ^ 2 = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure ℚ)
  exact ⟨z, by rw [sq, ← hz]⟩

/-- **Some element of `Gal(ℚ̄/ℚ)` sends `ι` to `−ι`**: both are roots of the irreducible
`X² + 1`, and `ℚ̄/ℚ` is normal. -/
theorem exists_algEquiv_apply_eq_neg {ι : AlgebraicClosure ℚ} (hι : ι ^ 2 = -1) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ ι = -ι := by
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hirr : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun q hq ↦ ?_
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hq
    nlinarith [sq_nonneg q]
  have h1 := minpoly.eq_of_irreducible_of_monic (x := ι) hirr (by simp [hι]) hmon
  have h2 := minpoly.eq_of_irreducible_of_monic (x := -ι) hirr (by simp [hι]) hmon
  obtain ⟨σ, hσ⟩ :=
    (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (AlgebraicClosure ℚ)).mp (h1.symm.trans h2)
  refine ⟨σ, ?_⟩
  have hσ' : σ (-ι) = ι := hσ
  rw [map_neg] at hσ'
  exact neg_eq_iff_eq_neg.mp hσ'

/-- In characteristic zero a square root of `−1` is not its own negative. -/
theorem ne_neg_of_sq_eq_neg_one {ι : AlgebraicClosure ℚ} (hι : ι ^ 2 = -1) : -ι ≠ ι := by
  intro h
  have h0 : ι = 0 := by
    have : (2 : AlgebraicClosure ℚ) * ι = 0 := by linear_combination -h
    simpa using this
  simp [h0] at hι

/-- **The shape of Tate's conjecture for `E_i × E_i` over `ℚ`, étale form.** For `E : y² = x³ − x`,
a square root `ι ∈ ℚ̄` of `−1` and any prime `ℓ`: the classes of `NS(E_i × E_i)` whose `ℓ`-adic
realisation `(x₁₃, x₂₄, T_ℓ[α(x)])` is fixed by `Gal(ℚ̄/ℚ)` form a subgroup of rank equal to the
order of the pole of `L(H², s)` at `s = 2`, namely `3`. The Galois group acts on `T_ℓ E` through
TauCeti's `tateModuleGaloisRepresentation`, and `[i]` is TauCeti's `gaussianIntCMAction`. -/
theorem tate_EiEi_rat_etale [DecidableEq (AlgebraicClosure ℚ)] (ℓ : ℕ) [Fact ℓ.Prime]
    {ι : AlgebraicClosure ℚ} (hι : ι ^ 2 = -1) :
    HasPoleOfOrder LH2 2 (Module.finrank ℤ (etaleInv ℚ ι)) ∧
      ∀ x ∈ NS, (x ∈ etaleInv ℚ ι ↔ ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        galoisAct (CurveX3SubX.curve ℚ) ℓ σ
            (cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x) =
          cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ hι x) := by
  obtain ⟨σ₀, h₀⟩ := exists_algEquiv_apply_eq_neg hι
  have hℓ : (ℓ : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine ⟨?_, fun x hx ↦ mem_etaleInv_iff _ _ ℓ hι hℓ hx⟩
  rw [etaleInv_eq_fixedHodge σ₀ (h₀ ▸ ne_neg_of_sq_eq_neg_one hι), finrank_fixedHodge]
  exact hasPoleOfOrder_LH2

end Rat

end TauTrack.S75
