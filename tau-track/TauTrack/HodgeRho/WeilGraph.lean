import TauTrack.HodgeRho.FourfoldGalois
import TauTrack.HodgeRho.GraphDivisors
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.WeilPairing
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# `Hom ↔ ⋀²` via the Weil pairing: the graph classes of `[i]` and `[√−3]` are `D₄` and `D₃`

GraphDivisors realised `D₄ = Γ_i − [E × 0] − [0 × E]` and `D₃ = Γ_ρ − Γ_ρ̄` `ℓ`-adically as
`End`-valued classes `(0, 0, T_ℓ[i])` and `(0, 0, 1 + 2T_ℓ[ρ])`, while FourfoldGalois works with
`D4v = v ∧ v̄′ + v̄ ∧ v′` and `D3v = w ∧ w̄′ + w̄ ∧ w′` in `⋀²V`. This file joins the two through
the Weil pairing: the classical identification of the cross part `H¹ ⊗ H¹′ ⊂ H²(E × E)` with
`End(H¹(E))`, Tate-twisted.

## The map

For a plane `V` with an alternating form `B` and two copies `j₁, j₂ : V → W`,
`θ_B(φ) = B(x, y)⁻¹ (ι(j₁y) ι(j₂φx) − ι(j₁x) ι(j₂φy))` (`theta`). Both `graphF` and `B` scale by
the determinant (`graphF_coords`, `bil_coords`), so `θ_B(φ)` is the same for every pair `x, y`
with `B(x, y) ≠ 0` (`theta_indep`); on a symplectic basis it is `Σ_t e_t^∨ ∧ φ(e_t)′`, the class
of the graph of `φ` minus its two axes. `theta_map`: **if `g` multiplies `B` by `χ` and `ψg = gφ`,
then `⋀²g θ_B(φ) = χ θ_B(ψ)`** (evaluate `θ_B(ψ)` on the pair `gx, gy`).

## The Weil pairing

`weilK`: TauCeti's `ℓ`-adic Weil pairing `T_ℓE × T_ℓE → ℤ_ℓ(1)`, read in `ℤ_ℓ` through a
generator of `ℤ_ℓ(1)` (TauCeti's `nonempty_linearEquiv`) and extended to `V_ℓE = k ⊗ T_ℓE`. It is
alternating (`weilK_self`), **Galois-equivariant up to `χ_ℓ`** (`weilK_galois`, from TauCeti's
`tateModuleWeilPairing_galoisRepresentation` and the action on `ℤ_ℓ(1)`), and nonzero on every
basis (`weilK_basis_ne`, from nondegeneracy and `ℤ_ℓ ↪ k`, `algebraMap_padic_injective`).

## Results

* `theta_cmI`, `theta_cmR`: `θ_B([i]) = (l_i/B(v, v̄)) D₄` and
  `θ_B(2[ρ] + 1) = ((1 + 2l_ρ)/B(w, w̄)) D₃` for every pairing `B` (`2[ρ] + 1 = [ρ] − [ρ̄]`).
* `theta_cycleClass_D4`, `theta_cycleClass_D3`: the same for the `End`-parts of GraphDivisors'
  cycle classes of `D₄` and `D₃`, extended to `k`.
* `weil_graph_D4`, `weil_graph_D3`: **with `B` the Weil pairing**, `B(v, v̄) ≠ 0`, the graph class
  of `[i]` (resp. `[ρ] − [ρ̄]`) is a nonzero multiple of `D₄` (resp. `D₃`), and
  `⋀²ρ_ℓ(σ) θ_B(φ) = χ_ℓ(σ) θ_B(ψ)` whenever `ψ ρ_ℓ(σ) = ρ_ℓ(σ) φ`: `θ_B` is the
  Galois-equivariant `End(V_ℓ)(1) ≅` cross part of `⋀²(V_ℓ ⊕ V_ℓ)`.

Classical sources: Weil, *Variétés abéliennes et courbes algébriques* (1948) (the pairing and
`NS(E × E) ⊇ End E`); Tate, *Endomorphisms of abelian varieties over finite fields* (1966), §1.
-/

open Module TauCeti

namespace TauTrack.HodgeRho.WeilGraph

open FourfoldClasses WedgeMonomial CMEigenbasis

/-! ### `Hom(V, V) → ⋀²(V ⊕ V)` for a plane with an alternating form -/

section Plane

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (j₁ j₂ : V →ₗ[k] W)

/-- **The cross part of the graph of `φ`**: `ι(j₁ y) ι(j₂ φx) − ι(j₁ x) ι(j₂ φy)`. -/
def graphF (φ : V →ₗ[k] V) (x y : V) : ExteriorAlgebra k W :=
  ExteriorAlgebra.ι k (j₁ y) * ExteriorAlgebra.ι k (j₂ (φ x)) -
    ExteriorAlgebra.ι k (j₁ x) * ExteriorAlgebra.ι k (j₂ (φ y))

theorem exists_coords (e : Basis (Fin 2) k V) (x : V) : ∃ a0 a1 : k, x = a0 • e 0 + a1 • e 1 :=
  ⟨e.repr x 0, e.repr x 1, by conv_lhs => rw [← e.sum_repr x]; rw [Fin.sum_univ_two]⟩

/-- `graphF` is alternating bilinear: it scales by the determinant. -/
theorem graphF_coords (φ : V →ₗ[k] V) (u v : V) (a0 a1 b0 b1 : k) :
    graphF j₁ j₂ φ (a0 • u + a1 • v) (b0 • u + b1 • v) =
      (a0 * b1 - a1 * b0) • graphF j₁ j₂ φ u v := by
  simp only [graphF, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

/-- An alternating form on a plane scales by the determinant. -/
theorem bil_coords (B : V →ₗ[k] V →ₗ[k] k) (hB : ∀ x, B x x = 0) (u v : V) (a0 a1 b0 b1 : k) :
    B (a0 • u + a1 • v) (b0 • u + b1 • v) = (a0 * b1 - a1 * b0) * B u v := by
  have hvu : B v u = -B u v := by
    have h := hB (u + v)
    simp only [map_add, LinearMap.add_apply, hB u, hB v] at h
    linear_combination h
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB u,
    hB v, hvu]
  ring

theorem bil_ne_of_basis {B : V →ₗ[k] V →ₗ[k] k} (hB : ∀ x, B x x = 0) (e : Basis (Fin 2) k V)
    (h : ∃ x y, B x y ≠ 0) : B (e 0) (e 1) ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨a0, a1, rfl⟩ := exists_coords e x
  obtain ⟨b0, b1, rfl⟩ := exists_coords e y
  rw [bil_coords B hB] at hxy
  exact right_ne_zero_of_mul hxy

/-- **The map `Hom(V, V) → ⋀²(V ⊕ V)` of a pairing `B`**: `θ(φ) = B(x, y)⁻¹ graphF φ x y`; it does
not depend on the pair `x, y` with `B(x, y) ≠ 0` (`theta_indep`). For `B` the Weil pairing this
is `φ ↦ Σ e_t^∨ ⊗ φ(e_t)`, the class of the graph of `φ` minus its two axes. -/
noncomputable def theta (B : V →ₗ[k] V →ₗ[k] k) (x y : V) (φ : V →ₗ[k] V) :
    ExteriorAlgebra k W :=
  (B x y)⁻¹ • graphF j₁ j₂ φ x y

variable {B : V →ₗ[k] V →ₗ[k] k}

theorem theta_indep (e : Basis (Fin 2) k V) (hB : ∀ x, B x x = 0) (φ : V →ₗ[k] V) {x y : V}
    (hxy : B x y ≠ 0) : theta j₁ j₂ B (e 0) (e 1) φ = theta j₁ j₂ B x y φ := by
  obtain ⟨a0, a1, rfl⟩ := exists_coords e x
  obtain ⟨b0, b1, rfl⟩ := exists_coords e y
  rw [bil_coords B hB] at hxy
  have hd := left_ne_zero_of_mul hxy
  have hc := right_ne_zero_of_mul hxy
  rw [theta, theta, graphF_coords, bil_coords B hB, smul_smul]
  congr 1
  field_simp

/-- **`θ` is equivariant up to the multiplier of `B`**: if `g` scales `B` by `χ` and `ψ g = g φ`,
then `⋀²g (θ φ) = χ θ(ψ)`. -/
theorem theta_map (e : Basis (Fin 2) k V) (hB : ∀ x, B x x = 0) (he : B (e 0) (e 1) ≠ 0)
    {g : V →ₗ[k] V} {G : W →ₗ[k] W} (h1 : ∀ x, G (j₁ x) = j₁ (g x))
    (h2 : ∀ x, G (j₂ x) = j₂ (g x)) {χ : k} (hχ : χ ≠ 0) (hBg : ∀ x y, B (g x) (g y) = χ * B x y)
    {φ ψ : V →ₗ[k] V} (hψ : ∀ x, ψ (g x) = g (φ x)) :
    ExteriorAlgebra.map G (theta j₁ j₂ B (e 0) (e 1) φ) = χ • theta j₁ j₂ B (e 0) (e 1) ψ := by
  have hxy : B (g (e 0)) (g (e 1)) ≠ 0 := by rw [hBg]; exact mul_ne_zero hχ he
  have hG : ExteriorAlgebra.map G (graphF j₁ j₂ φ (e 0) (e 1)) =
      graphF j₁ j₂ ψ (g (e 0)) (g (e 1)) := by
    simp only [graphF, map_sub, map_mul, ExteriorAlgebra.map_apply_ι, h1, h2, hψ]
  rw [theta_indep j₁ j₂ e hB ψ hxy, theta, theta, map_smul, hG, hBg, smul_smul]
  congr 1
  field_simp

/-- `θ` on an eigenbasis. -/
theorem theta_eigen {u v : V} {φ : V →ₗ[k] V} {l l' : k} (hu : φ u = l • u) (hv : φ v = l' • v) :
    theta j₁ j₂ B u v φ =
      (B u v)⁻¹ • (l • (ExteriorAlgebra.ι k (j₁ v) * ExteriorAlgebra.ι k (j₂ u)) -
        l' • (ExteriorAlgebra.ι k (j₁ u) * ExteriorAlgebra.ι k (j₂ v))) := by
  simp only [theta, graphF, hu, hv, map_smul, mul_smul_comm]

end Plane

/-! ### The Weil pairing on `V_ℓ E` -/

section Weil

open FourfoldGalois
open scoped Classical WeierstrassCurve TensorProduct

local notation "Qbar" => AlgebraicClosure ℚ

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type*) [Field k] [Algebra ℤ_[ℓ] k]
  (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- A generator of `ℤ_ℓ(1)`: TauCeti's `ℤ_ℓ(1) ≅ ℤ_ℓ` over `ℚ̄`. -/
noncomputable def twistEquiv : PadicTateTwist ℓ Qbar ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
  (PadicTateTwist.nonempty_linearEquiv ℓ Qbar).some

/-- **The Weil pairing on `T_ℓ E`** (TauCeti's `tateModuleWeilPairing`), valued in `ℤ_ℓ`. -/
noncomputable def weil0 : LinearMap.BilinForm ℤ_[ℓ] (TateModule ℓ (E⁄Qbar).toAffine.Point) :=
  ((E⁄Qbar).tateModuleWeilPairing (ell_ne_zero ℓ)).compr₂ (twistEquiv ℓ).toLinearMap

/-- **The Weil pairing on `V_ℓ E = k ⊗ T_ℓ E`.** -/
noncomputable def weilK :
    LinearMap.BilinForm k (k ⊗[ℤ_[ℓ]] TateModule ℓ (E⁄Qbar).toAffine.Point) :=
  (weil0 ℓ E).baseChange k

theorem weil0_skew (x y : TateModule ℓ (E⁄Qbar).toAffine.Point) :
    weil0 ℓ E y x = -weil0 ℓ E x y := by
  rw [weil0, LinearMap.compr₂_apply, LinearMap.compr₂_apply,
    ← WeierstrassCurve.neg_tateModuleWeilPairing, map_neg]

theorem weil0_galois (σ : Qbar ≃ₐ[ℚ] Qbar) (x y : TateModule ℓ (E⁄Qbar).toAffine.Point) :
    weil0 ℓ E (E.tateModuleGaloisRepresentation ℓ σ x) (E.tateModuleGaloisRepresentation ℓ σ y) =
      (cyclotomicCharacter Qbar ℓ σ.toRingEquiv : ℤ_[ℓ]) * weil0 ℓ E x y := by
  rw [weil0, LinearMap.compr₂_apply, LinearMap.compr₂_apply,
    WeierstrassCurve.tateModuleWeilPairing_galoisRepresentation,
    PadicTateTwist.galoisRepresentation_apply_eq_smul, map_smul, smul_eq_mul]

theorem weilK_skew (x y : k ⊗[ℤ_[ℓ]] TateModule ℓ (E⁄Qbar).toAffine.Point) :
    weilK ℓ k E y x = -weilK ℓ k E x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    induction y using TensorProduct.inductionOn with
    | tmul b s =>
      simp only [weilK, LinearMap.BilinForm.baseChange_tmul, weil0_skew ℓ E t s, neg_smul,
        mul_comm a b]
    | add y1 y2 h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, neg_add]
  | add x1 x2 h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, neg_add]

theorem weilK_self [CharZero k] (x : k ⊗[ℤ_[ℓ]] TateModule ℓ (E⁄Qbar).toAffine.Point) :
    weilK ℓ k E x x = 0 := by
  have h := weilK_skew ℓ k E x x
  have h2 : (2 : k) * weilK ℓ k E x x = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The Weil pairing is Galois-equivariant on `V_ℓ E`**: `e(σx, σy) = χ_ℓ(σ) e(x, y)`. -/
theorem weilK_galois (σ : Qbar ≃ₐ[ℚ] Qbar)
    (x y : k ⊗[ℤ_[ℓ]] TateModule ℓ (E⁄Qbar).toAffine.Point) :
    weilK ℓ k E ((E.tateModuleGaloisRepresentation ℓ σ).baseChange k x)
        ((E.tateModuleGaloisRepresentation ℓ σ).baseChange k y) =
      algebraMap ℤ_[ℓ] k (cyclotomicCharacter Qbar ℓ σ.toRingEquiv : ℤ_[ℓ]) *
        weilK ℓ k E x y := by
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    induction y using TensorProduct.inductionOn with
    | tmul b s =>
      simp only [weilK, LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        weil0_galois, Algebra.smul_def, map_mul]
      ring
    | add y1 y2 h1 h2 => simp only [map_add, h1, h2, mul_add]
  | add x1 x2 h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, mul_add]

theorem algebraMap_padic_injective [CharZero k] : Function.Injective (algebraMap ℤ_[ℓ] k) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  by_contra h0
  rw [PadicInt.unitCoeff_spec h0, map_mul, map_pow, map_natCast] at hx
  have hu : algebraMap ℤ_[ℓ] k (PadicInt.unitCoeff h0 : ℤ_[ℓ]) ≠ 0 :=
    ((PadicInt.unitCoeff h0).isUnit.map _).ne_zero
  have hl : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  exact mul_ne_zero hu (pow_ne_zero _ hl) hx

theorem exists_weil0_ne : ∃ t s, weil0 ℓ E t s ≠ 0 := by
  have : Nontrivial (TateModule ℓ (E⁄Qbar).toAffine.Point) :=
    Module.nontrivial_of_finrank_pos (R := ℤ_[ℓ])
      (by rw [(E⁄Qbar).finrank_tateModule (ell_ne_zero ℓ)]; norm_num)
  obtain ⟨t, ht⟩ := exists_ne (0 : TateModule ℓ (E⁄Qbar).toAffine.Point)
  by_contra! h
  exact ht ((E⁄Qbar).tateModuleWeilPairing_nondegenerate (ell_ne_zero ℓ) fun s ↦
    (LinearEquiv.map_eq_zero_iff (twistEquiv ℓ)).mp (h t s))

/-- **The Weil pairing on `V_ℓ E` is nonzero on every basis.** -/
theorem weilK_basis_ne [CharZero k]
    (e : Basis (Fin 2) k (k ⊗[ℤ_[ℓ]] TateModule ℓ (E⁄Qbar).toAffine.Point)) :
    weilK ℓ k E (e 0) (e 1) ≠ 0 := by
  refine bil_ne_of_basis (weilK_self ℓ k E) e ?_
  obtain ⟨t, s, h⟩ := exists_weil0_ne ℓ E
  refine ⟨1 ⊗ₜ t, 1 ⊗ₜ s, fun h' ↦ h (algebraMap_padic_injective ℓ k ?_)⟩
  rw [weilK, LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one] at h'
  rw [h', map_zero]

end Weil

/-! ### The graph classes of `[i]` and `[ρ] − [ρ̄]` are `D₄` and `D₃` -/

section Fourfold

open FourfoldGalois
open scoped TensorProduct Classical

local notation "Qbar" => AlgebraicClosure ℚ

variable {ℓ : ℕ} [Fact ℓ.Prime] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12} {k : Type*} [Field k]
  [Algebra ℤ_[ℓ] k] {li lr : k} {ei : Basis (Fin 2) k (Vi ℓ k)} {er : Basis (Fin 2) k (Vr ℓ k)}

variable (ℓ k) in
/-- The first copy of `V_i` in `V = V_i² × V_ρ²`. -/
noncomputable def j1 : Vi ℓ k →ₗ[k] VA ℓ k := LinearMap.inl k _ _

variable (ℓ k) in
/-- The second copy of `V_i`. -/
noncomputable def j2 : Vi ℓ k →ₗ[k] VA ℓ k := LinearMap.inr k _ _ ∘ₗ LinearMap.inl k _ _

variable (ℓ k) in
/-- The first copy of `V_ρ`. -/
noncomputable def j3 : Vr ℓ k →ₗ[k] VA ℓ k :=
  LinearMap.inr k _ _ ∘ₗ LinearMap.inr k _ _ ∘ₗ LinearMap.inl k _ _

variable (ℓ k) in
/-- The second copy of `V_ρ`. -/
noncomputable def j4 : Vr ℓ k →ₗ[k] VA ℓ k :=
  LinearMap.inr k _ _ ∘ₗ LinearMap.inr k _ _ ∘ₗ LinearMap.inr k _ _

theorem basis8_j (t : Fin 2) :
    basis8 ei er ⟨t, by omega⟩ = j1 ℓ k (ei t) ∧ basis8 ei er ⟨2 + t, by omega⟩ = j2 ℓ k (ei t) ∧
      basis8 ei er ⟨4 + t, by omega⟩ = j3 ℓ k (er t) ∧
      basis8 ei er ⟨6 + t, by omega⟩ = j4 ℓ k (er t) := by
  fin_cases t <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [basis8, idxEquiv, unidx, Basis.prod_apply, j1, j2, j3, j4]

/-- `D₄ = v ∧ v̄′ + v̄ ∧ v′` in the copies. -/
theorem D4v_eq : D4v ei er =
    ExteriorAlgebra.ι k (j1 ℓ k (ei 0)) * ExteriorAlgebra.ι k (j2 ℓ k (ei 1)) +
      ExteriorAlgebra.ι k (j1 ℓ k (ei 1)) * ExteriorAlgebra.ι k (j2 ℓ k (ei 0)) := by
  have h0 := basis8_j (ei := ei) (er := er) 0
  have h1 := basis8_j (ei := ei) (er := er) 1
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, add_zero] at h0 h1
  rw [D4v]
  simp only [mono, pf, wf, ev, od]
  simp [← h0.1, ← h1.1, ← h0.2.1, ← h1.2.1]

/-- `D₃ = w ∧ w̄′ + w̄ ∧ w′` in the copies. -/
theorem D3v_eq : D3v ei er =
    ExteriorAlgebra.ι k (j3 ℓ k (er 0)) * ExteriorAlgebra.ι k (j4 ℓ k (er 1)) +
      ExteriorAlgebra.ι k (j3 ℓ k (er 1)) * ExteriorAlgebra.ι k (j4 ℓ k (er 0)) := by
  have h0 := basis8_j (ei := ei) (er := er) 0
  have h1 := basis8_j (ei := ei) (er := er) 1
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, add_zero] at h0 h1
  rw [D3v]
  simp only [mono, pf, wf, ev, od]
  simp [← h0.2.2.1, ← h1.2.2.1, ← h0.2.2.2, ← h1.2.2.2]

/-- **The graph class of `[i]` is `D₄`**: `θ_B([i]) = (l_i / B(v, v̄)) D₄` for every pairing `B`. -/
theorem theta_cmI (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei) (B : Vi ℓ k →ₗ[k] Vi ℓ k →ₗ[k] k) :
    theta (j1 ℓ k) (j2 ℓ k) B (ei 0) (ei 1) (cmI ℓ hξ k) =
      ((B (ei 0) (ei 1))⁻¹ * li) • D4v ei er := by
  rw [theta_eigen _ _ hei.1 hei.2, D4v_eq]
  module

/-- **The graph class of `[ρ] − [ρ̄] = 2[ρ] + 1` is `D₃`**: `θ_B = ((1 + 2l_ρ)/B(w, w̄)) D₃`. -/
theorem theta_cmR (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er)
    (B : Vr ℓ k →ₗ[k] Vr ℓ k →ₗ[k] k) :
    theta (j3 ℓ k) (j4 ℓ k) B (er 0) (er 1) ((2 : k) • cmR ℓ hξ k + 1) =
      ((B (er 0) (er 1))⁻¹ * (1 + 2 * lr)) • D3v ei er := by
  have hu : ((2 : k) • cmR ℓ hξ k + 1) (er 0) = (1 + 2 * lr) • er 0 := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, her.1, one_apply_eq_self]
    module
  have hv : ((2 : k) • cmR ℓ hξ k + 1) (er 1) = (-(1 + 2 * lr)) • er 1 := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, her.2, one_apply_eq_self]
    module
  rw [theta_eigen _ _ hu hv, D3v_eq]
  module

theorem galV_j1 (σ : Qbar ≃ₐ[ℚ] Qbar) (x : Vi ℓ k) :
    galV ℓ k σ (j1 ℓ k x) = j1 ℓ k (rhoI ℓ k σ x) := by
  simp [galV, map4, j1]

theorem galV_j2 (σ : Qbar ≃ₐ[ℚ] Qbar) (x : Vi ℓ k) :
    galV ℓ k σ (j2 ℓ k x) = j2 ℓ k (rhoI ℓ k σ x) := by
  simp [galV, map4, j2]

theorem galV_j3 (σ : Qbar ≃ₐ[ℚ] Qbar) (x : Vr ℓ k) :
    galV ℓ k σ (j3 ℓ k x) = j3 ℓ k (rhoR ℓ k σ x) := by
  simp [galV, map4, j3]

theorem galV_j4 (σ : Qbar ≃ₐ[ℚ] Qbar) (x : Vr ℓ k) :
    galV ℓ k σ (j4 ℓ k x) = j4 ℓ k (rhoR ℓ k σ x) := by
  simp [galV, map4, j4]

/-- **From the cycle class of `D₄` to `⋀²`**: the `End`-part of `cl(D₄) = (0, 0, T_ℓ[i])`
(GraphDivisors' `cycleClass_classD4`), extended to `k`, has `θ_B = (l_i/B(v, v̄)) D₄`. -/
theorem theta_cycleClass_D4 (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (B : Vi ℓ k →ₗ[k] Vi ℓ k →ₗ[k] k) :
    theta (j1 ℓ k) (j2 ℓ k) B (ei 0) (ei 1)
        ((S75.cycleClass (CurveX3SubX.curve ℚ) (CurveX3SubX.curve_a₆ ℚ) ℓ (sq_iota hξ)
          GraphDivisors.classD4).2.2.baseChange k) =
      ((B (ei 0) (ei 1))⁻¹ * li) • D4v ei er := by
  rw [GraphDivisors.cycleClass_classD4]
  exact theta_cmI hei B

theorem baseChange_D3 :
    ((1 + (2 : ℤ) • tateCube (TauTrack.S54.curve27 ℚ) ℓ (sq_zeta hξ)).baseChange k) =
      (2 : k) • cmR ℓ hξ k + 1 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    simp only [LinearMap.baseChange_tmul, LinearMap.add_apply, cmR, one_apply_eq_self, two_smul,
      TensorProduct.tmul_add]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **From the cycle class of `D₃` to `⋀²`**: the `End`-part of `cl(D₃) = (0, 0, 1 + 2T_ℓ[ρ])`
(GraphDivisors' `cycleClassRho_classD3`), extended to `k`, has `θ_B = ((1 + 2l_ρ)/B(w, w̄)) D₃`. -/
theorem theta_cycleClass_D3 (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er)
    (B : Vr ℓ k →ₗ[k] Vr ℓ k →ₗ[k] k) :
    theta (j3 ℓ k) (j4 ℓ k) B (er 0) (er 1)
        ((cycleClassRho (TauTrack.S54.curve27 ℚ) ℓ (sq_zeta hξ)
          GraphDivisors.classD3).2.2.baseChange k) =
      ((B (er 0) (er 1))⁻¹ * (1 + 2 * lr)) • D3v ei er := by
  rw [GraphDivisors.cycleClassRho_classD3]
  exact (congrArg _ baseChange_D3).trans (theta_cmR her B)

variable [CharZero k]

/-- **`Hom ↔ ⋀²` via the Weil pairing on `E_i`, with `D₄` as the graph class of `[i]`.** With
`e` the Weil pairing of `V_ℓ(E_i)`: `e(v, v̄) ≠ 0`; `θ_e([i]) = (l_i/e(v, v̄)) D₄`; and `θ_e` is
Galois-equivariant up to `χ_ℓ`: `⋀²ρ(σ) θ_e(φ) = χ_ℓ(σ) θ_e(ψ)` whenever `ψ ρ(σ) = ρ(σ) φ`. -/
theorem weil_graph_D4 (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei) :
    weilK ℓ k (CurveX3SubX.curve ℚ) (ei 0) (ei 1) ≠ 0 ∧
      theta (j1 ℓ k) (j2 ℓ k) (weilK ℓ k (CurveX3SubX.curve ℚ)) (ei 0) (ei 1) (cmI ℓ hξ k) =
        ((weilK ℓ k (CurveX3SubX.curve ℚ) (ei 0) (ei 1))⁻¹ * li) • D4v ei er ∧
      ∀ (σ : Qbar ≃ₐ[ℚ] Qbar) (φ ψ : Vi ℓ k →ₗ[k] Vi ℓ k),
        (∀ x, ψ (rhoI ℓ k σ x) = rhoI ℓ k σ (φ x)) →
        ExteriorAlgebra.map (galV ℓ k σ)
            (theta (j1 ℓ k) (j2 ℓ k) (weilK ℓ k (CurveX3SubX.curve ℚ)) (ei 0) (ei 1) φ) =
          chiK ℓ k σ •
            theta (j1 ℓ k) (j2 ℓ k) (weilK ℓ k (CurveX3SubX.curve ℚ)) (ei 0) (ei 1) ψ := by
  have he := weilK_basis_ne ℓ k (CurveX3SubX.curve ℚ) ei
  refine ⟨he, theta_cmI hei _, fun σ φ ψ hψ ↦ ?_⟩
  exact theta_map _ _ ei (weilK_self ℓ k _) he (galV_j1 σ) (galV_j2 σ) (chiK_ne_zero ℓ k σ)
    (weilK_galois ℓ k _ σ) hψ

/-- **`Hom ↔ ⋀²` via the Weil pairing on `E_ρ`, with `D₃` as the graph class of `[ρ] − [ρ̄]`.** -/
theorem weil_graph_D3 (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) :
    weilK ℓ k (TauTrack.S54.curve27 ℚ) (er 0) (er 1) ≠ 0 ∧
      theta (j3 ℓ k) (j4 ℓ k) (weilK ℓ k (TauTrack.S54.curve27 ℚ)) (er 0) (er 1)
          ((2 : k) • cmR ℓ hξ k + 1) =
        ((weilK ℓ k (TauTrack.S54.curve27 ℚ) (er 0) (er 1))⁻¹ * (1 + 2 * lr)) • D3v ei er ∧
      ∀ (σ : Qbar ≃ₐ[ℚ] Qbar) (φ ψ : Vr ℓ k →ₗ[k] Vr ℓ k),
        (∀ x, ψ (rhoR ℓ k σ x) = rhoR ℓ k σ (φ x)) →
        ExteriorAlgebra.map (galV ℓ k σ)
            (theta (j3 ℓ k) (j4 ℓ k) (weilK ℓ k (TauTrack.S54.curve27 ℚ)) (er 0) (er 1) φ) =
          chiK ℓ k σ •
            theta (j3 ℓ k) (j4 ℓ k) (weilK ℓ k (TauTrack.S54.curve27 ℚ)) (er 0) (er 1) ψ := by
  have he := weilK_basis_ne ℓ k (TauTrack.S54.curve27 ℚ) er
  refine ⟨he, theta_cmR her _, fun σ φ ψ hψ ↦ ?_⟩
  exact theta_map _ _ er (weilK_self ℓ k _) he (galV_j3 σ) (galV_j4 σ) (chiK_ne_zero ℓ k σ)
    (weilK_galois ℓ k _ σ) hψ

end Fourfold

end TauTrack.HodgeRho.WeilGraph
