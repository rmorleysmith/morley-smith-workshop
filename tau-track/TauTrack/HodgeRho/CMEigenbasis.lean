module

public import TauTrack.HodgeRho.WedgeMonomial
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Eigenbases of complex multiplication on a plane, and the basis of `V_i² × V_ρ²`

`V` is a plane over a field `k` and `A` an endomorphism with `(A − λ)(A − λ') = 0`, `λ ≠ λ'`
(for us `A = [i]`, `λ = i`, `λ' = −i`, or `A = [ρ]`, `λ = ρ`, `λ' = ρ̄ = −1 − ρ`).

* `IsEigenbasis A λ λ' e`: `A e₀ = λ e₀`, `A e₁ = λ' e₁`.
* `exists_eigenbasis`: **if an injective `g` conjugates `A` to `λ + λ' − A`** (a Galois element
  moving `i` or `ρ`), then `u = (A − λ')x ≠ 0` for some `x` and `(u, g u)` is an eigenbasis.
* `pair_mono`: **in an eigenbasis, maps commuting with `A` are diagonal and maps conjugating `A`
  are anti-diagonal**, with `c(v) c(v̄) = det G` or `−det G` (`det_of_diag`, `det_of_antidiag`).
* `basis8`, `map4`, `map4_basis8`: the basis `(v, v̄, v, v̄, w, w̄, w, w̄)` of
  `V_i × V_i × V_ρ × V_ρ` (Mathlib's `Basis.prod`, reindexed by `idxEquiv`), and **the diagonal
  map `G_i × G_i × G_ρ × G_ρ` of two block-monomial maps is block-monomial in WedgeMonomial's
  sense**, case by case.

Classical sources: Deuring (1941, 1953) for the splitting of `V_ℓ` of a CM curve into eigenlines;
the linear algebra is elementary.
-/

@[expose] public section

open Module

namespace TauTrack.HodgeRho.CMEigenbasis

open TauTrack.HodgeRho.FourfoldClasses TauTrack.HodgeRho.WedgeMonomial

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- `t ↦ 1 − t` on a moved block, the identity otherwise. -/
def sw (mv : Bool) (t : Fin 2) : Fin 2 := if mv then 1 - t else t

/-- **An eigenbasis of `A`**: `A e₀ = λ e₀`, `A e₁ = λ' e₁`. -/
def IsEigenbasis (A : V →ₗ[k] V) (l l' : k) (e : Basis (Fin 2) k V) : Prop :=
  A (e 0) = l • e 0 ∧ A (e 1) = l' • e 1

section Pair

variable {A : V →ₗ[k] V} {l l' : k} {e : Basis (Fin 2) k V}

/-- A `λ`-eigenvector is a multiple of `e₀`. -/
theorem eq_smul_e0 (he : IsEigenbasis A l l' e) (hl : l ≠ l') {x : V} (hx : A x = l • x) :
    x = e.repr x 0 • e 0 := by
  have hs := e.sum_repr x
  rw [Fin.sum_univ_two] at hs
  rw [← hs, map_add, map_smul, map_smul, he.1, he.2] at hx
  have h1 : (e.repr x 1 * (l' - l)) • e 1 = 0 := by
    linear_combination (norm := module) hx
  have h1' : e.repr x 1 = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right (e.ne_zero 1))).resolve_right
      (sub_ne_zero.mpr hl.symm)
  conv_lhs => rw [← hs, h1', zero_smul, add_zero]

/-- A `λ'`-eigenvector is a multiple of `e₁`. -/
theorem eq_smul_e1 (he : IsEigenbasis A l l' e) (hl : l ≠ l') {x : V} (hx : A x = l' • x) :
    x = e.repr x 1 • e 1 := by
  have hs := e.sum_repr x
  rw [Fin.sum_univ_two] at hs
  rw [← hs, map_add, map_smul, map_smul, he.1, he.2] at hx
  have h0 : (e.repr x 0 * (l - l')) • e 0 = 0 := by
    linear_combination (norm := module) hx
  have h0' : e.repr x 0 = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (e.ne_zero 0))).resolve_right
      (sub_ne_zero.mpr hl)
  conv_lhs => rw [← hs, h0', zero_smul, zero_add]

theorem det_of_diag {G : V →ₗ[k] V} {a d : k} (h0 : G (e 0) = a • e 0) (h1 : G (e 1) = d • e 1) :
    LinearMap.det G = a * d := by
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h0, h1]

theorem det_of_antidiag {G : V →ₗ[k] V} {c d : k} (h0 : G (e 0) = c • e 1)
    (h1 : G (e 1) = d • e 0) : LinearMap.det G = -(c * d) := by
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h0, h1]
  ring

/-- **Maps commuting with `A` are diagonal, maps conjugating `A` are anti-diagonal** in an
eigenbasis, with `c(v) c(v̄) = ± det G`. -/
theorem pair_mono (he : IsEigenbasis A l l' e) (hl : l ≠ l') {G : V →ₗ[k] V} (mv : Bool)
    (hG : G * A = (if mv then (l + l') • 1 - A else A) * G) :
    ∃ c : Fin 2 → k, (∀ t, G (e t) = c t • e (sw mv t)) ∧
      c 0 * c 1 = (sgnB mv : k) * LinearMap.det G := by
  have hA (x : V) : G (A x) = (if mv then (l + l') • G x - A (G x) else A (G x)) := by
    have := LinearMap.congr_fun hG x
    cases mv <;> simpa [mul_apply_eq_comp, sub_smul] using this
  cases mv
  · have h0 : G (e 0) = e.repr (G (e 0)) 0 • e 0 := eq_smul_e0 he hl (by
      have := hA (e 0)
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [← this, he.1, map_smul])
    have h1 : G (e 1) = e.repr (G (e 1)) 1 • e 1 := eq_smul_e1 he hl (by
      have := hA (e 1)
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [← this, he.2, map_smul])
    refine ⟨![e.repr (G (e 0)) 0, e.repr (G (e 1)) 1], fun t ↦ ?_, ?_⟩
    · fin_cases t
      · exact h0
      · exact h1
    · simp [sgnB, det_of_diag h0 h1]
  · have h0 : G (e 0) = e.repr (G (e 0)) 1 • e 1 := eq_smul_e1 he hl (by
      have := hA (e 0)
      simp only [↓reduceIte] at this
      rw [he.1, map_smul] at this
      linear_combination (norm := module) this)
    have h1 : G (e 1) = e.repr (G (e 1)) 0 • e 0 := eq_smul_e0 he hl (by
      have := hA (e 1)
      simp only [↓reduceIte] at this
      rw [he.2, map_smul] at this
      linear_combination (norm := module) this)
    refine ⟨![e.repr (G (e 0)) 1, e.repr (G (e 1)) 0], fun t ↦ ?_, ?_⟩
    · fin_cases t
      · exact h0
      · exact h1
    · simp [sgnB, det_of_antidiag h0 h1]

/-- **Existence of the eigenbasis** on a plane: if `(A − λ)(A − λ') = 0`, `λ ≠ λ'`, and an
injective `g` conjugates `A` to `λ + λ' − A`, then `u = (A − λ')x ≠ 0` for some `x`, and
`(u, g u)` is an eigenbasis. -/
theorem exists_eigenbasis (hV : finrank k V = 2) (hA : (A - l • 1) * (A - l' • 1) = 0)
    (hl : l ≠ l') {g : V →ₗ[k] V} (hg : Function.Injective g)
    (hgA : g * A = ((l + l') • 1 - A) * g) : ∃ e : Basis (Fin 2) k V, IsEigenbasis A l l' e := by
  have hgx (x : V) : A (g x) = (l + l') • g x - g (A x) := by
    have := LinearMap.congr_fun hgA x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self] at this
    rw [this]
    abel
  obtain ⟨x, hx⟩ : ∃ x, (A - l' • 1) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    obtain ⟨y, hy⟩ := exists_ne (0 : V)
    have hAy (z : V) : A z = l' • z := by
      have := hcon z
      simpa [sub_eq_zero] using this
    have e1 := hgx y
    rw [hAy, hAy, map_smul] at e1
    have e2 : (l' - l) • g y = 0 := by linear_combination (norm := module) e1
    exact hy (hg ((smul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hl.symm) |>.trans
      (map_zero g).symm))
  set u := (A - l' • 1) x
  have hu : A u = l • u := by
    have := LinearMap.congr_fun hA x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.zero_apply] at this
    exact sub_eq_zero.mp this
  have hw : A (g u) = l' • g u := by
    rw [hgx, hu, map_smul]
    module
  have hgu : g u ≠ 0 := fun h ↦ hx (hg (h.trans (map_zero g).symm))
  have hli : LinearIndependent k ![u, g u] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h2 := congrArg A hst
    rw [map_add, map_smul, map_smul, hu, hw, map_zero] at h2
    have ht : (t * (l' - l)) • g u = 0 := by linear_combination (norm := module) h2 - l • hst
    have ht0 : t = 0 :=
      (mul_eq_zero.mp ((smul_eq_zero.mp ht).resolve_right hgu)).resolve_right
        (sub_ne_zero.mpr hl.symm)
    rw [ht0, zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right hx, ht0⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV]), ?_, ?_⟩
  · simpa using hu
  · simpa using hw

end Pair

/-! ### The basis of `V_i × V_i × V_ρ × V_ρ` -/

section Product

variable {Vi Vr : Type*} [AddCommGroup Vi] [Module k Vi] [AddCommGroup Vr] [Module k Vr]

/-- The index of `(copy, v or v̄)` in `Fin 8`. -/
def idx : Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) → Fin 8
  | .inl t => ⟨t, by omega⟩
  | .inr (.inl t) => ⟨2 + t, by omega⟩
  | .inr (.inr (.inl t)) => ⟨4 + t, by omega⟩
  | .inr (.inr (.inr t)) => ⟨6 + t, by omega⟩

/-- The inverse of `idx`. -/
def unidx (j : Fin 8) : Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) :=
  if h : j.val < 2 then .inl ⟨j.val, h⟩
  else if h : j.val < 4 then .inr (.inl ⟨j.val - 2, by omega⟩)
  else if h : j.val < 6 then .inr (.inr (.inl ⟨j.val - 4, by omega⟩))
  else .inr (.inr (.inr ⟨j.val - 6, by omega⟩))

/-- `Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ≃ Fin 8`. -/
def idxEquiv : (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2))) ≃ Fin 8 where
  toFun := idx
  invFun := unidx
  left_inv := by decide
  right_inv := by decide

/-- **The basis `(v, v̄, v, v̄, w, w̄, w, w̄)` of `V_i × V_i × V_ρ × V_ρ`.** -/
noncomputable def basis8 (ei : Basis (Fin 2) k Vi) (er : Basis (Fin 2) k Vr) :
    Basis (Fin 8) k (Vi × Vi × Vr × Vr) :=
  (ei.prod (ei.prod (er.prod er))).reindex idxEquiv

/-- The diagonal map `G_i × G_i × G_ρ × G_ρ`. -/
def map4 (Gi : Vi →ₗ[k] Vi) (Gr : Vr →ₗ[k] Vr) :
    (Vi × Vi × Vr × Vr) →ₗ[k] (Vi × Vi × Vr × Vr) :=
  Gi.prodMap (Gi.prodMap (Gr.prodMap Gr))

/-- **Block-monomial maps of the two planes give a block-monomial map of the fourfold.** -/
theorem map4_basis8 {ei : Basis (Fin 2) k Vi} {er : Basis (Fin 2) k Vr} {Gi : Vi →ₗ[k] Vi}
    {Gr : Vr →ₗ[k] Vr} {mi mr : Bool} {ci cr : Fin 2 → k}
    (hi : ∀ t, Gi (ei t) = ci t • ei (sw mi t)) (hr : ∀ t, Gr (er t) = cr t • er (sw mr t))
    (j : Fin 8) :
    map4 Gi Gr (basis8 ei er j) =
      ![ci 0, ci 1, cr 0, cr 1] (cl j) • basis8 ei er (FourfoldClasses.flip (mi, mr) j) := by
  have hi0 := hi 0
  have hi1 := hi 1
  have hr0 := hr 0
  have hr1 := hr 1
  fin_cases j <;> cases mi <;> cases mr <;>
    simp_all [basis8, idxEquiv, unidx, map4, sw, FourfoldClasses.flip, moved, cl]

end Product

end TauTrack.HodgeRho.CMEigenbasis
