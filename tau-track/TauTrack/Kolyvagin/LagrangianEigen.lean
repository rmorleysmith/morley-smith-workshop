module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Lagrangian eigenlines under an isometric involution

**Theorem** (the local step of Kolyvagin's argument; Gross, *Kolyvagin's work on modular elliptic
curves*, 1991). Let `V` be a vector space over a field `k` with `2 ≠ 0`, `B` a bilinear pairing on
`V` and `τ` an involution of `V` preserving `B`. Let `U ⊆ V` be a `τ`-stable subspace containing
its own left orthogonal (`B u z = 0` for all `u ∈ U` forces `z ∈ U`), whose `δ`-eigenvectors form at
most a line for each `δ` with `δ² = 1`. If `x ∈ U` and `y ∉ U` are `δ`-eigenvectors of `τ` with
`B x y = 0`, then `x = 0` (`LagrangianInvolution.eq_zero_of_pairing_eq_zero`).

At a Kolyvagin prime `λ` of an imaginary quadratic field `K`, `V = H¹(K_λ, E[p])` with the local
Tate pairing, `τ` the nontrivial element of `Gal(K_λ/ℚ_ℓ)`, and `U = H¹_unr(K_λ, E[p])`, the
local Kummer image. A Selmer class `s` and a Kolyvagin class `κ` in the same eigenspace with
`κ_λ ∉ U` and `⟨s_λ, κ_λ⟩ = 0` then have `s_λ = 0`. This is how the reciprocity law kills Selmer
classes in Kolyvagin's bound.

## The argument

Eigenvectors for eigenvalues `a`, `b` with `ab = −1` are orthogonal, since
`B x y = B (τ x) (τ y) = ab · B x y` and `2 ≠ 0` (`pairing_eq_zero_of_mul_eq_neg_one`). As `y ∉ U`
and `U` contains its left orthogonal, some `u ∈ U` has `B u y ≠ 0`. Its `δ`-component
`w = (u + δ τ u)/2` lies in `U`, and its `(−δ)`-component is orthogonal to `y`, so `B w y ≠ 0`.
Then `w ≠ 0`, `x = c • w` by the line condition, and `0 = B x y = c · B w y` gives `c = 0`.

**Constructor** (`LagrangianInvolution.of_finrank`). The line condition holds when `U` has
dimension at most two and `τ` is not `±1` on `U`: each eigenspace in `U` is then a proper subspace
of `U`. At a Kolyvagin prime `τ` acts on `U ≅ E[p]` as `Frob_ℓ`, with eigenvalues `1` and `−1`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- An involution `τ` of `V` preserving the pairing `B`, with a `τ`-stable subspace `U` that
contains its own left orthogonal and whose `δ`-eigenvectors (`δ² = 1`) form at most a line. -/
structure LagrangianInvolution (B : V →ₗ[k] V →ₗ[k] k) (τ : V →ₗ[k] V) (U : Submodule k V) :
    Prop where
  involutive : ∀ x, τ (τ x) = x
  pairing_map : ∀ x y, B (τ x) (τ y) = B x y
  map_mem : ∀ u ∈ U, τ u ∈ U
  mem_of_orthogonal : ∀ z, (∀ u ∈ U, B u z = 0) → z ∈ U
  eigen_line : ∀ δ : k, δ * δ = 1 → ∀ x ∈ U, ∀ w ∈ U, τ x = δ • x → τ w = δ • w → w ≠ 0 →
    ∃ c : k, x = c • w

/-- The `δ`-component `(z + δ τ z)/2` of `z`. -/
def eigenProj (τ : V →ₗ[k] V) (δ : k) (z : V) : V := (2 : k)⁻¹ • (z + δ • τ z)

theorem eigenProj_add_eigenProj_neg (τ : V →ₗ[k] V) (h2 : (2 : k) ≠ 0) (δ : k) (z : V) :
    eigenProj τ δ z + eigenProj τ (-δ) z = z := by
  unfold eigenProj
  rw [← smul_add, neg_smul, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul k z, smul_smul,
    inv_mul_cancel₀ h2, one_smul]

theorem map_eigenProj (τ : V →ₗ[k] V) (hτ : ∀ x, τ (τ x) = x) {δ : k} (hδ : δ * δ = 1)
    (z : V) : τ (eigenProj τ δ z) = δ • eigenProj τ δ z := by
  unfold eigenProj
  rw [map_smul, map_add, map_smul, hτ, smul_comm δ (2⁻¹ : k)]
  congr 1
  rw [smul_add, smul_smul, hδ, one_smul, add_comm]

theorem eigenProj_mem (τ : V →ₗ[k] V) {U : Submodule k V} (hU : ∀ u ∈ U, τ u ∈ U) (δ : k)
    {z : V} (hz : z ∈ U) : eigenProj τ δ z ∈ U :=
  U.smul_mem _ (U.add_mem hz (U.smul_mem _ (hU z hz)))

theorem eigenProj_of_eigen (τ : V →ₗ[k] V) (h2 : (2 : k) ≠ 0) {δ : k} (hδ : δ * δ = 1)
    {z : V} (hz : τ z = δ • z) : eigenProj τ δ z = z := by
  unfold eigenProj
  rw [hz, smul_smul, hδ, one_smul, ← two_smul k z, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Eigenvectors of an isometric involution for eigenvalues `a`, `b` with `ab = −1` are
orthogonal. -/
theorem pairing_eq_zero_of_mul_eq_neg_one {B : V →ₗ[k] V →ₗ[k] k} {τ : V →ₗ[k] V}
    (hB : ∀ x y, B (τ x) (τ y) = B x y) (h2 : (2 : k) ≠ 0) {a b : k} (hab : a * b = -1)
    {x y : V} (hx : τ x = a • x) (hy : τ y = b • y) : B x y = 0 := by
  have h := hB x y
  rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_comm b a, hab, neg_one_mul] at h
  have h' : (2 : k) * B x y = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h').resolve_left h2

/-- **Eigenlines in dimension two.** If `U` is `τ`-stable of dimension at most two and `τ` is not
`δ` on `U`, the `δ`-eigenvectors of `τ` in `U` form at most a line. -/
theorem exists_eq_smul_of_finrank_le_two (τ : V →ₗ[k] V) {U : Submodule k V}
    [FiniteDimensional k U] (hdim : Module.finrank k U ≤ 2) {δ : k}
    (hne : ∃ u ∈ U, τ u ≠ δ • u) {x w : V} (hx : x ∈ U) (hw : w ∈ U) (hxτ : τ x = δ • x)
    (hwτ : τ w = δ • w) (hw0 : w ≠ 0) : ∃ c : k, x = c • w := by
  let S : Submodule k V := U ⊓ LinearMap.ker (τ - δ • LinearMap.id)
  have hmem : ∀ z ∈ U, τ z = δ • z → z ∈ S := fun z hz hzτ =>
    ⟨hz, by simp [LinearMap.mem_ker, hzτ]⟩
  have hlt : S < U := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    obtain ⟨u, hu, hτu⟩ := hne
    have : u ∈ S := h ▸ hu
    exact hτu (sub_eq_zero.1 (by simpa using this.2))
  have hS : Module.finrank k S ≤ 1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have : FiniteDimensional k S := Submodule.finiteDimensional_of_le inf_le_left
  have hspan : k ∙ w = S := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 (hmem w hw hwτ))
    (by rw [finrank_span_singleton hw0]; exact hS)
  have hxS : x ∈ k ∙ w := hspan ▸ hmem x hx hxτ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hxS
  exact ⟨c, hc.symm⟩

namespace LagrangianInvolution

variable {B : V →ₗ[k] V →ₗ[k] k} {τ : V →ₗ[k] V} {U : Submodule k V}

/-- **A Lagrangian involution from dimension two.** An isometric involution with a `τ`-stable
subspace `U` of dimension at most two, containing its own left orthogonal, on which `τ` is neither
`1` nor `−1`. -/
theorem of_finrank (hτ : ∀ x, τ (τ x) = x) (hB : ∀ x y, B (τ x) (τ y) = B x y)
    (hU : ∀ u ∈ U, τ u ∈ U) (horth : ∀ z, (∀ u ∈ U, B u z = 0) → z ∈ U)
    [FiniteDimensional k U] (hdim : Module.finrank k U ≤ 2)
    (hne : ∀ δ : k, δ * δ = 1 → ∃ u ∈ U, τ u ≠ δ • u) : LagrangianInvolution B τ U where
  involutive := hτ
  pairing_map := hB
  map_mem := hU
  mem_of_orthogonal := horth
  eigen_line δ hδ _ hx _ hw hxτ hwτ hw0 :=
    exists_eq_smul_of_finrank_le_two τ hdim (hne δ hδ) hx hw hxτ hwτ hw0

/-- **The local step of Kolyvagin's argument.** A `δ`-eigenvector `x ∈ U` orthogonal to a
`δ`-eigenvector `y ∉ U` is zero. -/
theorem eq_zero_of_pairing_eq_zero (hL : LagrangianInvolution B τ U) (h2 : (2 : k) ≠ 0)
    {δ : k} (hδ : δ * δ = 1) {x y : V} (hx : x ∈ U) (hxτ : τ x = δ • x) (hy : y ∉ U)
    (hyτ : τ y = δ • y) (hxy : B x y = 0) : x = 0 := by
  obtain ⟨u, hu, huy⟩ : ∃ u ∈ U, B u y ≠ 0 := by
    by_contra h
    exact hy (hL.mem_of_orthogonal y fun u hu => by_contra fun h' => h ⟨u, hu, h'⟩)
  set w := eigenProj τ δ u with hw
  have hwU : w ∈ U := eigenProj_mem τ hL.map_mem δ hu
  have hwτ : τ w = δ • w := map_eigenProj τ hL.involutive hδ u
  have hneg : B (eigenProj τ (-δ) u) y = 0 :=
    pairing_eq_zero_of_mul_eq_neg_one hL.pairing_map h2 (a := -δ) (b := δ)
      (by rw [neg_mul, hδ]) (map_eigenProj τ hL.involutive (by rw [neg_mul_neg, hδ]) u) hyτ
  have hwy : B w y ≠ 0 := by
    have hsum := congrArg (fun z => B z y) (eigenProj_add_eigenProj_neg τ h2 δ u)
    simp only [map_add, LinearMap.add_apply, hneg, add_zero] at hsum
    rwa [hw, hsum]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hwy
    simp at hwy
  obtain ⟨c, rfl⟩ := hL.eigen_line δ hδ x hx w hwU hxτ hwτ hw0
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hxy
  rw [(mul_eq_zero.1 hxy).resolve_right hwy, zero_smul]

end LagrangianInvolution

end TauTrack.Kolyvagin
