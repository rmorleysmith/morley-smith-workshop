module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# An irreducible group with a transvection contains `SL₂(𝔽_p)`

Let `V` be a two-dimensional vector space over `𝔽_p` and `H` a group of linear automorphisms of
`V` with no stable line. If `H` contains a transvection `t` (`t ≠ 1`, `(t − 1)² = 0`), then `H`
contains every automorphism of determinant one (`mem_of_det_eq_one`), and `H = GL(V)` as soon as
`det : H → 𝔽_p^×` is onto (`eq_top_of_transvection`).

The proof is elementary.
* The axis `a = t w − w` of `t` is not a stable line, so some `k ∈ H` moves it off itself, to
  `b = k a`. Then `t` and `k t k⁻¹` are transvections with axes `a` and `b`, and `(b, a)` is a basis
  (`unipotent_shape`).
* In the basis `(b, a)` the powers of `t` are the lower unipotent matrices `L(x)` and the powers of
  `k t k⁻¹` the upper unipotent matrices `U(y)`; every `x, y ∈ 𝔽_p` occurs because `p` is prime
  (`exists_pow_eq`).
* A matrix `[[α, β], [γ, δ]]` of determinant one with `γ ≠ 0` is `U((α − 1)/γ) L(γ) U((δ − 1)/γ)`
  (`mem_of_coords_of_ne`); when `γ = 0`, multiplying by `L(1)` makes the lower-left entry `α ≠ 0`
  (`mem_of_coords`).

Classical (the step from irreducible to `SL₂` in Serre, Invent. Math. 15 (1972), §5.4).
-/

@[expose] public section

namespace TauTrack.LargeImage

open Module

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem repr_pair_zero (B : Basis (Fin 2) K V) (c d : K) : B.repr (c • B 0 + d • B 1) 0 = c := by
  simp

theorem repr_pair_one (B : Basis (Fin 2) K V) (c d : K) : B.repr (c • B 0 + d • B 1) 1 = d := by
  simp

/-- **The determinant in a two-term basis**: `[[α, β], [γ, δ]]` has determinant `αδ − βγ`. -/
theorem det_eq_of_basis (B : Basis (Fin 2) K V) (g : V →ₗ[K] V) {α β γ δ : K}
    (h0 : g (B 0) = α • B 0 + γ • B 1) (h1 : g (B 1) = β • B 0 + δ • B 1) :
    LinearMap.det g = α * δ - β * γ := by
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, h0, h1, repr_pair_zero, repr_pair_one]

theorem exists_coords (B : Basis (Fin 2) K V) (v : V) : ∃ c d : K, v = c • B 0 + d • B 1 :=
  ⟨B.repr v 0, B.repr v 1, by
    conv_lhs => rw [← B.sum_repr v]
    rw [Fin.sum_univ_two]⟩

theorem coords_eq_zero (B : Basis (Fin 2) K V) {c d : K} (h : c • B 0 + d • B 1 = 0) :
    c = 0 ∧ d = 0 := by
  refine ⟨?_, ?_⟩
  · simpa [h] using (repr_pair_zero B c d).symm
  · simpa [h] using (repr_pair_one B c d).symm

/-- **A transvection in a basis adapted to its axis.** If `(b, a)` is a basis, `s a = a`,
`(s − 1)² = 0` and `s ≠ 1`, then `s b = b + c • a` with `c ≠ 0`. -/
theorem unipotent_shape {a b : V} (hsp : ∀ v : V, ∃ c d : K, v = c • b + d • a)
    (hind : ∀ c d : K, c • b + d • a = 0 → c = 0 ∧ d = 0) (s : V →ₗ[K] V) (ha : s a = a)
    (hs2 : ∀ v, s (s v - v) = s v - v) (hs1 : ∃ v, s v ≠ v) :
    ∃ c : K, c ≠ 0 ∧ s b = b + c • a := by
  obtain ⟨α, β, hb⟩ := hsp (s b)
  have key := hs2 b
  rw [map_sub, hb, map_add, map_smul, map_smul, hb, ha] at key
  have h0 := (hind ((α - 1) * (α - 1)) ((α - 1) * β)
    (by linear_combination (norm := module) key)).1
  have hα : α = 1 := sub_eq_zero.1 (mul_self_eq_zero.1 h0)
  refine ⟨β, fun hβ ↦ ?_, by rw [hb, hα, one_smul]⟩
  obtain ⟨v, hv⟩ := hs1
  apply hv
  obtain ⟨c, d, rfl⟩ := hsp v
  rw [map_add, map_smul, map_smul, hb, ha, hα, hβ, one_smul, zero_smul, add_zero]

end Field

section Prime

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- **Powers of a transvection**: every `x ∈ 𝔽_p` occurs as `t^n b = b + x • a`. -/
theorem exists_pow_eq (t : V ≃ₗ[ZMod p] V) {a b : V} {c : ZMod p} (hc : c ≠ 0)
    (ha : t a = a) (hb : t b = b + c • a) (x : ZMod p) :
    ∃ n : ℕ, (t ^ n) a = a ∧ (t ^ n) b = b + x • a := by
  have key : ∀ n : ℕ, (t ^ n) a = a ∧ (t ^ n) b = b + ((n : ZMod p) * c) • a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih.1, ih.2, ha, map_add, map_smul,
        hb, ha]
      refine ⟨rfl, ?_⟩
      push_cast
      module
  refine ⟨(x * c⁻¹).val, (key _).1, ?_⟩
  rw [(key _).2, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- **Upper times lower times upper** (lower-left entry `γ ≠ 0`):
`[[α, β], [γ, δ]] = U((α − 1)/γ) L(γ) U((δ − 1)/γ)`. -/
theorem mem_of_coords_of_ne (H : Subgroup (V ≃ₗ[ZMod p] V)) {a b : V}
    (hsp : ∀ v : V, ∃ c d : ZMod p, v = c • b + d • a)
    (hL : ∀ x : ZMod p, ∃ h ∈ H, h a = a ∧ h b = b + x • a)
    (hU : ∀ y : ZMod p, ∃ h ∈ H, h b = b ∧ h a = a + y • b)
    {g : V ≃ₗ[ZMod p] V} {α β γ δ : ZMod p} (h0 : g b = α • b + γ • a)
    (h1 : g a = β • b + δ • a) (hdet : α * δ - β * γ = 1) (hγ : γ ≠ 0) : g ∈ H := by
  set x := (α - 1) * γ⁻¹
  set z := (δ - 1) * γ⁻¹
  have hx : γ * x = α - 1 := by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hγ, mul_one]
  have hz : γ * z = δ - 1 := by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hγ, mul_one]
  have hβ : x + z + z * γ * x = β := by
    have h : γ * (x + z + z * γ * x - β) = 0 := by
      linear_combination (1 + γ * z) * hx + α * hz + hdet
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hγ)
  obtain ⟨u₁, hu₁, hu₁b, hu₁a⟩ := hU x
  obtain ⟨l, hl, hla, hlb⟩ := hL γ
  obtain ⟨u₂, hu₂, hu₂b, hu₂a⟩ := hU z
  have e1 : g b = (u₁ * l * u₂) b := by
    simp only [mul_apply_eq_comp, map_add, map_smul, h0, hu₂b, hlb, hu₁a, hu₁b]
    linear_combination (norm := module) -(hx • b)
  have e2 : g a = (u₁ * l * u₂) a := by
    simp only [mul_apply_eq_comp, map_add, map_smul, h1, hu₂a, hla, hlb, hu₁a, hu₁b]
    linear_combination (norm := module) -(hβ • b) - hz • a
  have hg : g = u₁ * l * u₂ := by
    refine LinearEquiv.ext fun v ↦ ?_
    obtain ⟨c, d, rfl⟩ := hsp v
    simp only [map_add, map_smul, e1, e2]
  rw [hg]
  exact mul_mem (mul_mem hu₁ hl) hu₂

/-- **Every matrix of determinant one** is a product of the unipotent generators. -/
theorem mem_of_coords (H : Subgroup (V ≃ₗ[ZMod p] V)) {a b : V}
    (hsp : ∀ v : V, ∃ c d : ZMod p, v = c • b + d • a)
    (hL : ∀ x : ZMod p, ∃ h ∈ H, h a = a ∧ h b = b + x • a)
    (hU : ∀ y : ZMod p, ∃ h ∈ H, h b = b ∧ h a = a + y • b)
    {g : V ≃ₗ[ZMod p] V} {α β γ δ : ZMod p} (h0 : g b = α • b + γ • a)
    (h1 : g a = β • b + δ • a) (hdet : α * δ - β * γ = 1) : g ∈ H := by
  rcases ne_or_eq γ 0 with hγ | rfl
  · exact mem_of_coords_of_ne H hsp hL hU h0 h1 hdet hγ
  obtain ⟨l, hl, hla, hlb⟩ := hL 1
  have hα : α ≠ 0 := by
    rintro rfl
    simp at hdet
  have hlg : l * g ∈ H := by
    refine mem_of_coords_of_ne H hsp hL hU (α := α) (β := β) (γ := α) (δ := β + δ) ?_ ?_ ?_ hα
    · rw [mul_apply_eq_comp, h0, map_add, map_smul, map_smul, hla, hlb]
      module
    · rw [mul_apply_eq_comp, h1, map_add, map_smul, map_smul, hla, hlb]
      module
    · linear_combination hdet
  have := mul_mem (inv_mem hl) hlg
  rwa [inv_mul_cancel_left] at this

/-- **An irreducible group with a transvection contains `SL(V)`.** Let `H` act on the plane `V`
over `𝔽_p` with no stable line, and contain `t` with `(t − 1)² = 0`, `t ≠ 1`. Then every
automorphism of determinant one lies in `H`. -/
theorem mem_of_det_eq_one (h2 : finrank (ZMod p) V = 2) (H : Subgroup (V ≃ₗ[ZMod p] V))
    (hirr : ∀ v : V, v ≠ 0 → ∃ k ∈ H, k v ∉ Submodule.span (ZMod p) {v})
    {t : V ≃ₗ[ZMod p] V} (ht : t ∈ H) (ht2 : ∀ v, t (t v - v) = t v - v) (ht1 : ∃ v, t v ≠ v)
    {g : V ≃ₗ[ZMod p] V} (hg : LinearEquiv.det g = 1) : g ∈ H := by
  obtain ⟨w, hw⟩ := ht1
  set a := t w - w
  have ha0 : a ≠ 0 := sub_ne_zero.2 hw
  have hta : t a = a := ht2 w
  obtain ⟨k, hk, hka⟩ := hirr a ha0
  set b := k a
  have hli : LinearIndependent (ZMod p) ![b, a] := by
    refine linearIndependent_fin2.2 ⟨by simpa using ha0, fun c hc ↦ hka ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hc
    rw [← hc]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self a)
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by rw [h2, Fintype.card_fin])
  have hB0 : B 0 = b := by simp [B]
  have hB1 : B 1 = a := by simp [B]
  have hsp : ∀ v : V, ∃ c d : ZMod p, v = c • b + d • a := fun v ↦ by
    simpa [hB0, hB1] using exists_coords B v
  have hind : ∀ c d : ZMod p, c • b + d • a = 0 → c = 0 ∧ d = 0 := fun c d h ↦
    coords_eq_zero B (by rw [hB0, hB1]; exact h)
  -- `t` and its conjugate `t' = k t k⁻¹`, with axes `a` and `b`
  obtain ⟨c, hc, htb⟩ := unipotent_shape hsp hind (t : V →ₗ[ZMod p] V) hta ht2 ⟨w, hw⟩
  set t' := k * t * k⁻¹
  have ht'b : t' b = b := by
    simp only [t', b, mul_apply_eq_comp, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply, hta]
  have ht'2 : ∀ v, t' (t' v - v) = t' v - v := fun v ↦ by
    obtain ⟨u, rfl⟩ := k.surjective v
    simp only [t', mul_apply_eq_comp, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]
    rw [← map_sub, LinearEquiv.symm_apply_apply, ht2]
  have ht'1 : ∃ v, t' v ≠ v := ⟨k w, by
    simp only [t', mul_apply_eq_comp, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]
    exact fun h ↦ hw (k.injective h)⟩
  obtain ⟨c', hc', ht'a⟩ := unipotent_shape (a := b) (b := a)
    (fun v ↦ by obtain ⟨c, d, h⟩ := hsp v; exact ⟨d, c, by rw [h, add_comm]⟩)
    (fun c d h ↦ (hind d c (by rw [add_comm]; exact h)).symm) (t' : V →ₗ[ZMod p] V) ht'b ht'2
    ht'1
  have ht' : t' ∈ H := mul_mem (mul_mem hk ht) (inv_mem hk)
  -- the unipotent generators
  have hL : ∀ x : ZMod p, ∃ h ∈ H, h a = a ∧ h b = b + x • a := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_pow_eq t hc hta htb x
    exact ⟨t ^ n, pow_mem ht n, hn⟩
  have hU : ∀ y : ZMod p, ∃ h ∈ H, h b = b ∧ h a = a + y • b := fun y ↦ by
    obtain ⟨n, hn⟩ := exists_pow_eq t' hc' ht'b ht'a y
    exact ⟨t' ^ n, pow_mem ht' n, hn⟩
  -- `g` in the basis `(b, a)`
  obtain ⟨α, γ, h0⟩ := hsp (g b)
  obtain ⟨β, δ, h1⟩ := hsp (g a)
  have hdet : α * δ - β * γ = 1 := by
    have h := det_eq_of_basis B (g : V →ₗ[ZMod p] V) (α := α) (β := β) (γ := γ) (δ := δ)
      (by rw [hB0, hB1]; exact h0) (by rw [hB0, hB1]; exact h1)
    rw [← h, ← LinearEquiv.coe_det, hg, Units.val_one]
  exact mem_of_coords H hsp hL hU h0 h1 hdet

/-- **Irreducible, a transvection, and an onto determinant give `GL(V)`.** -/
theorem eq_top_of_transvection (h2 : finrank (ZMod p) V = 2) (H : Subgroup (V ≃ₗ[ZMod p] V))
    (hirr : ∀ v : V, v ≠ 0 → ∃ k ∈ H, k v ∉ Submodule.span (ZMod p) {v})
    {t : V ≃ₗ[ZMod p] V} (ht : t ∈ H) (ht2 : ∀ v, t (t v - v) = t v - v) (ht1 : ∃ v, t v ≠ v)
    (hdet : ∀ u : (ZMod p)ˣ, ∃ h ∈ H, LinearEquiv.det h = u) : H = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨h, hh, hdh⟩ := hdet (LinearEquiv.det g)
  have hg : h⁻¹ * g ∈ H := mem_of_det_eq_one h2 H hirr ht ht2 ht1
    (by rw [map_mul, map_inv, hdh, inv_mul_cancel])
  simpa using mul_mem hh hg

end Prime

end TauTrack.LargeImage
