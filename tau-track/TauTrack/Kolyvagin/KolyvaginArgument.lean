module

public import TauTrack.Kolyvagin.LagrangianEigen
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Finset.Basic

/-!
# Kolyvagin's argument in abstract form

**Theorem** (Kolyvagin 1988–1990; the bound of Gross, *Kolyvagin's work on modular elliptic curves*,
1991). Let `k` be a field with `2 ≠ 0`, `H` a `k`-space with an involution `τ` and a subspace `Sel`,
and `P` a set of primes. Suppose that for every `ℓ ∈ P` there is a localization `loc_ℓ : H → V_ℓ`,
compatible with involutions, into a space `V_ℓ` with a pairing, an isometric involution and a
Lagrangian `U_ℓ` (`LagrangianInvolution`) containing `loc_ℓ(Sel)`. Suppose given classes
`κ₁`, `κ_ℓ`, `κ_{ℓ₁ℓ₂}` with:

* **(A1)** `κ₁ ∈ Sel`, `κ₁ ≠ 0`;
* **(A2)** `τ κ₁ = ε κ₁`, `τ κ_ℓ = −ε κ_ℓ`, `τ κ_{ℓ₁ℓ₂} = ε κ_{ℓ₁ℓ₂}`, with `ε² = 1`;
* **(A4)** if `loc_ℓ κ₁ ≠ 0` then `loc_ℓ κ_ℓ ∉ U_ℓ`; if `loc_{ℓ₂} κ_{ℓ₁} ≠ 0` then
  `loc_{ℓ₂} κ_{ℓ₁ℓ₂} ∉ U_{ℓ₂}`;
* **reciprocity** for every `s ∈ Sel`: `⟨s, κ_ℓ⟩_ℓ = 0` and
  `⟨s, κ_{ℓ₁ℓ₂}⟩_{ℓ₁} + ⟨s, κ_{ℓ₁ℓ₂}⟩_{ℓ₂} = 0`;
* **Chebotarev**: for linearly independent eigenvectors `c₁, c₂` of `τ` and a finite set `S`,
  some `ℓ ∉ S` has `loc_ℓ c₁ ≠ 0` and `loc_ℓ c₂ ≠ 0`, and some `ℓ ∉ S` has `loc_ℓ c₁ ≠ 0` and
  `loc_ℓ c₂ = 0`.

Then `Sel = k · κ₁` (`KolyvaginArgument.sel_eq_span`).

For an elliptic curve `E/ℚ`, an imaginary quadratic field `K` and an odd prime `p`, `H` is
`H¹(K, E[p])`, `Sel = Sel_p(E/K)`, `P` the Kolyvagin primes, `V_ℓ = H¹(K_λ, E[p])` with the local
Tate pairing and `U_ℓ` the unramified classes. Reciprocity is the global sum formula for the Weil
cup product, with every place outside `n` contributing zero because both classes are local Kummer
classes there (**(A3)**). The Chebotarev hypothesis is Kolyvagin's choice of auxiliary primes.
Mazur and Rubin's Kolyvagin systems (2004) are the general framework; this is the depth-two,
`p`-torsion case with the sign decomposition under complex conjugation.

## The argument

1. *The eigenspace opposite to `κ₁` meets `Sel` in zero.* For `s ∈ Sel` let `t` be its
   `(−ε)`-component. If `t ≠ 0`, choose `ℓ` with `loc_ℓ κ₁ ≠ 0`, `loc_ℓ t ≠ 0`. Then
   `y = loc_ℓ κ_ℓ ∉ U_ℓ` is a `(−ε)`-eigenvector, `⟨loc_ℓ s, y⟩ = 0` by reciprocity, the
   `ε`-component of `loc_ℓ s` is orthogonal to `y`, so `⟨loc_ℓ t, y⟩ = 0`, and the local step
   (`LagrangianInvolution.eq_zero_of_pairing_eq_zero`) gives `loc_ℓ t = 0`.
2. *The eigenspace of `κ₁` meets `Sel` in `k · κ₁`.* If `s ∈ Sel` is an `ε`-eigenvector independent
   of `κ₁`, choose `ℓ₁` with `loc_{ℓ₁} κ₁ ≠ 0`, `loc_{ℓ₁} s = 0`; then `κ_{ℓ₁} ≠ 0`. Choose
   `ℓ₂ ≠ ℓ₁` with `loc_{ℓ₂} s ≠ 0`, `loc_{ℓ₂} κ_{ℓ₁} ≠ 0`. Reciprocity for `κ_{ℓ₁ℓ₂}` leaves only
   the `ℓ₂` term, and the local step gives `loc_{ℓ₂} s = 0`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

variable {k H P : Type*} [Field k] [AddCommGroup H] [Module k H]
  {V : P → Type*} [∀ ℓ, AddCommGroup (V ℓ)] [∀ ℓ, Module k (V ℓ)]

/-- The data and hypotheses of Kolyvagin's argument with classes indexed by `1`, `ℓ` and
`(ℓ₁, ℓ₂)`, in abstract form. -/
structure KolyvaginArgument (τ : H →ₗ[k] H) (Sel : Submodule k H)
    (B : ∀ ℓ, V ℓ →ₗ[k] V ℓ →ₗ[k] k) (τV : ∀ ℓ, V ℓ →ₗ[k] V ℓ) (U : ∀ ℓ, Submodule k (V ℓ))
    (loc : ∀ ℓ, H →ₗ[k] V ℓ) (ε : k) (κ₁ : H) (κ₂ : P → H) (κ₃ : P → P → H) : Prop where
  two_ne_zero : (2 : k) ≠ 0
  ε_mul_ε : ε * ε = 1
  involutive : ∀ c, τ (τ c) = c
  lagrangian : ∀ ℓ, LagrangianInvolution (B ℓ) (τV ℓ) (U ℓ)
  loc_map : ∀ ℓ c, loc ℓ (τ c) = τV ℓ (loc ℓ c)
  loc_mem : ∀ ℓ, ∀ s ∈ Sel, loc ℓ s ∈ U ℓ
  κ₁_mem : κ₁ ∈ Sel
  κ₁_ne_zero : κ₁ ≠ 0
  map_κ₁ : τ κ₁ = ε • κ₁
  map_κ₂ : ∀ ℓ, τ (κ₂ ℓ) = (-ε) • κ₂ ℓ
  map_κ₃ : ∀ ℓ₁ ℓ₂, τ (κ₃ ℓ₁ ℓ₂) = ε • κ₃ ℓ₁ ℓ₂
  sing₂ : ∀ ℓ, loc ℓ κ₁ ≠ 0 → loc ℓ (κ₂ ℓ) ∉ U ℓ
  sing₃ : ∀ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ → loc ℓ₂ (κ₂ ℓ₁) ≠ 0 → loc ℓ₂ (κ₃ ℓ₁ ℓ₂) ∉ U ℓ₂
  recip₂ : ∀ ℓ, ∀ s ∈ Sel, B ℓ (loc ℓ s) (loc ℓ (κ₂ ℓ)) = 0
  recip₃ : ∀ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ → ∀ s ∈ Sel,
    B ℓ₁ (loc ℓ₁ s) (loc ℓ₁ (κ₃ ℓ₁ ℓ₂)) + B ℓ₂ (loc ℓ₂ s) (loc ℓ₂ (κ₃ ℓ₁ ℓ₂)) = 0
  cheb_both : ∀ c₁ c₂ : H, ∀ δ₁ δ₂ : k, δ₁ * δ₁ = 1 → δ₂ * δ₂ = 1 → τ c₁ = δ₁ • c₁ →
    τ c₂ = δ₂ • c₂ → LinearIndependent k ![c₁, c₂] → ∀ S : Finset P,
      ∃ ℓ ∉ S, loc ℓ c₁ ≠ 0 ∧ loc ℓ c₂ ≠ 0
  cheb_one : ∀ c₁ c₂ : H, ∀ δ₁ δ₂ : k, δ₁ * δ₁ = 1 → δ₂ * δ₂ = 1 → τ c₁ = δ₁ • c₁ →
    τ c₂ = δ₂ • c₂ → LinearIndependent k ![c₁, c₂] → ∀ S : Finset P,
      ∃ ℓ ∉ S, loc ℓ c₁ ≠ 0 ∧ loc ℓ c₂ = 0

/-- Nonzero eigenvectors for eigenvalues `a ≠ b` are linearly independent. -/
theorem linearIndependent_of_eigen {τ : H →ₗ[k] H} {a b : k} (hab : a ≠ b) {c₁ c₂ : H}
    (h₁ : τ c₁ = a • c₁) (h₂ : τ c₂ = b • c₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    LinearIndependent k ![c₁, c₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hτ : s • a • c₁ + t • b • c₂ = 0 := by
    have := congrArg τ hst
    rwa [map_add, map_smul, map_smul, h₁, h₂, map_zero] at this
  -- `a • hst − hτ` gives `t (a − b) c₂ = 0`.
  have ht : (t * (a - b)) • c₂ = 0 := by
    have h' := congrArg (fun z => a • z) hst
    simp only [smul_add, smul_zero] at h'
    have : (t * (a - b)) • c₂ = (a • s • c₁ + a • t • c₂) - (s • a • c₁ + t • b • c₂) := by
      rw [smul_comm a s c₁, mul_sub, sub_smul, mul_smul, mul_smul, smul_comm t a c₂]
      abel
    rw [this, h', hτ, sub_zero]
  have ht0 : t = 0 := by
    rcases smul_eq_zero.1 ht with h | h
    · exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hab)
    · exact absurd h hc₂
  subst ht0
  rw [zero_smul, add_zero, smul_eq_zero] at hst
  exact ⟨hst.resolve_right hc₁, rfl⟩

theorem linearIndependent_of_not_mem_span {c₁ c₂ : H} (hc₁ : c₁ ≠ 0)
    (hc₂ : c₂ ∉ Submodule.span k {c₁}) : LinearIndependent k ![c₁, c₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero, smul_eq_zero] at hst
    exact ⟨hst.resolve_right hc₁, rfl⟩
  · refine absurd ?_ hc₂
    have : c₂ = (-(t⁻¹ * s)) • c₁ := by
      have h := congrArg (fun z => t⁻¹ • z) hst
      simp only [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul, smul_zero] at h
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm, h]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c₁)

namespace KolyvaginArgument

variable {τ : H →ₗ[k] H} {Sel : Submodule k H} {B : ∀ ℓ, V ℓ →ₗ[k] V ℓ →ₗ[k] k}
  {τV : ∀ ℓ, V ℓ →ₗ[k] V ℓ} {U : ∀ ℓ, Submodule k (V ℓ)} {loc : ∀ ℓ, H →ₗ[k] V ℓ} {ε : k}
  {κ₁ : H} {κ₂ : P → H} {κ₃ : P → P → H}

theorem ε_ne_neg (hK : KolyvaginArgument τ Sel B τV U loc ε κ₁ κ₂ κ₃) : ε ≠ -ε := by
  intro h
  have h2ε : (2 : k) * ε = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2ε with h | h
  · exact hK.two_ne_zero h
  · have := hK.ε_mul_ε
    rw [h, mul_zero] at this
    exact zero_ne_one this

theorem negε_mul_negε (hK : KolyvaginArgument τ Sel B τV U loc ε κ₁ κ₂ κ₃) :
    (-ε) * (-ε) = 1 := by
  rw [neg_mul_neg, hK.ε_mul_ε]

/-- Localization of an eigenvector is an eigenvector. -/
theorem loc_eigen (hK : KolyvaginArgument τ Sel B τV U loc ε κ₁ κ₂ κ₃) (ℓ : P) {δ : k} {c : H}
    (hc : τ c = δ • c) : τV ℓ (loc ℓ c) = δ • loc ℓ c := by
  rw [← hK.loc_map, hc, map_smul]

/-- The local step applied to a localized Selmer component. -/
theorem loc_eq_zero (hK : KolyvaginArgument τ Sel B τV U loc ε κ₁ κ₂ κ₃) {ℓ : P} {δ : k}
    (hδ : δ * δ = 1) {s κ : H} (hsU : loc ℓ s ∈ U ℓ) (hs : τ s = δ • s) (hκ : τ κ = δ • κ)
    (hκU : loc ℓ κ ∉ U ℓ) (hB : B ℓ (loc ℓ s) (loc ℓ κ) = 0) : loc ℓ s = 0 :=
  (hK.lagrangian ℓ).eq_zero_of_pairing_eq_zero hK.two_ne_zero hδ hsU (hK.loc_eigen ℓ hs) hκU
    (hK.loc_eigen ℓ hκ) hB

/-- **Step 1.** The `(−ε)`-component of a Selmer class vanishes. -/
theorem eigenProj_neg_eq_zero (hK : KolyvaginArgument τ Sel B τV U loc ε κ₁ κ₂ κ₃) {s : H}
    (hs : s ∈ Sel) : eigenProj τ (-ε) s = 0 := by
  set t := eigenProj τ (-ε) s with ht_def
  have htτ : τ t = (-ε) • t := map_eigenProj τ hK.involutive hK.negε_mul_negε s
  by_contra ht
  obtain ⟨ℓ, -, hκℓ, htℓ⟩ := hK.cheb_both κ₁ t ε (-ε) hK.ε_mul_ε hK.negε_mul_negε hK.map_κ₁ htτ
    (linearIndependent_of_eigen hK.ε_ne_neg hK.map_κ₁ htτ hK.κ₁_ne_zero ht) ∅
  -- The `ε`-component of `s` is orthogonal to `κ_ℓ`.
  have hε : B ℓ (loc ℓ (eigenProj τ ε s)) (loc ℓ (κ₂ ℓ)) = 0 :=
    pairing_eq_zero_of_mul_eq_neg_one (hK.lagrangian ℓ).pairing_map hK.two_ne_zero
      (a := ε) (b := -ε) (by rw [mul_neg, hK.ε_mul_ε])
      (hK.loc_eigen ℓ (map_eigenProj τ hK.involutive hK.ε_mul_ε s)) (hK.loc_eigen ℓ (hK.map_κ₂ ℓ))
  have htB : B ℓ (loc ℓ t) (loc ℓ (κ₂ ℓ)) = 0 := by
    have h := hK.recip₂ ℓ s hs
    rw [← eigenProj_add_eigenProj_neg τ hK.two_ne_zero ε s, map_add, map_add,
      LinearMap.add_apply, hε, zero_add] at h
    exact h
  have htU : loc ℓ t ∈ U ℓ := by
    have : loc ℓ t = eigenProj (τV ℓ) (-ε) (loc ℓ s) := by
      rw [ht_def]
      unfold eigenProj
      rw [map_smul, map_add, map_smul, hK.loc_map]
    rw [this]
    exact eigenProj_mem _ (hK.lagrangian ℓ).map_mem _ (hK.loc_mem ℓ s hs)
  exact htℓ (hK.loc_eq_zero hK.negε_mul_negε htU htτ (hK.map_κ₂ ℓ) (hK.sing₂ ℓ hκℓ) htB)

/-- Selmer classes are `ε`-eigenvectors. -/
theorem map_eq_smul_of_mem (hK : KolyvaginArgument τ Sel B τV U loc ε κ₁ κ₂ κ₃) {s : H}
    (hs : s ∈ Sel) : τ s = ε • s := by
  have h := eigenProj_add_eigenProj_neg τ hK.two_ne_zero ε s
  rw [hK.eigenProj_neg_eq_zero hs, add_zero] at h
  rw [← h]
  exact map_eigenProj τ hK.involutive hK.ε_mul_ε s

/-- **Step 2.** Every Selmer class is a multiple of `κ₁`. -/
theorem mem_span_of_mem (hK : KolyvaginArgument τ Sel B τV U loc ε κ₁ κ₂ κ₃) {s : H}
    (hs : s ∈ Sel) : s ∈ Submodule.span k {κ₁} := by
  have hsτ := hK.map_eq_smul_of_mem hs
  by_contra hspan
  have hs0 : s ≠ 0 := fun h => hspan (h ▸ Submodule.zero_mem _)
  obtain ⟨ℓ₁, -, hκ₁, hs₁⟩ := hK.cheb_one κ₁ s ε ε hK.ε_mul_ε hK.ε_mul_ε hK.map_κ₁ hsτ
    (linearIndependent_of_not_mem_span hK.κ₁_ne_zero hspan) ∅
  have hsing := hK.sing₂ ℓ₁ hκ₁
  have hκ₂0 : κ₂ ℓ₁ ≠ 0 := by
    intro h
    rw [h, map_zero] at hsing
    exact hsing (Submodule.zero_mem _)
  obtain ⟨ℓ₂, hℓ₂, hs₂, hκ₂⟩ := hK.cheb_both s (κ₂ ℓ₁) ε (-ε) hK.ε_mul_ε hK.negε_mul_negε hsτ
    (hK.map_κ₂ ℓ₁) (linearIndependent_of_eigen hK.ε_ne_neg hsτ (hK.map_κ₂ ℓ₁) hs0 hκ₂0) {ℓ₁}
  have hne : ℓ₁ ≠ ℓ₂ := fun h => hℓ₂ (h ▸ Finset.mem_singleton_self ℓ₁)
  have hB : B ℓ₂ (loc ℓ₂ s) (loc ℓ₂ (κ₃ ℓ₁ ℓ₂)) = 0 := by
    have h := hK.recip₃ ℓ₁ ℓ₂ hne s hs
    rwa [hs₁, map_zero, LinearMap.zero_apply, zero_add] at h
  exact hs₂ (hK.loc_eq_zero hK.ε_mul_ε (hK.loc_mem ℓ₂ s hs) hsτ (hK.map_κ₃ ℓ₁ ℓ₂)
    (hK.sing₃ ℓ₁ ℓ₂ hne hκ₂) hB)

/-- **Kolyvagin's bound, abstract form.** `Sel = k · κ₁`. -/
theorem sel_eq_span (hK : KolyvaginArgument τ Sel B τV U loc ε κ₁ κ₂ κ₃) :
    Sel = Submodule.span k {κ₁} :=
  le_antisymm (fun _ hs => hK.mem_span_of_mem hs)
    ((Submodule.span_singleton_le_iff_mem _ _).2 hK.κ₁_mem)

end KolyvaginArgument

end TauTrack.Kolyvagin
