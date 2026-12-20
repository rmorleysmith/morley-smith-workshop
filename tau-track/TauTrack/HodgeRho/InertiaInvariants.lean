module

public import TauTrack.HodgeRho.FourfoldGalois

/-!
# Inertia invariants of `⋀⁴ V` at the bad primes `2` and `3`

Over `ℚ`, `E_i : y² = x³ − x` (`32a2`) has additive, potentially good reduction at `2` and good
supersingular reduction at `3`; `E_ρ : y² + y = x³` (`27a3`) the other way round. In the CM
eigenbasis `(v, v̄, v, v̄, w, w̄, w, w̄)` of `V = V_i × V_i × V_ρ × V_ρ` (FourfoldGalois,
`blockAction_galV`) an inertia group `I` at `2` acts

* trivially on `V_ρ` (good reduction, Néron–Ogg–Shafarevich);
* with determinant `1` (`χ_ℓ` is unramified at `2 ≠ ℓ`), so by `diag(u, u⁻¹)` on `V_i` if it fixes
  `i` and antidiagonally if it moves `i`;
* with an element moving `i` (`ℚ(i)/ℚ` is ramified at `2`) and an element `diag(u, u⁻¹)` with
  `u² ≠ 1` (the Hecke character `ψ_i` has order `4` on inertia, so `ψ_i²` is ramified at `1 + i`).

At `3` the same holds with `E_i` and `E_ρ` exchanged.

## Main results

* `map_coordsA`: a block-monomial map on all `70` monomials of `⋀⁴ V`, in coordinates;
  `pow4_le_range`: **the monomials span `⋀⁴ V`**.
* `Wc`, `finrank_Wc`: the coordinate space `f(U) = 0` for `U` unbalanced on `V_i`,
  `f(U) = ε(U) f(sU)`; **its dimension is `20`** (`reps`: one monomial per orbit of `s`);
  `Wc_psi_sq`: **the monomials of `Ψ²` carry no invariants** (`L_K(Ψ², s)` has factor `1`).
* `fixed4_eq_map`, `finrank_fixed4`: **for any set of maps of the shape above
  (`InertiaShape`), the invariants in `⋀⁴ V` are the image of `Wc`, of dimension `20`**;
  `model_shape`: the hypotheses hold for `diag(2, 1/2)` and `s` on `ℚ⁸`.
* `finrank_inertia_two`, `finrank_inertia_three`: **the genuine statement for `galV`**: for a set
  `I ⊆ Gal(ℚ̄/ℚ)` with `χ_ℓ = 1` and `ρ_ρ = 1` (resp. `ρ_i = 1`) on `I`, an element moving `i`
  (resp. `ρ`) and an element fixing it with `ρ_i ≠ ±1` (resp. `ρ_ρ ≠ ±1`), **the `I`-invariants
  of `⋀⁴ V_ℓ(A)` have dimension `20`**. These four properties are those of an inertia group at
  `2` (resp. `3`); that the inertia group has them is the local input of the construction sheet.
* `euler_factor_two_three`: the Euler factor of `L(H⁴(A), s)` (STRUCTURES 1.169) at `p = 2, 3` is
  `(1 − p²X)¹¹ (1 + p²X)³ (1 − p⁴X²)³ = (1 − p²X)¹⁴ (1 + p²X)⁶`, of degree `20 = dim (⋀⁴ V)^I`.
  The eigenvalues `p²` (`14` times) and `−p²` (`6` times) of Frobenius on `(⋀⁴ V)^I` are checked
  exactly in `scripts/numerics/hrho_badprimes.py`.

Classical sources: Serre–Tate, *Good reduction of abelian varieties* (1968), for
Néron–Ogg–Shafarevich and the inertia of CM abelian varieties; Deuring (1953) for the CM
eigenlines; Grothendieck (SGA 7, exposé IX) for `det(1 − X Frob | V^I)` as the Euler factor.
-/

@[expose] public section

open Module

namespace TauTrack.HodgeRho.InertiaInvariants

open FourfoldClasses WedgeMonomial CMEigenbasis

/-! ### The seventy monomials of degree four -/

/-- The `70` monomials of `⋀⁴`. -/
def all4 : Finset (Finset (Fin 8)) := Finset.univ.powersetCard 4

theorem card_of_mem_all4 {S : Finset (Fin 8)} (h : S ∈ all4) : S.card = 4 :=
  (Finset.mem_powersetCard.mp h).2

theorem flipSet_mem_all4 (m : Move) {S : Finset (Fin 8)} (h : S ∈ all4) :
    flipSet m S ∈ all4 := by
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  rw [flipSet, Finset.card_image_of_injective _ (flip_involutive m).injective]
  exact card_of_mem_all4 h

theorem flipSet_flipSet_self (m : Move) (S : Finset (Fin 8)) : flipSet m (flipSet m S) = S := by
  rw [flipSet_flipSet, Move.add_self, flipSet_zero]

/-- `m` on the monomials of degree four. -/
def actA (m : Move) (U : all4) : all4 := ⟨flipSet m U, flipSet_mem_all4 m U.2⟩

theorem actA_actA (m : Move) (U : all4) : actA m (actA m U) = U :=
  Subtype.ext (flipSet_flipSet_self m U)

theorem actA_zero (U : all4) : actA (false, false) U = U := Subtype.ext (flipSet_zero U)

theorem pairSign_zero (S : Finset (Fin 8)) : pairSign (false, false) S = 1 := by
  simp [pairSign, movedC, moved]

/-! ### A block-monomial map in coordinates -/

section Action

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {b : Basis (Fin 8) k V}

/-- The scalar of a block-monomial map on the monomial `S`. -/
def lam (m : Move) (c : Fin 4 → k) (S : Finset (Fin 8)) : k :=
  (pairSign m S : k) * ∏ j ∈ S, c (cl j)

/-- **A block-monomial map on `⋀⁴` in coordinates**: `f ↦ (U ↦ λ(mU) f(mU))`. -/
theorem map_coordsA {G : V →ₗ[k] V} {m : Move} {c : Fin 4 → k}
    (hG : ∀ j, G (b j) = c (cl j) • b (FourfoldClasses.flip m j)) (f : all4 → k) :
    ExteriorAlgebra.map G (coords b all4 f) =
      coords b all4 (fun U ↦ lam m c (actA m U) * f (actA m U)) := by
  have hi : Function.Involutive (actA m) := actA_actA m
  rw [coords_apply, coords_apply, map_sum, ← Equiv.sum_comp hi.toPerm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [Function.Involutive.coe_toPerm, map_smul]
  have e : flipSet m (actA m T : Finset (Fin 8)) = T := flipSet_flipSet_self m T
  rw [map_mono (c := fun j ↦ c (cl j)) hG, e, smul_smul]
  congr 1
  simp only [lam]
  ring

theorem lam_shape (m1 : Bool) (c0 c1 : k) (S : Finset (Fin 8)) :
    lam (m1, false) ![c0, c1, 1, 1] S =
      (pairSign (m1, false) S : k) * (c0 ^ cnt S 0 * c1 ^ cnt S 1) := by
  rw [lam, prod_cl]
  simp

variable (b) in
/-- **The monomials span `⋀⁴ V`**: every element of `⋀⁴ V` has coordinates. -/
theorem pow4_le_range : ⋀[k]^4 V ≤ LinearMap.range (coords b all4) := by
  intro x hx
  have e := congrArg Subtype.val ((b.exteriorPower 4).sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at e
  rw [← e]
  refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
  have hs : s.1.card = 4 := Set.powersetCard.mem_iff.mp s.2
  have hm : s.1 ∈ all4 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩
  refine ⟨Pi.single ⟨s.1, hm⟩ 1, ?_⟩
  rw [coords_single b ⟨s.1, hm⟩, mono_eq_basis b _ hs]

end Action

/-! ### Balanced monomials and the sign of `s` -/

/-- The move of an element of inertia at `2` that moves `i`. -/
abbrev mT : Move := (true, false)

/-- **Balanced on `V_i`**: as many `v` as `v̄` of `E_i`. -/
def bal (S : Finset (Fin 8)) : Prop := cnt S 0 = cnt S 1

instance : DecidablePred bal := fun S ↦ inferInstanceAs (Decidable (cnt S 0 = cnt S 1))

/-- **The sign of `s` on a balanced monomial**: `s e_{sU} = ε(U) e_U`. -/
def eps (S : Finset (Fin 8)) : ℤ := pairSign mT (flipSet mT S) * (-1) ^ cnt S 0

/-- **One monomial in each orbit of `s` on the balanced monomials**: `20` of them. -/
def reps : Finset (Finset (Fin 8)) :=
  all4.filter fun U ↦ bal U ∧ ¬(1 ∈ U ∧ 2 ∈ U ∧ 0 ∉ U)

theorem card_reps : reps.card = 20 := by decide +kernel

theorem mem_all4_of_mem_reps {U : Finset (Fin 8)} (h : U ∈ reps) : U ∈ all4 :=
  (Finset.mem_filter.mp h).1

theorem bal_of_mem_reps {U : Finset (Fin 8)} (h : U ∈ reps) : bal U :=
  (Finset.mem_filter.mp h).2.1

theorem cnt_flip :
    ∀ U ∈ all4, cnt (flipSet mT U) 0 = cnt U 1 ∧ cnt (flipSet mT U) 1 = cnt U 0 := by
  decide +kernel

theorem cnt_le : ∀ U ∈ all4, cnt U 0 ≤ 2 ∧ cnt U 1 ≤ 2 := by decide +kernel

theorem reps_flip : ∀ U ∈ reps, flipSet mT U ∈ reps → flipSet mT U = U := by decide +kernel

theorem eps_fixed : ∀ U ∈ reps, flipSet mT U = U → eps U = 1 := by decide +kernel

theorem reps_cover : ∀ U ∈ all4, bal U → U ∈ reps ∨ flipSet mT U ∈ reps := by decide +kernel

theorem eps_mul : ∀ U ∈ all4, bal U → eps U * eps (flipSet mT U) = 1 := by decide +kernel

theorem bal_flip {U : Finset (Fin 8)} (hU : U ∈ all4) : bal (flipSet mT U) ↔ bal U := by
  obtain ⟨h0, h1⟩ := cnt_flip U hU
  unfold bal
  rw [h0, h1]
  exact eq_comm

/-! ### The coordinate space of the invariants -/

section Coordinates

variable (k : Type*) [Field k]

/-- **The invariants in coordinates**: `f(U) = 0` off the balanced monomials and
`f(U) = ε(U) f(sU)`. -/
def Wc : Submodule k (all4 → k) where
  carrier := {f | ∀ U : all4, (¬bal U → f U = 0) ∧ f U = (eps U : k) * f (actA mT U)}
  add_mem' {f g} hf hg U := by
    refine ⟨fun h ↦ by simp [(hf U).1 h, (hg U).1 h], ?_⟩
    simp only [Pi.add_apply]
    rw [(hf U).2, (hg U).2]
    ring
  zero_mem' U := ⟨fun _ ↦ rfl, by simp⟩
  smul_mem' r f hf U := by
    refine ⟨fun h ↦ by simp [(hf U).1 h], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [(hf U).2]
    ring

variable {k}

theorem mem_Wc {f : all4 → k} :
    f ∈ Wc k ↔ ∀ U : all4, (¬bal U → f U = 0) ∧ f U = (eps U : k) * f (actA mT U) :=
  Iff.rfl

variable (k)

/-- Restriction to the representatives. -/
def restr : Wc k →ₗ[k] (reps → k) where
  toFun f r := f.1 ⟨r, mem_all4_of_mem_reps r.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restr_injective : Function.Injective (restr k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have h (r : reps) : f.1 ⟨r, mem_all4_of_mem_reps r.2⟩ = 0 := congrFun hf r
  refine Subtype.ext (funext fun U ↦ ?_)
  by_cases hb : bal U
  · rcases reps_cover U U.2 hb with hU | hU
    · exact h ⟨U, hU⟩
    · rw [(mem_Wc.mp f.2 U).2]
      exact mul_eq_zero_of_right _ (h ⟨_, hU⟩)
  · exact (mem_Wc.mp f.2 U).1 hb

/-- The extension of a function on the representatives by zero. -/
def ofR (h : reps → k) (S : Finset (Fin 8)) : k := if hS : S ∈ reps then h ⟨S, hS⟩ else 0

/-- **The extension to the invariants**: `h` on `reps`, `ε(U) h(sU)` on the other orbit point. -/
def extR (h : reps → k) (S : Finset (Fin 8)) : k :=
  if S ∈ reps then ofR k h S else (eps S : k) * ofR k h (flipSet mT S)

theorem extR_mem (h : reps → k) : (fun U : all4 ↦ extR k h U) ∈ Wc k := by
  rw [mem_Wc]
  intro U
  have hff : flipSet mT (flipSet mT (U : Finset (Fin 8))) = U := flipSet_flipSet_self _ _
  have hofR {S : Finset (Fin 8)} (hS : S ∉ reps) : ofR k h S = 0 := by
    simp [ofR, hS]
  refine ⟨fun hb ↦ ?_, ?_⟩
  · have h1 : (U : Finset (Fin 8)) ∉ reps := fun hm ↦ hb (bal_of_mem_reps hm)
    have h2 : flipSet mT (U : Finset (Fin 8)) ∉ reps :=
      fun hm ↦ hb ((bal_flip U.2).mp (bal_of_mem_reps hm))
    simp only [extR, h1, ↓reduceIte, hofR h2, mul_zero]
  · change extR k h U = (eps U : k) * extR k h (flipSet mT U)
    by_cases h1 : (U : Finset (Fin 8)) ∈ reps <;>
      by_cases h2 : flipSet mT (U : Finset (Fin 8)) ∈ reps
    · have e := reps_flip _ h1 h2
      simp only [extR, h1, h2, ↓reduceIte]
      rw [e, eps_fixed _ h1 e, Int.cast_one, one_mul]
    · simp only [extR, h1, h2, ↓reduceIte, hff]
      rw [← mul_assoc, ← Int.cast_mul, eps_mul _ U.2 (bal_of_mem_reps h1), Int.cast_one, one_mul]
    · simp only [extR, h1, h2, ↓reduceIte]
    · simp only [extR, h1, h2, ↓reduceIte, hff, hofR h1, hofR h2, mul_zero]

theorem restr_surjective : Function.Surjective (restr k) := by
  intro h
  refine ⟨⟨_, extR_mem k h⟩, funext fun r ↦ ?_⟩
  change extR k h r = h r
  simp [extR, ofR, r.2]

/-- **The invariants have dimension `20`** in coordinates. -/
theorem finrank_Wc : finrank k (Wc k) = 20 := by
  rw [LinearEquiv.finrank_eq
      (LinearEquiv.ofBijective (restr k) ⟨restr_injective k, restr_surjective k⟩),
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_reps]

/-- The monomials `v v w w` and `v̄ v̄ w̄ w̄` of `Ψ²` are unbalanced on `V_i`. -/
theorem psi_sq_not_bal : ¬bal {0, 2, 4, 6} ∧ ¬bal {1, 3, 5, 7} := by decide +kernel

/-- **`Ψ²` has no inertia invariants**: every vector of `Wc` has zero coordinates on the
monomials of `Ψ²` (in the exchanged basis at `3` these are the same two sets), so
`L_K(Ψ², s)` has Euler factor `1` at `2` and at `3`. -/
theorem Wc_psi_sq {f : all4 → k} (hf : f ∈ Wc k) :
    f ⟨{0, 2, 4, 6}, by decide +kernel⟩ = 0 ∧ f ⟨{1, 3, 5, 7}, by decide +kernel⟩ = 0 :=
  ⟨(mem_Wc.mp hf _).1 psi_sq_not_bal.1, (mem_Wc.mp hf _).1 psi_sq_not_bal.2⟩

end Coordinates

/-! ### Inertia at the additive block -/

section Abstract

variable {k V Γ : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **The invariants in `⋀⁴ V`** of the elements `σ ∈ I` acting through `G`. -/
def fixed4 (G : Γ → V →ₗ[k] V) (I : Set Γ) : Submodule k (ExteriorAlgebra k V) where
  carrier := {x | x ∈ ⋀[k]^4 V ∧ ∀ σ ∈ I, ExteriorAlgebra.map (G σ) x = x}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun σ hσ ↦ by rw [map_add, hx.2 σ hσ, hy.2 σ hσ]⟩
  zero_mem' := ⟨zero_mem _, fun σ _ ↦ map_zero _⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, fun σ hσ ↦ by rw [map_smul, hx.2 σ hσ]⟩

/-- **The shape of an element of inertia at the additive block `V_i`**: `diag(c₀, c₁)` (`m₁` false)
or antidiagonal (`m₁` true) on each copy of `V_i`, of determinant `1`, and trivial on `V_ρ`. -/
def InertiaShape (b : Basis (Fin 8) k V) (g : V →ₗ[k] V) (m1 : Bool) (c0 c1 : k) : Prop :=
  c0 * c1 = sgnB m1 ∧
    ∀ j, g (b j) = ![c0, c1, 1, 1] (cl j) • b (FourfoldClasses.flip (m1, false) j)

theorem pow_mul_pow_ne_one {c0 c1 : k} (h01 : c0 * c1 = 1) (hc : c0 ^ 2 ≠ 1) {a b : ℕ}
    (ha : a ≤ 2) (hb : b ≤ 2) (hab : a ≠ b) : c0 ^ a * c1 ^ b ≠ 1 := by
  intro h
  apply hc
  interval_cases a <;> interval_cases b <;>
    first
    | exact absurd rfl hab
    | linear_combination (c0 + 1) * h01 - (c0 + 1) * c0 * h
    | linear_combination (c0 * c1 + 1) * h01 - c0 ^ 2 * h
    | linear_combination (c0 + 1) * h
    | linear_combination ((c0 + 1) + (c0 + 1) * c0 * c1) * h01 - (c0 + 1) * c0 * h
    | linear_combination h
    | linear_combination (c0 + 1) * h - (c0 + 1) * c0 * h01

variable {b : Basis (Fin 8) k V}

/-- **Every map of inertia shape fixes the coordinate space.** -/
theorem fixed_of_mem_Wc {g : V →ₗ[k] V} {m1 : Bool} {c0 c1 : k}
    (hg : InertiaShape b g m1 c0 c1) {f : all4 → k} (hf : f ∈ Wc k) :
    ExteriorAlgebra.map g (coords b all4 f) = coords b all4 f := by
  rw [map_coordsA hg.2]
  refine congrArg _ (funext fun U ↦ ?_)
  rw [lam_shape]
  by_cases hb : bal U
  · have hb' : cnt (U : Finset (Fin 8)) 0 = cnt U 1 := hb
    cases m1
    · rw [actA_zero, pairSign_zero, hb', ← mul_pow, hg.1]
      simp [sgnB]
    · obtain ⟨h0, h1⟩ := cnt_flip U U.2
      rw [show ((actA (true, false) U : all4) : Finset (Fin 8)) = flipSet mT U from rfl, h0, h1,
        ← hb', ← mul_pow, hg.1, (mem_Wc.mp hf U).2]
      simp [eps, sgnB, mT]
  · have h1 := (mem_Wc.mp hf U).1 hb
    have h2 : f (actA (m1, false) U) = 0 := by
      cases m1
      · rw [actA_zero]
        exact h1
      · exact (mem_Wc.mp hf _).1 fun h ↦ hb ((bal_flip U.2).mp h)
    rw [h1, h2, mul_zero]

/-- **Invariance under a diagonal element with `c₀² ≠ 1` and an antidiagonal one forces the
coordinate space.** -/
theorem mem_Wc_of_fixed {g2 g3 : V →ₗ[k] V} {c0 c1 d0 d1 : k} (hc : c0 ^ 2 ≠ 1)
    (h2 : InertiaShape b g2 false c0 c1) (h3 : InertiaShape b g3 true d0 d1) {f : all4 → k}
    (hf2 : ExteriorAlgebra.map g2 (coords b all4 f) = coords b all4 f)
    (hf3 : ExteriorAlgebra.map g3 (coords b all4 f) = coords b all4 f) : f ∈ Wc k := by
  have hinj := coords_injective b (fun S hS ↦ card_of_mem_all4 hS)
  rw [map_coordsA h2.2] at hf2
  rw [map_coordsA h3.2] at hf3
  have e2 := congrFun (hinj hf2)
  have e3 := congrFun (hinj hf3)
  have hc01 : c0 * c1 = 1 := by simpa [sgnB] using h2.1
  have hzero (U : all4) (hb : ¬bal U) : f U = 0 := by
    have e := e2 U
    beta_reduce at e
    rw [actA_zero, lam_shape, pairSign_zero, Int.cast_one, one_mul] at e
    obtain ⟨ha, hb'⟩ := cnt_le U U.2
    have hne := pow_mul_pow_ne_one hc01 hc ha hb' hb
    have : (c0 ^ cnt U 0 * c1 ^ cnt U 1 - 1) * f U = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  intro U
  refine ⟨hzero U, ?_⟩
  by_cases hb : bal U
  · have hb' : cnt (U : Finset (Fin 8)) 0 = cnt U 1 := hb
    have e := e3 U
    beta_reduce at e
    obtain ⟨h0, h1⟩ := cnt_flip U U.2
    rw [lam_shape, show ((actA (true, false) U : all4) : Finset (Fin 8)) = flipSet mT U from rfl,
      h0, h1, ← hb', ← mul_pow, h3.1] at e
    rw [← e]
    simp [eps, sgnB, mT]
  · rw [hzero U hb, hzero _ fun h ↦ hb ((bal_flip U.2).mp h), mul_zero]

variable {G : Γ → V →ₗ[k] V} {I : Set Γ}

/-- **The invariants of an inertia-shaped action are the image of `Wc`.** -/
theorem fixed4_eq_map (hI : ∀ σ ∈ I, ∃ m1 c0 c1, InertiaShape b (G σ) m1 c0 c1)
    (h2 : ∃ σ ∈ I, ∃ c0 c1 : k, c0 ^ 2 ≠ 1 ∧ InertiaShape b (G σ) false c0 c1)
    (h3 : ∃ σ ∈ I, ∃ c0 c1 : k, InertiaShape b (G σ) true c0 c1) :
    fixed4 G I = (Wc k).map (coords b all4) := by
  ext x
  constructor
  · rintro ⟨hx4, hfix⟩
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp (pow4_le_range b hx4)
    obtain ⟨σ2, hσ2, c0, c1, hc, hs2⟩ := h2
    obtain ⟨σ3, hσ3, d0, d1, hs3⟩ := h3
    exact Submodule.mem_map.mpr
      ⟨f, mem_Wc_of_fixed hc hs2 hs3 (hfix σ2 hσ2) (hfix σ3 hσ3), rfl⟩
  · intro hx
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
    refine ⟨coords_mem b (fun S hS ↦ card_of_mem_all4 hS) f, fun σ hσ ↦ ?_⟩
    obtain ⟨m1, c0, c1, hs⟩ := hI σ hσ
    exact fixed_of_mem_Wc hs hf

/-- **`dim (⋀⁴ V)^I = 20`** for an inertia-shaped action. -/
theorem finrank_fixed4 (hI : ∀ σ ∈ I, ∃ m1 c0 c1, InertiaShape b (G σ) m1 c0 c1)
    (h2 : ∃ σ ∈ I, ∃ c0 c1 : k, c0 ^ 2 ≠ 1 ∧ InertiaShape b (G σ) false c0 c1)
    (h3 : ∃ σ ∈ I, ∃ c0 c1 : k, InertiaShape b (G σ) true c0 c1) :
    finrank k (fixed4 G I) = 20 := by
  rw [fixed4_eq_map hI h2 h3, ← finrank_Wc k]
  exact (Submodule.equivMapOfInjective _
    (coords_injective b (fun S hS ↦ card_of_mem_all4 hS)) _).finrank_eq.symm

end Abstract

/-! ### The hypotheses are consistent -/

/-- The model of inertia at `2` on `ℚ⁸`: `diag(2, 1/2)` and `s` on each copy of `V_i`. -/
noncomputable def modelG : Bool → (Fin 8 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ)
  | false => (Pi.basisFun ℚ (Fin 8)).constr ℚ fun j ↦
      (![2, 1 / 2, 1, 1] : Fin 4 → ℚ) (cl j) •
        Pi.basisFun ℚ (Fin 8) (FourfoldClasses.flip (false, false) j)
  | true => (Pi.basisFun ℚ (Fin 8)).constr ℚ fun j ↦
      (![1, -1, 1, 1] : Fin 4 → ℚ) (cl j) •
        Pi.basisFun ℚ (Fin 8) (FourfoldClasses.flip (true, false) j)

/-- **Witness**: the model satisfies the hypotheses of `finrank_fixed4`. -/
theorem model_shape : (∀ σ ∈ (Set.univ : Set Bool), ∃ m1 c0 c1,
      InertiaShape (Pi.basisFun ℚ (Fin 8)) (modelG σ) m1 c0 c1) ∧
    (∃ σ ∈ (Set.univ : Set Bool), ∃ c0 c1 : ℚ, c0 ^ 2 ≠ 1 ∧
      InertiaShape (Pi.basisFun ℚ (Fin 8)) (modelG σ) false c0 c1) ∧
    ∃ σ ∈ (Set.univ : Set Bool), ∃ c0 c1 : ℚ,
      InertiaShape (Pi.basisFun ℚ (Fin 8)) (modelG σ) true c0 c1 := by
  have hf : InertiaShape (Pi.basisFun ℚ (Fin 8)) (modelG false) false 2 (1 / 2) :=
    ⟨by norm_num [sgnB], fun j ↦ by rw [modelG, Basis.constr_basis]⟩
  have ht : InertiaShape (Pi.basisFun ℚ (Fin 8)) (modelG true) true 1 (-1) :=
    ⟨by norm_num [sgnB], fun j ↦ by rw [modelG, Basis.constr_basis]⟩
  refine ⟨fun σ _ ↦ ?_, ⟨false, trivial, 2, 1 / 2, by norm_num, hf⟩, ⟨true, trivial, 1, -1, ht⟩⟩
  cases σ
  · exact ⟨false, 2, 1 / 2, hf⟩
  · exact ⟨true, 1, -1, ht⟩

theorem finrank_model : finrank ℚ (fixed4 modelG Set.univ) = 20 :=
  finrank_fixed4 model_shape.1 model_shape.2.1 model_shape.2.2

/-! ### Planes and blocks -/

section Blocks

variable {k : Type*} [Field k]

/-- A diagonal map of a plane with `c₀ c₁ = 1` and `c₀² = 1` is `±1`. -/
theorem sq_ne_one_of_diag {W : Type*} [AddCommGroup W] [Module k W] {e : Basis (Fin 2) k W}
    {g : W →ₗ[k] W} {c : Fin 2 → k} (hg : ∀ t, g (e t) = c t • e (sw false t))
    (h01 : c 0 * c 1 = 1) (h1 : g ≠ 1) (hm1 : g ≠ -1) : c 0 ^ 2 ≠ 1 := by
  intro hc
  have hc1 : c 1 = c 0 := by linear_combination -(c 1) * hc + c 0 * h01
  have : (c 0 - 1) * (c 0 + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp this with h | h
  · have h0 : c 0 = 1 := sub_eq_zero.mp h
    apply h1
    refine e.ext fun t ↦ ?_
    fin_cases t <;> simp [hg, sw, hc1, h0]
  · have h0 : c 0 = -1 := eq_neg_of_add_eq_zero_left h
    apply hm1
    refine e.ext fun t ↦ ?_
    fin_cases t <;> simp [hg, sw, hc1, h0]

/-- The exchange of the two blocks of `Fin 8`. -/
def swap4 (j : Fin 8) : Fin 8 := ⟨(j.val + 4) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The exchange of the two blocks, as an involution. -/
def swapE : Fin 8 ≃ Fin 8 where
  toFun := swap4
  invFun := swap4
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

theorem flip_swap4 : ∀ (m2 : Bool) (j : Fin 8),
    FourfoldClasses.flip (false, m2) (swap4 j) = swap4 (FourfoldClasses.flip (m2, false) j) := by
  decide

omit [Field k] in
theorem cl_swap4 (a b c d : k) (j : Fin 8) :
    ![a, b, c, d] (cl (swap4 j)) = ![c, d, a, b] (cl j) := by
  fin_cases j <;> rfl

end Blocks

/-! ### The genuine action at `2` and at `3` -/

section Genuine

open FourfoldGalois

local notation "Qbar" => AlgebraicClosure ℚ

variable {ℓ : ℕ} [Fact ℓ.Prime] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12} {k : Type*} [Field k]
  [Algebra ℤ_[ℓ] k] [CharZero k] {li lr : k} {ei : Basis (Fin 2) k (Vi ℓ k)}
  {er : Basis (Fin 2) k (Vr ℓ k)}

/-- **An element of inertia at `2` has inertia shape** in the eigenbasis. -/
theorem shape_two (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    {σ : Qbar ≃ₐ[ℚ] Qbar} (hχ : chiK ℓ k σ = 1) (hR : rhoR ℓ k σ = 1) :
    ∃ ci : Fin 2 → k, (∀ t, rhoI ℓ k σ (ei t) = ci t • ei (sw (move (expo hξ σ)).1 t)) ∧
      InertiaShape (basis8 ei er) (galV ℓ k σ) (move (expo hξ σ)).1 (ci 0) (ci 1) := by
  obtain ⟨ci, hci, hci'⟩ := pair_mono hei (ne_neg_of_sq hli) _ (rhoI_mul_cmI ℓ hξ k σ li)
  have hr (t : Fin 2) : rhoR ℓ k σ (er t) = (fun _ ↦ (1 : k)) t • er (sw false t) := by
    rw [hR]
    simp [sw]
  refine ⟨ci, hci, ?_, fun j ↦ ?_⟩
  · rw [hci', det_rhoI, hχ, mul_one]
  · rw [galV]
    exact map4_basis8 hci hr j

/-- **At `2`: `dim (⋀⁴ V_ℓ(A))^I = 20`** for any set `I` of Galois elements with `χ_ℓ = 1`,
`ρ_ρ = 1`, an element moving `i`, and an element fixing `i` with `ρ_i ≠ ±1`: the properties of
an inertia group at `2`. -/
theorem finrank_inertia_two (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (er : Basis (Fin 2) k (Vr ℓ k)) (I : Set (Qbar ≃ₐ[ℚ] Qbar))
    (hχ : ∀ σ ∈ I, chiK ℓ k σ = 1) (hR : ∀ σ ∈ I, rhoR ℓ k σ = 1)
    (hmove : ∃ σ ∈ I, σ (ξ ^ 3) ≠ ξ ^ 3)
    (hdiag : ∃ σ ∈ I, σ (ξ ^ 3) = ξ ^ 3 ∧ rhoI ℓ k σ ≠ 1 ∧ rhoI ℓ k σ ≠ -1) :
    finrank k (fixed4 (galV ℓ k) I) = 20 := by
  refine finrank_fixed4 (b := basis8 ei er) (fun σ hσ ↦ ?_) ?_ ?_
  · obtain ⟨ci, -, h⟩ := shape_two (er := er) hli hei (hχ σ hσ) (hR σ hσ)
    exact ⟨_, _, _, h⟩
  · obtain ⟨σ, hσ, hfix, h1, hm1⟩ := hdiag
    have hm := (fixes_iota_iff hξ σ).mp hfix
    obtain ⟨ci, hci, h⟩ := shape_two (er := er) hli hei (hχ σ hσ) (hR σ hσ)
    rw [hm] at hci h
    have h01 : ci 0 * ci 1 = 1 := by simpa [sgnB] using h.1
    exact ⟨σ, hσ, ci 0, ci 1, sq_ne_one_of_diag hci h01 h1 hm1, h⟩
  · obtain ⟨σ, hσ, hmv⟩ := hmove
    have hm : (move (expo hξ σ)).1 = true := by
      simpa using (fixes_iota_iff hξ σ).not.mp hmv
    obtain ⟨ci, -, h⟩ := shape_two (er := er) hli hei (hχ σ hσ) (hR σ hσ)
    rw [hm] at h
    exact ⟨σ, hσ, ci 0, ci 1, h⟩

/-- **An element of inertia at `3` has inertia shape** in the eigenbasis with the blocks
exchanged. -/
theorem shape_three (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er)
    {σ : Qbar ≃ₐ[ℚ] Qbar} (hχ : chiK ℓ k σ = 1) (hI : rhoI ℓ k σ = 1) :
    ∃ cr : Fin 2 → k, (∀ t, rhoR ℓ k σ (er t) = cr t • er (sw (move (expo hξ σ)).2 t)) ∧
      InertiaShape ((basis8 ei er).reindex swapE) (galV ℓ k σ) (move (expo hξ σ)).2
        (cr 0) (cr 1) := by
  obtain ⟨cr, hcr, hcr'⟩ :=
    pair_mono her (other_root_ne hlr).symm _ (rhoR_mul_cmR ℓ hξ k σ lr)
  have hi (t : Fin 2) : rhoI ℓ k σ (ei t) = (fun _ ↦ (1 : k)) t • ei (sw false t) := by
    rw [hI]
    simp [sw]
  refine ⟨cr, hcr, ?_, fun j ↦ ?_⟩
  · rw [hcr', det_rhoR, hχ, mul_one]
  · rw [Basis.reindex_apply, Basis.reindex_apply]
    change galV ℓ k σ (basis8 ei er (swap4 j)) = _ • basis8 ei er (swap4 _)
    rw [galV, map4_basis8 hi hcr, flip_swap4, cl_swap4]

/-- **At `3`: `dim (⋀⁴ V_ℓ(A))^I = 20`** for any set `I` of Galois elements with `χ_ℓ = 1`,
`ρ_i = 1`, an element moving `ρ`, and an element fixing `ρ` with `ρ_ρ ≠ ±1`: the properties of
an inertia group at `3`. -/
theorem finrank_inertia_three (hlr : lr ^ 2 + lr + 1 = 0)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (ei : Basis (Fin 2) k (Vi ℓ k))
    (I : Set (Qbar ≃ₐ[ℚ] Qbar)) (hχ : ∀ σ ∈ I, chiK ℓ k σ = 1)
    (hI : ∀ σ ∈ I, rhoI ℓ k σ = 1) (hmove : ∃ σ ∈ I, σ (ξ ^ 4) ≠ ξ ^ 4)
    (hdiag : ∃ σ ∈ I, σ (ξ ^ 4) = ξ ^ 4 ∧ rhoR ℓ k σ ≠ 1 ∧ rhoR ℓ k σ ≠ -1) :
    finrank k (fixed4 (galV ℓ k) I) = 20 := by
  refine finrank_fixed4 (b := (basis8 ei er).reindex swapE) (fun σ hσ ↦ ?_) ?_ ?_
  · obtain ⟨cr, -, h⟩ := shape_three (ei := ei) hlr her (hχ σ hσ) (hI σ hσ)
    exact ⟨_, _, _, h⟩
  · obtain ⟨σ, hσ, hfix, h1, hm1⟩ := hdiag
    have hm := (fixes_zeta_iff hξ σ).mp hfix
    obtain ⟨cr, hcr, h⟩ := shape_three (ei := ei) hlr her (hχ σ hσ) (hI σ hσ)
    rw [hm] at hcr h
    have h01 : cr 0 * cr 1 = 1 := by simpa [sgnB] using h.1
    exact ⟨σ, hσ, cr 0, cr 1, sq_ne_one_of_diag hcr h01 h1 hm1, h⟩
  · obtain ⟨σ, hσ, hmv⟩ := hmove
    have hm : (move (expo hξ σ)).2 = true := by
      simpa using (fixes_zeta_iff hξ σ).not.mp hmv
    obtain ⟨cr, -, h⟩ := shape_three (ei := ei) hlr her (hχ σ hσ) (hI σ hσ)
    rw [hm] at h
    exact ⟨σ, hσ, cr 0, cr 1, h⟩

end Genuine

/-! ### The Euler factor of 1.169 at `2` and `3` -/

/-- **1.169's Euler factor at `p = 2, 3`**: `ζ(s − 2)¹¹ L(χ, s − 2)³ (1 − p⁴X²)³` (with `χ = χ₋₃`
at `2`, `χ₋₄` at `3`, and `(1 − p⁴X²)³` from `f₂₇`, `f₁₆` and `L_K(β²)`, `L_K(α²)`) is
`(1 − p²X)¹⁴ (1 + p²X)⁶`, of degree `20`. -/
theorem euler_factor_two_three {R : Type*} [CommRing R] (p X : R) :
    (1 - p ^ 2 * X) ^ 11 * (1 + p ^ 2 * X) ^ 3 * (1 - p ^ 4 * X ^ 2) ^ 3 =
      (1 - p ^ 2 * X) ^ 14 * (1 + p ^ 2 * X) ^ 6 := by
  ring

end TauTrack.HodgeRho.InertiaInvariants
