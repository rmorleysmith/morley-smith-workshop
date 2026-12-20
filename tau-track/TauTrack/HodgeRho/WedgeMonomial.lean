module

public import TauTrack.HodgeRho.FourfoldClasses
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Monomials in `⋀ V` and block-monomial maps: the bridge from the sign model to `⋀⁴`

`V` is a module with a basis `b : Fin 8 → V`, read as the CM eigenlines
`(v, v̄, v, v̄, w, w̄, w, w̄)` of `H¹(E_i² × E_ρ²)` (FourfoldClasses' indexing, `ev c = 2c`,
`od c = 2c + 1`). This file works in Mathlib's `ExteriorAlgebra k V` and its graded pieces
`⋀[k]^n V`.

## Monomials

* `mono b S`: the product of the `ι(b_j)`, `j ∈ S`, grouped by copies; `mono_eq_prod_sort`: it is
  the ordered product, and `mono_eq_basis`: **it is Mathlib's basis vector of `⋀ⁿ V`** indexed
  by `S` (`Basis.exteriorPower`); `linearIndependent_mono`.
* `map_mono`: if `G b_j = c_j b_{m j}` (a block-monomial map, `m` swapping `v ↔ v̄` on moved
  copies), then `⋀G e_S = ±(∏_{j ∈ S} c_j) e_{mS}`, the sign `pairSign` from
  `v ∧ v̄ ↦ v̄ ∧ v`.
* `map_mono_tate`: **if `c(v) c(v̄) = ±χ` on each block** (`−` on a moved block), then on a Tate
  monomial with `w` pairs, `⋀G e_S = χ^w (−1)^{signExp m S} e_{mS}`: the sign of the model times
  `χ^w` (`IsTateW`, checked for `tate4` and `tate2` by `decide +kernel`).

## Coordinates and invariants

* `coords b 𝒯`: `f ↦ Σ_T f(T) e_T`, injective (`coords_injective`), with values in `⋀ⁿ V`.
* `map_coords`: **`⋀G ∘ coords = χ^w · coords ∘ (model action)`**.
* `signRepK`: the signed permutation representation with coefficients in any field `k`;
  `finrank_inv4K`: `18, 14, 14, 12, 11`; `finrank_inv2K`: `8, 7, 7, 6, 6` (characteristic `0`).
* `BlockAction`, `twistFixed`, `range_inf_twistFixed`: **for any group `Γ` acting
  block-monomially through `a : Γ → (ℤ/12)ˣ` with `a(Γ_F) = H`, the classes of the Tate span fixed
  by `Γ_F` after the twist `χ^w` are the image of the `H`-invariants of the model**, and
  `finrank_range_inf_twistFixed` gives their rank.

## Divisors

`coords_D4`, `coords_D3`: FourfoldClasses' `D₄`, `D₃` are `e₀₃ + e₁₂` and `e₄₇ + e₅₆`;
`mono_mul_mono`, `D4_mul_D3`: their product is the sum of four Tate monomials of `H⁴`;
`signRepK_D4`, `signRepK_D3`: they are the `χ₋₄`- and `χ₋₃`-lines of the model.

Classical sources: Weil, *Variétés kählériennes* (1958), for `Hᵏ = Λᵏ H¹`; Bourbaki, *Algèbre* III
§7, for the exterior algebra and its monomial bases.
-/

@[expose] public section

open Module Representation

namespace TauTrack.HodgeRho.WedgeMonomial

open TauTrack.HodgeRho.FourfoldClasses

/-! ### The eigenlines in pairs -/

/-- `v` of copy `c`: the basis vector `2c`. -/
def ev (c : Fin 4) : Fin 8 := ⟨2 * c.val, by omega⟩

/-- `v̄` of copy `c`: the basis vector `2c + 1`. -/
def od (c : Fin 4) : Fin 8 := ⟨2 * c.val + 1, by omega⟩

/-- Whether `m` moves copy `c`: copies `0, 1` are `E_i`, copies `2, 3` are `E_ρ`. -/
def movedC (m : Move) (c : Fin 4) : Bool := moved m (ev c)

theorem flip_ev : ∀ (m : Move) (c : Fin 4),
    flip m (ev c) = if movedC m c then od c else ev c := by
  decide +kernel

theorem flip_od : ∀ (m : Move) (c : Fin 4),
    flip m (od c) = if movedC m c then ev c else od c := by
  decide +kernel

theorem Move.add_self (m : Move) : m.add m = (false, false) := by
  obtain ⟨a, b⟩ := m
  cases a <;> cases b <;> rfl

theorem flip_involutive (m : Move) : Function.Involutive (flip m) := fun j ↦ by
  rw [FourfoldClasses.flip_flip, Move.add_self, flip_zero]

theorem mem_flipSet {m : Move} {S : Finset (Fin 8)} {j : Fin 8} :
    j ∈ flipSet m S ↔ flip m j ∈ S := by
  rw [flipSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rwa [flip_involutive m i]
  · intro h
    exact ⟨flip m j, h, flip_involutive m j⟩

/-! ### Monomials in the exterior algebra -/

section Monomial

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (b : Basis (Fin 8) k V)

/-- `ι(b_j)` if `j ∈ S`, else `1`. -/
noncomputable def wf (S : Finset (Fin 8)) (j : Fin 8) : ExteriorAlgebra k V :=
  if j ∈ S then ExteriorAlgebra.ι k (b j) else 1

/-- The factor of copy `c`: `ι(v_c)ι(v̄_c)`, `ι(v_c)`, `ι(v̄_c)` or `1`. -/
noncomputable def pf (S : Finset (Fin 8)) (c : Fin 4) : ExteriorAlgebra k V :=
  wf b S (ev c) * wf b S (od c)

/-- **The monomial `e_S`**: the exterior product of the `b_j`, `j ∈ S`, in increasing order,
grouped by copies. -/
noncomputable def mono (S : Finset (Fin 8)) : ExteriorAlgebra k V :=
  pf b S 0 * pf b S 1 * pf b S 2 * pf b S 3

theorem prod_map_ite_eq_filter {α M : Type*} [Monoid M] (p : α → Prop) [DecidablePred p]
    (f : α → M) (l : List α) :
    (l.map fun a ↦ if p a then f a else 1).prod = ((l.filter fun a ↦ decide (p a)).map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem filter_finRange_eq_sort (S : Finset (Fin 8)) :
    (List.finRange 8).filter (fun j ↦ decide (j ∈ S)) = S.sort := by
  refine List.SortedLT.eq_of_mem_iff ?_ (Finset.sortedLT_sort S) fun a ↦ ?_
  · exact ((List.sortedLT_finRange 8).pairwise.filter _).sortedLT
  · simp [Finset.mem_sort]

/-- `e_S` is the ordered exterior product over `S`. -/
theorem mono_eq_prod_sort (S : Finset (Fin 8)) :
    mono b S = (S.sort.map fun j ↦ ExteriorAlgebra.ι k (b j)).prod := by
  rw [← filter_finRange_eq_sort, ← prod_map_ite_eq_filter]
  have e : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [e, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mono, pf]
  simp only [mul_assoc]
  rfl

/-- **`e_S` is Mathlib's basis vector of `⋀ⁿ`** indexed by `S`. -/
theorem mono_eq_basis {n : ℕ} (S : Finset (Fin 8)) (hS : S.card = n) :
    mono b S = ((b.exteriorPower n ⟨S, Set.powersetCard.mem_iff.mpr hS⟩ : ⋀[k]^n V) :
      ExteriorAlgebra k V) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe, mono_eq_prod_sort]
  simp only [ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    ExteriorAlgebra.ιMulti_apply, Function.comp_apply]
  congr 1
  refine List.ext_getElem (by simp [hS]) fun i h₁ h₂ ↦ ?_
  rw [List.getElem_map, List.getElem_ofFn]
  rfl

theorem mono_mem {n : ℕ} (S : Finset (Fin 8)) (hS : S.card = n) : mono b S ∈ ⋀[k]^n V := by
  rw [mono_eq_basis b S hS]
  exact Submodule.coe_mem _

/-- **Distinct monomials of the same degree are linearly independent.** -/
theorem linearIndependent_mono {ι' : Type*} {n : ℕ} {T : ι' → Finset (Fin 8)}
    (hT : ∀ i, (T i).card = n) (hinj : Function.Injective T) :
    LinearIndependent k (fun i ↦ mono b (T i)) := by
  have h := ((b.exteriorPower n).linearIndependent.comp
    (fun i ↦ (⟨T i, Set.powersetCard.mem_iff.mpr (hT i)⟩ : Set.powersetCard (Fin 8) n))
    (fun i j e ↦ hinj (congrArg Subtype.val e))).map' (⋀[k]^n V).subtype
    (Submodule.ker_subtype _)
  convert h using 1
  funext i
  exact mono_eq_basis b (T i) (hT i)

theorem ι_mul_swap (x y : V) :
    ExteriorAlgebra.ι k y * ExteriorAlgebra.ι k x =
      -(ExteriorAlgebra.ι k x * ExteriorAlgebra.ι k y) :=
  (neg_eq_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap x y)).symm

variable {b}

/-- **A block-monomial map on one copy**: if `G b_j = c_j b_{m j}`, then `G` sends the factor
of copy `q` to a multiple of the factor of `mS`, with a sign `−1` when `m` swaps `v ∧ v̄`. -/
theorem map_pf {G : V →ₗ[k] V} {m : Move} {c : Fin 8 → k}
    (hG : ∀ j, G (b j) = c j • b (flip m j)) (S : Finset (Fin 8)) (q : Fin 4) :
    ExteriorAlgebra.map G (pf b S q) =
      ((if movedC m q = true ∧ ev q ∈ S ∧ od q ∈ S then -1 else 1) *
        ((if ev q ∈ S then c (ev q) else 1) * (if od q ∈ S then c (od q) else 1))) •
        pf b (flipSet m S) q := by
  have h1 : ev q ∈ flipSet m S ↔ (if movedC m q then od q else ev q) ∈ S := by
    rw [mem_flipSet, flip_ev]
  have h2 : od q ∈ flipSet m S ↔ (if movedC m q then ev q else od q) ∈ S := by
    rw [mem_flipSet, flip_od]
  have hev := hG (ev q)
  have hod := hG (od q)
  rw [flip_ev] at hev
  rw [flip_od] at hod
  simp only [pf, wf, map_mul]
  cases hm : movedC m q
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, false_and] at h1 h2 hev hod ⊢
    by_cases ha : ev q ∈ S <;> by_cases hb : od q ∈ S
    · simp only [ha, hb, h1, h2, ↓reduceIte, ExteriorAlgebra.map_apply_ι, hev, hod, map_smul,
        smul_mul_smul_comm, one_mul]
    · simp [ha, hb, h1, h2, ExteriorAlgebra.map_apply_ι, hev]
    · simp [ha, hb, h1, h2, ExteriorAlgebra.map_apply_ι, hod]
    · simp [ha, hb, h1, h2]
  · simp only [hm, ↓reduceIte, true_and] at h1 h2 hev hod ⊢
    by_cases ha : ev q ∈ S <;> by_cases hb : od q ∈ S
    · simp only [ha, hb, h1, h2, and_self, ↓reduceIte, ExteriorAlgebra.map_apply_ι, hev, hod,
        map_smul, smul_mul_smul_comm, ι_mul_swap (b (ev q)) (b (od q)), smul_neg, neg_smul,
        neg_mul, one_mul]
    · simp [ha, hb, h1, h2, ExteriorAlgebra.map_apply_ι, hev]
    · simp [ha, hb, h1, h2, ExteriorAlgebra.map_apply_ι, hod]
    · simp [ha, hb, h1, h2]

/-- The sign of the moved pairs `v ∧ v̄ ↦ v̄ ∧ v`. -/
def pairSign (m : Move) (S : Finset (Fin 8)) : ℤ :=
  ∏ q : Fin 4, if movedC m q = true ∧ ev q ∈ S ∧ od q ∈ S then -1 else 1

theorem prod_fin8_pairs {M : Type*} [CommMonoid M] (F : Fin 8 → M) :
    ∏ j, F j = ∏ q : Fin 4, F (ev q) * F (od q) := by
  rw [Fin.prod_univ_eight, Fin.prod_univ_four]
  simp only [mul_assoc]
  rfl

/-- **`⋀G` on a monomial**: `G e_S = ±(∏_{j ∈ S} c_j) e_{mS}`. -/
theorem map_mono {G : V →ₗ[k] V} {m : Move} {c : Fin 8 → k}
    (hG : ∀ j, G (b j) = c j • b (flip m j)) (S : Finset (Fin 8)) :
    ExteriorAlgebra.map G (mono b S) =
      ((pairSign m S : k) * ∏ j ∈ S, c j) • mono b (flipSet m S) := by
  rw [mono, map_mul, map_mul, map_mul, map_pf hG, map_pf hG, map_pf hG, map_pf hG,
    smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, mono]
  congr 1
  rw [← Fintype.prod_ite_mem S c, prod_fin8_pairs, pairSign, Int.cast_prod,
    ← Finset.prod_mul_distrib, Fin.prod_univ_four]
  simp only [Int.cast_ite, Int.cast_neg, Int.cast_one]

end Monomial

/-! ### Classes of basis vectors and the Tate scalar -/

/-- The class of a basis vector: `0 = v` of `E_i`, `1 = v̄` of `E_i`, `2 = v` of `E_ρ`,
`3 = v̄` of `E_ρ`. -/
def cl (j : Fin 8) : Fin 4 := ⟨2 * (j.val / 4) + j.val % 2, by omega⟩

/-- The number of basis vectors of `S` in the class `t`. -/
def cnt (S : Finset (Fin 8)) (t : Fin 4) : ℕ := (S.filter fun j ↦ cl j = t).card

theorem prod_cl {M : Type*} [CommMonoid M] (S : Finset (Fin 8)) (c : Fin 4 → M) :
    ∏ j ∈ S, c (cl j) = c 0 ^ cnt S 0 * c 1 ^ cnt S 1 * c 2 ^ cnt S 2 * c 3 ^ cnt S 3 := by
  rw [← Finset.prod_fiberwise' S cl c, Fin.prod_univ_four]
  simp only [Finset.prod_const, cnt]

/-- `−1` on a moved block, `1` otherwise. -/
def sgnB (x : Bool) : ℤ := if x then -1 else 1

/-- **Tate data of weight `w`**: every monomial has `w` pairs `(v, v̄)` spread over the blocks,
and the sign of a block-monomial map on it is the sign `(−1)^signExp` of the model. -/
def IsTateW (𝒯 : Finset (Finset (Fin 8))) (w : ℕ) : Prop :=
  (∀ S ∈ 𝒯, cnt S 1 = cnt S 0 ∧ cnt S 3 = cnt S 2 ∧ cnt S 0 + cnt S 2 = w) ∧
    ∀ m : Move, ∀ S ∈ 𝒯,
      pairSign m S * sgnB m.1 ^ cnt S 0 * sgnB m.2 ^ cnt S 2 = (-1) ^ signExp m S

theorem isTateW_tate4 : IsTateW tate4 2 := ⟨by decide +kernel, by decide +kernel⟩

theorem isTateW_tate2 : IsTateW tate2 1 := ⟨by decide +kernel, by decide +kernel⟩

theorem card_of_mem_tate4 {S : Finset (Fin 8)} (h : S ∈ tate4) : S.card = 4 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2

theorem card_of_mem_tate2 {S : Finset (Fin 8)} (h : S ∈ tate2) : S.card = 2 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2

section Scalar

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {b : Basis (Fin 8) k V}

/-- **A block-monomial map on a Tate monomial**: if `G b_j = c(cl j) b_{m j}` with
`c(v)c(v̄) = ±χ` on each block (`−` on a moved block), then `⋀G e_S = χ^w (−1)^{signExp} e_{mS}`
for a Tate monomial `S` with `w` pairs: the model's sign times the `w`-th power of `χ`. -/
theorem map_mono_tate {G : V →ₗ[k] V} {m : Move} {c : Fin 4 → k} {χ : k}
    (hG : ∀ j, G (b j) = c (cl j) • b (flip m j)) (h0 : c 0 * c 1 = (sgnB m.1 : k) * χ)
    (h2 : c 2 * c 3 = (sgnB m.2 : k) * χ) {S : Finset (Fin 8)} {w : ℕ}
    (hc : cnt S 1 = cnt S 0 ∧ cnt S 3 = cnt S 2 ∧ cnt S 0 + cnt S 2 = w)
    (hs : pairSign m S * sgnB m.1 ^ cnt S 0 * sgnB m.2 ^ cnt S 2 = (-1) ^ signExp m S) :
    ExteriorAlgebra.map G (mono b S) =
      (χ ^ w * (-1) ^ signExp m S) • mono b (flipSet m S) := by
  rw [map_mono (c := fun j ↦ c (cl j)) hG, prod_cl, hc.1, hc.2.1, ← hc.2.2]
  congr 1
  have hs' : (pairSign m S : k) * (sgnB m.1 : k) ^ cnt S 0 * (sgnB m.2 : k) ^ cnt S 2 =
      (-1) ^ signExp m S := by
    have := congrArg (Int.cast : ℤ → k) hs
    push_cast at this
    exact this
  calc (pairSign m S : k) * (c 0 ^ cnt S 0 * c 1 ^ cnt S 0 * c 2 ^ cnt S 2 * c 3 ^ cnt S 2)
      = (pairSign m S : k) * ((c 0 * c 1) ^ cnt S 0 * (c 2 * c 3) ^ cnt S 2) := by ring
    _ = ((pairSign m S : k) * (sgnB m.1 : k) ^ cnt S 0 * (sgnB m.2 : k) ^ cnt S 2) *
          χ ^ (cnt S 0 + cnt S 2) := by rw [h0, h2]; ring
    _ = _ := by rw [hs']; ring

end Scalar

/-! ### Coordinates on the Tate classes -/

section Coords

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (b : Basis (Fin 8) k V)
  {𝒯 : Finset (Finset (Fin 8))}

variable (𝒯) in
/-- **The coordinates of the span of the Tate monomials**: `f ↦ Σ_T f(T) e_T`. -/
noncomputable def coords : (𝒯 → k) →ₗ[k] ExteriorAlgebra k V :=
  Fintype.linearCombination k (fun T : 𝒯 ↦ mono b T)

theorem coords_apply (f : 𝒯 → k) : coords b 𝒯 f = ∑ T, f T • mono b T := rfl

theorem coords_injective {n : ℕ} (hn : ∀ S ∈ 𝒯, S.card = n) :
    Function.Injective (coords b 𝒯) :=
  linearIndependent_iff_injective_fintypeLinearCombination.mp
    (linearIndependent_mono b (T := fun T : 𝒯 ↦ (T : Finset (Fin 8))) (fun T ↦ hn T T.2)
      Subtype.val_injective)

theorem coords_mem {n : ℕ} (hn : ∀ S ∈ 𝒯, S.card = n) (f : 𝒯 → k) :
    coords b 𝒯 f ∈ ⋀[k]^n V := by
  rw [coords_apply]
  exact Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ (mono_mem b T (hn T T.2))

variable {b}

theorem coef_flipSet (m : Move) (S : Finset (Fin 8)) :
    coef m (flipSet m S) = (-1) ^ signExp m S := by
  rw [coef, flipSet_flipSet, Move.add_self, flipSet_zero]

/-- **The genuine action in coordinates**: a block-monomial map `G` with scalars `±χ` acts on the
Tate span as `χ^w` times the model's signed permutation `f ↦ (T ↦ coef m T · f(mT))`. -/
theorem map_coords {G : V →ₗ[k] V} {m : Move} {c : Fin 4 → k} {χ : k}
    (hG : ∀ j, G (b j) = c (cl j) • b (flip m j)) (h0 : c 0 * c 1 = (sgnB m.1 : k) * χ)
    (h2 : c 2 * c 3 = (sgnB m.2 : k) * χ) (h : Stable 𝒯) {w : ℕ} (hw : IsTateW 𝒯 w)
    (f : 𝒯 → k) :
    ExteriorAlgebra.map G (coords b 𝒯 f) =
      χ ^ w • coords b 𝒯 (fun U ↦ (coef m U : k) * f (act h m U)) := by
  have hi := act_involutive h m
  rw [coords_apply, coords_apply, map_sum, Finset.smul_sum, ← Equiv.sum_comp hi.toPerm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [Function.Involutive.coe_toPerm, map_smul]
  rw [map_mono_tate hG h0 h2 (hw.1 _ (act h m T).2) (hw.2 m _ (act h m T).2)]
  have e : flipSet m (act h m T : Finset (Fin 8)) = T := congrArg Subtype.val (hi T)
  rw [e, coef, show (act h m T : Finset (Fin 8)) = flipSet m T from rfl, smul_smul, smul_smul]
  push_cast
  congr 1
  ring

end Coords

/-! ### The model over a field of characteristic zero -/

section ModelK

variable (k : Type*) [Field k] {𝒯 : Finset (Finset (Fin 8))}

/-- **The signed permutation representation over `k`**: `signRep` with coefficients in `k`,
`(σ f)(T) = coef σ T · f(σT)`. -/
noncomputable def signRepK (h : Stable 𝒯) : Representation k (ZMod 12)ˣ (𝒯 → k) where
  toFun a :=
    { toFun := fun f T ↦ (coef (move a) T : k) * f (act h (move a) T)
      map_add' := fun f g ↦ funext fun T ↦ mul_add _ _ _
      map_smul' := fun r f ↦ funext fun T ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext T
    simp [move_one, h.coef_zero T.1 T.2, act_zero]
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    funext T
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_eq_comp, LinearMap.comp_apply,
      move_mul]
    rw [h.cocycle _ _ T.1 T.2, ← act_act h]
    simp only [act]
    push_cast
    ring

theorem signRepK_apply (h : Stable 𝒯) (a : (ZMod 12)ˣ) (f : 𝒯 → k) (T : 𝒯) :
    signRepK k h a f T = (coef (move a) T : k) * f (act h (move a) T) := rfl

theorem trace_signRepK (h : Stable 𝒯) (a : (ZMod 12)ˣ) :
    LinearMap.trace k (𝒯 → k) (signRepK k h a) = (traceZ 𝒯 (move a) : k) := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k 𝒯), Matrix.trace, traceZ,
    ← Finset.sum_coe_sort 𝒯]
  push_cast
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    signRepK_apply, Pi.single_apply]
  by_cases hT : flipSet (move a) T = T
  · have e : act h (move a) T = T := Subtype.ext hT
    simp [e, hT]
  · have e : act h (move a) T ≠ T := fun e ↦ hT (congrArg Subtype.val e)
    simp [e, hT]

theorem finrank_invariantsK [CharZero k] (h : Stable 𝒯) (H : Subgroup (ZMod 12)ˣ)
    [DecidablePred (· ∈ H)] :
    (finrank k (invariants ((signRepK k h).comp H.subtype)) : k) =
      (Fintype.card H : k)⁻¹ *
        ((∑ a ∈ Finset.univ.filter (· ∈ H), traceZ 𝒯 (move a) : ℤ) : k) := by
  have : Invertible (Fintype.card H : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← (Representation.isProj_averageMap ((signRepK k h).comp H.subtype)).trace]
  simp [GroupAlgebra.average]
  rw [Representation.norm, map_sum]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, trace_signRepK]
  exact (Finset.sum_subtype _ (fun x ↦ by simp) (fun a ↦ (traceZ 𝒯 (move a) : k))).symm

theorem finrankK_of [CharZero k] (h : Stable 𝒯) (H : Subgroup (ZMod 12)ˣ)
    [DecidablePred (· ∈ H)] {c r : ℕ} (hc : Fintype.card H = c)
    (hs : ∑ a ∈ Finset.univ.filter (· ∈ H), traceZ 𝒯 (move a) = ((c * r : ℕ) : ℤ)) :
    finrank k (invariants ((signRepK k h).comp H.subtype)) = r := by
  have e := finrank_invariantsK k h H
  have hc0 : (c : k) ≠ 0 := by
    rw [← hc]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hc, hs] at e
  push_cast at e
  rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at e
  exact_mod_cast e

/-- The classes of `H⁴` fixed by `H`, over `k`. -/
noncomputable abbrev inv4K (H : Subgroup (ZMod 12)ˣ) : Submodule k (tate4 → k) :=
  invariants ((signRepK k stable4).comp H.subtype)

/-- The classes of `H²` fixed by `H`, over `k`. -/
noncomputable abbrev inv2K (H : Subgroup (ZMod 12)ˣ) : Submodule k (tate2 → k) :=
  invariants ((signRepK k stable2).comp H.subtype)

variable [CharZero k]

/-- **The model ranks over any field of characteristic `0`**: `18, 14, 14, 12, 11`. -/
theorem finrank_inv4K : finrank k (inv4K k galK) = 18 ∧ finrank k (inv4K k galI) = 14 ∧
    finrank k (inv4K k galR) = 14 ∧ finrank k (inv4K k galS) = 12 ∧
    finrank k (inv4K k galQ) = 11 :=
  ⟨finrankK_of k stable4 galK card_galK (by decide +kernel),
    finrankK_of k stable4 galI card_galI (by decide +kernel),
    finrankK_of k stable4 galR card_galR (by decide +kernel),
    finrankK_of k stable4 galS card_galS (by decide +kernel),
    finrankK_of k stable4 galQ card_galQ (by decide +kernel)⟩

/-- **The model ranks of `H²` over `k`**: `8, 7, 7, 6, 6`. -/
theorem finrank_inv2K : finrank k (inv2K k galK) = 8 ∧ finrank k (inv2K k galI) = 7 ∧
    finrank k (inv2K k galR) = 7 ∧ finrank k (inv2K k galS) = 6 ∧
    finrank k (inv2K k galQ) = 6 :=
  ⟨finrankK_of k stable2 galK card_galK (by decide +kernel),
    finrankK_of k stable2 galI card_galI (by decide +kernel),
    finrankK_of k stable2 galR card_galR (by decide +kernel),
    finrankK_of k stable2 galS card_galS (by decide +kernel),
    finrankK_of k stable2 galQ card_galQ (by decide +kernel)⟩

end ModelK

/-! ### Genuine invariants from a block-monomial action -/

section Abstract

variable {k V Γ : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **The classes fixed by `Γ_F` after the Tate twist**: `⋀G_σ x = χ(σ)^w x` for `σ ∈ Γ_F`. -/
def twistFixed (G : Γ → V →ₗ[k] V) (χ : Γ → k) (w : ℕ) (ΓF : Set Γ) :
    Submodule k (ExteriorAlgebra k V) where
  carrier := {x | ∀ σ ∈ ΓF, ExteriorAlgebra.map (G σ) x = χ σ ^ w • x}
  add_mem' {x y} hx hy σ hσ := by
    rw [map_add, hx σ hσ, hy σ hσ, smul_add]
  zero_mem' σ _ := by rw [map_zero, smul_zero]
  smul_mem' r x hx σ hσ := by
    rw [map_smul, hx σ hσ, smul_comm]

theorem mem_twistFixed {G : Γ → V →ₗ[k] V} {χ : Γ → k} {w : ℕ} {ΓF : Set Γ}
    {x : ExteriorAlgebra k V} :
    x ∈ twistFixed G χ w ΓF ↔ ∀ σ ∈ ΓF, ExteriorAlgebra.map (G σ) x = χ σ ^ w • x := Iff.rfl

/-- **A block-monomial action**: each `G_σ` sends `b_j` to `c_σ(cl j) b_{m j}` for the move
`m = move(a σ)`, with `c_σ(v) c_σ(v̄) = ±χ(σ)` on each block, `−` on a moved block. -/
def BlockAction (b : Basis (Fin 8) k V) (G : Γ → V →ₗ[k] V) (a : Γ → (ZMod 12)ˣ)
    (χ : Γ → k) : Prop :=
  ∀ σ, ∃ c : Fin 4 → k, (∀ j, G σ (b j) = c (cl j) • b (flip (move (a σ)) j)) ∧
    c 0 * c 1 = (sgnB (move (a σ)).1 : k) * χ σ ∧ c 2 * c 3 = (sgnB (move (a σ)).2 : k) * χ σ

variable {b : Basis (Fin 8) k V} {G : Γ → V →ₗ[k] V} {a : Γ → (ZMod 12)ˣ} {χ : Γ → k}
  {𝒯 : Finset (Finset (Fin 8))}

theorem map_coords_of_blockAction (hB : BlockAction b G a χ) (h : Stable 𝒯) {w : ℕ}
    (hw : IsTateW 𝒯 w) (σ : Γ) (f : 𝒯 → k) :
    ExteriorAlgebra.map (G σ) (coords b 𝒯 f) = χ σ ^ w • coords b 𝒯 (signRepK k h (a σ) f) := by
  obtain ⟨c, hG, h0, h2⟩ := hB σ
  exact map_coords hG h0 h2 h hw f

/-- **The genuine invariants are the model invariants**: if `a(Γ_F) = H`, the Tate classes on
which `Γ_F` acts by `χ^w` are the image under the coordinates of the `H`-invariants of the
model. -/
theorem range_inf_twistFixed (hB : BlockAction b G a χ) (hχ : ∀ σ, χ σ ≠ 0) (h : Stable 𝒯)
    {w n : ℕ} (hw : IsTateW 𝒯 w) (hn : ∀ S ∈ 𝒯, S.card = n) {ΓF : Set Γ}
    {H : Subgroup (ZMod 12)ˣ} (hH : ∀ σ ∈ ΓF, a σ ∈ H) (hs : ∀ g ∈ H, ∃ σ ∈ ΓF, a σ = g) :
    LinearMap.range (coords b 𝒯) ⊓ twistFixed G χ w ΓF =
      (invariants ((signRepK k h).comp H.subtype)).map (coords b 𝒯) := by
  have hinj := coords_injective b hn
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_range, mem_twistFixed, Submodule.mem_map,
    mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype, Subtype.forall]
  constructor
  · rintro ⟨⟨f, rfl⟩, hx⟩
    refine ⟨f, fun g hg ↦ ?_, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := hs g hg
    have e := hx σ hσ
    rw [map_coords_of_blockAction hB h hw] at e
    exact hinj (smul_right_injective _ (pow_ne_zero w (hχ σ)) e)
  · rintro ⟨f, hf, rfl⟩
    refine ⟨⟨f, rfl⟩, fun σ hσ ↦ ?_⟩
    rw [map_coords_of_blockAction hB h hw, hf (a σ) (hH σ hσ)]

/-- **The rank of the genuine invariants is the rank of the model invariants.** -/
theorem finrank_range_inf_twistFixed (hB : BlockAction b G a χ) (hχ : ∀ σ, χ σ ≠ 0)
    (h : Stable 𝒯) {w n : ℕ} (hw : IsTateW 𝒯 w) (hn : ∀ S ∈ 𝒯, S.card = n) {ΓF : Set Γ}
    {H : Subgroup (ZMod 12)ˣ} (hH : ∀ σ ∈ ΓF, a σ ∈ H) (hs : ∀ g ∈ H, ∃ σ ∈ ΓF, a σ = g) :
    finrank k ↥(LinearMap.range (coords b 𝒯) ⊓ twistFixed G χ w ΓF) =
      finrank k (invariants ((signRepK k h).comp H.subtype)) := by
  rw [range_inf_twistFixed hB hχ h hw hn hH hs]
  exact (Submodule.equivMapOfInjective _ (coords_injective b hn) _).finrank_eq.symm

end Abstract

/-! ### The divisors `D₄`, `D₃` and their product -/

section Divisors

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (b : Basis (Fin 8) k V)

theorem coords_single {𝒯 : Finset (Finset (Fin 8))} (T : 𝒯) :
    coords b 𝒯 (Pi.single T 1) = mono b T := by
  rw [coords, Fintype.linearCombination_apply_single, one_smul]

theorem cast_mono2 {S : Finset (Fin 8)} (hS : S ∈ tate2) :
    (fun T : tate2 ↦ ((mono2 S T : ℤ) : k)) = Pi.single ⟨S, hS⟩ 1 := by
  funext T
  simp only [mono2, Pi.single_apply, Subtype.ext_iff]
  split_ifs <;> simp

/-- **`D₄ = e₀₃ + e₁₂`** in the exterior algebra: `v ∧ v̄′ + v̄ ∧ v′` on `E_i × E_i`. -/
theorem coords_D4 :
    coords b tate2 (fun T ↦ (D4 T : k)) = mono b {0, 3} + mono b {1, 2} := by
  have e : (fun T : tate2 ↦ (D4 T : k)) =
      (fun T ↦ (mono2 {0, 3} T : k)) + (fun T ↦ (mono2 {1, 2} T : k)) := by
    funext T
    simp [D4]
  rw [e, map_add, cast_mono2 (by decide +kernel), cast_mono2 (by decide +kernel), coords_single,
    coords_single]

/-- **`D₃ = e₄₇ + e₅₆`**: `w ∧ w̄′ + w̄ ∧ w′` on `E_ρ × E_ρ`. -/
theorem coords_D3 :
    coords b tate2 (fun T ↦ (D3 T : k)) = mono b {4, 7} + mono b {5, 6} := by
  have e : (fun T : tate2 ↦ (D3 T : k)) =
      (fun T ↦ (mono2 {4, 7} T : k)) + (fun T ↦ (mono2 {5, 6} T : k)) := by
    funext T
    simp [D3]
  rw [e, map_add, cast_mono2 (by decide +kernel), cast_mono2 (by decide +kernel), coords_single,
    coords_single]

theorem wf_of_not_mem {S : Finset (Fin 8)} {j : Fin 8} (h : j ∉ S) : wf b S j = 1 := by
  simp [wf, h]

theorem ev_zero : ev 0 = 0 := rfl
theorem ev_one : ev 1 = 2 := rfl
theorem ev_two : ev 2 = 4 := rfl
theorem ev_three : ev 3 = 6 := rfl
theorem od_zero : od 0 = 1 := rfl
theorem od_one : od 1 = 3 := rfl
theorem od_two : od 2 = 5 := rfl
theorem od_three : od 3 = 7 := rfl

theorem wf_union_left {A B : Finset (Fin 8)} {j : Fin 8} (h : j ∉ B) :
    wf b (A ∪ B) j = wf b A j := by
  simp [wf, Finset.mem_union, h]

theorem wf_union_right {A B : Finset (Fin 8)} {j : Fin 8} (h : j ∉ A) :
    wf b (A ∪ B) j = wf b B j := by
  simp [wf, Finset.mem_union, h]

/-- **A monomial of `E_i²` times a monomial of `E_ρ²`** is the monomial of the union. -/
theorem mono_mul_mono {A B : Finset (Fin 8)} (hA : ∀ j ∈ A, j.val < 4)
    (hB : ∀ j ∈ B, 4 ≤ j.val) : mono b A * mono b B = mono b (A ∪ B) := by
  have nA : ∀ j : Fin 8, 4 ≤ j.val → j ∉ A := fun j hj h ↦ by have := hA j h; omega
  have nB : ∀ j : Fin 8, j.val < 4 → j ∉ B := fun j hj h ↦ by have := hB j h; omega
  simp only [mono, pf, ev_zero, ev_one, ev_two, ev_three, od_zero, od_one, od_two, od_three]
  rw [wf_union_left b (nB 0 (by decide)), wf_union_left b (nB 1 (by decide)),
    wf_union_left b (nB 2 (by decide)), wf_union_left b (nB 3 (by decide)),
    wf_union_right b (nA 4 (by decide)), wf_union_right b (nA 5 (by decide)),
    wf_union_right b (nA 6 (by decide)), wf_union_right b (nA 7 (by decide)),
    wf_of_not_mem b (nA 4 (by decide)), wf_of_not_mem b (nA 5 (by decide)),
    wf_of_not_mem b (nA 6 (by decide)), wf_of_not_mem b (nA 7 (by decide)),
    wf_of_not_mem b (nB 0 (by decide)), wf_of_not_mem b (nB 1 (by decide)),
    wf_of_not_mem b (nB 2 (by decide)), wf_of_not_mem b (nB 3 (by decide))]
  simp only [one_mul, mul_one, mul_assoc]

/-- **`D₄ · D₃`** as a sum of four Tate monomials of `H⁴`. -/
theorem D4_mul_D3 :
    (mono b {0, 3} + mono b {1, 2}) * (mono b {4, 7} + mono b {5, 6}) =
      mono b {0, 3, 4, 7} + mono b {0, 3, 5, 6} + mono b {1, 2, 4, 7} + mono b {1, 2, 5, 6} := by
  simp only [add_mul, mul_add]
  rw [mono_mul_mono b (by decide) (by decide), mono_mul_mono b (by decide) (by decide),
    mono_mul_mono b (by decide) (by decide), mono_mul_mono b (by decide) (by decide)]
  rw [show ({0, 3} ∪ {4, 7} : Finset (Fin 8)) = {0, 3, 4, 7} by decide,
    show ({0, 3} ∪ {5, 6} : Finset (Fin 8)) = {0, 3, 5, 6} by decide,
    show ({1, 2} ∪ {4, 7} : Finset (Fin 8)) = {1, 2, 4, 7} by decide,
    show ({1, 2} ∪ {5, 6} : Finset (Fin 8)) = {1, 2, 5, 6} by decide]
  abel

/-- `D₄` is the `χ₋₄`-line of the model: the sign of `m` on it is `−1` iff `m` moves `i`. -/
theorem D4_sign : ∀ m : Move, ∀ T : tate2,
    coef m T * D4 (act stable2 m T) = sgnB m.1 * D4 T := by
  decide +kernel

/-- `D₃` is the `χ₋₃`-line of the model. -/
theorem D3_sign : ∀ m : Move, ∀ T : tate2,
    coef m T * D3 (act stable2 m T) = sgnB m.2 * D3 T := by
  decide +kernel

end Divisors

section DivisorsK

variable (k : Type*) [Field k]

theorem signRepK_D4 (a : (ZMod 12)ˣ) :
    signRepK k stable2 a (fun T ↦ (D4 T : k)) = (sgnB (move a).1 : k) • fun T ↦ (D4 T : k) := by
  funext T
  rw [signRepK_apply, Pi.smul_apply, smul_eq_mul]
  have h := congrArg (Int.cast : ℤ → k) (D4_sign (move a) T)
  push_cast at h
  exact h

theorem signRepK_D3 (a : (ZMod 12)ˣ) :
    signRepK k stable2 a (fun T ↦ (D3 T : k)) = (sgnB (move a).2 : k) • fun T ↦ (D3 T : k) := by
  funext T
  rw [signRepK_apply, Pi.smul_apply, smul_eq_mul]
  have h := congrArg (Int.cast : ℤ → k) (D3_sign (move a) T)
  push_cast at h
  exact h

end DivisorsK

end TauTrack.HodgeRho.WedgeMonomial
