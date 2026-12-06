import TauTrack.Hub.ArithmeticZeta

/-!
# The Lagrangian Grassmannian over `𝔽_q`

The count of `S62/LagrangianPoints.lean`, `#LG(N, 2N)(𝔽_p) = ∏_{k=1}^N (p^k + 1)`, holds over
every finite field `K`, with `q = #K` in place of `p`. The proof is Dickson's frame count again:
an isotropic frame of length `k` extends by a vector of `⟨f⟩^⊥ \ ⟨f⟩`, a set of
`q^{2N−k} − q^k` elements, and the frames spanning a fixed Lagrangian are its ordered bases.
Over `ℤ/p` the size of `⟨f⟩^⊥` came from the self-duality of `(ℤ/p)^{2N}` under the standard
character; over a field it is the dimension count `dim W + dim W^⊥ = 2N` of a nondegenerate form
(Mathlib's `LinearMap.BilinForm.finrank_orthogonal`).

* `omegaFq`: the form `ω(x, y) = x · J y` on `K^{N ⊕ N}`, the same convention as
  `Siegel.omegaMod`; over `ℤ/m` they agree by `rfl` (`omegaFq_zmod`), and so do the orthogonals
  (`orthFq_zmod`).
* `finrank_orthFq`: `dim W^⊥ = 2N − dim W`.
* `natCard_isoFrameFq`: **`#{isotropic k-frames} = ∏_{i<k} (q^{2N−i} − q^i)`**.
* `natCard_lagrangianSubFq`: **`#LG(N, 2N)(K) = ∏_{k=1}^{N} (q^k + 1)`**, with `q = #K`.
* `natCard_lagrangianSubFq_eq_sum`: **`#LG(N, 2N)(K) = Σ_{S ⊆ {1, …, N}} q^{ΣS}`**, one cell for
  each subset.
* `lagrangianSubFq_zmod`, `natCard_lagrangianSub_eq_zmod`: over `ZMod p` the type is `S62`'s
  `Siegel.LagrangianSub p N` (by `rfl`), and the counts agree.
* `ghost_lagrangianFq`: **the `m`-th ghost component of `Σ_S [p^{ΣS}]` is `#LG(N, 2N)(𝔽_{pᵐ})`**,
  for every `m ≥ 1`; at `m = 1` this is `ghost_lagrangian_one` of `Hub/ArithmeticZeta.lean`.
* `logDeriv_arithmeticZeta_lagrangianFq`:
  **`(ζ_{LG}⁻¹ ⋆ D_{v_p} ζ_{LG})(pᵐ) = #LG(N, 2N)(𝔽_{pᵐ})`**, the analogue of
  `logDeriv_arithmeticZeta_projective`.

So the Witt family `p ↦ Σ_{S ⊆ [N]} [p^{ΣS}]` of `arithmeticZeta_lagrangian` has the point counts
of `LG(N, 2N)` over every finite field of characteristic `p` as its ghost components, and
`∏_S ζ(s − ΣS)` is the zeta function of `LG(N, 2N)` in the sense of `Hub/ArithmeticZeta.lean`.
S75, point 3 of `docs/ZETA-TATE-CONSOLIDATION.md` §8.

Classical: the order of `Sp(2N, 𝔽_q)` and the count of isotropic frames are Dickson's
(*Linear groups*, 1901); the count of Lagrangians, and its expression as a sum over Schubert
cells, come from the Bruhat decomposition of `Sp(2N)` (Chevalley, 1955).
-/

open Matrix Submodule

namespace TauTrack.S75

section Form

variable {K : Type*} {n : Type*} [Fintype n] [DecidableEq n]

/-- The symplectic form `ω(x, y) = x · J y` on `K^{n ⊕ n}`, with the convention of
`Siegel.omegaMod`. -/
def omegaFq [CommRing K] (x y : n ⊕ n → K) : K := x ⬝ᵥ (J n K *ᵥ y)

/-- Over `ℤ/m` the form is Dickson's `omegaMod`. -/
theorem omegaFq_zmod (m : ℕ) (x y : n ⊕ n → ZMod m) : omegaFq x y = Siegel.omegaMod m x y :=
  rfl

variable [CommRing K]

theorem omegaFq_apply (x y : n ⊕ n → K) :
    omegaFq x y = ∑ i, x (Sum.inr i) * y (Sum.inl i) - ∑ i, x (Sum.inl i) * y (Sum.inr i) := by
  simp [omegaFq, J, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply, ite_mul]
  ring

theorem omegaFq_self (x : n ⊕ n → K) : omegaFq x x = 0 := by
  rw [omegaFq_apply]; simp only [mul_comm (x (Sum.inr _))]; ring

theorem omegaFq_swap (x y : n ⊕ n → K) : omegaFq y x = -omegaFq x y := by
  rw [omegaFq_apply, omegaFq_apply]; simp only [mul_comm (y _)]; ring

theorem omegaFq_add_left (x x' y : n ⊕ n → K) :
    omegaFq (x + x') y = omegaFq x y + omegaFq x' y := by
  simp [omegaFq, add_dotProduct]

theorem omegaFq_add_right (x y y' : n ⊕ n → K) :
    omegaFq x (y + y') = omegaFq x y + omegaFq x y' := by
  simp [omegaFq, mulVec_add, dotProduct_add]

theorem omegaFq_smul_left (t : K) (x y : n ⊕ n → K) :
    omegaFq (t • x) y = t * omegaFq x y := by
  simp [omegaFq, smul_dotProduct]

theorem omegaFq_smul_right (t : K) (x y : n ⊕ n → K) :
    omegaFq x (t • y) = t * omegaFq x y := by
  simp [omegaFq, mulVec_smul, dotProduct_smul]

theorem omegaFq_zero_left (y : n ⊕ n → K) : omegaFq 0 y = 0 := by
  simp [omegaFq]

theorem omegaFq_zero_right (x : n ⊕ n → K) : omegaFq x 0 = 0 := by
  simp [omegaFq]

/-- **`ω` is nondegenerate**: if `ω(y, z) = 0` for all `y`, then `z = 0`. -/
theorem omegaFq_eq_zero_left {z : n ⊕ n → K} (h : ∀ y, omegaFq y z = 0) : z = 0 := by
  have hJz : J n K *ᵥ z = 0 := by
    funext i
    have := h (Pi.single i 1)
    rwa [omegaFq, single_dotProduct, one_mul] at this
  have := congrArg (fun v => J n K *ᵥ v) hJz
  simp only [mulVec_mulVec, J_squared, mulVec_zero, neg_mulVec, one_mulVec] at this
  exact neg_eq_zero.mp this

/-- `ω` as a bilinear form. -/
noncomputable def omegaBilinFq : LinearMap.BilinForm K (n ⊕ n → K) := Matrix.toBilin' (J n K)

theorem omegaBilinFq_apply (x y : n ⊕ n → K) : omegaBilinFq x y = omegaFq x y :=
  Matrix.toBilin'_apply' _ x y

theorem nondegenerate_omegaBilinFq : (omegaBilinFq (K := K) (n := n)).Nondegenerate := by
  refine ⟨fun x hx ↦ omegaFq_eq_zero_left fun y ↦ ?_, fun y hy ↦ omegaFq_eq_zero_left fun x ↦ ?_⟩
  · rw [omegaFq_swap, ← omegaBilinFq_apply, hx, neg_zero]
  · rw [← omegaBilinFq_apply, hy]

/-- The orthogonal `L^⊥ = {y : ω(y, z) = 0 for all z ∈ L}`, as `Siegel.orth`. -/
def orthFq (L : Submodule K (n ⊕ n → K)) : Submodule K (n ⊕ n → K) where
  carrier := {y | ∀ z ∈ L, omegaFq y z = 0}
  add_mem' := fun {a b} ha hb z hz => by
    rw [omegaFq_add_left, ha z hz, hb z hz, add_zero]
  zero_mem' := fun z _ => omegaFq_zero_left z
  smul_mem' := fun t a ha z hz => by
    rw [omegaFq_smul_left, ha z hz, mul_zero]

theorem mem_orthFq {L : Submodule K (n ⊕ n → K)} {y : n ⊕ n → K} :
    y ∈ orthFq L ↔ ∀ z ∈ L, omegaFq y z = 0 := Iff.rfl

/-- Over `ℤ/m` the orthogonal is the one of `Siegel/LagrangianCount.lean`. -/
theorem orthFq_zmod {m : ℕ} (L : Submodule (ZMod m) (n ⊕ n → ZMod m)) :
    orthFq L = Siegel.orth L :=
  rfl

theorem orthFq_eq_orthogonal (L : Submodule K (n ⊕ n → K)) :
    orthFq L = omegaBilinFq.orthogonal L := by
  ext y
  rw [mem_orthFq, LinearMap.BilinForm.mem_orthogonal_iff]
  refine forall₂_congr fun z _ ↦ ?_
  rw [omegaBilinFq_apply, omegaFq_swap, neg_eq_zero]

end Form

section Orth

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **`dim W^⊥ = 2n − dim W`.** -/
theorem finrank_orthFq (L : Submodule K (n ⊕ n → K)) :
    Module.finrank K (orthFq L) = 2 * Fintype.card n - Module.finrank K L := by
  rw [orthFq_eq_orthogonal, LinearMap.BilinForm.finrank_orthogonal nondegenerate_omegaBilinFq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]

end Orth

section Frames

variable {K : Type*} [Field K] [Finite K] {N : ℕ}

/-- Linearly independent families of `k` pairwise `ω`-orthogonal vectors of `K^{2N}`. -/
def IsoFrameFq (K : Type*) [Field K] (N k : ℕ) : Type _ :=
  {f : Fin k → (Fin N ⊕ Fin N → K) //
    LinearIndependent K f ∧ ∀ i j, omegaFq (f i) (f j) = 0}

instance instFiniteIsoFrameFq {k : ℕ} : Finite (IsoFrameFq K N k) := Subtype.finite

omit [Finite K] in
theorem mem_orthFq_span_iff {k : ℕ} (f : Fin k → (Fin N ⊕ Fin N → K))
    (v : Fin N ⊕ Fin N → K) :
    v ∈ orthFq (span K (Set.range f)) ↔ ∀ i, omegaFq v (f i) = 0 := by
  constructor
  · intro h i; exact (mem_orthFq.mp h) (f i) (subset_span ⟨i, rfl⟩)
  · intro h; rw [mem_orthFq]; intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact h i
    | zero => exact omegaFq_zero_right v
    | add x y _ _ hx hy => rw [omegaFq_add_right, hx, hy, add_zero]
    | smul t x _ hx => rw [omegaFq_smul_right, hx, mul_zero]

omit [Finite K] in
theorem span_le_orthFq {k : ℕ} {f : Fin k → (Fin N ⊕ Fin N → K)}
    (hf : ∀ i j, omegaFq (f i) (f j) = 0) :
    span K (Set.range f) ≤ orthFq (span K (Set.range f)) := by
  intro w hw
  rw [mem_orthFq_span_iff]
  intro i
  induction hw using Submodule.span_induction with
  | mem z hz => obtain ⟨j, rfl⟩ := hz; exact hf j i
  | zero => exact omegaFq_zero_left _
  | add x y _ _ hx hy => rw [omegaFq_add_left, hx, hy, add_zero]
  | smul t x _ hx => rw [omegaFq_smul_left, hx, mul_zero]

omit [Finite K] in
theorem natCard_spanFq {k : ℕ} {f : Fin k → (Fin N ⊕ Fin N → K)}
    (hf : LinearIndependent K f) :
    Nat.card (span K (Set.range f)) = Nat.card K ^ k := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := span K (Set.range f)),
    finrank_span_eq_card hf, Fintype.card_fin]

omit [Finite K] in
theorem natCard_orthFq_span {k : ℕ} {f : Fin k → (Fin N ⊕ Fin N → K)}
    (hf : LinearIndependent K f) :
    Nat.card (orthFq (span K (Set.range f))) = Nat.card K ^ (2 * N - k) := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := orthFq (span K (Set.range f))),
    finrank_orthFq, finrank_span_eq_card hf, Fintype.card_fin, Fintype.card_fin]

/-- The vectors that extend an isotropic frame. -/
abbrev ExtFq {k : ℕ} (f : Fin k → (Fin N ⊕ Fin N → K)) : Type _ :=
  {v : Fin N ⊕ Fin N → K // v ∈ orthFq (span K (Set.range f)) ∧ v ∉ span K (Set.range f)}

theorem natCard_extFq {k : ℕ} (f : IsoFrameFq K N k) :
    Nat.card (ExtFq f.1) = Nat.card K ^ (2 * N - k) - Nat.card K ^ k := by
  set W := span K (Set.range f.1)
  have e : Nat.card (ExtFq f.1) = ((orthFq W : Set (Fin N ⊕ Fin N → K)) \ (W : Set _)).ncard :=
    Nat.card_coe_set_eq ((orthFq W : Set (Fin N ⊕ Fin N → K)) \ (W : Set _))
  rw [e, Set.ncard_sdiff (span_le_orthFq f.2.2) (Set.toFinite _), ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  exact congrArg₂ _ (natCard_orthFq_span f.2.1) (natCard_spanFq f.2.1)

/-- Adding one vector to an isotropic frame. -/
def isoFrameSuccEquivFq (k : ℕ) :
    IsoFrameFq K N (k + 1) ≃ Σ f : IsoFrameFq K N k, ExtFq f.1 where
  toFun F :=
    ⟨⟨Fin.init F.1, (linearIndependent_finSucc'.mp F.2.1).1, fun i j ↦ F.2.2 _ _⟩,
      ⟨F.1 (Fin.last k), (mem_orthFq_span_iff _ _).mpr fun i ↦ F.2.2 _ _,
        (linearIndependent_finSucc'.mp F.2.1).2⟩⟩
  invFun x := ⟨Fin.snoc x.1.1 x.2.1, linearIndependent_finSnoc.mpr ⟨x.1.2.1, x.2.2.2⟩, by
    have hv := (mem_orthFq_span_iff _ _).mp x.2.2.1
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact omegaFq_self _
      | cast j => simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hv j
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [omegaFq_swap, hv i, neg_zero]
      | cast j => simp only [Fin.snoc_castSucc]; exact x.1.2.2 i j⟩
  left_inv F := Subtype.ext (Fin.snoc_init_self F.1)
  right_inv x := Sigma.subtype_ext (Subtype.ext (by simp)) (by simp)

theorem natCard_isoFrameFq_succ (k : ℕ) :
    Nat.card (IsoFrameFq K N (k + 1)) =
      Nat.card (IsoFrameFq K N k) * (Nat.card K ^ (2 * N - k) - Nat.card K ^ k) := by
  classical
  have := Fintype.ofFinite (IsoFrameFq K N k)
  rw [Nat.card_congr (isoFrameSuccEquivFq k), Nat.card_sigma]
  simp_rw [natCard_extFq]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card (α := IsoFrameFq K N k)]

omit [Finite K] in
theorem natCard_isoFrameFq_zero : Nat.card (IsoFrameFq K N 0) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩,
    ⟨⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0⟩⟩⟩

/-- **The number of isotropic frames** of length `k` in `K^{2N}`: `∏_{i<k} (q^{2N−i} − q^i)`. -/
theorem natCard_isoFrameFq (k : ℕ) :
    Nat.card (IsoFrameFq K N k) =
      ∏ i ∈ Finset.range k, (Nat.card K ^ (2 * N - i) - Nat.card K ^ i) := by
  induction k with
  | zero => rw [natCard_isoFrameFq_zero, Finset.prod_range_zero]
  | succ k ih => rw [natCard_isoFrameFq_succ, ih, Finset.prod_range_succ]

end Frames

section LagrangianGrassmannian

variable {K : Type*} [Field K] [Finite K] {N : ℕ}

/-- The Lagrangian subspaces of `K^{2N}`: the `K`-points of the Lagrangian Grassmannian
`LG(N, 2N)`. -/
abbrev LagrangianSubFq (K : Type*) [Field K] (N : ℕ) : Type _ :=
  {L : Submodule K (Fin N ⊕ Fin N → K) // Module.finrank K L = N ∧ L ≤ orthFq L}

instance instFiniteLagrangianSubFq : Finite (LagrangianSubFq K N) := by
  unfold LagrangianSubFq
  have : Finite (Submodule K (Fin N ⊕ Fin N → K)) :=
    Finite.of_injective (fun L : Submodule K _ ↦ (L : Set (Fin N ⊕ Fin N → K)))
      SetLike.coe_injective
  exact Subtype.finite

/-- A full isotropic frame spans a Lagrangian. -/
noncomputable def frameSpanFq (f : IsoFrameFq K N N) : LagrangianSubFq K N :=
  ⟨span K (Set.range f.1), by rw [finrank_span_eq_card f.2.1, Fintype.card_fin],
    span_le_orthFq f.2.2⟩

/-- The frames spanning a given Lagrangian are its ordered bases. -/
noncomputable def frameFiberEquivFq (L : LagrangianSubFq K N) :
    {f : IsoFrameFq K N N // frameSpanFq f = L} ≃
      {g : Fin N → L.1 // LinearIndependent K g} where
  toFun f := ⟨fun i ↦ ⟨f.1.1 i, (congrArg Subtype.val f.2) ▸ subset_span ⟨i, rfl⟩⟩,
    LinearIndependent.of_comp L.1.subtype f.1.2.1⟩
  invFun g := ⟨⟨fun i ↦ (g.1 i : Fin N ⊕ Fin N → K), g.2.map' L.1.subtype L.1.ker_subtype,
      fun i j ↦ L.2.2 (g.1 i).2 _ (g.1 j).2⟩, by
    refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)
    · exact span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (g.1 i).2)
    · exact ((finrank_span_eq_card (g.2.map' L.1.subtype L.1.ker_subtype)).trans
        (Fintype.card_fin N)).trans L.2.1.symm⟩
  left_inv f := Subtype.ext (Subtype.ext rfl)
  right_inv g := Subtype.ext (funext fun i ↦ Subtype.ext rfl)

theorem natCard_frameFiberFq (L : LagrangianSubFq K N) :
    Nat.card {f : IsoFrameFq K N N // frameSpanFq f = L} =
      ∏ i ∈ Finset.range N, (Nat.card K ^ N - Nat.card K ^ i) := by
  have := Fintype.ofFinite K
  rw [Nat.card_congr (frameFiberEquivFq L), card_linearIndependent (by rw [L.2.1]),
    Fintype.card_eq_nat_card, L.2.1,
    Fin.prod_univ_eq_prod_range (fun i ↦ Nat.card K ^ N - Nat.card K ^ i)]

theorem natCard_isoFrameFq_eq_mul :
    Nat.card (IsoFrameFq K N N) =
      Nat.card (LagrangianSubFq K N) * ∏ i ∈ Finset.range N, (Nat.card K ^ N - Nat.card K ^ i) := by
  have := Fintype.ofFinite (LagrangianSubFq K N)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (frameSpanFq (K := K) (N := N))), Nat.card_sigma]
  simp_rw [natCard_frameFiberFq]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Nat.card_eq_fintype_card (α := LagrangianSubFq K N)]

theorem sub_eq_mul_subFq {q i : ℕ} (hq : 1 ≤ q) (hi : i ≤ N) :
    q ^ (2 * N - i) - q ^ i = (q ^ (N - i) + 1) * (q ^ N - q ^ i) := by
  have h1 : q ^ i ≤ q ^ N := Nat.pow_le_pow_right hq hi
  have h2 : q ^ i ≤ q ^ (2 * N - i) := Nat.pow_le_pow_right hq (by omega)
  have e : (q : ℤ) ^ (2 * N - i) = q ^ (N - i) * q ^ N := by rw [← pow_add]; congr 1; omega
  have e' : (q : ℤ) ^ N = q ^ (N - i) * q ^ i := by rw [← pow_add]; congr 1; omega
  zify [h1, h2]
  rw [e, e']
  ring

/-- **The number of Lagrangian subspaces of `K^{2N}` is `∏_{k=1}^{N} (q^k + 1)`**, `q = #K`. -/
theorem natCard_lagrangianSubFq :
    Nat.card (LagrangianSubFq K N) = ∏ k ∈ Finset.range N, (Nat.card K ^ (k + 1) + 1) := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hpos : 0 < ∏ i ∈ Finset.range N, (Nat.card K ^ N - Nat.card K ^ i) :=
    Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_right hq (Finset.mem_range.mp hi))
  have h := natCard_isoFrameFq_eq_mul (K := K) (N := N)
  rw [natCard_isoFrameFq, Finset.prod_congr rfl fun i hi ↦
    sub_eq_mul_subFq (N := N) hq.le (Finset.mem_range.mp hi).le, Finset.prod_mul_distrib] at h
  have h' := Nat.eq_of_mul_eq_mul_right hpos h
  rw [← h', ← Finset.prod_range_reflect]
  exact Finset.prod_congr rfl fun i hi ↦ by
    have := Finset.mem_range.mp hi; congr 2; omega

/-- **The cells of `LG(N, 2N)` over `K`**: `#LG(K) = Σ_{S ⊆ {1, …, N}} q^{ΣS}`, one Schubert cell
of dimension `ΣS` for each subset. -/
theorem natCard_lagrangianSubFq_eq_sum :
    Nat.card (LagrangianSubFq K N) =
      ∑ S ∈ (Finset.range N).powerset, Nat.card K ^ (∑ k ∈ S, (k + 1)) := by
  rw [natCard_lagrangianSubFq, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]

/-- Over `ZMod p` the type is `Siegel.LagrangianSub p N` of `S62/LagrangianPoints.lean`. -/
theorem lagrangianSubFq_zmod (p N : ℕ) [Fact p.Prime] :
    LagrangianSubFq (ZMod p) N = Siegel.LagrangianSub p N :=
  rfl

/-- Over `ZMod p` the count is the one of `S62/LagrangianPoints.lean`. -/
theorem natCard_lagrangianSub_eq_zmod (p N : ℕ) [Fact p.Prime] :
    Nat.card (Siegel.LagrangianSub p N) = Nat.card (LagrangianSubFq (ZMod p) N) := by
  rw [Siegel.natCard_lagrangianSub, natCard_lagrangianSubFq, Nat.card_zmod]

end LagrangianGrassmannian

section Zeta

open PowerSeries ArithmeticFunction TauCeti TauCeti.BigWitt TauTrack TauTrack.CauchyDirichlet
  TauTrack.Hub

variable {R : Type*} [CommRing R]

/-- `#LG(N, 2N)(𝔽_{pᵐ}) = Σ_{S ⊆ [N]} (pᵐ)^{ΣS}`. -/
theorem card_lagrangianSubFq_galoisField (N p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    Nat.card (LagrangianSubFq (GaloisField p m) N) =
      ∑ S ∈ (Finset.range N).powerset, (p ^ m) ^ (∑ k ∈ S, (k + 1)) := by
  rw [natCard_lagrangianSubFq_eq_sum, GaloisField.card p m hm]

/-- **`#LG(N, 2N)(𝔽_{pᵐ})` is the `m`-th ghost component** of `Σ_{S ⊆ [N]} [p^{ΣS}]`, for every
`m ≥ 1`. At `m = 1` this is `ghost_lagrangian_one`. -/
theorem ghost_lagrangianFq (N p : ℕ) [Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    ghostPolynomial m (∑ S ∈ (Finset.range N).powerset,
        teichmuller ((p : R) ^ (∑ k ∈ S, (k + 1)))).coeff =
      (Nat.card (LagrangianSubFq (GaloisField p m) N) : R) := by
  have h := congrArg (coeff m) (ghostSeries_finsetSum (Finset.range N).powerset
    fun S ↦ teichmuller ((p : R) ^ (∑ k ∈ S, (k + 1))))
  rw [ghostSeries, coeff_mk, ite_eq_right hm, map_sum] at h
  rw [h, card_lagrangianSubFq_galoisField N p hm]
  push_cast
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [coeff_ghostSeries_teichmuller _ hm, ← pow_mul, ← pow_mul, mul_comm]

/-- **The point counts of `LG(N, 2N)`**: `(ζ_{LG}⁻¹ ⋆ D_{v_p} ζ_{LG})(pᵐ) = #LG(N, 2N)(𝔽_{pᵐ})`
for every `m ≥ 1`. -/
theorem logDeriv_arithmeticZeta_lagrangianFq (N : ℕ) {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : m ≠ 0) :
    (arithmeticZeta (-fun q : Nat.Primes ↦ ∑ S ∈ (Finset.range N).powerset,
          teichmuller ((q : R) ^ (∑ k ∈ S, (k + 1)))) *
        valDerivation p (arithmeticZeta fun q : Nat.Primes ↦ ∑ S ∈ (Finset.range N).powerset,
          teichmuller ((q : R) ^ (∑ k ∈ S, (k + 1))))) (p ^ m) =
      (Nat.card (LagrangianSubFq (GaloisField p m) N) : R) := by
  rw [logDeriv_arithmeticZeta_apply _ hp.out hm]
  exact ghost_lagrangianFq N p hm

end Zeta

end TauTrack.S75
