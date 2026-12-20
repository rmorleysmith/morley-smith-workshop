module

public import TauTrack.MassFormula.Minkowski

/-!
# Small local counts: `O`-stable over-lattices of small index

Let `O` be an order of `B = ℍ[ℚ, c₁, 0, c₃]` containing `a, b` whose commutator `c = ab − ba` has
`c̄ ∈ O` and `nrd c = N`. For a prime `ℓ ∤ N`:

* `exists_mul_not_mem_sup`: if `A` is an `O`-stable subgroup, `n ∉ A` and `ℓ n ∈ A`, then
  `A + ℤ n` is not `O`-stable. (Otherwise `O` acts on `n` modulo `A` by scalars, so `c n ∈ A`,
  `N n = c̄ c n ∈ A`, and `n ∈ A` since `gcd(N, ℓ) = 1`.)
* `sq_dvd_relIndex`: if `A ⊆ B` are `O`-stable and `ℓ ∣ [B : A]`, then `ℓ² ∣ [B : A]`: by Cauchy
  there is `n ∈ B ∖ A` with `ℓ n ∈ A`, and `A ⊊ A + ℤ n ⊊ A + ℤ n + ℤ o n ⊆ B` has both steps of
  index divisible by `ℓ`.
* `overModules_eq_empty`: hence there is no `O`-stable `K ⊇ O` of index `T` when `ℓ ∥ T`;
  `overModules_one`: `K = O` at `T = 1`; `nsmul_mem_of_sq`: at `T = ℓ²`, `ℓK ⊆ O`;
  `overModules_cube`: there is none at `T = ℓ³`.
* `encard_overModules_sq`: at `T = ℓ²`, `K ↦ K/O ⊆ ℓ⁻¹O/O ≅ (ℤ/ℓ)⁴` is injective, and its image
  consists of residue sets closed under `+` and left multiplication by the basis; given the
  finite checks `ResidueData` (the left ideals of `O/ℓO ≅ M₂(𝔽_ℓ)` of dimension 2 are `ℓ + 1`
  planes), there are at most `ℓ + 1` such `K`.

At a maximal order of `B_{p,∞}` one may take `c` with `nrd c = p` (the commutators generate the
two-sided ideal of norm `p`), so these hold for every `ℓ ≠ p`. This is the elementary shadow of
`O ⊗ 𝔽_ℓ ≅ M₂(𝔽_ℓ)`: its simple modules have order `ℓ²`.

Classical (recalled): Eichler (1955); Voight, *Quaternion Algebras*, §17.4 and §42.2 (local
principality). No novelty is claimed.
-/

@[expose] public section

open Quaternion

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem

variable {c₁ c₃ : ℚ}

/-- `O`-stable subgroups. -/
def IsStable (O : Subring ℍ[ℚ, c₁, 0, c₃]) (A : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) : Prop :=
  ∀ o ∈ O, ∀ y ∈ A, o * y ∈ A

theorem isStable_self (O : Subring ℍ[ℚ, c₁, 0, c₃]) : IsStable O O.toAddSubgroup :=
  fun _ ho _ hy ↦ O.mul_mem ho hy

/-- **A commutator of `O`** of reduced norm `N`, with conjugate in `O`. -/
structure Commutator (O : Subring ℍ[ℚ, c₁, 0, c₃]) (N : ℤ) where
  a : ℍ[ℚ, c₁, 0, c₃]
  b : ℍ[ℚ, c₁, 0, c₃]
  ha : a ∈ O
  hb : b ∈ O
  star_mem : star (a * b - b * a) ∈ O
  nrd_eq : qnrd (a * b - b * a) = N

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]} {N : ℤ}

/-- **No `O`-stable line modulo `A`.** -/
theorem exists_mul_not_mem_sup (c : Commutator O N) {A : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hA : IsStable O A) {ℓ : ℕ} (hcop : IsCoprime N ℓ) {n : ℍ[ℚ, c₁, 0, c₃]}
    (hℓ : ℓ • n ∈ A) (hn : n ∉ A) :
    ∃ o ∈ O, o * n ∉ A ⊔ AddSubgroup.zmultiples n := by
  by_contra hall
  push Not at hall
  obtain ⟨x, hx, z, hz, hxz⟩ := AddSubgroup.mem_sup.mp (hall c.b c.hb)
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  obtain ⟨y, hy, z', hz', hyz⟩ := AddSubgroup.mem_sup.mp (hall c.a c.ha)
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz'
  have h1 : c.a * (c.b * n) = c.a * x + k • y + (k * j) • n := by
    rw [← hxz, mul_add, mul_smul_comm, ← hyz, smul_add, smul_smul, add_assoc]
  have h2 : c.b * (c.a * n) = c.b * y + j • x + (j * k) • n := by
    rw [← hyz, mul_add, mul_smul_comm, ← hxz, smul_add, smul_smul, add_assoc]
  have hc : (c.a * c.b - c.b * c.a) * n ∈ A := by
    have e : (c.a * c.b - c.b * c.a) * n = (c.a * x + k • y) - (c.b * y + j • x) := by
      rw [sub_mul, mul_assoc, mul_assoc, h1, h2, mul_comm j k]
      abel
    rw [e]
    exact A.sub_mem (A.add_mem (hA _ c.ha _ hx) (A.zsmul_mem hy k))
      (A.add_mem (hA _ c.hb _ hy) (A.zsmul_mem hx j))
  have hN : N • n ∈ A := by
    have := hA _ c.star_mem _ hc
    rwa [← mul_assoc, star_mul_eq_qnrd, c.nrd_eq, QuaternionAlgebra.coe_mul_eq_smul,
      Int.cast_smul_eq_zsmul] at this
  obtain ⟨u, v, huv⟩ := hcop
  apply hn
  have e : n = u • (N • n) + v • ((ℓ : ℤ) • n) := by
    rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]
  rw [e]
  exact A.add_mem (A.zsmul_mem hN u) (A.zsmul_mem (by rwa [natCast_zsmul]) v)

/-- An element of order `ℓ` modulo `A` in `B` makes `ℓ` divide `[B : A]`. -/
theorem dvd_relIndex_of_mem {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {ℓ : ℕ} (hℓ : ℓ.Prime)
    {n : ℍ[ℚ, c₁, 0, c₃]} (hnB : n ∈ B) (hnA : n ∉ A) (hℓn : ℓ • n ∈ A) :
    ℓ ∣ A.relIndex B := by
  have := Fact.mk hℓ
  set x : B ⧸ A.addSubgroupOf B := QuotientAddGroup.mk ⟨n, hnB⟩
  have hx : addOrderOf x = ℓ := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact hℓn
    · rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact hnA
  rw [← hx]
  exact addOrderOf_dvd_natCard x

/-- **Cauchy**: a prime `ℓ ∣ [B : A]` gives `n ∈ B ∖ A` with `ℓ n ∈ A`. -/
theorem exists_of_dvd_relIndex {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ A.relIndex B) (hne : A.relIndex B ≠ 0) :
    ∃ n ∈ B, n ∉ A ∧ ℓ • n ∈ A := by
  have := Fact.mk hℓ
  have : Finite (B ⧸ A.addSubgroupOf B) := Nat.finite_of_card_ne_zero hne
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := B ⧸ A.addSubgroupOf B) ℓ hdvd
  obtain ⟨⟨n, hnB⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨n, hnB, ?_, ?_⟩
  · intro hnA
    have h0 : (QuotientAddGroup.mk ⟨n, hnB⟩ : B ⧸ A.addSubgroupOf B) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact hnA
    rw [h0, addOrderOf_zero] at hx
    exact hℓ.one_lt.ne hx
  · have h := addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk ⟨n, hnB⟩ : B ⧸ A.addSubgroupOf B)
    rw [hx, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    exact h

/-- **`ℓ ∣ [B : A]` forces `ℓ² ∣ [B : A]`** for `O`-stable `A ⊆ B` and `ℓ ∤ N`. -/
theorem sq_dvd_relIndex (c : Commutator O N) {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hAB : A ≤ B)
    (hA : IsStable O A) (hB : IsStable O B) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (hdvd : ℓ ∣ A.relIndex B) (hne : A.relIndex B ≠ 0) : ℓ ^ 2 ∣ A.relIndex B := by
  obtain ⟨n, hnB, hnA, hℓn⟩ := exists_of_dvd_relIndex hℓ hdvd hne
  set E := A ⊔ AddSubgroup.zmultiples n
  have hnE : n ∈ E := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples n)
  have h1 : ℓ ∣ A.relIndex E := dvd_relIndex_of_mem hℓ hnE hnA hℓn
  obtain ⟨o, ho, hoE⟩ := exists_mul_not_mem_sup c hA hcop hℓn hnA
  set D := E ⊔ AddSubgroup.zmultiples (o * n)
  have hmD : o * n ∈ D := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
  have hℓm : ℓ • (o * n) ∈ E := by
    rw [← mul_smul_comm]
    exact AddSubgroup.mem_sup_left (hA o ho _ hℓn)
  have h2 : ℓ ∣ E.relIndex D := dvd_relIndex_of_mem hℓ hmD hoE hℓm
  have hDB : D ≤ B := sup_le (sup_le hAB (AddSubgroup.zmultiples_le.mpr hnB))
    (AddSubgroup.zmultiples_le.mpr (hB o ho n hnB))
  have hAE : A ≤ E := le_sup_left
  have hED : E ≤ D := le_sup_left
  rw [← AddSubgroup.relIndex_mul_relIndex A D B (hAE.trans hED) hDB,
    ← AddSubgroup.relIndex_mul_relIndex A E D hAE hED, sq]
  exact Dvd.dvd.mul_right (mul_dvd_mul h1 h2) _

/-! ## Over-lattices of small index -/

theorem isStable_of_mem_overModules {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {T : ℕ}
    (hK : K ∈ overModules O T) : IsStable O K := hK.2.1

/-- **No `O`-stable over-lattice of index `T` with `ℓ ∥ T`.** -/
theorem overModules_eq_empty (c : Commutator O N) {ℓ T : ℕ} (hℓ : ℓ.Prime)
    (hcop : IsCoprime N ℓ) (hdvd : ℓ ∣ T) (hnd : ¬ ℓ ^ 2 ∣ T) : overModules O T = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun K hK ↦ hnd ?_
  obtain ⟨hOK, hKst, hT⟩ := hK
  have hne : O.toAddSubgroup.relIndex K ≠ 0 := by
    rw [hT]
    rintro rfl
    exact hnd (dvd_zero _)
  rw [← hT] at hdvd ⊢
  exact sq_dvd_relIndex c hOK (isStable_self O) hKst hℓ hcop hdvd hne

/-- **Index one**: `K = O`. -/
theorem overModules_one : overModules O 1 ⊆ {O.toAddSubgroup} := by
  rintro K ⟨hOK, -, hT⟩
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp hT) hOK

/-- `O + ℓK`. -/
def addL (O : Subring ℍ[ℚ, c₁, 0, c₃]) (ℓ : ℕ) (K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  O.toAddSubgroup ⊔ rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃])

theorem mul_natCast_eq (x : ℍ[ℚ, c₁, 0, c₃]) (ℓ : ℕ) : x * (ℓ : ℍ[ℚ, c₁, 0, c₃]) = ℓ • x := by
  rw [nsmul_eq_mul, Nat.cast_comm]

theorem isStable_addL {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hK : IsStable O K) (ℓ : ℕ) :
    IsStable O (addL O ℓ K) := by
  intro o ho z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hz
  obtain ⟨k, hk, rfl⟩ := mem_rmul.mp hv
  rw [mul_add, ← mul_assoc]
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (O.mul_mem ho hu))
    (AddSubgroup.mem_sup_right (mul_mem_rmul (hK o ho k hk) _))

theorem addL_le {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hOK : O.toAddSubgroup ≤ K) (ℓ : ℕ) :
    addL O ℓ K ≤ K := by
  refine sup_le hOK fun z hz ↦ ?_
  obtain ⟨k, hk, rfl⟩ := mem_rmul.mp hz
  rw [mul_natCast_eq]
  exact K.nsmul_mem hk ℓ

/-- If `K ⊆ O + ℓK` and `ℓʲ K ⊆ O`, then `K ⊆ O`. -/
theorem le_of_le_addL {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {ℓ j : ℕ} (hle : K ≤ addL O ℓ K)
    (hj : ∀ x ∈ K, ℓ ^ j • x ∈ O) : K ≤ O.toAddSubgroup := by
  have step : ∀ i : ℕ, ∀ x ∈ K, ∃ u ∈ O, ∃ k ∈ K, x = u + ℓ ^ i • k := by
    intro i
    induction i with
    | zero => exact fun x hx ↦ ⟨0, O.zero_mem, x, hx, by simp⟩
    | succ i ih =>
      intro x hx
      obtain ⟨u, hu, k, hk, rfl⟩ := ih x hx
      obtain ⟨u', hu', v, hv, hkv⟩ := AddSubgroup.mem_sup.mp (hle hk)
      obtain ⟨k', hk', rfl⟩ := mem_rmul.mp hv
      refine ⟨u + ℓ ^ i • u', O.add_mem hu (O.toAddSubgroup.nsmul_mem hu' _), k', hk', ?_⟩
      rw [← hkv, mul_natCast_eq, smul_add, smul_smul, ← pow_succ, add_assoc]
  intro x hx
  obtain ⟨u, hu, k, hk, rfl⟩ := step j x hx
  exact O.add_mem hu (hj k hk)

theorem nsmul_mem_of_mem_overModules {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {T : ℕ}
    (hK : K ∈ overModules O T) {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ∈ K) : T • x ∈ O := by
  have := AddSubgroup.nsmul_relIndex_mem O.toAddSubgroup hx
  rwa [hK.2.2] at this

theorem relIndex_addL {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {T : ℕ} (hK : K ∈ overModules O T)
    (ℓ : ℕ) : O.toAddSubgroup.relIndex (addL O ℓ K) * (addL O ℓ K).relIndex K = T := by
  have h1 : O.toAddSubgroup ≤ addL O ℓ K := le_sup_left
  exact (AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup (addL O ℓ K) K h1
    (addL_le hK.1 ℓ)).trans hK.2.2

theorem relIndex_addL_ne_one {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {ℓ j : ℕ}
    (hK : K ∈ overModules O (ℓ ^ j)) (h1 : ℓ ^ j ≠ 1) : (addL O ℓ K).relIndex K ≠ 1 := by
  intro h
  have hle := le_of_le_addL (AddSubgroup.relIndex_eq_one.mp h) fun x hx ↦
    nsmul_mem_of_mem_overModules hK hx
  have := hK.2.2
  rw [AddSubgroup.relIndex_eq_one.mpr hle] at this
  exact h1 this.symm

/-- **No step of prime index `ℓ ∤ N`.** -/
theorem relIndex_ne_prime (c : Commutator O N) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hAB : A ≤ B) (hA : IsStable O A) (hB : IsStable O B) :
    A.relIndex B ≠ ℓ := fun h ↦ by
  have := sq_dvd_relIndex c hAB hA hB hℓ hcop (by rw [h]) (by rw [h]; exact hℓ.ne_zero)
  rw [h] at this
  have h2 := Nat.le_of_dvd hℓ.pos this
  have h3 := hℓ.two_le
  nlinarith

/-- **Index `ℓ²`**: `ℓK ⊆ O`. -/
theorem nsmul_mem_of_sq (c : Commutator O N) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hK : K ∈ overModules O (ℓ ^ 2)) :
    ∀ x ∈ K, ℓ • x ∈ O := by
  have h := relIndex_addL hK ℓ
  have hKst := isStable_of_mem_overModules hK
  have hl2 : ℓ ^ 2 ≠ 1 := by
    have := hℓ.two_le
    nlinarith
  have hKD := relIndex_addL_ne_one hK hl2
  have hDO : O.toAddSubgroup.relIndex (addL O ℓ K) = 1 := by
    obtain ⟨i, hi, hbi⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro_left _ h)
    interval_cases i
    · exact absurd (by simpa using hbi) hKD
    · exact absurd (by simpa using hbi)
        (relIndex_ne_prime c hℓ hcop (addL_le hK.1 ℓ) (isStable_addL hKst ℓ) hKst)
    · rw [hbi] at h
      exact (Nat.mul_eq_right (pow_ne_zero 2 hℓ.ne_zero)).mp h
  intro x hx
  have := (AddSubgroup.relIndex_eq_one.mp hDO)
    (AddSubgroup.mem_sup_right (mul_mem_rmul hx _) : x * (ℓ : ℍ[ℚ, c₁, 0, c₃]) ∈ addL O ℓ K)
  rwa [mul_natCast_eq] at this

/-! ## The lattice `ℓ⁻¹ O` and index `ℓ³` -/

/-- `ℓ⁻¹ ∈ B`. -/
noncomputable abbrev invQ (ℓ : ℕ) : ℍ[ℚ, c₁, 0, c₃] := (((ℓ : ℚ)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃])

theorem qnrd_natCast' (ℓ : ℕ) : qnrd (ℓ : ℍ[ℚ, c₁, 0, c₃]) = (ℓ : ℚ) ^ 2 := by
  rw [← QuaternionAlgebra.coe_natCast, qnrd_natCast]

theorem invQ_mul {ℓ : ℕ} (hℓ : ℓ ≠ 0) : (invQ ℓ : ℍ[ℚ, c₁, 0, c₃]) * (ℓ : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
  rw [← QuaternionAlgebra.coe_natCast, ← QuaternionAlgebra.coe_mul,
    inv_mul_cancel₀ (by exact_mod_cast hℓ), QuaternionAlgebra.coe_one]

theorem nsmul_eq_smul (x : ℍ[ℚ, c₁, 0, c₃]) (ℓ : ℕ) : ℓ • x = (ℓ : ℚ) • x :=
  (Nat.cast_smul_eq_nsmul ℚ ℓ x).symm

theorem mem_rmul_inv {ℓ : ℕ} (hℓ : ℓ ≠ 0) {A : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    {x : ℍ[ℚ, c₁, 0, c₃]} : x ∈ rmul A (invQ ℓ) ↔ ℓ • x ∈ A := by
  have hq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hx
    rw [QuaternionAlgebra.mul_coe_eq_smul, nsmul_eq_smul, smul_smul, mul_inv_cancel₀ hq, one_smul]
    exact hy
  · intro hx
    refine mem_rmul.mpr ⟨ℓ • x, hx, ?_⟩
    rw [QuaternionAlgebra.mul_coe_eq_smul, nsmul_eq_smul, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- **`[ℓ⁻¹ O : O] = ℓ⁴`.** -/
theorem relIndex_inv (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    O.toAddSubgroup.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ ^ 4 := by
  have h2 : qnrd (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
    rw [qnrd_natCast']
    exact pow_ne_zero 2 (by exact_mod_cast hℓ)
  have hmap := AddSubgroup.relIndex_map_map_of_injective O.toAddSubgroup
    (rmul O.toAddSubgroup (invQ ℓ)) (mulRight_injective h2)
  have e : (rmul O.toAddSubgroup (invQ ℓ)).map (AddMonoidHom.mulRight (ℓ : ℍ[ℚ, c₁, 0, c₃])) =
      O.toAddSubgroup := by
    rw [← rmul, rmul_rmul, invQ_mul hℓ, rmul_one]
  rw [e] at hmap
  have h20 : (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := fun h ↦ h2 (by rw [h]; simp [qnrd])
  have hidx := relIndex_rmul_glue hc₁ hc₃ Q Q h20 (by
    rw [hQ]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hz
    exact O.mul_mem hx (natCast_mem O ℓ))
  rw [hQ, mul_div_assoc, div_self Q.n_pos.ne', mul_one, qnrd_natCast'] at hidx
  rw [← hmap]
  have h16 : (((O.toAddSubgroup.map (AddMonoidHom.mulRight (ℓ : ℍ[ℚ, c₁, 0, c₃]))).relIndex
      O.toAddSubgroup : ℕ) : ℚ) = ((ℓ ^ 4 : ℕ) : ℚ) := by
    rw [hidx]; push_cast; ring
  exact_mod_cast h16

/-- **No `O`-stable over-lattice of index `ℓ³`** (`ℓ ∤ N`). -/
theorem overModules_cube (c : Commutator O N) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) : overModules O (ℓ ^ 3) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun K hK ↦ ?_
  have h := relIndex_addL hK ℓ
  have hKst := isStable_of_mem_overModules hK
  have hst := isStable_addL hKst ℓ
  have hl3 : ℓ ^ 3 ≠ 1 := by
    have := hℓ.two_le
    have : ℓ ^ 3 ≥ 2 ^ 3 := Nat.pow_le_pow_left this 3
    omega
  have hKD := relIndex_addL_ne_one hK hl3
  have no : ∀ {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}, A ≤ B → IsStable O A → IsStable O B →
      A.relIndex B ≠ ℓ := fun hAB hA hB ↦ relIndex_ne_prime c hℓ hcop hAB hA hB
  have hpos : ∀ i, 0 < ℓ ^ i := fun i ↦ pow_pos hℓ.pos i
  by_cases hDO : O.toAddSubgroup.relIndex (addL O ℓ K) = 1
  · have hKH : K ≤ rmul O.toAddSubgroup (invQ ℓ) := fun x hx ↦ (mem_rmul_inv hℓ.ne_zero).mpr (by
      have := (AddSubgroup.relIndex_eq_one.mp hDO)
        (AddSubgroup.mem_sup_right (mul_mem_rmul hx _) : x * (ℓ : ℍ[ℚ, c₁, 0, c₃]) ∈ addL O ℓ K)
      rwa [mul_natCast_eq] at this)
    have h4 := AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup K _ hK.1 hKH
    rw [hK.2.2, relIndex_inv hc₁ hc₃ Q hQ hℓ.ne_zero] at h4
    have : K.relIndex (rmul O.toAddSubgroup (invQ ℓ)) = ℓ :=
      Nat.eq_of_mul_eq_mul_left (hpos 3) (by rw [h4]; ring)
    exact no hKH hKst (rmul_left_mul (isStable_self O) _) this
  · obtain ⟨i, hi, hbi⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro_left _ h)
    interval_cases i
    · exact hKD (by simpa using hbi)
    · exact no (addL_le hK.1 ℓ) hst hKst (by simpa using hbi)
    · rw [hbi] at h
      have : O.toAddSubgroup.relIndex (addL O ℓ K) = ℓ :=
        Nat.eq_of_mul_eq_mul_right (hpos 2) (by rw [h]; ring)
      exact no le_sup_left (isStable_self O) hst this
    · rw [hbi] at h
      exact hDO ((Nat.mul_eq_right (hpos 3).ne').mp h)

/-! ## Index `ℓ²`: residues modulo `ℓ` -/

variable {ℓ : ℕ} [NeZero ℓ]

/-- `ℓ⁻¹ ∑ w_r b_r`. -/
noncomputable def fracC (ℓ : ℕ) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (w : Fin 4 → ℤ) :
    ℍ[ℚ, c₁, 0, c₃] :=
  (ℓ : ℚ)⁻¹ • ofCoord b w

/-- **The residues of `K` modulo `O`**: `v ∈ (ℤ/ℓ)⁴` with `ℓ⁻¹ ∑ v_r b_r ∈ K`. -/
def predK (ℓ : ℕ) [NeZero ℓ] (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    Set (Fin 4 → ZMod ℓ) :=
  {v | fracC ℓ b (fun r ↦ ((v r).val : ℤ)) ∈ K}

theorem natCast_ne : (ℓ : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ

theorem fracC_sub_mem (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {w w' : Fin 4 → ℤ}
    (h : ∀ r, (w r : ZMod ℓ) = w' r) : fracC ℓ b w - fracC ℓ b w' ∈ latt b := by
  have hk : ∀ r, ((w r : ℤ) : ℚ) - w' r = ℓ * (((w r - w' r) / ℓ : ℤ) : ℚ) := by
    intro r
    have hd : (ℓ : ℤ) ∣ w r - w' r :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (w' r) (w r) ℓ).mp (h r).symm
    rw [← Int.cast_sub, ← Int.cast_natCast, ← Int.cast_mul, Int.mul_ediv_cancel' hd]
  refine ⟨fun r ↦ (w r - w' r) / ℓ, ?_⟩
  simp only [fracC, ofCoord, ← Finset.sum_sub_distrib, ← sub_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [← mul_sub, hk r, ← mul_assoc, inv_mul_cancel₀ natCast_ne, one_mul]

theorem fracC_mem_iff (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) (w : Fin 4 → ℤ) :
    fracC ℓ b w ∈ K ↔ (fun r ↦ (w r : ZMod ℓ)) ∈ predK ℓ b K := by
  have hd := hOK (fracC_sub_mem (ℓ := ℓ) b (w := w) (w' := fun r ↦ ((w r : ZMod ℓ).val : ℤ))
    fun r ↦ by simp)
  show _ ↔ fracC ℓ b _ ∈ K
  constructor
  · intro hw
    have := K.sub_mem hw hd
    rwa [sub_sub_cancel] at this
  · intro hw
    have := K.add_mem hd hw
    rwa [sub_add_cancel] at this

theorem zero_mem_predK (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    (0 : Fin 4 → ZMod ℓ) ∈ predK ℓ b K := by
  show fracC ℓ b _ ∈ K
  simp [fracC, ofCoord]

theorem add_mem_predK (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) {u v : Fin 4 → ZMod ℓ} (hu : u ∈ predK ℓ b K) (hv : v ∈ predK ℓ b K) :
    u + v ∈ predK ℓ b K := by
  have h := K.add_mem hu hv
  have e : fracC ℓ b (fun r ↦ ((u r).val : ℤ)) + fracC ℓ b (fun r ↦ ((v r).val : ℤ)) =
      fracC ℓ b (fun r ↦ ((u r).val : ℤ) + (v r).val) := by
    simp only [fracC, ← smul_add]
    rw [← ofCoord_add]
    rfl
  rw [e, fracC_mem_iff b hOK] at h
  convert h using 1
  funext r
  simp

/-- Left multiplication by `b_i` on residues, from the structure constants `m`. -/
def mulV (ℓ : ℕ) (m : Fin 4 → Fin 4 → Fin 4 → ℤ) (i : Fin 4) (v : Fin 4 → ZMod ℓ) :
    Fin 4 → ZMod ℓ :=
  fun s ↦ ∑ r, ((m i r s : ℤ) : ZMod ℓ) * v r

omit [NeZero ℓ] in
theorem mul_fracC (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (m : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hm : ∀ i r, b i * b r = ofCoord b (m i r)) (i : Fin 4) (w : Fin 4 → ℤ) :
    b i * fracC ℓ b w = fracC ℓ b (fun s ↦ ∑ r, w r * m i r s) := by
  simp only [fracC, ofCoord, mul_smul_comm, Finset.mul_sum, hm, Finset.smul_sum, smul_smul,
    Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  ring

theorem mulV_mem_predK (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (m : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hm : ∀ i r, b i * b r = ofCoord b (m i r)) (hbO : ∀ i, b i ∈ O)
    {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hOK : latt b ≤ K) (hK : IsStable O K) (i : Fin 4)
    {v : Fin 4 → ZMod ℓ} (hv : v ∈ predK ℓ b K) : mulV ℓ m i v ∈ predK ℓ b K := by
  have h := hK (b i) (hbO i) _ hv
  rw [mul_fracC b m hm, fracC_mem_iff b hOK] at h
  convert h using 1
  funext s
  simp [mulV, mul_comm]

theorem eq_fracC_of_nsmul (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {x : ℍ[ℚ, c₁, 0, c₃]}
    (hx : ℓ • x ∈ latt b) : ∃ w, x = fracC ℓ b w := by
  obtain ⟨w, hw⟩ := hx
  refine ⟨w, ?_⟩
  rw [fracC, hw, nsmul_eq_smul, smul_smul, inv_mul_cancel₀ natCast_ne, one_smul]

/-- `K` is determined by its residues. -/
theorem eq_of_predK_eq (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K K' : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) (hOK' : latt b ≤ K') (hKH : ∀ x ∈ K, ℓ • x ∈ latt b)
    (hKH' : ∀ x ∈ K', ℓ • x ∈ latt b) (h : predK ℓ b K = predK ℓ b K') : K = K' := by
  ext x
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := eq_fracC_of_nsmul b (hKH x hx)
    rw [fracC_mem_iff b hOK] at hx
    rw [fracC_mem_iff b hOK', ← h]
    exact hx
  · intro hx
    obtain ⟨w, rfl⟩ := eq_fracC_of_nsmul b (hKH' x hx)
    rw [fracC_mem_iff b hOK'] at hx
    rw [fracC_mem_iff b hOK, h]
    exact hx

theorem le_of_predK_eq_zero (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) (hKH : ∀ x ∈ K, ℓ • x ∈ latt b) (h : predK ℓ b K = {0}) :
    K ≤ latt b := by
  intro x hx
  obtain ⟨w, rfl⟩ := eq_fracC_of_nsmul b (hKH x hx)
  rw [fracC_mem_iff b hOK, h, Set.mem_singleton_iff] at hx
  have := fracC_sub_mem (ℓ := ℓ) b (w := w) (w' := 0) fun r ↦ by simpa using congrFun hx r
  simpa [fracC, ofCoord] using this

theorem le_of_predK_eq_univ (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) (h : predK ℓ b K = Set.univ) {x : ℍ[ℚ, c₁, 0, c₃]}
    (hx : ℓ • x ∈ latt b) : x ∈ K := by
  obtain ⟨w, rfl⟩ := eq_fracC_of_nsmul b hx
  rw [fracC_mem_iff b hOK, h]
  trivial

/-! ## The closed residue sets -/

/-- `∑ e_i · b_i u` on residues. -/
def esum (ℓ : ℕ) (m : Fin 4 → Fin 4 → Fin 4 → ℤ) (e0 e1 e2 e3 : ZMod ℓ) (u : Fin 4 → ZMod ℓ) :
    Fin 4 → ZMod ℓ :=
  e0 • mulV ℓ m 0 u + e1 • mulV ℓ m 1 u + e2 • mulV ℓ m 2 u + e3 • mulV ℓ m 3 u

/-- The standard basis of `(ℤ/ℓ)⁴`. -/
def stdV (ℓ : ℕ) (r : Fin 4) : Fin 4 → ZMod ℓ := fun s ↦ if r = s then 1 else 0

/-- The check `gen` at one residue `u = (u0, u1, u2, u3)`: the closure of `u ≠ 0` contains the
plane `W k` through `u` (its generators), or the standard basis. -/
abbrev GenAt (ℓ : ℕ) (m : Fin 4 → Fin 4 → Fin 4 → ℤ) {n : ℕ} (W : Fin n → Finset (Fin 4 → ZMod ℓ))
    (g : Fin n → Fin 2 → Fin 4 → ZMod ℓ) (u0 u1 u2 u3 : ZMod ℓ) : Prop :=
  ![u0, u1, u2, u3] ≠ 0 →
    (∃ k, ![u0, u1, u2, u3] ∈ W k ∧
      ∀ t, ∃ e0 e1 e2 e3 : ZMod ℓ, g k t = esum ℓ m e0 e1 e2 e3 ![u0, u1, u2, u3]) ∨
    ∀ r, ∃ e0 e1 e2 e3 : ZMod ℓ, stdV ℓ r = esum ℓ m e0 e1 e2 e3 ![u0, u1, u2, u3]

/-- **Residue data** for `O/ℓO`: the residue sets closed under `+` and the `b_i` are `0`,
`ℓ + 1` planes `W k = ⟨g k 0, g k 1⟩`, and everything (the left ideals of `M₂(𝔽_ℓ)`). The
fields are finite checks: `gen` says that the closure of `u ≠ 0` contains the plane through `u`,
or the standard basis; `basis` says two distinct planes span. -/
structure ResidueData (ℓ : ℕ) [NeZero ℓ] (m : Fin 4 → Fin 4 → Fin 4 → ℤ) where
  W : Fin (ℓ + 1) → Finset (Fin 4 → ZMod ℓ)
  g : Fin (ℓ + 1) → Fin 2 → Fin 4 → ZMod ℓ
  zero_mem : ∀ k, (0 : Fin 4 → ZMod ℓ) ∈ W k
  plane : ∀ k, ∀ w ∈ W k, ∃ x y : ZMod ℓ, w = x • g k 0 + y • g k 1
  gen : ∀ u0 u1 u2 u3 : ZMod ℓ, GenAt ℓ m W g u0 u1 u2 u3
  basis : ∀ k k', k < k' → ∀ r, ∃ x y z t : ZMod ℓ,
    stdV ℓ r = x • g k 0 + y • g k 1 + (z • g k' 0 + t • g k' 1)

omit [NeZero ℓ] in
theorem eq_vec (u : Fin 4 → ZMod ℓ) : u = ![u 0, u 1, u 2, u 3] := by
  funext s
  fin_cases s <;> rfl

theorem classify {m : Fin 4 → Fin 4 → Fin 4 → ℤ} (D : ResidueData ℓ m)
    {P : Set (Fin 4 → ZMod ℓ)} (h0 : 0 ∈ P) (hadd : ∀ u ∈ P, ∀ v ∈ P, u + v ∈ P)
    (hmul : ∀ i, ∀ v ∈ P, mulV ℓ m i v ∈ P) :
    P = {0} ∨ P = Set.univ ∨ ∃ k, P = (D.W k : Set (Fin 4 → ZMod ℓ)) := by
  have hnsmul : ∀ (n : ℕ) (v : Fin 4 → ZMod ℓ), v ∈ P → n • v ∈ P := by
    intro n v hv
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [succ_nsmul]; exact hadd _ ih _ hv
  have hsmul : ∀ (e : ZMod ℓ) (v : Fin 4 → ZMod ℓ), v ∈ P → e • v ∈ P := by
    intro e v hv
    rw [← ZMod.natCast_zmod_val e, Nat.cast_smul_eq_nsmul]
    exact hnsmul _ _ hv
  have hesum : ∀ e0 e1 e2 e3 u, u ∈ P → esum ℓ m e0 e1 e2 e3 u ∈ P := fun e0 e1 e2 e3 u hu ↦
    hadd _ (hadd _ (hadd _ (hsmul _ _ (hmul 0 u hu)) _ (hsmul _ _ (hmul 1 u hu))) _
      (hsmul _ _ (hmul 2 u hu))) _ (hsmul _ _ (hmul 3 u hu))
  have hcomb : ∀ x y a b, a ∈ P → b ∈ P → x • a + y • b ∈ P := fun x y a b ha hb ↦
    hadd _ (hsmul x a ha) _ (hsmul y b hb)
  have hplane : ∀ k, D.g k 0 ∈ P → D.g k 1 ∈ P → (D.W k : Set (Fin 4 → ZMod ℓ)) ⊆ P := by
    intro k h0' h1' w hw
    obtain ⟨x, y, rfl⟩ := D.plane k w hw
    exact hcomb x y _ _ h0' h1'
  have hstd : (∀ r, stdV ℓ r ∈ P) → P = Set.univ := by
    intro hr
    refine Set.eq_univ_of_forall fun w ↦ ?_
    have e : w = w 0 • stdV ℓ 0 + w 1 • stdV ℓ 1 + (w 2 • stdV ℓ 2 + w 3 • stdV ℓ 3) := by
      funext s
      fin_cases s <;> simp [stdV]
    rw [e]
    exact hadd _ (hcomb _ _ _ _ (hr 0) (hr 1)) _ (hcomb _ _ _ _ (hr 2) (hr 3))
  have htwo : ∀ k k', k ≠ k' → (D.W k : Set (Fin 4 → ZMod ℓ)) ⊆ P →
      (D.W k' : Set (Fin 4 → ZMod ℓ)) ⊆ P → D.g k 0 ∈ P → D.g k 1 ∈ P → D.g k' 0 ∈ P →
      D.g k' 1 ∈ P → P = Set.univ := by
    intro k k' hkk _ _ a0 a1 b0 b1
    refine hstd fun r ↦ ?_
    rcases lt_or_gt_of_ne hkk with hlt | hlt
    · obtain ⟨x, y, z, t, e⟩ := D.basis k k' hlt r
      rw [e]
      exact hadd _ (hcomb _ _ _ _ a0 a1) _ (hcomb _ _ _ _ b0 b1)
    · obtain ⟨x, y, z, t, e⟩ := D.basis k' k hlt r
      rw [e]
      exact hadd _ (hcomb _ _ _ _ b0 b1) _ (hcomb _ _ _ _ a0 a1)
  have hgen : ∀ u ∈ P, u ≠ 0 →
      P = Set.univ ∨ ∃ k, u ∈ D.W k ∧ D.g k 0 ∈ P ∧ D.g k 1 ∈ P := by
    intro u hu hu0
    rw [eq_vec u] at hu hu0 ⊢
    rcases D.gen _ _ _ _ hu0 with ⟨k, huk, hk⟩ | hall
    · refine Or.inr ⟨k, huk, ?_, ?_⟩
      · obtain ⟨e0, e1, e2, e3, he⟩ := hk 0
        rw [he]; exact hesum _ _ _ _ _ hu
      · obtain ⟨e0, e1, e2, e3, he⟩ := hk 1
        rw [he]; exact hesum _ _ _ _ _ hu
    · refine Or.inl (hstd fun r ↦ ?_)
      obtain ⟨e0, e1, e2, e3, he⟩ := hall r
      rw [he]
      exact hesum _ _ _ _ _ hu
  by_cases hP : P ⊆ {0}
  · exact Or.inl (Set.Subset.antisymm hP (Set.singleton_subset_iff.mpr h0))
  obtain ⟨u, hu, hu0⟩ := Set.not_subset.mp hP
  rcases hgen u hu hu0 with hU | ⟨k, -, hk0, hk1⟩
  · exact Or.inr (Or.inl hU)
  have hWk := hplane k hk0 hk1
  by_cases hPk : P ⊆ (D.W k : Set (Fin 4 → ZMod ℓ))
  · exact Or.inr (Or.inr ⟨k, Set.Subset.antisymm hPk hWk⟩)
  obtain ⟨v, hv, hvk⟩ := Set.not_subset.mp hPk
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hvk (D.zero_mem k)
  rcases hgen v hv hv0 with hU | ⟨k', hvk', hk0', hk1'⟩
  · exact Or.inr (Or.inl hU)
  have hkk : k ≠ k' := by
    rintro rfl
    exact hvk hvk'
  exact Or.inr (Or.inl (htwo k k' hkk hWk (hplane k' hk0' hk1') hk0 hk1 hk0' hk1'))

/-- **At most `ℓ + 1` `O`-stable over-lattices of index `ℓ²`** (`ℓ ∤ N`, `O/ℓO` as in `D`). -/
theorem encard_overModules_sq (c : Commutator O N) (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃])
    (hb : latt b = O.toAddSubgroup) (m : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hm : ∀ i r, b i * b r = ofCoord b (m i r)) (D : ResidueData ℓ m) :
    (overModules O (ℓ ^ 2)).encard ≤ ℓ + 1 := by
  have hbO : ∀ i, b i ∈ O := fun i ↦ by
    have := basis_mem_latt b i
    rw [hb] at this
    exact this
  have hOK : ∀ {K}, K ∈ overModules O (ℓ ^ 2) → latt b ≤ K := fun hK ↦ by rw [hb]; exact hK.1
  have hKH : ∀ {K}, K ∈ overModules O (ℓ ^ 2) → ∀ x ∈ K, ℓ • x ∈ latt b := fun hK x hx ↦ by
    rw [hb]; exact nsmul_mem_of_sq c hℓ hcop hK x hx
  have hmaps : Set.MapsTo (predK ℓ b) (overModules O (ℓ ^ 2))
      (Set.range fun k ↦ (D.W k : Set (Fin 4 → ZMod ℓ))) := by
    intro K hK
    rcases classify D (zero_mem_predK b K) (fun u hu v hv ↦ add_mem_predK b (hOK hK) hu hv)
      (fun i v hv ↦ mulV_mem_predK b m hm hbO (hOK hK) (isStable_of_mem_overModules hK) i hv)
      with h | h | ⟨k, h⟩
    · exfalso
      have hle := le_of_predK_eq_zero b (hOK hK) (hKH hK) h
      rw [hb] at hle
      have := hK.2.2
      rw [AddSubgroup.relIndex_eq_one.mpr hle] at this
      have h2 := hℓ.two_le
      nlinarith
    · exfalso
      have hH : K = rmul O.toAddSubgroup (invQ ℓ) := by
        refine le_antisymm (fun x hx ↦ (mem_rmul_inv hℓ.ne_zero).mpr ?_) (fun x hx ↦ ?_)
        · have := hKH hK x hx
          rwa [hb] at this
        · refine le_of_predK_eq_univ b (hOK hK) h ?_
          rw [hb]
          exact (mem_rmul_inv hℓ.ne_zero).mp hx
      have := hK.2.2
      rw [hH, relIndex_inv hc₁ hc₃ Q hQ hℓ.ne_zero] at this
      have h2 := hℓ.two_le
      have : ℓ ^ 2 < ℓ ^ 4 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      omega
    · exact ⟨k, h.symm⟩
  have hinj : Set.InjOn (predK ℓ b) (overModules O (ℓ ^ 2)) := fun K hK K' hK' h ↦
    eq_of_predK_eq b (hOK hK) (hOK hK') (hKH hK) (hKH hK') h
  refine (Set.encard_le_encard_of_injOn hmaps hinj).trans ?_
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  simp

end TauTrack.MassFormula
