import TauTrack.MassFormula.Minkowski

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
  `overModules_one`: `K = O` at `T = 1`; `two_smul_mem_of_four`: at `T = 4` and `ℓ = 2`,
  `2K ⊆ O`; `overModules_eight`: there is none at `T = 8`.

At a maximal order of `B_{p,∞}` one may take `c` with `nrd c = p` (the commutators generate the
two-sided ideal of norm `p`), so these hold for every `ℓ ≠ p`. This is the elementary shadow of
`O ⊗ 𝔽_ℓ ≅ M₂(𝔽_ℓ)`: its simple modules have order `ℓ²`.

Classical (recalled): Eichler (1955); Voight, *Quaternion Algebras*, §17.4 and §42.2 (local
principality). No novelty is claimed.
-/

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

/-- `O + 2K`. -/
def addTwo (O : Subring ℍ[ℚ, c₁, 0, c₃]) (K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  O.toAddSubgroup ⊔ rmul K 2

theorem mul_two_eq (x : ℍ[ℚ, c₁, 0, c₃]) : x * 2 = 2 • x := by
  rw [mul_two, two_nsmul]

theorem isStable_addTwo {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hK : IsStable O K) :
    IsStable O (addTwo O K) := by
  intro o ho z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hz
  obtain ⟨k, hk, rfl⟩ := mem_rmul.mp hv
  rw [mul_add, ← mul_assoc]
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (O.mul_mem ho hu))
    (AddSubgroup.mem_sup_right (mul_mem_rmul (hK o ho k hk) 2))

theorem addTwo_le {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hOK : O.toAddSubgroup ≤ K) :
    addTwo O K ≤ K := by
  refine sup_le hOK fun z hz ↦ ?_
  obtain ⟨k, hk, rfl⟩ := mem_rmul.mp hz
  rw [mul_two_eq]
  exact K.nsmul_mem hk 2

/-- If `K ⊆ O + 2K` and `8K ⊆ O`, then `K ⊆ O`. -/
theorem le_of_le_addTwo {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hle : K ≤ addTwo O K)
    (h8 : ∀ x ∈ K, 8 • x ∈ O) : K ≤ O.toAddSubgroup := by
  have step : ∀ j : ℕ, ∀ x ∈ K, ∃ u ∈ O, ∃ k ∈ K, x = u + 2 ^ j • k := by
    intro j
    induction j with
    | zero => exact fun x hx ↦ ⟨0, O.zero_mem, x, hx, by simp⟩
    | succ j ih =>
      intro x hx
      obtain ⟨u, hu, k, hk, rfl⟩ := ih x hx
      obtain ⟨u', hu', v, hv, hkv⟩ := AddSubgroup.mem_sup.mp (hle hk)
      obtain ⟨k', hk', rfl⟩ := mem_rmul.mp hv
      refine ⟨u + 2 ^ j • u', O.add_mem hu (O.toAddSubgroup.nsmul_mem hu' _), k', hk', ?_⟩
      rw [← hkv, mul_two_eq, smul_add, smul_smul, ← pow_succ, add_assoc]
  intro x hx
  obtain ⟨u, hu, k, hk, rfl⟩ := step 3 x hx
  exact O.add_mem hu (by simpa using h8 k hk)

theorem nsmul_mem_of_mem_overModules {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {T : ℕ}
    (hK : K ∈ overModules O T) {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ∈ K) : T • x ∈ O := by
  have := AddSubgroup.nsmul_relIndex_mem O.toAddSubgroup hx
  rwa [hK.2.2] at this

theorem relIndex_addTwo {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {T : ℕ} (hK : K ∈ overModules O T) :
    O.toAddSubgroup.relIndex (addTwo O K) * (addTwo O K).relIndex K = T := by
  have h1 : O.toAddSubgroup ≤ addTwo O K := le_sup_left
  exact (AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup (addTwo O K) K h1
    (addTwo_le hK.1)).trans hK.2.2

/-- **Index four, `ℓ = 2`**: `2K ⊆ O`. -/
theorem two_smul_mem_of_four (c : Commutator O N) (hcop : IsCoprime N 2)
    {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hK : K ∈ overModules O 4) :
    ∀ x ∈ K, 2 • x ∈ O := by
  have h4 := relIndex_addTwo hK
  have hKD : (addTwo O K).relIndex K ≠ 1 := by
    intro h1
    have hle := le_of_le_addTwo (AddSubgroup.relIndex_eq_one.mp h1) fun x hx ↦ by
      have := nsmul_mem_of_mem_overModules hK hx
      have e : 8 • x = 2 • (4 • x) := by rw [smul_smul]; norm_num
      rw [e]
      exact O.toAddSubgroup.nsmul_mem this 2
    have := hK.2.2
    rw [AddSubgroup.relIndex_eq_one.mpr hle] at this
    norm_num at this
  have hDO : O.toAddSubgroup.relIndex (addTwo O K) = 1 := by
    by_contra hne
    have hdvd : (addTwo O K).relIndex K ∣ 4 := Dvd.intro_left _ h4
    have hdvd' : O.toAddSubgroup.relIndex (addTwo O K) ∣ 4 := Dvd.intro _ h4
    have hst := isStable_addTwo (isStable_of_mem_overModules hK)
    -- both factors are `2`
    have hK2 : (addTwo O K).relIndex K = 2 := by
      have : (addTwo O K).relIndex K ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
      have h' : O.toAddSubgroup.relIndex (addTwo O K) ∈ Nat.divisors 4 :=
        Nat.mem_divisors.mpr ⟨hdvd', by norm_num⟩
      rw [show Nat.divisors 4 = {1, 2, 4} by decide] at this h'
      simp only [Finset.mem_insert, Finset.mem_singleton] at this h'
      rcases this with h | h | h
      · exact absurd h hKD
      · exact h
      · rw [h] at h4
        rcases h' with h'' | h'' | h'' <;> rw [h''] at h4 hne <;> simp_all
    have := sq_dvd_relIndex c (addTwo_le hK.1) hst (isStable_of_mem_overModules hK) Nat.prime_two
      hcop (by rw [hK2]) (by rw [hK2]; norm_num)
    rw [hK2] at this
    norm_num at this
  intro x hx
  have hle := AddSubgroup.relIndex_eq_one.mp hDO
  have := hle (AddSubgroup.mem_sup_right (mul_mem_rmul hx 2) : x * 2 ∈ addTwo O K)
  rwa [mul_two_eq] at this

/-! ## The half lattice `½ O` and index eight -/

/-- `½ ∈ B`. -/
noncomputable abbrev halfQ : ℍ[ℚ, c₁, 0, c₃] := (((2 : ℚ)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃])

theorem two_eq_coe : (2 : ℍ[ℚ, c₁, 0, c₃]) = (((2 : ℚ)) : ℍ[ℚ, c₁, 0, c₃]) := by
  ext <;> simp

theorem qnrd_two : qnrd (2 : ℍ[ℚ, c₁, 0, c₃]) = 4 := by
  rw [two_eq_coe]
  simp only [qnrd, QuaternionAlgebra.re_coe, QuaternionAlgebra.imI_coe, QuaternionAlgebra.imJ_coe,
    QuaternionAlgebra.imK_coe]
  norm_num

theorem halfQ_mul_two : (halfQ : ℍ[ℚ, c₁, 0, c₃]) * 2 = 1 := by
  rw [two_eq_coe, ← QuaternionAlgebra.coe_mul, inv_mul_cancel₀ two_ne_zero,
    QuaternionAlgebra.coe_one]

theorem two_nsmul_eq (x : ℍ[ℚ, c₁, 0, c₃]) : 2 • x = (2 : ℚ) • x := by
  rw [two_nsmul, two_smul]

theorem mem_rmul_half {A : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {x : ℍ[ℚ, c₁, 0, c₃]} :
    x ∈ rmul A halfQ ↔ 2 • x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hx
    rw [QuaternionAlgebra.mul_coe_eq_smul, two_nsmul_eq, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul]
    exact hy
  · intro hx
    refine mem_rmul.mpr ⟨2 • x, hx, ?_⟩
    rw [QuaternionAlgebra.mul_coe_eq_smul, two_nsmul_eq, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **`[½ O : O] = 16`.** -/
theorem relIndex_half (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) :
    O.toAddSubgroup.relIndex (rmul O.toAddSubgroup halfQ) = 16 := by
  have h2 : qnrd (2 : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by rw [qnrd_two]; norm_num
  have hmap := AddSubgroup.relIndex_map_map_of_injective O.toAddSubgroup
    (rmul O.toAddSubgroup halfQ) (mulRight_injective h2)
  have e : (rmul O.toAddSubgroup halfQ).map (AddMonoidHom.mulRight 2) = O.toAddSubgroup := by
    rw [← rmul, rmul_rmul, halfQ_mul_two, rmul_one]
  rw [e] at hmap
  have h20 : (2 : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := fun h ↦ h2 (by rw [h]; simp [qnrd])
  have hidx := relIndex_rmul_glue hc₁ hc₃ Q Q (α := 2) h20 (by
    rw [hQ]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hz
    exact O.mul_mem hx (by rw [← one_add_one_eq_two]; exact O.add_mem O.one_mem O.one_mem))
  rw [hQ, mul_div_assoc, div_self Q.n_pos.ne', mul_one, qnrd_two] at hidx
  rw [← hmap]
  have h16 : (((O.toAddSubgroup.map (AddMonoidHom.mulRight 2)).relIndex O.toAddSubgroup : ℕ) :
      ℚ) = ((16 : ℕ) : ℚ) := by
    rw [hidx]; norm_num
  exact_mod_cast h16

/-- **No `O`-stable over-lattice of index `8`** (`2 ∤ N`). -/
theorem overModules_eight (c : Commutator O N) (hcop : IsCoprime N 2) (hc₁ : c₁ < 0)
    (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃) (hQ : latt Q.b = O.toAddSubgroup) :
    overModules O 8 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun K hK ↦ ?_
  have h8 := relIndex_addTwo hK
  have hKst := isStable_of_mem_overModules hK
  have hst := isStable_addTwo hKst
  have no2 : ∀ {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}, A ≤ B → IsStable O A → IsStable O B →
      A.relIndex B ≠ 2 := fun hAB hA hB h2 ↦ by
    have := sq_dvd_relIndex c hAB hA hB Nat.prime_two (by exact_mod_cast hcop) (by rw [h2])
      (by rw [h2]; norm_num)
    rw [h2] at this
    norm_num at this
  have hKD : (addTwo O K).relIndex K ≠ 1 := by
    intro h1
    have hle := le_of_le_addTwo (AddSubgroup.relIndex_eq_one.mp h1) fun x hx ↦
      nsmul_mem_of_mem_overModules hK hx
    have := hK.2.2
    rw [AddSubgroup.relIndex_eq_one.mpr hle] at this
    norm_num at this
  by_cases hDO : O.toAddSubgroup.relIndex (addTwo O K) = 1
  · have hKH : K ≤ rmul O.toAddSubgroup halfQ := fun x hx ↦ mem_rmul_half.mpr (by
      have := (AddSubgroup.relIndex_eq_one.mp hDO)
        (AddSubgroup.mem_sup_right (mul_mem_rmul hx 2) : x * 2 ∈ addTwo O K)
      rwa [mul_two_eq] at this)
    have h16 := relIndex_half hc₁ hc₃ Q hQ
    have := AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup K _ hK.1 hKH
    rw [hK.2.2, h16] at this
    exact no2 hKH hKst (rmul_left_mul (isStable_self O) halfQ) (by omega)
  · have h1 : O.toAddSubgroup ≤ addTwo O K := le_sup_left
    generalize ha : O.toAddSubgroup.relIndex (addTwo O K) = a at h8 hDO
    generalize hb : (addTwo O K).relIndex K = b at h8 hKD
    have : a = 2 ∨ b = 2 := by
      have : a ≤ 8 := Nat.le_of_dvd (by norm_num) (Dvd.intro _ h8)
      interval_cases a <;> omega
    rcases this with h | h
    · exact no2 h1 (isStable_self O) hst (ha.trans h)
    · exact no2 (addTwo_le hK.1) hst hKst (hb.trans h)

/-! ## Index four: residues modulo 2 -/

/-- `½ ∑ w_r b_r`. -/
noncomputable def halfC (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (w : Fin 4 → ℤ) : ℍ[ℚ, c₁, 0, c₃] :=
  (2 : ℚ)⁻¹ • ofCoord b w

/-- **The residues of `K` modulo `O`**: `v ∈ (ℤ/2)⁴` with `½ ∑ v_r b_r ∈ K`. -/
def predK (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    Set (Fin 4 → ZMod 2) :=
  {v | halfC b (fun r ↦ ((v r).val : ℤ)) ∈ K}

theorem halfC_sub_mem (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {w w' : Fin 4 → ℤ}
    (h : ∀ r, (w r : ZMod 2) = w' r) : halfC b w - halfC b w' ∈ latt b := by
  have hk : ∀ r, ((w r : ℤ) : ℚ) - w' r = 2 * (((w r - w' r) / 2 : ℤ) : ℚ) := by
    intro r
    have hd : (2 : ℤ) ∣ w r - w' r := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub (w' r) (w r) 2).mp (h r).symm
      exact_mod_cast this
    rw [← Int.cast_sub, ← Int.cast_ofNat, ← Int.cast_mul, Int.mul_ediv_cancel' hd]
  refine ⟨fun r ↦ (w r - w' r) / 2, ?_⟩
  simp only [halfC, ofCoord, ← Finset.sum_sub_distrib, ← sub_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [← mul_sub, hk r, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

theorem halfC_mem_iff (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) (w : Fin 4 → ℤ) :
    halfC b w ∈ K ↔ (fun r ↦ (w r : ZMod 2)) ∈ predK b K := by
  have hd := hOK (halfC_sub_mem b (w := w) (w' := fun r ↦ ((w r : ZMod 2).val : ℤ))
    fun r ↦ by simp)
  show _ ↔ halfC b _ ∈ K
  constructor
  · intro hw
    have := K.sub_mem hw hd
    rwa [sub_sub_cancel] at this
  · intro hw
    have := K.add_mem hd hw
    rwa [sub_add_cancel] at this

theorem zero_mem_predK (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    (0 : Fin 4 → ZMod 2) ∈ predK b K := by
  show halfC b _ ∈ K
  simp [halfC, ofCoord]

theorem add_mem_predK (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) {u v : Fin 4 → ZMod 2} (hu : u ∈ predK b K) (hv : v ∈ predK b K) :
    u + v ∈ predK b K := by
  have h := K.add_mem hu hv
  have e : halfC b (fun r ↦ ((u r).val : ℤ)) + halfC b (fun r ↦ ((v r).val : ℤ)) =
      halfC b (fun r ↦ ((u r).val : ℤ) + (v r).val) := by
    simp only [halfC, ← smul_add]
    rw [← ofCoord_add]
    rfl
  rw [e, halfC_mem_iff b hOK] at h
  convert h using 1
  funext r
  simp

/-- Left multiplication by `b_i` on residues, from the structure constants `m`. -/
def mulV (m : Fin 4 → Fin 4 → Fin 4 → ℤ) (i : Fin 4) (v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  fun s ↦ ∑ r, ((m i r s : ℤ) : ZMod 2) * v r

theorem mul_halfC (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (m : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hm : ∀ i r, b i * b r = ofCoord b (m i r)) (i : Fin 4) (w : Fin 4 → ℤ) :
    b i * halfC b w = halfC b (fun s ↦ ∑ r, w r * m i r s) := by
  simp only [halfC, ofCoord, mul_smul_comm, Finset.mul_sum, hm, Finset.smul_sum, smul_smul,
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
    {v : Fin 4 → ZMod 2} (hv : v ∈ predK b K) : mulV m i v ∈ predK b K := by
  have h := hK (b i) (hbO i) _ hv
  rw [mul_halfC b m hm, halfC_mem_iff b hOK] at h
  convert h using 1
  funext s
  simp [mulV, mul_comm]

/-- `K` is determined by its residues. -/
theorem eq_of_predK_eq (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K K' : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) (hOK' : latt b ≤ K') (hKH : ∀ x ∈ K, 2 • x ∈ latt b)
    (hKH' : ∀ x ∈ K', 2 • x ∈ latt b) (h : predK b K = predK b K') : K = K' := by
  have key : ∀ x, 2 • x ∈ latt b → ∃ w, x = halfC b w := by
    rintro x ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [halfC, hw, two_nsmul_eq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  ext x
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := key x (hKH x hx)
    rw [halfC_mem_iff b hOK] at hx
    rw [halfC_mem_iff b hOK', ← h]
    exact hx
  · intro hx
    obtain ⟨w, rfl⟩ := key x (hKH' x hx)
    rw [halfC_mem_iff b hOK'] at hx
    rw [halfC_mem_iff b hOK, h]
    exact hx

theorem le_of_predK_eq_zero (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) (hKH : ∀ x ∈ K, 2 • x ∈ latt b) (h : predK b K = {0}) : K ≤ latt b := by
  intro x hx
  obtain ⟨w, hw⟩ := hKH x hx
  have hx' : x = halfC b w := by
    rw [halfC, hw, two_nsmul_eq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hx'] at hx ⊢
  rw [halfC_mem_iff b hOK, h, Set.mem_singleton_iff] at hx
  have := halfC_sub_mem b (w := w) (w' := 0) fun r ↦ by simpa using congrFun hx r
  simpa [halfC, ofCoord] using this

theorem le_of_predK_eq_univ (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hOK : latt b ≤ K) (h : predK b K = Set.univ) {x : ℍ[ℚ, c₁, 0, c₃]} (hx : 2 • x ∈ latt b) :
    x ∈ K := by
  obtain ⟨w, hw⟩ := hx
  have hx' : x = halfC b w := by
    rw [halfC, hw, two_nsmul_eq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hx', halfC_mem_iff b hOK, h]
  trivial

/-! ## The closed residue sets -/

/-- `∑ e_i · b_i u` on residues. -/
def esum (m : Fin 4 → Fin 4 → Fin 4 → ℤ) (e : Fin 4 → ZMod 2) (u : Fin 4 → ZMod 2) :
    Fin 4 → ZMod 2 :=
  e 0 • mulV m 0 u + e 1 • mulV m 1 u + e 2 • mulV m 2 u + e 3 • mulV m 3 u

/-- **Residue data**: the residue sets closed under `+` and the `b_i` are `0`, three planes
`W k`, and everything (the left ideals of `O/2O ≅ M₂(𝔽₂)`). Each field is a finite check. -/
structure ResidueData (m : Fin 4 → Fin 4 → Fin 4 → ℤ) where
  W : Fin 3 → Finset (Fin 4 → ZMod 2)
  zero_mem : ∀ k, (0 : Fin 4 → ZMod 2) ∈ W k
  gen : ∀ u : Fin 4 → ZMod 2, u ≠ 0 →
    (∃ k, u ∈ W k ∧ ∀ w ∈ W k, ∃ e : Fin 4 → ZMod 2, w = esum m e u) ∨
      ∀ w : Fin 4 → ZMod 2, ∃ e : Fin 4 → ZMod 2, w = esum m e u
  span : ∀ k k', k ≠ k' → ∀ w : Fin 4 → ZMod 2, ∃ a ∈ W k, ∃ b ∈ W k', w = a + b

theorem classify {m : Fin 4 → Fin 4 → Fin 4 → ℤ} (D : ResidueData m)
    {P : Set (Fin 4 → ZMod 2)} (h0 : 0 ∈ P) (hadd : ∀ u ∈ P, ∀ v ∈ P, u + v ∈ P)
    (hmul : ∀ i, ∀ v ∈ P, mulV m i v ∈ P) :
    P = {0} ∨ P = Set.univ ∨ ∃ k, P = (D.W k : Set (Fin 4 → ZMod 2)) := by
  have hsmul : ∀ (e : ZMod 2) (v : Fin 4 → ZMod 2), v ∈ P → e • v ∈ P := by
    intro e v hv
    have he : e = 0 ∨ e = 1 := by revert e; decide
    rcases he with rfl | rfl
    · simpa using h0
    · simpa using hv
  have hesum : ∀ e u, u ∈ P → esum m e u ∈ P := fun e u hu ↦
    hadd _ (hadd _ (hadd _ (hsmul _ _ (hmul 0 u hu)) _ (hsmul _ _ (hmul 1 u hu))) _
      (hsmul _ _ (hmul 2 u hu))) _ (hsmul _ _ (hmul 3 u hu))
  have hgen : ∀ u ∈ P, u ≠ 0 →
      P = Set.univ ∨ ∃ k, u ∈ D.W k ∧ (D.W k : Set (Fin 4 → ZMod 2)) ⊆ P := by
    intro u hu hu0
    rcases D.gen u hu0 with ⟨k, huk, hk⟩ | hall
    · refine Or.inr ⟨k, huk, fun w hw ↦ ?_⟩
      obtain ⟨e, rfl⟩ := hk w hw
      exact hesum e u hu
    · refine Or.inl (Set.eq_univ_of_forall fun w ↦ ?_)
      obtain ⟨e, rfl⟩ := hall w
      exact hesum e u hu
  by_cases hP : P ⊆ {0}
  · exact Or.inl (Set.Subset.antisymm hP (Set.singleton_subset_iff.mpr h0))
  obtain ⟨u, hu, hu0⟩ := Set.not_subset.mp hP
  rcases hgen u hu hu0 with hU | ⟨k, -, hWk⟩
  · exact Or.inr (Or.inl hU)
  by_cases hPk : P ⊆ (D.W k : Set (Fin 4 → ZMod 2))
  · exact Or.inr (Or.inr ⟨k, Set.Subset.antisymm hPk hWk⟩)
  obtain ⟨v, hv, hvk⟩ := Set.not_subset.mp hPk
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hvk (D.zero_mem k)
  rcases hgen v hv hv0 with hU | ⟨k', hvk', hWk'⟩
  · exact Or.inr (Or.inl hU)
  have hkk : k ≠ k' := by
    rintro rfl
    exact hvk hvk'
  refine Or.inr (Or.inl (Set.eq_univ_of_forall fun w ↦ ?_))
  obtain ⟨a, ha, b, hb, rfl⟩ := D.span k k' hkk w
  exact hadd a (hWk ha) b (hWk' hb)

/-- **At most three `O`-stable over-lattices of index `4`** (`2 ∤ N`, `O/2O` as in `D`). -/
theorem encard_overModules_four (c : Commutator O N) (hcop : IsCoprime N 2) (hc₁ : c₁ < 0)
    (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃) (hQ : latt Q.b = O.toAddSubgroup)
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : latt b = O.toAddSubgroup)
    (m : Fin 4 → Fin 4 → Fin 4 → ℤ) (hm : ∀ i r, b i * b r = ofCoord b (m i r))
    (D : ResidueData m) : (overModules O 4).encard ≤ 3 := by
  have hbO : ∀ i, b i ∈ O := fun i ↦ by
    have := basis_mem_latt b i
    rw [hb] at this
    exact this
  have hOK : ∀ {K}, K ∈ overModules O 4 → latt b ≤ K := fun hK ↦ by rw [hb]; exact hK.1
  have hKH : ∀ {K}, K ∈ overModules O 4 → ∀ x ∈ K, 2 • x ∈ latt b := fun hK x hx ↦ by
    rw [hb]; exact two_smul_mem_of_four c hcop hK x hx
  have hmaps : Set.MapsTo (predK b) (overModules O 4)
      (Set.range fun k ↦ (D.W k : Set (Fin 4 → ZMod 2))) := by
    intro K hK
    rcases classify D (zero_mem_predK b K) (fun u hu v hv ↦ add_mem_predK b (hOK hK) hu hv)
      (fun i v hv ↦ mulV_mem_predK b m hm hbO (hOK hK) (isStable_of_mem_overModules hK) i hv)
      with h | h | ⟨k, h⟩
    · exfalso
      have hle := le_of_predK_eq_zero b (hOK hK) (hKH hK) h
      rw [hb] at hle
      have := hK.2.2
      rw [AddSubgroup.relIndex_eq_one.mpr hle] at this
      norm_num at this
    · exfalso
      have hH : K = rmul O.toAddSubgroup halfQ := by
        refine le_antisymm (fun x hx ↦ mem_rmul_half.mpr ?_) (fun x hx ↦ ?_)
        · have := hKH hK x hx
          rwa [hb] at this
        · refine le_of_predK_eq_univ b (hOK hK) h ?_
          rw [hb]
          exact mem_rmul_half.mp hx
      have := hK.2.2
      rw [hH, relIndex_half hc₁ hc₃ Q hQ] at this
      norm_num at this
    · exact ⟨k, h.symm⟩
  have hinj : Set.InjOn (predK b) (overModules O 4) := fun K hK K' hK' h ↦
    eq_of_predK_eq b (hOK hK) (hOK hK') (hKH hK) (hKH hK') h
  refine (Set.encard_le_encard_of_injOn hmaps hinj).trans ?_
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  simp

end TauTrack.MassFormula
