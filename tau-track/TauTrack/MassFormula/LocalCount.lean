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

end TauTrack.MassFormula
