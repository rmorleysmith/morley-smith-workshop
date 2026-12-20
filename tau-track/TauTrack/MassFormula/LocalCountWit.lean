module

public import TauTrack.MassFormula.LocalCountFour

/-!
# Local counts: coprime indices, and residue data from witness tables

* `encard_overModules_mul`: **for coprime `T₁, T₂`, `#{K : [K : O] = T₁T₂} ≤ #{[K : O] = T₁} ·
  #{[K : O] = T₂}`**, by `K ↦ (O + T₂K, O + T₁K)`: `[O + T₂K : O] = T₁` (its quotient is killed by
  `T₁`, and `K/(O + T₂K)` by `T₂`), and `K = (O + T₂K) + (O + T₁K)`. With `σ₁` multiplicative this
  reduces the local count to prime powers.
* `genAt_of_wit`, `basis_of_wit`: the existential checks of `ResidueData` from explicit witnesses,
  so that `decide` only verifies identities (used for `ℓ ≥ 5`, where a search over `(ℤ/ℓ)⁴` would be
  too heavy for the kernel).

Classical (recalled): Eichler (1955); Voight, *Quaternion Algebras*, §17.4 and §42.2.
No novelty is claimed.
-/

@[expose] public section

open Quaternion

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem

variable {c₁ c₃ : ℚ} {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-! ## Coprime indices -/

/-- If `n B ⊆ A`, every prime factor of `[B : A]` divides `n`. -/
theorem prime_dvd_of_nsmul_mem {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {n : ℕ}
    (hn : ∀ x ∈ B, n • x ∈ A) {r : ℕ} (hr : r.Prime) (hd : r ∣ A.relIndex B)
    (hne : A.relIndex B ≠ 0) : r ∣ n := by
  obtain ⟨x, hxB, hxA, hrx⟩ := exists_of_dvd_relIndex hr hd hne
  by_contra hrn
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrn)
  apply hxA
  have e : x = u • ((r : ℤ) • x) + v • ((n : ℤ) • x) := by
    rw [smul_smul, smul_smul, ← add_smul, huv, one_smul]
  rw [e, natCast_zsmul, natCast_zsmul]
  exact A.add_mem (A.zsmul_mem hrx u) (A.zsmul_mem (hn x hxB) v)

theorem coprime_relIndex {A B : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {n m : ℕ}
    (hn : ∀ x ∈ B, n • x ∈ A) (hne : A.relIndex B ≠ 0) (hnm : Nat.Coprime n m) :
    Nat.Coprime (A.relIndex B) m :=
  Nat.coprime_of_dvd fun _r hr h1 h2 ↦ hr.one_lt.ne' (Nat.eq_one_of_dvd_one
    (hnm ▸ Nat.dvd_gcd (prime_dvd_of_nsmul_mem hn hr h1 hne) h2))

theorem relIndex_addL_coprime {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {T₁ T₂ : ℕ}
    (hK : K ∈ overModules O (T₁ * T₂)) (hcop : Nat.Coprime T₁ T₂) (h1 : 0 < T₁) (h2 : 0 < T₂) :
    O.toAddSubgroup.relIndex (addL O T₂ K) = T₁ := by
  have hT := relIndex_addL hK T₂
  have hne : T₁ * T₂ ≠ 0 := (Nat.mul_pos h1 h2).ne'
  have ha0 : O.toAddSubgroup.relIndex (addL O T₂ K) ≠ 0 := left_ne_zero_of_mul (hT ▸ hne)
  have hb0 : (addL O T₂ K).relIndex K ≠ 0 := right_ne_zero_of_mul (hT ▸ hne)
  have hkill1 : ∀ x ∈ addL O T₂ K, T₁ • x ∈ O.toAddSubgroup := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_rmul.mp hv
    rw [smul_add, mul_natCast_eq, smul_smul]
    exact O.toAddSubgroup.add_mem (O.toAddSubgroup.nsmul_mem hu _)
      (nsmul_mem_of_mem_overModules hK hk)
  have hkill2 : ∀ x ∈ K, T₂ • x ∈ addL O T₂ K := fun x hx ↦ by
    rw [← mul_natCast_eq]
    exact AddSubgroup.mem_sup_right (mul_mem_rmul hx _)
  have c1 := coprime_relIndex hkill1 ha0 hcop
  have c2 := coprime_relIndex hkill2 hb0 hcop.symm
  have d1 : O.toAddSubgroup.relIndex (addL O T₂ K) ∣ T₁ :=
    c1.dvd_of_dvd_mul_right (hT ▸ Dvd.intro _ rfl)
  have d2 : (addL O T₂ K).relIndex K ∣ T₂ := c2.dvd_of_dvd_mul_left (hT ▸ Dvd.intro_left _ rfl)
  have l1 := Nat.le_of_dvd h1 d1
  have l2 := Nat.le_of_dvd h2 d2
  by_contra hlt
  have hlt : O.toAddSubgroup.relIndex (addL O T₂ K) < T₁ := lt_of_le_of_ne l1 hlt
  have : O.toAddSubgroup.relIndex (addL O T₂ K) * (addL O T₂ K).relIndex K < T₁ * T₂ :=
    Nat.mul_lt_mul_of_lt_of_le hlt l2 h2
  omega

theorem eq_sup_addL {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {T₁ T₂ : ℕ}
    (hK : K ∈ overModules O (T₁ * T₂)) (hcop : Nat.Coprime T₁ T₂) :
    K = addL O T₂ K ⊔ addL O T₁ K := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (addL_le hK.1 _) (addL_le hK.1 _))
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have e : x = v • ((T₂ : ℤ) • x) + u • ((T₁ : ℤ) • x) := by
    rw [smul_smul, smul_smul, ← add_smul, add_comm, huv, one_smul]
  rw [e, natCast_zsmul, natCast_zsmul, ← mul_natCast_eq, ← mul_natCast_eq]
  exact AddSubgroup.add_mem _
    (AddSubgroup.mem_sup_left (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right
      (mul_mem_rmul hx _)) _))
    (AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right
      (mul_mem_rmul hx _)) _))

/-- **Multiplicativity of the local count** for coprime indices. -/
theorem encard_overModules_mul {T₁ T₂ : ℕ} (hcop : Nat.Coprime T₁ T₂) (h1 : 0 < T₁)
    (h2 : 0 < T₂) :
    (overModules O (T₁ * T₂)).encard ≤ (overModules O T₁).encard * (overModules O T₂).encard := by
  rw [← Set.encard_prod]
  refine Set.encard_le_encard_of_injOn (f := fun K ↦ (addL O T₂ K, addL O T₁ K)) ?_ ?_
  · intro K hK
    have hK' : K ∈ overModules O (T₂ * T₁) := mul_comm T₁ T₂ ▸ hK
    exact ⟨⟨le_sup_left, isStable_addL hK.2.1 _, relIndex_addL_coprime hK hcop h1 h2⟩,
      ⟨le_sup_left, isStable_addL hK.2.1 _, relIndex_addL_coprime hK' hcop.symm h2 h1⟩⟩
  · intro K hK K' hK' h
    simp only [Prod.mk.injEq] at h
    rw [eq_sup_addL hK hcop, eq_sup_addL hK' hcop, h.1, h.2]

/-! ## Residue data from witnesses -/

/-- The plane spanned by `g k 0, g k 1`. -/
def spanW (ℓ : ℕ) [NeZero ℓ] {n : ℕ} (g : Fin n → Fin 2 → Fin 4 → ZMod ℓ) (k : Fin n) :
    Finset (Fin 4 → ZMod ℓ) :=
  Finset.univ.image fun xy : ZMod ℓ × ZMod ℓ ↦ xy.1 • g k 0 + xy.2 • g k 1

theorem mem_spanW {ℓ : ℕ} [NeZero ℓ] {n : ℕ} (g : Fin n → Fin 2 → Fin 4 → ZMod ℓ) (k : Fin n)
    (x y : ZMod ℓ) : x • g k 0 + y • g k 1 ∈ spanW ℓ g k :=
  Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩

theorem zero_mem_spanW {ℓ : ℕ} [NeZero ℓ] {n : ℕ} (g : Fin n → Fin 2 → Fin 4 → ZMod ℓ) (k : Fin n) :
    (0 : Fin 4 → ZMod ℓ) ∈ spanW ℓ g k := by
  simpa using mem_spanW g k 0 0

theorem plane_spanW {ℓ : ℕ} [NeZero ℓ] {n : ℕ} (g : Fin n → Fin 2 → Fin 4 → ZMod ℓ) (k : Fin n) :
    ∀ w ∈ spanW ℓ g k, ∃ x y : ZMod ℓ, w = x • g k 0 + y • g k 1 := by
  intro w hw
  obtain ⟨⟨x, y⟩, -, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨x, y, rfl⟩

/-- The check behind `GenAt` at `u`, with witnesses: `o = some k` (`u = e₂₀ g k 0 + e₂₁ g k 1` lies
in the plane `k`, and `g k t = ∑ e_{t,i} b_i u`) or `o = none` (`stdV r = ∑ e_{r,i} b_i u`). -/
abbrev GenWit (ℓ : ℕ) (m : Fin 4 → Fin 4 → Fin 4 → ℤ) {n : ℕ}
    (g : Fin n → Fin 2 → Fin 4 → ZMod ℓ)
    (u : Fin 4 → ZMod ℓ) (o : Option (Fin n)) (e : Fin 4 → Fin 4 → ZMod ℓ) : Prop :=
  (∀ k, o = some k → u = e 2 0 • g k 0 + e 2 1 • g k 1 ∧
      g k 0 = esum ℓ m (e 0 0) (e 0 1) (e 0 2) (e 0 3) u ∧
      g k 1 = esum ℓ m (e 1 0) (e 1 1) (e 1 2) (e 1 3) u) ∧
    (o = none → ∀ r, stdV ℓ r = esum ℓ m (e r 0) (e r 1) (e r 2) (e r 3) u)

theorem genAt_of_wit {ℓ : ℕ} [NeZero ℓ] {m : Fin 4 → Fin 4 → Fin 4 → ℤ} {n : ℕ}
    {g : Fin n → Fin 2 → Fin 4 → ZMod ℓ}
    {u0 u1 u2 u3 : ZMod ℓ} {o : Option (Fin n)} {e : Fin 4 → Fin 4 → ZMod ℓ}
    (h : ![u0, u1, u2, u3] ≠ 0 → GenWit ℓ m g ![u0, u1, u2, u3] o e) :
    GenAt ℓ m (spanW ℓ g) g u0 u1 u2 u3 := by
  intro hne
  obtain ⟨hs, hn⟩ := h hne
  cases o with
  | some k =>
    obtain ⟨hu, h0, h1⟩ := hs k rfl
    refine Or.inl ⟨k, hu ▸ mem_spanW g k _ _, fun t ↦ ?_⟩
    fin_cases t
    exacts [⟨_, _, _, _, h0⟩, ⟨_, _, _, _, h1⟩]
  | none => exact Or.inr fun r ↦ ⟨_, _, _, _, hn rfl r⟩

theorem basis_of_wit {ℓ n : ℕ} {g : Fin n → Fin 2 → Fin 4 → ZMod ℓ}
    (bw : Fin n → Fin n → Fin 4 → Fin 4 → ZMod ℓ)
    (h : ∀ k k', k < k' → ∀ r, stdV ℓ r = bw k k' r 0 • g k 0 + bw k k' r 1 • g k 1 +
      (bw k k' r 2 • g k' 0 + bw k k' r 3 • g k' 1)) :
    ∀ k k', k < k' → ∀ r, ∃ x y z t : ZMod ℓ,
      stdV ℓ r = x • g k 0 + y • g k 1 + (z • g k' 0 + t • g k' 1) :=
  fun k k' hk r ↦ ⟨_, _, _, _, h k k' hk r⟩

end TauTrack.MassFormula
