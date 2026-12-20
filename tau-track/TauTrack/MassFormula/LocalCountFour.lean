module

public import TauTrack.MassFormula.LocalCount

/-!
# Local counts at `ℓ`-power indices: odd exponents and `ℓ⁴`

Continuing `LocalCount.lean` (same setting: `O = latt b` an order of `B = ℍ[ℚ, c₁, 0, c₃]` with a
commutator of reduced norm `N`, and a prime `ℓ ∤ N`).

* `relIndex_rmul_natCast_self`: `[K : ℓK] = ℓ⁴` for every `O`-stable `K ⊇ O` of finite index.
* `relIndex_ne_cube`: an `O`-stable `A` with `ℓK ⊆ A ⊆ K` has `[K : A] ≠ ℓ³` (else `[A : ℓK] = ℓ`).
* `overModules_odd`: **there is no `O`-stable `K ⊇ O` of index `ℓ^(2a+1)`**: with `L = O + ℓK`,
  `[K : L] ∈ {ℓ², ℓ⁴}` divides `[K : ℓK] = ℓ⁴`, so `[L : O]` is again an odd power of `ℓ`.
* `encard_overModules_four`: **at most `ℓ² + ℓ + 1 = σ₁(ℓ²)` of index `ℓ⁴`**. Either `ℓK ⊆ O`,
  and `K = ℓ⁻¹O`; or `L = O + ℓK` has index `ℓ²`, so `L` is one of the `ℓ + 1` modules `L_k` of
  `LocalCount.lean`, and `K/L` is one of the `ℓ + 1` planes of `ℓ⁻¹L_k/L_k` (`FourData`: a basis
  of each `L_k`, in which `O` acts with structure constants `mC k`, and residue data for those), not
  the plane of `ℓ⁻¹O`. That leaves `ℓ (ℓ + 1)` pairs `(k, plane)`.

This is the local count `#{K} = σ₁(ℓ^a)` / `0` of `Completeness.lean` at `T = ℓ^(2a+1)` and
`T = ℓ⁴`; at `ℓ ≠ p` it is the count of the lattices `U ⊇ ℤ_ℓ²` of index `ℓ²` under
`O_ℓ ≅ M₂(ℤ_ℓ)`.

Classical (recalled): Eichler (1955); Voight, *Quaternion Algebras*, §17.4, §41.2 and §42.2.
No novelty is claimed.
-/

@[expose] public section

open Quaternion

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem

variable {c₁ c₃ : ℚ} {O : Subring ℍ[ℚ, c₁, 0, c₃]} {N : ℤ}

/-! ## `[K : ℓK] = ℓ⁴` and odd exponents -/

theorem rmul_natCast_le {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (ℓ : ℕ) :
    rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≤ K := fun z hz ↦ by
  obtain ⟨k, hk, rfl⟩ := mem_rmul.mp hz
  rw [mul_natCast_eq]
  exact K.nsmul_mem hk ℓ

theorem natCast_qnrd_ne {ℓ : ℕ} (hℓ : ℓ ≠ 0) : qnrd (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
  rw [qnrd_natCast']
  exact pow_ne_zero 2 (by exact_mod_cast hℓ)

/-- **`[O : ℓO] = ℓ⁴`.** -/
theorem relIndex_rmul_natCast (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (rmul O.toAddSubgroup (ℓ : ℍ[ℚ, c₁, 0, c₃])).relIndex O.toAddSubgroup = ℓ ^ 4 := by
  have h := relIndex_inv hc₁ hc₃ Q hQ hℓ
  have hmap := AddSubgroup.relIndex_map_map_of_injective O.toAddSubgroup
    (rmul O.toAddSubgroup (invQ ℓ)) (mulRight_injective (natCast_qnrd_ne (c₁ := c₁) (c₃ := c₃) hℓ))
  have e : (rmul O.toAddSubgroup (invQ ℓ)).map (AddMonoidHom.mulRight (ℓ : ℍ[ℚ, c₁, 0, c₃])) =
      O.toAddSubgroup := by
    rw [← rmul, rmul_rmul, invQ_mul hℓ, rmul_one]
  rw [e, h] at hmap
  exact hmap

/-- **`[K : ℓK] = ℓ⁴`** for `K ⊇ O` of finite index. -/
theorem relIndex_rmul_natCast_self (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) {ℓ : ℕ} (hℓ : ℓ ≠ 0) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    {T : ℕ} (hK : K ∈ overModules O T) (hT : T ≠ 0) :
    (rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃])).relIndex K = ℓ ^ 4 := by
  have h1 : rmul O.toAddSubgroup (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≤ rmul K ℓ := AddSubgroup.map_mono hK.1
  have e1 := AddSubgroup.relIndex_mul_relIndex _ _ K h1 (rmul_natCast_le ℓ)
  have e2 := AddSubgroup.relIndex_mul_relIndex _ _ K (rmul_natCast_le (K := O.toAddSubgroup) ℓ)
    hK.1
  have e3 := AddSubgroup.relIndex_map_map_of_injective O.toAddSubgroup K
    (mulRight_injective (natCast_qnrd_ne (c₁ := c₁) (c₃ := c₃) hℓ))
  rw [← rmul, ← rmul] at e3
  rw [e3, hK.2.2, ← e2, relIndex_rmul_natCast hc₁ hc₃ Q hQ hℓ, hK.2.2, mul_comm] at e1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hT) e1

/-- **No step of index `ℓ³` between `ℓK` and `K`.** -/
theorem relIndex_ne_cube (c : Commutator O N) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) {K A : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {T : ℕ}
    (hK : K ∈ overModules O T) (hT : T ≠ 0) (hA : IsStable O A)
    (hKA : rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≤ A) (hAK : A ≤ K) : A.relIndex K ≠ ℓ ^ 3 := by
  intro h3
  have e := AddSubgroup.relIndex_mul_relIndex _ A K hKA hAK
  rw [h3, relIndex_rmul_natCast_self hc₁ hc₃ Q hQ hℓ.ne_zero hK hT] at e
  have : (rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃])).relIndex A = ℓ :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hℓ.pos 3) (by rw [e]; ring)
  exact relIndex_ne_prime c hℓ hcop hKA (rmul_left_mul (isStable_of_mem_overModules hK) _) hA this

/-- **No `O`-stable over-lattice of index `ℓ^(2a+1)`** (`ℓ ∤ N`). -/
theorem overModules_odd (c : Commutator O N) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) (a : ℕ) : overModules O (ℓ ^ (2 * a + 1)) = ∅ := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  refine Set.eq_empty_iff_forall_notMem.mpr fun K hK ↦ ?_
  have hT : ℓ ^ (2 * a + 1) ≠ 0 := pow_ne_zero _ hℓ.ne_zero
  have hKst := isStable_of_mem_overModules hK
  have hLst := isStable_addL hKst ℓ
  have hLK := addL_le hK.1 ℓ
  have hKL : rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≤ addL O ℓ K := le_sup_right
  have h := relIndex_addL hK ℓ
  have h4 := AddSubgroup.relIndex_mul_relIndex _ _ K hKL hLK
  rw [relIndex_rmul_natCast_self hc₁ hc₃ Q hQ hℓ.ne_zero hK hT] at h4
  have hne1 := relIndex_addL_ne_one hK (Nat.one_lt_pow (by omega : 2 * a + 1 ≠ 0) hℓ.one_lt).ne'
  obtain ⟨j, hj, hbj⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro_left _ h4)
  obtain ⟨i, hi, hbi⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro _ h)
  rw [hbi, hbj, ← pow_add] at h
  have hij := Nat.pow_right_injective hℓ.two_le h
  have hpos : ∀ i, 0 < ℓ ^ i := fun i ↦ pow_pos hℓ.pos i
  interval_cases j
  · exact hne1 (by simpa using hbj)
  · exact relIndex_ne_prime c hℓ hcop hLK hLst hKst (by simpa using hbj)
  · obtain ⟨a', rfl⟩ : ∃ a', i = 2 * a' + 1 := ⟨a - 1, by omega⟩
    have hL : addL O ℓ K ∈ overModules O (ℓ ^ (2 * a' + 1)) := ⟨le_sup_left, hLst, hbi⟩
    rw [ih a' (by omega)] at hL
    exact hL
  · exact relIndex_ne_cube c hℓ hcop hc₁ hc₃ Q hQ hK hT hLst hKL hLK hbj
  · obtain ⟨a', rfl⟩ : ∃ a', i = 2 * a' + 1 := ⟨a - 2, by omega⟩
    have hL : addL O ℓ K ∈ overModules O (ℓ ^ (2 * a' + 1)) := ⟨le_sup_left, hLst, hbi⟩
    rw [ih a' (by omega)] at hL
    exact hL

/-! ## Index `ℓ⁴` -/

section Four

variable {ℓ : ℕ} [NeZero ℓ]

omit [NeZero ℓ] in
/-- Left multiplication by `a_i` on `ℓ⁻¹ ∑ w_r c_r`, when `a_i c_r = ∑ m'_{irs} c_s`. -/
theorem mul_fracC₂ (a c : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (m' : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hm' : ∀ i r, a i * c r = ofCoord c (m' i r)) (i : Fin 4) (w : Fin 4 → ℤ) :
    a i * fracC ℓ c w = fracC ℓ c (fun s ↦ ∑ r, w r * m' i r s) := by
  simp only [fracC, ofCoord, mul_smul_comm, Finset.mul_sum, hm', Finset.smul_sum, smul_smul,
    Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  ring

theorem mulV_mem_predK₂ (a c : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (m' : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hm' : ∀ i r, a i * c r = ofCoord c (m' i r)) (haO : ∀ i, a i ∈ O)
    {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hOK : latt c ≤ K) (hK : IsStable O K) (i : Fin 4)
    {v : Fin 4 → ZMod ℓ} (hv : v ∈ predK ℓ c K) : mulV ℓ m' i v ∈ predK ℓ c K := by
  have h := hK (a i) (haO i) _ hv
  rw [mul_fracC₂ a c m' hm', fracC_mem_iff c hOK] at h
  convert h using 1
  funext s
  simp [mulV, mul_comm]

omit [NeZero ℓ] in
theorem fracC_ofCoord (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (W : Fin 4 → Fin 4 → ℤ) (z : Fin 4 → ℤ) :
    ofCoord (fun t ↦ fracC ℓ b (W t)) z = fracC ℓ b (∑ t, z t • W t) := by
  simp only [fracC, ofCoord, Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  ring

omit [NeZero ℓ] in
theorem fracC_add (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (u u' : Fin 4 → ℤ) :
    fracC ℓ b (u + u') = fracC ℓ b u + fracC ℓ b u' := by
  simp [fracC, ofCoord_add, smul_add]

omit [NeZero ℓ] in
theorem fracC_zsmul (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (a : ℤ) (u : Fin 4 → ℤ) :
    fracC ℓ b (a • u) = a • fracC ℓ b u := by
  rw [← Int.cast_smul_eq_zsmul ℚ a (fracC ℓ b u)]
  simp only [fracC, ofCoord, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  ring

theorem fracC_std (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (r : Fin 4) :
    fracC ℓ b (fun s ↦ if r = s then (ℓ : ℤ) else 0) = b r := by
  simp [fracC, ofCoord, smul_smul, inv_mul_cancel₀ (natCast_ne (ℓ := ℓ))]

/-- **Data for index `ℓ⁴`**: for each of the `ℓ + 1` modules `L_k ⊇ O` of index `ℓ²` (residues
`D.W k`), a basis `C k r = ℓ⁻¹ ∑ wC k r s · b_s` of `L_k`, with the structure constants `mC k` of
left multiplication by the `b_i` on it, and residue data for those. All fields are finite
checks on integer and `ℤ/ℓ` data. -/
structure FourData (ℓ : ℕ) [NeZero ℓ] (m : Fin 4 → Fin 4 → Fin 4 → ℤ) (D : ResidueData ℓ m) where
  wC : Fin (ℓ + 1) → Fin 4 → Fin 4 → ℤ
  mC : Fin (ℓ + 1) → Fin 4 → Fin 4 → Fin 4 → ℤ
  D' : ∀ k, ResidueData ℓ (mC k)
  hmC : ∀ k i r, (fun s ↦ ∑ r', wC k r r' * m i r' s) = ∑ t, mC k i r t • wC k t
  zB : Fin (ℓ + 1) → Fin 4 → Fin 4 → ℤ
  hzB : ∀ k r, (fun s ↦ if r = s then (ℓ : ℤ) else 0) = ∑ t, zB k r t • wC k t
  zG : Fin (ℓ + 1) → Fin 2 → Fin 4 → ℤ
  hzG : ∀ k t, (fun s ↦ ((D.g k t s).val : ℤ)) = ∑ u, zG k t u • wC k u
  hres : ∀ k r, (fun s ↦ ((wC k r s : ℤ) : ZMod ℓ)) ∈ D.W k

namespace FourData

variable {m : Fin 4 → Fin 4 → Fin 4 → ℤ} {D : ResidueData ℓ m} (F : FourData ℓ m D)

/-- The basis of `L_k`. -/
noncomputable def C (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (k : Fin (ℓ + 1)) : Fin 4 → ℍ[ℚ, c₁, 0, c₃] :=
  fun r ↦ fracC ℓ b (F.wC k r)

theorem mul_C (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hm : ∀ i r, b i * b r = ofCoord b (m i r))
    (k : Fin (ℓ + 1)) (i r : Fin 4) : b i * F.C b k r = ofCoord (F.C b k) (F.mC k i r) := by
  show b i * fracC ℓ b (F.wC k r) = ofCoord (fun t ↦ fracC ℓ b (F.wC k t)) (F.mC k i r)
  rw [mul_fracC b m hm, fracC_ofCoord, ← F.hmC]

theorem le_latt_C (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (k : Fin (ℓ + 1)) : latt b ≤ latt (F.C b k) :=
  latt_le fun r ↦ ⟨F.zB k r, by
    show ofCoord (fun t ↦ fracC ℓ b (F.wC k t)) _ = _
    rw [fracC_ofCoord, ← F.hzB, fracC_std]⟩

theorem fracC_g_mem (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (k : Fin (ℓ + 1)) (t : Fin 2) :
    fracC ℓ b (fun s ↦ ((D.g k t s).val : ℤ)) ∈ latt (F.C b k) :=
  ⟨F.zG k t, by
    show ofCoord (fun t ↦ fracC ℓ b (F.wC k t)) _ = _
    rw [fracC_ofCoord, ← F.hzG]⟩

/-- **`L_k = latt (C k)`.** -/
theorem latt_C (c : Commutator O N) (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hb : latt b = O.toAddSubgroup) {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hL : L ∈ overModules O (ℓ ^ 2)) {k : Fin (ℓ + 1)}
    (hk : predK ℓ b L = (D.W k : Set (Fin 4 → ZMod ℓ))) : latt (F.C b k) = L := by
  have hOL : latt b ≤ L := by rw [hb]; exact hL.1
  refine le_antisymm (latt_le fun r ↦ ?_) fun x hx ↦ ?_
  · refine (fracC_mem_iff b hOL (F.wC k r)).mpr ?_
    rw [hk]
    exact Finset.mem_coe.mpr (F.hres k r)
  · have hx2 : ℓ • x ∈ latt b := by rw [hb]; exact nsmul_mem_of_sq c hℓ hcop hL x hx
    obtain ⟨w, rfl⟩ := eq_fracC_of_nsmul b hx2
    have hv := (fracC_mem_iff b hOL w).mp hx
    rw [hk] at hv
    obtain ⟨x', y', hxy⟩ := D.plane k _ (Finset.mem_coe.mp hv)
    set g0 : Fin 4 → ℤ := fun s ↦ ((D.g k 0 s).val : ℤ)
    set g1 : Fin 4 → ℤ := fun s ↦ ((D.g k 1 s).val : ℤ)
    have hd := fracC_sub_mem (ℓ := ℓ) b (w := w) (w' := (x'.val : ℤ) • g0 + (y'.val : ℤ) • g1)
      fun r ↦ by
        have := congrFun hxy r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [this]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g0, g1, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, ZMod.natCast_zmod_val]
    have e : fracC ℓ b w = (fracC ℓ b w - fracC ℓ b ((x'.val : ℤ) • g0 + (y'.val : ℤ) • g1)) +
        ((x'.val : ℤ) • fracC ℓ b g0 + (y'.val : ℤ) • fracC ℓ b g1) := by
      rw [fracC_add, fracC_zsmul, fracC_zsmul]
      abel
    rw [e]
    exact AddSubgroup.add_mem _ (F.le_latt_C b k hd) (AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (F.fracC_g_mem b k 0) _)
      (AddSubgroup.zsmul_mem _ (F.fracC_g_mem b k 1) _))

end FourData

/-- The modules of index `ℓ²` have residue sets among the `D.W k`. -/
theorem exists_eq_W (c : Commutator O N) (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃])
    (hb : latt b = O.toAddSubgroup) (m : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hm : ∀ i r, b i * b r = ofCoord b (m i r)) (D : ResidueData ℓ m)
    {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} (hL : L ∈ overModules O (ℓ ^ 2)) :
    ∃ k, predK ℓ b L = (D.W k : Set (Fin 4 → ZMod ℓ)) := by
  have hbO : ∀ i, b i ∈ O := fun i ↦ by
    have := basis_mem_latt b i
    rw [hb] at this
    exact this
  have hOK : latt b ≤ L := by rw [hb]; exact hL.1
  have hKH : ∀ x ∈ L, ℓ • x ∈ latt b := fun x hx ↦ by
    rw [hb]; exact nsmul_mem_of_sq c hℓ hcop hL x hx
  rcases classify D (zero_mem_predK b L) (fun u hu v hv ↦ add_mem_predK b hOK hu hv)
    (fun i v hv ↦ mulV_mem_predK b m hm hbO hOK (isStable_of_mem_overModules hL) i hv)
    with h | h | ⟨k, h⟩
  · exfalso
    have hle := le_of_predK_eq_zero b hOK hKH h
    rw [hb] at hle
    have := hL.2.2
    rw [AddSubgroup.relIndex_eq_one.mpr hle] at this
    have h2 := hℓ.two_le
    nlinarith
  · exfalso
    have hH : L = rmul O.toAddSubgroup (invQ ℓ) := by
      refine le_antisymm (fun x hx ↦ (mem_rmul_inv hℓ.ne_zero).mpr ?_) (fun x hx ↦ ?_)
      · have := hKH x hx
        rwa [hb] at this
      · refine le_of_predK_eq_univ b hOK h ?_
        rw [hb]
        exact (mem_rmul_inv hℓ.ne_zero).mp hx
    have := hL.2.2
    rw [hH, relIndex_inv hc₁ hc₃ Q hQ hℓ.ne_zero] at this
    have h2 := hℓ.two_le
    have : ℓ ^ 2 < ℓ ^ 4 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    omega
  · exact ⟨k, h⟩

omit [NeZero ℓ] in
theorem encard_ne_fun (j₀ : Fin (ℓ + 1) → Fin (ℓ + 1)) :
    {p : Fin (ℓ + 1) × Fin (ℓ + 1) | p.2 ≠ j₀ p.1}.encard = ((ℓ + 1) * ℓ : ℕ) := by
  have e : {p : Fin (ℓ + 1) × Fin (ℓ + 1) | p.2 ≠ j₀ p.1} =
      ((Finset.univ.filter fun p : Fin (ℓ + 1) × Fin (ℓ + 1) ↦ p.2 ≠ j₀ p.1 : Finset _) :
        Set _) := by
    ext p; simp
  rw [e, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ x : Fin (ℓ + 1), (∑ y : Fin (ℓ + 1), if y ≠ j₀ x then 1 else 0) = ℓ := by
    intro x
    rw [← Finset.card_filter, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **At most `ℓ² + ℓ + 1` `O`-stable over-lattices of index `ℓ⁴`** (`ℓ ∤ N`). -/
theorem encard_overModules_four (c : Commutator O N) (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃])
    (hb : latt b = O.toAddSubgroup) (m : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hm : ∀ i r, b i * b r = ofCoord b (m i r)) (D : ResidueData ℓ m) (F : FourData ℓ m D) :
    (overModules O (ℓ ^ 4)).encard ≤ ℓ ^ 2 + ℓ + 1 := by
  set H := rmul O.toAddSubgroup (invQ ℓ) with hHdef
  have hbO : ∀ i, b i ∈ O := fun i ↦ by
    have := basis_mem_latt b i
    rw [hb] at this
    exact this
  have hpos : ∀ i, 0 < ℓ ^ i := fun i ↦ pow_pos hℓ.pos i
  have hmemH : ∀ x, x ∈ H ↔ ℓ • x ∈ O := fun x ↦ mem_rmul_inv hℓ.ne_zero
  have hHO : O.toAddSubgroup.relIndex H = ℓ ^ 4 := relIndex_inv hc₁ hc₃ Q hQ hℓ.ne_zero
  have hOH : O.toAddSubgroup ≤ H := fun x hx ↦ (hmemH x).mpr (O.toAddSubgroup.nsmul_mem hx ℓ)
  have hHst : IsStable O H := rmul_left_mul (isStable_self O) _
  -- an over-module of index `ℓ⁴` inside `ℓ⁻¹ O` is `ℓ⁻¹ O`
  have eqH : ∀ K ∈ overModules O (ℓ ^ 4), K ≤ H → K = H := by
    intro K hK hKH
    have e := AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup K H hK.1 hKH
    rw [hHO, hK.2.2] at e
    have : K.relIndex H = 1 := (Nat.mul_eq_left (hpos 4).ne').mp e
    exact le_antisymm hKH (AddSubgroup.relIndex_eq_one.mp this)
  have eqH' : ∀ K ∈ overModules O (ℓ ^ 4), H ≤ K → K = H := by
    intro K hK hHK
    have e := AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup H K hOH hHK
    rw [hHO, hK.2.2] at e
    have : H.relIndex K = 1 := (Nat.mul_eq_left (hpos 4).ne').mp e
    exact le_antisymm (AddSubgroup.relIndex_eq_one.mp this) hHK
  -- for `L` of index `ℓ²`: `L ⊆ H`, and the plane of `H` over `L`
  have hLH : ∀ L ∈ overModules O (ℓ ^ 2), L ≤ H := fun L hL x hx ↦
    (hmemH x).mpr (nsmul_mem_of_sq c hℓ hcop hL x hx)
  have hHL : ∀ L ∈ overModules O (ℓ ^ 2), ∀ x ∈ H, ℓ • x ∈ L := fun L hL x hx ↦
    hL.1 ((hmemH x).mp hx)
  have planeH : ∀ k, ∀ L ∈ overModules O (ℓ ^ 2),
      predK ℓ b L = (D.W k : Set (Fin 4 → ZMod ℓ)) →
      ∃ j, predK ℓ (F.C b k) H = ((F.D' k).W j : Set (Fin 4 → ZMod ℓ)) := by
    intro k L hL hk
    have hCL := F.latt_C c hℓ hcop b hb hL hk
    have hOC : latt (F.C b k) ≤ H := hCL ▸ hLH L hL
    rcases classify (F.D' k) (zero_mem_predK _ H) (fun u hu v hv ↦ add_mem_predK _ hOC hu hv)
      (fun i v hv ↦ mulV_mem_predK₂ b (F.C b k) (F.mC k) (F.mul_C b hm k) hbO hOC hHst i hv)
      with h | h | ⟨j, h⟩
    · exfalso
      have hle := le_of_predK_eq_zero _ hOC (fun x hx ↦ hCL ▸ hHL L hL x hx) h
      rw [hCL] at hle
      have hHL' : H = L := le_antisymm hle (hLH L hL)
      have := hL.2.2
      rw [← hHL', hHO] at this
      have : ℓ ^ 2 < ℓ ^ 4 := Nat.pow_lt_pow_right hℓ.one_lt (by norm_num)
      omega
    · exfalso
      have e : ∀ x : ℍ[ℚ, c₁, 0, c₃], ℓ • (x * invQ ℓ) = x := fun x ↦ by
        rw [← mul_natCast_eq, mul_assoc, invQ_mul hℓ.ne_zero, mul_one]
      have hLO : L ≤ O.toAddSubgroup := fun x hx ↦ by
        have h1 : x * invQ ℓ ∈ H := le_of_predK_eq_univ _ hOC h (by rw [hCL, e]; exact hx)
        have h2 := (hmemH _).mp h1
        rwa [e] at h2
      have := hL.2.2
      rw [AddSubgroup.relIndex_eq_one.mpr hLO] at this
      have h2 := hℓ.two_le
      nlinarith
    · exact ⟨j, h⟩
  -- the key step: `K ≠ ℓ⁻¹O` sits over a module `L` of index `ℓ²`, as a plane of `ℓ⁻¹L/L`
  have key : ∀ K ∈ overModules O (ℓ ^ 4), K ≠ H → ∃ p : Fin (ℓ + 1) × Fin (ℓ + 1),
      addL O ℓ K ∈ overModules O (ℓ ^ 2) ∧
      predK ℓ b (addL O ℓ K) = (D.W p.1 : Set (Fin 4 → ZMod ℓ)) ∧
      predK ℓ (F.C b p.1) K = ((F.D' p.1).W p.2 : Set (Fin 4 → ZMod ℓ)) := by
    intro K hK hKH
    have hT : ℓ ^ 4 ≠ 0 := (hpos 4).ne'
    have hKst := isStable_of_mem_overModules hK
    have hLst := isStable_addL hKst ℓ
    have hLK := addL_le hK.1 ℓ
    have hKL : rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≤ addL O ℓ K := le_sup_right
    have h := relIndex_addL hK ℓ
    have hne1 := relIndex_addL_ne_one hK (by
      have := Nat.one_lt_pow (by norm_num : 4 ≠ 0) hℓ.one_lt
      omega)
    obtain ⟨i, hi, hbi⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro _ h)
    rw [hbi] at h
    interval_cases i
    · exfalso
      have hLO : addL O ℓ K ≤ O.toAddSubgroup := AddSubgroup.relIndex_eq_one.mp (by simpa using hbi)
      exact hKH (eqH K hK fun x hx ↦ (hmemH x).mpr (by
        have := hLO (hKL (mul_mem_rmul hx _))
        rwa [mul_natCast_eq] at this))
    · have hOL : O.toAddSubgroup ≤ addL O ℓ K := le_sup_left
      exact absurd (by simpa using hbi) (relIndex_ne_prime c hℓ hcop hOL (isStable_self O) hLst)
    · have hL : addL O ℓ K ∈ overModules O (ℓ ^ 2) := ⟨le_sup_left, hLst, hbi⟩
      have hLK2 : (addL O ℓ K).relIndex K = ℓ ^ 2 :=
        Nat.eq_of_mul_eq_mul_left (hpos 2) (by rw [h]; ring)
      obtain ⟨k, hk⟩ := exists_eq_W c hℓ hcop hc₁ hc₃ Q hQ b hb m hm D hL
      have hCL := F.latt_C c hℓ hcop b hb hL hk
      have hOC : latt (F.C b k) ≤ K := hCL ▸ hLK
      have hKC : ∀ x ∈ K, ℓ • x ∈ latt (F.C b k) := fun x hx ↦ by
        rw [hCL, ← mul_natCast_eq]
        exact hKL (mul_mem_rmul hx _)
      rcases classify (F.D' k) (zero_mem_predK _ K) (fun u hu v hv ↦ add_mem_predK _ hOC hu hv)
        (fun i v hv ↦ mulV_mem_predK₂ b (F.C b k) (F.mC k) (F.mul_C b hm k) hbO hOC hKst i hv)
        with h0 | h0 | ⟨j, hj⟩
      · exfalso
        have hle := le_of_predK_eq_zero _ hOC hKC h0
        rw [hCL] at hle
        rw [AddSubgroup.relIndex_eq_one.mpr hle] at hLK2
        have h2 := hℓ.two_le
        nlinarith
      · exfalso
        exact hKH (eqH' K hK fun x hx ↦ le_of_predK_eq_univ _ hOC h0 (by
          rw [hCL]; exact hHL _ hL x hx))
      · exact ⟨(k, j), hL, hk, hj⟩
    · exfalso
      have hL : addL O ℓ K ∈ overModules O (ℓ ^ 3) := ⟨le_sup_left, hLst, hbi⟩
      rw [overModules_cube c hℓ hcop hc₁ hc₃ Q hQ] at hL
      exact hL
    · exfalso
      exact hne1 ((Nat.mul_eq_left (hpos 4).ne').mp h)
  -- count the pairs
  classical
  let j₀ : Fin (ℓ + 1) → Fin (ℓ + 1) := fun k ↦
    if hj : ∃ j, predK ℓ (F.C b k) H = ((F.D' k).W j : Set (Fin 4 → ZMod ℓ)) then hj.choose
    else 0
  let f : AddSubgroup ℍ[ℚ, c₁, 0, c₃] → Fin (ℓ + 1) × Fin (ℓ + 1) := fun K ↦
    if hp : ∃ p : Fin (ℓ + 1) × Fin (ℓ + 1), addL O ℓ K ∈ overModules O (ℓ ^ 2) ∧
        predK ℓ b (addL O ℓ K) = (D.W p.1 : Set (Fin 4 → ZMod ℓ)) ∧
        predK ℓ (F.C b p.1) K = ((F.D' p.1).W p.2 : Set (Fin 4 → ZMod ℓ)) then hp.choose
    else (0, 0)
  have hf : ∀ K ∈ overModules O (ℓ ^ 4), K ≠ H →
      addL O ℓ K ∈ overModules O (ℓ ^ 2) ∧
      predK ℓ b (addL O ℓ K) = (D.W (f K).1 : Set (Fin 4 → ZMod ℓ)) ∧
      predK ℓ (F.C b (f K).1) K = ((F.D' (f K).1).W (f K).2 : Set (Fin 4 → ZMod ℓ)) := by
    intro K hK hKH
    have hp := key K hK hKH
    have hfK : f K = hp.choose := by
      simp only [f]
      split_ifs
      rfl
    rw [hfK]
    exact hp.choose_spec
  have hmaps : Set.MapsTo f (overModules O (ℓ ^ 4) \ {H})
      {p : Fin (ℓ + 1) × Fin (ℓ + 1) | p.2 ≠ j₀ p.1} := by
    rintro K ⟨hK, hKH⟩
    have hKH : K ≠ H := hKH
    obtain ⟨hL, hk, hj⟩ := hf K hK hKH
    show (f K).2 ≠ j₀ (f K).1
    intro heq
    have hex := planeH (f K).1 _ hL hk
    have hj0 : predK ℓ (F.C b (f K).1) H = ((F.D' (f K).1).W (j₀ (f K).1) : Set _) := by
      have hj₀ : j₀ (f K).1 = hex.choose := by
        simp only [j₀]
        split_ifs
        rfl
      rw [hj₀]
      exact hex.choose_spec
    have hCL := F.latt_C c hℓ hcop b hb hL hk
    have hKst := isStable_of_mem_overModules hK
    apply hKH
    refine eq_of_predK_eq _ (hCL ▸ addL_le hK.1 ℓ) (hCL ▸ hLH _ hL)
      (fun x hx ↦ by rw [hCL, ← mul_natCast_eq]; exact AddSubgroup.mem_sup_right (mul_mem_rmul hx _))
      (fun x hx ↦ hCL ▸ hHL _ hL x hx) ?_
    rw [hj, hj0, heq]
  have hinj : Set.InjOn f (overModules O (ℓ ^ 4) \ {H}) := by
    rintro K ⟨hK, hKH⟩ K' ⟨hK', hKH'⟩ hff
    obtain ⟨hL, hk, hj⟩ := hf K hK hKH
    obtain ⟨hL', hk', hj'⟩ := hf K' hK' hKH'
    rw [← hff] at hk' hj'
    have hCL := F.latt_C c hℓ hcop b hb hL hk
    have hCL' := F.latt_C c hℓ hcop b hb hL' hk'
    refine eq_of_predK_eq _ (hCL ▸ addL_le hK.1 ℓ) (hCL' ▸ addL_le hK'.1 ℓ)
      (fun x hx ↦ by rw [hCL, ← mul_natCast_eq]; exact AddSubgroup.mem_sup_right (mul_mem_rmul hx _))
      (fun x hx ↦ by rw [hCL', ← mul_natCast_eq]; exact AddSubgroup.mem_sup_right (mul_mem_rmul hx _)) ?_
    rw [hj, hj']
  have hdiff := (Set.encard_le_encard_of_injOn hmaps hinj).trans (encard_ne_fun j₀).le
  calc (overModules O (ℓ ^ 4)).encard
      ≤ (insert H (overModules O (ℓ ^ 4) \ {H})).encard :=
        Set.encard_le_encard (by rw [Set.insert_sdiff_singleton]; exact Set.subset_insert _ _)
    _ ≤ (overModules O (ℓ ^ 4) \ {H}).encard + 1 := Set.encard_insert_le _ _
    _ ≤ (((ℓ + 1) * ℓ : ℕ) : ℕ∞) + 1 := by gcongr
    _ = ℓ ^ 2 + ℓ + 1 := by push_cast; ring

end Four

end TauTrack.MassFormula
