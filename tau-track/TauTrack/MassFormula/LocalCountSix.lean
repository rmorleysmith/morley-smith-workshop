import TauTrack.MassFormula.LocalCountWit

/-!
# Local counts at index `ℓ⁶`

Continuing `LocalCountFour.lean`: **at most `ℓ³ + ℓ² + ℓ + 1 = σ₁(ℓ³)` `O`-stable over-lattices
`K ⊇ O` of index `ℓ⁶`** (`encard_overModules_six`), for `ℓ ∤ N`.

With `L = O + ℓK`, `[K : L] ∈ {ℓ², ℓ⁴}` (`relIndex_addL_cases`):

* `[K : L] = ℓ⁴`: then `ℓK = L` has index `ℓ²`, so `K = ℓ⁻¹L_k` for one of the `ℓ + 1`
  modules `L_k`;
* `[K : L] = ℓ²`: then `L` has index `ℓ⁴` and `L ≠ ℓ⁻¹O`, so (as in `encard_overModules_four`)
  `L = L_{k,j}` lies over `L_k = O + ℓL` as one of the `ℓ` planes `j` of `ℓ⁻¹L_k/L_k` other than
  that of `ℓ⁻¹O`; and `K/L` is one of the `ℓ` planes of `ℓ⁻¹L/L` other than that of `ℓ⁻¹L_k`.

The data: `FourData` for `O` (the `L_k` and the planes over them) and, for each `k`, `FourData`
for `L_k` (bases of the `L_{k,j}` and the planes of `ℓ⁻¹L_{k,j}/L_{k,j}`); all finite checks.
That gives `(ℓ + 1) + (ℓ + 1)ℓ²`.

Classical (recalled): Eichler (1955); Voight, *Quaternion Algebras*, §17.4 and §42.2.
No novelty is claimed.
-/

open Quaternion

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem

variable {c₁ c₃ : ℚ} {O : Subring ℍ[ℚ, c₁, 0, c₃]} {N : ℤ}

/-- **`[K : O + ℓK] ∈ {ℓ², ℓ⁴}`** for `K ⊇ O` of index a positive power of `ℓ`. -/
theorem relIndex_addL_cases (c : Commutator O N) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {n : ℕ}
    (hK : K ∈ overModules O (ℓ ^ n)) (hn : n ≠ 0) :
    (addL O ℓ K).relIndex K = ℓ ^ 2 ∨ (addL O ℓ K).relIndex K = ℓ ^ 4 := by
  have hT : ℓ ^ n ≠ 0 := pow_ne_zero _ hℓ.ne_zero
  have hKst := isStable_of_mem_overModules hK
  have hLst := isStable_addL hKst ℓ
  have hLK := addL_le hK.1 ℓ
  have hKL : rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≤ addL O ℓ K := le_sup_right
  have h4 := AddSubgroup.relIndex_mul_relIndex _ _ K hKL hLK
  rw [relIndex_rmul_natCast_self hc₁ hc₃ Q hQ hℓ.ne_zero hK hT] at h4
  have hne1 := relIndex_addL_ne_one hK (Nat.one_lt_pow hn hℓ.one_lt).ne'
  obtain ⟨j, hj, hbj⟩ := (Nat.dvd_prime_pow hℓ).mp (Dvd.intro_left _ h4)
  interval_cases j
  · exact absurd (by simpa using hbj) hne1
  · exact absurd (by simpa using hbj) (relIndex_ne_prime c hℓ hcop hLK hLst hKst)
  · exact Or.inl hbj
  · exact absurd hbj (relIndex_ne_cube c hℓ hcop hc₁ hc₃ Q hQ hK hT hLst hKL hLK)
  · exact Or.inr hbj

theorem mem_rmul_addL_iff {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : addL O ℓ K = rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃])) (x : ℍ[ℚ, c₁, 0, c₃]) :
    x ∈ K ↔ ℓ • x ∈ addL O ℓ K := by
  rw [h, ← mul_natCast_eq]
  constructor
  · exact fun hx ↦ mul_mem_rmul hx _
  · intro hx
    obtain ⟨y, hy, hyx⟩ := mem_rmul.mp hx
    have hq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ
    have e : y = x := by
      have := congrArg (· * (invQ ℓ : ℍ[ℚ, c₁, 0, c₃])) hyx
      simpa only [mul_assoc, ← QuaternionAlgebra.coe_natCast, ← QuaternionAlgebra.coe_mul,
        mul_inv_cancel₀ hq, QuaternionAlgebra.coe_one, mul_one] using this
    exact e ▸ hy

section Six

variable {ℓ : ℕ} [NeZero ℓ]

namespace FourData

variable {m : Fin 4 → Fin 4 → Fin 4 → ℤ} {D : ResidueData ℓ m} (F : FourData ℓ m D)

/-- `mul_C` for a lattice with basis `c` on which the `a_i` act by `m`. -/
theorem mul_C' (a c : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hm : ∀ i r, a i * c r = ofCoord c (m i r))
    (k : Fin (ℓ + 1)) (i r : Fin 4) : a i * F.C c k r = ofCoord (F.C c k) (F.mC k i r) := by
  show a i * fracC ℓ c (F.wC k r) = ofCoord (fun t ↦ fracC ℓ c (F.wC k t)) (F.mC k i r)
  rw [mul_fracC₂ a c m hm, fracC_ofCoord, ← F.hmC]

/-- `latt_C` over a lattice `latt c ⊆ L` with `ℓL ⊆ latt c`. -/
theorem latt_C' (c : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hcL : latt c ≤ L) (hLc : ∀ x ∈ L, ℓ • x ∈ latt c) {k : Fin (ℓ + 1)}
    (hk : predK ℓ c L = (D.W k : Set (Fin 4 → ZMod ℓ))) : latt (F.C c k) = L := by
  refine le_antisymm (latt_le fun r ↦ ?_) fun x hx ↦ ?_
  · refine (fracC_mem_iff c hcL (F.wC k r)).mpr ?_
    rw [hk]
    exact Finset.mem_coe.mpr (F.hres k r)
  · obtain ⟨w, rfl⟩ := eq_fracC_of_nsmul c (hLc x hx)
    have hv := (fracC_mem_iff c hcL w).mp hx
    rw [hk] at hv
    obtain ⟨x', y', hxy⟩ := D.plane k _ (Finset.mem_coe.mp hv)
    set g0 : Fin 4 → ℤ := fun s ↦ ((D.g k 0 s).val : ℤ)
    set g1 : Fin 4 → ℤ := fun s ↦ ((D.g k 1 s).val : ℤ)
    have hd := fracC_sub_mem (ℓ := ℓ) c (w := w) (w' := (x'.val : ℤ) • g0 + (y'.val : ℤ) • g1)
      fun r ↦ by
        have := congrFun hxy r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [this]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g0, g1, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, ZMod.natCast_zmod_val]
    have e : fracC ℓ c w = (fracC ℓ c w - fracC ℓ c ((x'.val : ℤ) • g0 + (y'.val : ℤ) • g1)) +
        ((x'.val : ℤ) • fracC ℓ c g0 + (y'.val : ℤ) • fracC ℓ c g1) := by
      rw [fracC_add, fracC_zsmul, fracC_zsmul]
      abel
    rw [e]
    exact AddSubgroup.add_mem _ (F.le_latt_C c k hd) (AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (F.fracC_g_mem c k 0) _)
      (AddSubgroup.zsmul_mem _ (F.fracC_g_mem c k 1) _))

end FourData

/-- The plane of `ℓ⁻¹A` over `latt c` (for `A ⊆ latt c ⊆ ℓ⁻¹A`, `latt c` of index `ℓ²` below
`ℓ⁻¹A`), as a residue set: it is one of the planes of the residue data. -/
theorem exists_plane_inv {m' : Fin 4 → Fin 4 → Fin 4 → ℤ} (D' : ResidueData ℓ m')
    (b c : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (hbO : ∀ i, b i ∈ O)
    (hm' : ∀ i r, b i * c r = ofCoord c (m' i r)) {A : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hA : IsStable O A) (hcA : latt c ≤ rmul A (invQ ℓ)) (hAc : A ≤ latt c)
    (hne0 : ¬ rmul A (invQ ℓ) ≤ latt c) (hne : ¬ latt c ≤ A) :
    ∃ j, predK ℓ c (rmul A (invQ ℓ)) = (D'.W j : Set (Fin 4 → ZMod ℓ)) := by
  have hℓ0 : ℓ ≠ 0 := NeZero.ne ℓ
  have hst : IsStable O (rmul A (invQ ℓ)) := rmul_left_mul hA _
  have hKc : ∀ x ∈ rmul A (invQ ℓ), ℓ • x ∈ latt c := fun x hx ↦
    hAc ((mem_rmul_inv hℓ0).mp hx)
  rcases classify D' (zero_mem_predK _ _) (fun u hu v hv ↦ add_mem_predK _ hcA hu hv)
    (fun i v hv ↦ mulV_mem_predK₂ b c m' hm' hbO hcA hst i hv) with h | h | ⟨j, h⟩
  · exact absurd (le_of_predK_eq_zero _ hcA hKc h) hne0
  · exfalso
    apply hne
    intro x hx
    have e : ℓ • (x * invQ ℓ) = x := by
      rw [← mul_natCast_eq, mul_assoc, invQ_mul hℓ0, mul_one]
    have h1 : x * invQ ℓ ∈ rmul A (invQ ℓ) := le_of_predK_eq_univ _ hcA h (by rw [e]; exact hx)
    have h2 := (mem_rmul_inv hℓ0).mp h1
    rwa [e] at h2
  · exact ⟨j, h⟩

omit [NeZero ℓ] in
theorem encard_ne_fun₂ (j₀ : Fin (ℓ + 1) → Fin (ℓ + 1)) (j₁ : Fin (ℓ + 1) → Fin (ℓ + 1) → Fin (ℓ + 1)) :
    {p : Fin (ℓ + 1) × Fin (ℓ + 1) × Fin (ℓ + 1) | p.2.1 ≠ j₀ p.1 ∧ p.2.2 ≠ j₁ p.1 p.2.1}.encard =
      ((ℓ + 1) * (ℓ * ℓ) : ℕ) := by
  have e : {p : Fin (ℓ + 1) × Fin (ℓ + 1) × Fin (ℓ + 1) | p.2.1 ≠ j₀ p.1 ∧ p.2.2 ≠ j₁ p.1 p.2.1} =
      ((Finset.univ.filter fun p : Fin (ℓ + 1) × Fin (ℓ + 1) × Fin (ℓ + 1) ↦
        p.2.1 ≠ j₀ p.1 ∧ p.2.2 ≠ j₁ p.1 p.2.1 : Finset _) : Set _) := by
    ext p; simp
  rw [e, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h1 : ∀ (k j : Fin (ℓ + 1)),
      (∑ y : Fin (ℓ + 1), if j ≠ j₀ k ∧ y ≠ j₁ k j then 1 else 0) = if j ≠ j₀ k then ℓ else 0 := by
    intro k j
    split_ifs with hj
    · have e : ∀ y, (if j ≠ j₀ k ∧ y ≠ j₁ k j then 1 else 0 : ℕ) = if y ≠ j₁ k j then 1 else 0 :=
        fun y ↦ if_congr ⟨fun h ↦ h.2, fun h ↦ ⟨hj, h⟩⟩ rfl rfl
      rw [Finset.sum_congr rfl fun y _ ↦ e y, ← Finset.card_filter, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    · exact Finset.sum_eq_zero fun y _ ↦ by simp [hj]
  have h2 : ∀ k : Fin (ℓ + 1), (∑ j : Fin (ℓ + 1), if j ≠ j₀ k then ℓ else 0) = ℓ * ℓ := by
    intro k
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  simp only [Fintype.sum_prod_type, h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- **At most `ℓ³ + ℓ² + ℓ + 1` `O`-stable over-lattices of index `ℓ⁶`** (`ℓ ∤ N`). -/
theorem encard_overModules_six (c : Commutator O N) (hℓ : ℓ.Prime) (hcop : IsCoprime N ℓ)
    (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃])
    (hb : latt b = O.toAddSubgroup) (m : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hm : ∀ i r, b i * b r = ofCoord b (m i r)) (D : ResidueData ℓ m) (F : FourData ℓ m D)
    (G : ∀ k, FourData ℓ (F.mC k) (F.D' k)) :
    (overModules O (ℓ ^ 6)).encard ≤ ℓ ^ 3 + ℓ ^ 2 + ℓ + 1 := by
  classical
  set H := rmul O.toAddSubgroup (invQ ℓ) with hHdef
  have hℓ0 := hℓ.ne_zero
  have hbO : ∀ i, b i ∈ O := fun i ↦ by
    have := basis_mem_latt b i
    rw [hb] at this
    exact this
  have hpos : ∀ i, 0 < ℓ ^ i := fun i ↦ pow_pos hℓ.pos i
  have hmemH : ∀ x, x ∈ H ↔ ℓ • x ∈ O := fun x ↦ mem_rmul_inv hℓ0
  have hHO : O.toAddSubgroup.relIndex H = ℓ ^ 4 := relIndex_inv hc₁ hc₃ Q hQ hℓ0
  have hOH : O.toAddSubgroup ≤ H := fun x hx ↦ (hmemH x).mpr (O.toAddSubgroup.nsmul_mem hx ℓ)
  have hHst : IsStable O H := rmul_left_mul (isStable_self O) _
  have hlt24 : ℓ ^ 2 < ℓ ^ 4 := Nat.pow_lt_pow_right hℓ.one_lt (by norm_num)
  have hlt46 : ℓ ^ 4 < ℓ ^ 6 := Nat.pow_lt_pow_right hℓ.one_lt (by norm_num)
  have mulL : ∀ {K : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {x}, x ∈ K → ℓ • x ∈ addL O ℓ K :=
    fun hx ↦ by rw [← mul_natCast_eq]; exact AddSubgroup.mem_sup_right (mul_mem_rmul hx _)
  -- the plane of `ℓ⁻¹O` over `L_k`
  have planeH : ∀ k, ∀ L ∈ overModules O (ℓ ^ 2),
      predK ℓ b L = (D.W k : Set (Fin 4 → ZMod ℓ)) →
      ∃ j, predK ℓ (F.C b k) H = ((F.D' k).W j : Set (Fin 4 → ZMod ℓ)) := by
    intro k L hL hk
    have hCL := F.latt_C c hℓ hcop b hb hL hk
    refine exists_plane_inv (F.D' k) b (F.C b k) hbO (F.mul_C b hm k) (isStable_self O)
      (hCL ▸ fun x hx ↦ (hmemH x).mpr (nsmul_mem_of_sq c hℓ hcop hL x hx)) (hCL ▸ hL.1) ?_ ?_
    · intro hle
      have hHL : H = L := le_antisymm (hCL ▸ hle) fun x hx ↦
        (hmemH x).mpr (nsmul_mem_of_sq c hℓ hcop hL x hx)
      have := hL.2.2
      rw [← hHL, hHO] at this
      omega
    · intro hle
      have := hL.2.2
      rw [AddSubgroup.relIndex_eq_one.mpr (hCL ▸ hle)] at this
      have := Nat.one_lt_pow (by norm_num : 2 ≠ 0) hℓ.one_lt
      omega
  -- modules of index `ℓ⁴` other than `ℓ⁻¹O`: pairs `(k, j)`
  have pair : ∀ L ∈ overModules O (ℓ ^ 4), L ≠ H → ∃ k j,
      addL O ℓ L ∈ overModules O (ℓ ^ 2) ∧
      predK ℓ b (addL O ℓ L) = (D.W k : Set (Fin 4 → ZMod ℓ)) ∧
      predK ℓ (F.C b k) L = ((F.D' k).W j : Set (Fin 4 → ZMod ℓ)) := by
    intro L hL hLH
    have hLst := isStable_of_mem_overModules hL
    rcases relIndex_addL_cases c hℓ hcop hc₁ hc₃ Q hQ hL (by norm_num) with h2 | h4
    · have h := relIndex_addL hL ℓ
      rw [h2] at h
      have hi : O.toAddSubgroup.relIndex (addL O ℓ L) = ℓ ^ 2 :=
        Nat.eq_of_mul_eq_mul_right (hpos 2) (by rw [h]; ring)
      have hL2 : addL O ℓ L ∈ overModules O (ℓ ^ 2) := ⟨le_sup_left, isStable_addL hLst ℓ, hi⟩
      obtain ⟨k, hk⟩ := exists_eq_W c hℓ hcop hc₁ hc₃ Q hQ b hb m hm D hL2
      have hCL := F.latt_C c hℓ hcop b hb hL2 hk
      have hOC : latt (F.C b k) ≤ L := hCL ▸ addL_le hL.1 ℓ
      rcases classify (F.D' k) (zero_mem_predK _ L) (fun u hu v hv ↦ add_mem_predK _ hOC hu hv)
        (fun i v hv ↦ mulV_mem_predK₂ b (F.C b k) (F.mC k) (F.mul_C b hm k) hbO hOC hLst i hv)
        with h0 | h0 | ⟨j, hj⟩
      · exfalso
        have hle := le_of_predK_eq_zero _ hOC (fun x hx ↦ hCL ▸ mulL hx) h0
        rw [hCL, ← AddSubgroup.relIndex_eq_one, h2] at hle
        have := Nat.one_lt_pow (by norm_num : 2 ≠ 0) hℓ.one_lt
        omega
      · exfalso
        apply hLH
        have hHL : H ≤ L := fun y hy ↦ le_of_predK_eq_univ _ hOC h0 (by
          rw [hCL]
          exact (le_sup_left : O.toAddSubgroup ≤ addL O ℓ L) ((hmemH y).mp hy))
        have e := AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup H L hOH hHL
        rw [hHO, hL.2.2] at e
        have h1 : H.relIndex L = 1 := (Nat.mul_eq_left (hpos 4).ne').mp e
        exact le_antisymm (AddSubgroup.relIndex_eq_one.mp h1) hHL
      · exact ⟨k, j, hL2, hk, hj⟩
    · exfalso
      have h := relIndex_addL hL ℓ
      rw [h4] at h
      have hLO : addL O ℓ L ≤ O.toAddSubgroup :=
        AddSubgroup.relIndex_eq_one.mp ((Nat.mul_eq_right (hpos 4).ne').mp h)
      apply hLH
      have hLH' : L ≤ H := fun x hx ↦ (hmemH x).mpr (hLO (mulL hx))
      have e := AddSubgroup.relIndex_mul_relIndex O.toAddSubgroup L H hL.1 hLH'
      rw [hHO, hL.2.2] at e
      have h1 : L.relIndex H = 1 := (Nat.mul_eq_left (hpos 4).ne').mp e
      exact le_antisymm hLH' (AddSubgroup.relIndex_eq_one.mp h1)
  -- the bases of the modules `L_{k,j}` of index `ℓ⁴`
  let C2 : Fin (ℓ + 1) → Fin (ℓ + 1) → Fin 4 → ℍ[ℚ, c₁, 0, c₃] := fun k j ↦ (G k).C (F.C b k) j
  have mulC2 : ∀ k j i r, b i * C2 k j r = ofCoord (C2 k j) ((G k).mC j i r) := fun k j ↦
    (G k).mul_C' b (F.C b k) (F.mul_C b hm k) j
  have latt2 : ∀ k j L, L ∈ overModules O (ℓ ^ 4) → addL O ℓ L ∈ overModules O (ℓ ^ 2) →
      predK ℓ b (addL O ℓ L) = (D.W k : Set (Fin 4 → ZMod ℓ)) →
      predK ℓ (F.C b k) L = ((F.D' k).W j : Set (Fin 4 → ZMod ℓ)) → latt (C2 k j) = L := by
    intro k j L hL hL2 hk hj
    have hCL := F.latt_C c hℓ hcop b hb hL2 hk
    exact (G k).latt_C' (F.C b k) (by rw [hCL]; exact addL_le hL.1 ℓ)
      (fun x hx ↦ by rw [hCL]; exact mulL hx) hj
  -- `ℓ K = L` forces `[K : L] = ℓ⁴`
  have not_rmul : ∀ K ∈ overModules O (ℓ ^ 6), (addL O ℓ K).relIndex K = ℓ ^ 2 →
      ¬ addL O ℓ K ≤ rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) := by
    intro K hK h2 hle
    have hKL : rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≤ addL O ℓ K := le_sup_right
    have h4 := AddSubgroup.relIndex_mul_relIndex _ _ K hKL (addL_le hK.1 ℓ)
    rw [relIndex_rmul_natCast_self hc₁ hc₃ Q hQ hℓ0 hK (hpos 6).ne',
      AddSubgroup.relIndex_eq_one.mpr hle, one_mul, h2] at h4
    omega
  -- the two cases
  set A := {K | K ∈ overModules O (ℓ ^ 6) ∧ addL O ℓ K ∈ overModules O (ℓ ^ 2)}
  set B := {K | K ∈ overModules O (ℓ ^ 6) ∧ addL O ℓ K ∈ overModules O (ℓ ^ 4)}
  have cover : overModules O (ℓ ^ 6) ⊆ A ∪ B := by
    intro K hK
    have h := relIndex_addL hK ℓ
    have hLst := isStable_addL (isStable_of_mem_overModules hK) ℓ
    rcases relIndex_addL_cases c hℓ hcop hc₁ hc₃ Q hQ hK (by norm_num) with h2 | h4
    · rw [h2] at h
      exact Or.inr ⟨hK, le_sup_left, hLst, Nat.eq_of_mul_eq_mul_right (hpos 2) (by rw [h]; ring)⟩
    · rw [h4] at h
      exact Or.inl ⟨hK, le_sup_left, hLst, Nat.eq_of_mul_eq_mul_right (hpos 4) (by rw [h]; ring)⟩
  have hidxB : ∀ K ∈ B, (addL O ℓ K).relIndex K = ℓ ^ 2 := fun K hK ↦ by
    have h := relIndex_addL hK.1 ℓ
    rw [hK.2.2.2] at h
    exact Nat.eq_of_mul_eq_mul_left (hpos 4) (by rw [h]; ring)
  -- case `A`: `K = ℓ⁻¹ L_k`
  let fA : AddSubgroup ℍ[ℚ, c₁, 0, c₃] → Fin (ℓ + 1) := fun K ↦
    if h : ∃ k, predK ℓ b (addL O ℓ K) = (D.W k : Set (Fin 4 → ZMod ℓ)) then h.choose else 0
  have hfA : ∀ K ∈ A, predK ℓ b (addL O ℓ K) = (D.W (fA K) : Set (Fin 4 → ZMod ℓ)) := by
    intro K hK
    have hex := exists_eq_W c hℓ hcop hc₁ hc₃ Q hQ b hb m hm D hK.2
    have e : fA K = hex.choose := by
      simp only [fA]
      split_ifs
      rfl
    rw [e]
    exact hex.choose_spec
  have hA_iff : ∀ K ∈ A, ∀ x, x ∈ K ↔ ℓ • x ∈ addL O ℓ K := by
    intro K hK
    have h := relIndex_addL hK.1 ℓ
    rw [hK.2.2.2] at h
    have h4 : (addL O ℓ K).relIndex K = ℓ ^ 4 :=
      Nat.eq_of_mul_eq_mul_left (hpos 2) (by rw [h]; ring)
    have hKL : rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) ≤ addL O ℓ K := le_sup_right
    have e := AddSubgroup.relIndex_mul_relIndex _ _ K hKL (addL_le hK.1.1 ℓ)
    rw [relIndex_rmul_natCast_self hc₁ hc₃ Q hQ hℓ0 hK.1 (hpos 6).ne', h4] at e
    have h1 := (Nat.mul_eq_right (hpos 4).ne').mp e
    exact mem_rmul_addL_iff hℓ0 (le_antisymm (AddSubgroup.relIndex_eq_one.mp h1) le_sup_right)
  have hAinj : Set.InjOn fA A := by
    intro K hK K' hK' hff
    have e1 := F.latt_C c hℓ hcop b hb hK.2 (hfA K hK)
    have e2 := F.latt_C c hℓ hcop b hb hK'.2 (hfA K' hK')
    rw [hff] at e1
    ext x
    rw [hA_iff K hK, hA_iff K' hK', ← e1, ← e2]
  have hAcard : A.encard ≤ ℓ + 1 := by
    refine (Set.encard_le_encard_of_injOn (Set.mapsTo_univ fA A) hAinj).trans ?_
    simp
  -- case `B`: triples `(k, j, j')`
  let j₀ : Fin (ℓ + 1) → Fin (ℓ + 1) := fun k ↦
    if hj : ∃ j, predK ℓ (F.C b k) H = ((F.D' k).W j : Set (Fin 4 → ZMod ℓ)) then hj.choose
    else 0
  let j₁ : Fin (ℓ + 1) → Fin (ℓ + 1) → Fin (ℓ + 1) := fun k j ↦
    if hj : ∃ j', predK ℓ (C2 k j) (rmul (latt (F.C b k)) (invQ ℓ)) =
        (((G k).D' j).W j' : Set (Fin 4 → ZMod ℓ)) then hj.choose else 0
  let PB : AddSubgroup ℍ[ℚ, c₁, 0, c₃] → Fin (ℓ + 1) × Fin (ℓ + 1) × Fin (ℓ + 1) → Prop :=
    fun K p ↦ addL O ℓ (addL O ℓ K) ∈ overModules O (ℓ ^ 2) ∧
      predK ℓ b (addL O ℓ (addL O ℓ K)) = (D.W p.1 : Set (Fin 4 → ZMod ℓ)) ∧
      predK ℓ (F.C b p.1) (addL O ℓ K) = ((F.D' p.1).W p.2.1 : Set (Fin 4 → ZMod ℓ)) ∧
      predK ℓ (C2 p.1 p.2.1) K = (((G p.1).D' p.2.1).W p.2.2 : Set (Fin 4 → ZMod ℓ))
  have exB : ∀ K ∈ B, ∃ p, PB K p := by
    intro K hK
    have hKst := isStable_of_mem_overModules hK.1
    have hL := hK.2
    have hLH : addL O ℓ K ≠ H := by
      intro hLH
      apply not_rmul K hK.1 (hidxB K hK)
      have hHK : H ≤ K := hLH ▸ addL_le hK.1.1 ℓ
      have hOK : O.toAddSubgroup ≤ rmul K (ℓ : ℍ[ℚ, c₁, 0, c₃]) := fun x hx ↦ by
        have e : x * invQ ℓ * (ℓ : ℍ[ℚ, c₁, 0, c₃]) = x := by rw [mul_assoc, invQ_mul hℓ0, mul_one]
        rw [← e]
        refine mul_mem_rmul (hHK ((hmemH _).mpr ?_)) _
        rw [← mul_natCast_eq, e]
        exact hx
      exact sup_le hOK le_rfl
    obtain ⟨k, j, hL2, hk, hj⟩ := pair _ hL hLH
    have hC2 := latt2 k j _ hL hL2 hk hj
    have hOC : latt (C2 k j) ≤ K := by rw [hC2]; exact addL_le hK.1.1 ℓ
    rcases classify ((G k).D' j) (zero_mem_predK _ K) (fun u hu v hv ↦ add_mem_predK _ hOC hu hv)
      (fun i v hv ↦ mulV_mem_predK₂ b (C2 k j) ((G k).mC j) (mulC2 k j) hbO hOC hKst i hv)
      with h0 | h0 | ⟨j', hj'⟩
    · exfalso
      have hle := le_of_predK_eq_zero _ hOC (fun x hx ↦ by rw [hC2]; exact mulL hx) h0
      rw [hC2, ← AddSubgroup.relIndex_eq_one, hidxB K hK] at hle
      have := Nat.one_lt_pow (by norm_num : 2 ≠ 0) hℓ.one_lt
      omega
    · exfalso
      apply not_rmul K hK.1 (hidxB K hK)
      intro y hy
      have e : y * invQ ℓ * (ℓ : ℍ[ℚ, c₁, 0, c₃]) = y := by rw [mul_assoc, invQ_mul hℓ0, mul_one]
      rw [← e]
      refine mul_mem_rmul (le_of_predK_eq_univ _ hOC h0 ?_) _
      rw [hC2, ← mul_natCast_eq, e]
      exact hy
    · exact ⟨(k, j, j'), hL2, hk, hj, hj'⟩
  let fB : AddSubgroup ℍ[ℚ, c₁, 0, c₃] → Fin (ℓ + 1) × Fin (ℓ + 1) × Fin (ℓ + 1) := fun K ↦
    if h : ∃ p, PB K p then h.choose else (0, 0, 0)
  have hfB : ∀ K ∈ B, PB K (fB K) := by
    intro K hK
    have hex := exB K hK
    have e : fB K = hex.choose := by
      simp only [fB]
      split_ifs
      rfl
    rw [e]
    exact hex.choose_spec
  have hBmaps : Set.MapsTo fB B
      {p : Fin (ℓ + 1) × Fin (ℓ + 1) × Fin (ℓ + 1) | p.2.1 ≠ j₀ p.1 ∧ p.2.2 ≠ j₁ p.1 p.2.1} := by
    intro K hK
    obtain ⟨hL2, hk, hj, hj'⟩ := hfB K hK
    set k := (fB K).1
    set j := (fB K).2.1
    set L := addL O ℓ K
    set L₂ := addL O ℓ L
    have hL : L ∈ overModules O (ℓ ^ 4) := hK.2
    have hCL := F.latt_C c hℓ hcop b hb hL2 hk
    have hC2 := latt2 k j L hL hL2 hk hj
    have hL₂L : L₂ ≤ L := addL_le hL.1 ℓ
    have hidx2 : L₂.relIndex L = ℓ ^ 2 := by
      have h := relIndex_addL hL ℓ
      rw [hL2.2.2] at h
      exact Nat.eq_of_mul_eq_mul_left (hpos 2) (by rw [h]; ring)
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · -- `L ≠ ℓ⁻¹O`
      have hex := planeH k L₂ hL2 hk
      have hj0 : predK ℓ (F.C b k) H = ((F.D' k).W (j₀ k) : Set _) := by
        have e : j₀ k = hex.choose := by
          simp only [j₀]
          split_ifs
          rfl
        rw [e]
        exact hex.choose_spec
      have hLH : L = H := by
        refine eq_of_predK_eq (F.C b k) (by rw [hCL]; exact hL₂L) (by
            rw [hCL]; exact fun x hx ↦ (hmemH x).mpr (nsmul_mem_of_sq c hℓ hcop hL2 x hx))
          (fun x hx ↦ by rw [hCL]; exact mulL hx)
          (fun x hx ↦ by rw [hCL]; exact hL2.1 ((hmemH x).mp hx)) ?_
        have heq' : j = j₀ k := heq
        rw [hj, hj0, heq']
      have := hL.2.2
      have h4 := hidxB K hK
      apply not_rmul K hK.1 h4
      have hHK : H ≤ K := hLH ▸ addL_le hK.1.1 ℓ
      refine sup_le (fun x hx ↦ ?_) le_rfl
      have e : x * invQ ℓ * (ℓ : ℍ[ℚ, c₁, 0, c₃]) = x := by rw [mul_assoc, invQ_mul hℓ0, mul_one]
      rw [← e]
      refine mul_mem_rmul (hHK ((hmemH _).mpr ?_)) _
      rw [← mul_natCast_eq, e]
      exact hx
    · -- `K ≠ ℓ⁻¹ L₂`
      have hL₂st : IsStable O L₂ := isStable_addL (isStable_of_mem_overModules hL) ℓ
      have hsub : L ≤ rmul L₂ (invQ ℓ) := fun x hx ↦ (mem_rmul_inv hℓ0).mpr (mulL hx)
      have hex : ∃ j', predK ℓ (C2 k j) (rmul (latt (F.C b k)) (invQ ℓ)) =
          (((G k).D' j).W j' : Set (Fin 4 → ZMod ℓ)) := by
        rw [hCL]
        refine exists_plane_inv ((G k).D' j) b (C2 k j) hbO (mulC2 k j) hL₂st
          (by rw [hC2]; exact hsub) (by rw [hC2]; exact hL₂L) ?_ ?_
        · rw [hC2]
          intro hle
          have hL₂ : L₂ = rmul L (ℓ : ℍ[ℚ, c₁, 0, c₃]) := by
            refine le_antisymm (fun y hy ↦ ?_) le_sup_right
            have e : y * invQ ℓ * (ℓ : ℍ[ℚ, c₁, 0, c₃]) = y := by
              rw [mul_assoc, invQ_mul hℓ0, mul_one]
            rw [← e]
            exact mul_mem_rmul (hle (mul_mem_rmul hy _)) _
          have := relIndex_rmul_natCast_self hc₁ hc₃ Q hQ hℓ0 hL (hpos 4).ne'
          rw [← hL₂, hidx2] at this
          omega
        · rw [hC2]
          intro hle
          have := hidx2
          rw [AddSubgroup.relIndex_eq_one.mpr hle] at this
          have := Nat.one_lt_pow (by norm_num : 2 ≠ 0) hℓ.one_lt
          omega
      have hj1 : predK ℓ (C2 k j) (rmul (latt (F.C b k)) (invQ ℓ)) =
          (((G k).D' j).W (j₁ k j) : Set _) := by
        have e : j₁ k j = hex.choose := by
          simp only [j₁]
          split_ifs
          rfl
        rw [e]
        exact hex.choose_spec
      rw [hCL] at hj1
      have hKeq : K = rmul L₂ (invQ ℓ) := by
        refine eq_of_predK_eq (C2 k j) (by rw [hC2]; exact addL_le hK.1.1 ℓ) (by rw [hC2]; exact hsub)
          (fun x hx ↦ by rw [hC2]; exact mulL hx)
          (fun x hx ↦ by rw [hC2]; exact hL₂L ((mem_rmul_inv hℓ0).mp hx)) ?_
        have heq' : (fB K).2.2 = j₁ k j := heq
        rw [hj', hj1, heq']
      have hLL₂ : L = L₂ := by
        show addL O ℓ K = L₂
        rw [hKeq]
        unfold addL
        rw [rmul_rmul, invQ_mul hℓ0, rmul_one]
        exact sup_eq_right.mpr hL2.1
      rw [← hLL₂, AddSubgroup.relIndex_eq_one.mpr le_rfl] at hidx2
      have := Nat.one_lt_pow (by norm_num : 2 ≠ 0) hℓ.one_lt
      omega
  have hBinj : Set.InjOn fB B := by
    intro K hK K' hK' hff
    obtain ⟨hL2, hk, hj, hj'⟩ := hfB K hK
    obtain ⟨hL2', hk', hj2, hj2'⟩ := hfB K' hK'
    rw [← hff] at hk' hj2 hj2'
    have hC2 := latt2 _ _ _ hK.2 hL2 hk hj
    have hC2' := latt2 _ _ _ hK'.2 hL2' hk' hj2
    refine eq_of_predK_eq _ (by rw [hC2]; exact addL_le hK.1.1 ℓ)
      (by rw [hC2']; exact addL_le hK'.1.1 ℓ) (fun x hx ↦ by rw [hC2]; exact mulL hx)
      (fun x hx ↦ by rw [hC2']; exact mulL hx) ?_
    rw [hj', hj2']
  have hBcard := (Set.encard_le_encard_of_injOn hBmaps hBinj).trans (encard_ne_fun₂ j₀ j₁).le
  calc (overModules O (ℓ ^ 6)).encard ≤ (A ∪ B).encard := Set.encard_le_encard cover
    _ ≤ A.encard + B.encard := Set.encard_union_le A B
    _ ≤ (ℓ + 1 : ℕ∞) + (((ℓ + 1) * (ℓ * ℓ) : ℕ) : ℕ∞) := add_le_add hAcard hBcard
    _ = ℓ ^ 3 + ℓ ^ 2 + ℓ + 1 := by push_cast; ring

end Six

end TauTrack.MassFormula
