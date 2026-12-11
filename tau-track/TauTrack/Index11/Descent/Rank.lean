import TauTrack.Index11.Descent.Obstruction
import TauTrack.Index11.Descent.Count
import TauTrack.Index11.Rank
import TauTrack.Index11.Saturation
import TauTrack.S51.ShaTwo

/-!
# Complete 2-descent for `E^{(−7)}`: `rank E(ℚ(√−7)) = 1`, `E(ℚ(√−7)) ≅ ℤ ⊕ ℤ/5`, and `Ш[2] = 0`

Combining the count `#(A(S154, 2) ∩ ker N) ≤ 8` (`Count.lean`) with the local exclusions of `[η]`
and `[κ]` at `ℚ₂` and `[ηκ]` at `ℚ₇` (`Obstruction.lean`), every explicit `2`-Selmer group of
`W7 = E^{(−7)} : y² = x³ + 28x² − 7840x + 433552` has order at most `2`. Together with S48's point
of infinite order and the torsion and decomposition theorems of `Index11/Rank.lean` and
`Index11/Saturation.lean`, this gives unconditionally:

* `card_selmerGroup₂_W7_le`, `card_selmerGroup₂_W7_eq_two`: **`#Sel₂(E^{(−7)}/ℚ) = 2`**, for every
  auxiliary family `Loc` of local conditions.
* `finrank_twistModel_neg7_le_one`, `finrank_twistModel_neg7_eq_one`: **`rank E^{(−7)}(ℚ) = 1`**,
  and `nonempty_addEquiv_twistModel_neg7`: **`E^{(−7)}(ℚ) ≅ ℤ`**.
* `sha_W7_two_eq_bot`, `sha_twistModel_neg7_two_eq_bot`: **`Ш(E^{(−7)}/ℚ)[2] = 0`** (via S51's
  `ShaTwo.sha_torsionBy_two_eq_bot`).
* `finrank_curveK_neg7_eq_one`, `finrank_curve11a2_of_sq_eq_neg_seven`,
  `finrank_curve11a1_QSqrtNegSeven_eq_one`: **`rank E(ℚ(√−7)) = 1`** for `E = 11a1`.
* `nonempty_addEquiv_curveK_neg7`, `nonempty_addEquiv_curve11a2_of_sq_eq_neg_seven`,
  `nonempty_addEquiv_curve11a1_QSqrtNegSeven`: **`E(ℚ(√−7)) ≅ ℤ × ZMod 5`**.

S79 stage K3, lane A (`docs/CS-K3-INDEX-11.md` §6).
-/

open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauCeti.WorkedExamples TauTrack.S48 TauTrack.Index11
open scoped NumberField

namespace TauTrack.Index11.Descent

/-! ### `#Sel₂(W7/ℚ) ≤ 2` -/

private def MComm : Type := W7.toAffine.M

private noncomputable instance : CommGroup MComm :=
  QuotientGroup.Quotient.commGroup (powMonoidHom 2 : W7.toAffine.Aˣ →* W7.toAffine.Aˣ).range

private noncomputable def toMComm : W7.toAffine.M ≃* MComm where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- **`#Sel₂(W7/ℚ) ≤ 2`**, for every auxiliary family `Loc` of local conditions: `Sel₂ ≤ H` with
`#H ≤ 8`, and `[η], [κ], [ηκ] ∈ H` all fail `Sel₂` (at `ℚ₂` and `ℚ₇`). -/
theorem card_selmerGroup₂_W7_le {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 2 := by
  let R := (W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc).map toMComm.toMonoidHom
  let H := (W7.toAffine.selmerGroupA (𝓞 ℚ) S154 ⊓ (normM (W := W7.toAffine)).ker).map
    toMComm.toMonoidHom
  have : Finite H := by
    have := finite_H_W7
    exact Finite.of_equiv _ (Subgroup.equivMapOfInjective _ _ toMComm.injective).toEquiv
  have hR_card : Nat.card (W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = Nat.card R :=
    Nat.card_congr (Subgroup.equivMapOfInjective _ _ toMComm.injective).toEquiv
  have hH_card : Nat.card H ≤ 8 := by
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective _ _ toMComm.injective).toEquiv]
    exact card_H_W7_le
  rw [hR_card]
  refine card_le_two_of_cosets (Subgroup.map_mono (selmerGroup₂_W7_le Loc)) hH_card
    (Subgroup.mem_map_of_mem _ unitEta_mem_H) (Subgroup.mem_map_of_mem _ unitKappa_mem_H)
    (by rw [← map_pow, sq_eq_one_W7, map_one]; exact R.one_mem)
    (fun h ↦ notMem_selmerGroup₂_of_eq_eta val_unitEta Loc
      (by rw [Subgroup.mem_map_equiv] at h; exact h))
    (fun h ↦ notMem_selmerGroup₂_of_eq_kappa val_unitKappa Loc
      (by rw [Subgroup.mem_map_equiv] at h; exact h)) ?_
  rw [← map_mul, mk_unitEta_mul_mk_unitKappa]
  exact fun h ↦ notMem_selmerGroup₂_of_eq_etaKappa val_unitEtaKappa Loc
    (by rw [Subgroup.mem_map_equiv] at h; exact h)

/-! ### `rank E^{(−7)}(ℚ) = 1`, `E^{(−7)}(ℚ) ≅ ℤ`, and `Ш(E^{(−7)}/ℚ)[2] = 0` -/

/-- `W7(ℚ)` is torsion-free, whichever decidable equality the group law uses. -/
theorem torsion_W7_eq_bot [inst : DecidableEq ℚ] :
    AddCommGroup.torsion W7.toAffine.Point = ⊥ := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  rw [← baseChange_twistModel_neg7]
  exact torsion_twistModel_neg7_eq_bot

/-- `W7(ℚ)[2]` is trivial, whichever decidable equality the group law uses. -/
theorem card_ker_nsmul_two_W7 [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := W7.toAffine.Point) 2).ker = 1 := by
  have hbot : (nsmulAddMonoidHom (α := W7.toAffine.Point) 2).ker = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hP
    have h : P ∈ AddCommGroup.torsion W7.toAffine.Point :=
      (AddCommGroup.mem_torsion _).mpr
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, hP⟩)
    rw [torsion_W7_eq_bot, AddSubgroup.mem_bot] at h
    exact h
  rw [hbot, AddSubgroup.card_bot]

/-- **`rank W7(ℚ) ≤ 1`**, whichever decidable equality the group law uses. -/
theorem finrank_W7_le_one [inst : DecidableEq ℚ] :
    finrank ℤ W7.toAffine.Point ≤ 1 := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := W7.toAffine.pow_rank_le_card_selmerGroup₂ (fun _ : Unit ↦ ℝ)
  rw [@card_ker_nsmul_two_W7 fun a b ↦ Classical.propDecidable (a = b), mul_one] at h
  have h2 := h.trans (card_selmerGroup₂_W7_le _)
  by_contra hr
  rw [not_le] at hr
  have h4 := Nat.pow_le_pow_right two_pos (hr : 2 ≤ _)
  omega

/-- **`rank E^{(−7)}(ℚ) ≤ 1`** for S48's `twistModel (−7)`. -/
theorem finrank_twistModel_neg7_le_one [DecidableEq ℚ] :
    finrank ℤ ((twistModel (-7)).baseChange ℚ).toAffine.Point ≤ 1 := by
  rw [baseChange_twistModel_neg7]
  exact finrank_W7_le_one

/-- **`rank W7(ℚ) = 1`**, combining the 2-descent upper bound with S48's point of infinite order. -/
theorem finrank_W7_eq_one [inst : DecidableEq ℚ] :
    finrank ℤ W7.toAffine.Point = 1 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  have hpos : 0 < finrank ℤ W7.toAffine.Point := by
    have h := (S48.finrank_heegnerTwist_pos).1
    rwa [heegnerTwist_eq_twistModel, baseChange_twistModel_neg7] at h
  have hle := finrank_W7_le_one
  omega

/-- **`rank E^{(−7)}(ℚ) = 1`** for S48's `twistModel (−7)`. -/
theorem finrank_twistModel_neg7_eq_one [DecidableEq ℚ] :
    finrank ℤ ((twistModel (-7)).baseChange ℚ).toAffine.Point = 1 := by
  rw [baseChange_twistModel_neg7]
  exact finrank_W7_eq_one

open scoped Classical in
/-- **`#Sel₂(W7/ℚ) = 2`**, for every auxiliary family `Loc`: `2¹ · 1 ≤ #Sel₂ ≤ 2`. -/
theorem card_selmerGroup₂_W7_eq_two {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (W7.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 2 := by
  refine le_antisymm (card_selmerGroup₂_W7_le Loc) ?_
  have h := W7.toAffine.pow_rank_le_card_selmerGroup₂ Loc
  rw [@card_ker_nsmul_two_W7 fun a b ↦ Classical.propDecidable (a = b), mul_one,
    @finrank_W7_eq_one fun a b ↦ Classical.propDecidable (a = b)] at h
  simpa using h

/-- **`Ш(W7/ℚ)[2] = 0`**: `#Sel₂(W7/ℚ) ≤ 2 = 2¹ · 1` leaves no room for `2`-torsion in `Ш`. -/
theorem sha_W7_two_eq_bot : AddSubgroup.torsionBy W7.sha 2 = ⊥ := by
  refine S51.ShaTwo.sha_torsionBy_two_eq_bot W7 (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [finrank_W7_eq_one, card_ker_nsmul_two_W7]
  simpa using card_selmerGroup₂_W7_le (S51.ShaTwo.InfCompletion (K := ℚ))

/-- **`Ш(E^{(−7)}/ℚ)[2] = 0`** for S48's `twistModel (−7)` over `ℚ`. -/
theorem sha_twistModel_neg7_two_eq_bot :
    AddSubgroup.torsionBy ((twistModel (-7)).baseChange ℚ).sha 2 = ⊥ := by
  rw [baseChange_twistModel_neg7]
  exact sha_W7_two_eq_bot

/-- **`E^{(−7)}(ℚ) ≅ ℤ`**: finitely generated, torsion-free, and rank `1`. -/
theorem nonempty_addEquiv_twistModel_neg7 :
    Nonempty (((twistModel (-7)).baseChange ℚ).toAffine.Point ≃+ ℤ) := by
  have := isElliptic_twistModel (D := -7) (by norm_num)
  have hfg : AddGroup.FG ((twistModel (-7)).baseChange ℚ).toAffine.Point :=
    fg_point_of_numberField (W := ((twistModel (-7)).baseChange ℚ).toAffine)
  have : Module.Finite ℤ ((twistModel (-7)).baseChange ℚ).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  have : HasUniqueDiv ((twistModel (-7)).baseChange ℚ).toAffine.Point :=
    { nsmul_right_injective _ hn _ _ h :=
        (AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mpr
          torsion_twistModel_neg7_eq_bot).eq_of_nsmul_eq_nsmul_of_addCommute hn (.all _ _) h }
  exact ⟨(LinearEquiv.ofFinrankEq _ ℤ
    (finrank_twistModel_neg7_eq_one.trans (Module.finrank_self ℤ).symm)).toAddEquiv⟩

/-! ### `rank E(ℚ(√−7)) = 1` and `E(ℚ(√−7)) ≅ ℤ ⊕ ℤ/5` -/

/-- `(curve11a2.baseChange ℚ).baseChange K` is literally `curve11a2.baseChange K`. -/
theorem curveK_eq_baseChange (K : Type*) [Field K] [Algebra ℚ K] :
    curveK K = curve11a2.baseChange K := by
  ext <;> simp [curveK, WeierstrassCurve.baseChange, curve11a2]

/-- A finitely generated abelian group of rank `1` whose torsion subgroup has prime order `p` is
isomorphic to `ℤ × ZMod p`. -/
theorem nonempty_addEquiv_int_prod_zmod {M : Type*} [AddCommGroup M] [AddGroup.FG M]
    (hr : finrank ℤ M = 1) {p : ℕ} [Fact p.Prime] (ht : Nat.card (AddCommGroup.torsion M) = p) :
    Nonempty (M ≃+ ℤ × ZMod p) := by
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr inferInstance
  set T : Submodule ℤ M := Submodule.torsion ℤ M
  have hT_carrier : ∀ x : M, x ∈ T ↔ x ∈ AddCommGroup.torsion M := by
    intro x
    rw [Submodule.mem_torsion_iff, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    constructor
    · rintro ⟨r, hrx⟩
      have hr' : (r : ℤ) ≠ 0 := nonZeroDivisors.ne_zero r.2
      refine ⟨(r : ℤ).natAbs, Int.natAbs_pos.mpr hr', ?_⟩
      have hrx' : (r : ℤ) • x = 0 := hrx
      rcases Int.natAbs_eq (r : ℤ) with h | h
      · simpa [← natCast_zsmul, ← h] using hrx'
      · have hneg : (-(r : ℤ)) • x = 0 := by rw [neg_zsmul, hrx', neg_zero]
        have h' : (((r : ℤ).natAbs : ℤ)) = -(r : ℤ) := by omega
        simpa [← natCast_zsmul, h'] using hneg
    · rintro ⟨n, hn, hnx⟩
      refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by omega)⟩, ?_⟩
      change (n : ℤ) • x = 0
      simpa [← natCast_zsmul] using hnx
  have hT_card : Nat.card T = p := by
    have heq : (T : Type _) ≃ AddCommGroup.torsion M :=
      Equiv.subtypeEquivRight hT_carrier
    rw [Nat.card_congr heq, ht]
  have hQ_free : Module.Free ℤ (M ⧸ T) := Module.free_of_finite_type_torsion_free'
  have hQ_finrank : finrank ℤ (M ⧸ T) = 1 := by
    have hrank := Submodule.rank_quotient_add_rank T
    have hTrank : Module.rank ℤ T = 0 :=
      rank_eq_zero_iff.mpr fun x ↦ by
        obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
          ((AddCommGroup.mem_torsion _).mp ((hT_carrier x.1).mp x.2))
        exact ⟨(n : ℤ), by omega, Subtype.ext (by simpa [← natCast_zsmul] using hnx)⟩
    rw [hTrank, add_zero] at hrank
    rw [finrank, hrank, ← finrank, hr]
  let eQ : (M ⧸ T) ≃ₗ[ℤ] ℤ :=
    LinearEquiv.ofFinrankEq (M ⧸ T) ℤ (hQ_finrank.trans (Module.finrank_self ℤ).symm)
  let π : M →ₗ[ℤ] ℤ := eQ.toLinearMap.comp T.mkQ
  have hπ_surj : Function.Surjective π := eQ.surjective.comp (Submodule.mkQ_surjective T)
  have hπ_ker : ∀ x : M, π x = 0 ↔ x ∈ T := fun x ↦ by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, hg⟩ := hπ_surj 1
  let Φ : ℤ × T →+ M :=
    { toFun := fun nt ↦ nt.1 • g + nt.2.1
      map_zero' := by simp
      map_add' := fun a b ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_zsmul]
        abel }
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro a b hab
      have hπ := congrArg π hab
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zsmul, hg, smul_eq_mul,
        mul_one, (hπ_ker _).mpr a.2.2, (hπ_ker _).mpr b.2.2, add_zero] at hπ
      refine Prod.ext hπ (Subtype.ext ?_)
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hπ, add_right_inj] at hab
      exact hab
    · intro x
      have hxT : x - π x • g ∈ T := by
        rw [← hπ_ker, map_sub, map_zsmul, hg, smul_eq_mul, mul_one, sub_self]
      refine ⟨(π x, ⟨x - π x • g, hxT⟩), ?_⟩
      simp [Φ]
  have hT_cyc : IsAddCyclic T := isAddCyclic_of_prime_card hT_card
  let eT : T ≃+ ZMod p :=
    (zmodAddCyclicAddEquiv hT_cyc).symm.trans (ZMod.ringEquivCongr hT_card).toAddEquiv
  exact ⟨(AddEquiv.ofBijective Φ hΦ_bij).symm.trans (AddEquiv.prodCongr (AddEquiv.refl ℤ) eT)⟩

section QuadraticField

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] [DecidableEq K]
  [Algebra.IsQuadraticExtension ℚ K]

/-- **`rank E(K) = 1`** for `E = 11a1` over any quadratic extension `K/ℚ` containing `ω` with
`ω² = ω − 2`. -/
theorem finrank_curveK_neg7_eq_one {ω : K} (hω : ω ^ 2 = ω - 2) :
    finrank ℤ (curveK K).toAffine.Point = 1 :=
  (finrank_curveK_neg7 hω).1.trans finrank_twistModel_neg7_eq_one

/-- **`rank E(K) = 1`** for `E = 11a1` (`curve11a2.baseChange K`) over any quadratic extension
`K/ℚ` containing `t` with `t² = −7`. -/
theorem finrank_curve11a2_of_sq_eq_neg_seven {t : K} (ht : t ^ 2 = ((-7 : ℤ) : K)) :
    finrank ℤ (curve11a2.baseChange K).toAffine.Point = 1 := by
  have hω : ((t + 1) / 2) ^ 2 = (t + 1) / 2 - 2 := by
    push_cast at ht
    linear_combination ht / 4
  rw [← curveK_eq_baseChange K]
  exact finrank_curveK_neg7_eq_one hω

/-- **`#E(K)_tors = 5`** for `E = 11a1` over any quadratic extension `K/ℚ` containing `ω` with
`ω² = ω − 2`: every torsion point descends to `E(ℚ)`, whose torsion has order `5`. -/
theorem card_torsion_curveK_neg7 {ω : K} (hω : ω ^ 2 = ω - 2) :
    Nat.card (AddCommGroup.torsion (curveK K).toAffine.Point) = 5 := by
  let f : AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point →
      AddCommGroup.torsion (curveK K).toAffine.Point :=
    fun T₀ ↦ ⟨bcK K _ T₀.1, by
      rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
      obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
        ((AddCommGroup.mem_torsion _).mp T₀.2)
      exact ⟨n, hn, by rw [← map_nsmul, h0, map_zero]⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (bcK_injective (K := K) _ (congrArg Subtype.val h))
    · intro T
      obtain ⟨T₀, hT₀⟩ := exists_bcK_eq_of_isOfFinAddOrder hω ((AddCommGroup.mem_torsion _).mp T.2)
      have hT₀_tors : T₀ ∈ AddCommGroup.torsion (curve11a2.baseChange ℚ).toAffine.Point := by
        rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
        obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
          ((AddCommGroup.mem_torsion _).mp T.2)
        exact ⟨n, hn, bcK_injective (K := K) _ (by rw [map_nsmul, hT₀, h0, map_zero])⟩
      exact ⟨⟨T₀, hT₀_tors⟩, Subtype.ext hT₀⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), S48.card_torsion_curve11a2]

/-- **`E(K) ≅ ℤ × ZMod 5`** for `E = 11a1` over any quadratic extension `K/ℚ` containing `ω` with
`ω² = ω − 2`. -/
theorem nonempty_addEquiv_curveK_neg7 {ω : K} (hω : ω ^ 2 = ω - 2) :
    Nonempty ((curveK K).toAffine.Point ≃+ ℤ × ZMod 5) := by
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : (curve11a2.baseChange ℚ).IsElliptic := LargeImage.isElliptic_curve11a2
  have : (curveK K).IsElliptic := inferInstance
  have : AddGroup.FG (curveK K).toAffine.Point := fg_point_of_numberField (W := (curveK K).toAffine)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact nonempty_addEquiv_int_prod_zmod (finrank_curveK_neg7_eq_one hω)
    (card_torsion_curveK_neg7 hω)

/-- **`E(K) ≅ ℤ × ZMod 5`** for `E = 11a1` (`curve11a2.baseChange K`) over any quadratic extension
`K/ℚ` containing `t` with `t² = −7`. -/
theorem nonempty_addEquiv_curve11a2_of_sq_eq_neg_seven {t : K} (ht : t ^ 2 = ((-7 : ℤ) : K)) :
    Nonempty ((curve11a2.baseChange K).toAffine.Point ≃+ ℤ × ZMod 5) := by
  have hω : ((t + 1) / 2) ^ 2 = (t + 1) / 2 - 2 := by
    push_cast at ht
    linear_combination ht / 4
  rw [← curveK_eq_baseChange K]
  exact nonempty_addEquiv_curveK_neg7 hω

end QuadraticField

/-! ### Concrete instantiation for `K = ℚ(√−7) = QuadraticAlgebra ℚ (−2) 1` -/

section Concrete

open QuadraticAlgebra

attribute [local instance] TauTrack.Index11.fact_neg7

/-- **`rank E(ℚ(√−7)) = 1`** for `E = 11a1` over `QuadraticAlgebra ℚ (−2) 1`. -/
theorem finrank_curve11a1_QSqrtNegSeven_eq_one :
    finrank ℤ (curve11a2.baseChange (QuadraticAlgebra ℚ (-2) 1)).toAffine.Point = 1 := by
  rw [← curveK_eq_baseChange]
  exact finrank_curveK_neg7_eq_one omega_sq_neg7

/-- **`E(ℚ(√−7)) ≅ ℤ × ZMod 5`** for `E = 11a1` over `QuadraticAlgebra ℚ (−2) 1`. -/
theorem nonempty_addEquiv_curve11a1_QSqrtNegSeven :
    Nonempty ((curve11a2.baseChange (QuadraticAlgebra ℚ (-2) 1)).toAffine.Point ≃+ ℤ × ZMod 5) := by
  rw [← curveK_eq_baseChange]
  exact nonempty_addEquiv_curveK_neg7 omega_sq_neg7

end Concrete

end TauTrack.Index11.Descent
