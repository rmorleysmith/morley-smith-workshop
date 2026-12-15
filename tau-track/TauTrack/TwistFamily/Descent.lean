/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Kolyvagin.MainGood
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Sha
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Rank one and `Ш[p]` of a quadratic twist, from rank one over the quadratic field

Let `K/ℚ` be an imaginary quadratic field, `E/ℚ` an elliptic curve and `E'/ℚ` a curve that becomes
isomorphic to `E` over `K` (a quadratic twist of `E` by `K`). Fix an odd prime `p`. Suppose

* `rank E(K) = 1`, `E(K)[p] = 0` and `Ш(E/K)[p] = 0` (the output of Kolyvagin's theorem over `K`);
* `E'(ℚ)` contains a point of infinite order.

Then **`rank E'(ℚ) = 1` and `Ш(E'/ℚ)[p] = 0`** (`finrank_eq_one_and_sha_eq_bot_of_twist`).

The proof has three steps.

1. *Transport over `K`.* A change of variables `C` with `C • E'_K = E_K` is an isomorphism of curves
   over `K`. It identifies the point groups (`Affine.Point.addEquivVariableChange`), and its
   isogeny has degree one, so with its dual it identifies the Shafarevich–Tate groups (TauCeti's
   `Isogeny.Hom.shaMap`, `dual_shaMap_shaMap`). The descent sequence
   `#Sel_p = #(E(K)/pE(K)) · #Ш[p]` then gives `#Sel_p(E'/K) = p`.
2. *Restriction.* `H¹(ℚ, E'[p]) → H¹(K, E'[p])` is injective for odd `p` (the index `[K : ℚ] = 2`
   is prime to `p`) and carries Selmer classes to Selmer classes
   (`Kolyvagin.torsionRes_sepEquiv_injective`, `Kolyvagin.torsionRes_sepEquiv_mem_selmerSpace`).
   So `#Sel_p(E'/ℚ) ≤ p`.
3. *Counting over `ℚ`.* `#Sel_p(E'/ℚ) = p^{rank E'(ℚ)} · #E'(ℚ)[p] · #Ш(E'/ℚ)[p]`, and a point of
   infinite order makes the rank at least one. Every factor is then forced:
   `rank = 1`, `E'(ℚ)[p] = 0`, `Ш(E'/ℚ)[p] = 0`.

Classically this is the statement that, for odd `p`, `Sel_p(E/K)` splits under `Gal(K/ℚ)` into
`Sel_p(E/ℚ) ⊕ Sel_p(E^K/ℚ)` (restriction–corestriction; Gross, *Kolyvagin's work on modular
elliptic curves*, 1991, §§1–2, recalled). Only the injection of the minus part is used here, and
the minus part is identified through the twist itself, not through the `−1`-eigenspace.

The rank-one corollary does not use the rank of `E(ℚ)`; together with
`rank E(K) = rank E(ℚ) + rank E'(ℚ)` it recovers `rank E(ℚ) = 0`.

## Main results

* `one_le_finrank_of_not_isOfFinAddOrder`, `finiteIndex_zmultiples_of_finrank_eq_one`: a point of
  infinite order in a finitely generated group of rank one generates a subgroup of finite index.
* `torsionBy_sha_eq_bot_of_smul_eq`: `Ш(E_K)[m] = 0` passes along an isomorphism of curves.
* `card_selmerGroup_eq_prime_of_smul_eq`: `#Sel_p(E'/K) = p` from the Kolyvagin output for `E`.
* `card_selmerGroup_le_card_selmerGroup_baseChange`: `#Sel_p(E'/ℚ) ≤ #Sel_p(E'/K)` for odd `p`.
* `finrank_eq_one_and_sha_eq_bot_of_card_selmerGroup_le`: rank one and `Ш[p] = 0` from
  `#Sel_p ≤ p` and a point of infinite order, over any number field.
* `finrank_eq_one_and_sha_eq_bot_of_twist`: the theorem above.
-/

namespace TauTrack.TwistFamily

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauTrack.Kolyvagin Module NumberField
open scoped NumberField

/-! ### Finitely generated groups of rank one -/

section Groups

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

/-- **An element of infinite order forces positive rank.** -/
theorem one_le_finrank_of_not_isOfFinAddOrder {x : M} (hx : ¬ IsOfFinAddOrder x) :
    1 ≤ finrank ℤ M := by
  by_contra h
  have htors := (Module.finrank_eq_zero_iff_isTorsion (R := ℤ) (M := M)).mp (by omega)
  obtain ⟨a, ha⟩ := @htors x
  exact hx (isOfFinAddOrder_iff_zsmul_eq_zero.mpr
    ⟨a, nonZeroDivisors.coe_ne_zero a, ha⟩)

/-- **In rank one, a point of infinite order generates a subgroup of finite index.** -/
theorem finiteIndex_zmultiples_of_finrank_eq_one (hM : finrank ℤ M = 1) {x : M}
    (hx : ¬ IsOfFinAddOrder x) : (AddSubgroup.zmultiples x).FiniteIndex := by
  let N : Submodule ℤ M := Submodule.span ℤ {x}
  have hxN : x ∈ N := Submodule.mem_span_singleton_self x
  have hN1 : 1 ≤ finrank ℤ N := by
    refine one_le_finrank_of_not_isOfFinAddOrder (x := (⟨x, hxN⟩ : N)) fun h ↦ hx ?_
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp h
    exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n, hn, congrArg Subtype.val hnx⟩
  have hsum := Submodule.finrank_quotient_add_finrank N
  have hq0 : finrank ℤ (M ⧸ N) = 0 := by omega
  have htors : Module.IsTorsion ℤ (M ⧸ N) :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ) (M := M ⧸ N)).mp hq0
  have hfin : Finite (M ⧸ N) := Module.finite_of_fg_torsion _ htors
  have hNx : N.toAddSubgroup = AddSubgroup.zmultiples x := by
    ext y
    simp [N, Submodule.mem_span_singleton, AddSubgroup.mem_zmultiples_iff]
  rw [← hNx]
  have : Finite (M ⧸ N.toAddSubgroup) := hfin
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- **A generator in rank one.** If `M` is finitely generated of rank one and torsion-free, and
`g` is divisible by no prime, then `g` generates `M`. (By Cauchy's theorem a proper subgroup of
finite index has an element `x ∉ ℤg` with `qx = ag` for a prime `q`; if `q ∣ a` torsion-freeness
puts `x` in `ℤg`, and otherwise Bézout makes `g` divisible by `q`.) -/
theorem zmultiples_eq_top_of_forall_prime_nsmul_ne (hM : finrank ℤ M = 1)
    (htf : ∀ x : M, IsOfFinAddOrder x → x = 0) {g : M}
    (hg : ∀ q : ℕ, q.Prime → ∀ y : M, q • y ≠ g) : AddSubgroup.zmultiples g = ⊤ := by
  have hg0 : g ≠ 0 := fun h ↦ hg 2 Nat.prime_two 0 (by rw [smul_zero, h])
  have hgt : ¬ IsOfFinAddOrder g := fun h ↦ hg0 (htf g h)
  have hfi := finiteIndex_zmultiples_of_finrank_eq_one hM hgt
  by_contra hne
  have h1 : (AddSubgroup.zmultiples g).index ≠ 1 :=
    fun h ↦ hne (AddSubgroup.index_eq_one.mp h)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨xbar, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := M ⧸ AddSubgroup.zmultiples g) q hqd
  induction xbar using QuotientAddGroup.induction_on with
  | H x =>
  have hqx : q • (x : M ⧸ AddSubgroup.zmultiples g) = 0 := by
    rw [← hx]; exact addOrderOf_nsmul_eq_zero _
  have hx0 : (x : M ⧸ AddSubgroup.zmultiples g) ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hx
    exact hq.one_lt.ne hx
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hqx
  rw [Ne, QuotientAddGroup.eq_zero_iff] at hx0
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hqx
  by_cases hqa : (q : ℤ) ∣ a
  · obtain ⟨b, rfl⟩ := hqa
    have hzero : (q : ℤ) • (x - b • g) = 0 := by
      rw [zsmul_sub, ← mul_zsmul, natCast_zsmul, ← ha, sub_self]
    have htor : IsOfFinAddOrder (x - b • g) :=
      isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨q, by exact_mod_cast hq.ne_zero, hzero⟩
    have hxb : x = b • g := sub_eq_zero.mp (htf _ htor)
    exact hx0 (hxb ▸ AddSubgroup.zsmul_mem_zmultiples g b)
  · have hcop : IsCoprime a (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      have hnd : ¬ q ∣ a.natAbs := fun h ↦ hqa (Int.natCast_dvd.mpr h)
      exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd)).symm
    obtain ⟨u, v, huv⟩ := hcop
    refine hg q hq (u • x + v • g) ?_
    calc q • (u • x + v • g) = u • (q • x) + v • ((q : ℤ) • g) := by
          rw [nsmul_add, ← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul, smul_comm (q : ℤ) u,
            smul_comm (q : ℤ) v]
      _ = (u * a + v * q) • g := by rw [← ha, add_zsmul, mul_zsmul, mul_zsmul]
      _ = g := by rw [huv, one_zsmul]

end Groups

/-! ### Transport along an isomorphism of curves -/

section Transport

variable {F : Type} [Field F] [NumberField F]

/-- **`Ш[m]` vanishes along an isomorphism of curves**: if `C • E = E'` and `Ш(E')[m] = 0`, then
`Ш(E)[m] = 0`. The isogeny of `C` has degree one, so its map on `Ш` is injective (its dual is a
left inverse). -/
theorem torsionBy_sha_eq_bot_of_smul_eq {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
    (C : VariableChange F) (hC : C • E = E') {m : ℕ}
    (h : AddSubgroup.torsionBy E'.sha m = ⊥) : AddSubgroup.torsionBy E.sha m = ⊥ := by
  let f : Isogeny.Hom E.toAffine E'.toAffine :=
    Isogeny.Hom.ofIsogeny (Isogeny.variableChangeIsogeny C hC)
  have hdeg : f.degree = 1 := by
    simp [f, Isogeny.Hom.degree_ofIsogeny, Isogeny.degree_variableChangeIsogeny]
  rw [AddSubgroup.eq_bot_iff_forall]
  intro c hc
  have hc' : m • c = 0 := AddSubgroup.torsionBy.nsmul_iff.mp hc
  have hfc : f.shaMap c ∈ AddSubgroup.torsionBy E'.sha m := by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, hc', map_zero]
  rw [h, AddSubgroup.mem_bot] at hfc
  have hdual := f.dual_shaMap_shaMap c
  rw [hfc, map_zero, hdeg, one_smul] at hdual
  exact hdual.symm

variable [DecidableEq F]

/-- **The Kolyvagin output for `E` gives `#Sel_p(E') = p`** when `C • E' = E`: transport the rank,
the `p`-torsion and `Ш[p]`, then count with the descent sequence. -/
theorem card_selmerGroup_eq_prime_of_smul_eq {E E' : WeierstrassCurve F} [E.IsElliptic]
    [E'.IsElliptic] (C : VariableChange F) (hC : C • E' = E) {p : ℕ} [Fact p.Prime]
    (hrank : finrank ℤ E.toAffine.Point = 1)
    (htors : ∀ Q : E.toAffine.Point, p • Q = 0 → Q = 0)
    (hsha : AddSubgroup.torsionBy E.sha p = ⊥) :
    Nat.card (E'.selmerGroup (placeEmb (K := F)) p) = p := by
  have hp : p.Prime := Fact.out
  have hpF : IsUnit (p : F) := (Nat.cast_ne_zero.mpr hp.ne_zero).isUnit
  -- the point groups `E(F) ≃+ E'(F)`
  let e : E.toAffine.Point ≃+ E'.toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) hC.symm).trans
      (Affine.Point.addEquivVariableChange E' C)
  have : AddGroup.FG E'.toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := E'.toAffine)
  have hrank' : finrank ℤ E'.toAffine.Point = 1 := by
    rw [← hrank]
    exact e.symm.toIntLinearEquiv.finrank_eq
  have htors' : ∀ Q : E'.toAffine.Point, p • Q = 0 → Q = 0 := fun Q hQ ↦ by
    have h0 : p • e.symm Q = 0 := by rw [← map_nsmul, hQ, map_zero]
    have := htors _ h0
    simpa using congrArg e this
  have hsha' : AddSubgroup.torsionBy E'.sha p = ⊥ := torsionBy_sha_eq_bot_of_smul_eq C hC hsha
  have hseq := TauTrack.Szpiro.ShaFive.card_selmerGroup_eq_card_mul_card_torsionBy E'
    (placeEmb (K := F)) hpF
  rw [← E'.sha_eq_shafarevichTateGroup (placeEmb (K := F)), hsha', AddSubgroup.card_bot,
    mul_one, ← AddSubgroup.index, AddSubgroup.index_range_nsmul_of_fg E'.toAffine.Point p,
    hrank', pow_one] at hseq
  have hker : (nsmulAddMonoidHom (α := E'.toAffine.Point) p).ker = ⊥ := by
    rw [AddSubgroup.eq_bot_iff_forall]
    exact fun Q hQ ↦ htors' Q (AddMonoidHom.mem_ker.mp hQ)
  rw [hseq, hker, AddSubgroup.card_bot, mul_one]

/-- **Rank one and `Ш[p] = 0` from `#Sel_p ≤ p` and a point of infinite order**, over any number
field. Also `E(F)[p] = 0`. -/
theorem finrank_eq_one_and_sha_eq_bot_of_card_selmerGroup_le (E : WeierstrassCurve F)
    [E.IsElliptic] {p : ℕ} [Fact p.Prime]
    (hcard : Nat.card (E.selmerGroup (placeEmb (K := F)) p) ≤ p)
    {P : E.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    finrank ℤ E.toAffine.Point = 1 ∧ AddSubgroup.torsionBy E.sha p = ⊥ ∧
      ∀ Q : E.toAffine.Point, p • Q = 0 → Q = 0 := by
  have hp : p.Prime := Fact.out
  have hpF : IsUnit (p : F) := (Nat.cast_ne_zero.mpr hp.ne_zero).isUnit
  have : NeZero p := ⟨hp.ne_zero⟩
  have : AddGroup.FG E.toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := E.toAffine)
  have hr1 : 1 ≤ finrank ℤ E.toAffine.Point := one_le_finrank_of_not_isOfFinAddOrder hP
  have hseq := TauTrack.Szpiro.ShaFive.card_selmerGroup_eq_card_mul_card_torsionBy E
    (placeEmb (K := F)) hpF
  rw [← E.sha_eq_shafarevichTateGroup (placeEmb (K := F)), ← AddSubgroup.index,
    AddSubgroup.index_range_nsmul_of_fg E.toAffine.Point p] at hseq
  have : Finite (AddSubgroup.torsionBy E.sha p) := E.finite_torsionBy_sha p
  have hsha_pos : 0 < Nat.card (AddSubgroup.torsionBy E.sha p) := Nat.card_pos
  have hker_pos : 0 < Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) p).ker := by
    have : Finite (nsmulAddMonoidHom (α := E.toAffine.Point) p).ker := by
      have hfin := (AddSubgroup.index_range_nsmul_of_fg E.toAffine.Point p)
      exact Nat.finite_of_card_ne_zero (by
        intro h0
        have hidx : (nsmulAddMonoidHom (α := E.toAffine.Point) p).range.index = 0 := by
          rw [hfin, h0, mul_zero]
        have hsel : Nat.card (E.selmerGroup (placeEmb (K := F)) p) = 0 := by
          rw [TauTrack.Szpiro.ShaFive.card_selmerGroup_eq_card_mul_card_torsionBy E
            (placeEmb (K := F)) hpF, ← AddSubgroup.index, hidx, zero_mul]
        have : Finite (E.selmerGroup (placeEmb (K := F)) p) :=
          E.finite_selmerGroup_place p (placeEmb (K := F))
        exact (Nat.card_pos (α := E.selmerGroup (placeEmb (K := F)) p)).ne' hsel)
    exact Nat.card_pos
  have hpow : p ≤ p ^ finrank ℤ E.toAffine.Point :=
    le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp.pos hr1)
  set r := finrank ℤ E.toAffine.Point with hr
  set k := Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) p).ker
  set s := Nat.card (AddSubgroup.torsionBy E.sha p)
  have hle : p ^ r * k * s ≤ p := hseq ▸ hcard
  have hk1 : k = 1 := by
    by_contra hk
    have : 2 ≤ k := by omega
    have : p * 2 ≤ p ^ r * k * s := by
      calc p * 2 ≤ p ^ r * k := Nat.mul_le_mul hpow this
        _ ≤ p ^ r * k * s := Nat.le_mul_of_pos_right _ hsha_pos
    have := hp.pos
    omega
  have hs1 : s = 1 := by
    by_contra hs
    have : 2 ≤ s := by omega
    have : p * 2 ≤ p ^ r * k * s := by
      rw [hk1, mul_one]; exact Nat.mul_le_mul hpow this
    have := hp.pos
    omega
  have hr1' : r = 1 := by
    rw [hk1, hs1, mul_one, mul_one] at hle
    have hpr : p ^ r ≤ p ^ 1 := by rw [pow_one]; exact hle
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpr
    omega
  refine ⟨hr1', ?_, ?_⟩
  · rw [AddSubgroup.eq_bot_iff_forall]
    intro x hx
    have hsub : Subsingleton (AddSubgroup.torsionBy E.sha p) :=
      (Nat.card_eq_one_iff_unique.mp hs1).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : AddSubgroup.torsionBy E.sha p) 0)
  · intro Q hQ
    have hsub : Subsingleton (nsmulAddMonoidHom (α := E.toAffine.Point) p).ker :=
      (Nat.card_eq_one_iff_unique.mp hk1).1
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨Q, AddMonoidHom.mem_ker.mpr hQ⟩ : (nsmulAddMonoidHom (α := E.toAffine.Point) p).ker) 0)

end Transport

/-! ### Restriction from `ℚ` to a quadratic field -/

section Restriction

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

/-- **`#Sel_p(E/ℚ) ≤ #Sel_p(E/K)`** for a quadratic field `K` and an odd prime `p`: restriction is
injective on `H¹(ℚ, E[p])` and preserves the Selmer conditions. -/
theorem card_selmerGroup_le_card_selmerGroup_baseChange (hK : finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (E.selmerGroup (placeEmb (K := ℚ)) p) ≤
      Nat.card ((E⁄K).selmerGroup (placeEmb (K := K)) p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite ((E⁄K).selmerGroup (placeEmb (K := K)) p) :=
    (E⁄K).finite_selmerGroup_place p (placeEmb (K := K))
  let g : E.selmerGroup (placeEmb (K := ℚ)) p → (E⁄K).selmerGroup (placeEmb (K := K)) p :=
    fun x ↦ ⟨E.torsionRes (sepEquiv ℚ K σ₀).toAlgHom p x,
      (AddSubgroup.mem_toZModSubmodule p).mp (torsionRes_sepEquiv_mem_selmerSpace σ₀ E
        ((AddSubgroup.mem_toZModSubmodule p).mpr x.2))⟩
  refine Nat.card_le_card_of_injective g fun x y hxy ↦ Subtype.ext ?_
  exact torsionRes_sepEquiv_injective hK σ₀ E hp2 (congrArg Subtype.val hxy)

/-- **Rank one and `Ш[p] = 0` for a quadratic twist.** Let `K` be an imaginary quadratic field,
`E, E'` elliptic curves over `ℚ` with `C • E'_K = E_K` for a change of variables `C` over `K`, and
`p` an odd prime. If `rank E(K) = 1`, `E(K)[p] = 0` and `Ш(E/K)[p] = 0`, and `E'(ℚ)` has a point of
infinite order, then `rank E'(ℚ) = 1`, `Ш(E'/ℚ)[p] = 0` and `E'(ℚ)[p] = 0`. -/
theorem finrank_eq_one_and_sha_eq_bot_of_twist [DecidableEq K] (hK : finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) {E E' : WeierstrassCurve ℚ} [E.IsElliptic] [E'.IsElliptic]
    (C : VariableChange K) (hC : C • (E'⁄K) = E⁄K) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hrank : finrank ℤ (E⁄K).toAffine.Point = 1)
    (htors : ∀ Q : (E⁄K).toAffine.Point, p • Q = 0 → Q = 0)
    (hsha : AddSubgroup.torsionBy (E⁄K).sha p = ⊥)
    {P : E'.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    finrank ℤ E'.toAffine.Point = 1 ∧ AddSubgroup.torsionBy E'.sha p = ⊥ ∧
      ∀ Q : E'.toAffine.Point, p • Q = 0 → Q = 0 := by
  have hK' := card_selmerGroup_eq_prime_of_smul_eq C hC hrank htors hsha
  have hle := card_selmerGroup_le_card_selmerGroup_baseChange hK σ₀ E' hp2
  rw [hK'] at hle
  exact finrank_eq_one_and_sha_eq_bot_of_card_selmerGroup_le E' hle hP

end Restriction

end TauTrack.TwistFamily
