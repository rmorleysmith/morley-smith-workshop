/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.KolyvaginDeep.StructureArith

/-!
# Descent of the `p ^ m` exponent bound on `Ш(E/ℚ)[p^∞]` for `ε = ±1`

Descends `kolyvagin_deep_sha_exponent_over_K` (`StructureArith.lean`) from `K` to `ℚ` for both
root-number signs:

* `kolyvagin_deep_sha_exponent_over_rat_of_sign_one`: for `ε = +1` (rank 1), every element of
  `Ш(E/ℚ)[p^n]` is killed by `p ^ m`.
* `kolyvagin_deep_sha_exponent_over_rat_of_sign_neg_one`: for `ε = -1` (rank 0), every element of
  `Ш(E/ℚ)[p^n]` is killed by `p ^ m`.
-/

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields IsDedekindDomain NumberField
  TauTrack.Kolyvagin TauTrack.LocalTamagawa
open scoped AdicCompletionExtension NumberField Classical

namespace TauTrack.KolyvaginDeep

private theorem torsion_over_rat_eq_zero_desc (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h2 : RhoBarSurjective W p)
    (Q : W.toAffine.Point) (hQ : p • Q = 0) : Q = 0 := by
  let P : W.TorsionCoeff p := ⟨W.basePointCoeff Q,
    AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← map_nsmul, hQ, map_zero])⟩
  obtain ⟨σ, hσ⟩ := h2 (AddEquiv.neg (W.TorsionCoeff p))
  have h1 : σ • P = P := Subtype.ext (WeierstrassCurve.smul_basePointCoeff W σ Q)
  have h2' : σ • P = -P := hσ P
  have h2P : 2 • P = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp (h1.symm.trans h2')
  have hpP : p • P = 0 := Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp P.2)
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm
  have hP : P = 0 := by
    have hord := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2P)
      (addOrderOf_dvd_of_nsmul_eq_zero hpP)
    rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hord
    exact hord
  exact W.basePointCoeff_injective ((congrArg Subtype.val hP).trans (map_zero _).symm)

/-- **Unconditional `p ^ m` exponent bound on `Ш(E/ℚ)[p^∞]` for sign `ε = +1`** (rank 1). -/
theorem kolyvagin_deep_sha_exponent_over_rat_of_sign_one {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood 1 yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy W.sha (p ^ n)), p ^ m • x = 0 := by
  have hQ_ge : ∀ {n : ℕ}, m + 1 ≤ n →
      ∀ x : AddSubgroup.torsionBy W.sha (p ^ n), p ^ m • x = 0 := fun {n} hn x ↦ by
    have ⟨hrQ, _⟩ := kolyvagin_deep_over_rat_of_sign_one hK hdiscr σ₀ W hp2 hloc h2 hB₁ pts h5
    have ⟨hrK, _, _⟩ :=
      kolyvagin_deep_over_K hK hdiscr σ₀ W hp2 hloc h2 hB₁ (by norm_num) pts h5
    have htorsQ := torsion_over_rat_eq_zero_desc W hp2 h2
    have htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0 :=
      torsion_over_K_eq_zero hK hp2 h2
    have hmnQ : IsUnit ((p ^ n : ℕ) : ℚ) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit
    have hmnK : IsUnit ((p ^ n : ℕ) : K) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit
    have hsha_eqQ : W.sha = W.shafarevichTateGroup (placeEmb (K := ℚ)) :=
      W.sha_eq_shafarevichTateGroup (placeEmb (K := ℚ))
    have hsha_eqK : (W⁄K).sha = (W⁄K).shafarevichTateGroup (placeEmb (K := K)) :=
      (W⁄K).sha_eq_shafarevichTateGroup (placeEmb (K := K))
    let eQ : AddSubgroup.torsionBy W.sha (p ^ n) ≃+
        AddSubgroup.torsionBy (W.shafarevichTateGroup (placeEmb (K := ℚ))) (p ^ n) :=
      AddEquiv.cast (M := fun G : AddSubgroup _ ↦ AddSubgroup.torsionBy G (p ^ n)) hsha_eqQ
    let eK : AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+
        AddSubgroup.torsionBy ((W⁄K).shafarevichTateGroup (placeEmb (K := K))) (p ^ n) :=
      AddEquiv.cast (M := fun G : AddSubgroup _ ↦ AddSubgroup.torsionBy G (p ^ n)) hsha_eqK
    let res : W.selmerGroup (placeEmb (K := ℚ)) (p ^ n) →+
        (W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) :=
      { toFun := fun s ↦ ⟨W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ n) s.1,
          torsionRes_sepEquiv_mem_selmerGroup_pow σ₀ W (p ^ n) s.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    have hres_inj : Function.Injective res := fun _ _ h ↦
      Subtype.ext (torsionRes_sepEquiv_injective_pow hK σ₀ W hp2 n (congrArg Subtype.val h))
    obtain ⟨s, hs⟩ := W.selmerShaMap_surjective (placeEmb (K := ℚ)) hmnQ (eQ x)
    have hkillK := kolyvagin_deep_sha_exponent_over_K hK hdiscr σ₀ W hp2 hloc h2 hB₁
      (by norm_num : (1 : ℤ) * 1 = 1) pts h5 n
    have hshaK_0 : (W⁄K).selmerShaMap (placeEmb (K := K)) (p ^ n) (p ^ m • res s) = 0 := by
      rw [map_nsmul]
      have h0 := hkillK (eK.symm ((W⁄K).selmerShaMap (placeEmb (K := K)) (p ^ n) (res s)))
      have h1 := congrArg eK h0
      rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at h1
      exact h1
    let KQ := (W.kummerSelmerMap (placeEmb (K := ℚ)) hmnQ).range
    let KK := ((W⁄K).kummerSelmerMap (placeEmb (K := K)) hmnK).range
    have hmap_le : KQ.map res ≤ KK := by
      rintro _ ⟨_, ⟨qP, rfl⟩, rfl⟩
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective qP
      refine ⟨QuotientAddGroup.mk (W.toAffine.pointMap K P), Subtype.ext ?_⟩
      change (W⁄K).kummerMap (p ^ n) hmnK (W.toAffine.pointMap K P) =
        W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ n) (W.kummerMap (p ^ n) hmnQ P)
      exact (W.torsionRes_kummerMap (sepEquiv ℚ K σ₀).toAlgHom hmnQ P).symm
    have hcard_KQ : Nat.card KQ = p ^ n := by
      have : AddGroup.FG W.toAffine.Point :=
        WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine)
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      have h1 : Nat.card KQ =
          Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) (p ^ n)).range) :=
        Nat.card_congr (Equiv.ofInjective _ (W.kummerSelmerMap_injective (placeEmb (K := ℚ)) hmnQ)).symm
      have hidx := AddSubgroup.index_range_nsmul_of_fg W.toAffine.Point (p ^ n)
      have hker : (nsmulAddMonoidHom (α := W.toAffine.Point) (p ^ n)).ker = ⊥ := by
        rw [AddSubgroup.eq_bot_iff_forall]
        intro Q hQ
        exact nsmul_pow_eq_zero_of_nsmul_eq_zero htorsQ n Q (AddMonoidHom.mem_ker.mp hQ)
      rw [hker, AddSubgroup.card_bot, mul_one, hrQ, pow_one] at hidx
      exact h1.trans hidx
    have hcard_KK : Nat.card KK = p ^ n := by
      have : AddGroup.FG (W⁄K).toAffine.Point :=
        WeierstrassCurve.Affine.fg_point_of_numberField (W := (W⁄K).toAffine)
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      have h1 : Nat.card KK =
          Nat.card ((W⁄K).toAffine.Point ⧸
            (nsmulAddMonoidHom (α := (W⁄K).toAffine.Point) (p ^ n)).range) :=
        Nat.card_congr (Equiv.ofInjective _ ((W⁄K).kummerSelmerMap_injective (placeEmb (K := K)) hmnK)).symm
      have hidx := AddSubgroup.index_range_nsmul_of_fg (W⁄K).toAffine.Point (p ^ n)
      have hker : (nsmulAddMonoidHom (α := (W⁄K).toAffine.Point) (p ^ n)).ker = ⊥ := by
        rw [AddSubgroup.eq_bot_iff_forall]
        intro Q hQ
        exact nsmul_pow_eq_zero_of_nsmul_eq_zero htorsK n Q (AddMonoidHom.mem_ker.mp hQ)
      rw [hker, AddSubgroup.card_bot, mul_one, hrK, pow_one] at hidx
      exact h1.trans hidx
    have hcard_map : Nat.card (KQ.map res) = p ^ n := by
      have h1 : Nat.card (KQ.map res) = Nat.card KQ :=
        Nat.card_congr (Equiv.ofBijective (fun a : KQ ↦ (⟨res a.1, ⟨a.1, a.2, rfl⟩⟩ : KQ.map res))
          ⟨fun _ _ h ↦ Subtype.ext (hres_inj (congrArg Subtype.val h)),
           fun ⟨_, a, ha, hy⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext hy⟩⟩).symm
      exact h1.trans hcard_KQ
    have hmap_eq : KQ.map res = KK := by
      have : Finite KK :=
        Nat.finite_of_card_ne_zero (by rw [hcard_KK]; exact pow_ne_zero n hp.out.ne_zero)
      exact AddSubgroup.eq_of_le_of_card_ge hmap_le (by rw [hcard_map, hcard_KK])
    have hmem_KK : res (p ^ m • s) ∈ KK := by
      rw [map_nsmul]
      have hker := ((W⁄K).exact_kummerSelmerMap_selmerShaMap (placeEmb (K := K)) hmnK).addMonoidHom_ker_eq
      change p ^ m • res s ∈ ((W⁄K).kummerSelmerMap (placeEmb (K := K)) hmnK).range
      rw [← hker, AddMonoidHom.mem_ker]
      exact hshaK_0
    rw [← hmap_eq] at hmem_KK
    obtain ⟨t, htKQ, hres_t⟩ := hmem_KK
    have hms_KQ : p ^ m • s ∈ KQ := (hres_inj hres_t) ▸ htKQ
    have hms_ker : p ^ m • s ∈ (W.selmerShaMap (placeEmb (K := ℚ)) (p ^ n)).ker := by
      rwa [(W.exact_kummerSelmerMap_selmerShaMap (placeEmb (K := ℚ)) hmnQ).addMonoidHom_ker_eq]
    have hx'_0 : p ^ m • eQ x = 0 := by
      rw [← hs, ← map_nsmul]
      exact hms_ker
    apply eQ.injective
    rw [map_nsmul, map_zero]
    exact hx'_0
  intro n x
  by_cases hn : m + 1 ≤ n
  · exact hQ_ge hn x
  · have hx_n : p ^ n • x.1 = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp (by simpa only [← Nat.cast_pow] using x.2)
    have hx_mem : x.1 ∈ AddSubgroup.torsionBy W.sha (p ^ (m + 1)) := by
      rw [← Nat.cast_pow, AddSubgroup.torsionBy.nsmul_iff,
        show m + 1 = n + (m + 1 - n) by omega, pow_add, mul_nsmul, hx_n, smul_zero]
    have h0 := hQ_ge le_rfl ⟨x.1, hx_mem⟩
    have hval : p ^ m • x.1 = 0 := congrArg Subtype.val h0
    exact Subtype.ext hval

/-- **Unconditional `p ^ m` exponent bound on `Ш(E/ℚ)[p^∞]` for sign `ε = -1`** (rank 0). -/
theorem kolyvagin_deep_sha_exponent_over_rat_of_sign_neg_one {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood (-1) yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    ∀ (n : ℕ) (x : AddSubgroup.torsionBy W.sha (p ^ n)), p ^ m • x = 0 := by
  have hQ_ge : ∀ {n : ℕ}, m + 1 ≤ n →
      ∀ x : AddSubgroup.torsionBy W.sha (p ^ n), p ^ m • x = 0 := fun {n} hn x ↦ by
    have ⟨hrQ, _⟩ := kolyvagin_deep_over_rat_of_sign_neg_one hK hdiscr σ₀ W hp2 hloc h2 hB₁ pts h5
    have htorsQ := torsion_over_rat_eq_zero_desc W hp2 h2
    have hmnQ : IsUnit ((p ^ n : ℕ) : ℚ) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit
    have hmnK : IsUnit ((p ^ n : ℕ) : K) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit
    have hsha_eqQ : W.sha = W.shafarevichTateGroup (placeEmb (K := ℚ)) :=
      W.sha_eq_shafarevichTateGroup (placeEmb (K := ℚ))
    have hsha_eqK : (W⁄K).sha = (W⁄K).shafarevichTateGroup (placeEmb (K := K)) :=
      (W⁄K).sha_eq_shafarevichTateGroup (placeEmb (K := K))
    let eQ : AddSubgroup.torsionBy W.sha (p ^ n) ≃+
        AddSubgroup.torsionBy (W.shafarevichTateGroup (placeEmb (K := ℚ))) (p ^ n) :=
      AddEquiv.cast (M := fun G : AddSubgroup _ ↦ AddSubgroup.torsionBy G (p ^ n)) hsha_eqQ
    let eK : AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+
        AddSubgroup.torsionBy ((W⁄K).shafarevichTateGroup (placeEmb (K := K))) (p ^ n) :=
      AddEquiv.cast (M := fun G : AddSubgroup _ ↦ AddSubgroup.torsionBy G (p ^ n)) hsha_eqK
    let res : W.selmerGroup (placeEmb (K := ℚ)) (p ^ n) →+
        (W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) :=
      { toFun := fun s ↦ ⟨W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ n) s.1,
          torsionRes_sepEquiv_mem_selmerGroup_pow σ₀ W (p ^ n) s.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    have hres_inj : Function.Injective res := fun _ _ h ↦
      Subtype.ext (torsionRes_sepEquiv_injective_pow hK σ₀ W hp2 n (congrArg Subtype.val h))
    obtain ⟨s, hs⟩ := W.selmerShaMap_surjective (placeEmb (K := ℚ)) hmnQ (eQ x)
    have hkillK := kolyvagin_deep_sha_exponent_over_K hK hdiscr σ₀ W hp2 hloc h2 hB₁
      (by norm_num : (-1 : ℤ) * (-1) = 1) pts h5 n
    have hshaK_0 : (W⁄K).selmerShaMap (placeEmb (K := K)) (p ^ n) (p ^ m • res s) = 0 := by
      rw [map_nsmul]
      have h0 := hkillK (eK.symm ((W⁄K).selmerShaMap (placeEmb (K := K)) (p ^ n) (res s)))
      have h1 := congrArg eK h0
      rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at h1
      exact h1
    have hkerK := ((W⁄K).exact_kummerSelmerMap_selmerShaMap (placeEmb (K := K)) hmnK).addMonoidHom_ker_eq
    have hmemK : p ^ m • res s ∈ ((W⁄K).kummerSelmerMap (placeEmb (K := K)) hmnK).range := by
      rw [← hkerK, AddMonoidHom.mem_ker]; exact hshaK_0
    obtain ⟨qP, hqP⟩ := hmemK
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective qP
    obtain ⟨τ, -, hτ, -, -⟩ := exists_complexConj_pow_of_isTotallyComplex σ₀ W p hp2 n
    have hfix : galoisConj ℚ K σ₀ W (p ^ n) τ (p ^ m • res s).1 = (p ^ m • res s).1 := by
      have h1 : (p ^ m • res s).1 = W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ n) (p ^ m • s).1 := by
        rw [← map_nsmul]; rfl
      rw [h1]
      exact galoisConj_torsionRes_sepEquiv σ₀ W (p ^ n) τ (p ^ m • s).1
    have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    let e₀ : K ≃ₐ[ℚ] σ₀.fieldRange := AlgEquiv.ofInjectiveField σ₀
    let σ : K ≃ₐ[ℚ] K := e₀.trans ((AlgEquiv.restrictNormal τ σ₀.fieldRange).trans e₀.symm)
    have hσ_ne : σ ≠ 1 := by
      intro h1'
      apply hτ
      rw [IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨a, rfl⟩
      have h := congrArg (fun f : K ≃ₐ[ℚ] K ↦ (e₀ (f a) : SeparableClosure ℚ)) h1'
      simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.one_apply] at h
      exact (AlgEquiv.restrictNormal_commutes τ σ₀.fieldRange (e₀ a)).symm.trans h
    have hinv : Affine.Point.map σ.toAlgHom (P + Affine.Point.map σ.toAlgHom P) =
        P + Affine.Point.map σ.toAlgHom P := by
      rw [map_add, TauTrack.Index11.map_map_of_quadratic, add_comm]
    obtain ⟨yQ', hyQ'⟩ := Affine.Point.exists_baseChange_eq_of_map_eq K hσ_ne hinv
    have hWself : W⁄ℚ = W := W.map_id
    let yQ : W.toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hWself yQ'
    have hyQ : W.toAffine.pointMap K yQ = P + Affine.Point.map σ.toAlgHom P := by
      rw [← hyQ']
      rcases yQ' with _ | ⟨a, b, hab⟩
      · change W.toAffine.pointMap K (AddEquiv.cast _ 0) = _
        rw [map_zero, map_zero, ← Affine.Point.zero_def, map_zero]
      · simp only [yQ, AddEquiv.cast_apply, Affine.Point.cast_some hWself]; rfl
    have hyQ_div : ∃ Q : W.toAffine.Point, p ^ n • Q = yQ := by
      have : AddGroup.FG W.toAffine.Point :=
        WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine)
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      have hidx := AddSubgroup.index_range_nsmul_of_fg W.toAffine.Point (p ^ n)
      have hker : (nsmulAddMonoidHom (α := W.toAffine.Point) (p ^ n)).ker = ⊥ := by
        rw [AddSubgroup.eq_bot_iff_forall]
        intro Q hQ
        exact nsmul_pow_eq_zero_of_nsmul_eq_zero htorsQ n Q (AddMonoidHom.mem_ker.mp hQ)
      rw [hker, AddSubgroup.card_bot, mul_one, hrQ, pow_zero] at hidx
      have hsub : Subsingleton (W.toAffine.Point ⧸
          (nsmulAddMonoidHom (α := W.toAffine.Point) (p ^ n)).range) :=
        (Nat.card_eq_one_iff_unique.mp hidx).1
      exact (QuotientAddGroup.eq_zero_iff
        (N := (nsmulAddMonoidHom (α := W.toAffine.Point) (p ^ n)).range) yQ).mp
        (Subsingleton.elim _ 0)
    have h2_zero : 2 • (p ^ m • res s).1 = 0 := by
      have hkum : (W⁄K).kummerMap (p ^ n) hmnK P = (p ^ m • res s).1 :=
        congrArg Subtype.val hqP
      rw [two_nsmul]
      conv_lhs => arg 1; rw [← hkum]
      conv_lhs => arg 2; rw [← hfix, ← hkum]
      rw [galoisConj_kummerMap_eq_map_pow σ₀ W hmnK τ P, ← map_add, ← hyQ,
        ← W.torsionRes_kummerMap (sepEquiv ℚ K σ₀).toAlgHom hmnQ yQ,
        (WeierstrassCurve.kummerMap_eq_zero_iff hmnQ).mpr hyQ_div, map_zero]
    have hres_0 : p ^ m • res s = 0 := by
      apply Subtype.ext
      have hcop : Nat.Coprime 2 (p ^ n) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm).pow_right n
      have hord := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2_zero)
        (addOrderOf_dvd_of_nsmul_eq_zero
          (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) (p ^ m • res s).1))
      rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hord
      exact hord
    have hs_0 : p ^ m • s = 0 := hres_inj (by rw [map_nsmul, hres_0, map_zero])
    have hx'_0 : p ^ m • eQ x = 0 := by rw [← hs, ← map_nsmul, hs_0, map_zero]
    apply eQ.injective
    rw [map_nsmul, map_zero]
    exact hx'_0
  intro n x
  by_cases hn : m + 1 ≤ n
  · exact hQ_ge hn x
  · have hx_n : p ^ n • x.1 = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp (by simpa only [← Nat.cast_pow] using x.2)
    have hx_mem : x.1 ∈ AddSubgroup.torsionBy W.sha (p ^ (m + 1)) := by
      rw [← Nat.cast_pow, AddSubgroup.torsionBy.nsmul_iff,
        show m + 1 = n + (m + 1 - n) by omega, pow_add, mul_nsmul, hx_n, smul_zero]
    have h0 := hQ_ge le_rfl ⟨x.1, hx_mem⟩
    have hval : p ^ m • x.1 = 0 := congrArg Subtype.val h0
    exact Subtype.ext hval

end TauTrack.KolyvaginDeep
