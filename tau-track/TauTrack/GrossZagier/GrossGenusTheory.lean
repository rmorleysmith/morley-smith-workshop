module

public import TauTrack.GrossZagier.QuadFieldConj
public import TauTrack.GrossZagier.GrossTraceLocal

/-!
# Level-independent genus theory for Gross–Zagier height pairings

This module consolidates all level-independent genus-theory machinery shared between the
Gross–Zagier height-pairing proofs at levels `N = 11` and `N = 37` (and arbitrary coprime levels
`N`):

1. **Prime-discriminant properties**: `dvd_of_mem_primeDiscrsOf`, `primeDiscrsOf_basic_props`,
   `primeDiscrsOf_props`, `odd_primeDiscr_natAbs`, `odd_prime_sq_ndvd_disc`,
   `even_primeDiscr_cases`, `even_primeDiscrs_sdiff_mod4`, `chiD_sq_eq_one_of_coprime`.
2. **Genus characters on `Cl(K)` and ramified primes**: `genusChar_mk0_eq_chiD`,
   `ramifiedPrimeOfDvd`, `coprime_rep_of_classGroup`, `idealClassCount_inv_pos_of_mk0`.
3. **2-adic Hensel lifting and even-genus mod-64 congruence**: `hensel_sq_add_of_dvd_eight`,
   `hensel_sq_add_fifteen`, `hensel_sq_add_39`, `even_genus_dvd64_congr`,
   `chiD_neg_eq_one_of_even_genus_congr`, `even_genus_chiD_neg_eq_one_of_norm_dvd`.
4. **Principal genus, class-pair rewriting of `grossTraceInterior`, and 2-torsion count**:
   `monoidHom_prod_apply`, `isSquare_iff_forall_genusChar_eq_one`,
   `grossTraceInterior_eq_sum_classPairs`, `card_clK_two_torsion`,
   `two_mul_card_twoTorsion_eq_two_pow`.
-/

@[expose] public section

namespace TauTrack.GrossZagier.GrossGenusTheory

open NumberField IsDedekindDomain
open TauTrack.GrossZagier.QuadFieldConj
open scoped NumberField

/-! ## Section 1: Prime-discriminant properties and quadratic character values -/

section PrimeDiscrProps

lemma dvd_of_mem_primeDiscrsOf {D : ℤ} (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) : P ∣ D := by
  rw [← GrossGenus.primeDiscrsOf_prod hD_fund]
  exact Finset.dvd_prod_of_mem _ hP

lemma primeDiscrsOf_basic_props {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) :
    let p := GrossTraceLocal.primeOfPrimeDiscr P
    p.Prime ∧ (∃ k, 1 ≤ k ∧ P.natAbs = p ^ k) ∧ P ∣ D ∧ p ∣ D.natAbs ∧
      (∀ m : ℕ, Nat.Coprime m P.natAbs ↔ Nat.Coprime m p) := by
  have hP_pd : TauCeti.Multiquadratic.IsPrimeDiscriminant P :=
    GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp_prime : (GrossTraceLocal.primeOfPrimeDiscr P).Prime :=
    GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  obtain ⟨k, hk1, hk_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hP_dvd_D : P ∣ D := dvd_of_mem_primeDiscrsOf hD_fund hP
  have hP_natAbs_dvd : P.natAbs ∣ D.natAbs := Int.natAbs_dvd_natAbs.mpr hP_dvd_D
  have hp_dvd_D : GrossTraceLocal.primeOfPrimeDiscr P ∣ D.natAbs :=
    dvd_trans (hk_eq ▸ dvd_pow_self _ (by omega)) hP_natAbs_dvd
  have hcop_iff : ∀ m : ℕ, Nat.Coprime m P.natAbs ↔ Nat.Coprime m (GrossTraceLocal.primeOfPrimeDiscr P) := by
    intro m
    rw [hk_eq]
    constructor
    · intro h; exact h.coprime_dvd_right (dvd_pow_self _ (by omega))
    · intro h; exact h.pow_right k
  exact ⟨hp_prime, ⟨k, hk1, hk_eq⟩, hP_dvd_D, hp_dvd_D, hcop_iff⟩

lemma primeDiscrsOf_props (N : ℕ) {D : ℤ} [NeZero D.natAbs]
    (_hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχN : TauTrack.S75.TwistFricke.chiD hD_fund (N : ZMod D.natAbs) = -1)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) :
    let p := GrossTraceLocal.primeOfPrimeDiscr P
    p.Prime ∧ (∃ k, 1 ≤ k ∧ P.natAbs = p ^ k) ∧ P ∣ D ∧ p ∣ D.natAbs ∧
      (∀ m : ℕ, Nat.Coprime m P.natAbs ↔ Nat.Coprime m p) ∧ p ≠ N := by
  obtain ⟨hp_prime, hk, hP_dvd_D, hp_dvd_D, hcop_iff⟩ := primeDiscrsOf_basic_props hD_fund hP
  have hp_neN : GrossTraceLocal.primeOfPrimeDiscr P ≠ N := by
    intro heq
    have hN_dvd : N ∣ D.natAbs := heq ▸ hp_dvd_D
    have hN_ne1 : N ≠ 1 := heq ▸ hp_prime.ne_one
    have hN_not_cop : ¬ Nat.Coprime N D.natAbs := by
      intro hc
      have : N ∣ 1 := hc ▸ Nat.dvd_gcd dvd_rfl hN_dvd
      exact hN_ne1 (Nat.eq_one_of_dvd_one this)
    have hN_not_unit : ¬ IsUnit ((N : ℕ) : ZMod D.natAbs) := by
      rwa [ZMod.isUnit_iff_coprime]
    have hzero : TauTrack.S75.TwistFricke.chiD hD_fund (N : ZMod D.natAbs) = 0 := by
      rw [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
      have h0 : TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD_fund ((N : ℕ) : ZMod D.natAbs) = 0 :=
        MulChar.map_nonunit _ hN_not_unit
      simpa using congrArg (fun z : ℤ ↦ (z : ℂ)) h0
    rw [hzero] at hχN
    norm_num at hχN
  exact ⟨hp_prime, hk, hP_dvd_D, hp_dvd_D, hcop_iff, hp_neN⟩

lemma chiD_sq_eq_one_of_coprime {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) {a : ℤ} (hcop : Nat.Coprime a.natAbs D.natAbs) :
    (TauTrack.S75.TwistFricke.chiD hD a) ^ 2 = 1 := by
  have h1 : TauTrack.S75.TwistFricke.chiD hD a =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD a : ℂ) := by
    rw [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  rw [h1]
  have hu : IsUnit (a : ZMod D.natAbs) := by
    rw [← ZMod.natCast_zmod_val (a : ZMod D.natAbs), ZMod.isUnit_iff_coprime]
    have hcop_z : IsCoprime a (D.natAbs : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
    have hval : Nat.Coprime (a : ZMod D.natAbs).val D.natAbs := by
      have hmod : ((a : ZMod D.natAbs).val : ℤ) ≡ a [ZMOD (D.natAbs : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      have hcop' : IsCoprime ((a : ZMod D.natAbs).val : ℤ) (D.natAbs : ℤ) := by
        obtain ⟨k, hk⟩ := hmod.symm.dvd
        obtain ⟨u, v, huv⟩ := hcop_z
        refine ⟨u, v - u * k, ?_⟩
        linear_combination huv + u * hk
      simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_abs] using hcop'
    exact hval
  obtain ⟨u, hu_eq⟩ := hu
  have hunit : IsUnit (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD (u : ZMod D.natAbs)) :=
    u.isUnit.map (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).toMonoidHom
  rcases Int.isUnit_iff.mp hunit with hval | hval
  · rw [← hu_eq, hval]; norm_num
  · rw [← hu_eq, hval]; norm_num

lemma even_primeDiscr_cases {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P = 2) :
    P = -4 ∨ P = 8 ∨ P = -8 := by
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, _, hqodd, rfl⟩
  · exact TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev
  · exfalso
    have hqabs : (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs = q :=
      TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
    rw [hqabs, hp2] at hkP_eq
    have h2q : 2 ∣ q := hkP_eq ▸ dvd_pow_self 2 (by omega)
    obtain ⟨r, hr⟩ := hqodd; obtain ⟨s, hs⟩ := h2q; omega

lemma even_primeDiscrs_sdiff_mod4 {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P = 2) :
    let D' := ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {P}, Q
    P * D' = D ∧ D' % 4 = 1 := by
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  refine ⟨?_, ?_⟩
  · have h1 : (∏ Q ∈ ({P} : Finset ℤ), Q) * (∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {P}, Q) =
        ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund, Q := by
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP)]
    rwa [Finset.prod_singleton, GrossGenus.primeDiscrsOf_prod hD_fund] at h1
  · have hprod_mod4 : ∀ s : Finset ℤ, s ⊆ GrossGenus.primeDiscrsOf hD_fund \ {P} →
        (∏ Q ∈ s, Q) % 4 = 1 := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | @insert Q s hQ ih =>
        intro hs
        rw [Finset.prod_insert hQ]
        have hQ_mem : Q ∈ GrossGenus.primeDiscrsOf hD_fund :=
          (Finset.mem_sdiff.mp (hs (Finset.mem_insert_self Q s))).1
        have hQ_neP : Q ≠ P := by
          intro h
          exact (Finset.mem_sdiff.mp (hs (Finset.mem_insert_self Q s))).2 (Finset.mem_singleton.mpr h)
        have hQ_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hQ_mem
        have hQ_odd : Q % 4 = 1 := by
          rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hQ_pd with hev | ⟨q, _, hqodd, rfl⟩
          · exfalso
            have hcop := GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP hQ_mem hQ_neP.symm
            have h2P : (2 : ℤ) ∣ P := by
              have h2nat : 2 ∣ P.natAbs := by
                rw [hkP_eq, hp2]; exact dvd_pow_self 2 (by omega)
              exact Int.natCast_dvd.mpr h2nat
            have h2Q : (2 : ℤ) ∣ Q := by
              rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl <;> decide
            have h21 : (2 : ℤ) ∣ 1 := (hcop.isUnit_of_dvd' h2P h2Q).dvd
            omega
          · have hQ_fund := hQ_pd.isFundamentalDiscr
            rcases Int.isFundamentalDiscr_iff_squarefree.mp hQ_fund with ⟨h1, _⟩ | ⟨h4, _, _⟩
            · exact h1
            · exfalso
              have h2Q : 2 ∣ (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs :=
                dvd_trans (by decide : 2 ∣ 4) (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero h4))
              rw [TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs] at h2Q
              obtain ⟨r, hr⟩ := hqodd; obtain ⟨s, hs⟩ := h2Q; omega
        have hs_mod4 := ih ((Finset.subset_insert Q s).trans hs)
        rw [Int.mul_emod, hQ_odd, hs_mod4]; norm_num
    exact hprod_mod4 _ (Finset.Subset.refl _)

lemma odd_primeDiscr_natAbs {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 2) :
    P.natAbs = GrossTraceLocal.primeOfPrimeDiscr P := by
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp_prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, hq, _, rfl⟩
  · exfalso
    have h2P : 2 ∣ P.natAbs := by
      rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl <;> decide
    rw [hkP_eq] at h2P
    exact hp2 (((Nat.dvd_prime hp_prime).mp (Nat.prime_two.dvd_of_dvd_pow h2P)).resolve_left
      (by decide) |>.symm)
  · have hqabs : (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs = q :=
      TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
    rw [hqabs] at hkP_eq ⊢
    have hdvd : GrossTraceLocal.primeOfPrimeDiscr (TauCeti.Multiquadratic.oddPrimeDiscriminant q) ∣ q := by
      conv_rhs => rw [hkP_eq]
      exact dvd_pow_self _ (by omega)
    exact ((Nat.dvd_prime hq).mp hdvd |>.resolve_left hp_prime.ne_one).symm

lemma odd_prime_sq_ndvd_disc {D : ℤ} (hD_fund : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p * p ∣ D.natAbs) := by
  intro hp2D
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨hmod, hsf, _⟩
  · have hsfN : Squarefree D.natAbs := Int.squarefree_natAbs.mpr hsf
    exact hp.ne_one (Nat.isUnit_iff.mp (hsfN p hp2D))
  · have hsfN : Squarefree (D / 4).natAbs := Int.squarefree_natAbs.mpr hsf
    have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hmod)
    have hcop : Nat.Coprime (p * p) 4 :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)).pow_right 2
    have hdiv : (D / 4).natAbs = D.natAbs / 4 := by omega
    rw [hdiv] at hsfN
    obtain ⟨k, hk⟩ := h4D
    have hp2_4 : p * p ∣ D.natAbs / 4 := by
      rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 4)]
      exact hcop.dvd_of_dvd_mul_left (hk ▸ hp2D)
    exact hp.ne_one (Nat.isUnit_iff.mp (hsfN p hp2_4))

end PrimeDiscrProps

/-! ## Section 2: Genus characters on `Cl(K)`, ramified primes, and coprime representatives -/

section GenusCharAndRamified

set_option maxHeartbeats 800000 in
lemma genusChar_mk0_eq_chiD {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (hcop : Nat.Coprime (Ideal.absNorm I.1) (GrossTraceLocal.primeOfPrimeDiscr P)) :
    let hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
    (GrossGenus.genusCharClassGroup hD_neg hD_fund
      (Finset.singleton_subset_iff.mpr hP) (ClassGroup.mk0 I) : ℂ) =
      TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I.1) := by
  intro hP_fund
  let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp_prime : (GrossTraceLocal.primeOfPrimeDiscr P).Prime :=
    GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hcop_P_iff : ∀ m : ℕ,
      Nat.Coprime m P.natAbs ↔ Nat.Coprime m (GrossTraceLocal.primeOfPrimeDiscr P) := fun m ↦ by
    rw [hkP_eq]
    exact ⟨fun h ↦ h.coprime_dvd_right (dvd_pow_self _ (by omega)), fun h ↦ h.pow_right kP⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let χP : ClassGroup (𝓞 K) →* ℤˣ :=
    GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
  suffices h : ∀ (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥),
      Nat.Coprime (Ideal.absNorm J) (GrossTraceLocal.primeOfPrimeDiscr P) →
      (χP (ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩) : ℂ) =
        TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm J) by
    exact h I.1 (nonZeroDivisors.ne_zero I.2) hcop
  intro J hJ hJ_cop
  classical
  refine UniqueFactorizationMonoid.induction_on_prime (α := Ideal (𝓞 K)) J
    (fun h ↦ absurd Submodule.zero_eq_bot h) ?_ ?_ hJ hJ_cop
  · intro u hu _ _
    have hu_top : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu_top
    have hmk : ClassGroup.mk0 (⟨⊤, mem_nonZeroDivisors_of_ne_zero top_ne_bot⟩ :
        nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]; exact ⟨1, by simp⟩
    rw [hmk, map_one, Ideal.absNorm_top]; simp
  · intro a 𝔮 ha h𝔮 ih _ hqa_cop
    have h𝔮_ne : 𝔮 ≠ ⊥ := h𝔮.ne_zero
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime h𝔮
    rw [map_mul] at hqa_cop ⊢
    have h𝔮_cop : Nat.Coprime (Ideal.absNorm 𝔮) (GrossTraceLocal.primeOfPrimeDiscr P) :=
      (Nat.coprime_mul_iff_left.mp hqa_cop).1
    have ha_cop : Nat.Coprime (Ideal.absNorm a) (GrossTraceLocal.primeOfPrimeDiscr P) :=
      (Nat.coprime_mul_iff_left.mp hqa_cop).2
    have hmk_mul : ClassGroup.mk0 (⟨𝔮 * a, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h𝔮_ne ha)⟩ :
        nonZeroDivisors (Ideal (𝓞 K))) =
        ClassGroup.mk0 ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ *
        ClassGroup.mk0 ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ := by
      rw [← map_mul]; rfl
    rw [hmk_mul, map_mul, Units.val_mul, Int.cast_mul, Nat.cast_mul, map_mul, ih ha ha_cop]
    congr 1
    have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne
    have hN_gt1 : 1 < Ideal.absNorm 𝔮 := by
      by_contra hle; exact h𝔮_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by
        have := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne); omega))
    have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ 𝔮 := ⟨Ideal.absNorm 𝔮, hN_gt1, Ideal.absNorm_mem 𝔮⟩
    let q := Nat.find hex
    have hq_spec := Nat.find_spec hex
    have hq_prime : q.Prime := by
      rw [Nat.prime_def_lt']
      refine ⟨hq_spec.1, fun d hd1 hd_lt hdvd ↦ ?_⟩
      obtain ⟨m, hm⟩ := hdvd
      have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ 𝔮 := by
        have : (q : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
        rw [← this]; exact hq_spec.2
      rcases h𝔮_prime.mem_or_mem hmul with h | h
      · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
      · have hm1 : 1 < m := by nlinarith
        have hm_lt : m < q := by nlinarith
        exact Nat.find_min hex hm_lt ⟨hm1, h⟩
    have hnorm_q : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ 2 := by
      rw [Ideal.absNorm_span_singleton]
      have hpeq : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by norm_cast
      rw [hpeq, Algebra.norm_algebraMap]
      have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
        have := NumberField.RingOfIntegers.rank K
        rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
      rw [hfin]; simp
    obtain ⟨𝔮', h𝔮'⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_spec.2))
    have hprod_norm : Ideal.absNorm 𝔮 * Ideal.absNorm 𝔮' = q ^ 2 := by
      have := congrArg Ideal.absNorm h𝔮'; rw [map_mul, hnorm_q] at this; exact this.symm
    rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔮', hprod_norm.symm⟩ with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk_eq; omega
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [pow_one] at hk_eq
      have h𝔮'_norm : Ideal.absNorm 𝔮' = q := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      have h𝔮'_ne : 𝔮' ≠ ⊥ := by
        intro hb; rw [hb, Ideal.absNorm_bot] at h𝔮'_norm; exact hq_prime.ne_zero h𝔮'_norm.symm
      have hqp_ne : q ≠ GrossTraceLocal.primeOfPrimeDiscr P := by
        intro heq; rw [hk_eq, heq, Nat.coprime_self] at h𝔮_cop
        exact hp_prime.ne_one h𝔮_cop
      have hq_cop_P : Nat.Coprime q P.natAbs :=
        (hcop_P_iff q).mpr ((Nat.coprime_primes hq_prime hp_prime).mpr hqp_ne)
      have hfiber_q : ∀ L : nonZeroDivisors (Ideal (𝓞 K)), Ideal.absNorm L.1 = q →
          L.1 = 𝔮 ∨ L.1 = 𝔮' := by
        intro L hLq
        have hL_ne : L.1 ≠ ⊥ := by
          intro hb; rw [hb, Ideal.absNorm_bot] at hLq; exact hq_prime.ne_zero hLq.symm
        have hq_mem : (q : 𝓞 K) ∈ L.1 := by rw [← hLq]; exact Ideal.absNorm_mem L.1
        have hdvd : L.1 ∣ 𝔮 * 𝔮' := by
          rw [← h𝔮']; exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem))
        have hL_ne_top : L.1 ≠ ⊤ := by
          intro ht; rw [ht, Ideal.absNorm_top] at hLq; exact hq_prime.ne_one hLq.symm
        have hL_prime : L.1.IsPrime := by
          refine Ideal.IsMaximal.isPrime ⟨⟨hL_ne_top, fun M hLM ↦ ?_⟩⟩
          obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hLM.le
          have hm := congrArg Ideal.absNorm hN; rw [map_mul, hLq] at hm
          rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
          · exact Ideal.absNorm_eq_one_iff.mp h1
          · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
            rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hLM.ne hN
        rw [Ideal.dvd_iff_le] at hdvd
        rcases hL_prime.mul_le.mp hdvd with hle | hle
        · left; exact ((h𝔮_prime.isMaximal h𝔮_ne).eq_of_le hL_prime.ne_top hle).symm
        · have h𝔮'_ne_top : 𝔮' ≠ ⊤ := by
            intro ht; rw [ht, Ideal.absNorm_top] at h𝔮'_norm; exact hq_prime.ne_one h𝔮'_norm.symm
          have h𝔮'_prime : 𝔮'.IsPrime := by
            refine Ideal.IsMaximal.isPrime ⟨⟨h𝔮'_ne_top, fun M hM ↦ ?_⟩⟩
            obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hM.le
            have hm := congrArg Ideal.absNorm hN; rw [map_mul, h𝔮'_norm] at hm
            rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
            · exact Ideal.absNorm_eq_one_iff.mp h1
            · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
              rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hM.ne hN
          right; exact ((h𝔮'_prime.isMaximal h𝔮'_ne).eq_of_le hL_prime.ne_top hle).symm
      let 𝔮₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩
      let 𝔮'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮', mem_nonZeroDivisors_of_ne_zero h𝔮'_ne⟩
      have hχ_eq : χP (ClassGroup.mk0 𝔮'₀) = χP (ClassGroup.mk0 𝔮₀) := by
        have h1 : ClassGroup.mk0 𝔮₀ * ClassGroup.mk0 𝔮'₀ = 1 := by
          rw [← map_mul, ClassGroup.mk0_eq_one_iff]
          exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
        have h2 : ClassGroup.mk0 𝔮'₀ = (ClassGroup.mk0 𝔮₀)⁻¹ := eq_inv_of_mul_eq_one_right h1
        rw [h2, map_inv]
        rcases Int.units_eq_one_or (χP (ClassGroup.mk0 𝔮₀)) with hv | hv <;> simp [hv]
      have hgen := GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) q
      dsimp only at hgen
      have hlhs : ∑ A : ClassGroup (𝓞 K),
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) *
            (GrossGenus.idealClassCount (D := D) A q : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
        have hfib : ∀ A : ClassGroup (𝓞 K),
            (χP A : ℂ) * (GrossGenus.idealClassCount (D := D) A q : ℂ) =
              ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
                (χP (ClassGroup.mk0 L) : ℂ) := by
          intro A
          rw [GrossGenus.idealClassCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L hL ↦ ?_
          rw [Finset.mem_filter] at hL; simp [hL.2]
        change ∑ A : ClassGroup (𝓞 K), (χP A : ℂ) * (GrossGenus.idealClassCount (D := D) A q : ℂ) = _
        simp_rw [hfib]
        have hfw : ∑ A : ClassGroup (𝓞 K),
            ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
              (χP (ClassGroup.mk0 L) : ℂ) =
            ∑ L ∈ Ideal.absNormFiber (𝓞 K) q, (χP (ClassGroup.mk0 L) : ℂ) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        rw [hfw]
        have hconst : ∀ L ∈ Ideal.absNormFiber (𝓞 K) q,
            (χP (ClassGroup.mk0 L) : ℂ) = (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
          intro L hL
          rcases hfiber_q L (Ideal.mem_absNormFiber.mp hL) with h1 | h1
          · have : L = 𝔮₀ := Subtype.ext h1; rw [this]
          · have : L = 𝔮'₀ := Subtype.ext h1; rw [this, hχ_eq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      set D₁ := ∏ Q ∈ ({P} : Finset ℤ), Q
      set D₂ := ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {P}, Q
      have h₁_fund := GrossGenus.isFundamentalDiscr_prod_subset hD_fund (Finset.singleton_subset_iff.mpr hP)
      have h₂_fund := GrossGenus.isFundamentalDiscr_prod_subset hD_fund
        (Finset.sdiff_subset (s := GrossGenus.primeDiscrsOf hD_fund) (t := {P}))
      let : NeZero D₁.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr h₁_fund
      let : NeZero D₂.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr h₂_fund
      have hP_prod : D₁ = P := Finset.prod_singleton _ _
      have hrG_q : GrossGenus.rGenus D₁ D₂ h₁_fund h₂_fund q =
          TauTrack.S75.TwistFricke.chiD hP_fund q + TauTrack.S75.TwistFricke.chiD h₂_fund q := by
        rw [GrossGenus.rGenus, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp only [Nat.div_one, Nat.div_self hq_prime.pos, Nat.cast_one, map_one, one_mul, mul_one]
        have hcongr : TauTrack.S75.TwistFricke.chiD h₁_fund q = TauTrack.S75.TwistFricke.chiD hP_fund q := by
          have : ∀ (E₁ E₂ : ℤ) [NeZero E₁.natAbs] [NeZero E₂.natAbs]
              (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂) (_ : E₁ = E₂),
              TauTrack.S75.TwistFricke.chiD h₁ q = TauTrack.S75.TwistFricke.chiD h₂ q := by
            rintro E₁ E₂ _ _ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hP_prod
        rw [hcongr, add_comm]
      have hgen' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          TauTrack.S75.TwistFricke.chiD hP_fund q + TauTrack.S75.TwistFricke.chiD h₂_fund q := by
        rw [← hlhs, ← hrG_q]; exact hgen
      have hcard_rK : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) =
          1 + TauTrack.S75.TwistFricke.chiD hD_fund q := by
        have h1 := sum_idealClassCount_eq_rK hD_neg hD_fund hq_prime.pos
        have hsum_card : ∑ A : ClassGroup (𝓞 K), (GrossGenus.idealClassCount (D := D) A q : ℂ) =
            ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) := by
          have hfib : ∀ A : ClassGroup (𝓞 K), (GrossGenus.idealClassCount (D := D) A q : ℂ) =
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) := by
            intro A
            change (((Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A)).card : ℂ) = _
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            simp only [Nat.cast_one]
          simp_rw [hfib]
          have hfw : ∑ A : ClassGroup (𝓞 K),
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) =
              ∑ _ ∈ Ideal.absNormFiber (𝓞 K) q, (1 : ℂ) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
          rw [hfw, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_card] at h1
        rw [h1, RankinSelbergOne.rK, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp
      have hcop_P_D₂ : IsCoprime P D₂ := by
        have := GrossGenus.isCoprime_prod_sdiff hD_fund (Finset.singleton_subset_iff.mpr hP)
        rwa [Finset.prod_singleton] at this
      have hPD₂ : P * D₂ = D := by
        have h1 : (∏ Q ∈ ({P} : Finset ℤ), Q) * D₂ = ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund, Q := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP)]
        rwa [Finset.prod_singleton, GrossGenus.primeDiscrsOf_prod hD_fund] at h1
      have hchi_mul : TauTrack.S75.TwistFricke.chiD hD_fund (q : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) * TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ) := by
        have hmul := TauCeti.Multiquadratic.fundamentalDiscriminantChar_mul hP_fund h₂_fund hcop_P_D₂ (q : ℤ)
        have hcongr : TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD_fund (q : ℤ) =
            TauCeti.Multiquadratic.fundamentalDiscriminantChar (P * D₂) (hP_fund.mul h₂_fund hcop_P_D₂) (q : ℤ) := by
          have : ∀ (E₁ E₂ : ℤ) (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂)
              (_ : E₁ = E₂),
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₁ h₁ (q : ℤ) =
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₂ h₂ (q : ℤ) := by
            rintro E₁ E₂ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hPD₂.symm
        simp only [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
        rw [← Int.cast_mul]
        congr 1
        exact hcongr.trans hmul
      have hchiP_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      have hcard_pos : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) ≠ 0 := by
        have hmem : 𝔮₀ ∈ Ideal.absNormFiber (𝓞 K) q := Ideal.mem_absNormFiber.mpr hk_eq
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨𝔮₀, hmem⟩).ne'
      have hmagic : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) + TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ) := by
        have hcr : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) = 1 + TauTrack.S75.TwistFricke.chiD hD_fund (q : ℤ) := by
          simpa using hcard_rK
        rw [hcr, hchi_mul]
        linear_combination (TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ)) * hchiP_sq
      have hmul_eq : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) := by
        have hgen'' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
            TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) + TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ) := by
          simpa using hgen'
        exact hgen''.trans hmagic.symm
      rw [hk_eq]
      have hres := mul_left_cancel₀ hcard_pos hmul_eq
      simpa using hres
    · have h𝔮'1 : Ideal.absNorm 𝔮' = 1 := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp h𝔮'1, Ideal.mul_top] at h𝔮'
      have hmk1 : ClassGroup.mk0 (⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ :
          nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
        rw [ClassGroup.mk0_eq_one_iff]; exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
      rw [hmk1, map_one, Units.val_one, Int.cast_one, hk_eq, Nat.cast_pow, map_pow]
      have hq_cop_P : Nat.Coprime q P.natAbs := by
        rw [hk_eq] at h𝔮_cop
        exact (hcop_P_iff q).mpr (Nat.Coprime.coprime_dvd_left (dvd_pow_self q (by decide : 2 ≠ 0)) h𝔮_cop)
      have hsq : (TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      simpa using hsq.symm

set_option maxHeartbeats 800000 in
/-- For every `P ∈ primeDiscrsOf hD_fund` (odd or even) with `p = primeOfPrimeDiscr P`,
there exists a ramified prime ideal `𝔭` above `p` (`𝔭 * 𝔭 = (p)`, `absNorm 𝔭 = p`, `conjIdeal 𝔭 = 𝔭`)
and an ideal `J₀` in the same class with `Nat.Coprime (absNorm J₀) p`. -/
lemma ramifiedPrimeOfDvd {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let p := GrossTraceLocal.primeOfPrimeDiscr P
    ∃ (𝔭 J₀ : nonZeroDivisors (Ideal (𝓞 K))),
      𝔭.1.IsPrime ∧ Ideal.absNorm 𝔭.1 = p ∧ 𝔭.1 * 𝔭.1 = Ideal.span {(p : 𝓞 K)} ∧
      conjIdeal 𝔭.1 = 𝔭.1 ∧
      Nat.Coprime (Ideal.absNorm J₀.1) p ∧ ClassGroup.mk0 J₀ = ClassGroup.mk0 𝔭 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp : (GrossTraceLocal.primeOfPrimeDiscr P).Prime :=
    GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hP_dvd_D : P ∣ D := dvd_of_mem_primeDiscrsOf hD_fund hP
  have hp_dvd_D : p ∣ D.natAbs :=
    dvd_trans (hkP_eq ▸ dvd_pow_self _ (by omega)) (Int.natAbs_dvd_natAbs.mpr hP_dvd_D)
  have hπ_ex : ∃ πK : 𝓞 K, πK ∉ Ideal.span {(p : 𝓞 K)} ∧
      (∃ u : 𝓞 K, πK * πK = (p : 𝓞 K) * u) ∧
      (∃ m₀ : ℕ, Ideal.absNorm (Ideal.span {πK}) = p * m₀ ∧ Nat.Coprime m₀ p) ∧
      conjOK πK ∈ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} := by
    by_cases hp2 : p = 2
    · have hD_even : 4 ∣ D := by
        rcases even_primeDiscr_cases hD_fund hP hp2 with rfl | rfl | rfl
        · exact dvd_trans (by decide : (4 : ℤ) ∣ -4) hP_dvd_D
        · exact dvd_trans (by decide : (4 : ℤ) ∣ 8) hP_dvd_D
        · exact dvd_trans (by decide : (4 : ℤ) ∣ -8) hP_dvd_D
      obtain ⟨d₀, hd₀⟩ := hD_even
      have hω_int : IsIntegral ℤ (⟨0, (1 / 2 : ℚ)⟩ : K) := by
        rw [mem_O_K_iff_exists_int hD_neg hD_fund]
        refine ⟨-2 * d₀, 1, ?_⟩
        change (⟨0, (1 / 2 : ℚ)⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ⟨((-2 * d₀ : ℤ) : ℚ), 0⟩ + ⟨(1 : ℚ), 0⟩ * omegaD D
        ext
        · simp only [omegaD, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, hd₀]
          push_cast; ring
        · simp only [omegaD, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul]
          ring
      let ωK : 𝓞 K := ⟨⟨0, (1 / 2 : ℚ)⟩, hω_int⟩
      have hω_sq : ωK * ωK = (d₀ : 𝓞 K) := by
        apply Subtype.ext
        change (⟨0, (1 / 2 : ℚ)⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) * ⟨0, (1 / 2 : ℚ)⟩ =
          ⟨(d₀ : ℚ), 0⟩
        ext
        · simp only [QuadraticAlgebra.re_mul, hd₀]; push_cast; ring
        · simp only [QuadraticAlgebra.im_mul]; ring
      have hω_not_span : ∀ a : ℤ, (a : 𝓞 K) + ωK ∉ Ideal.span {(p : 𝓞 K)} := by
        intro a hmem
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
        obtain ⟨x, y, hxy⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund (r : K)).mp
          (NumberField.RingOfIntegers.isIntegral r).algebraMap
        have him : (1 / 2 : ℚ) = 2 * ((y : ℚ) * (1 / 2)) := by
          have hval : ((a : 𝓞 K) + ωK : K) = (p : K) * (r : K) := congrArg (fun z : 𝓞 K ↦ (z : K)) hr
          have hl : (((a : 𝓞 K) + ωK : K)).im = 1 / 2 := by
            change ((a : QuadraticAlgebra ℚ (D : ℚ) 0) + ⟨0, 1 / 2⟩).im = 1 / 2
            simp [QuadraticAlgebra.im_intCast]
          have hrim : (r : K).im = (y : ℚ) * (1 / 2) := by
            rw [hxy]
            change ((x : QuadraticAlgebra ℚ (D : ℚ) 0) + (y : QuadraticAlgebra ℚ (D : ℚ) 0) * omegaD D).im = _
            simp [omegaD, QuadraticAlgebra.im_intCast]
          have hr' : ((p : K) * (r : K)).im = 2 * (r : K).im := by
            rw [hp2]
            change (((2 : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0) * (r : K)).im = 2 * (r : K).im
            rw [Nat.cast_ofNat, two_mul]; simp; ring
          have := congrArg QuadraticAlgebra.im hval
          rw [hl, hr', hrim] at this
          exact this
        have : (1 : ℚ) = 2 * (y : ℚ) := by linarith
        have : (1 : ℤ) = 2 * y := by exact_mod_cast this
        omega
      have hd₀_sqfree : ¬ (4 : ℤ) ∣ d₀ := by
        intro h4d
        obtain ⟨r, rfl⟩ := h4d
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, hsf, _⟩
        · omega
        · have hdiv : D / 4 = 4 * r := by omega
          rw [hdiv] at hsf
          have h2u : IsUnit (2 : ℤ) := hsf 2 ⟨r, by ring⟩
          rcases Int.isUnit_iff.mp h2u with h | h <;> omega
      by_cases hd₀_even : (2 : ℤ) ∣ d₀
      · obtain ⟨k₀, hk₀⟩ := hd₀_even
        have hk₀_odd : Odd k₀.natAbs := by
          by_contra hev
          rw [Nat.not_odd_iff_even] at hev
          obtain ⟨r, hr⟩ := even_iff_two_dvd.mp hev
          have : (2 : ℤ) ∣ k₀ := Int.natCast_dvd.mpr ⟨r, by omega⟩
          obtain ⟨s, rfl⟩ := this
          exact hd₀_sqfree ⟨s, by omega⟩
        refine ⟨ωK, by simpa using hω_not_span 0, ⟨(k₀ : 𝓞 K), by rw [hω_sq, hp2, hk₀]; push_cast; rfl⟩,
          ⟨k₀.natAbs, ?_, by rw [hp2]; exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h ↦ by
            obtain ⟨r, hr⟩ := hk₀_odd; obtain ⟨s, hs⟩ := h; omega)).symm⟩, ?_⟩
        · rw [hp2]
          have hnorm := absNorm_span_singleton_eq_norm_K hD_neg ωK
          have hval : (ωK.1.re ^ 2 - (D : ℚ) * ωK.1.im ^ 2) = (-d₀ : ℚ) := by
            change (0 : ℚ) ^ 2 - (D : ℚ) * (1 / 2) ^ 2 = -d₀; rw [hd₀]; push_cast; ring
          rw [hval] at hnorm
          have hpos : 0 < -d₀ := by omega
          have hnat : (Ideal.absNorm (Ideal.span {ωK}) : ℤ) = -d₀ := by exact_mod_cast hnorm
          have hnat' : Ideal.absNorm (Ideal.span {ωK}) = (-d₀).natAbs := by omega
          rw [hnat', Int.natAbs_neg, hk₀, Int.natAbs_mul]; norm_num
        · have hconj : conjOK ωK = -ωK := by
            apply Subtype.ext; change (⟨ωK.1.re, -ωK.1.im⟩ : K) = -ωK.1
            dsimp only [K]; ext <;> simp [ωK]
          rw [hconj]
          exact Ideal.mem_sup_right (Submodule.neg_mem _ (Ideal.subset_span rfl))
      · have hd₀_mod4 : d₀ % 4 = 3 := by
          rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨hmod, _⟩ | ⟨_, _, h4⟩
          · omega
          · have hdiv : D / 4 = d₀ := by omega
            rw [hdiv] at h4
            have h2 : d₀ % 2 ≠ 0 := fun h ↦ hd₀_even (Int.dvd_of_emod_eq_zero h)
            rcases h4 with h | h <;> omega
        have h1d₀ : (2 : ℤ) ∣ 1 + d₀ := ⟨(1 + d₀) / 2, by omega⟩
        obtain ⟨k₁, hk₁⟩ := h1d₀
        have hnorm_val : (1 - d₀) = 2 * ((1 - d₀) / 2) ∧ Odd ((1 - d₀) / 2).natAbs := by
          constructor <;> [omega; skip]
          have : ((1 - d₀) / 2) % 2 = 1 := by omega
          have hpos : 0 ≤ (1 - d₀) / 2 := by omega
          exact ⟨(((1 - d₀) / 2).natAbs - 1) / 2, by omega⟩
        refine ⟨1 + ωK, by simpa using hω_not_span 1,
          ⟨(k₁ : 𝓞 K) + ωK, ?_⟩,
          ⟨((1 - d₀) / 2).natAbs, ?_, ?_⟩, ?_⟩
        · rw [hp2]; push_cast
          calc (1 + ωK) * (1 + ωK) = 1 + 2 * ωK + ωK * ωK := by ring
            _ = (1 + (d₀ : 𝓞 K)) + 2 * ωK := by rw [hω_sq]; ring
            _ = 2 * ((k₁ : 𝓞 K) + ωK) := by
                have : (1 + (d₀ : 𝓞 K)) = 2 * (k₁ : 𝓞 K) := by exact_mod_cast hk₁
                rw [this]; ring
        · rw [hp2]
          have hnorm := absNorm_span_singleton_eq_norm_K hD_neg (1 + ωK)
          have hval : ((1 + ωK).1.re ^ 2 - (D : ℚ) * (1 + ωK).1.im ^ 2) = (1 - d₀ : ℚ) := by
            change ((1 : ℚ) + 0) ^ 2 - (D : ℚ) * (0 + 1 / 2) ^ 2 = 1 - d₀
            rw [hd₀]; push_cast; ring
          rw [hval] at hnorm
          have hpos : 0 < 1 - d₀ := by omega
          have hnat : (Ideal.absNorm (Ideal.span {1 + ωK}) : ℤ) = 1 - d₀ := by exact_mod_cast hnorm
          have hnat' : Ideal.absNorm (Ideal.span {1 + ωK}) = (1 - d₀).natAbs := by omega
          rw [hnat', hnorm_val.1, Int.natAbs_mul]; norm_num
        · rw [hp2]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h ↦ by
            obtain ⟨r, hr⟩ := hnorm_val.2; obtain ⟨s, hs⟩ := h; omega)).symm
        · have hconj : conjOK (1 + ωK) = (2 : 𝓞 K) - (1 + ωK) := by
            apply Subtype.ext
            change (⟨((⟨(1 : ℚ), 0⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) + ⟨0, 1 / 2⟩).re,
              -((⟨(1 : ℚ), 0⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) + ⟨0, 1 / 2⟩).im⟩ :
                QuadraticAlgebra ℚ (D : ℚ) 0) =
              ⟨(2 : ℚ), 0⟩ - (⟨(1 : ℚ), 0⟩ + ⟨0, 1 / 2⟩)
            apply QuadraticAlgebra.ext <;>
              simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
                QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub] <;> norm_num
          rw [hconj, hp2]
          exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by norm_cast)))
            (Ideal.mem_sup_right (Ideal.subset_span rfl))
    · have hδ_int : IsIntegral ℤ (⟨0, 1⟩ : K) := by
        rw [mem_O_K_iff_exists_int hD_neg hD_fund]
        refine ⟨-D, 2, ?_⟩
        ext
        · simp [omegaD, QuadraticAlgebra.re_intCast,
            QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; ring
        · simp [omegaD, QuadraticAlgebra.im_intCast,
            QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
      let δK : 𝓞 K := ⟨⟨0, 1⟩, hδ_int⟩
      have hδ_sq : δK * δK = (D : 𝓞 K) := by
        apply Subtype.ext; change (⟨0, 1⟩ : K) * ⟨0, 1⟩ = (D : K)
        dsimp only [K]; ext <;> simp [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
      have hδ_not_span : δK ∉ Ideal.span {(p : 𝓞 K)} := by
        intro hmem
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
        obtain ⟨x, y, hxy⟩ := (mem_O_K_iff_exists_int hD_neg hD_fund (r : K)).mp
          (NumberField.RingOfIntegers.isIntegral r).algebraMap
        have him := congrArg QuadraticAlgebra.im (congrArg (fun z : 𝓞 K ↦ (z : K)) hr)
        change (⟨0, 1⟩ : K).im = ((p : K) * (r : K)).im at him
        rw [hxy] at him
        dsimp only [K] at him
        simp [omegaD, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] at him
        have hpy : (p : ℤ) * y = 2 := by
          exact_mod_cast (by push_cast; linarith : (((p : ℤ) * y : ℤ) : ℚ) = ((2 : ℤ) : ℚ))
        have hp_dvd_2 : p ∣ 2 := Int.natCast_dvd_natCast.mp ⟨y, hpy.symm⟩
        rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd_2 with h1 | h2
        · exact hp.ne_one h1
        · exact hp2 h2
      have hp2_ndvd_D : ¬ (p * p ∣ D.natAbs) := odd_prime_sq_ndvd_disc hD_fund hp hp2
      obtain ⟨k, hk⟩ := hp_dvd_D
      have hcop_k : Nat.Coprime k p := by
        refine (hp.coprime_iff_not_dvd.mpr fun hpk ↦ ?_).symm
        obtain ⟨r, rfl⟩ := hpk
        exact hp2_ndvd_D ⟨r, by rw [hk]; ring⟩
      have hDz : (p : ℤ) ∣ D := Int.natCast_dvd.mpr ⟨k, hk⟩
      obtain ⟨kz, hkz⟩ := hDz
      refine ⟨δK, hδ_not_span, ⟨(kz : 𝓞 K), by
          have hD_cast : (D : 𝓞 K) = (p : 𝓞 K) * (kz : 𝓞 K) := by
            have : (D : ℤ) = (p : ℤ) * kz := hkz
            exact_mod_cast this
          exact hδ_sq.trans hD_cast⟩,
        ⟨k, ?_, hcop_k⟩, ?_⟩
      · have hnorm := absNorm_span_singleton_eq_norm_K hD_neg δK
        have hval : (δK.1.re ^ 2 - (D : ℚ) * δK.1.im ^ 2) = (D.natAbs : ℚ) := by
          change (0 : ℚ) ^ 2 - (D : ℚ) * 1 ^ 2 = (D.natAbs : ℚ)
          have h1 : (-D : ℤ) = (D.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonpos hD_neg.le).symm
          have h2 : ((-D : ℤ) : ℚ) = ((D.natAbs : ℤ) : ℚ) := by rw [h1]
          rw [Int.cast_neg, Int.cast_natCast] at h2; linarith
        rw [hval] at hnorm
        have hnat : Ideal.absNorm (Ideal.span {δK}) = D.natAbs := by exact_mod_cast hnorm
        rw [hnat, hk]
      · have hconj : conjOK δK = -δK := by
          apply Subtype.ext; change (⟨δK.1.re, -δK.1.im⟩ : K) = -δK.1
          dsimp only [K]; ext <;> simp [δK]
        rw [hconj]
        exact Ideal.mem_sup_right (Submodule.neg_mem _ (Ideal.subset_span rfl))
  obtain ⟨πK, hπ_not_span, ⟨u, hπ_sq⟩, ⟨m₀, hπ_norm, hm₀_cop⟩, hconj_π⟩ := hπ_ex
  have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have hpeq : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by norm_cast
    rw [hpeq, Algebra.norm_algebraMap]
    have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
      have := NumberField.RingOfIntegers.rank K
      rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
    rw [hfin]; simp
  have hp_span_ne_bot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hnorm_p; exact pow_ne_zero 2 hp.ne_zero hnorm_p.symm
  have hp_span_ne_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    intro h; rw [h, Ideal.absNorm_top] at hnorm_p; nlinarith [hp.two_le]
  obtain ⟨𝔭, h𝔭_max, h𝔭_le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)}) hp_span_ne_top
  have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
  have h𝔭_ne : 𝔭 ≠ ⊥ := fun h ↦ hp_span_ne_bot (le_bot_iff.mp (h ▸ h𝔭_le))
  obtain ⟨𝔮, h𝔮⟩ := Ideal.dvd_iff_le.mpr h𝔭_le
  have hprod_norm : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = p ^ 2 := by
    have := congrArg Ideal.absNorm h𝔮; rw [map_mul, hnorm_p] at this; exact this.symm
  have hπ_mem_𝔭 : πK ∈ 𝔭 := by
    have hsq : πK * πK ∈ 𝔭 := by
      rw [hπ_sq]; exact 𝔭.mul_mem_right u (h𝔭_le (Ideal.subset_span rfl))
    rcases h𝔭_prime.mem_or_mem hsq with h | h <;> exact h
  have h𝔭_norm : Ideal.absNorm 𝔭 = p := by
    rcases (Nat.dvd_prime_pow hp).mp ⟨Ideal.absNorm 𝔮, hprod_norm.symm⟩ with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hk_eq
      exact h𝔭_max.ne_top (Ideal.absNorm_eq_one_iff.mp hk_eq)
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · simpa using hk_eq
    · exfalso
      have h𝔮1 : Ideal.absNorm 𝔮 = 1 := by rw [hk_eq] at hprod_norm; nlinarith [hp.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp h𝔮1, Ideal.mul_top] at h𝔮
      exact hπ_not_span (h𝔮 ▸ hπ_mem_𝔭)
  have h𝔭_eq_sum : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} = 𝔭 := by
    have hle : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} ≤ 𝔭 :=
      sup_le h𝔭_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_mem_𝔭))
    obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
    obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr
      (le_sup_left : Ideal.span {(p : 𝓞 K)} ≤ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK})
    have hm1 := congrArg Ideal.absNorm hL; rw [map_mul, h𝔭_norm] at hm1
    have hm2 := congrArg Ideal.absNorm hM; rw [map_mul, hnorm_p] at hm2
    have hsum_ne_top : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} ≠ ⊤ :=
      fun ht ↦ h𝔭_max.ne_top (top_le_iff.mp (ht ▸ hle))
    have hsum_ne_bot : Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} ≠ ⊥ := fun hb ↦
      hp_span_ne_bot (le_bot_iff.mp (hb ▸ le_sup_left))
    have hsum_gt1 : 1 < Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}) := by
      by_contra h1
      have hpos : 0 < Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}) :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hsum_ne_bot)
      exact hsum_ne_top (Ideal.absNorm_eq_one_iff.mp (by omega))
    have hnot_p : Ideal.span {(p : 𝓞 K)} < Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK} :=
      lt_of_le_of_ne le_sup_left (fun heq ↦ hπ_not_span (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have hL1 : Ideal.absNorm L = 1 := by
      have h1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}) ∣ p ^ 2 := ⟨Ideal.absNorm M, hm2⟩
      have h3 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}) ≠ p ^ 2 := by
        intro heq
        have hM1 : Ideal.absNorm M = 1 := by rw [heq] at hm2; nlinarith [hp.two_le]
        rw [Ideal.absNorm_eq_one_iff.mp hM1, Ideal.mul_top] at hM
        exact hnot_p.ne hM
      rcases (Nat.dvd_prime_pow hp).mp h1 with ⟨r, hr_le, hr_eq⟩
      have hr1 : r = 1 := by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
        · rw [pow_zero] at hr_eq; omega
        · rfl
        · exact absurd hr_eq h3
      rw [hr1, pow_one] at hr_eq
      rw [hr_eq] at hm1; nlinarith [hp.two_le]
    rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top] at hL
    exact hL
  have hconj_𝔭 : conjIdeal 𝔭 = 𝔭 := by
    have hle : conjIdeal 𝔭 ≤ 𝔭 := by
      rw [← h𝔭_eq_sum]
      refine Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        show conjOK (p : 𝓞 K) ∈ Ideal.span {(p : 𝓞 K)} ⊔ Ideal.span {πK}
        rw [map_natCast]; exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hconj_π
    have hconj_le : 𝔭 ≤ conjIdeal 𝔭 := by
      intro x hx
      rw [mem_conjIdeal_iff]
      have h1 : conjOK x ∈ conjIdeal 𝔭 := by
        rw [mem_conjIdeal_iff, conjOK_invol]; exact hx
      exact hle h1
    exact le_antisymm hle hconj_le
  have h𝔭_sq : 𝔭 * 𝔭 = Ideal.span {(p : 𝓞 K)} := by
    have hle : 𝔭 * 𝔭 ≤ Ideal.span {(p : 𝓞 K)} := by
      rw [← h𝔭_eq_sum, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · exact Ideal.mul_le_right
      · exact Ideal.mul_le_right
      · exact Ideal.mul_le_left
      · rw [Ideal.span_singleton_mul_span_singleton, hπ_sq, Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.mul_mem_right u _ (Ideal.subset_span rfl)
    obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hle
    have hm := congrArg Ideal.absNorm hL
    rw [map_mul, map_mul, h𝔭_norm, hnorm_p] at hm
    have hL1 : Ideal.absNorm L = 1 := by nlinarith [hp.two_le]
    rw [Ideal.absNorm_eq_one_iff.mp hL1, Ideal.mul_top] at hL
    exact hL
  obtain ⟨J₀, hJ₀⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ_mem_𝔭))
  have hJ₀_norm : Ideal.absNorm J₀ = m₀ := by
    have hm := congrArg Ideal.absNorm hJ₀
    rw [map_mul, hπ_norm, h𝔭_norm] at hm
    exact mul_left_cancel₀ hp.ne_zero hm.symm
  have hJ₀_ne : J₀ ≠ ⊥ := by
    intro hb; rw [hb, Ideal.absNorm_bot] at hJ₀_norm
    have hm0 : m₀ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hπ_norm
      have hπ0 : Ideal.span {πK} = ⊥ := Ideal.absNorm_eq_zero_iff.mp hπ_norm
      have : πK = 0 := Ideal.span_singleton_eq_bot.mp hπ0
      exact hπ_not_span (this ▸ Ideal.zero_mem _)
    exact hm0 hJ₀_norm.symm
  let 𝔭₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭_ne⟩
  let J₀' : nonZeroDivisors (Ideal (𝓞 K)) := ⟨J₀, mem_nonZeroDivisors_of_ne_zero hJ₀_ne⟩
  have hcls_eq : ClassGroup.mk0 J₀' = ClassGroup.mk0 𝔭₀ := by
    have h1 : ClassGroup.mk0 𝔭₀ * ClassGroup.mk0 J₀' = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨πK, hJ₀.symm⟩
    have h2 : ClassGroup.mk0 𝔭₀ * ClassGroup.mk0 𝔭₀ = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨(p : 𝓞 K), h𝔭_sq⟩
    exact mul_left_cancel (h1.trans h2.symm)
  exact ⟨𝔭₀, J₀', h𝔭_prime, h𝔭_norm, h𝔭_sq, hconj_𝔭, hJ₀_norm ▸ hm₀_cop, hcls_eq⟩

lemma coprime_rep_of_classGroup {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∃ I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      ClassGroup.mk0 I = A ∧ Nat.Coprime (Ideal.absNorm I.1) (GrossTraceLocal.primeOfPrimeDiscr P) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp : (GrossTraceLocal.primeOfPrimeDiscr P).Prime :=
    GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  set p := GrossTraceLocal.primeOfPrimeDiscr P
  obtain ⟨𝔭, J₀, h𝔭_prime, h𝔭_norm, h𝔭_sq, _, hJ₀_cop, hcls_eq⟩ := ramifiedPrimeOfDvd hD_neg hD_fund hP
  have h𝔭_ne : 𝔭.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔭.2
  have h𝔭_dvd_of_norm : ∀ (L : Ideal (𝓞 K)), L ≠ ⊥ → p ∣ Ideal.absNorm L → 𝔭.1 ∣ L := by
    intro L hL_ne hpL
    have hprod : (UniqueFactorizationMonoid.normalizedFactors L).prod = L := by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hL_ne
      have hu1 : u = 1 := Subsingleton.elim u 1
      simpa [hu1] using hu
    have hnp : Ideal.absNorm L =
        ((UniqueFactorizationMonoid.normalizedFactors L).map Ideal.absNorm).prod := by
      conv_lhs => rw [← hprod, map_multiset_prod]
    rw [hnp] at hpL
    have hmult : ∀ M : Multiset (Ideal (𝓞 K)), p ∣ (M.map Ideal.absNorm).prod →
        ∃ 𝔮 ∈ M, p ∣ Ideal.absNorm 𝔮 := by
      intro M hM
      induction M using Multiset.induction with
      | empty => simp at hM; exact absurd hM hp.ne_one
      | @cons a M ihM =>
        rw [Multiset.map_cons, Multiset.prod_cons] at hM
        rcases hp.dvd_mul.mp hM with ha | hM'
        · exact ⟨a, Multiset.mem_cons_self a M, ha⟩
        · obtain ⟨𝔮, h𝔮, hpq⟩ := ihM hM'; exact ⟨𝔮, Multiset.mem_cons_of_mem h𝔮, hpq⟩
    obtain ⟨𝔮, h𝔮_mem, hpq⟩ := hmult _ hpL
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem)
    have h𝔮_ne : 𝔮 ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮_mem).ne_zero
    have hp_mem_𝔮 : (p : 𝓞 K) ∈ 𝔮 := by
      have : Fact p.Prime := ⟨hp⟩
      have hcard : p ∣ Nat.card (𝓞 K ⧸ 𝔮) := by rw [← Ideal.absNorm_eq_natCard]; exact hpq
      have h𝔮_pos : Ideal.absNorm 𝔮 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne
      have : Finite (𝓞 K ⧸ 𝔮) :=
        Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact h𝔮_pos)
      have := Fintype.ofFinite (𝓞 K ⧸ 𝔮)
      rw [Nat.card_eq_fintype_card] at hcard
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := 𝓞 K ⧸ 𝔮) p hcard
      have hx0 : x ≠ 0 := by intro h0; subst h0; simp only [addOrderOf_zero] at hx; exact hp.ne_one hx.symm
      have hpx : (p : 𝓞 K ⧸ 𝔮) * x = 0 := by
        rw [show (p : 𝓞 K ⧸ 𝔮) * x = p • x by rw [nsmul_eq_mul],
          ← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
      have : IsDomain (𝓞 K ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
      rcases mul_eq_zero.mp hpx with hp0 | hx0'
      · exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact hp0)
      · exact absurd hx0' hx0
    have hle : 𝔭.1 * 𝔭.1 ≤ 𝔮 := by
      rw [h𝔭_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_𝔮)
    have h𝔭_le : 𝔭.1 ≤ 𝔮 := by rcases h𝔮_prime.mul_le.mp hle with h | h <;> exact h
    have h𝔭_eq : 𝔭.1 = 𝔮 := (h𝔭_prime.isMaximal h𝔭_ne).eq_of_le h𝔮_prime.ne_top h𝔭_le
    rw [h𝔭_eq]
    exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮_mem
  suffices h : ∀ (m : ℕ) (I : nonZeroDivisors (Ideal (𝓞 K))),
      Ideal.absNorm I.1 = m → ClassGroup.mk0 I = A →
      ∃ L : nonZeroDivisors (Ideal (𝓞 K)), ClassGroup.mk0 L = A ∧ Nat.Coprime (Ideal.absNorm L.1) p by
    obtain ⟨I₀, hI₀⟩ := ClassGroup.mk0_surjective A
    exact h (Ideal.absNorm I₀.1) I₀ rfl hI₀
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I hm hIA
    by_cases hpdvd : p ∣ Ideal.absNorm I.1
    · have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
      obtain ⟨I', hI'⟩ := h𝔭_dvd_of_norm I.1 hI_ne hpdvd
      have hI'_ne : I' ≠ ⊥ := fun hb ↦ hI_ne (by rw [hI', hb, Ideal.mul_bot])
      let I'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I', mem_nonZeroDivisors_of_ne_zero hI'_ne⟩
      have hI'_norm_mul : Ideal.absNorm I.1 = p * Ideal.absNorm I' := by
        rw [hI', map_mul, h𝔭_norm]
      by_cases hp_dvd' : p ∣ Ideal.absNorm I'
      · obtain ⟨I'', hI''⟩ := h𝔭_dvd_of_norm I' hI'_ne hp_dvd'
        have hI''_ne : I'' ≠ ⊥ := fun hb ↦ hI'_ne (by rw [hI'', hb, Ideal.mul_bot])
        let I''₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I'', mem_nonZeroDivisors_of_ne_zero hI''_ne⟩
        have hI''_norm_mul : Ideal.absNorm I' = p * Ideal.absNorm I'' := by
          rw [hI'', map_mul, h𝔭_norm]
        have hI''_lt : Ideal.absNorm I'' < m := by
          have hpos : 0 < Ideal.absNorm I'' :=
            Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI''_ne)
          rw [hm] at hI'_norm_mul; nlinarith [hp.two_le]
        have hI''_cls : ClassGroup.mk0 I''₀ = A := by
          have h1 : I = 𝔭 * 𝔭 * I''₀ :=
            Subtype.ext (by change I.1 = 𝔭.1 * 𝔭.1 * I''; rw [hI', hI'', mul_assoc])
          have h2 : ClassGroup.mk0 (𝔭 * 𝔭) = 1 := by
            rw [ClassGroup.mk0_eq_one_iff]; exact ⟨(p : 𝓞 K), h𝔭_sq⟩
          rw [← hIA, h1, map_mul, h2, one_mul]
        exact ih (Ideal.absNorm I'') hI''_lt I''₀ rfl hI''_cls
      · refine ⟨J₀ * I'₀, ?_, ?_⟩
        · rw [map_mul, hcls_eq, ← map_mul]
          have : 𝔭 * I'₀ = I := Subtype.ext hI'.symm
          rw [this, hIA]
        · change Nat.Coprime (Ideal.absNorm (J₀.1 * I')) p
          rw [map_mul]
          exact hJ₀_cop.mul_left (hp.coprime_iff_not_dvd.mpr hp_dvd').symm
    · exact ⟨I, hIA, (hp.coprime_iff_not_dvd.mpr hpdvd).symm⟩

lemma idealClassCount_inv_pos_of_mk0 {D : ℤ} (hD_neg : D < 0) [Fact (¬ IsSquare (D : ℚ))]
    {C : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (hI : ClassGroup.mk0 I = C) :
    0 < GrossGenus.idealClassCount (D := D) C⁻¹ (Ideal.absNorm I.1) := by
  classical
  refine Finset.card_pos.mpr ⟨⟨conjIdeal I.1,
    mem_nonZeroDivisors_iff_ne_zero.mpr (conjIdeal_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp I.2))⟩, ?_⟩
  rw [Finset.mem_filter, Ideal.mem_absNormFiber]
  exact ⟨absNorm_conjIdeal I.1, by rw [classGroup_mk0_conjIdeal hD_neg, hI]⟩

end GenusCharAndRamified

/-! ## Section 3: 2-adic Hensel lifting and even-genus mod-64 congruence -/

section EvenGenus

/-- For any integer `c` with `8 ∣ 1 + c`, there is an odd solution to `t² + c ≡ 0 (mod 2^K)`
for every `K : ℕ`. -/
lemma hensel_sq_add_of_dvd_eight {c : ℤ} (hc : (8 : ℤ) ∣ 1 + c) :
    ∀ K : ℕ, ∃ t : ℤ, Odd t ∧ (2 : ℤ) ^ K ∣ t ^ 2 + c := by
  intro K
  induction K with
  | zero => exact ⟨1, ⟨0, by omega⟩, by norm_num⟩
  | succ k ih =>
    obtain ⟨t, ht_odd, ⟨q, hq⟩⟩ := ih
    by_cases hk : k ≤ 2
    · refine ⟨1, ⟨0, by omega⟩, ?_⟩
      have hpow : (2 : ℤ) ^ (k + 1) ∣ 8 :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : k + 1 ≤ 3)) (by norm_num)
      simpa [one_pow] using dvd_trans hpow hc
    · by_cases hq_even : (2 : ℤ) ∣ q
      · obtain ⟨q', rfl⟩ := hq_even
        exact ⟨t, ht_odd, ⟨q', by rw [pow_succ]; linear_combination hq⟩⟩
      · refine ⟨t + (2 : ℤ) ^ (k - 1), ?_, ?_⟩
        · obtain ⟨r, rfl⟩ := ht_odd
          have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (k - 1) := dvd_pow_self (2 : ℤ) (by omega)
          obtain ⟨s, hs⟩ := h2dvd
          exact ⟨r + s, by omega⟩
        · have hk2 : k + 1 ≤ (k - 1) * 2 := by omega
          have h2sq : (2 : ℤ) ^ (k + 1) ∣ ((2 : ℤ) ^ (k - 1)) ^ 2 := by
            rw [← pow_mul]; exact pow_dvd_pow 2 hk2
          obtain ⟨u, hu⟩ := h2sq
          obtain ⟨r, rfl⟩ := ht_odd
          have hq1 : (2 : ℤ) ∣ q + 1 := by
            rcases Int.emod_two_eq_zero_or_one q with h0 | h1
            · exact absurd (Int.dvd_of_emod_eq_zero h0) hq_even
            · exact ⟨(q + 1) / 2, by omega⟩
          obtain ⟨q', hq'⟩ := hq1
          refine ⟨q' + r + u, ?_⟩
          have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
          have hpow2 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, pow_succ]
            ring
          have hcalc : (2 * r + 1 + (2 : ℤ) ^ (k - 1)) ^ 2 + c =
              ((2 * r + 1) ^ 2 + c) + (2 * r + 1) * (2 * (2 : ℤ) ^ (k - 1)) +
                ((2 : ℤ) ^ (k - 1)) ^ 2 := by ring
          rw [hcalc, hq, ← hpow2, hu, hpow]
          have : (2 : ℤ) ^ k * q + (2 * r + 1) * (2 : ℤ) ^ k = (2 : ℤ) ^ k * (q + 1 + 2 * r) := by ring
          rw [this, hq']; ring

lemma hensel_sq_add_fifteen : ∀ K : ℕ, ∃ t : ℤ, Odd t ∧ (2 : ℤ) ^ K ∣ t ^ 2 + 15 :=
  hensel_sq_add_of_dvd_eight (by norm_num)

lemma hensel_sq_add_39 : ∀ K : ℕ, ∃ t : ℤ, Odd t ∧ (2 : ℤ) ^ K ∣ t ^ 2 + 39 :=
  hensel_sq_add_of_dvd_eight (by norm_num)

lemma even_genus_dvd64_congr {P D' a A₀ A₁ A₂ A₃ : ℤ}
    (hP : P = -4 ∨ P = 8 ∨ P = -8) (hD' : D' % 4 = 1) (ha : Odd a)
    (hprim : ¬ ((2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₂ ∧ (2 : ℤ) ∣ A₃))
    (hdvd : (64 : ℤ) ∣ A₀ ^ 2 - P * D' * A₁ ^ 2 + a * A₂ ^ 2 - P * D' * a * A₃ ^ 2) :
    (P = -4 → a % 4 = 3) ∧
    (P = 8 → a % 8 = 1 ∨ a % 8 = 7) ∧
    (P = -8 → a % 8 = 5 ∨ a % 8 = 7) := by
  have hsq4 : ∀ x : ℤ, ((2 : ℤ) ∣ x ∧ x ^ 2 % 4 = 0) ∨ (¬ (2 : ℤ) ∣ x ∧ x ^ 2 % 4 = 1) := fun x ↦ by
    set q := x / 2
    have hq : x = 2 * q + x % 2 := by omega
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · left; refine ⟨⟨q, by omega⟩, ?_⟩
      have : x ^ 2 = 4 * q ^ 2 := by rw [hq, h0]; ring
      omega
    · right; refine ⟨by omega, ?_⟩
      have : x ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq, h1]; ring
      omega
  have hsq8 : ∀ x : ℤ, ((2 : ℤ) ∣ x ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨
      (¬ (2 : ℤ) ∣ x ∧ x ^ 2 % 8 = 1) := fun x ↦ by
    set q := x / 4
    have hq : x = 4 * q + x % 4 := by omega
    have hmod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · left; refine ⟨⟨2 * q, by omega⟩, Or.inl ?_⟩
      have : x ^ 2 = 8 * (2 * q ^ 2) := by rw [hq, h0]; ring
      omega
    · right; refine ⟨by omega, ?_⟩
      have : x ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hq, h1]; ring
      omega
    · left; refine ⟨⟨2 * q + 1, by omega⟩, Or.inr ?_⟩
      have : x ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hq, h2]; ring
      omega
    · right; refine ⟨by omega, ?_⟩
      have : x ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by rw [hq, h3]; ring
      omega
  obtain ⟨k64, hk64⟩ := hdvd
  obtain ⟨ra, hra⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    by_contra hne
    have ha4 : a % 4 = 1 := by omega
    have h4 : (4 : ℤ) ∣ A₀ ^ 2 + a * A₂ ^ 2 := ⟨16 * k64 - D' * A₁ ^ 2 - D' * a * A₃ ^ 2, by linarith⟩
    have h02 : (2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₂ := by
      rcases hsq4 A₀ with ⟨h0, hs0⟩ | ⟨_, hs0⟩ <;> rcases hsq4 A₂ with ⟨h2, hs2⟩ | ⟨_, hs2⟩
      · exact ⟨h0, h2⟩
      · exfalso; obtain ⟨q, hq⟩ := h4
        have hm : (a * A₂ ^ 2) % 4 = 1 := by rw [Int.mul_emod, ha4, hs2]; norm_num
        omega
      · exfalso; obtain ⟨q, hq⟩ := h4
        have hm : (a * A₂ ^ 2) % 4 = 0 := by rw [Int.mul_emod, ha4, hs2]; norm_num
        omega
      · exfalso; obtain ⟨q, hq⟩ := h4
        have hm : (a * A₂ ^ 2) % 4 = 1 := by rw [Int.mul_emod, ha4, hs2]; norm_num
        omega
    obtain ⟨a₀, rfl⟩ := h02.1; obtain ⟨a₂, rfl⟩ := h02.2
    have h16 : a₀ ^ 2 + D' * A₁ ^ 2 + a * a₂ ^ 2 + D' * a * A₃ ^ 2 = 16 * k64 := by linarith
    have h13_not : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₃) := fun ⟨h1, h3⟩ ↦ hprim ⟨⟨a₀, rfl⟩, h1, ⟨a₂, rfl⟩, h3⟩
    have hmDa4 : (D' * a) % 4 = 1 := by rw [Int.mul_emod, hD', ha4]; norm_num
    have hall_odd : ¬ (2 : ℤ) ∣ a₀ ∧ ¬ (2 : ℤ) ∣ A₁ ∧ ¬ (2 : ℤ) ∣ a₂ ∧ ¬ (2 : ℤ) ∣ A₃ := by
      rcases hsq4 a₀ with ⟨h0, hs0⟩ | ⟨h0, hs0⟩ <;>
        rcases hsq4 A₁ with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;>
        rcases hsq4 a₂ with ⟨h2, hs2⟩ | ⟨h2, hs2⟩ <;>
        rcases hsq4 A₃ with ⟨h3, hs3⟩ | ⟨h3, hs3⟩
      · exact absurd ⟨h1, h3⟩ h13_not
      all_goals try exact ⟨h0, h1, h2, h3⟩
      all_goals (
        have hm1 : (D' * A₁ ^ 2) % 4 = A₁ ^ 2 % 4 := by rw [Int.mul_emod, hD', hs1]; omega
        have hm2 : (a * a₂ ^ 2) % 4 = a₂ ^ 2 % 4 := by rw [Int.mul_emod, ha4, hs2]; omega
        have hm3 : (D' * a * A₃ ^ 2) % 4 = A₃ ^ 2 % 4 := by rw [Int.mul_emod, hmDa4, hs3]; omega
        omega)
    have hs0 := (hsq8 a₀).resolve_left (fun h ↦ hall_odd.1 h.1) |>.2
    have hs1 := (hsq8 A₁).resolve_left (fun h ↦ hall_odd.2.1 h.1) |>.2
    have hs2 := (hsq8 a₂).resolve_left (fun h ↦ hall_odd.2.2.1 h.1) |>.2
    have hs3 := (hsq8 A₃).resolve_left (fun h ↦ hall_odd.2.2.2 h.1) |>.2
    have hD8 : D' % 8 = 1 ∨ D' % 8 = 5 := by omega
    have ha8 : a % 8 = 1 ∨ a % 8 = 5 := by omega
    rcases hD8 with hD8 | hD8 <;> rcases ha8 with ha8 | ha8 <;> (
      have hm1 : (D' * A₁ ^ 2) % 8 = (D' % 8) := by rw [Int.mul_emod, hD8, hs1]; omega
      have hm2 : (a * a₂ ^ 2) % 8 = (a % 8) := by rw [Int.mul_emod, ha8, hs2]; omega
      have hmDa8 : (D' * a) % 8 = (D' % 8 * (a % 8)) % 8 := Int.mul_emod _ _ _
      rw [hD8, ha8] at hmDa8
      have hm3 : (D' * a * A₃ ^ 2) % 8 = (D' * a) % 8 := by rw [Int.mul_emod, hmDa8, hs3]; omega
      omega)
  · rintro rfl
    by_contra hne
    have ha8 : a % 8 = 3 ∨ a % 8 = 5 := by omega
    have h8 : (8 : ℤ) ∣ A₀ ^ 2 + a * A₂ ^ 2 := ⟨8 * k64 + D' * A₁ ^ 2 + D' * a * A₃ ^ 2, by linarith⟩
    have h02 : (2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₂ := by
      obtain ⟨q, hq⟩ := h8
      rcases hsq8 A₀ with ⟨h0, hs0⟩ | ⟨_, hs0⟩ <;> rcases hsq8 A₂ with ⟨h2, hs2⟩ | ⟨_, hs2⟩
      · exact ⟨h0, h2⟩
      · rcases hs0 with hs0 | hs0 <;> rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
           omega)
      · rcases hs2 with hs2 | hs2 <;> rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = (a % 8 * (A₂ ^ 2 % 8)) % 8 := Int.mul_emod _ _ _
           rw [ha8, hs2] at hm; omega)
      · rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
           omega)
    obtain ⟨a₀, rfl⟩ := h02.1; obtain ⟨a₂, rfl⟩ := h02.2
    have h16 : a₀ ^ 2 - 2 * D' * A₁ ^ 2 + a * a₂ ^ 2 - 2 * D' * a * A₃ ^ 2 = 16 * k64 := by linarith
    have h13_not : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₃) := fun ⟨h1, h3⟩ ↦ hprim ⟨⟨a₀, rfl⟩, h1, ⟨a₂, rfl⟩, h3⟩
    rcases hsq8 a₀ with ⟨⟨b₀, rfl⟩, _⟩ | ⟨ha0_odd, hs0⟩
    · have hb2 : (2 : ℤ) ∣ a₂ := by
        rcases hsq4 a₂ with ⟨h2, _⟩ | ⟨_, hs2⟩
        · exact h2
        · exfalso
          have h2a : a % 2 = 1 := by omega
          have h2a2 : a₂ ^ 2 % 2 = 1 := by omega
          have hm : (a * a₂ ^ 2) % 2 = 1 := by rw [Int.mul_emod, h2a, h2a2]; norm_num
          have h2ev : a * a₂ ^ 2 = 2 * (8 * k64 - 2 * b₀ ^ 2 + D' * A₁ ^ 2 + D' * a * A₃ ^ 2) := by linarith
          omega
      obtain ⟨b₂, rfl⟩ := hb2
      have h13_odd : ¬ (2 : ℤ) ∣ A₁ ∧ ¬ (2 : ℤ) ∣ A₃ := by
        have h2D4 : (2 * D') % 4 = 2 := by rw [Int.mul_emod, hD']; norm_num
        have h2Da4 : (2 * D' * a) % 4 = 2 := by
          rw [Int.mul_emod, h2D4]; rcases ha8 with ha8 | ha8 <;>
            (have : a % 4 = (a % 8) % 4 := by omega
             rw [ha8] at this; rw [this]; norm_num)
        have h4sum : 2 * D' * A₁ ^ 2 + 2 * D' * a * A₃ ^ 2 = 4 * (b₀ ^ 2 + a * b₂ ^ 2 - 4 * k64) := by linarith
        rcases hsq4 A₁ with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;> rcases hsq4 A₃ with ⟨h3, hs3⟩ | ⟨h3, hs3⟩
        · exact absurd ⟨h1, h3⟩ h13_not
        · exfalso
          have hm1 : (2 * D' * A₁ ^ 2) % 4 = 0 := by rw [Int.mul_emod, h2D4, hs1]; norm_num
          have hm3 : (2 * D' * a * A₃ ^ 2) % 4 = 2 := by rw [Int.mul_emod, h2Da4, hs3]; norm_num
          omega
        · exfalso
          have hm1 : (2 * D' * A₁ ^ 2) % 4 = 2 := by rw [Int.mul_emod, h2D4, hs1]; norm_num
          have hm3 : (2 * D' * a * A₃ ^ 2) % 4 = 0 := by rw [Int.mul_emod, h2Da4, hs3]; norm_num
          omega
        · exact ⟨h1, h3⟩
      have hs1 := (hsq8 A₁).resolve_left (fun h ↦ h13_odd.1 h.1) |>.2
      have hs3 := (hsq8 A₃).resolve_left (fun h ↦ h13_odd.2 h.1) |>.2
      have h4_eq : 4 * (b₀ ^ 2 + a * b₂ ^ 2) - 2 * D' * (A₁ ^ 2 + a * A₃ ^ 2) = 16 * k64 := by linarith
      rcases ha8 with ha8 | ha8
      · have hmA3 : (a * A₃ ^ 2) % 8 = 3 := by rw [Int.mul_emod, ha8, hs3]; norm_num
        have hA13 : (A₁ ^ 2 + a * A₃ ^ 2) % 8 = 4 := by omega
        obtain ⟨q, hq⟩ : (8 : ℤ) ∣ A₁ ^ 2 + a * A₃ ^ 2 - 4 := Int.dvd_of_emod_eq_zero (by omega)
        have hA_eq : A₁ ^ 2 + a * A₃ ^ 2 = 8 * q + 4 := by linarith
        have hsub : b₀ ^ 2 + a * b₂ ^ 2 - 2 * D' * (2 * q + 1) = 4 * k64 := by
          rw [hA_eq] at h4_eq; linarith
        have ha4 : a % 4 = 3 := by omega
        rcases hsq4 b₀ with ⟨_, hsb0⟩ | ⟨_, hsb0⟩ <;> rcases hsq4 b₂ with ⟨_, hsb2⟩ | ⟨_, hsb2⟩ <;>
          (have hmb2 : (a * b₂ ^ 2) % 4 = (3 * (b₂ ^ 2 % 4)) % 4 := by rw [Int.mul_emod, ha4]
           rw [hsb2] at hmb2
           have hmD : (2 * D' * (2 * q + 1)) % 4 = 2 := by
             have h2D4 : (2 * D') % 4 = 2 := by rw [Int.mul_emod, hD']; norm_num
             rw [Int.mul_emod, h2D4]; omega
           omega)
      · have hmA3 : (a * A₃ ^ 2) % 8 = 5 := by rw [Int.mul_emod, ha8, hs3]; norm_num
        have hA13 : (A₁ ^ 2 + a * A₃ ^ 2) % 8 = 6 := by omega
        obtain ⟨q, hq⟩ : (8 : ℤ) ∣ A₁ ^ 2 + a * A₃ ^ 2 - 6 := Int.dvd_of_emod_eq_zero (by omega)
        have hA_eq : A₁ ^ 2 + a * A₃ ^ 2 = 8 * q + 6 := by linarith
        have hsub : b₀ ^ 2 + a * b₂ ^ 2 - D' * (4 * q + 3) = 4 * k64 := by
          rw [hA_eq] at h4_eq; linarith
        have ha4 : a % 4 = 1 := by omega
        have hmD : (D' * (4 * q + 3)) % 4 = 3 := by rw [Int.mul_emod, hD']; omega
        rcases hsq4 b₀ with ⟨_, hsb0⟩ | ⟨_, hsb0⟩ <;> rcases hsq4 b₂ with ⟨_, hsb2⟩ | ⟨_, hsb2⟩ <;>
          (have hmb2 : (a * b₂ ^ 2) % 4 = b₂ ^ 2 % 4 := by rw [Int.mul_emod, ha4, hsb2]; omega
           omega)
    · have ha2_odd : ¬ (2 : ℤ) ∣ a₂ := by
        rintro ⟨b₂, rfl⟩
        have h2ev : a₀ ^ 2 = 2 * (8 * k64 + D' * A₁ ^ 2 - 2 * a * b₂ ^ 2 + D' * a * A₃ ^ 2) := by linarith
        omega
      have hs2 := (hsq8 a₂).resolve_left (fun h ↦ ha2_odd h.1) |>.2
      have h2D : 2 * (D' * (A₁ ^ 2 + a * A₃ ^ 2)) = a₀ ^ 2 + a * a₂ ^ 2 - 16 * k64 := by linarith
      rcases ha8 with ha8 | ha8 <;>
        (have hma2 : (a * a₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
         have hD_val : (D' * (A₁ ^ 2 + a * A₃ ^ 2)) % 4 = (if a % 8 = 3 then 2 else 3) := by omega
         have ha4 : a % 4 = (a % 8) % 4 := by omega
         rcases hsq4 A₁ with ⟨_, hs1⟩ | ⟨_, hs1⟩ <;> rcases hsq4 A₃ with ⟨_, hs3⟩ | ⟨_, hs3⟩ <;>
          (have hm3 : (a * A₃ ^ 2) % 4 = (a % 4 * (A₃ ^ 2 % 4)) % 4 := Int.mul_emod _ _ _
           rw [ha4, ha8, hs3] at hm3
           have hmD : (D' * (A₁ ^ 2 + a * A₃ ^ 2)) % 4 = (A₁ ^ 2 + a * A₃ ^ 2) % 4 := by
             rw [Int.mul_emod, hD']; omega
           omega))
  · rintro rfl
    by_contra hne
    have ha8 : a % 8 = 1 ∨ a % 8 = 3 := by omega
    have h8 : (8 : ℤ) ∣ A₀ ^ 2 + a * A₂ ^ 2 := ⟨8 * k64 - D' * A₁ ^ 2 - D' * a * A₃ ^ 2, by linarith⟩
    have h02 : (2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₂ := by
      obtain ⟨q, hq⟩ := h8
      rcases hsq8 A₀ with ⟨h0, hs0⟩ | ⟨_, hs0⟩ <;> rcases hsq8 A₂ with ⟨h2, hs2⟩ | ⟨_, hs2⟩
      · exact ⟨h0, h2⟩
      · rcases hs0 with hs0 | hs0 <;> rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
           omega)
      · rcases hs2 with hs2 | hs2 <;> rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = (a % 8 * (A₂ ^ 2 % 8)) % 8 := Int.mul_emod _ _ _
           rw [ha8, hs2] at hm; omega)
      · rcases ha8 with ha8 | ha8 <;>
          (have hm : (a * A₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
           omega)
    obtain ⟨a₀, rfl⟩ := h02.1; obtain ⟨a₂, rfl⟩ := h02.2
    have h16 : a₀ ^ 2 + 2 * D' * A₁ ^ 2 + a * a₂ ^ 2 + 2 * D' * a * A₃ ^ 2 = 16 * k64 := by linarith
    have h13_not : ¬ ((2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₃) := fun ⟨h1, h3⟩ ↦ hprim ⟨⟨a₀, rfl⟩, h1, ⟨a₂, rfl⟩, h3⟩
    rcases hsq8 a₀ with ⟨⟨b₀, rfl⟩, _⟩ | ⟨ha0_odd, hs0⟩
    · have hb2 : (2 : ℤ) ∣ a₂ := by
        rcases hsq4 a₂ with ⟨h2, _⟩ | ⟨_, hs2⟩
        · exact h2
        · exfalso
          have h2a : a % 2 = 1 := by omega
          have h2a2 : a₂ ^ 2 % 2 = 1 := by omega
          have hm : (a * a₂ ^ 2) % 2 = 1 := by rw [Int.mul_emod, h2a, h2a2]; norm_num
          have h2ev : a * a₂ ^ 2 = 2 * (8 * k64 - 2 * b₀ ^ 2 - D' * A₁ ^ 2 - D' * a * A₃ ^ 2) := by linarith
          omega
      obtain ⟨b₂, rfl⟩ := hb2
      have h13_odd : ¬ (2 : ℤ) ∣ A₁ ∧ ¬ (2 : ℤ) ∣ A₃ := by
        have h2D4 : (2 * D') % 4 = 2 := by rw [Int.mul_emod, hD']; norm_num
        have h2Da4 : (2 * D' * a) % 4 = 2 := by
          rw [Int.mul_emod, h2D4]; rcases ha8 with ha8 | ha8 <;>
            (have : a % 4 = (a % 8) % 4 := by omega
             rw [ha8] at this; rw [this]; norm_num)
        have h4sum : 2 * D' * A₁ ^ 2 + 2 * D' * a * A₃ ^ 2 = 4 * (4 * k64 - b₀ ^ 2 - a * b₂ ^ 2) := by linarith
        rcases hsq4 A₁ with ⟨h1, hs1⟩ | ⟨h1, hs1⟩ <;> rcases hsq4 A₃ with ⟨h3, hs3⟩ | ⟨h3, hs3⟩
        · exact absurd ⟨h1, h3⟩ h13_not
        · exfalso
          have hm1 : (2 * D' * A₁ ^ 2) % 4 = 0 := by rw [Int.mul_emod, h2D4, hs1]; norm_num
          have hm3 : (2 * D' * a * A₃ ^ 2) % 4 = 2 := by rw [Int.mul_emod, h2Da4, hs3]; norm_num
          omega
        · exfalso
          have hm1 : (2 * D' * A₁ ^ 2) % 4 = 2 := by rw [Int.mul_emod, h2D4, hs1]; norm_num
          have hm3 : (2 * D' * a * A₃ ^ 2) % 4 = 0 := by rw [Int.mul_emod, h2Da4, hs3]; norm_num
          omega
        · exact ⟨h1, h3⟩
      have hs1 := (hsq8 A₁).resolve_left (fun h ↦ h13_odd.1 h.1) |>.2
      have hs3 := (hsq8 A₃).resolve_left (fun h ↦ h13_odd.2 h.1) |>.2
      have h4_eq : 4 * (b₀ ^ 2 + a * b₂ ^ 2) + 2 * D' * (A₁ ^ 2 + a * A₃ ^ 2) = 16 * k64 := by linarith
      rcases ha8 with ha8 | ha8
      · have hmA3 : (a * A₃ ^ 2) % 8 = 1 := by rw [Int.mul_emod, ha8, hs3]; norm_num
        have hA13 : (A₁ ^ 2 + a * A₃ ^ 2) % 8 = 2 := by omega
        obtain ⟨q, hq⟩ : (8 : ℤ) ∣ A₁ ^ 2 + a * A₃ ^ 2 - 2 := Int.dvd_of_emod_eq_zero (by omega)
        have hA_eq : A₁ ^ 2 + a * A₃ ^ 2 = 8 * q + 2 := by linarith
        have hsub : b₀ ^ 2 + a * b₂ ^ 2 + D' * (4 * q + 1) = 4 * k64 := by
          rw [hA_eq] at h4_eq; linarith
        have ha4 : a % 4 = 1 := by omega
        have hmD : (D' * (4 * q + 1)) % 4 = 1 := by rw [Int.mul_emod, hD']; omega
        rcases hsq4 b₀ with ⟨_, hsb0⟩ | ⟨_, hsb0⟩ <;> rcases hsq4 b₂ with ⟨_, hsb2⟩ | ⟨_, hsb2⟩ <;>
          (have hmb2 : (a * b₂ ^ 2) % 4 = b₂ ^ 2 % 4 := by rw [Int.mul_emod, ha4, hsb2]; omega
           omega)
      · have hmA3 : (a * A₃ ^ 2) % 8 = 3 := by rw [Int.mul_emod, ha8, hs3]; norm_num
        have hA13 : (A₁ ^ 2 + a * A₃ ^ 2) % 8 = 4 := by omega
        obtain ⟨q, hq⟩ : (8 : ℤ) ∣ A₁ ^ 2 + a * A₃ ^ 2 - 4 := Int.dvd_of_emod_eq_zero (by omega)
        have hA_eq : A₁ ^ 2 + a * A₃ ^ 2 = 8 * q + 4 := by linarith
        have hsub : b₀ ^ 2 + a * b₂ ^ 2 + 2 * D' * (2 * q + 1) = 4 * k64 := by
          rw [hA_eq] at h4_eq; linarith
        have ha4 : a % 4 = 3 := by omega
        rcases hsq4 b₀ with ⟨_, hsb0⟩ | ⟨_, hsb0⟩ <;> rcases hsq4 b₂ with ⟨_, hsb2⟩ | ⟨_, hsb2⟩ <;>
          (have hmb2 : (a * b₂ ^ 2) % 4 = (3 * (b₂ ^ 2 % 4)) % 4 := by rw [Int.mul_emod, ha4]
           rw [hsb2] at hmb2
           have hmD : (2 * D' * (2 * q + 1)) % 4 = 2 := by
             have h2D4 : (2 * D') % 4 = 2 := by rw [Int.mul_emod, hD']; norm_num
             rw [Int.mul_emod, h2D4]; omega
           omega)
    · have ha2_odd : ¬ (2 : ℤ) ∣ a₂ := by
        rintro ⟨b₂, rfl⟩
        have h2ev : a₀ ^ 2 = 2 * (8 * k64 - D' * A₁ ^ 2 - 2 * a * b₂ ^ 2 - D' * a * A₃ ^ 2) := by linarith
        omega
      have hs2 := (hsq8 a₂).resolve_left (fun h ↦ ha2_odd h.1) |>.2
      have h2D : 2 * (D' * (A₁ ^ 2 + a * A₃ ^ 2)) = 16 * k64 - a₀ ^ 2 - a * a₂ ^ 2 := by linarith
      rcases ha8 with ha8 | ha8 <;>
        (have hma2 : (a * a₂ ^ 2) % 8 = a % 8 := by rw [Int.mul_emod, ha8, hs2]; omega
         have hD_val : (D' * (A₁ ^ 2 + a * A₃ ^ 2)) % 4 = (if a % 8 = 1 then 3 else 2) := by omega
         have ha4 : a % 4 = (a % 8) % 4 := by omega
         rcases hsq4 A₁ with ⟨_, hs1⟩ | ⟨_, hs1⟩ <;> rcases hsq4 A₃ with ⟨_, hs3⟩ | ⟨_, hs3⟩ <;>
          (have hm3 : (a * A₃ ^ 2) % 4 = (a % 4 * (A₃ ^ 2 % 4)) % 4 := Int.mul_emod _ _ _
           rw [ha4, ha8, hs3] at hm3
           have hmD : (D' * (A₁ ^ 2 + a * A₃ ^ 2)) % 4 = (A₁ ^ 2 + a * A₃ ^ 2) % 4 := by
             rw [Int.mul_emod, hD']; omega
           omega))

lemma chiD_neg_eq_one_of_even_genus_congr {P a : ℤ} [NeZero P.natAbs]
    (hP_fund : Int.IsFundamentalDiscr P) (hP_cases : P = -4 ∨ P = 8 ∨ P = -8)
    (hcongr : (P = -4 → a % 4 = 3) ∧
      (P = 8 → a % 8 = 1 ∨ a % 8 = 7) ∧
      (P = -8 → a % 8 = 5 ∨ a % 8 = 7)) :
    TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) = 1 := by
  have hcongr_chi : ∀ (E : ℤ) [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) (_ : P = E),
      TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) =
        TauTrack.S75.TwistFricke.chiD hE (-a : ℤ) := by
    rintro E _ hE rfl; rfl
  rcases hP_cases with h4 | h8 | hm8
  · have hmod4 : (-a : ℤ) % 4 = 1 := by have := hcongr.1 h4; omega
    have hE : Int.IsFundamentalDiscr (-4 : ℤ) := h4 ▸ hP_fund
    let : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩
    rw [hcongr_chi (-4) hE h4, TauTrack.S75.TwistFricke.chiD,
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    have hz4 : ((-a : ℤ) : ZMod (-4 : ℤ).natAbs) = (1 : ZMod (-4 : ℤ).natAbs) := by
      rw [← ZMod.intCast_mod (-a) (-4 : ℤ).natAbs]
      change (((-a : ℤ) % 4 : ℤ) : ZMod 4) = 1
      rw [hmod4]; norm_cast
    rw [hz4, map_one]; norm_num
  · have hmod8 : (-a : ℤ) % 8 = 1 ∨ (-a : ℤ) % 8 = 7 := by have := hcongr.2.1 h8; omega
    have hE : Int.IsFundamentalDiscr (8 : ℤ) :=
      TauCeti.Multiquadratic.isPrimeDiscriminant_eight.isFundamentalDiscr
    let : NeZero (8 : ℤ).natAbs := ⟨by decide⟩
    rw [hcongr_chi 8 hE h8, TauTrack.S75.TwistFricke.chiD,
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_eight]
    have hz8 : ((-a : ℤ) : ZMod 8) = 1 ∨ ((-a : ℤ) : ZMod 8) = 7 := by
      have hmod : ((-a : ℤ) : ZMod 8) = (((-a : ℤ) % (8 : ℕ) : ℤ) : ZMod 8) :=
        (ZMod.intCast_mod (-a) 8).symm
      rcases hmod8 with hm | hm
      · left; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 1 from hm]; norm_num
      · right; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 7 from hm]; norm_num
    rcases hz8 with hz | hz
    · rw [hz, show ZMod.χ₈ (1 : ZMod 8) = 1 by decide]; norm_num
    · rw [hz, show ZMod.χ₈ (7 : ZMod 8) = 1 by decide]; norm_num
  · have hmod8 : (-a : ℤ) % 8 = 1 ∨ (-a : ℤ) % 8 = 3 := by have := hcongr.2.2 hm8; omega
    have hE : Int.IsFundamentalDiscr (-8 : ℤ) :=
      TauCeti.Multiquadratic.isPrimeDiscriminant_neg_eight.isFundamentalDiscr
    let : NeZero (-8 : ℤ).natAbs := ⟨by decide⟩
    rw [hcongr_chi (-8) hE hm8, TauTrack.S75.TwistFricke.chiD,
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_eight]
    have hz8 : ((-a : ℤ) : ZMod 8) = 1 ∨ ((-a : ℤ) : ZMod 8) = 3 := by
      have hmod : ((-a : ℤ) : ZMod 8) = (((-a : ℤ) % (8 : ℕ) : ℤ) : ZMod 8) :=
        (ZMod.intCast_mod (-a) 8).symm
      rcases hmod8 with hm | hm
      · left; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 1 from hm]; norm_num
      · right; rw [hmod, show (-a : ℤ) % (8 : ℕ) = 3 from hm]; norm_num
    rcases hz8 with hz | hz
    · rw [hz, show ZMod.χ₈' (1 : ZMod 8) = 1 by decide]; norm_num
    · rw [hz, show ZMod.χ₈' (3 : ZMod 8) = 1 by decide]; norm_num

/-- Factoring out the maximal common power of `2` from `(B₀, B₁, B₂, B₃)` with `B₀ = M * t`
(`t` odd) and applying `even_genus_dvd64_congr` yields `χ_P(-a) = 1`. -/
lemma even_genus_chiD_neg_eq_one_of_norm_dvd {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P = 2)
    {a c t B₀ B₁ B₂ B₃ : ℤ} {M : ℕ} (hM_pos : 0 < M)
    (ha_odd : Odd a) (ht_odd : Odd t)
    (hB₀_eq : B₀ = (M : ℤ) * t)
    (ht_dvd : (2 : ℤ) ^ (2 * (M.factorization 2) + 10) ∣ t ^ 2 + c)
    (hB_norm : B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 = (M : ℤ) ^ 2 * (t ^ 2 + c)) :
    let hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
    TauTrack.S75.TwistFricke.chiD hP_fund (-a : ℤ) = 1 := by
  intro hP_fund
  let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
  let v2M : ℕ := M.factorization 2
  have hB0_ndvd : ¬ (2 : ℤ) ^ (v2M + 1) ∣ B₀ := by
    intro hdvd
    have hnat : 2 ^ (v2M + 1) ∣ B₀.natAbs := Int.natCast_dvd.mp (by simpa using hdvd)
    rw [hB₀_eq, Int.natAbs_mul, Int.natAbs_natCast] at hnat
    have hcop_t : Nat.Coprime (2 ^ (v2M + 1)) t.natAbs := by
      refine Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2t ↦ ?_)
      obtain ⟨r, hr⟩ := ht_odd
      have : (2 : ℤ) ∣ t := Int.natCast_dvd.mpr h2t
      omega
    have hM_dvd : 2 ^ (v2M + 1) ∣ M := hcop_t.dvd_of_dvd_mul_right hnat
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hM_pos.ne').mp hM_dvd
    omega
  have hs_ex : ∃ s : ℕ, s ≤ v2M ∧
      ((2 : ℤ) ^ s ∣ B₀ ∧ (2 : ℤ) ^ s ∣ B₁ ∧ (2 : ℤ) ^ s ∣ B₂ ∧ (2 : ℤ) ^ s ∣ B₃) ∧
      ¬ ((2 : ℤ) ^ (s + 1) ∣ B₀ ∧ (2 : ℤ) ^ (s + 1) ∣ B₁ ∧ (2 : ℤ) ^ (s + 1) ∣ B₂ ∧
          (2 : ℤ) ^ (s + 1) ∣ B₃) := by
    let S := (Finset.range (v2M + 1)).filter (fun s ↦
      (2 : ℤ) ^ s ∣ B₀ ∧ (2 : ℤ) ^ s ∣ B₁ ∧ (2 : ℤ) ^ s ∣ B₂ ∧ (2 : ℤ) ^ s ∣ B₃)
    have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    let s := S.max' ⟨0, h0⟩
    have hs_mem := Finset.max'_mem S ⟨0, h0⟩
    have hs_le : s ≤ v2M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1)
    refine ⟨s, hs_le, (Finset.mem_filter.mp hs_mem).2, fun hsucc ↦ ?_⟩
    by_cases hlt : s < v2M
    · have hs1 : s + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
      have := Finset.le_max' S (s + 1) hs1
      omega
    · have hseq : s = v2M := by omega
      exact hB0_ndvd (hseq ▸ hsucc.1)
  obtain ⟨s, hs_le, ⟨⟨A₀, hA₀⟩, ⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, hA₃⟩⟩, hs_max⟩ := hs_ex
  have hA_prim : ¬ ((2 : ℤ) ∣ A₀ ∧ (2 : ℤ) ∣ A₁ ∧ (2 : ℤ) ∣ A₂ ∧ (2 : ℤ) ∣ A₃) := by
    rintro ⟨⟨a₀, rfl⟩, ⟨a₁, rfl⟩, ⟨a₂, rfl⟩, ⟨a₃, rfl⟩⟩
    exact hs_max ⟨⟨a₀, by rw [hA₀, pow_succ]; ring⟩, ⟨a₁, by rw [hA₁, pow_succ]; ring⟩,
      ⟨a₂, by rw [hA₂, pow_succ]; ring⟩, ⟨a₃, by rw [hA₃, pow_succ]; ring⟩⟩
  have hA_dvd64 : (64 : ℤ) ∣ A₀ ^ 2 - D * A₁ ^ 2 + a * A₂ ^ 2 - D * a * A₃ ^ 2 := by
    have h2s_dvd_rhs : (2 : ℤ) ^ (2 * s + 6) ∣ (M : ℤ) ^ 2 * (t ^ 2 + c) := by
      have hpow_le : 2 * s + 6 ≤ 2 * v2M + 10 := by omega
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hpow_le) ht_dvd) _
    obtain ⟨q, hq⟩ := h2s_dvd_rhs
    have hfac : B₀ ^ 2 - D * B₁ ^ 2 + a * B₂ ^ 2 - D * a * B₃ ^ 2 =
        (2 : ℤ) ^ (2 * s) * (A₀ ^ 2 - D * A₁ ^ 2 + a * A₂ ^ 2 - D * a * A₃ ^ 2) := by
      rw [hA₀, hA₁, hA₂, hA₃, mul_comm 2 s, pow_mul]; ring
    rw [hfac] at hB_norm
    have hpow_split : (2 : ℤ) ^ (2 * s + 6) = (2 : ℤ) ^ (2 * s) * 64 := by
      rw [pow_add]; norm_num
    rw [hpow_split, mul_assoc] at hq
    have hne : (2 : ℤ) ^ (2 * s) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact ⟨q, mul_left_cancel₀ hne (hB_norm.trans hq)⟩
  have hP_cases := even_primeDiscr_cases hD_fund hP hp2
  obtain ⟨hPD', hD'_mod4⟩ := even_primeDiscrs_sdiff_mod4 hD_fund hP hp2
  have hcongr := even_genus_dvd64_congr hP_cases hD'_mod4 ha_odd hA_prim (by rwa [hPD'])
  exact chiD_neg_eq_one_of_even_genus_congr hP_fund hP_cases hcongr

end EvenGenus

/-! ## Section 4: Principal genus, `grossTraceInterior` class-pair formula, and 2-torsion -/

section PrincipalGenusAndTrace

lemma monoidHom_prod_apply {α G H : Type*} [CommGroup G] [CommGroup H]
    (s : Finset α) (f : α → G →* H) (x : G) :
    (∏ a ∈ s, f a) x = ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

lemma isSquare_iff_forall_genusChar_eq_one {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    IsSquare A ↔ ∀ P (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund),
      GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A = 1 := by
  have hsum := GrossGenus.sum_genusCharClassGroup_powerset_eq hD_neg hD_fund A
  have hprod : ∑ S ∈ (GrossGenus.primeDiscrsOf hD_fund).powerset,
      (if hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund then
        (GrossGenus.genusCharClassGroup hD_neg hD_fund hS A : ℂ) else 0) =
      ∏ P ∈ GrossGenus.primeDiscrsOf hD_fund,
        (1 + if hP : P ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) else 0) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS' := Finset.mem_powerset.mp hS
    rw [dite_eq_left hS', GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS',
      monoidHom_prod_apply, Units.coe_prod, Int.cast_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ ↦ by rw [dite_eq_left (hS' P.2)]
  rw [hprod] at hsum
  constructor
  · intro hsq P hP
    rw [ite_eq_left hsq] at hsum
    by_contra hne
    have hm1 : GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A = -1 := by
      rcases Int.units_eq_one_or (GrossGenus.genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) A) with h1 | hm1
      · exact absurd h1 hne
      · exact hm1
    have h0 : ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund,
        (1 + if hQ : Q ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hQ) A : ℂ) else 0) = 0 := by
      refine Finset.prod_eq_zero hP ?_
      rw [dite_eq_left hP, hm1]; norm_num
    rw [h0] at hsum
    exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) hsum.symm
  · intro hall
    have h2t : ∏ P ∈ GrossGenus.primeDiscrsOf hD_fund,
        (1 + if hP : P ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) else 0) =
        (2 : ℂ) ^ (GrossGenus.primeDiscrsOf hD_fund).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      rw [dite_eq_left hP, hall P hP]; norm_num
    rw [h2t] at hsum
    by_contra hnsq
    rw [ite_eq_right hnsq] at hsum
    exact pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0) hsum

set_option maxHeartbeats 800000 in
open Classical in
/-- Level-independent genus-theory rewriting of `GrossTraceLocal.grossTraceInterior N hD_fund m`
as a weighted sum over ideal-class pairs `(C₁, C₂)` satisfying `IsSquare (C₁ * C₂ * C_W)`,
given any class `C_W ∈ Cl(K)` whose genus characters equal `χ_P(-N)`. -/
lemma grossTraceInterior_eq_sum_classPairs (N : ℕ) {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (C_W : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (hCW : ∀ P (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund),
      let hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
      letI : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
      (GrossGenus.genusCharClassGroup hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) C_W : ℂ) =
        TauTrack.S75.TwistFricke.chiD hP_fund (-N : ℤ))
    {m : ℕ} (_hm : 0 < m) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    GrossTraceLocal.grossTraceInterior N hD_fund m =
      ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ N ∣ m * D.natAbs - n₁),
        let n₂ := (m * D.natAbs - n₁) / N
        let T := (GrossGenus.primeDiscrsOf hD_fund).filter
          (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
        (2 : ℂ) ^ T.card *
          ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
            if IsSquare (C₁ * C₂ * C_W) then
              (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ)
            else 0 := by
  classical
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  dsimp only [GrossTraceLocal.grossTraceInterior]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁
  set n₂ := (m * D.natAbs - n₁) / N
  have hn12_eq : n₁ + N * n₂ = m * D.natAbs := by
    have hmul : N * n₂ = m * D.natAbs - n₁ := Nat.mul_div_cancel' hn₁.2
    omega
  set T := (GrossGenus.primeDiscrsOf hD_fund).filter (fun P ↦ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁)
  have hpow_eq : (GrossGenus.primeDiscrsOf hD_fund).powerset.filter
      (fun S ↦ ∀ P ∈ S, GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁) = T.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, T]
    constructor
    · rintro ⟨hS, hall⟩ P hPS; exact Finset.mem_filter.mpr ⟨hS hPS, hall P hPS⟩
    · intro hS
      exact ⟨fun P hPS ↦ (Finset.mem_filter.mp (hS hPS)).1,
        fun P hPS ↦ (Finset.mem_filter.mp (hS hPS)).2⟩
  rw [hpow_eq]
  have hS_term : ∀ S ∈ T.powerset,
      (if hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund then
        let D₁ := ∏ P ∈ S, P
        let D₂ := ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ S, Q
        letI : NeZero D₁.natAbs :=
          GrossGenus.neZero_natAbs_of_isFundamentalDiscr (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
        letI : NeZero D₂.natAbs :=
          GrossGenus.neZero_natAbs_of_isFundamentalDiscr
            (GrossGenus.isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
        TauTrack.S75.TwistFricke.chiD (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS) (-N : ℤ) *
          GrossGenus.rGenus D₁ D₂ (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
            (GrossGenus.isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₁ *
          GrossGenus.rGenus D₁ D₂ (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
            (GrossGenus.isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) n₂
      else 0) =
      ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
        (GrossGenus.idealClassCount C₁ n₁ : ℂ) * (GrossGenus.idealClassCount C₂ n₂ : ℂ) *
          (if hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund then
            (GrossGenus.genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_W) : ℂ) else 0) := by
    intro S hST
    have hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund := (Finset.mem_powerset.mp hST).trans (Finset.filter_subset _ _)
    rw [dite_eq_left hS]
    simp_rw [dite_eq_left hS]
    have hchi_CW : let D₁ := ∏ P ∈ S, P
        letI : NeZero D₁.natAbs :=
          GrossGenus.neZero_natAbs_of_isFundamentalDiscr (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS)
        TauTrack.S75.TwistFricke.chiD (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS) (-N : ℤ) =
          (GrossGenus.genusCharClassGroup hD_neg hD_fund hS C_W : ℂ) := by
      have hind : ∀ (S₀ : Finset ℤ) (hS₀ : S₀ ⊆ GrossGenus.primeDiscrsOf hD_fund),
          let D₁ := ∏ P ∈ S₀, P
          letI : NeZero D₁.natAbs :=
            GrossGenus.neZero_natAbs_of_isFundamentalDiscr (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀)
          TauTrack.S75.TwistFricke.chiD (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀) (-N : ℤ) =
            (GrossGenus.genusCharClassGroup hD_neg hD_fund hS₀ C_W : ℂ) := by
        intro S₀
        induction S₀ using Finset.induction with
        | empty =>
          intro hS₀
          dsimp only
          rw [GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀]
          simp only [Finset.univ_eq_empty, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, Int.cast_one]
          have h1 : (∏ P ∈ (∅ : Finset ℤ), P) = 1 := Finset.prod_empty
          have hcongr : ∀ (E : ℤ) [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) (_ : E = 1),
              TauTrack.S75.TwistFricke.chiD hE (-N : ℤ) = 1 := by
            rintro E _ hE rfl
            rw [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
            simp [DirichletCharacter.modOne_eq_one']
          exact hcongr _ _ h1
        | @insert P S₀ hP_not ih =>
          intro hS₀
          have hP : P ∈ GrossGenus.primeDiscrsOf hD_fund := hS₀ (Finset.mem_insert_self P S₀)
          have hS₀' : S₀ ⊆ GrossGenus.primeDiscrsOf hD_fund := (Finset.subset_insert P S₀).trans hS₀
          have hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
          have hS₀_fund := GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀'
          have hcop : IsCoprime P (∏ Q ∈ S₀, Q) := by
            refine IsCoprime.prod_right fun Q hQ ↦ ?_
            exact GrossGenus.isCoprime_of_mem_primeDiscrsOf hD_fund hP (hS₀' hQ) (fun heq ↦ hP_not (heq ▸ hQ))
          have hprod : ∏ Q ∈ insert P S₀, Q = P * ∏ Q ∈ S₀, Q := Finset.prod_insert hP_not
          let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
          let : NeZero (∏ Q ∈ S₀, Q).natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hS₀_fund
          have hchi_mul :
              TauTrack.S75.TwistFricke.chiD (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀) (-N : ℤ) =
                TauTrack.S75.TwistFricke.chiD hP_fund (-N : ℤ) *
                  TauTrack.S75.TwistFricke.chiD hS₀_fund (-N : ℤ) := by
            have hmul := TauCeti.Multiquadratic.fundamentalDiscriminantChar_mul hP_fund hS₀_fund hcop (-N : ℤ)
            have hcongr : TauCeti.Multiquadratic.fundamentalDiscriminantChar (∏ Q ∈ insert P S₀, Q)
                (GrossGenus.isFundamentalDiscr_prod_subset hD_fund hS₀) (-N : ℤ) =
                TauCeti.Multiquadratic.fundamentalDiscriminantChar (P * ∏ Q ∈ S₀, Q)
                  (hP_fund.mul hS₀_fund hcop) (-N : ℤ) := by
              have : ∀ (E₁ E₂ : ℤ) (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂)
                  (_ : E₁ = E₂),
                  TauCeti.Multiquadratic.fundamentalDiscriminantChar E₁ h₁ (-N : ℤ) =
                  TauCeti.Multiquadratic.fundamentalDiscriminantChar E₂ h₂ (-N : ℤ) := by
                rintro E₁ E₂ h₁ h₂ rfl; rfl
              exact this _ _ _ _ hprod
            rw [TauTrack.S75.TwistFricke.chiD, TauTrack.S75.TwistFricke.chiD, TauTrack.S75.TwistFricke.chiD,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply, hcongr, hmul, Int.cast_mul]
          rw [hchi_mul, ih hS₀', ← hCW P hP]
          rw [GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀,
            GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS₀',
            monoidHom_prod_apply, monoidHom_prod_apply,
            Units.coe_prod, Units.coe_prod, Int.cast_prod, Int.cast_prod]
          have h1 : ∏ x ∈ insert P S₀,
              (if hx : x ∈ GrossGenus.primeDiscrsOf hD_fund then
                (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_W : ℂ) else 1) =
              (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) C_W : ℂ) *
              ∏ x ∈ S₀,
                (if hx : x ∈ GrossGenus.primeDiscrsOf hD_fund then
                  (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_W : ℂ) else 1) := by
            rw [Finset.prod_insert hP_not, dite_eq_left hP]
          have h2 : ∏ x : ↥(insert P S₀),
              (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀ x.2)) C_W : ℂ) =
              ∏ x ∈ insert P S₀,
                (if hx : x ∈ GrossGenus.primeDiscrsOf hD_fund then
                  (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_W : ℂ) else 1) := by
            rw [← Finset.prod_coe_sort (insert P S₀)]
            refine Finset.prod_congr rfl fun x _ ↦ by rw [dite_eq_left (hS₀ x.2)]
          have h3 : ∏ x : ↥S₀,
              (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr (hS₀' x.2)) C_W : ℂ) =
              ∏ x ∈ S₀,
                (if hx : x ∈ GrossGenus.primeDiscrsOf hD_fund then
                  (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hx) C_W : ℂ) else 1) := by
            rw [← Finset.prod_coe_sort S₀]
            refine Finset.prod_congr rfl fun x _ ↦ by rw [dite_eq_left (hS₀' x.2)]
          rw [h2, h3, h1]
      exact hind S hS
    dsimp only at hchi_CW
    rw [hchi_CW, ← GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund hS n₁,
      ← GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund hS n₂]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C₁ _ ↦ Finset.sum_congr rfl fun C₂ _ ↦ ?_
    simp only [map_mul, Units.val_mul, Int.cast_mul]
    ring
  rw [Finset.sum_congr rfl hS_term]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := T.powerset)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
  rw [← Finset.mul_sum]
  have hprod_T : ∑ S ∈ T.powerset,
      (if hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund then
        (GrossGenus.genusCharClassGroup hD_neg hD_fund hS (C₁ * C₂ * C_W) : ℂ) else 0) =
      ∏ P ∈ T, (1 + if hP : P ∈ GrossGenus.primeDiscrsOf hD_fund then
        (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) : ℂ) else 0) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S hST ↦ ?_
    have hS : S ⊆ GrossGenus.primeDiscrsOf hD_fund := (Finset.mem_powerset.mp hST).trans (Finset.filter_subset _ _)
    rw [dite_eq_left hS, GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund hS,
      monoidHom_prod_apply, Units.coe_prod, Int.cast_prod, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ ↦ by rw [dite_eq_left (hS P.2)]
  rw [hprod_T]
  by_cases hzero : GrossGenus.idealClassCount C₁ n₁ = 0 ∨ GrossGenus.idealClassCount C₂ n₂ = 0
  · rcases hzero with h | h <;> simp [h]
  · push Not at hzero
    obtain ⟨h1_ne, h2_ne⟩ := hzero
    obtain ⟨I₁, hI₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1_ne)
    obtain ⟨I₂, hI₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h2_ne)
    have hI₁_norm : Ideal.absNorm I₁.1 = n₁ := Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI₁).1
    have hI₁_cls : ClassGroup.mk0 I₁ = C₁ := (Finset.mem_filter.mp hI₁).2
    have hI₂_norm : Ideal.absNorm I₂.1 = n₂ := Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp hI₂).1
    have hI₂_cls : ClassGroup.mk0 I₂ = C₂ := (Finset.mem_filter.mp hI₂).2
    have hnotT_one : ∀ P (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund), P ∉ T →
        GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) = 1 := by
      intro P hP hP_notT
      obtain ⟨hp_prime, ⟨kP, hkP1, hkP_eq⟩, hP_dvd_D, hp_dvd_D, hcop_P_iff⟩ :=
        primeDiscrsOf_basic_props hD_fund hP
      have hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
      let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
      have hp_ndvd_n1 : ¬ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁ := fun h ↦ hP_notT (Finset.mem_filter.mpr ⟨hP, h⟩)
      have hcop_n1 : Nat.Coprime n₁ (GrossTraceLocal.primeOfPrimeDiscr P) :=
        (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_n1).symm
      have hp_ndvd_n2 : ¬ GrossTraceLocal.primeOfPrimeDiscr P ∣ n₂ := by
        intro h2
        have hpn1 : GrossTraceLocal.primeOfPrimeDiscr P ∣ n₁ := by
          have h1 : GrossTraceLocal.primeOfPrimeDiscr P ∣ m * D.natAbs := dvd_mul_of_dvd_right hp_dvd_D m
          have h2' : GrossTraceLocal.primeOfPrimeDiscr P ∣ N * n₂ := dvd_mul_of_dvd_right h2 N
          rw [← hn12_eq] at h1
          exact (Nat.dvd_add_left h2').mp h1
        exact hp_ndvd_n1 hpn1
      have hcop_n2 : Nat.Coprime n₂ (GrossTraceLocal.primeOfPrimeDiscr P) :=
        (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_n2).symm
      have hval_c : (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
          (C₁ * C₂ * C_W) : ℂ) = 1 := by
        rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul,
          ← hI₁_cls, ← hI₂_cls,
          genusChar_mk0_eq_chiD hD_neg hD_fund hP I₁ (hI₁_norm ▸ hcop_n1),
          genusChar_mk0_eq_chiD hD_neg hD_fund hP I₂ (hI₂_norm ▸ hcop_n2),
          hCW P hP, hI₁_norm, hI₂_norm]
        have hP_dvd_mn : P.natAbs ∣ m * D.natAbs :=
          dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hP_dvd_D) m
        have hmod : (((-(N : ℤ)) * (n₂ : ℤ) : ℤ) : ZMod P.natAbs) = ((n₁ : ℤ) : ZMod P.natAbs) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
          obtain ⟨q, hq⟩ := hP_dvd_mn
          refine ⟨(q : ℤ), ?_⟩
          have h1 : (n₁ : ℤ) + (N : ℤ) * (n₂ : ℤ) = (P.natAbs : ℤ) * (q : ℤ) := by
            exact_mod_cast (hn12_eq.trans hq)
          linarith
        have hchi_eq := congrArg (TauTrack.S75.TwistFricke.chiD hP_fund) hmod
        rw [Int.cast_mul, map_mul] at hchi_eq
        have hn1_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℤ)) ^ 2 = 1 :=
          chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast, hcop_P_iff]; exact hcop_n1)
        calc TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℕ) *
              TauTrack.S75.TwistFricke.chiD hP_fund (n₂ : ℕ) *
              TauTrack.S75.TwistFricke.chiD hP_fund (-N : ℤ)
            = TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℕ) *
                (TauTrack.S75.TwistFricke.chiD hP_fund (-N : ℤ) *
                  TauTrack.S75.TwistFricke.chiD hP_fund (n₂ : ℕ)) := by ring
          _ = (TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℤ)) ^ 2 := by
              have hchi_eq' : TauTrack.S75.TwistFricke.chiD hP_fund (-N : ℤ) *
                  TauTrack.S75.TwistFricke.chiD hP_fund (n₂ : ℕ) =
                  TauTrack.S75.TwistFricke.chiD hP_fund (n₁ : ℕ) := by
                simpa [Int.cast_natCast] using hchi_eq
              rw [hchi_eq']; simp [sq]
          _ = 1 := hn1_sq
      rcases Int.units_eq_one_or (GrossGenus.genusCharClassGroup hD_neg hD_fund
          (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W)) with h1 | hm1
      · exact h1
      · rw [hm1] at hval_c; norm_num at hval_c
    by_cases hsq : IsSquare (C₁ * C₂ * C_W)
    · rw [ite_eq_left hsq]
      have hall1 := (isSquare_iff_forall_genusChar_eq_one hD_neg hD_fund (C₁ * C₂ * C_W)).mp hsq
      have hprod2 : ∏ P ∈ T, (1 + if hP : P ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) : ℂ) else 0) =
          (2 : ℂ) ^ T.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun P hPT ↦ ?_
        have hP := (Finset.mem_filter.mp hPT).1
        rw [dite_eq_left hP, hall1 P hP]; norm_num
      rw [hprod2]; ring
    · rw [ite_eq_right hsq, mul_zero]
      have hex_ne : ∃ P, ∃ hP : P ∈ GrossGenus.primeDiscrsOf hD_fund,
          GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hsq ((isSquare_iff_forall_genusChar_eq_one hD_neg hD_fund (C₁ * C₂ * C_W)).mpr hall)
      obtain ⟨P, hP, hP_ne1⟩ := hex_ne
      have hPT : P ∈ T := by
        by_contra hnotT
        exact hP_ne1 (hnotT_one P hP hnotT)
      have hm1 : GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W) = -1 := by
        rcases Int.units_eq_one_or (GrossGenus.genusCharClassGroup hD_neg hD_fund
          (Finset.singleton_subset_iff.mpr hP) (C₁ * C₂ * C_W)) with h1 | hm1
        · exact absurd h1 hP_ne1
        · exact hm1
      have hprod0 : ∏ Q ∈ T, (1 + if hQ : Q ∈ GrossGenus.primeDiscrsOf hD_fund then
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hQ) (C₁ * C₂ * C_W) : ℂ) else 0) = 0 := by
        refine Finset.prod_eq_zero hPT ?_
        rw [dite_eq_left hP, hm1]; norm_num
      rw [hprod0, mul_zero]

open Classical in
/-- The 2-torsion subgroup of `Cl(K)` has cardinality `2^(t - 1)` where
`t = (primeDiscrsOf hD_fund).card`. -/
lemma card_clK_two_torsion {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))] :
    (Finset.univ.filter (fun g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ↦ g * g = 1)).card =
      2 ^ ((GrossGenus.primeDiscrsOf hD_fund).card - 1) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
  have : NumberField.IsTotallyComplex K :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  have : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ ↦ by
    have : 0 ≤ r * r := mul_self_nonneg r
    omega⟩
  obtain ⟨θ, d, hmin, hgen, hsf⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top (K := K) hK
  have hprod : ∏ P ∈ GrossGenus.primeDiscrsOf hD_fund, P = TauCeti.Multiquadratic.fundamentalDiscriminant d := by
    rw [GrossGenus.primeDiscrsOf_prod hD_fund]
    have h1 : NumberField.discr K = D :=
      QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
    have h2 : NumberField.discr K = TauCeti.Multiquadratic.fundamentalDiscriminant d :=
      TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
    exact h1.symm.trans h2
  have hcard := TauCeti.Multiquadratic.card_genusFiber_mul_two_pow hmin hgen hsf
    (fun _ hP ↦ GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP) hprod
    (0 : NumberField.NarrowClassGroup.ElementaryTwoQuotient K)
  set G := ClassGroup (𝓞 K)
  let e : NumberField.NarrowClassGroup K ≃* G := NumberField.NarrowClassGroup.toClassGroupEquiv
  have hcardG : Nat.card (NumberField.NarrowClassGroup K) = Fintype.card G := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  let sqHom : G →* G :=
    { toFun := fun g ↦ g * g
      map_one' := mul_one 1
      map_mul' := fun x y ↦ mul_mul_mul_comm x y x y }
  have hcard_sq : Nat.card {A : NumberField.NarrowClassGroup K //
      TauCeti.elementaryTwoQuotientMk A = 0} = Fintype.card sqHom.range := by
    have heq : {A : NumberField.NarrowClassGroup K // TauCeti.elementaryTwoQuotientMk A = 0} ≃
        sqHom.range :=
      { toFun := fun ⟨A, hA⟩ ↦
          ⟨e A, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff] at hA
            obtain ⟨B, hB⟩ := hA
            exact ⟨e B, by show e B * e B = e A; rw [← map_mul, ← hB]⟩⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨e.symm g, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff]
            obtain ⟨x, hx⟩ := hg
            exact ⟨e.symm x, by show e.symm g = e.symm x * e.symm x; rw [← map_mul]; exact congrArg e.symm hx.symm⟩⟩
        left_inv := fun ⟨A, _⟩ ↦ Subtype.ext (e.symm_apply_apply A)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.apply_symm_apply g) }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  rw [hcardG, hcard_sq] at hcard
  have hker_mul : Fintype.card sqHom.range * Fintype.card sqHom.ker = Fintype.card G := by
    have hq := Fintype.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [← hq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      mul_comm, ← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index sqHom.ker
  have hrange_pos : 0 < Fintype.card sqHom.range := Fintype.card_pos_iff.mpr ⟨⟨1, 1, mul_one 1⟩⟩
  have hker_eq : Fintype.card sqHom.ker = 2 ^ ((GrossGenus.primeDiscrsOf hD_fund).card - 1) :=
    mul_left_cancel₀ hrange_pos.ne' (hker_mul.trans hcard.symm)
  have hfilt_eq : (Finset.univ.filter (fun g : G ↦ g * g = 1)).card = Fintype.card sqHom.ker := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hfilt_eq, hker_eq]

open Classical in
lemma two_mul_card_twoTorsion_eq_two_pow {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))] :
    2 * (Finset.univ.filter (fun g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ↦
      g * g = 1)).card = 2 ^ (GrossGenus.primeDiscrsOf hD_fund).card := by
  have ht_pos : 1 ≤ (GrossGenus.primeDiscrsOf hD_fund).card := by
    by_contra h0
    have hempty : GrossGenus.primeDiscrsOf hD_fund = ∅ := Finset.card_eq_zero.mp (by omega)
    have hprod1 := GrossGenus.primeDiscrsOf_prod hD_fund
    rw [hempty, Finset.prod_empty] at hprod1
    omega
  rw [card_clK_two_torsion hD_neg hD_fund, ← pow_succ', Nat.sub_add_cancel ht_pos]

end PrincipalGenusAndTrace

end TauTrack.GrossZagier.GrossGenusTheory
