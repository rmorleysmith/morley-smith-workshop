/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.KolyvaginDeep.ModuleOrder

/-!
# Kolyvagin's depth-`n` induction (`KolyvaginDeepArgument`)

Proves the abstract depth-`n` Kolyvagin Selmer-length bound over `ℤ/p^N` for every odd prime `p`
and every divisibility `d = divExp p N (κ ∅)` with `2 * d < N`:

* `KolyvaginDeepArgument`: bundles the ambient cohomology tower `H M` (`M ≤ N`), involutions `τ M`,
  Selmer submodules `Sel M`, local spaces `(V M ℓ, B M ℓ, τV M ℓ, U M ℓ)` with
  `LagrangianInvolutionDeep`, level inclusions `H M ↪ H N` identifying `Sel M ≃ Sel N [p^M]`,
  Kolyvagin classes `κ : Finset P → H N` for ALL finite `s`, level-lowered global reciprocity,
  the depth-`N` finite–singular inequality `singDiv_ℓ(κ_s) ≤ divExp_ℓ(κ_{s \ ℓ})`, and the
  2-class Chebotarev order-preserving choice of `ℓ`.
* **`lenExp_strictSelmer_le_of_divExp` (Master Induction `Q(d)`)**: for every `s` with
  `divExp p N (κ s) = d`, `2 * d < N`, and `M = N - d`,
  `lenExp p (S(s, M)^δ) + lenExp p (S(s, M)^{-δ}) ≤ expExp p (S(s, M)^δ) + 2 * d`,
  where `δ = (-1)^|s| ε` is the `τ`-sign of `κ s`.
* **`lenExp_selmer_le`**: at `s = ∅`, `lenExp p (Sel (N - d)) ≤ (N - d) + 2 * d`, and
  `expExp p (Sel (N - d)^{-ε}) ≤ d`.

Bookkeeping structure inspired by the cyclotomic depth-`n` Kolyvagin module-length descent in
`lsernau/grh-lean` (Apache 2.0, after Alpöge/Rubin; `Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds`
and `Lib/Cyclotomic/OddSha`). The elliptic-curve Heegner sign-alternating induction follows
Kolyvagin (1990), Gross (1991, §10), and McCallum (1991, §4), requiring only global reciprocity
(no Poitou–Tate equality) and 2-class Chebotarev (valid for all odd primes including `p = 3`).
-/

@[expose] public section

namespace TauTrack.KolyvaginDeep

/-- Abstract data and axioms of Kolyvagin's depth-`n` induction at ambient modulus `p ^ N`. -/
structure KolyvaginDeepArgument (p N : ℕ) [Fact p.Prime] {P : Type*} [DecidableEq P]
    (H : ℕ → Type*) [∀ M, AddCommGroup (H M)] [∀ M, Module (ZMod (p ^ M)) (H M)]
    (τ : ∀ M, H M →ₗ[ZMod (p ^ M)] H M)
    (Sel : ∀ M, Submodule (ZMod (p ^ M)) (H M)) [∀ M, Finite (Sel M)]
    (V : ℕ → P → Type*) [∀ M ℓ, AddCommGroup (V M ℓ)] [∀ M ℓ, Module (ZMod (p ^ M)) (V M ℓ)]
    (B : ∀ M ℓ, V M ℓ →ₗ[ZMod (p ^ M)] V M ℓ →ₗ[ZMod (p ^ M)] ZMod (p ^ M))
    (τV : ∀ M ℓ, V M ℓ →ₗ[ZMod (p ^ M)] V M ℓ)
    (U : ∀ M ℓ, Submodule (ZMod (p ^ M)) (V M ℓ))
    (loc : ∀ M ℓ, H M →ₗ[ZMod (p ^ M)] V M ℓ)
    (inclH : ∀ {M}, M ≤ N → H M →+ H N)
    (inclV : ∀ {M}, M ≤ N → ∀ ℓ, V M ℓ →+ V N ℓ)
    (ε : ℤ) (κ : Finset P → H N) : Prop where
  hp2 : p ≠ 2
  ε_mul_ε : ε * ε = 1
  involutive : ∀ M c, τ M (τ M c) = c
  sel_τ : ∀ M c, c ∈ Sel M → τ M c ∈ Sel M
  lagrangian : ∀ M ℓ, 1 ≤ M → M ≤ N → LagrangianInvolutionDeep p M (B M ℓ) (τV M ℓ) (U M ℓ)
  loc_map : ∀ M ℓ c, loc M ℓ (τ M c) = τV M ℓ (loc M ℓ c)
  loc_mem : ∀ M ℓ c, c ∈ Sel M → loc M ℓ c ∈ U M ℓ
  inclH_injective : ∀ {M} (hM : M ≤ N), Function.Injective (inclH hM)
  inclV_injective : ∀ {M} (hM : M ≤ N) (ℓ : P), Function.Injective (inclV hM ℓ)
  inclH_τ : ∀ {M} (hM : M ≤ N) (c : H M), inclH hM (τ M c) = τ N (inclH hM c)
  inclV_loc : ∀ {M} (hM : M ≤ N) (ℓ : P) (c : H M),
    loc N ℓ (inclH hM c) = inclV hM ℓ (loc M ℓ c)
  inclV_mem_U : ∀ {M} (hM : M ≤ N) (ℓ : P) (v : V M ℓ),
    v ∈ U M ℓ ↔ inclV hM ℓ v ∈ U N ℓ
  inclH_mem_Sel : ∀ {M} (hM : M ≤ N) (c : H M), c ∈ Sel M ↔ inclH hM c ∈ Sel N
  inclH_surj_Sel : ∀ {M} (hM : M ≤ N) (c : H N), c ∈ Sel N → p ^ M • c = 0 →
    ∃ c' : H M, inclH hM c' = c
  κ_eigen : ∀ s : Finset P,
    τ N (κ s) = ((ε * (-1 : ℤ) ^ s.card : ℤ) : ZMod (p ^ N)) • κ s
  κ_lift_recip : ∀ (s : Finset P) {M : ℕ} (hM : M ≤ N), p ^ M • κ s = 0 →
    ∃ κ' : H M, inclH hM κ' = κ s ∧
      ∀ c : H M, c ∈ Sel M → ∑ q ∈ s, B M q (loc M q c) (loc M q κ') = 0
  singDiv_le : ∀ (s : Finset P) (ℓ : P), ℓ ∈ s →
    singDiv p N (U N ℓ) (loc N ℓ (κ s)) ≤ divExp p N (loc N ℓ (κ (s.erase ℓ)))
  cheb_pair : ∀ (c₁ c₂ : H N) (δ₁ δ₂ : ZMod (p ^ N)),
    δ₁ * δ₁ = 1 → δ₂ * δ₂ = 1 → τ N c₁ = δ₁ • c₁ → τ N c₂ = δ₂ • c₂ →
    ∀ S : Finset P, ∃ ℓ ∉ S,
      ordExp p (loc N ℓ c₁) = ordExp p c₁ ∧ ordExp p (loc N ℓ c₂) = ordExp p c₂

namespace KolyvaginDeepArgument

variable {p N : ℕ} [hp : Fact p.Prime] {P : Type*} [DecidableEq P]
  {H : ℕ → Type*} [∀ M, AddCommGroup (H M)] [∀ M, Module (ZMod (p ^ M)) (H M)]
  {τ : ∀ M, H M →ₗ[ZMod (p ^ M)] H M}
  {Sel : ∀ M, Submodule (ZMod (p ^ M)) (H M)} [∀ M, Finite (Sel M)]
  {V : ℕ → P → Type*} [∀ M ℓ, AddCommGroup (V M ℓ)] [∀ M ℓ, Module (ZMod (p ^ M)) (V M ℓ)]
  {B : ∀ M ℓ, V M ℓ →ₗ[ZMod (p ^ M)] V M ℓ →ₗ[ZMod (p ^ M)] ZMod (p ^ M)}
  {τV : ∀ M ℓ, V M ℓ →ₗ[ZMod (p ^ M)] V M ℓ}
  {U : ∀ M ℓ, Submodule (ZMod (p ^ M)) (V M ℓ)}
  {loc : ∀ M ℓ, H M →ₗ[ZMod (p ^ M)] V M ℓ}
  {inclH : ∀ {M}, M ≤ N → H M →+ H N}
  {inclV : ∀ {M}, M ≤ N → ∀ ℓ, V M ℓ →+ V N ℓ}
  {ε : ℤ} {κ : Finset P → H N}

/-- Sign `ε_s = (-1)^|s| * ε` in `ℤ`. -/
def signInt (ε : ℤ) (s : Finset P) : ℤ := ε * (-1 : ℤ) ^ s.card

omit [DecidableEq P] in
theorem signInt_mul_self (hε : ε * ε = 1) (s : Finset P) :
    signInt ε s * signInt ε s = 1 := by
  simp only [signInt]
  calc (ε * (-1) ^ s.card) * (ε * (-1) ^ s.card)
      = (ε * ε) * ((-1) ^ s.card * (-1) ^ s.card) := by ring
    _ = 1 * ((-1) * (-1)) ^ s.card := by rw [hε, ← mul_pow]
    _ = 1 := by norm_num

theorem signInt_insert {ℓ : P} {s : Finset P} (hℓ : ℓ ∉ s) :
    signInt ε (insert ℓ s) = -signInt ε s := by
  simp only [signInt, Finset.card_insert_of_notMem hℓ, pow_succ]
  ring

/-- The strict Selmer submodule at modulus `p ^ M` inside `H N`:
`S(s, M, δ) = { c ∈ Sel N | p ^ M • c = 0 ∧ τ N c = δ • c ∧ ∀ q ∈ s, loc N q c = 0 }`. -/
def strictEigen (SelN : Submodule (ZMod (p ^ N)) (H N)) (τN : H N →ₗ[ZMod (p ^ N)] H N)
    (locN : ∀ ℓ, H N →ₗ[ZMod (p ^ N)] V N ℓ) (s : Finset P) (M : ℕ) (δ : ZMod (p ^ N)) :
    Submodule (ZMod (p ^ N)) (H N) where
  carrier := { c | c ∈ SelN ∧ p ^ M • c = 0 ∧ τN c = δ • c ∧ ∀ q ∈ s, locN q c = 0 }
  add_mem' {a b} ha hb :=
    ⟨SelN.add_mem ha.1 hb.1, by rw [nsmul_add, ha.2.1, hb.2.1, add_zero],
     by rw [map_add, ha.2.2.1, hb.2.2.1, smul_add],
     fun q hq ↦ by rw [map_add, ha.2.2.2 q hq, hb.2.2.2 q hq, add_zero]⟩
  zero_mem' :=
    ⟨SelN.zero_mem, nsmul_zero _, by rw [map_zero, smul_zero], fun _ _ ↦ map_zero _⟩
  smul_mem' r {a} ha :=
    ⟨SelN.smul_mem r ha.1, by rw [← smul_comm, ha.2.1, smul_zero],
     by rw [map_smul, ha.2.2.1, smul_comm],
     fun q hq ↦ by rw [map_smul, ha.2.2.2 q hq, smul_zero]⟩

instance finite_strictEigen (s : Finset P) (M : ℕ) (δ : ZMod (p ^ N)) :
    Finite (strictEigen (Sel N) (τ N) (loc N) s M δ) :=
  Finite.of_injective
    (fun x : strictEigen (Sel N) (τ N) (loc N) s M δ ↦ (⟨x.1, x.2.1⟩ : Sel N))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : Sel N ↦ z.1) h))

omit hp [DecidableEq P] [∀ M, Finite (Sel M)] in
/-- `S(s, M, δ) ≤ S(s, M', δ)` whenever `M ≤ M'`. -/
theorem strictEigen_le_of_le {s : Finset P} {M M' : ℕ} (hMM' : M ≤ M') (δ : ZMod (p ^ N)) :
    strictEigen (Sel N) (τ N) (loc N) s M δ ≤ strictEigen (Sel N) (τ N) (loc N) s M' δ := by
  intro c hc
  refine ⟨hc.1, ?_, hc.2.2.1, hc.2.2.2⟩
  rw [show M' = M + (M' - M) by omega, pow_add, mul_nsmul, hc.2.1, smul_zero]

omit hp [DecidableEq P] [∀ M, Finite (Sel M)] in
/-- `S(s', M, δ) ≤ S(s, M, δ)` whenever `s ⊆ s'`. -/
theorem strictEigen_le_of_subset {s s' : Finset P} (hss' : s ⊆ s') (M : ℕ) (δ : ZMod (p ^ N)) :
    strictEigen (Sel N) (τ N) (loc N) s' M δ ≤ strictEigen (Sel N) (τ N) (loc N) s M δ :=
  fun _ hc ↦ ⟨hc.1, hc.2.1, hc.2.2.1, fun q hq ↦ hc.2.2.2 q (hss' hq)⟩

/-- Monotonicity of `lenExp` along submodule inclusion. -/
theorem lenExp_strictEigen_mono {A B : Submodule (ZMod (p ^ N)) (H N)} [Finite A] [Finite B]
    (hAB : A ≤ B) : lenExp p A ≤ lenExp p B :=
  lenExp_le_of_injective (p := p) (N := N) (f := Submodule.inclusion hAB)
    (Submodule.inclusion_injective hAB)

/-- Monotonicity of `expExp` along submodule inclusion. -/
theorem expExp_strictEigen_mono {A B : Submodule (ZMod (p ^ N)) (H N)} [Finite A] [Finite B]
    (hAB : A ≤ B) : expExp p A ≤ expExp p B :=
  expExp_le_of_injective (p := p) (N := N) (f := (Submodule.inclusion hAB).toAddMonoidHom)
    (Submodule.inclusion_injective hAB)

/-- **One-prime restriction step**: restricting `S(s, M, δ)` at a single place `ℓ` drops `lenExp`
by at most `expExp p (S(s, M, δ))`:
`lenExp p (S(s, M, δ)) ≤ expExp p (S(s, M, δ)) + lenExp p (S(insert ℓ s, M, δ))`. -/
theorem lenExp_strictEigen_le_add_insert
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    (hN1 : 1 ≤ N) (s : Finset P) (ℓ : P) (M : ℕ) {δ : ZMod (p ^ N)} (hδ : δ * δ = 1) :
    lenExp p (strictEigen (Sel N) (τ N) (loc N) s M δ) ≤
      expExp p (strictEigen (Sel N) (τ N) (loc N) s M δ) +
        lenExp p (strictEigen (Sel N) (τ N) (loc N) (insert ℓ s) M δ) := by
  set A := strictEigen (Sel N) (τ N) (loc N) s M δ
  set A' := strictEigen (Sel N) (τ N) (loc N) (insert ℓ s) M δ
  let f : A →ₗ[ZMod (p ^ N)] V N ℓ := (loc N ℓ).comp A.subtype
  have hker_equiv : LinearMap.ker f ≃ A' :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact x.2
        · exact x.1.2.2.2.2 q hqs⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1,
        fun q hq ↦ y.2.2.2.2 q (Finset.mem_insert_of_mem hq)⟩,
        y.2.2.2.2 ℓ (Finset.mem_insert_self ℓ s)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Finite (LinearMap.range f) :=
    Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hlen_add := lenExp_eq_add_ker_range (p := p) (N := N) f
  have hker_len : lenExp p (LinearMap.ker f) = lenExp p A' := lenExp_congr hker_equiv
  -- `range f` lies in `(U N ℓ)^δ ≃ ZMod (p ^ N)`, so `lenExp (range f) ≤ expExp (range f) ≤ expExp A`.
  obtain ⟨u₀, hu₀U, hu₀τ, hu₀ord, hu₀gen⟩ := (hA.lagrangian N ℓ hN1 le_rfl).cyclic_eigen δ hδ
  have hu₀_N := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) u₀
  have hrange_inj : ∃ g : LinearMap.range f →+ ZMod (p ^ N), Function.Injective g := by
    have hcoeff : ∀ y : LinearMap.range f, ∃ c : ZMod (p ^ N), y.1 = c • u₀ := by
      rintro ⟨v, ⟨x, rfl⟩⟩
      exact hu₀gen (loc N ℓ x.1) (hA.loc_mem N ℓ x.1 x.2.1)
        (by rw [← hA.loc_map, x.2.2.2.1, map_smul])
    choose g hg using hcoeff
    have hunique : ∀ c₁ c₂ : ZMod (p ^ N), c₁ • u₀ = c₂ • u₀ → c₁ = c₂ := by
      intro c₁ c₂ h
      have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
      have hsub : (c₁ - c₂) • u₀ = 0 := by rw [sub_smul, h, sub_self]
      have hval : ((c₁ - c₂).val : ℕ) • u₀ = 0 := by
        rwa [← Nat.cast_smul_eq_nsmul (ZMod (p ^ N)), ZMod.natCast_zmod_val]
      have hdvd : p ^ N ∣ (c₁ - c₂).val := by
        have := addOrderOf_dvd_of_nsmul_eq_zero hval
        rwa [addOrderOf_eq_pow_ordExp hu₀_N, hu₀ord] at this
      have h0 : (c₁ - c₂).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (c₁ - c₂).val_lt
      exact sub_eq_zero.mp (ZMod.val_injective (p ^ N) (by simpa using h0))
    refine ⟨{ toFun := g
              map_zero' := hunique _ _ (by rw [zero_smul]; exact (hg 0).symm)
              map_add' := fun a b ↦ hunique _ _ (by
                rw [add_smul, ← hg a, ← hg b]; exact (hg (a + b)).symm) },
      fun a b hab ↦ Subtype.ext (by change g a = g b at hab; rw [hg a, hg b, hab])⟩
  obtain ⟨g, hg_inj⟩ := hrange_inj
  have hrange_len : lenExp p (LinearMap.range f) ≤ expExp p (LinearMap.range f) :=
    lenExp_le_expExp_of_injective_zmod hg_inj
  have hrange_exp : expExp p (LinearMap.range f) ≤ expExp p A :=
    expExp_le_of_map_surjective (p := p) (N := N) (f := f.rangeRestrict.toAddMonoidHom)
      f.surjective_rangeRestrict
  change lenExp p A ≤ expExp p A + lenExp p A'
  omega

/-- **Exact reciprocity step**: given `s`, `ℓ ∉ s`, `c ∈ S(s, M, -δ)` where `δ = signInt ε s`,
and `d' = divExp p N (κ (insert ℓ s))` with `M ≤ N - d'`, we get:
`ordExp p (loc N ℓ c) ≤ (N - d') - singOrd p (U N ℓ) (loc N ℓ (κ (insert ℓ s)))`,
hence `ordExp p (loc N ℓ c) + d' ≤ divExp p N (loc N ℓ (κ s))`! -/
theorem ordExp_loc_add_divExp_insert_le
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    (s : Finset P) {ℓ : P} (hℓ : ℓ ∉ s) {M : ℕ}
    (hM_le : M ≤ N - divExp p N (κ (insert ℓ s)))
    (hM'_pos : 1 ≤ N - divExp p N (κ (insert ℓ s)))
    {c : H N}
    (hc : c ∈ strictEigen (Sel N) (τ N) (loc N) s M
      ((-(signInt ε s) : ℤ) : ZMod (p ^ N))) :
    ordExp p (loc N ℓ c) + divExp p N (κ (insert ℓ s)) ≤ divExp p N (loc N ℓ (κ s)) := by
  set s' := insert ℓ s
  set d' := divExp p N (κ s')
  set M' := N - d'
  have hM'N : M' ≤ N := Nat.sub_le N d'
  have hκ_N := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (κ s')
  have hM'_eq : M' = ordExp p (κ s') := by
    have := ordExp_add_divExp hκ_N
    omega
  have hκ_kill : p ^ M' • κ s' = 0 := by rw [hM'_eq]; exact pow_ordExp_nsmul_eq_zero hκ_N
  obtain ⟨κ', hκ'_eq, hrecip⟩ := hA.κ_lift_recip s' hM'N hκ_kill
  -- Lift `c` into `Sel M'` via `inclH_surj_Sel`.
  have hc_kill : p ^ M' • c = 0 := by
    rw [show M' = M + (M' - M) by omega, pow_add, mul_nsmul, hc.2.1, smul_zero]
  obtain ⟨c', hc'_eq⟩ := hA.inclH_surj_Sel hM'N c hc.1 hc_kill
  have hc'_Sel : c' ∈ Sel M' := (hA.inclH_mem_Sel hM'N c').mpr (hc'_eq.symm ▸ hc.1)
  -- Global reciprocity on `s' = insert ℓ s` collapses to the single term at `ℓ`.
  have hsum := hrecip c' hc'_Sel
  rw [Finset.sum_insert hℓ] at hsum
  have hrest : ∑ q ∈ s, B M' q (loc M' q c') (loc M' q κ') = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq0 : loc M' q c' = 0 := by
      apply hA.inclV_injective hM'N q
      rw [← hA.inclV_loc, hc'_eq, map_zero]
      exact hc.2.2.2 q hq
    rw [hq0, map_zero, LinearMap.zero_apply]
  rw [hrest, add_zero] at hsum
  -- Both `c'` and `κ'` have `τ M'`-eigenvalue `δ' = -(signInt ε s) = signInt ε s'`.
  set δ' : ZMod (p ^ M') := ((signInt ε s' : ℤ) : ZMod (p ^ M'))
  have hδ' : δ' * δ' = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ M')) (signInt_mul_self hA.ε_mul_ε s')
    simpa [δ'] using this
  have hsmul_incl : ∀ (z : ℤ) (x : H M'),
      inclH hM'N ((z : ZMod (p ^ M')) • x) = (z : ZMod (p ^ N)) • inclH hM'N x := by
    intro z x
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  have hc'_τ : τ M' c' = δ' • c' := by
    apply hA.inclH_injective hM'N
    rw [hA.inclH_τ, hsmul_incl, hc'_eq, hc.2.2.1, signInt_insert hℓ]
  have hκ'_τ : τ M' κ' = δ' • κ' := by
    apply hA.inclH_injective hM'N
    rw [hA.inclH_τ, hsmul_incl, hκ'_eq, hA.κ_eigen s']
    rfl
  -- Apply the local duality law at modulus `M'`!
  have hloc_bound : ordExp p (loc M' ℓ c') ≤ singDiv p M' (U M' ℓ) (loc M' ℓ κ') :=
    (hA.lagrangian M' ℓ hM'_pos hM'N).ordExp_le_singDiv_of_pairing_eq_zero hδ'
      (hA.loc_mem M' ℓ c' hc'_Sel)
      (by rw [← hA.loc_map, hc'_τ, map_smul])
      (by rw [← hA.loc_map, hκ'_τ, map_smul])
      hsum
  -- Compare `ordExp` and `singOrd` across the injective map `inclV hM'N ℓ`.
  have hc'_ord : ordExp p (loc M' ℓ c') = ordExp p (loc N ℓ c) := by
    rw [← hc'_eq, hA.inclV_loc]
    exact (ordExp_map_eq_of_injective (p := p) (N := M') (hA.inclV_injective hM'N ℓ)
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M') (loc M' ℓ c'))).symm
  have hκ'_singOrd : singOrd p (U M' ℓ) (loc M' ℓ κ') = singOrd p (U N ℓ) (loc N ℓ (κ s')) := by
    apply le_antisymm
    · rw [← pow_nsmul_mem_iff_singOrd_le (p := p) (N := M'), hA.inclV_mem_U hM'N ℓ,
        map_nsmul, ← hA.inclV_loc, hκ'_eq]
      exact (pow_nsmul_mem_iff_singOrd_le (p := p) (N := N) (U N ℓ) (loc N ℓ (κ s')) _).mpr le_rfl
    · rw [← pow_nsmul_mem_iff_singOrd_le (p := p) (N := N), ← hκ'_eq, hA.inclV_loc,
        ← map_nsmul, ← hA.inclV_mem_U hM'N ℓ]
      exact (pow_nsmul_mem_iff_singOrd_le (p := p) (N := M') (U M' ℓ) (loc M' ℓ κ') _).mpr le_rfl
  have hsd_N := hA.singDiv_le s' ℓ (Finset.mem_insert_self ℓ s)
  rw [Finset.erase_insert hℓ] at hsd_N
  have hso_le : singOrd p (U N ℓ) (loc N ℓ (κ s')) ≤ N :=
    ordExp_le_zmod (p := p) (N := N) ((U N ℓ).mkQ (loc N ℓ (κ s')))
  have hso_le_M' : singOrd p (U M' ℓ) (loc M' ℓ κ') ≤ M' :=
    ordExp_le_zmod (p := p) (N := M') ((U M' ℓ).mkQ (loc M' ℓ κ'))
  -- `singDiv p M' = M' - singOrd = (N - d') - singOrd` and `N - singOrd ≤ divExp (loc N ℓ (κ s))`!
  change ordExp p (loc M' ℓ c') ≤ M' - singOrd p (U M' ℓ) (loc M' ℓ κ') at hloc_bound
  change N - singOrd p (U N ℓ) (loc N ℓ (κ s')) ≤ divExp p N (loc N ℓ (κ s)) at hsd_N
  rw [hc'_ord, hκ'_singOrd] at hloc_bound
  omega

omit [DecidableEq P] in
/-- Truncation invariance of `expExp` for `strictEigen`: if `M ≤ M'` and
`expExp p (S(s, M, δ)) < M`, then `expExp p (S(s, M', δ)) ≤ expExp p (S(s, M, δ))`. -/
theorem expExp_strictEigen_le_of_lt {s : Finset P} {M M' : ℕ} (hMM' : M ≤ M') (δ : ZMod (p ^ N))
    (hlt : expExp p (strictEigen (Sel N) (τ N) (loc N) s M δ) < M) :
    expExp p (strictEigen (Sel N) (τ N) (loc N) s M' δ) ≤
      expExp p (strictEigen (Sel N) (τ N) (loc N) s M δ) := by
  set A' := strictEigen (Sel N) (τ N) (loc N) s M' δ
  set A := strictEigen (Sel N) (τ N) (loc N) s M δ
  have heq : A ≃+ (nsmulAddMonoidHom (α := A') (p ^ M)).ker :=
    { toFun := fun x ↦ ⟨⟨x.1, strictEigen_le_of_le hMM' δ x.2⟩, Subtype.ext x.2.2.1⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2.1, congrArg Subtype.val y.2, y.1.2.2.2.1, y.1.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hexp_eq : expExp p (nsmulAddMonoidHom (α := A') (p ^ M)).ker = expExp p A :=
    le_antisymm
      (expExp_le_of_injective (p := p) (N := N) (f := heq.symm.toAddMonoidHom) heq.symm.injective)
      (expExp_le_of_injective (p := p) (N := N) (f := heq.toAddMonoidHom) heq.injective)
  rw [← hexp_eq] at hlt ⊢
  exact expExp_le_of_ker_nsmul_lt (p := p) (N := N) hlt

/-- **Case 1 of the Master Induction** (`e = expExp p (S(s, M, -δ)) > 0`, or base case `d = 0`):
given strong induction `ih` for all `d' < d`, proves both `e ≤ d` and the full length bound
`lenExp p (S(s, M, δ)) + lenExp p (S(s, M, -δ)) ≤ expExp p (S(s, M, δ)) + 2 * d` whenever
`e > 0` (and `S(s, M, -δ) = 0` when `d = 0`). -/
private theorem master_case_pos
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    {d : ℕ}
    (ih : ∀ d' < d, ∀ (s' : Finset P), divExp p N (κ s') = d' → 2 * d' < N →
      let δ' : ZMod (p ^ N) := ((signInt ε s' : ℤ) : ZMod (p ^ N))
      lenExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') δ') +
        lenExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') (-δ')) ≤
          expExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') δ') + 2 * d')
    (s : Finset P) (hd : divExp p N (κ s) = d) (h2d : 2 * d < N)
    (he_pos : 0 < expExp p (strictEigen (Sel N) (τ N) (loc N) s (N - d)
      (-((signInt ε s : ℤ) : ZMod (p ^ N))))) :
    let δ : ZMod (p ^ N) := ((signInt ε s : ℤ) : ZMod (p ^ N))
    lenExp p (strictEigen (Sel N) (τ N) (loc N) s (N - d) δ) +
      lenExp p (strictEigen (Sel N) (τ N) (loc N) s (N - d) (-δ)) ≤
        expExp p (strictEigen (Sel N) (τ N) (loc N) s (N - d) δ) + 2 * d := by
  set M := N - d
  set δ : ZMod (p ^ N) := ((signInt ε s : ℤ) : ZMod (p ^ N))
  have hδ : δ * δ = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ N)) (signInt_mul_self hA.ε_mul_ε s)
    simpa [δ] using this
  have hnegδ : (-δ) * (-δ) = 1 := by rw [neg_mul_neg, hδ]
  have hN1 : 1 ≤ N := by omega
  set e := expExp p (strictEigen (Sel N) (τ N) (loc N) s M (-δ))
  -- Pick `c ∈ S(s, M, -δ)` attaining the maximal order `e > 0`.
  obtain ⟨⟨c, hc⟩, hce⟩ := exists_ordExp_eq_expExp (p := p) (strictEigen (Sel N) (τ N) (loc N) s M (-δ))
  have hc_ord : ordExp p c = e := by
    have h1 := ordExp_map_eq_of_injective (p := p) (N := N)
      (f := (strictEigen (Sel N) (τ N) (loc N) s M (-δ)).subtype.toAddMonoidHom)
      Subtype.val_injective (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (⟨c, hc⟩ : _))
    exact h1.trans hce
  -- Apply 2-class Chebotarev to `(κ s, c)` outside `s`.
  obtain ⟨ℓ, hℓ, hℓκ, hℓc⟩ := hA.cheb_pair (κ s) c δ (-δ) hδ hnegδ (hA.κ_eigen s) hc.2.2.1 s
  set s' := insert ℓ s
  set d' := divExp p N (κ s')
  -- `singDiv_ℓ(κ s') ≤ divExp(loc_ℓ(κ s)) = d`, so `d' ≤ d` and `M ≤ N - d'`.
  have hdiv_loc : divExp p N (loc N ℓ (κ s)) = d := by
    rw [divExp, hℓκ]; exact hd
  have hd'_le : d' ≤ d := by
    have h1 := divExp_le_singDiv (p := p) (N := N) (U N ℓ) (loc N ℓ (κ s'))
    have h2 := hA.singDiv_le s' ℓ (Finset.mem_insert_self ℓ s)
    rw [Finset.erase_insert hℓ, hdiv_loc] at h2
    have h3 : divExp p N (κ s') ≤ divExp p N (loc N ℓ (κ s')) :=
      divExp_le_of_map (loc N ℓ).toAddMonoidHom
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (κ s'))
    exact h3.trans (h1.trans h2)
  have hM_le_M' : M ≤ N - d' := by omega
  have hM'_pos : 1 ≤ N - d' := by omega
  -- Global reciprocity at level `N - d'` yields `e + d' ≤ d`, hence `d' < d`!
  have hc_mem' : c ∈ strictEigen (Sel N) (τ N) (loc N) s M ((-(signInt ε s) : ℤ) : ZMod (p ^ N)) := by
    simpa [δ] using hc
  have hrec := hA.ordExp_loc_add_divExp_insert_le s hℓ hM_le_M' hM'_pos hc_mem'
  rw [hℓc, hc_ord, hdiv_loc] at hrec
  change e + d' ≤ d at hrec
  have hd'_lt : d' < d := by omega
  -- Apply the inductive hypothesis to `(s', d')`!
  have hih := ih d' hd'_lt s' rfl (by omega)
  dsimp only at hih ⊢
  have hsign' : ((signInt ε s' : ℤ) : ZMod (p ^ N)) = -δ := by
    rw [signInt_insert hℓ, Int.cast_neg]
  rw [hsign', neg_neg] at hih
  -- Since `e ≤ d < M`, truncation stability gives `expExp (S(s', N - d', -δ)) ≤ e`.
  have he_lt_M : e < M := by omega
  have hexp_s' : expExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') (-δ)) ≤ e := by
    have h1 : expExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') (-δ)) ≤
        expExp p (strictEigen (Sel N) (τ N) (loc N) s (N - d') (-δ)) :=
      expExp_strictEigen_mono (strictEigen_le_of_subset (Finset.subset_insert ℓ s) _ _)
    have h2 := expExp_strictEigen_le_of_lt (Sel := Sel) (τ := τ) (loc := loc) hM_le_M' (-δ) he_lt_M
    exact h1.trans h2
  -- Combine one-prime restriction steps at `ℓ` for both `δ` and `-δ` with `hih`!
  have hstep_pos := hA.lenExp_strictEigen_le_add_insert hN1 s ℓ M hδ
  have hstep_neg := hA.lenExp_strictEigen_le_add_insert hN1 s ℓ M hnegδ
  change lenExp p (strictEigen (Sel N) (τ N) (loc N) s M δ) ≤
    expExp p (strictEigen (Sel N) (τ N) (loc N) s M δ) +
      lenExp p (strictEigen (Sel N) (τ N) (loc N) s' M δ) at hstep_pos
  change lenExp p (strictEigen (Sel N) (τ N) (loc N) s M (-δ)) ≤
    e + lenExp p (strictEigen (Sel N) (τ N) (loc N) s' M (-δ)) at hstep_neg
  have hmono_pos : lenExp p (strictEigen (Sel N) (τ N) (loc N) s' M δ) ≤
      lenExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') δ) :=
    lenExp_strictEigen_mono (strictEigen_le_of_le hM_le_M' δ)
  have hmono_neg : lenExp p (strictEigen (Sel N) (τ N) (loc N) s' M (-δ)) ≤
      lenExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') (-δ)) :=
    lenExp_strictEigen_mono (strictEigen_le_of_le hM_le_M' (-δ))
  omega

/-- **Master Depth-`N` Induction `Q(d)`**:
for every `d` with `2 * d < N` and every finite set `s` of level-`p^N` Kolyvagin places with
`divExp p N (κ s) = d`, setting `M = N - d` and `δ = (-1)^|s| ε`:
`lenExp p (S(s, M, δ)) + lenExp p (S(s, M, -δ)) ≤ expExp p (S(s, M, δ)) + 2 * d`,
and moreover `expExp p (S(s, M, -δ)) ≤ d`. -/
theorem lenExp_strictSelmer_le_of_divExp
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ) :
    ∀ d : ℕ, ∀ (s : Finset P), divExp p N (κ s) = d → 2 * d < N →
      let δ : ZMod (p ^ N) := ((signInt ε s : ℤ) : ZMod (p ^ N))
      lenExp p (strictEigen (Sel N) (τ N) (loc N) s (N - d) δ) +
        lenExp p (strictEigen (Sel N) (τ N) (loc N) s (N - d) (-δ)) ≤
          expExp p (strictEigen (Sel N) (τ N) (loc N) s (N - d) δ) + 2 * d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s hd h2d
    set M := N - d
    set δ : ZMod (p ^ N) := ((signInt ε s : ℤ) : ZMod (p ^ N))
    have hδ : δ * δ = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ N)) (signInt_mul_self hA.ε_mul_ε s)
      simpa [δ] using this
    have hnegδ : (-δ) * (-δ) = 1 := by rw [neg_mul_neg, hδ]
    have hN1 : 1 ≤ N := by omega
    by_cases he : 0 < expExp p (strictEigen (Sel N) (τ N) (loc N) s M (-δ))
    · exact hA.master_case_pos ih s hd h2d he
    · -- Case 2: `expExp p (S(s, M, -δ)) = 0`, so `S(s, M, -δ) = 0`!
      have he0 : expExp p (strictEigen (Sel N) (τ N) (loc N) s M (-δ)) = 0 := by omega
      have hlen_neg0 : lenExp p (strictEigen (Sel N) (τ N) (loc N) s M (-δ)) = 0 :=
        (lenExp_eq_zero_iff (p := p) (N := N) _).mpr
          ((expExp_eq_zero_iff (p := p) (N := N) _).mp he0)
      -- Choose `ℓ ∉ s` preserving `ordExp(loc_ℓ (κ s)) = ordExp(κ s)` via 1-class Chebotarev.
      obtain ⟨ℓ, hℓ, hℓκ, -⟩ := hA.cheb_pair (κ s) (κ s) δ δ hδ hδ (hA.κ_eigen s) (hA.κ_eigen s) s
      set s' := insert ℓ s
      set d' := divExp p N (κ s')
      have hdiv_loc : divExp p N (loc N ℓ (κ s)) = d := by rw [divExp, hℓκ]; exact hd
      have hd'_le : d' ≤ d := by
        have h1 := divExp_le_singDiv (p := p) (N := N) (U N ℓ) (loc N ℓ (κ s'))
        have h2 := hA.singDiv_le s' ℓ (Finset.mem_insert_self ℓ s)
        rw [Finset.erase_insert hℓ, hdiv_loc] at h2
        have h3 : divExp p N (κ s') ≤ divExp p N (loc N ℓ (κ s')) :=
          divExp_le_of_map (loc N ℓ).toAddMonoidHom
            (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (κ s'))
        exact h3.trans (h1.trans h2)
      have hM_le_M' : M ≤ N - d' := by omega
      have hsign' : ((signInt ε s' : ℤ) : ZMod (p ^ N)) = -δ := by
        rw [signInt_insert hℓ, Int.cast_neg]
      have hstep_pos := hA.lenExp_strictEigen_le_add_insert hN1 s ℓ M hδ
      change lenExp p (strictEigen (Sel N) (τ N) (loc N) s M δ) ≤
        expExp p (strictEigen (Sel N) (τ N) (loc N) s M δ) +
          lenExp p (strictEigen (Sel N) (τ N) (loc N) s' M δ) at hstep_pos
      dsimp only
      -- `S(s', N - d', -δ) = 0` because `e = 0 < M` and truncation stability holds!
      have hexp_s'_neg : expExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') (-δ)) = 0 := by
        have h1 : expExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') (-δ)) ≤
            expExp p (strictEigen (Sel N) (τ N) (loc N) s (N - d') (-δ)) :=
          expExp_strictEigen_mono (strictEigen_le_of_subset (Finset.subset_insert ℓ s) _ _)
        have h2 := expExp_strictEigen_le_of_lt (Sel := Sel) (τ := τ) (loc := loc) hM_le_M' (-δ)
          (by omega : expExp p (strictEigen (Sel N) (τ N) (loc N) s M (-δ)) < M)
        omega
      by_cases hlt : d' < d
      · -- Subcase 2a: `d' < d`, invoke `ih d'` on `s'` directly!
        have hih := ih d' hlt s' rfl (by omega)
        dsimp only at hih
        rw [hsign', neg_neg] at hih
        have hmono : lenExp p (strictEigen (Sel N) (τ N) (loc N) s' M δ) ≤
            lenExp p (strictEigen (Sel N) (τ N) (loc N) s' (N - d') δ) :=
          lenExp_strictEigen_mono (strictEigen_le_of_le hM_le_M' δ)
        omega
      · -- Subcase 2b: `d' = d`. Check `f = expExp p (S(s', M, δ))`.
        have hd'_eq : d' = d := by omega
        by_cases hf : 0 < expExp p (strictEigen (Sel N) (τ N) (loc N) s' M δ)
        · -- Apply Case 1 (`master_case_pos`) to `s'` (which has sign `-δ` and opposite space `S(s', M, δ)`!)
          have hcase1 := hA.master_case_pos ih s' hd'_eq h2d (by rwa [hsign', neg_neg])
          dsimp only at hcase1
          rw [hsign', neg_neg] at hcase1
          have hexp_M : expExp p (strictEigen (Sel N) (τ N) (loc N) s' M (-δ)) = 0 := by
            have := hd'_eq ▸ hexp_s'_neg
            exact this
          change lenExp p (strictEigen (Sel N) (τ N) (loc N) s' M (-δ)) +
            lenExp p (strictEigen (Sel N) (τ N) (loc N) s' M δ) ≤
              expExp p (strictEigen (Sel N) (τ N) (loc N) s' M (-δ)) + 2 * d at hcase1
          omega
        · -- `S(s', M, δ) = 0`, so `loc_ℓ` is injective on `S(s, M, δ)`!
          have hf0 : expExp p (strictEigen (Sel N) (τ N) (loc N) s' M δ) = 0 := by omega
          have hlen_s'0 : lenExp p (strictEigen (Sel N) (τ N) (loc N) s' M δ) = 0 :=
            (lenExp_eq_zero_iff (p := p) (N := N) _).mpr
              ((expExp_eq_zero_iff (p := p) (N := N) _).mp hf0)
          omega

/-- **Exponent bound on the opposite eigenspace at `s = ∅`**:
for `d = divExp p N (κ ∅)` with `2 * d < N`, `expExp p (S(∅, N - d, -ε)) ≤ d`. -/
theorem expExp_selmer_neg_le
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    (h2d : 2 * divExp p N (κ ∅) < N) :
    expExp p (strictEigen (Sel N) (τ N) (loc N) ∅ (N - divExp p N (κ ∅))
      (-((ε : ℤ) : ZMod (p ^ N)))) ≤ divExp p N (κ ∅) := by
  set d := divExp p N (κ ∅)
  set M := N - d
  set δ : ZMod (p ^ N) := ((ε : ℤ) : ZMod (p ^ N))
  have hδ : δ * δ = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ N)) hA.ε_mul_ε
    simpa [δ] using this
  have hnegδ : (-δ) * (-δ) = 1 := by rw [neg_mul_neg, hδ]
  obtain ⟨⟨c, hc⟩, hce⟩ := exists_ordExp_eq_expExp (p := p) (strictEigen (Sel N) (τ N) (loc N) ∅ M (-δ))
  have hc_ord : ordExp p c = expExp p (strictEigen (Sel N) (τ N) (loc N) ∅ M (-δ)) := by
    have h1 := ordExp_map_eq_of_injective (p := p) (N := N)
      (f := (strictEigen (Sel N) (τ N) (loc N) ∅ M (-δ)).subtype.toAddMonoidHom)
      Subtype.val_injective (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (⟨c, hc⟩ : _))
    exact h1.trans hce
  have hκ_eig : τ N (κ ∅) = δ • κ ∅ := by simpa [δ] using hA.κ_eigen ∅
  obtain ⟨ℓ, hℓ, hℓκ, hℓc⟩ := hA.cheb_pair (κ ∅) c δ (-δ) hδ hnegδ hκ_eig hc.2.2.1 ∅
  have hdiv_loc : divExp p N (loc N ℓ (κ ∅)) = d := by rw [divExp, hℓκ]; rfl
  have hd'_le : divExp p N (κ (insert ℓ ∅)) ≤ d := by
    have h1 := divExp_le_singDiv (p := p) (N := N) (U N ℓ) (loc N ℓ (κ (insert ℓ ∅)))
    have h2 := hA.singDiv_le (insert ℓ ∅) ℓ (Finset.mem_insert_self ℓ ∅)
    rw [Finset.erase_insert hℓ, hdiv_loc] at h2
    have h3 := divExp_le_of_map (loc N ℓ).toAddMonoidHom
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (κ (insert ℓ ∅)))
    exact h3.trans (h1.trans h2)
  have hc_mem' : c ∈ strictEigen (Sel N) (τ N) (loc N) ∅ M
      ((-(signInt ε (∅ : Finset P)) : ℤ) : ZMod (p ^ N)) := by
    simpa [signInt, δ] using hc
  have hrec := hA.ordExp_loc_add_divExp_insert_le ∅ hℓ (by omega) (by omega) hc_mem'
  rw [hℓc, hc_ord, hdiv_loc] at hrec
  omega

/-- **Headline abstract depth-`n` Selmer-length bound**:
if `d = divExp p N (κ ∅)` satisfies `2 * d < N`, then at `M = N - d`:
`lenExp p (Sel M) ≤ M + 2 * d` (i.e. `Nat.card (Sel M) ∣ p ^ (M + 2 * d)`). -/
theorem lenExp_selmer_le
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    (h2d : 2 * divExp p N (κ ∅) < N) :
    lenExp p (Sel (N - divExp p N (κ ∅))) ≤ (N - divExp p N (κ ∅)) + 2 * divExp p N (κ ∅) := by
  set d := divExp p N (κ ∅)
  set M := N - d
  have hMN : M ≤ N := Nat.sub_le N d
  set δ : ZMod (p ^ N) := ((ε : ℤ) : ZMod (p ^ N))
  have hδ : δ * δ = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ N)) hA.ε_mul_ε
    simpa [δ] using this
  -- Identify `Sel M` with `SelN_M = { c ∈ Sel N | p ^ M • c = 0 }`.
  let SelN_M : Submodule (ZMod (p ^ N)) (H N) :=
    { carrier := { c | c ∈ Sel N ∧ p ^ M • c = 0 }
      add_mem' := fun ha hb ↦ ⟨(Sel N).add_mem ha.1 hb.1, by rw [nsmul_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨(Sel N).zero_mem, nsmul_zero _⟩
      smul_mem' := fun r _ ha ↦ ⟨(Sel N).smul_mem r ha.1, by rw [← smul_comm, ha.2, smul_zero]⟩ }
  have : Finite SelN_M :=
    Finite.of_injective (fun x : SelN_M ↦ (⟨x.1, x.2.1⟩ : Sel N))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z : Sel N ↦ z.1) h))
  have hSel_equiv : Sel M ≃ SelN_M :=
    Equiv.ofBijective
      (fun x : Sel M ↦ ⟨inclH hMN x.1, (hA.inclH_mem_Sel hMN x.1).mp x.2, by
        rw [← map_nsmul, pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M) x.1, map_zero]⟩)
      ⟨fun a b hab ↦ Subtype.ext (hA.inclH_injective hMN (congrArg Subtype.val hab)),
       fun ⟨y, hySel, hyM⟩ ↦ by
         obtain ⟨x, hx⟩ := hA.inclH_surj_Sel hMN y hySel hyM
         exact ⟨⟨x, (hA.inclH_mem_Sel hMN x).mpr (hx.symm ▸ hySel)⟩, Subtype.ext hx⟩⟩
  -- Restrict `τ N` to `SelN_M` and split into `±δ` eigenspaces.
  let τS : SelN_M →ₗ[ZMod (p ^ N)] SelN_M :=
    { toFun := fun x ↦ ⟨τ N x.1, hA.sel_τ N x.1 x.2.1, by rw [← map_nsmul, x.2.2, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hτS : ∀ x : SelN_M, τS (τS x) = x := fun x ↦ Subtype.ext (hA.involutive N x.1)
  have hsplit := lenExp_eq_add_eigen (p := p) (N := N) hA.hp2 hτS hδ
  have heig_equiv : ∀ γ : ZMod (p ^ N),
      eigenSubmodule τS γ ≃ strictEigen (Sel N) (τ N) (loc N) ∅ M γ := fun γ ↦
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2,
        congrArg Subtype.val (mem_eigenSubmodule.mp x.2), fun _ hq ↦ absurd hq (Finset.notMem_empty _)⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1⟩, mem_eigenSubmodule.mpr (Subtype.ext y.2.2.2.1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hbound := hA.lenExp_strictSelmer_le_of_divExp d ∅ rfl h2d
  dsimp only at hbound
  have hsign0 : ((signInt ε (∅ : Finset P) : ℤ) : ZMod (p ^ N)) = δ := by simp [signInt, δ]
  rw [hsign0] at hbound
  change lenExp p (strictEigen (Sel N) (τ N) (loc N) ∅ M δ) +
    lenExp p (strictEigen (Sel N) (τ N) (loc N) ∅ M (-δ)) ≤
      expExp p (strictEigen (Sel N) (τ N) (loc N) ∅ M δ) + 2 * d at hbound
  have hexp_le_M : expExp p (strictEigen (Sel N) (τ N) (loc N) ∅ M δ) ≤ M :=
    expExp_le_iff.mpr fun x ↦ by
      have hx_ord := (pow_nsmul_eq_zero_iff_ordExp_le
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) x.1) M).mp x.2.2.1
      have h1 := ordExp_map_eq_of_injective (p := p) (N := N)
        (f := (strictEigen (Sel N) (τ N) (loc N) ∅ M δ).subtype.toAddMonoidHom)
        Subtype.val_injective (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) x)
      exact h1.symm.trans_le hx_ord
  rw [lenExp_congr hSel_equiv, hsplit, lenExp_congr (heig_equiv δ), lenExp_congr (heig_equiv (-δ))]
  omega

end KolyvaginDeepArgument

end TauTrack.KolyvaginDeep
