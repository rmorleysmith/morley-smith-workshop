/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Sylow
public import TauCeti.RingTheory.Length

/-!
# Order exponents, module lengths, and local duality over `ℤ/p^N`

Provides the pure finite-`ℤ/p^N`-module algebra underlying Kolyvagin's depth-`n` induction:

* `ordExp p x` and `divExp p N x`: for `x` killed by `p^N` (`p` prime),
  `addOrderOf x = p ^ (ordExp p x)` and `divExp p N x = N - ordExp p x`.
* `singOrd p U v` and `singDiv p N U v`: order and divisibility of `v` in the quotient `V ⧸ U`.
* `lenExp p A` and `expExp p A`: for a finite `ZMod (p^N)`-module `A`, `Nat.card A = p ^ (lenExp p A)`
  and `expExp p A = max_{x : A} ordExp p x`, with additivity in exact sequences, cyclic bound
  `lenExp p A ≤ expExp p A` for `A ↪ ZMod (p^N)`, eigen-splitting
  `lenExp p A = lenExp p A⁺ + lenExp p A⁻` for odd `p`, and truncation stability
  `expExp (A[p^M]) < M → expExp A ≤ expExp (A[p^M])`.
* `LagrangianInvolutionDeep` and **`ordExp_le_singDiv_of_pairing_eq_zero`** (the local duality law
  over `ℤ/p^N`): for a `τ`-invariant self-orthogonal submodule `U ⊆ V` whose `±`-eigenspaces are
  free cyclic `ZMod (p^N)`-modules, `u ∈ U^δ ∧ v ∈ V^δ ∧ B u v = 0 → ordExp p u ≤ singDiv p N U v`.

Bookkeeping structure inspired by the cyclotomic depth-`n` Kolyvagin module-length architecture in
`lsernau/grh-lean` (Apache 2.0, after Alpöge/Rubin), adapted directly to `ZMod (p^N)`-modules for
elliptic-curve Heegner cohomology.
-/

@[expose] public section

namespace TauTrack.KolyvaginDeep

section ZModPowUnits

/-- `2` is a unit in `ZMod (p ^ N)` whenever `p` is an odd prime. -/
theorem isUnit_two_zmod_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (N : ℕ) :
    IsUnit (2 : ZMod (p ^ N)) := by
  have hcop : Nat.Coprime 2 (p ^ N) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm).pow_right N
  exact (ZMod.isUnit_iff_coprime 2 (p ^ N)).mpr hcop

/-- In `ZMod (p ^ N)`, an element `c` with `addOrderOf c = p ^ r` (`r ≤ N`) satisfies
`∃ u : ZMod (p ^ N), u * c = ((p ^ (N - r) : ℕ) : ZMod (p ^ N))`. -/
theorem exists_mul_eq_pow_sub_of_addOrderOf {p N r : ℕ} [hp : Fact p.Prime] (hr : r ≤ N)
    {c : ZMod (p ^ N)} (hc : addOrderOf c = p ^ r) :
    ∃ u : ZMod (p ^ N), u * c = ((p ^ (N - r) : ℕ) : ZMod (p ^ N)) := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  have hc_cast : (c.val : ZMod (p ^ N)) = c := ZMod.natCast_zmod_val c
  have hord : addOrderOf c = p ^ N / Nat.gcd (p ^ N) c.val := by
    have h := ZMod.addOrderOf_coe c.val (n := p ^ N) (pow_ne_zero N hp.out.ne_zero)
    rwa [hc_cast] at h
  have hgcd_dvd : Nat.gcd (p ^ N) c.val ∣ p ^ N := Nat.gcd_dvd_left _ _
  have hgcd_eq : Nat.gcd (p ^ N) c.val = p ^ (N - r) := by
    have hmul := Nat.div_mul_cancel hgcd_dvd
    rw [← hord, hc] at hmul
    have hpow : p ^ r * p ^ (N - r) = p ^ N := by rw [← pow_add, Nat.add_sub_of_le hr]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos r) (hmul.trans hpow.symm)
  have hbez := Nat.gcd_eq_gcd_ab (p ^ N) c.val
  rw [hgcd_eq] at hbez
  refine ⟨(Nat.gcdB (p ^ N) c.val : ZMod (p ^ N)), ?_⟩
  have hcast := congrArg (Int.cast : ℤ → ZMod (p ^ N)) hbez
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
    zero_add, hc_cast] at hcast
  rw [mul_comm, ← hcast]

end ZModPowUnits

section OrderAndDiv

/-- For an element `x`, its `p`-order exponent `(addOrderOf x).factorization p`. -/
noncomputable def ordExp (p : ℕ) {M : Type*} [AddMonoid M] (x : M) : ℕ :=
  (addOrderOf x).factorization p

/-- The divisibility index `N - ordExp p x` of an element `x` at modulus `p ^ N`. -/
noncomputable def divExp (p N : ℕ) {M : Type*} [AddMonoid M] (x : M) : ℕ :=
  N - ordExp p x

theorem pow_nsmul_eq_zero_of_zmodModule {p N : ℕ} [hp : Fact p.Prime] {A : Type*}
    [AddCommGroup A] [Module (ZMod (p ^ N)) A] (x : A) : p ^ N • x = 0 := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  have h : ((p ^ N : ℕ) : ZMod (p ^ N)) • x = 0 := by rw [ZMod.natCast_self, zero_smul]
  rwa [Nat.cast_smul_eq_nsmul] at h

theorem addOrderOf_eq_pow_ordExp {p N : ℕ} [hp : Fact p.Prime] {A : Type*} [AddMonoid A]
    {x : A} (hx : p ^ N • x = 0) : addOrderOf x = p ^ ordExp p x := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (addOrderOf_dvd_of_nsmul_eq_zero hx)
  rw [ordExp, hk, hp.out.factorization_pow, Finsupp.single_eq_same]

theorem ordExp_le_of_pow_nsmul {p N : ℕ} [hp : Fact p.Prime] {A : Type*} [AddMonoid A]
    {x : A} (hx : p ^ N • x = 0) : ordExp p x ≤ N := by
  have hd := addOrderOf_dvd_of_nsmul_eq_zero hx
  rw [addOrderOf_eq_pow_ordExp hx] at hd
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hd

theorem ordExp_le_zmod {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] (x : A) : ordExp p x ≤ N :=
  ordExp_le_of_pow_nsmul (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) x)

theorem pow_nsmul_eq_zero_iff_ordExp_le {p N : ℕ} [hp : Fact p.Prime] {A : Type*} [AddMonoid A]
    {x : A} (hx : p ^ N • x = 0) (r : ℕ) : p ^ r • x = 0 ↔ ordExp p x ≤ r := by
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_eq_pow_ordExp hx,
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]

theorem pow_ordExp_nsmul_eq_zero {p N : ℕ} [Fact p.Prime] {A : Type*} [AddMonoid A]
    {x : A} (hx : p ^ N • x = 0) : p ^ ordExp p x • x = 0 :=
  (pow_nsmul_eq_zero_iff_ordExp_le hx _).mpr le_rfl

theorem ordExp_eq_zero_iff {p N : ℕ} [Fact p.Prime] {A : Type*} [AddMonoid A]
    {x : A} (hx : p ^ N • x = 0) : ordExp p x = 0 ↔ x = 0 := by
  rw [← Nat.le_zero, ← pow_nsmul_eq_zero_iff_ordExp_le hx, pow_zero, one_nsmul]

theorem pow_pred_ordExp_nsmul_ne_zero {p N : ℕ} [Fact p.Prime] {A : Type*} [AddMonoid A]
    {x : A} (hx : p ^ N • x = 0) (hpos : 0 < ordExp p x) : p ^ (ordExp p x - 1) • x ≠ 0 := by
  intro h
  have hle := (pow_nsmul_eq_zero_iff_ordExp_le hx _).mp h
  omega

theorem ordExp_nsmul_pow {p N : ℕ} [Fact p.Prime] {A : Type*} [AddMonoid A]
    {x : A} (hx : p ^ N • x = 0) (k : ℕ) : ordExp p (p ^ k • x) = ordExp p x - k := by
  have hkx : p ^ N • (p ^ k • x) = 0 := by
    rw [← mul_nsmul, mul_comm, mul_nsmul, hx, smul_zero]
  apply le_antisymm
  · rw [← pow_nsmul_eq_zero_iff_ordExp_le hkx, ← mul_nsmul, ← pow_add]
    exact (pow_nsmul_eq_zero_iff_ordExp_le hx _).mpr (by omega)
  · by_contra hlt
    push Not at hlt
    have h0 : p ^ (k + ordExp p (p ^ k • x)) • x = 0 := by
      rw [pow_add, mul_nsmul]
      exact pow_ordExp_nsmul_eq_zero hkx
    have hle := (pow_nsmul_eq_zero_iff_ordExp_le hx _).mp h0
    omega

theorem ordExp_map_le {p N : ℕ} [Fact p.Prime] {A B : Type*} [AddMonoid A] [AddMonoid B]
    (f : A →+ B) {x : A} (hx : p ^ N • x = 0) : ordExp p (f x) ≤ ordExp p x := by
  have hfx : p ^ N • f x = 0 := by rw [← map_nsmul, hx, map_zero]
  rw [← pow_nsmul_eq_zero_iff_ordExp_le hfx, ← map_nsmul, pow_ordExp_nsmul_eq_zero hx, map_zero]

theorem ordExp_map_eq_of_injective {p N : ℕ} [Fact p.Prime] {A B : Type*} [AddMonoid A]
    [AddMonoid B] {f : A →+ B} (hf : Function.Injective f) {x : A} (hx : p ^ N • x = 0) :
    ordExp p (f x) = ordExp p x := by
  have hfx : p ^ N • f x = 0 := by rw [← map_nsmul, hx, map_zero]
  apply le_antisymm (ordExp_map_le f hx)
  rw [← pow_nsmul_eq_zero_iff_ordExp_le hx]
  apply hf
  rw [map_nsmul, map_zero]
  exact pow_ordExp_nsmul_eq_zero hfx

theorem ordExp_neg {p : ℕ} {A : Type*} [AddGroup A] (x : A) : ordExp p (-x) = ordExp p x := by
  rw [ordExp, addOrderOf_neg]; rfl

theorem ordExp_smul_eq_of_isUnit {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] {u : ZMod (p ^ N)} (hu : IsUnit u) (x : A) :
    ordExp p (u • x) = ordExp p x := by
  obtain ⟨u, rfl⟩ := hu
  have hx := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) x
  have hux := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) ((u : ZMod (p ^ N)) • x)
  apply le_antisymm
  · rw [← pow_nsmul_eq_zero_iff_ordExp_le hux, ← smul_comm, pow_ordExp_nsmul_eq_zero hx, smul_zero]
  · rw [← pow_nsmul_eq_zero_iff_ordExp_le hx]
    have h := congrArg (fun z : A ↦ (u⁻¹ : (ZMod (p ^ N))ˣ) • z) (pow_ordExp_nsmul_eq_zero hux)
    change (u⁻¹ : (ZMod (p ^ N))ˣ) • (p ^ ordExp p ((u : ZMod (p ^ N)) • x) • ((u : ZMod (p ^ N)) • x)) = _ at h
    rw [smul_zero, smul_comm] at h
    have hinv : (u⁻¹ : (ZMod (p ^ N))ˣ) • ((u : ZMod (p ^ N)) • x) = x := by
      rw [Units.smul_def, smul_smul, Units.inv_mul, one_smul]
    rwa [hinv] at h

theorem ordExp_add_divExp {p N : ℕ} [Fact p.Prime] {A : Type*} [AddMonoid A]
    {x : A} (hx : p ^ N • x = 0) : ordExp p x + divExp p N x = N :=
  Nat.add_sub_of_le (ordExp_le_of_pow_nsmul hx)

theorem divExp_le (p N : ℕ) {A : Type*} [AddMonoid A] (x : A) : divExp p N x ≤ N :=
  Nat.sub_le _ _

theorem divExp_le_of_map {p N : ℕ} [Fact p.Prime] {A B : Type*} [AddMonoid A] [AddMonoid B]
    (f : A →+ B) {x : A} (hx : p ^ N • x = 0) : divExp p N x ≤ divExp p N (f x) :=
  Nat.sub_le_sub_left (ordExp_map_le f hx) N

/-- Order exponent of `v` in the quotient `A ⧸ U`. -/
noncomputable def singOrd (p : ℕ) {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (U : Submodule R M) (v : M) : ℕ :=
  ordExp p (U.mkQ v)

/-- Singular divisibility `N - singOrd p U v` of `v` modulo `U`. -/
noncomputable def singDiv (p N : ℕ) {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (U : Submodule R M) (v : M) : ℕ :=
  divExp p N (U.mkQ v)

theorem pow_nsmul_mem_iff_singOrd_le {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] (U : Submodule (ZMod (p ^ N)) A) (v : A) (r : ℕ) :
    p ^ r • v ∈ U ↔ singOrd p U v ≤ r := by
  have hv := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (U.mkQ v)
  rw [singOrd, ← pow_nsmul_eq_zero_iff_ordExp_le hv, ← map_nsmul,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem divExp_le_singDiv {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] (U : Submodule (ZMod (p ^ N)) A) (v : A) :
    divExp p N v ≤ singDiv p N U v :=
  divExp_le_of_map U.mkQ.toAddMonoidHom (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) v)

theorem singDiv_le_iff_forall {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] (U : Submodule (ZMod (p ^ N)) A) (v : A) {d : ℕ} :
    singDiv p N U v ≤ d ↔ ∀ r < N - d, p ^ r • v ∉ U := by
  have hsd : singDiv p N U v = N - singOrd p U v := rfl
  rw [hsd]
  have hle : singOrd p U v ≤ N := ordExp_le_zmod (p := p) (N := N) (U.mkQ v)
  constructor
  · intro h r hr hmem
    have hso := (pow_nsmul_mem_iff_singOrd_le (p := p) (N := N) U v r).mp hmem
    omega
  · intro h
    by_contra hgt
    push Not at hgt
    have hr : singOrd p U v < N - d := by omega
    exact h (singOrd p U v) hr
      ((pow_nsmul_mem_iff_singOrd_le (p := p) (N := N) U v _).mpr le_rfl)

end OrderAndDiv

section LengthAndExponent

/-- For a finite `p`-group `A`, its `p`-length exponent (`Nat.card A = p ^ lenExp p A`). -/
noncomputable def lenExp (p : ℕ) (A : Type*) : ℕ :=
  (Nat.card A).factorization p

theorem natCard_eq_pow_lenExp {p N : ℕ} [hp : Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Finite A] (hN : ∀ x : A, p ^ N • x = 0) : Nat.card A = p ^ lenExp p A := by
  have hpos : 0 < Nat.card A := Nat.card_pos
  have hfac : ∀ q : ℕ, q.Prime → q ∣ Nat.card A → q = p := by
    intro q hq hdvd
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' q hdvd
    have hd : q ∣ p ^ N := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hN x)
    exact (Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow hd)
  have hcompl : ordCompl[p] (Nat.card A) = 1 := by
    by_contra hne
    have hq_prime := Nat.minFac_prime hne
    have hq_dvd_c : (ordCompl[p] (Nat.card A)).minFac ∣ ordCompl[p] (Nat.card A) :=
      Nat.minFac_dvd _
    have hq_eq : (ordCompl[p] (Nat.card A)).minFac = p :=
      hfac _ hq_prime (hq_dvd_c.trans (Nat.ordCompl_dvd (Nat.card A) p))
    rw [hq_eq] at hq_dvd_c
    exact Nat.not_dvd_ordCompl hp.out hpos.ne' hq_dvd_c
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (Nat.card A) p
  rw [hcompl, mul_one] at hmul
  exact hmul.symm

theorem natCard_eq_pow_lenExp_zmod {p N : ℕ} [Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] : Nat.card A = p ^ lenExp p A :=
  natCard_eq_pow_lenExp (p := p) (N := N) A (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N))

theorem lenExp_eq_zero_iff {p N : ℕ} [hp : Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] : lenExp p A = 0 ↔ Subsingleton A := by
  constructor
  · intro h
    have h1 : Nat.card A = 1 := by
      rw [natCard_eq_pow_lenExp_zmod (p := p) (N := N) A, h, pow_zero]
    exact (Nat.card_eq_one_iff_unique.mp h1).1
  · intro hsub
    have h1 : p ^ lenExp p A = 1 := by
      rw [← natCard_eq_pow_lenExp_zmod (p := p) (N := N) A, Nat.card_unique]
    exact (Nat.pow_eq_one.mp h1).resolve_left hp.out.ne_one

theorem lenExp_congr {p : ℕ} {A B : Type*} (e : A ≃ B) : lenExp p A = lenExp p B := by
  simp only [lenExp, Nat.card_congr e]

theorem lenExp_le_of_injective {p N : ℕ} [hp : Fact p.Prime] {A B : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] [AddCommGroup B] [Module (ZMod (p ^ N)) B] [Finite B]
    {f : A → B} (hf : Function.Injective f) : lenExp p A ≤ lenExp p B := by
  have hle : Nat.card A ≤ Nat.card B := Nat.card_le_card_of_injective f hf
  rw [natCard_eq_pow_lenExp_zmod (p := p) (N := N) A,
    natCard_eq_pow_lenExp_zmod (p := p) (N := N) B] at hle
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle

theorem lenExp_prod {p N : ℕ} [hp : Fact p.Prime] (A B : Type*) [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] [AddCommGroup B] [Module (ZMod (p ^ N)) B] [Finite B] :
    lenExp p (A × B) = lenExp p A + lenExp p B := by
  have h : p ^ lenExp p (A × B) = p ^ (lenExp p A + lenExp p B) := by
    rw [pow_add, ← natCard_eq_pow_lenExp_zmod (p := p) (N := N) A,
      ← natCard_eq_pow_lenExp_zmod (p := p) (N := N) B,
      ← natCard_eq_pow_lenExp_zmod (p := p) (N := N) (A × B), Nat.card_prod]
  exact Nat.pow_right_injective hp.out.two_le h

theorem lenExp_eq_add_ker_range {p N : ℕ} [hp : Fact p.Prime] {A B : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] [AddCommGroup B] [Module (ZMod (p ^ N)) B]
    (f : A →ₗ[ZMod (p ^ N)] B) :
    lenExp p A = lenExp p (LinearMap.ker f) + lenExp p (LinearMap.range f) := by
  have : Finite (LinearMap.range f) :=
    Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hcard : Nat.card A = Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.toAddMonoidHom.ker
    rw [mul_comm, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f.toAddMonoidHom).toEquiv] at h1
    exact h1
  have hpow : p ^ lenExp p A = p ^ (lenExp p (LinearMap.ker f) + lenExp p (LinearMap.range f)) := by
    rw [pow_add, ← natCard_eq_pow_lenExp_zmod (p := p) (N := N) A,
      ← natCard_eq_pow_lenExp_zmod (p := p) (N := N) (LinearMap.ker f),
      ← natCard_eq_pow_lenExp_zmod (p := p) (N := N) (LinearMap.range f), hcard]
  exact Nat.pow_right_injective hp.out.two_le hpow

/-- The maximal `p`-order exponent `max_{x : A} ordExp p x` of a finite additive monoid `A`. -/
noncomputable def expExp (p : ℕ) (A : Type*) [AddMonoid A] [Finite A] : ℕ :=
  letI : Fintype A := Fintype.ofFinite A
  Finset.univ.sup (fun x : A ↦ ordExp p x)

theorem ordExp_le_expExp {p : ℕ} {A : Type*} [AddMonoid A] [Finite A] (x : A) :
    ordExp p x ≤ expExp p A := by
  let _ : Fintype A := Fintype.ofFinite A
  exact Finset.le_sup (f := fun x : A ↦ ordExp p x) (Finset.mem_univ x)

theorem expExp_le_iff {p : ℕ} {A : Type*} [AddMonoid A] [Finite A] {k : ℕ} :
    expExp p A ≤ k ↔ ∀ x : A, ordExp p x ≤ k := by
  let _ : Fintype A := Fintype.ofFinite A
  simp only [expExp, Finset.sup_le_iff, Finset.mem_univ, true_implies]

theorem expExp_le_zmod {p N : ℕ} [Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] : expExp p A ≤ N :=
  expExp_le_iff.mpr fun x ↦ ordExp_le_zmod (p := p) (N := N) x

theorem exists_ordExp_eq_expExp {p : ℕ} (A : Type*) [AddMonoid A] [Finite A] :
    ∃ x : A, ordExp p x = expExp p A := by
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun x : A ↦ ordExp p x)
  exact ⟨x, hx.symm⟩

theorem expExp_eq_zero_iff {p N : ℕ} [Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] : expExp p A = 0 ↔ Subsingleton A := by
  rw [← Nat.le_zero, expExp_le_iff]
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_⟩
    have ha := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) a)).mp
      (Nat.le_zero.mp (h a))
    have hb := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) b)).mp
      (Nat.le_zero.mp (h b))
    rw [ha, hb]
  · intro h x
    rw [Subsingleton.elim x 0,
      (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (0 : A))).mpr rfl]

theorem expExp_le_of_injective {p N : ℕ} [Fact p.Prime] {A B : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] [AddCommGroup B] [Module (ZMod (p ^ N)) B] [Finite B]
    {f : A →+ B} (hf : Function.Injective f) : expExp p A ≤ expExp p B :=
  expExp_le_iff.mpr fun x ↦ by
    rw [← ordExp_map_eq_of_injective hf (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) x)]
    exact ordExp_le_expExp (f x)

theorem expExp_le_of_map_surjective {p N : ℕ} [Fact p.Prime] {A B : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] [AddCommGroup B] [Module (ZMod (p ^ N)) B] [Finite B]
    {f : A →+ B} (hf : Function.Surjective f) : expExp p B ≤ expExp p A :=
  expExp_le_iff.mpr fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    exact (ordExp_map_le f (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) x)).trans
      (ordExp_le_expExp x)

/-- Any subgroup of `ZMod (p ^ N)` has `p`-length at most its exponent. -/
theorem lenExp_le_expExp_of_injective_zmod {p N : ℕ} [hp : Fact p.Prime] {A : Type*}
    [AddCommGroup A] [Module (ZMod (p ^ N)) A] [Finite A]
    {f : A →+ ZMod (p ^ N)} (hf : Function.Injective f) :
    lenExp p A ≤ expExp p A := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  set e := expExp p A
  have heN : e ≤ N := expExp_le_zmod (p := p) (N := N) A
  let g : A → Fin (p ^ e) := fun x ↦
    ⟨(f x).val / p ^ (N - e), by
      have hlt : (f x).val < p ^ N := (f x).val_lt
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos (N - e))]
      rwa [← pow_add, Nat.add_sub_of_le heN]⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply hf
    have hdiv_eq : (f x).val / p ^ (N - e) = (f y).val / p ^ (N - e) := congrArg Fin.val hxy
    have hdvd : ∀ z : A, p ^ (N - e) ∣ (f z).val := by
      intro z
      have hz0 : p ^ e • f z = 0 := by
        rw [← map_nsmul]
        have : p ^ e • z = 0 :=
          (pow_nsmul_eq_zero_iff_ordExp_le
            (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) z) e).mpr (ordExp_le_expExp z)
        rw [this, map_zero]
      have hz_nat : ((p ^ e * (f z).val : ℕ) : ZMod (p ^ N)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hz0]
      have hd : p ^ N ∣ p ^ e * (f z).val := (ZMod.natCast_eq_zero_iff _ _).mp hz_nat
      have hmulN : p ^ e * p ^ (N - e) = p ^ N := by rw [← pow_add, Nat.add_sub_of_le heN]
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos e)).mp (dvd_trans (dvd_of_eq hmulN) hd)
    have hval : (f x).val = (f y).val := by
      rw [← Nat.mul_div_cancel' (hdvd x), ← Nat.mul_div_cancel' (hdvd y), hdiv_eq]
    exact ZMod.val_injective (p ^ N) hval
  have hcard : Nat.card A ≤ p ^ e := by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective g hg_inj
  rw [natCard_eq_pow_lenExp_zmod (p := p) (N := N) A] at hcard
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hcard

/-- **Truncation stability**: if `A` is a finite `ZMod (p ^ N)`-module and
`expExp p (nsmulAddMonoidHom (α := A) (p ^ M)).ker < M`, then every element of `A` already has
`ordExp p x ≤ expExp p (nsmulAddMonoidHom (α := A) (p ^ M)).ker`. -/
theorem expExp_le_of_ker_nsmul_lt {p N M : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A]
    (hlt : expExp p (nsmulAddMonoidHom (α := A) (p ^ M)).ker < M) :
    expExp p A ≤ expExp p (nsmulAddMonoidHom (α := A) (p ^ M)).ker := by
  set K := (nsmulAddMonoidHom (α := A) (p ^ M)).ker
  set e := expExp p K
  refine expExp_le_iff.mpr fun x ↦ ?_
  by_contra hgt
  push Not at hgt
  have hx := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) x
  set y : A := p ^ (ordExp p x - (e + 1)) • x
  have hy_ord : ordExp p y = e + 1 := by
    rw [ordExp_nsmul_pow hx]
    omega
  have hy_N : p ^ N • y = 0 := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) y
  have hy_mem : y ∈ K := by
    change p ^ M • y = 0
    rw [pow_nsmul_eq_zero_iff_ordExp_le hy_N, hy_ord]
    omega
  have hle : ordExp p (⟨y, hy_mem⟩ : K) ≤ e := ordExp_le_expExp (⟨y, hy_mem⟩ : K)
  have heq : ordExp p (⟨y, hy_mem⟩ : K) = ordExp p y :=
    (ordExp_map_eq_of_injective (p := p) (N := N) (f := K.subtype) Subtype.val_injective
      (Subtype.ext hy_N)).symm
  omega

end LengthAndExponent

section InvolutionSplitting

/-- The `δ`-eigenspace `{x ∈ A | τ x = δ • x}` of a `ZMod (p ^ N)`-linear involution `τ`. -/
def eigenSubmodule {p N : ℕ} {A : Type*} [AddCommGroup A] [Module (ZMod (p ^ N)) A]
    (τ : A →ₗ[ZMod (p ^ N)] A) (δ : ZMod (p ^ N)) : Submodule (ZMod (p ^ N)) A :=
  LinearMap.ker (τ - δ • LinearMap.id)

@[simp]
theorem mem_eigenSubmodule {p N : ℕ} {A : Type*} [AddCommGroup A] [Module (ZMod (p ^ N)) A]
    {τ : A →ₗ[ZMod (p ^ N)] A} {δ : ZMod (p ^ N)} {x : A} :
    x ∈ eigenSubmodule τ δ ↔ τ x = δ • x := by
  simp only [eigenSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- Eigen-projection `x ↦ 2⁻¹ • (x + δ • τ x)` onto the `δ`-eigenspace for odd `p`. -/
noncomputable def eigenProjDeep {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] (hp2 : p ≠ 2) (τ : A →ₗ[ZMod (p ^ N)] A) (δ : ZMod (p ^ N)) :
    A →ₗ[ZMod (p ^ N)] A :=
  (isUnit_two_zmod_pow (p := p) hp2 N).unit⁻¹.val • (LinearMap.id + δ • τ)

theorem eigenProjDeep_mem {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] (hp2 : p ≠ 2) {τ : A →ₗ[ZMod (p ^ N)] A} (hτ : ∀ x, τ (τ x) = x)
    {δ : ZMod (p ^ N)} (hδ : δ * δ = 1) (x : A) :
    eigenProjDeep (p := p) (N := N) hp2 τ δ x ∈ eigenSubmodule τ δ := by
  rw [mem_eigenSubmodule]
  simp only [eigenProjDeep, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_smul, map_add, hτ]
  rw [smul_comm]
  congr 1
  rw [smul_add, smul_smul, hδ, one_smul, add_comm]

theorem eigenProjDeep_add_neg {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] (hp2 : p ≠ 2) (τ : A →ₗ[ZMod (p ^ N)] A) (δ : ZMod (p ^ N)) (x : A) :
    eigenProjDeep (p := p) (N := N) hp2 τ δ x + eigenProjDeep (p := p) (N := N) hp2 τ (-δ) x = x := by
  set u := (isUnit_two_zmod_pow (p := p) hp2 N).unit
  simp only [eigenProjDeep, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    neg_smul, LinearMap.neg_apply]
  rw [← smul_add]
  have hsum : x + δ • τ x + (x + -(δ • τ x)) = (2 : ZMod (p ^ N)) • x := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]
  have hu : u⁻¹.val * (2 : ZMod (p ^ N)) = 1 := Units.inv_mul u
  rw [hu, one_smul]

/-- Direct-sum decomposition `A ≃+ A^δ × A^{-δ}` for an involution on a `ZMod (p^N)`-module
(`p` odd). -/
noncomputable def eigenEquivProd {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] (hp2 : p ≠ 2) {τ : A →ₗ[ZMod (p ^ N)] A} (hτ : ∀ x, τ (τ x) = x)
    {δ : ZMod (p ^ N)} (hδ : δ * δ = 1) :
    A ≃+ eigenSubmodule τ δ × eigenSubmodule τ (-δ) where
  toFun x :=
    (⟨eigenProjDeep (p := p) (N := N) hp2 τ δ x, eigenProjDeep_mem hp2 hτ hδ x⟩,
     ⟨eigenProjDeep (p := p) (N := N) hp2 τ (-δ) x,
       eigenProjDeep_mem hp2 hτ (by rw [neg_mul_neg, hδ]) x⟩)
  invFun ab := ab.1.1 + ab.2.1
  left_inv x := eigenProjDeep_add_neg (p := p) (N := N) hp2 τ δ x
  right_inv ab := by
    set u := (isUnit_two_zmod_pow (p := p) hp2 N).unit
    have hu : u⁻¹.val * (2 : ZMod (p ^ N)) = 1 := Units.inv_mul u
    have h1 := mem_eigenSubmodule.mp ab.1.2
    have h2 := mem_eigenSubmodule.mp ab.2.2
    have hδs : ∀ z : A, δ • (δ • z) = z := fun z ↦ by rw [smul_smul, hδ, one_smul]
    ext
    · simp only [eigenProjDeep, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        map_add, h1, h2, neg_smul, smul_add, smul_neg, hδs]
      rw [← smul_add, add_neg_cancel, add_zero, ← two_smul (ZMod (p ^ N)), smul_smul, hu, one_smul]
    · simp only [eigenProjDeep, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        neg_smul, LinearMap.neg_apply, map_add, h1, h2, smul_add, smul_neg, hδs]
      rw [add_neg_cancel, zero_add, neg_neg, ← smul_add, ← two_smul (ZMod (p ^ N)), smul_smul, hu,
        one_smul]
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> rfl

/-- **Length additivity for involution eigenspaces** (`p` odd):
`lenExp p A = lenExp p A^δ + lenExp p A^{-δ}`. -/
theorem lenExp_eq_add_eigen {p N : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] (hp2 : p ≠ 2) {τ : A →ₗ[ZMod (p ^ N)] A}
    (hτ : ∀ x, τ (τ x) = x) {δ : ZMod (p ^ N)} (hδ : δ * δ = 1) :
    lenExp p A = lenExp p (eigenSubmodule τ δ) + lenExp p (eigenSubmodule τ (-δ)) := by
  rw [lenExp_congr (eigenEquivProd (p := p) (N := N) hp2 hτ hδ).toEquiv,
    lenExp_prod (p := p) (N := N)]

end InvolutionSplitting

section LocalDualityDeep

/-- **Depth-`N` local structure at a Kolyvagin prime**: a `ZMod (p^N)`-module `V` with
an involution `τ`, a `τ`-invariant bilinear pairing `B : V × V → ZMod (p^N)`, and a `τ`-stable
self-orthogonal submodule `U` whose `±`-eigenspaces are free cyclic `ZMod (p^N)`-modules. -/
structure LagrangianInvolutionDeep (p N : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod (p ^ N)) V] (B : V →ₗ[ZMod (p ^ N)] V →ₗ[ZMod (p ^ N)] ZMod (p ^ N))
    (τ : V →ₗ[ZMod (p ^ N)] V) (U : Submodule (ZMod (p ^ N)) V) : Prop where
  hp2 : p ≠ 2
  involutive : ∀ v, τ (τ v) = v
  isometry : ∀ a b, B (τ a) (τ b) = B a b
  preserves : ∀ u ∈ U, τ u ∈ U
  orth_le : ∀ z, (∀ u ∈ U, B u z = 0) → z ∈ U
  cyclic_eigen : ∀ δ : ZMod (p ^ N), δ * δ = 1 →
    ∃ u₀ ∈ U, τ u₀ = δ • u₀ ∧ ordExp p u₀ = N ∧
      (∀ u ∈ U, τ u = δ • u → ∃ c : ZMod (p ^ N), u = c • u₀)

/-- **Local Duality Law over `ℤ/p^N`**:
if `u ∈ U^δ` and `v ∈ V^δ` (same `τ`-sign `δ`) satisfy `B u v = 0`, then
`ordExp p u ≤ singDiv p N U v` (equivalently `p ^ (N - ordExp p u) • v ∈ U`). -/
theorem LagrangianInvolutionDeep.ordExp_le_singDiv_of_pairing_eq_zero {p N : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod (p ^ N)) V]
    {B : V →ₗ[ZMod (p ^ N)] V →ₗ[ZMod (p ^ N)] ZMod (p ^ N)}
    {τ : V →ₗ[ZMod (p ^ N)] V} {U : Submodule (ZMod (p ^ N)) V}
    (L : LagrangianInvolutionDeep p N B τ U)
    {δ : ZMod (p ^ N)} (hδ : δ * δ = 1) {u v : V}
    (huU : u ∈ U) (huτ : τ u = δ • u) (hvτ : τ v = δ • v) (hB : B u v = 0) :
    ordExp p u ≤ singDiv p N U v := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  set r := ordExp p u
  have hrN : r ≤ N := ordExp_le_zmod (p := p) (N := N) u
  suffices hmem : p ^ (N - r) • v ∈ U by
    have hso : singOrd p U v ≤ N - r :=
      (pow_nsmul_mem_iff_singOrd_le (p := p) (N := N) U v (N - r)).mp hmem
    change r ≤ N - singOrd p U v
    omega
  apply L.orth_le
  intro w hwU
  let w_pos := eigenProjDeep (p := p) (N := N) L.hp2 τ δ w
  let w_neg := eigenProjDeep (p := p) (N := N) L.hp2 τ (-δ) w
  have hw_eq : w_pos + w_neg = w := eigenProjDeep_add_neg (p := p) (N := N) L.hp2 τ δ w
  have hw_pos_U : w_pos ∈ U := by
    simp only [w_pos, eigenProjDeep, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    exact U.smul_mem _ (U.add_mem hwU (U.smul_mem _ (L.preserves w hwU)))
  have hw_pos_τ : τ w_pos = δ • w_pos :=
    mem_eigenSubmodule.mp (eigenProjDeep_mem L.hp2 L.involutive hδ w)
  have hw_neg_τ : τ w_neg = (-δ) • w_neg :=
    mem_eigenSubmodule.mp (eigenProjDeep_mem L.hp2 L.involutive (by rw [neg_mul_neg, hδ]) w)
  -- Opposite eigenspace pairs to 0: `B w_neg v = 0`.
  have hB_neg : B w_neg v = 0 := by
    have hiso := L.isometry w_neg v
    rw [hw_neg_τ, hvτ, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_neg, hδ, neg_one_mul] at hiso
    have h2 : (2 : ZMod (p ^ N)) * B w_neg v = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hiso.symm
    exact (isUnit_two_zmod_pow (p := p) L.hp2 N).mul_right_eq_zero.mp h2
  -- Same eigenspace: `p ^ (N - r) • w_pos` is a multiple of `u`!
  obtain ⟨u₀, hu₀U, hu₀τ, hu₀ord, hu₀gen⟩ := L.cyclic_eigen δ hδ
  obtain ⟨c, hc_eq⟩ := hu₀gen u huU huτ
  obtain ⟨t, ht_eq⟩ := hu₀gen w_pos hw_pos_U hw_pos_τ
  have hu₀_N := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) u₀
  have hu_N := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) u
  have hc_ord : addOrderOf c = p ^ r := by
    have hmul : ∀ k : ℕ, k • u = 0 ↔ k • c = 0 := by
      intro k
      rw [hc_eq]
      have h1 : k • (c • u₀) = (k • c) • u₀ := by rw [smul_assoc]
      rw [h1]
      constructor
      · intro hk
        have hval : ((k • c).val : ℕ) • u₀ = 0 := by
          rwa [← Nat.cast_smul_eq_nsmul (ZMod (p ^ N)), ZMod.natCast_zmod_val]
        have hdvd : p ^ N ∣ (k • c).val := by
          have := addOrderOf_dvd_of_nsmul_eq_zero hval
          rwa [addOrderOf_eq_pow_ordExp hu₀_N, hu₀ord] at this
        have h0 : (k • c).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (k • c).val_lt
        exact ZMod.val_injective (p ^ N) (by simpa using h0)
      · intro hk; rw [hk, zero_smul]
    have hord_eq : addOrderOf u = addOrderOf c := by
      apply Nat.dvd_antisymm
      · exact addOrderOf_dvd_of_nsmul_eq_zero ((hmul _).mpr (addOrderOf_nsmul_eq_zero c))
      · exact addOrderOf_dvd_of_nsmul_eq_zero ((hmul _).mp (addOrderOf_nsmul_eq_zero u))
    rw [← hord_eq, addOrderOf_eq_pow_ordExp hu_N]
  obtain ⟨a, ha⟩ := exists_mul_eq_pow_sub_of_addOrderOf (p := p) (N := N) hrN hc_ord
  have hB_pos : B w_pos (p ^ (N - r) • v) = 0 := by
    rw [map_nsmul, ← LinearMap.smul_apply, ← map_nsmul]
    have hpw : p ^ (N - r) • w_pos = (t * a) • u := by
      rw [ht_eq, hc_eq, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ N)), smul_smul, ← ha,
        mul_comm, ← mul_assoc, mul_smul]
    rw [hpw, map_smul, LinearMap.smul_apply, hB, smul_zero]
  rw [← hw_eq, map_add, LinearMap.add_apply, hB_pos, map_nsmul, hB_neg, nsmul_zero, add_zero]

end LocalDualityDeep

end TauTrack.KolyvaginDeep
