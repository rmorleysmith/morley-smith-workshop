/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.KolyvaginDeep.Induction
public import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Kolyvagin's divisibility invariants and elementary-divisor structure theorem

Formalizes the finite-abelian `p`-group elementary-divisor theory and the unconditional
upper-bound / equality-case half of Kolyvagin's 1991 structure theorem (*On the structure of
Shafarevich–Tate groups*, LNM 1479, 1991; McCallum 1991, §2):

## Part 1: Descending invariant-factor exponents for finite `ℤ/p^N`-modules

Using `TauCeti.AddCommGroup.invariantFactors`:
* `invFactorExp p A j`: the `j`-th largest `p`-adic invariant-factor exponent of `A` (0-indexed,
  padded by `0`).
* `invFactorExp_antitone`, `invFactorExp_zero_eq_expExp`, `sum_invFactorExp_eq_lenExp`,
  `invFactorExp_congr`.
* `invariantFactors_zmod_pow_prod`, `invFactorExp_zmod_pow_prod_succ`, and
  `exists_addEquiv_zmod_prod_quotient`: splitting off a maximal cyclic summand `ZMod (p ^ M)`
  shifts `invFactorExp` by `1`.
* **`invFactorExp_le_expExp_ker_pi_zmod` (Cyclic Kernel Interlacing)**: for any homomorphism
  `φ : A →+ (Fin r → ZMod (p ^ N))` into `r` cyclic `p`-groups,
  `invFactorExp p A r ≤ expExp p (ker φ)`.
* **`lenExp_add_le_and_structure_of_invFactorExp_le`**: if `m : ℕ → ℕ` is antitone, stabilizes
  by `2 * R`, and bounds the even-indexed invariant factors of `A` and `B` via
  `invFactorExp p A (2k) ≤ m (2k) - m (2k + 1)` and
  `invFactorExp p B (2k) ≤ m (2k + 1) - m (2k + 2)`, then:
  1. `lenExp p A + lenExp p B ≤ 2 * (m 0 - m (2 * R))`;
  2. `expExp p A ≤ m 0 - m 1` and `expExp p B ≤ m 1 - m 2`;
  3. whenever equality `lenExp p A + lenExp p B = 2 * (m 0 - m (2 * R))` holds, every bound is
     exact and both `A` and `B` are paired squares:
     `A ≃+ ∏_{k < R} (ZMod (p ^ (m (2k) - m (2k + 1))))²`,
     `B ≃+ ∏_{k < R} (ZMod (p ^ (m (2k + 1) - m (2k + 2))))²`,
     `A × B ≃+ ∏_{r < 2R} (ZMod (p ^ (m r - m (r + 1))))²`.

## Part 2: Kolyvagin's invariants `m_r` on `KolyvaginDeepArgument`

* `kolyvaginInv hA r := sInf { divExp p N (κ s) | s.card = r }` and
  `kolyvaginInvLim hA := sInf (Set.range (kolyvaginInv hA))`.
* `kolyvaginInv_antitone` (`m_{r+1} ≤ m_r`) and `exists_kolyvaginInv_eq_lim`.
* `invFactorExp_selmer_neg_le`: `invFactorExp p (S(∅, M, -ε)) (2k) ≤ m_{2k} - m_{2k+1}`.
* `invFactorExp_selmer_pos_le`: `invFactorExp p (S(∅, M, +ε)) (2k + 1) ≤ m_{2k+1} - m_{2k+2}`.
-/

@[expose] public section

open TauCeti.AddCommGroup

namespace TauTrack.KolyvaginDeep

/-! ### Part 1: Descending invariant-factor exponents and cyclic kernel interlacing -/

section InvFactorExp

variable {p N : ℕ} [hp : Fact p.Prime]

/-- Additive equivalence `ZMod a ≃+ ZMod b` along `h : a = b`. -/
private def zmodCast {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  AddEquiv.cast (M := ZMod) h

@[simp]
private theorem zmodCast_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : ZMod a) :
    zmodCast h2 (zmodCast h1 x) = zmodCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

@[simp]
private theorem zmodCast_rfl {a : ℕ} (x : ZMod a) : zmodCast (rfl : a = a) x = x := rfl

/-- Additive equivalence `(ZMod a × ZMod a) ≃+ (ZMod b × ZMod b)` along `h : a = b`. -/
private def zmodPairCast {a b : ℕ} (h : a = b) : (ZMod a × ZMod a) ≃+ (ZMod b × ZMod b) :=
  (zmodCast h).prodCongr (zmodCast h)

@[simp]
private theorem zmodPairCast_rfl {a : ℕ} (x : ZMod a × ZMod a) :
    zmodPairCast (rfl : a = a) x = x := by
  rcases x with ⟨x1, x2⟩; rfl

theorem expExp_congr {A B : Type*} [AddCommGroup A] [Module (ZMod (p ^ N)) A] [Finite A]
    [AddCommGroup B] [Module (ZMod (p ^ N)) B] [Finite B] (e : A ≃+ B) :
    expExp p A = expExp p B :=
  le_antisymm
    (expExp_le_of_injective (p := p) (N := N) (f := e.toAddMonoidHom) e.injective)
    (expExp_le_of_injective (p := p) (N := N) (f := e.symm.toAddMonoidHom) e.symm.injective)

/-- The `j`-th largest `p`-adic invariant-factor exponent of a finite abelian group `A`
(0-indexed, padded with `0` beyond `(invariantFactors A).length`). -/
noncomputable def invFactorExp (p : ℕ) (A : Type*) [AddCommGroup A] [Finite A] (j : ℕ) : ℕ :=
  if h : j < (invariantFactors A).length then
    ((invariantFactors A).reverse[j]'(by simpa using h)).factorization p
  else 0

omit hp in
theorem invFactorExp_of_lt {A : Type*} [AddCommGroup A] [Finite A] {j : ℕ}
    (hj : j < (invariantFactors A).length) :
    invFactorExp p A j = ((invariantFactors A).reverse[j]'(by simpa using hj)).factorization p := by
  simp only [invFactorExp, hj, ↓reduceDIte]

omit hp in
theorem invFactorExp_eq_zero_of_ge {A : Type*} [AddCommGroup A] [Finite A] {j : ℕ}
    (hj : (invariantFactors A).length ≤ j) : invFactorExp p A j = 0 := by
  simp [invFactorExp, not_lt.mpr hj]

omit hp in
theorem invFactorExp_congr {A B : Type*} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B]
    (e : A ≃+ B) (j : ℕ) : invFactorExp p A j = invFactorExp p B j := by
  simp only [invFactorExp, invariantFactors_congr e]

/-- Every invariant factor of a finite group killed by `p ^ N` is a power `p ^ a` with
`1 ≤ a ≤ N`. -/
theorem mem_invariantFactors_eq_pow {A : Type*} [AddCommGroup A] [Finite A]
    (hA : ∀ x : A, p ^ N • x = 0) {d : ℕ} (hd : d ∈ invariantFactors A) :
    d = p ^ (d.factorization p) ∧ 1 ≤ d.factorization p ∧ d.factorization p ≤ N := by
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors A
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hdvd : (invariantFactors A)[i] ∣ p ^ N := by
    let v : (k : Fin (invariantFactors A).length) → ZMod (invariantFactors A)[k] :=
      fun k ↦ if h : k = ⟨i, hi⟩ then h ▸ (1 : ZMod (invariantFactors A)[i]) else 0
    have hv0 : p ^ N • v = 0 := by
      have := congrArg e (hA (e.symm v))
      simpa using this
    have hv1 : (p ^ N : ℕ) • (1 : ZMod (invariantFactors A)[i]) = 0 := by
      have := congrFun hv0 ⟨i, hi⟩
      simpa [v] using this
    have hcast : ((p ^ N : ℕ) : ZMod (invariantFactors A)[i]) = 0 := by
      simpa [nsmul_eq_mul] using hv1
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  obtain ⟨k, hkN, hdk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  have hkpos : 1 ≤ k := by
    have h1 := one_lt_of_mem_invariantFactors hd
    rw [hdk] at h1
    by_contra hk0
    have : k = 0 := by omega
    subst this; simp at h1
  have hfac : ((invariantFactors A)[i]).factorization p = k := by
    rw [hdk, hp.out.factorization_pow, Finsupp.single_eq_same]
  exact ⟨by rw [hfac, hdk], by omega, by omega⟩

theorem invFactorExp_antitone {A : Type*} [AddCommGroup A] [Finite A]
    (hA : ∀ x : A, p ^ N • x = 0) {i j : ℕ} (hij : i ≤ j) :
    invFactorExp p A j ≤ invFactorExp p A i := by
  unfold invFactorExp
  split_ifs with hj hi hi
  · set l := invariantFactors A
    have hpair := List.pairwise_iff_getElem.mp (pairwise_dvd_invariantFactors (A := A))
    have hi' : l.length - 1 - i < l.length := by omega
    have hj' : l.length - 1 - j < l.length := by omega
    have hget_i : l.reverse[i]'(by simpa [l] using hi) = l[l.length - 1 - i] :=
      List.getElem_reverse (by simpa [l] using hi)
    have hget_j : l.reverse[j]'(by simpa [l] using hj) = l[l.length - 1 - j] :=
      List.getElem_reverse (by simpa [l] using hj)
    rw [hget_i, hget_j]
    have hmem_i : l[l.length - 1 - i] ∈ l := List.getElem_mem hi'
    have hmem_j : l[l.length - 1 - j] ∈ l := List.getElem_mem hj'
    obtain ⟨hpi, -, -⟩ := mem_invariantFactors_eq_pow (p := p) hA hmem_i
    obtain ⟨hpj, -, -⟩ := mem_invariantFactors_eq_pow (p := p) hA hmem_j
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hdvd : l[l.length - 1 - j] ∣ l[l.length - 1 - i] := hpair _ _ hj' hi' (by omega)
      rw [hpi, hpj] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

theorem invFactorExp_pos_of_lt {A : Type*} [AddCommGroup A] [Finite A]
    (hA : ∀ x : A, p ^ N • x = 0) {j : ℕ} (hj : j < (invariantFactors A).length) :
    1 ≤ invFactorExp p A j := by
  rw [invFactorExp_of_lt hj]
  have hmem : (invariantFactors A).reverse[j]'(by simpa using hj) ∈ invariantFactors A :=
    List.mem_reverse.mp (List.getElem_mem _)
  exact (mem_invariantFactors_eq_pow (p := p) hA hmem).2.1

theorem invFactorExp_le_modulus {A : Type*} [AddCommGroup A] [Finite A]
    (hA : ∀ x : A, p ^ N • x = 0) (j : ℕ) : invFactorExp p A j ≤ N := by
  unfold invFactorExp
  split_ifs with hj
  · have hmem : (invariantFactors A).reverse[j]'(by simpa using hj) ∈ invariantFactors A :=
      List.mem_reverse.mp (List.getElem_mem _)
    exact (mem_invariantFactors_eq_pow (p := p) hA hmem).2.2
  · exact Nat.zero_le N

/-- The sum of the invariant-factor exponents equals `lenExp p A`. -/
theorem sum_invFactorExp_eq_lenExp {A : Type*} [AddCommGroup A] [Module (ZMod (p ^ N)) A] [Finite A]
    {K : ℕ} (hK : (invariantFactors A).length ≤ K) :
    ∑ j ∈ Finset.range K, invFactorExp p A j = lenExp p A := by
  have hA : ∀ x : A, p ^ N • x = 0 := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N)
  have hsplit : ∑ j ∈ Finset.range K, invFactorExp p A j =
      ∑ j ∈ Finset.range (invariantFactors A).length, invFactorExp p A j := by
    rw [← Finset.sum_subset (Finset.range_mono hK)]
    intro j _ hjn
    rw [Finset.mem_range] at hjn
    exact invFactorExp_eq_zero_of_ge (not_lt.mp hjn)
  rw [hsplit]
  have hlist : List.ofFn (fun j : Fin (invariantFactors A).length ↦ p ^ invFactorExp p A j.1) =
      (invariantFactors A).reverse := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_ofFn]
    have hi : i < (invariantFactors A).length := by simpa using hi2
    rw [invFactorExp_of_lt hi]
    have hmem : (invariantFactors A).reverse[i] ∈ invariantFactors A :=
      List.mem_reverse.mp (List.getElem_mem hi2)
    exact (mem_invariantFactors_eq_pow (p := p) hA hmem).1.symm
  have hprod : (invariantFactors A).reverse.prod =
      p ^ (∑ j ∈ Finset.range (invariantFactors A).length, invFactorExp p A j) := by
    rw [← hlist, List.prod_ofFn, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range]
  have hcard : Nat.card A = p ^ lenExp p A := natCard_eq_pow_lenExp (p := p) (N := N) A hA
  rw [← prod_invariantFactors, ← List.prod_reverse, hprod] at hcard
  exact Nat.pow_right_injective hp.out.two_le hcard

/-- The largest invariant-factor exponent equals `expExp p A`. -/
theorem invFactorExp_zero_eq_expExp {A : Type*} [AddCommGroup A] [Module (ZMod (p ^ N)) A]
    [Finite A] : invFactorExp p A 0 = expExp p A := by
  have hA : ∀ x : A, p ^ N • x = 0 := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N)
  by_cases hnil : invariantFactors A = []
  · have hsub : Subsingleton A := (invariantFactors_eq_nil_iff (A := A)).mp hnil
    have h0 : invFactorExp p A 0 = 0 := invFactorExp_eq_zero_of_ge (by simp [hnil])
    have he0 : expExp p A = 0 := (expExp_eq_zero_iff (p := p) (N := N) A).mpr hsub
    omega
  · have hlen : 0 < (invariantFactors A).length := List.length_pos_iff.mpr hnil
    have hrev0 : (invariantFactors A).reverse[0]'(by simpa using hlen) =
        (invariantFactors A).getLast hnil := by
      rw [List.getElem_reverse, List.getLast_eq_getElem]
      simp
    have hgl : (invariantFactors A).getLast hnil = AddMonoid.exponent A :=
      getLast_invariantFactors hnil
    have hexp_eq : AddMonoid.exponent A = p ^ expExp p A := by
      refine Nat.dvd_antisymm ?_ ?_
      · exact AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr fun x ↦
          (pow_nsmul_eq_zero_iff_ordExp_le (hA x) _).mpr (ordExp_le_expExp (p := p) x)
      · obtain ⟨x, hx⟩ := exists_ordExp_eq_expExp (p := p) A
        rw [← hx, ← addOrderOf_eq_pow_ordExp (hA x)]
        exact addOrderOf_dvd_of_nsmul_eq_zero
          (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp dvd_rfl x)
    rw [invFactorExp_of_lt hlen, hrev0, hgl, hexp_eq, hp.out.factorization_pow,
      Finsupp.single_eq_same]

/-- In `ZMod (p ^ N)`, if `ordExp p a ≤ ordExp p b`, then `a` is an integer multiple of `b`. -/
private theorem exists_nsmul_eq_of_ordExp_le_zmod {a b : ZMod (p ^ N)}
    (hab : ordExp p a ≤ ordExp p b) : ∃ m : ℕ, m • b = a := by
  have haN := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) a
  have hbN := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) b
  have ha_le : ordExp p a ≤ N := ordExp_le_of_pow_nsmul haN
  have hb_le : ordExp p b ≤ N := ordExp_le_of_pow_nsmul hbN
  obtain ⟨u, hu⟩ := exists_mul_eq_pow_sub_of_addOrderOf (p := p) (N := N) hb_le
    (addOrderOf_eq_pow_ordExp hbN)
  have ha_kill : p ^ ordExp p a • a = 0 := pow_ordExp_nsmul_eq_zero haN
  have ha_dvd : p ^ (N - ordExp p a) ∣ a.val := by
    have hmul : p ^ N ∣ p ^ ordExp p a * a.val := by
      have h0 : ((p ^ ordExp p a * a.val : ℕ) : ZMod (p ^ N)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, ha_kill]
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hN_split : p ^ N = p ^ ordExp p a * p ^ (N - ordExp p a) := by
      rw [← pow_add, Nat.add_sub_of_le ha_le]
    have hmul' : p ^ ordExp p a * p ^ (N - ordExp p a) ∣ p ^ ordExp p a * a.val := hN_split ▸ hmul
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)).mp hmul'
  have hdvd_b : p ^ (N - ordExp p b) ∣ a.val :=
    (Nat.pow_dvd_pow p (by omega : N - ordExp p b ≤ N - ordExp p a)).trans ha_dvd
  obtain ⟨k, hk⟩ := hdvd_b
  refine ⟨k * u.val, ?_⟩
  have h1 : (u.val : ℕ) • b = ((p ^ (N - ordExp p b) : ℕ) : ZMod (p ^ N)) := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, hu]
  rw [mul_nsmul', h1, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hk, ZMod.natCast_zmod_val]

/-- **Core step of Cyclic Kernel Interlacing**: any homomorphism
`(Fin (r + 1) → ZMod (p ^ c)) →+ (Fin r → ZMod (p ^ N))` (`1 ≤ c`) has a kernel element
not killed by `p ^ (c - 1)`. -/
private theorem exists_ker_pi_zmod_pow_of_free (r c : ℕ) (hc : 1 ≤ c) :
    ∀ φ : (Fin (r + 1) → ZMod (p ^ c)) →+ (Fin r → ZMod (p ^ N)),
      ∃ x : Fin (r + 1) → ZMod (p ^ c), φ x = 0 ∧ p ^ (c - 1) • x ≠ 0 := by
  induction r with
  | zero =>
    intro φ
    refine ⟨fun _ ↦ 1, Subsingleton.elim _ _, fun h0 ↦ ?_⟩
    have h1 : ((p ^ (c - 1) : ℕ) : ZMod (p ^ c)) = 0 := by
      have := congrFun h0 0
      simpa [nsmul_eq_mul] using this
    have hdvd := (ZMod.natCast_eq_zero_iff (p ^ (c - 1)) (p ^ c)).mp h1
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
    omega
  | succ r ih =>
    intro φ
    let ψ : (Fin (r + 2) → ZMod (p ^ c)) →+ ZMod (p ^ N) :=
      (Pi.evalAddMonoidHom (fun _ : Fin (r + 1) ↦ ZMod (p ^ N)) (Fin.last r)).comp φ
    let e : Fin (r + 2) → (Fin (r + 2) → ZMod (p ^ c)) := fun i ↦ Pi.single i 1
    obtain ⟨i₀, -, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin (r + 2))) (fun i ↦ ordExp p (ψ (e i)))
        Finset.univ_nonempty
    have hm_ex : ∀ i : Fin (r + 2), ∃ m : ℕ, m • ψ (e i₀) = ψ (e i) := fun i ↦
      exists_nsmul_eq_of_ordExp_le_zmod (hi₀_max i (Finset.mem_univ i))
    choose m hm using hm_ex
    let basis : Fin (r + 1) → (Fin (r + 2) → ZMod (p ^ c)) :=
      fun j ↦ e (i₀.succAbove j) - m (i₀.succAbove j) • e i₀
    let ι : (Fin (r + 1) → ZMod (p ^ c)) →+ (Fin (r + 2) → ZMod (p ^ c)) :=
      { toFun := fun v ↦ ∑ j : Fin (r + 1), (v j).val • basis j
        map_zero' := by simp
        map_add' := fun u v ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← add_nsmul]
          have hmod : (u j + v j).val ≡ (u j).val + (v j).val [MOD p ^ c] := by
            rw [Nat.ModEq, ZMod.val_add]
            exact Nat.mod_mod _ _
          have hkill : ∀ w : Fin (r + 2) → ZMod (p ^ c), p ^ c • w = 0 :=
            pow_nsmul_eq_zero_of_zmodModule (p := p) (N := c)
          have hmod_eq : ∀ a b : ℕ, a ≡ b [MOD p ^ c] → ∀ w : Fin (r + 2) → ZMod (p ^ c),
              a • w = b • w := fun a b hab w ↦ by
            have hd : ((p ^ c : ℕ) : ℤ) ∣ (a : ℤ) - b :=
              Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hab.symm)
            obtain ⟨q, hq⟩ := hd
            have hz : ((a : ℤ) - b) • w = 0 := by
              rw [hq, mul_comm ((p ^ c : ℕ) : ℤ) q, mul_zsmul, natCast_zsmul, hkill w, zsmul_zero]
            exact sub_eq_zero.mp (by rw [← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg, ← sub_zsmul]; exact hz)
          exact hmod_eq _ _ hmod (basis j) }
    have hψ_ι : ∀ v, ψ (ι v) = 0 := fun v ↦ by
      simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_nsmul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hb0 : ψ (basis j) = 0 := by
        simp only [basis, map_sub, map_nsmul, hm, sub_self]
      rw [hb0, smul_zero]
    have hι_eval : ∀ v (j : Fin (r + 1)), ι v (i₀.succAbove j) = v j := fun v j ↦ by
      simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        basis, Pi.sub_apply, e]
      rw [Finset.sum_eq_single j]
      · have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
        simp [hne, nsmul_eq_mul]
      · intro k _ hkj
        have hne1 : i₀.succAbove j ≠ i₀.succAbove k :=
          fun h ↦ hkj (Fin.succAbove_right_injective h).symm
        have hne2 : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
        simp [hne1, hne2]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    let φ' : (Fin (r + 1) → ZMod (p ^ c)) →+ (Fin r → ZMod (p ^ N)) :=
      { toFun := fun v k ↦ φ (ι v) k.castSucc
        map_zero' := by ext k; simp
        map_add' := fun u v ↦ by ext k; simp }
    obtain ⟨v, hvφ, hvne⟩ := ih φ'
    refine ⟨ι v, ?_, ?_⟩
    · ext k
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · exact hψ_ι v
      · exact congrFun hvφ k'
    · intro h0
      apply hvne
      ext j
      have := congrFun h0 (i₀.succAbove j)
      simpa only [Pi.smul_apply, Pi.zero_apply, hι_eval] using this

/-- **Cyclic Kernel Interlacing**: if `A` is a finite `ZMod (p ^ N)`-module and
`φ : A →+ (Fin r → ZMod (p ^ N))` is any homomorphism into `r` cyclic `p`-groups, then
`invFactorExp p A r ≤ expExp p (AddMonoidHom.ker φ)`. -/
theorem invFactorExp_le_expExp_ker_pi_zmod {A : Type*} [AddCommGroup A] [Module (ZMod (p ^ N)) A]
    [Finite A] {r : ℕ} (φ : A →+ (Fin r → ZMod (p ^ N))) :
    invFactorExp p A r ≤ expExp p (AddMonoidHom.ker φ) := by
  have hA : ∀ x : A, p ^ N • x = 0 := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N)
  set c := invFactorExp p A r
  by_cases hc0 : c = 0
  · omega
  have hc1 : 1 ≤ c := by omega
  have hr_lt : r < (invariantFactors A).length := by
    by_contra hge
    exact hc0 (invFactorExp_eq_zero_of_ge (not_lt.mp hge))
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors A
  have ha_ge : ∀ j : Fin (r + 1), c ≤ invFactorExp p A j.1 := fun j ↦
    invFactorExp_antitone (p := p) hA (Nat.le_of_lt_succ j.2)
  have hidx_lt : ∀ j : Fin (r + 1), (invariantFactors A).length - 1 - j.1 < (invariantFactors A).length :=
    fun j ↦ by omega
  have hl_eq : ∀ j : Fin (r + 1),
      (invariantFactors A)[(invariantFactors A).length - 1 - j.1]'(hidx_lt j) =
        p ^ invFactorExp p A j.1 := fun j ↦ by
    have hj : j.1 < (invariantFactors A).length := by omega
    have hget : (invariantFactors A).reverse[j.1]'(by simpa using hj) =
        (invariantFactors A)[(invariantFactors A).length - 1 - j.1]'(hidx_lt j) :=
      List.getElem_reverse (by simpa using hj)
    have hmem : (invariantFactors A)[(invariantFactors A).length - 1 - j.1]'(hidx_lt j) ∈
        invariantFactors A := List.getElem_mem (hidx_lt j)
    rw [invFactorExp_of_lt hj, hget]
    exact (mem_invariantFactors_eq_pow (p := p) hA hmem).1
  let coordMap : ∀ j : Fin (r + 1),
      ZMod (p ^ c) →+ ZMod ((invariantFactors A)[(invariantFactors A).length - 1 - j.1]'(hidx_lt j)) :=
    fun j ↦
    { toFun := fun z ↦ ((z.val * p ^ (invFactorExp p A j.1 - c) : ℕ) :
        ZMod ((invariantFactors A)[(invariantFactors A).length - 1 - j.1]'(hidx_lt j)))
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [← Nat.cast_add, ← add_mul]
        have hmod : (x + y).val ≡ x.val + y.val [MOD p ^ c] := by
          rw [Nat.ModEq, ZMod.val_add]; exact Nat.mod_mod _ _
        have hpow_split : p ^ invFactorExp p A j.1 = p ^ c * p ^ (invFactorExp p A j.1 - c) := by
          rw [← pow_add, Nat.add_sub_of_le (ha_ge j)]
        have hmul : (x + y).val * p ^ (invFactorExp p A j.1 - c) ≡
            (x.val + y.val) * p ^ (invFactorExp p A j.1 - c) [MOD p ^ invFactorExp p A j.1] := by
          rw [hpow_split, Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hmod]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by rw [hl_eq j]; exact hmul) }
  have hcoord_inj : ∀ j : Fin (r + 1), Function.Injective (coordMap j) := fun j ↦
    (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      have hdvd : p ^ invFactorExp p A j.1 ∣ z.val * p ^ (invFactorExp p A j.1 - c) := by
        rw [← hl_eq j]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hpow_split : p ^ invFactorExp p A j.1 = p ^ c * p ^ (invFactorExp p A j.1 - c) := by
        rw [← pow_add, Nat.add_sub_of_le (ha_ge j)]
      rw [hpow_split] at hdvd
      have hzc : p ^ c ∣ z.val :=
        (Nat.mul_dvd_mul_iff_right (pow_pos hp.out.pos _)).mp hdvd
      have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.out.ne_zero⟩
      have hz0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hzc z.val_lt
      exact ZMod.val_injective (p ^ c) (by simpa using hz0)
  have hcast_idx : ∀ (i : Fin (invariantFactors A).length)
      (h : (invariantFactors A).length - 1 - i.1 < r + 1),
      (invariantFactors A)[(invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - i.1)]'
        (hidx_lt ⟨(invariantFactors A).length - 1 - i.1, h⟩) = (invariantFactors A)[i.1] := by
    intro i _
    have heq : (invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - i.1) = i.1 := by
      omega
    simp only [heq]
  let embPi : (Fin (r + 1) → ZMod (p ^ c)) →+
      ((i : Fin (invariantFactors A).length) → ZMod (invariantFactors A)[i]) :=
    { toFun := fun v i ↦
        if h : (invariantFactors A).length - 1 - i.1 < r + 1 then
          zmodCast (hcast_idx i h)
            (coordMap ⟨(invariantFactors A).length - 1 - i.1, h⟩
              (v ⟨(invariantFactors A).length - 1 - i.1, h⟩))
        else 0
      map_zero' := by
        ext i; dsimp only [Pi.zero_apply]; split_ifs with h
        · rw [map_zero, map_zero]
        · rfl
      map_add' := fun u v ↦ by
        ext i; dsimp only [Pi.add_apply]; split_ifs with h
        · rw [map_add, map_add]
        · simp }
  have hembPi_inj : Function.Injective embPi := fun u v huv ↦ by
    ext j
    have hi : (invariantFactors A).length - 1 - j.1 < (invariantFactors A).length := hidx_lt j
    have heval := congrFun huv ⟨(invariantFactors A).length - 1 - j.1, hi⟩
    have hj_back : (invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - j.1) = j.1 :=
      by omega
    have hj_fin :
        (⟨(invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - j.1), by omega⟩ :
          Fin (r + 1)) = j := Fin.ext hj_back
    simp only [embPi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hj_back, j.2, ↓reduceDIte] at heval
    have h1 := (zmodCast _).injective heval
    have h2 := hcoord_inj ⟨(invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - j.1),
      by omega⟩ h1
    simpa only [hj_fin] using h2
  let emb : (Fin (r + 1) → ZMod (p ^ c)) →+ A := e.symm.toAddMonoidHom.comp embPi
  have hemb_inj : Function.Injective emb := e.symm.injective.comp hembPi_inj
  obtain ⟨v, hvφ, hvne⟩ := exists_ker_pi_zmod_pow_of_free (p := p) (N := N) r c hc1 (φ.comp emb)
  have hmem : emb v ∈ AddMonoidHom.ker φ := hvφ
  have hne : p ^ (c - 1) • (⟨emb v, hmem⟩ : AddMonoidHom.ker φ) ≠ 0 := by
    intro h0
    apply hvne
    apply hemb_inj
    rw [map_nsmul, map_zero]
    exact congrArg Subtype.val h0
  have hker_N : ∀ x : AddMonoidHom.ker φ, p ^ N • x = 0 := fun x ↦ Subtype.ext (hA x.1)
  have hord_ge : c ≤ ordExp p (⟨emb v, hmem⟩ : AddMonoidHom.ker φ) := by
    by_contra hlt
    have hle : ordExp p (⟨emb v, hmem⟩ : AddMonoidHom.ker φ) ≤ c - 1 := by omega
    exact hne ((pow_nsmul_eq_zero_iff_ordExp_le (hker_N ⟨emb v, hmem⟩) (c - 1)).mpr hle)
  exact hord_ge.trans (ordExp_le_expExp (p := p) (⟨emb v, hmem⟩ : AddMonoidHom.ker φ))

/-- Appending a maximal cyclic factor `ZMod (p ^ M)` shifts `invFactorExp` by `1`. -/
theorem invariantFactors_zmod_pow_prod {A : Type*} [AddCommGroup A] [Finite A]
    {M : ℕ} (hM : 1 ≤ M) (hA : ∀ x : A, p ^ M • x = 0) :
    invariantFactors (ZMod (p ^ M) × A) = invariantFactors A ++ [p ^ M] := by
  set l := invariantFactors A
  have hpM_gt1 : 1 < p ^ M := one_lt_pow₀ hp.out.one_lt (by omega)
  have hpair : (l ++ [p ^ M]).Pairwise (· ∣ ·) := by
    rw [List.pairwise_append]
    refine ⟨pairwise_dvd_invariantFactors, List.pairwise_singleton _ _, fun d hd x hx ↦ ?_⟩
    rw [List.mem_singleton] at hx; subst hx
    obtain ⟨hpow, -, hle⟩ := mem_invariantFactors_eq_pow (p := p) hA hd
    rw [hpow]
    exact Nat.pow_dvd_pow p hle
  have hgt1 : ∀ d ∈ l ++ [p ^ M], 1 < d := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact one_lt_of_mem_invariantFactors hd
    · rw [List.mem_singleton] at hd; subst hd; exact hpM_gt1
  obtain ⟨eA⟩ := nonempty_addEquiv_invariantFactors A
  have hget_last : (l ++ [p ^ M])[l.length]'(by simp) = p ^ M := by simp
  have hget_left : ∀ (i : ℕ) (hi : i < l.length),
      (l ++ [p ^ M])[i]'(by simp; omega) = l[i]'hi := fun i hi ↦ List.getElem_append_left hi
  let eFin : ((i : Fin (l ++ [p ^ M]).length) → ZMod (l ++ [p ^ M])[i]) ≃+
      (ZMod (p ^ M) × ((i : Fin l.length) → ZMod l[i])) :=
    { toFun := fun f ↦
        (zmodCast hget_last (f ⟨l.length, by simp⟩),
         fun i ↦ zmodCast (hget_left i.1 i.2) (f ⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩))
      invFun := fun ⟨z, g⟩ i ↦
        if h : i.1 < l.length then
          zmodCast (hget_left i.1 h).symm (g ⟨i.1, h⟩)
        else
          have hlen : (l ++ [p ^ M]).length = l.length + 1 := by simp
          have hi : i.1 = l.length := by have := i.2; omega
          have hgi : p ^ M = (l ++ [p ^ M])[i.1]'i.2 := by
            simp [hi]
          zmodCast hgi z
      left_inv := fun f ↦ by
        ext i
        dsimp only
        split_ifs with h
        · rw [zmodCast_trans, zmodCast_rfl]
        · have hlen : (l ++ [p ^ M]).length = l.length + 1 := by simp
          have hi : i.1 = l.length := by have := i.2; omega
          have hfi : (⟨l.length, by simp⟩ : Fin (l ++ [p ^ M]).length) = i := Fin.ext hi.symm
          cases hfi
          rw [zmodCast_trans, zmodCast_rfl]
      right_inv := fun ⟨z, g⟩ ↦ by
        apply Prod.ext
        · dsimp only
          simp only [lt_irrefl, ↓reduceDIte, zmodCast_trans, zmodCast_rfl]
        · ext i
          dsimp only
          simp only [i.2, ↓reduceDIte, zmodCast_trans, zmodCast_rfl]
      map_add' := fun f₁ f₂ ↦ by
        apply Prod.ext
        · exact map_add (zmodCast hget_last) _ _
        · ext i; exact map_add (zmodCast (hget_left i.1 i.2)) _ _ }
  have hEq : ZMod (p ^ M) × A ≃+ ((i : Fin (l ++ [p ^ M]).length) → ZMod (l ++ [p ^ M])[i]) :=
    ((AddEquiv.refl (ZMod (p ^ M))).prodCongr eA).trans eFin.symm
  exact invariantFactors_eq_iff.mpr ⟨hpair, hgt1, ⟨hEq⟩⟩

theorem invFactorExp_zmod_pow_prod_succ {A : Type*} [AddCommGroup A] [Finite A]
    {M : ℕ} (hM : 1 ≤ M) (hA : ∀ x : A, p ^ M • x = 0) (j : ℕ) :
    invFactorExp p (ZMod (p ^ M) × A) (j + 1) = invFactorExp p A j := by
  have hinv := invariantFactors_zmod_pow_prod (p := p) hM hA
  have haux : ∀ l₁ l₂ : List ℕ, l₁ = l₂ →
      (if h : j + 1 < l₁.length then (l₁.reverse[j + 1]'(by simpa using h)).factorization p else 0) =
      (if h : j + 1 < l₂.length then (l₂.reverse[j + 1]'(by simpa using h)).factorization p else 0) :=
    by rintro l _ rfl; rfl
  unfold invFactorExp
  rw [haux _ _ hinv]
  simp only [List.length_append, List.length_singleton, Nat.add_lt_add_iff_right,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.getElem_cons_succ]

/-- Splitting off a maximal cyclic subgroup `AddSubgroup.zmultiples z ≃+ ZMod (p ^ M)` from a
finite `ZMod (p ^ M)`-module `A`. -/
theorem exists_addEquiv_zmod_prod_quotient {M : ℕ} {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ M)) A] [Finite A] (hM : 1 ≤ M) (z : A) (hz : ordExp p z = M) :
    Nonempty (A ≃+ ZMod (p ^ M) × (A ⧸ AddSubgroup.zmultiples z)) := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.out.ne_zero⟩
  have hA : ∀ x : A, p ^ M • x = 0 := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M)
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors A
  set l := invariantFactors A
  have hz_ne : p ^ (M - 1) • e z ≠ 0 := by
    intro h0
    have h1 : p ^ (M - 1) • z = 0 := e.injective (by rw [map_nsmul, h0, map_zero])
    have hle := (pow_nsmul_eq_zero_iff_ordExp_le (hA z) (M - 1)).mp h1
    omega
  have hex_i : ∃ i : Fin l.length, p ^ (M - 1) • (e z i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz_ne (funext fun i ↦ hall i)
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hl_mem : l[i₀] ∈ l := List.getElem_mem i₀.2
  obtain ⟨hl_pow, -, hl_le⟩ := mem_invariantFactors_eq_pow (p := p) hA hl_mem
  have hl_eq : l[i₀] = p ^ M := by
    by_contra hne
    have hle : l[i₀].factorization p ≤ M - 1 := by
      have : l[i₀].factorization p ≠ M := fun h ↦ hne (by rw [hl_pow, h])
      omega
    have hkill : p ^ (M - 1) • (e z i₀) = 0 := by
      have hdiv : l[i₀] ∣ p ^ (M - 1) := by rw [hl_pow]; exact Nat.pow_dvd_pow p hle
      have h0 : ((p ^ (M - 1) : ℕ) : ZMod l[i₀]) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      rw [nsmul_eq_mul, h0, zero_mul]
    exact hi₀ hkill
  let proj : A →+ ZMod (p ^ M) :=
    (zmodCast hl_eq).toAddMonoidHom.comp
      ((Pi.evalAddMonoidHom (fun i : Fin l.length ↦ ZMod l[i]) i₀).comp e.toAddMonoidHom)
  have hpz_ne : p ^ (M - 1) • proj z ≠ 0 := by
    intro h0
    apply hi₀
    apply (zmodCast hl_eq).injective
    rw [map_nsmul, map_zero]
    exact h0
  have hunit : IsUnit (proj z) := by
    rw [← ZMod.natCast_zmod_val (proj z), ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right M (Nat.Coprime.symm ?_)
    rw [hp.out.coprime_iff_not_dvd]
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    apply hpz_ne
    have hsub : p ^ (M - 1) * p = p ^ M := by rw [← pow_succ, Nat.sub_add_cancel hM]
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (proj z), hk, Nat.cast_mul, ← mul_assoc,
      ← Nat.cast_mul, hsub, ZMod.natCast_self, zero_mul]
  obtain ⟨u, hu⟩ := hunit
  let π : A →+ ZMod (p ^ M) :=
    { toFun := fun x ↦ ((u⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * proj x
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add] }
  have hπz : π z = 1 := by
    change ((u⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * proj z = 1
    rw [← hu]; exact Units.inv_mul u
  have hπ_smul : ∀ c : ZMod (p ^ M), π (c • z) = c := fun c ↦ by
    have hc : c • z = c.val • z := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ M)), ZMod.natCast_zmod_val]
    rw [hc, map_nsmul, hπz, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  let q : A →+ A ⧸ AddSubgroup.zmultiples z := QuotientAddGroup.mk' _
  refine ⟨{
    toFun := fun x ↦ (π x, q x)
    invFun := fun ⟨c, y⟩ ↦
      let x₀ := Quotient.out y
      x₀ + (c - π x₀) • z
    left_inv := fun x ↦ by
      dsimp only
      have hdiff : -Quotient.out (q x) + x ∈ AddSubgroup.zmultiples z :=
        QuotientAddGroup.eq.mp (Quotient.out_eq (q x))
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hdiff
      have hkx : Quotient.out (q x) = x - k • z := by
        rw [← sub_eq_zero]
        have : Quotient.out (q x) - (x - k • z) = k • z - (-Quotient.out (q x) + x) := by abel
        rw [this, hk, sub_self]
      have hπk : π (Quotient.out (q x)) = π x - (k : ZMod (p ^ M)) := by
        rw [hkx, map_sub, map_zsmul, hπz, zsmul_eq_mul, mul_one]
      have hsmul_int : (k : ZMod (p ^ M)) • z = k • z :=
        Int.cast_smul_eq_zsmul (ZMod (p ^ M)) k z
      rw [hπk, show π x - (π x - (k : ZMod (p ^ M))) = (k : ZMod (p ^ M)) by ring,
        hsmul_int, hkx]
      abel
    right_inv := fun ⟨c, y⟩ ↦ by
      dsimp only
      apply Prod.ext
      · rw [map_add, hπ_smul]; ring
      · dsimp only
        rw [map_add]
        have hmem : (c - π (Quotient.out y)) • z ∈ AddSubgroup.zmultiples z := by
          rw [show (c - π (Quotient.out y)) • z =
            ((c - π (Quotient.out y)).val : ℤ) • z by
              rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ M)), ZMod.natCast_zmod_val]]
          exact AddSubgroup.zsmul_mem_zmultiples z _
        have hq0 : q ((c - π (Quotient.out y)) • z) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hmem
        rw [hq0, add_zero]
        exact Quotient.out_eq y
    map_add' := fun x y ↦ Prod.ext (map_add π x y) (map_add q x y) }⟩

/-- If `A` has paired invariant-factor exponents
`invFactorExp p A (2k) = invFactorExp p A (2k + 1) = d k` for `k < R` and `0` beyond, then
`A ≃+ ∏ k : Fin R, (ZMod (p ^ d k) × ZMod (p ^ d k))`. -/
theorem nonempty_addEquiv_pi_sq_of_invFactorExp_eq {A : Type*} [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] (R : ℕ) (d : ℕ → ℕ)
    (heven : ∀ k, invFactorExp p A (2 * k) = if k < R then d k else 0)
    (hodd : ∀ k, invFactorExp p A (2 * k + 1) = if k < R then d k else 0) :
    Nonempty (A ≃+ ((k : Fin R) → ZMod (p ^ d k) × ZMod (p ^ d k))) := by
  have hA : ∀ x : A, p ^ N • x = 0 := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N)
  have hlen_le : (invariantFactors A).length ≤ 2 * R := by
    by_contra hgt
    have hpos := invFactorExp_pos_of_lt (p := p) hA (show 2 * R < (invariantFactors A).length by omega)
    have h0 := heven R
    simp at h0
    omega
  have hlen_even : Even (invariantFactors A).length := by
    by_cases h0 : (invariantFactors A).length = 0
    · exact ⟨0, by omega⟩
    · by_contra hnot
      rw [Nat.not_even_iff_odd] at hnot
      obtain ⟨k, hk_eq⟩ := hnot
      have hpos := invFactorExp_pos_of_lt (p := p) hA (show 2 * k < (invariantFactors A).length by omega)
      have hzero : invFactorExp p A (2 * k + 1) = 0 := invFactorExp_eq_zero_of_ge (by omega)
      have he := heven k; have ho := hodd k
      simp only [show k < R by omega, ↓reduceIte] at he ho
      omega
  obtain ⟨S, hS_eq⟩ := hlen_even
  have hd_zero : ∀ k, S ≤ k → k < R → d k = 0 := fun k hSk hkR ↦ by
    have h1 := heven k
    simp only [hkR, ↓reduceIte] at h1
    rw [← h1]
    exact invFactorExp_eq_zero_of_ge (by omega)
  let B := (k : Fin R) → ZMod (p ^ d k) × ZMod (p ^ d k)
  have hinvB : invariantFactors B = invariantFactors A := by
    rw [invariantFactors_eq_iff]
    refine ⟨pairwise_dvd_invariantFactors, fun _ ↦ one_lt_of_mem_invariantFactors, ?_⟩
    have hl_get : ∀ i : Fin (invariantFactors A).length,
        (invariantFactors A)[i] = p ^ d (((invariantFactors A).length - 1 - i.1) / 2) := fun i ↦ by
      set j := (invariantFactors A).length - 1 - i.1
      have hj : j < (invariantFactors A).length := by omega
      have hget : (invariantFactors A).reverse[j]'(by simpa using hj) = (invariantFactors A)[i] := by
        rw [List.getElem_reverse]; congr 1; omega
      have hmem : (invariantFactors A)[i] ∈ invariantFactors A := List.getElem_mem i.2
      have hpow := (mem_invariantFactors_eq_pow (p := p) hA hmem).1
      have hinvj : invFactorExp p A j = ((invariantFactors A)[i]).factorization p := by
        rw [invFactorExp_of_lt hj, hget]
      have hdj : invFactorExp p A j = d (j / 2) := by
        rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hk' : j = 2 * k := by omega
          have hdiv : j / 2 = k := by omega
          rw [hdiv, hk', heven k, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k < R) h]
        · have hdiv : j / 2 = k := by omega
          rw [hdiv, hk, hodd k, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k < R) h]
      rw [hpow, ← hinvj, hdj]
    have hidx0 : ∀ (k : ℕ), k < S → (invariantFactors A).length - 1 - 2 * k < (invariantFactors A).length :=
      fun k hk ↦ by omega
    have hidx1 : ∀ (k : ℕ), k < S → (invariantFactors A).length - 1 - (2 * k + 1) < (invariantFactors A).length :=
      fun k hk ↦ by omega
    have hl_get0 : ∀ (k : ℕ) (hk : k < S),
        (invariantFactors A)[(invariantFactors A).length - 1 - 2 * k]'(hidx0 k hk) = p ^ d k :=
      fun k hk ↦ by
        have h1 := hl_get ⟨(invariantFactors A).length - 1 - 2 * k, hidx0 k hk⟩
        have h2 : ((invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - 2 * k)) / 2 = k :=
          by omega
        simpa only [Fin.getElem_fin, h2] using h1
    have hl_get1 : ∀ (k : ℕ) (hk : k < S),
        (invariantFactors A)[(invariantFactors A).length - 1 - (2 * k + 1)]'(hidx1 k hk) = p ^ d k :=
      fun k hk ↦ by
        have h1 := hl_get ⟨(invariantFactors A).length - 1 - (2 * k + 1), hidx1 k hk⟩
        have h2 : ((invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - (2 * k + 1))) / 2 = k :=
          by omega
        simpa only [Fin.getElem_fin, h2] using h1
    refine ⟨{
      toFun := fun f i ↦
        let j := (invariantFactors A).length - 1 - i.1
        have hk : j / 2 < R := by omega
        if j % 2 = 0 then
          zmodCast (hl_get i).symm (f ⟨j / 2, hk⟩).1
        else
          zmodCast (hl_get i).symm (f ⟨j / 2, hk⟩).2
      invFun := fun g k ↦
        if hk : k.1 < S then
          (zmodCast (hl_get0 k.1 hk) (g ⟨(invariantFactors A).length - 1 - 2 * k.1, hidx0 k.1 hk⟩),
           zmodCast (hl_get1 k.1 hk) (g ⟨(invariantFactors A).length - 1 - (2 * k.1 + 1), hidx1 k.1 hk⟩))
        else (0, 0)
      left_inv := fun f ↦ by
        ext k
        · dsimp only
          by_cases hk : k.1 < S
          · have h1 : ((invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - 2 * k.1)) % 2 = 0 :=
              by omega
            have hdiv : (⟨((invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - 2 * k.1)) / 2,
                by omega⟩ : Fin R) = k := Fin.ext (by dsimp only; omega)
            simp only [hk, ↓reduceDIte, h1, ↓reduceIte, zmodCast_trans]
            have hf : ∀ (k₁ k₂ : Fin R) (he : k₁ = k₂) (hc : p ^ d k₁.1 = p ^ d k₂.1),
                zmodCast hc (f k₁).1 = (f k₂).1 := by
              rintro k₁ _ rfl _; exact zmodCast_rfl _
            exact hf _ k hdiv _
          · simp only [hk, ↓reduceDIte]
            have hdk0 : d k.1 = 0 := hd_zero k.1 (not_lt.mp hk) k.2
            have : Subsingleton (ZMod (p ^ d k.1)) := by rw [hdk0, pow_zero]; infer_instance
            exact Subsingleton.elim _ _
        · dsimp only
          by_cases hk : k.1 < S
          · have h1 : ¬ ((invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - (2 * k.1 + 1))) % 2 = 0 :=
              by omega
            have hdiv : (⟨((invariantFactors A).length - 1 - ((invariantFactors A).length - 1 - (2 * k.1 + 1))) / 2,
                by omega⟩ : Fin R) = k := Fin.ext (by dsimp only; omega)
            simp only [hk, ↓reduceDIte, h1, ↓reduceIte, zmodCast_trans]
            have hf : ∀ (k₁ k₂ : Fin R) (he : k₁ = k₂) (hc : p ^ d k₁.1 = p ^ d k₂.1),
                zmodCast hc (f k₁).2 = (f k₂).2 := by
              rintro k₁ _ rfl _; exact zmodCast_rfl _
            exact hf _ k hdiv _
          · simp only [hk, ↓reduceDIte]
            have hdk0 : d k.1 = 0 := hd_zero k.1 (not_lt.mp hk) k.2
            have : Subsingleton (ZMod (p ^ d k.1)) := by rw [hdk0, pow_zero]; infer_instance
            exact Subsingleton.elim _ _
      right_inv := fun g ↦ by
        ext i
        dsimp only
        have hkS : ((invariantFactors A).length - 1 - i.1) / 2 < S := by omega
        split_ifs with hmod
        · simp only [zmodCast_trans]
          have hi_eq : (⟨(invariantFactors A).length - 1 - 2 * (((invariantFactors A).length - 1 - i.1) / 2),
              hidx0 _ hkS⟩ : Fin (invariantFactors A).length) = i := Fin.ext (by dsimp only; omega)
          have hg : ∀ (i₁ i₂ : Fin (invariantFactors A).length) (he : i₁ = i₂)
              (hc : (invariantFactors A)[i₁] = (invariantFactors A)[i₂]),
              zmodCast hc (g i₁) = g i₂ := by
            rintro i₁ _ rfl _; exact zmodCast_rfl _
          exact hg _ i hi_eq _
        · simp only [zmodCast_trans]
          have hi_eq : (⟨(invariantFactors A).length - 1 - (2 * (((invariantFactors A).length - 1 - i.1) / 2) + 1),
              hidx1 _ hkS⟩ : Fin (invariantFactors A).length) = i := Fin.ext (by dsimp only; omega)
          have hg : ∀ (i₁ i₂ : Fin (invariantFactors A).length) (he : i₁ = i₂)
              (hc : (invariantFactors A)[i₁] = (invariantFactors A)[i₂]),
              zmodCast hc (g i₁) = g i₂ := by
            rintro i₁ _ rfl _; exact zmodCast_rfl _
          exact hg _ i hi_eq _
      map_add' := fun f₁ f₂ ↦ by
        ext i
        dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> exact map_add (zmodCast (hl_get i).symm) _ _ }⟩
  exact nonempty_addEquiv_iff_invariantFactors_eq.mpr hinvB.symm

/-- **Telescoping & Paired-Square Structure Theorem** for two finite `ZMod (p ^ N)`-modules
whose even-indexed invariant-factor exponents are bounded by consecutive differences of an
antitone sequence `m : ℕ → ℕ` stabilizing at `2 * R`. -/
theorem lenExp_add_le_and_structure_of_invFactorExp_le
    {A B : Type*} [AddCommGroup A] [Module (ZMod (p ^ N)) A] [Finite A]
    [AddCommGroup B] [Module (ZMod (p ^ N)) B] [Finite B]
    (m : ℕ → ℕ) (hm_anti : ∀ r, m (r + 1) ≤ m r) (R : ℕ)
    (hm_stab : ∀ r, 2 * R ≤ r → m r = m (2 * R))
    (hA_bd : ∀ k, invFactorExp p A (2 * k) ≤ m (2 * k) - m (2 * k + 1))
    (hB_bd : ∀ k, invFactorExp p B (2 * k) ≤ m (2 * k + 1) - m (2 * k + 2)) :
    (lenExp p A + lenExp p B ≤ 2 * (m 0 - m (2 * R))) ∧
    (expExp p A ≤ m 0 - m 1 ∧ expExp p B ≤ m 1 - m 2) ∧
    (lenExp p A + lenExp p B = 2 * (m 0 - m (2 * R)) →
      Nonempty (A ≃+ ((k : Fin R) → ZMod (p ^ (m (2 * k) - m (2 * k + 1))) ×
        ZMod (p ^ (m (2 * k) - m (2 * k + 1))))) ∧
      Nonempty (B ≃+ ((k : Fin R) → ZMod (p ^ (m (2 * k + 1) - m (2 * k + 2))) ×
        ZMod (p ^ (m (2 * k + 1) - m (2 * k + 2))))) ∧
      Nonempty ((A × B) ≃+ ((r : Fin (2 * R)) → ZMod (p ^ (m r - m (r + 1))) ×
        ZMod (p ^ (m r - m (r + 1)))))) := by
  have hA_kill : ∀ x : A, p ^ N • x = 0 := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N)
  have hB_kill : ∀ x : B, p ^ N • x = 0 := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N)
  have hA_len : (invariantFactors A).length ≤ 2 * R := by
    by_contra hgt
    have hpos := invFactorExp_pos_of_lt (p := p) hA_kill (show 2 * R < (invariantFactors A).length by omega)
    have hbd := hA_bd R
    have hs1 := hm_stab (2 * R + 1) (by omega)
    omega
  have hB_len : (invariantFactors B).length ≤ 2 * R := by
    by_contra hgt
    have hpos := invFactorExp_pos_of_lt (p := p) hB_kill (show 2 * R < (invariantFactors B).length by omega)
    have hbd := hB_bd R
    have hs1 := hm_stab (2 * R + 1) (by omega)
    have hs2 := hm_stab (2 * R + 2) (by omega)
    omega
  have hsum_pair : ∀ (f : ℕ → ℕ) (K : ℕ),
      ∑ j ∈ Finset.range (2 * K), f j = ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1)) := by
    intro f K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
  have hA_sum : lenExp p A = ∑ k ∈ Finset.range R,
      (invFactorExp p A (2 * k) + invFactorExp p A (2 * k + 1)) := by
    rw [← sum_invFactorExp_eq_lenExp (p := p) (N := N) hA_len, hsum_pair]
  have hB_sum : lenExp p B = ∑ k ∈ Finset.range R,
      (invFactorExp p B (2 * k) + invFactorExp p B (2 * k + 1)) := by
    rw [← sum_invFactorExp_eq_lenExp (p := p) (N := N) hB_len, hsum_pair]
  have hm_le_anti : ∀ {a b : ℕ}, a ≤ b → m b ≤ m a := fun {a b} hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step b' _ ih => exact (hm_anti b').trans ih
  have htelescope : ∀ n : ℕ, ∑ r ∈ Finset.range n, (m r - m (r + 1)) = m 0 - m n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 := hm_le_anti (Nat.zero_le n)
      have h2 := hm_anti n
      omega
  have hpair_sum : ∑ k ∈ Finset.range R,
      (2 * (m (2 * k) - m (2 * k + 1)) + 2 * (m (2 * k + 1) - m (2 * k + 2))) =
      2 * (m 0 - m (2 * R)) := by
    rw [← htelescope (2 * R), Finset.mul_sum, hsum_pair]
  have hterm_le : ∀ k : ℕ,
      (invFactorExp p A (2 * k) + invFactorExp p A (2 * k + 1)) +
      (invFactorExp p B (2 * k) + invFactorExp p B (2 * k + 1)) ≤
      2 * (m (2 * k) - m (2 * k + 1)) + 2 * (m (2 * k + 1) - m (2 * k + 2)) := fun k ↦ by
    have ha1 := hA_bd k
    have ha2 : invFactorExp p A (2 * k + 1) ≤ invFactorExp p A (2 * k) :=
      invFactorExp_antitone (p := p) hA_kill (by omega)
    have hb1 := hB_bd k
    have hb2 : invFactorExp p B (2 * k + 1) ≤ invFactorExp p B (2 * k) :=
      invFactorExp_antitone (p := p) hB_kill (by omega)
    omega
  have hlen_le : lenExp p A + lenExp p B ≤ 2 * (m 0 - m (2 * R)) := by
    rw [hA_sum, hB_sum, ← Finset.sum_add_distrib, ← hpair_sum]
    exact Finset.sum_le_sum fun k _ ↦ hterm_le k
  have hexp_le : expExp p A ≤ m 0 - m 1 ∧ expExp p B ≤ m 1 - m 2 :=
    ⟨by rw [← invFactorExp_zero_eq_expExp (p := p) (N := N)]; simpa using hA_bd 0,
     by rw [← invFactorExp_zero_eq_expExp (p := p) (N := N)]; simpa using hB_bd 0⟩
  refine ⟨hlen_le, hexp_le, fun heq ↦ ?_⟩
  rw [hA_sum, hB_sum, ← Finset.sum_add_distrib, ← hpair_sum] at heq
  have hterm_eq : ∀ k ∈ Finset.range R,
      (invFactorExp p A (2 * k) + invFactorExp p A (2 * k + 1)) +
      (invFactorExp p B (2 * k) + invFactorExp p B (2 * k + 1)) =
      2 * (m (2 * k) - m (2 * k + 1)) + 2 * (m (2 * k + 1) - m (2 * k + 2)) :=
    (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hterm_le k).mp heq
  have hA_exact : ∀ k, invFactorExp p A (2 * k) = (if k < R then m (2 * k) - m (2 * k + 1) else 0) ∧
      invFactorExp p A (2 * k + 1) = (if k < R then m (2 * k) - m (2 * k + 1) else 0) := fun k ↦ by
    split_ifs with hk
    · have ht := hterm_eq k (Finset.mem_range.mpr hk)
      have ha1 := hA_bd k
      have ha2 : invFactorExp p A (2 * k + 1) ≤ invFactorExp p A (2 * k) :=
        invFactorExp_antitone (p := p) hA_kill (by omega)
      have hb1 := hB_bd k
      have hb2 : invFactorExp p B (2 * k + 1) ≤ invFactorExp p B (2 * k) :=
        invFactorExp_antitone (p := p) hB_kill (by omega)
      omega
    · exact ⟨invFactorExp_eq_zero_of_ge (by omega), invFactorExp_eq_zero_of_ge (by omega)⟩
  have hB_exact : ∀ k, invFactorExp p B (2 * k) = (if k < R then m (2 * k + 1) - m (2 * k + 2) else 0) ∧
      invFactorExp p B (2 * k + 1) = (if k < R then m (2 * k + 1) - m (2 * k + 2) else 0) := fun k ↦ by
    split_ifs with hk
    · have ht := hterm_eq k (Finset.mem_range.mpr hk)
      have ha1 := hA_bd k
      have ha2 : invFactorExp p A (2 * k + 1) ≤ invFactorExp p A (2 * k) :=
        invFactorExp_antitone (p := p) hA_kill (by omega)
      have hb1 := hB_bd k
      have hb2 : invFactorExp p B (2 * k + 1) ≤ invFactorExp p B (2 * k) :=
        invFactorExp_antitone (p := p) hB_kill (by omega)
      omega
    · exact ⟨invFactorExp_eq_zero_of_ge (by omega), invFactorExp_eq_zero_of_ge (by omega)⟩
  obtain ⟨eA⟩ := nonempty_addEquiv_pi_sq_of_invFactorExp_eq (p := p) (N := N) R
    (fun k ↦ m (2 * k) - m (2 * k + 1)) (fun k ↦ (hA_exact k).1) (fun k ↦ (hA_exact k).2)
  obtain ⟨eB⟩ := nonempty_addEquiv_pi_sq_of_invFactorExp_eq (p := p) (N := N) R
    (fun k ↦ m (2 * k + 1) - m (2 * k + 2)) (fun k ↦ (hB_exact k).1) (fun k ↦ (hB_exact k).2)
  have hpair_even : ∀ (r : ℕ), r % 2 = 0 →
      p ^ (m (2 * (r / 2)) - m (2 * (r / 2) + 1)) = p ^ (m r - m (r + 1)) := fun r hr ↦ by
    rw [show 2 * (r / 2) = r by omega]
  have hpair_odd : ∀ (r : ℕ), ¬ r % 2 = 0 →
      p ^ (m (2 * (r / 2) + 1) - m (2 * (r / 2) + 2)) = p ^ (m r - m (r + 1)) := fun r hr ↦ by
    have h1 : 2 * (r / 2) + 1 = r := by omega
    have h2 : 2 * (r / 2) + 2 = r + 1 := by omega
    rw [h1, h2]
  have hpair_apply : ∀ {F : ℕ → ℕ} (f : (i : Fin R) → ZMod (F i.1) × ZMod (F i.1))
      (i₁ i₂ : Fin R) (he : i₁ = i₂) (hc : F i₁.1 = F i₂.1),
      zmodPairCast hc (f i₁) = f i₂ := by
    rintro F f i₁ _ rfl _; exact zmodPairCast_rfl _
  have hpair_apply2 : ∀ {F : ℕ → ℕ} (g : (i : Fin (2 * R)) → ZMod (F i.1) × ZMod (F i.1))
      (i₁ i₂ : Fin (2 * R)) (he : i₁ = i₂) (hc : F i₁.1 = F i₂.1),
      zmodPairCast hc (g i₁) = g i₂ := by
    rintro F g i₁ _ rfl _; exact zmodPairCast_rfl _
  let eInterleave :
      (((k : Fin R) → ZMod (p ^ (m (2 * k) - m (2 * k + 1))) × ZMod (p ^ (m (2 * k) - m (2 * k + 1)))) ×
       ((k : Fin R) → ZMod (p ^ (m (2 * k + 1) - m (2 * k + 2))) × ZMod (p ^ (m (2 * k + 1) - m (2 * k + 2))))) ≃+
      ((r : Fin (2 * R)) → ZMod (p ^ (m r - m (r + 1))) × ZMod (p ^ (m r - m (r + 1)))) :=
    { toFun := fun ⟨fA, fB⟩ r ↦
        if h : r.1 % 2 = 0 then
          zmodPairCast (hpair_even r.1 h) (fA ⟨r.1 / 2, by omega⟩)
        else
          zmodPairCast (hpair_odd r.1 h) (fB ⟨r.1 / 2, by omega⟩)
      invFun := fun g ↦
        (fun k ↦ g ⟨2 * k.1, by omega⟩,
         fun k ↦ g ⟨2 * k.1 + 1, by omega⟩)
      left_inv := fun ⟨fA, fB⟩ ↦ by
        apply Prod.ext
        · funext k
          dsimp only
          simp only [Nat.mul_mod_right, ↓reduceDIte]
          exact hpair_apply (F := fun j ↦ p ^ (m (2 * j) - m (2 * j + 1))) fA
            ⟨2 * k.1 / 2, by omega⟩ k (Fin.ext (by dsimp only; omega)) _
        · funext k
          dsimp only
          have hmod : ¬ (2 * k.1 + 1) % 2 = 0 := by omega
          simp only [hmod, ↓reduceDIte]
          exact hpair_apply (F := fun j ↦ p ^ (m (2 * j + 1) - m (2 * j + 2))) fB
            ⟨(2 * k.1 + 1) / 2, by omega⟩ k (Fin.ext (by dsimp only; omega)) _
      right_inv := fun g ↦ by
        funext r
        dsimp only
        split_ifs with h
        · exact hpair_apply2 (F := fun j ↦ p ^ (m j - m (j + 1))) g
            ⟨2 * (r.1 / 2), by omega⟩ r (Fin.ext (by dsimp only; omega)) _
        · exact hpair_apply2 (F := fun j ↦ p ^ (m j - m (j + 1))) g
            ⟨2 * (r.1 / 2) + 1, by omega⟩ r (Fin.ext (by dsimp only; omega)) _
      map_add' := fun ⟨fA₁, fB₁⟩ ⟨fA₂, fB₂⟩ ↦ by
        funext r
        dsimp only [Pi.add_apply]
        split_ifs with h
        · exact map_add (zmodPairCast (hpair_even r.1 h)) _ _
        · exact map_add (zmodPairCast (hpair_odd r.1 h)) _ _ }
  exact ⟨⟨eA⟩, ⟨eB⟩, ⟨(eA.prodCongr eB).trans eInterleave⟩⟩

end InvFactorExp

/-! ### Part 2: Kolyvagin's divisibility invariants `m_r` on `KolyvaginDeepArgument` -/

section KolyvaginInvariants

open KolyvaginDeepArgument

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

/-- Kolyvagin's `r`-th divisibility invariant `m_r(N) = min_{|s| = r} divExp p N (κ s)`. -/
noncomputable def kolyvaginInv
    (_ : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ) (r : ℕ) : ℕ :=
  sInf { d : ℕ | ∃ s : Finset P, s.card = r ∧ divExp p N (κ s) = d }

/-- Kolyvagin's limiting divisibility invariant `m_∞(N) = min_r m_r(N)`. -/
noncomputable def kolyvaginInvLim
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ) : ℕ :=
  sInf (Set.range (kolyvaginInv hA))

/-- For every `r : ℕ`, there exists a finite set `s : Finset P` of cardinality `r` (by Chebotarev). -/
theorem exists_finset_card_eq
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ) (r : ℕ) :
    ∃ s : Finset P, s.card = r := by
  induction r with
  | zero => exact ⟨∅, Finset.card_empty⟩
  | succ r ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨ℓ, hℓ, -, -⟩ := hA.cheb_pair 0 0 1 1 (one_mul 1) (one_mul 1)
      (by simp) (by simp) s
    exact ⟨insert ℓ s, by rw [Finset.card_insert_of_notMem hℓ, hs]⟩

theorem exists_divExp_eq_kolyvaginInv
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ) (r : ℕ) :
    ∃ s : Finset P, s.card = r ∧ divExp p N (κ s) = kolyvaginInv hA r := by
  obtain ⟨s₀, hs₀⟩ := exists_finset_card_eq hA r
  exact Nat.sInf_mem (s := { d : ℕ | ∃ s : Finset P, s.card = r ∧ divExp p N (κ s) = d })
    ⟨divExp p N (κ s₀), s₀, hs₀, rfl⟩

theorem kolyvaginInv_le_divExp
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    {s : Finset P} : kolyvaginInv hA s.card ≤ divExp p N (κ s) :=
  Nat.sInf_le ⟨s, rfl, rfl⟩

theorem kolyvaginInv_zero
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ) :
    kolyvaginInv hA 0 = divExp p N (κ ∅) := by
  apply le_antisymm
  · exact kolyvaginInv_le_divExp hA (s := ∅)
  · obtain ⟨s, hs, hds⟩ := exists_divExp_eq_kolyvaginInv hA 0
    rw [Finset.card_eq_zero.mp hs] at hds
    exact hds.le

/-- **Monotonicity of Kolyvagin's invariants**: `m_{r+1} ≤ m_r` for every `r : ℕ`. -/
theorem kolyvaginInv_antitone
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ) (r : ℕ) :
    kolyvaginInv hA (r + 1) ≤ kolyvaginInv hA r := by
  obtain ⟨s, hs, hds⟩ := exists_divExp_eq_kolyvaginInv hA r
  set δ : ZMod (p ^ N) := ((signInt ε s : ℤ) : ZMod (p ^ N))
  have hδ : δ * δ = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ N)) (signInt_mul_self hA.ε_mul_ε s)
    simpa [δ] using this
  obtain ⟨ℓ, hℓ, hℓκ, -⟩ := hA.cheb_pair (κ s) 0 δ 1 hδ (one_mul 1) (hA.κ_eigen s) (by simp) s
  have hdiv_loc : divExp p N (loc N ℓ (κ s)) = kolyvaginInv hA r := by
    rw [divExp, hℓκ]; exact hds
  have hcard : (insert ℓ s).card = r + 1 := by rw [Finset.card_insert_of_notMem hℓ, hs]
  have h1 : kolyvaginInv hA (r + 1) ≤ divExp p N (κ (insert ℓ s)) := by
    rw [← hcard]; exact kolyvaginInv_le_divExp hA
  have h2 := divExp_le_of_map (loc N ℓ).toAddMonoidHom
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (κ (insert ℓ s)))
  have h3 := divExp_le_singDiv (p := p) (N := N) (U N ℓ) (loc N ℓ (κ (insert ℓ s)))
  have h4 := hA.singDiv_le (insert ℓ s) ℓ (Finset.mem_insert_self ℓ s)
  rw [Finset.erase_insert hℓ, hdiv_loc] at h4
  exact h1.trans (h2.trans (h3.trans h4))

theorem kolyvaginInv_le_of_le
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : kolyvaginInv hA r₂ ≤ kolyvaginInv hA r₁ := by
  induction h with
  | refl => exact le_rfl
  | @step r' _ ih => exact (kolyvaginInv_antitone hA r').trans ih

/-- Kolyvagin's invariants stabilize at `m_∞` after finitely many steps (`∃ R, ∀ r ≥ 2R, m_r = m_∞`). -/
theorem exists_kolyvaginInv_eq_lim
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ) :
    ∃ R : ℕ, ∀ r, 2 * R ≤ r → kolyvaginInv hA r = kolyvaginInvLim hA := by
  have hmem : kolyvaginInvLim hA ∈ Set.range (kolyvaginInv hA) :=
    Nat.sInf_mem ⟨kolyvaginInv hA 0, 0, rfl⟩
  obtain ⟨r₀, hr₀⟩ := hmem
  refine ⟨r₀, fun r hr ↦ le_antisymm ?_ (Nat.sInf_le ⟨r, rfl⟩)⟩
  rw [← hr₀]
  exact kolyvaginInv_le_of_le hA (by omega)

/-- **Step bound on strict Selmer eigenspaces**: for `s` with `s.card = r` achieving
`divExp p N (κ s) = m_r`, `expExp p (S(s, M, -δ_r)) ≤ m_r - m_{r+1}` whenever
`2 * m_0 < N` and `M = N - m_0`. -/
theorem expExp_strictEigen_le_sub_kolyvaginInv
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    (h2d : 2 * divExp p N (κ ∅) < N) {r : ℕ} {s : Finset P}
    (hs : s.card = r) (hds : divExp p N (κ s) = kolyvaginInv hA r) :
    expExp p (strictEigen (Sel N) (τ N) (loc N) s (N - divExp p N (κ ∅))
      ((-(signInt ε s) : ℤ) : ZMod (p ^ N))) ≤
      kolyvaginInv hA r - kolyvaginInv hA (r + 1) := by
  set d₀ := divExp p N (κ ∅)
  set M := N - d₀
  set δ : ZMod (p ^ N) := ((signInt ε s : ℤ) : ZMod (p ^ N))
  have hδ : δ * δ = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ N)) (signInt_mul_self hA.ε_mul_ε s)
    simpa [δ] using this
  have hnegδ : (-δ) * (-δ) = 1 := by rw [neg_mul_neg, hδ]
  have hmr_le : kolyvaginInv hA r ≤ d₀ := by
    rw [show d₀ = kolyvaginInv hA 0 from (kolyvaginInv_zero hA).symm]
    exact kolyvaginInv_le_of_le hA (Nat.zero_le r)
  have hneg_eq : ((-(signInt ε s) : ℤ) : ZMod (p ^ N)) = -δ := by simp [δ]
  obtain ⟨⟨c, hc⟩, hce⟩ :=
    exists_ordExp_eq_expExp (p := p)
      (strictEigen (Sel N) (τ N) (loc N) s M ((-(signInt ε s) : ℤ) : ZMod (p ^ N)))
  have hc_ord : ordExp p c =
      expExp p (strictEigen (Sel N) (τ N) (loc N) s M ((-(signInt ε s) : ℤ) : ZMod (p ^ N))) := by
    have h1 := ordExp_map_eq_of_injective (p := p) (N := N)
      (f := (strictEigen (Sel N) (τ N) (loc N) s M ((-(signInt ε s) : ℤ) : ZMod (p ^ N))).subtype.toAddMonoidHom)
      Subtype.val_injective (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (⟨c, hc⟩ : _))
    exact h1.trans hce
  obtain ⟨ℓ, hℓ, hℓκ, hℓc⟩ :=
    hA.cheb_pair (κ s) c δ (-δ) hδ hnegδ (hA.κ_eigen s) (by rw [← hneg_eq]; exact hc.2.2.1) s
  have hdiv_loc : divExp p N (loc N ℓ (κ s)) = kolyvaginInv hA r := by
    rw [divExp, hℓκ]; exact hds
  have hd'_le : divExp p N (κ (insert ℓ s)) ≤ kolyvaginInv hA r := by
    have h1 := divExp_le_of_map (loc N ℓ).toAddMonoidHom
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) (κ (insert ℓ s)))
    have h2 := divExp_le_singDiv (p := p) (N := N) (U N ℓ) (loc N ℓ (κ (insert ℓ s)))
    have h3 := hA.singDiv_le (insert ℓ s) ℓ (Finset.mem_insert_self ℓ s)
    rw [Finset.erase_insert hℓ, hdiv_loc] at h3
    exact h1.trans (h2.trans h3)
  have hcard : (insert ℓ s).card = r + 1 := by rw [Finset.card_insert_of_notMem hℓ, hs]
  have hm1_le : kolyvaginInv hA (r + 1) ≤ divExp p N (κ (insert ℓ s)) := by
    rw [← hcard]; exact kolyvaginInv_le_divExp hA
  have hrec := hA.ordExp_loc_add_divExp_insert_le s hℓ (by omega) (by omega) hc
  rw [hℓc, hc_ord, hdiv_loc] at hrec
  omega

/-- **Per-invariant-factor upper bound on `S(∅, M, (-1)^{r+1} ε)`**: combining Cyclic Kernel
Interlacing with `expExp_strictEigen_le_sub_kolyvaginInv` gives
`invFactorExp p (S(∅, M, (-1)^{r+1} ε)) r ≤ m_r - m_{r+1}` for every `r : ℕ`. -/
theorem invFactorExp_selmer_eigen_le
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    (h2d : 2 * divExp p N (κ ∅) < N) (r : ℕ) :
    invFactorExp p (strictEigen (Sel N) (τ N) (loc N) ∅ (N - divExp p N (κ ∅))
      ((-1 : ZMod (p ^ N)) ^ (r + 1) * ((ε : ℤ) : ZMod (p ^ N)))) r ≤
      kolyvaginInv hA r - kolyvaginInv hA (r + 1) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨s, hs, hds⟩ := exists_divExp_eq_kolyvaginInv hA r
  set M := N - divExp p N (κ ∅)
  set γ : ZMod (p ^ N) := (-1 : ZMod (p ^ N)) ^ (r + 1) * ((ε : ℤ) : ZMod (p ^ N))
  have hγ_eq : ((-(signInt ε s) : ℤ) : ZMod (p ^ N)) = γ := by
    simp only [signInt, hs, γ, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_one]
    rw [pow_succ']
    ring
  have hγ2 : γ * γ = 1 := by
    rw [← hγ_eq]
    have := congrArg (Int.cast : ℤ → ZMod (p ^ N)) (signInt_mul_self hA.ε_mul_ε s)
    simpa [neg_mul_neg] using this
  set A := strictEigen (Sel N) (τ N) (loc N) ∅ M γ
  let es : Fin r ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs])).symm
  have hcoord_ex : ∀ q : s, ∃ g : A →+ ZMod (p ^ N), ∀ x : A, g x = 0 ↔ loc N q.1 x.1 = 0 := fun q ↦ by
    obtain ⟨u₀, -, -, hu₀ord, hu₀gen⟩ := (hA.lagrangian N q.1 hN1 le_rfl).cyclic_eigen γ hγ2
    have hu₀_N := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) u₀
    have hcoeff : ∀ x : A, ∃ c : ZMod (p ^ N), loc N q.1 x.1 = c • u₀ := fun x ↦
      hu₀gen (loc N q.1 x.1) (hA.loc_mem N q.1 x.1 x.2.1)
        (by rw [← hA.loc_map, x.2.2.2.1, map_smul])
    choose g hg using hcoeff
    have hunique : ∀ c₁ c₂ : ZMod (p ^ N), c₁ • u₀ = c₂ • u₀ → c₁ = c₂ := fun c₁ c₂ h ↦ by
      have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
      have hsub : (c₁ - c₂) • u₀ = 0 := by rw [sub_smul, h, sub_self]
      have hval : ((c₁ - c₂).val : ℕ) • u₀ = 0 := by
        rwa [← Nat.cast_smul_eq_nsmul (ZMod (p ^ N)), ZMod.natCast_zmod_val]
      have hdvd : p ^ N ∣ (c₁ - c₂).val := by
        have := addOrderOf_dvd_of_nsmul_eq_zero hval
        rwa [addOrderOf_eq_pow_ordExp hu₀_N, hu₀ord] at this
      have h0 : (c₁ - c₂).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (c₁ - c₂).val_lt
      exact sub_eq_zero.mp (ZMod.val_injective (p ^ N) (by simpa using h0))
    let gHom : A →+ ZMod (p ^ N) :=
      { toFun := g
        map_zero' := hunique _ _ (by rw [zero_smul]; exact (hg 0).symm.trans (map_zero _))
        map_add' := fun a b ↦ hunique _ _ (by
          rw [add_smul, ← hg a, ← hg b, ← map_add]; exact (hg (a + b)).symm) }
    refine ⟨gHom, fun x ↦ ⟨fun h0 ↦ by change g x = 0 at h0; rw [hg x, h0, zero_smul],
      fun h0 ↦ hunique (g x) 0 (by rw [zero_smul, ← hg x, h0])⟩⟩
  choose g hg_iff using hcoord_ex
  let φ : A →+ (Fin r → ZMod (p ^ N)) :=
    { toFun := fun x i ↦ g (es i) x
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp }
  let eKer : AddMonoidHom.ker φ ≃+ strictEigen (Sel N) (τ N) (loc N) s M γ :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, fun q hq ↦ by
        have h0 : g (es (es.symm ⟨q, hq⟩)) x.1 = 0 := congrFun x.2 (es.symm ⟨q, hq⟩)
        rw [Equiv.apply_symm_apply] at h0
        exact (hg_iff ⟨q, hq⟩ x.1).mp h0⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, fun _ hq ↦ absurd hq (Finset.notMem_empty _)⟩,
        by
          ext i
          exact (hg_iff (es i) _).mpr (y.2.2.2.2 (es i).1 (es i).2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hinterlace := invFactorExp_le_expExp_ker_pi_zmod (p := p) (N := N) φ
  have hexp_eq : expExp p (AddMonoidHom.ker φ) =
      expExp p (strictEigen (Sel N) (τ N) (loc N) s M γ) :=
    expExp_congr (p := p) (N := N) eKer
  have hstep := expExp_strictEigen_le_sub_kolyvaginInv hA h2d hs hds
  have hstep' : expExp p (strictEigen (Sel N) (τ N) (loc N) s M γ) ≤
      kolyvaginInv hA r - kolyvaginInv hA (r + 1) := by
    have he : strictEigen (Sel N) (τ N) (loc N) s M γ ≃+
        strictEigen (Sel N) (τ N) (loc N) s M ((-(signInt ε s) : ℤ) : ZMod (p ^ N)) :=
      { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by rw [hγ_eq]; exact x.2.2.2.1, x.2.2.2.2⟩
        invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by rw [← hγ_eq]; exact x.2.2.2.1, x.2.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    rw [expExp_congr (p := p) (N := N) he]
    exact hstep
  exact hinterlace.trans (hexp_eq.le.trans hstep')

/-- Even `r = 2k`: `invFactorExp p (S(∅, M, -ε)) (2k) ≤ m_{2k} - m_{2k+1}`. -/
theorem invFactorExp_selmer_neg_le
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    (h2d : 2 * divExp p N (κ ∅) < N) (k : ℕ) :
    invFactorExp p (strictEigen (Sel N) (τ N) (loc N) ∅ (N - divExp p N (κ ∅))
      (-((ε : ℤ) : ZMod (p ^ N)))) (2 * k) ≤
      kolyvaginInv hA (2 * k) - kolyvaginInv hA (2 * k + 1) := by
  have h := invFactorExp_selmer_eigen_le hA h2d (2 * k)
  have hsign : (-1 : ZMod (p ^ N)) ^ (2 * k + 1) * ((ε : ℤ) : ZMod (p ^ N)) =
      -((ε : ℤ) : ZMod (p ^ N)) := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have he : strictEigen (Sel N) (τ N) (loc N) ∅ (N - divExp p N (κ ∅)) (-((ε : ℤ) : ZMod (p ^ N))) ≃+
      strictEigen (Sel N) (τ N) (loc N) ∅ (N - divExp p N (κ ∅))
        ((-1 : ZMod (p ^ N)) ^ (2 * k + 1) * ((ε : ℤ) : ZMod (p ^ N))) :=
    { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by rw [hsign]; exact x.2.2.2.1, x.2.2.2.2⟩
      invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by simpa only [hsign] using x.2.2.2.1, x.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  rw [invFactorExp_congr he]
  exact h

/-- Odd `r = 2k + 1`: `invFactorExp p (S(∅, M, +ε)) (2k + 1) ≤ m_{2k+1} - m_{2k+2}`. -/
theorem invFactorExp_selmer_pos_le
    (hA : KolyvaginDeepArgument p N H τ Sel V B τV U loc inclH inclV ε κ)
    (h2d : 2 * divExp p N (κ ∅) < N) (k : ℕ) :
    invFactorExp p (strictEigen (Sel N) (τ N) (loc N) ∅ (N - divExp p N (κ ∅))
      ((ε : ℤ) : ZMod (p ^ N))) (2 * k + 1) ≤
      kolyvaginInv hA (2 * k + 1) - kolyvaginInv hA (2 * k + 2) := by
  have h := invFactorExp_selmer_eigen_le hA h2d (2 * k + 1)
  have hsign : (-1 : ZMod (p ^ N)) ^ (2 * k + 1 + 1) * ((ε : ℤ) : ZMod (p ^ N)) =
      ((ε : ℤ) : ZMod (p ^ N)) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
  have he : strictEigen (Sel N) (τ N) (loc N) ∅ (N - divExp p N (κ ∅)) ((ε : ℤ) : ZMod (p ^ N)) ≃+
      strictEigen (Sel N) (τ N) (loc N) ∅ (N - divExp p N (κ ∅))
        ((-1 : ZMod (p ^ N)) ^ (2 * k + 1 + 1) * ((ε : ℤ) : ZMod (p ^ N))) :=
    { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by rw [hsign]; exact x.2.2.2.1, x.2.2.2.2⟩
      invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, by simpa only [hsign] using x.2.2.2.1, x.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  rw [invFactorExp_congr he]
  exact h

end KolyvaginInvariants

end TauTrack.KolyvaginDeep
