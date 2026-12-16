/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.GrossZagier.TunnellClassesHurwitzReduce
import TauTrack.GrossZagier.GrossGenusTheory

/-!
# `h(−8pq) ≡ 4 (mod 8)` for primes `p ≡ q ≡ 5 (mod 8)`, and `r₃(2pq) ≡ 48 (mod 96)`

Let `K = ℚ(√−2pq)`, of discriminant `D = −8pq`, with prime discriminants `−8, p, q`. Genus theory
gives `#Cl(K)[2] = 2^{3−1} = 4` (`card_clK_two_torsion`), and a class is a square exactly when
the three genus characters are trivial on it (`isSquare_iff_forall_genusChar_eq_one`). Let `a`,
`b` be the classes of the ramified primes above `2` and `p`. On ideals prime to the character's
prime the genus character `χ_P` is `χ_P(N𝔞)` (`genusChar_mk0_eq_chiD`), so

* `χ_p(a) = χ_p(2) = −1` and `χ_q(a) = −1`, since `p, q ≡ 5 (mod 8)`; the product of the three
  characters is trivial (`prod_genusCharClassGroup_singleton_eq_one`), so `χ_{−8}(a) = 1`;
* `χ_{−8}(b) = (−2/p) = −1`, hence `χ_{−8}(ab) = −1`.

So `a`, `b`, `ab` are not squares, `1, a, b, ab` are the four classes of order dividing `2`, and
no nontrivial one of them is a square: **the `4`-rank of `Cl(K)` is `0`** and
`h(−8pq) ≡ 4 (mod 8)` (`card_classGroup_mod_eight_of_primes_five_mod_eight`, through the group
lemma `card_mod_eight_eq_four_of_twoTorsion`). This is Rédei's criterion in the case at hand
(Rédei 1934, recalled).

Gauss's theorem on three squares in the corpus (`S73.LegendreThreeSquares.gauss'`, with the class
number of `ℚ(√−N)` by reduced forms) gives `r₃(N) = 12 h(−4N)` for squarefree `N ≡ 2 (mod 4)`
(`card_vec3_eq_twelve_mul_classNumber`), so **`r₃(2pq) ≡ 48 (mod 96)`**
(`card_vec3_two_mul_mod_ninetysix`).
-/

open NumberField IsDedekindDomain TauCeti.Multiquadratic
open TauTrack.GrossZagier
open scoped NumberField nonZeroDivisors

namespace TauTrack.CongruentDescent

/-! ### A finite abelian group with `#G[2] = 4` and `G[2] ∩ G² = 1` -/

/-- **`#G ≡ 4 (mod 8)`** for a finite commutative group with exactly four elements of square `1`,
none of which except `1` is a square. -/
theorem card_mod_eight_eq_four_of_twoTorsion {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (h4 : (Finset.univ.filter (fun g : G ↦ g * g = 1)).card = 4)
    (hsq : ∀ g : G, g * g = 1 → IsSquare g → g = 1) :
    Fintype.card G % 8 = 4 := by
  let sqHom : G →* G :=
    { toFun := fun g ↦ g * g
      map_one' := mul_one 1
      map_mul' := fun x y ↦ mul_mul_mul_comm x y x y }
  have hker : Nat.card sqHom.ker = 4 := by
    rw [← h4, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun g ↦ ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, MonoidHom.mem_ker.mp g.2⟩⟩
        invFun := fun g ↦ ⟨g.1, MonoidHom.mem_ker.mpr (Finset.mem_filter.mp g.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hmul : Nat.card sqHom.ker * Nat.card sqHom.range = Nat.card G := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv,
      ← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index sqHom.ker
  have hodd : ¬ 2 ∣ Nat.card sqHom.range := by
    intro h2
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥sqHom.range) 2 h2
    have hx' : orderOf (x : G) = 2 := by rw [Subgroup.orderOf_coe]; exact hx
    have hxx : (x : G) * (x : G) = 1 := by rw [← sq, ← hx']; exact pow_orderOf_eq_one _
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp x.2
    have h1 := hsq _ hxx ⟨g, hg.symm⟩
    rw [h1, orderOf_one] at hx'
    omega
  rw [hker] at hmul
  rw [← Nat.card_eq_fintype_card, ← hmul]
  omega

/-! ### The discriminant `−8pq` -/

/-- `−4N` is a fundamental discriminant for squarefree `N ≡ 2 (mod 4)`. -/
theorem isFundamentalDiscr_neg_four_mul_of_mod_four {N : ℕ} (hsq : Squarefree N)
    (hN : N % 4 = 2) : Int.IsFundamentalDiscr (-(4 * N : ℤ)) := by
  rw [Int.isFundamentalDiscr_iff_squarefree]
  refine Or.inr ⟨by omega, ?_, by omega⟩
  rw [show -(4 * N : ℤ) / 4 = -(N : ℤ) by omega]
  exact (Int.squarefree_natCast.mpr hsq).neg

/-- An odd prime `p ≡ 1 (mod 4)` is a prime discriminant. -/
theorem isPrimeDiscriminant_of_mod_four {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) :
    IsPrimeDiscriminant (p : ℤ) := by
  have h := isPrimeDiscriminant_oddPrimeDiscriminant hp (hp.odd_of_ne_two (by omega))
  unfold oddPrimeDiscriminant at h
  rwa [ite_eq_left h4] at h

/-- **The prime discriminants of `−8pq`** are `−8, p, q`. -/
theorem primeDiscrsOf_eq_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp4 : p % 4 = 1)
    (hq4 : q % 4 = 1) (hpq : p ≠ q) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDe : D = -8 * p * q) :
    GrossGenus.primeDiscrsOf hD = {-8, (p : ℤ), (q : ℤ)} := by
  refine hD.existsUnique_finset_primeDiscriminant.unique (GrossGenus.primeDiscrsOf_spec hD)
    ⟨?_, ?_⟩
  · intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact isPrimeDiscriminant_neg_eight
    · exact isPrimeDiscriminant_of_mod_four hp hp4
    · exact isPrimeDiscriminant_of_mod_four hq hq4
  · have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpq' : (p : ℤ) ≠ q := by exact_mod_cast hpq
    rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simpa using hpq'), Finset.prod_singleton, hDe]
    ring

/-- `x = −1` for a unit `x` of `ℤ` whose image in `ℂ` is `−1`. -/
theorem units_int_eq_neg_one {x : ℤˣ} (h : ((x : ℤ) : ℂ) = -1) : x = -1 := by
  rcases Int.units_eq_one_or x with rfl | rfl
  · norm_num at h
  · rfl

/-- **`h(−8pq) ≡ 4 (mod 8)`** for distinct primes `p ≡ q ≡ 5 (mod 8)`: the `2`-part of
`Cl(ℚ(√−2pq))` is `(ℤ/2)²` (Rédei). -/
theorem card_classGroup_mod_eight_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) {D : ℤ}
    [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))] (hD : Int.IsFundamentalDiscr D)
    (hDe : D = -8 * p * q) :
    Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) % 8 = 4 := by
  classical
  have hp5 := hp.two_le
  have hq5 := hq.two_le
  have hD_neg : D < 0 := by
    rw [hDe]
    have : (0 : ℤ) < p * q := by positivity
    linarith
  have hset := primeDiscrsOf_eq_of_primes hp hq (by omega) (by omega) hpq hD hDe
  have h8mem : (-8 : ℤ) ∈ GrossGenus.primeDiscrsOf hD := by rw [hset]; simp
  have hpmem : (p : ℤ) ∈ GrossGenus.primeDiscrsOf hD := by rw [hset]; simp
  have hqmem : (q : ℤ) ∈ GrossGenus.primeDiscrsOf hD := by rw [hset]; simp
  have hprime8 : GrossTraceLocal.primeOfPrimeDiscr (-8) = 2 := by
    simp [GrossTraceLocal.primeOfPrimeDiscr]
  have hprimeOdd : ∀ {r : ℕ}, r % 2 = 1 → GrossTraceLocal.primeOfPrimeDiscr (r : ℤ) = r := by
    intro r hr
    have : ¬ (2 : ℤ) ∣ r := by omega
    simp [GrossTraceLocal.primeOfPrimeDiscr, this]
  -- the ramified primes above `2` and `p`
  obtain ⟨𝔭₂, -, -, hN2, hsq2, -, -, -⟩ := GrossGenusTheory.ramifiedPrimeOfDvd hD_neg hD h8mem
  obtain ⟨𝔭p, -, -, hNp, hsqp, -, -, -⟩ := GrossGenusTheory.ramifiedPrimeOfDvd hD_neg hD hpmem
  rw [hprime8] at hN2 hsq2
  rw [hprimeOdd (by omega)] at hNp hsqp
  set G := ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))
  set a : G := ClassGroup.mk0 𝔭₂ with ha_def
  set b : G := ClassGroup.mk0 𝔭p with hb_def
  have hsq_one : ∀ (𝔭 : (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))⁰) (r : ℕ),
      𝔭.1 * 𝔭.1 = Ideal.span {(r : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} →
      ClassGroup.mk0 𝔭 * ClassGroup.mk0 𝔭 = 1 := by
    intro 𝔭 r h
    rw [← map_mul]
    refine (ClassGroup.mk0_eq_one_iff (𝔭 * 𝔭).2).mpr ?_
    show (𝔭.1 * 𝔭.1).IsPrincipal
    rw [h]
    exact ⟨⟨_, rfl⟩⟩
  have ha2 : a * a = 1 := hsq_one 𝔭₂ 2 hsq2
  have hb2 : b * b = 1 := hsq_one 𝔭p p hsqp
  -- genus character values
  let χ : ∀ P, P ∈ GrossGenus.primeDiscrsOf hD → G →* ℤˣ := fun P hP ↦
    GrossGenus.genusCharClassGroup hD_neg hD (Finset.singleton_subset_iff.mpr hP)
  have hχa : ∀ {r : ℕ}, r.Prime → r % 8 = 5 → ∀ hr : (r : ℤ) ∈ GrossGenus.primeDiscrsOf hD,
      χ r hr a = -1 := by
    intro r hr hr8 hrmem
    apply units_int_eq_neg_one
    have h := GrossGenusTheory.genusChar_mk0_eq_chiD hD_neg hD hrmem 𝔭₂
      (by rw [hN2, hprimeOdd (by omega)]
          exact (Nat.coprime_primes Nat.prime_two hr).mpr (by omega))
    dsimp only at h
    rw [h, hN2]
    have h2 := (fundamentalDiscriminantChar_two_eq_neg_one_iff
      (isPrimeDiscriminant_of_mod_four hr (by omega)).isFundamentalDiscr).mpr (by omega)
    simp only [TauTrack.S75.TwistFricke.chiD, fundamentalDiscriminantCharCast_apply,
      Nat.cast_ofNat]
    rw [h2]
    norm_num
  have hχ8b : χ (-8) h8mem b = -1 := by
    apply units_int_eq_neg_one
    have : Fact p.Prime := ⟨hp⟩
    have h := GrossGenusTheory.genusChar_mk0_eq_chiD hD_neg hD h8mem 𝔭p
      (by rw [hNp, hprime8]; exact (Nat.coprime_primes hp Nat.prime_two).mpr (by omega))
    dsimp only at h
    rw [h, hNp]
    simp only [TauTrack.S75.TwistFricke.chiD, fundamentalDiscriminantCharCast_apply]
    rw [← Int.cast_natCast, fundamentalDiscriminantChar_natCast_eq_legendreSym _ (by omega),
      show (-8 : ℤ) = -2 * 2 ^ 2 by norm_num, legendreSym.mul,
      legendreSym.sq_one' p (by
        have : ((2 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro h2
          have := Nat.le_of_dvd two_pos h2
          omega
        exact_mod_cast this),
      legendreSym.at_neg_two (by omega), ZMod.χ₈'_nat_eq_if_mod_eight, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    norm_num
  -- the product formula gives `χ_{−8}(a) = 1`
  have hχ8a : χ (-8) h8mem a = 1 := by
    have hprod := GrossGenus.prod_genusCharClassGroup_singleton_eq_one hD_neg hD a
    let f : ℤ → ℤˣ := fun P ↦ if h : P ∈ GrossGenus.primeDiscrsOf hD then χ P h a else 1
    have hf : ∀ P (h : P ∈ GrossGenus.primeDiscrsOf hD), f P = χ P h a := fun P h ↦
      dite_eq_left h
    have hprod' : ∏ P ∈ GrossGenus.primeDiscrsOf hD, f P = 1 := by
      rw [← Finset.prod_coe_sort]
      refine (Finset.prod_congr rfl fun P _ ↦ ?_).trans hprod
      exact hf P P.2
    have hpq' : (p : ℤ) ≠ q := by exact_mod_cast hpq
    rw [hset, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simpa using hpq'), Finset.prod_singleton] at hprod'
    rw [hf _ h8mem, hf _ hpmem, hf _ hqmem, hχa hp hp8 hpmem, hχa hq hq8 hqmem] at hprod'
    simpa using hprod'
  -- `a`, `b`, `ab` are not squares
  have hnsq : ∀ (P : ℤ) (hP : P ∈ GrossGenus.primeDiscrsOf hD) (g : G), χ P hP g = -1 →
      ¬ IsSquare g := by
    intro P hP g hg hsq
    have := (GrossGenusTheory.isSquare_iff_forall_genusChar_eq_one hD_neg hD g).mp hsq P hP
    have h' : χ P hP g = 1 := this
    rw [hg] at h'
    exact absurd (congrArg (fun u : ℤˣ ↦ (u : ℤ)) h') (by norm_num)
  have hna : ¬ IsSquare a := hnsq _ hpmem a (hχa hp hp8 hpmem)
  have hnb : ¬ IsSquare b := hnsq _ h8mem b hχ8b
  have hnab : ¬ IsSquare (a * b) := hnsq _ h8mem (a * b) (by rw [map_mul, hχ8a, hχ8b, one_mul])
  have hne1 : ∀ g : G, ¬ IsSquare g → g ≠ 1 := fun g hg h ↦ hg (h ▸ ⟨1, (mul_one 1).symm⟩)
  -- `1, a, b, ab` are the classes of order dividing `2`
  have h4 : (Finset.univ.filter (fun g : G ↦ g * g = 1)).card = 4 := by
    have h := GrossGenusTheory.card_clK_two_torsion hD_neg hD
    have h3 : (GrossGenus.primeDiscrsOf hD).card = 3 := by
      rw [hset]
      have hpq' : (p : ℤ) ≠ q := by exact_mod_cast hpq
      exact Finset.card_eq_three.mpr ⟨-8, p, q, by omega, by omega, hpq', rfl⟩
    rw [h3] at h
    convert h
  have hS : (Finset.univ.filter (fun g : G ↦ g * g = 1)) = {1, a, b, a * b} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hg with rfl | rfl | rfl | rfl
      · exact mul_one 1
      · exact ha2
      · exact hb2
      · rw [mul_mul_mul_comm, ha2, hb2, mul_one]
    · rw [h4]
      have hab : a ≠ b := fun h ↦ hne1 _ hnab (by rw [h, hb2])
      have ha_ab : a ≠ a * b := fun h ↦ hne1 _ hnb (by
        have := congrArg (a⁻¹ * ·) h
        simpa using this.symm)
      have hb_ab : b ≠ a * b := fun h ↦ hne1 _ hna (by
        have := congrArg (· * b⁻¹) h
        simpa using this.symm)
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(hne1 _ hna).symm, (hne1 _ hnb).symm, (hne1 _ hnab).symm⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hab, ha_ab⟩),
        Finset.card_pair hb_ab]
  refine card_mod_eight_eq_four_of_twoTorsion h4 fun g hg hsq ↦ ?_
  have hmem : g ∈ Finset.univ.filter (fun g : G ↦ g * g = 1) := by simpa using hg
  rw [hS] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hsq hna
  · exact absurd hsq hnb
  · exact absurd hsq hnab

/-! ### Gauss: `r₃(N) = 12 h(−4N)` -/

/-- **Gauss's theorem on three squares** for squarefree `N ≡ 1, 2 (mod 4)`, `N > 1`:
`r₃(N) = 12 h(−4N)`, the class number of `ℚ(√−N)`. -/
theorem card_vec3_eq_twelve_mul_classNumber {N : ℕ} (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2)
    {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (hD : D = -(4 * N : ℤ))
    (hD_fund : Int.IsFundamentalDiscr D) :
    (TunnellClasses.vec3 N).card = 12 * NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  have hf : Int.IsFundamentalDiscr (-((4 * N : ℕ) : ℤ)) := by
    have : (-((4 * N : ℕ) : ℤ)) = D := by rw [hD]; push_cast; ring
    rw [this]; exact hD_fund
  have : Fact (¬ IsSquare D) := ⟨fun h ↦ by
    have h0 := h.nonneg
    omega⟩
  have hgauss := TauTrack.S73.LegendreThreeSquares.gauss' N
  rw [TauCeti.hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two hN4,
    TauTrack.S73.HurwitzEichler.hurwitzClassNumber_of_fundamental (n := 4 * N) (by omega) hf]
    at hgauss
  have hif : (if 4 * N = 3 then 6 else if 4 * N = 4 then 4 else 2 : ℚ) = 2 := by
    split_ifs with h3 h4 <;> first | rfl | omega
  rw [hif] at hgauss
  have hK2 : Module.finrank ℚ (QuadraticAlgebra ℚ ((D : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : NumberField.discr (QuadraticAlgebra ℚ ((D : ℤ) : ℚ) 0) = -((4 * N : ℕ) : ℤ) := by
    rw [QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund, hD]; push_cast; ring
  have hcl := TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq
    hK2 hdiscr
  have h1 : ((TunnellClasses.vec3 N).card : ℚ) =
      12 * (TauCeti.primitiveReducedForms (4 * N)).card := by
    rw [TunnellClasses.card_vec3_eq_r3, hgauss]; ring
  rw [hcl]
  exact_mod_cast h1

/-- **`r₃(2pq) ≡ 48 (mod 96)`** for distinct primes `p ≡ q ≡ 5 (mod 8)`. -/
theorem card_vec3_two_mul_mod_ninetysix {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) :
    (TunnellClasses.vec3 (2 * p * q)).card % 96 = 48 := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hsq : Squarefree (2 * p * q) := by
    rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
    refine ⟨Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes Nat.prime_two hq).mpr (by omega),
      (Nat.coprime_primes hp hq).mpr hpq⟩,
      ⟨(Nat.coprime_primes Nat.prime_two hp).mpr (by omega), Nat.prime_two.squarefree,
        hp.squarefree⟩, hq.squarefree⟩
  have hN4 : (2 * p * q) % 4 = 2 := by
    rw [Nat.mul_mod, Nat.mul_mod 2]
    have : p % 4 = 1 := by omega
    have : q % 4 = 1 := by omega
    simp [*]
  set D : ℤ := -(4 * (2 * p * q : ℕ) : ℤ) with hD
  have hD_fund : Int.IsFundamentalDiscr D := isFundamentalDiscr_neg_four_mul_of_mod_four hsq hN4
  have hD_neg : D < 0 := by
    have : 0 < 2 * p * q := by positivity
    omega
  have : Fact (¬ IsSquare (D : ℚ)) := ⟨fun h ↦ by
    have h0 := h.nonneg
    have : (D : ℚ) < 0 := by exact_mod_cast hD_neg
    linarith⟩
  have : NeZero D.natAbs := ⟨by omega⟩
  have hc := card_vec3_eq_twelve_mul_classNumber (N := 2 * p * q) (by nlinarith) (Or.inr hN4) hD
    hD_fund
  have h8 := card_classGroup_mod_eight_of_primes_five_mod_eight hp hq hp8 hq8 hpq hD_fund
    (by rw [hD]; push_cast; ring)
  rw [hc]
  have : NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) % 8 = 4 := h8
  omega

end TauTrack.CongruentDescent
