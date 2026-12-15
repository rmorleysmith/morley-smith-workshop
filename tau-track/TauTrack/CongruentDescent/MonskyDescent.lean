/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.FullDescent
import TauTrack.CongruentDescent.MonskyRows
import TauTrack.CongruentDescent.CongruentRank
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.GroupTheory.Index.NSmul

/-!
# Monsky's bound on the 2-Selmer group of `E_n`

Let `n = ∏ p_i` (`even = false`) or `n = 2 ∏ p_i` (`even = true`) with distinct odd primes `p_i`,
and let `M_n = monskyMatrix ps even`, a `2k × 2k` matrix over `𝔽₂`. This module proves Monsky's
bound for the full 2-Selmer group of `E_n : y² = x³ - n² x` (Monsky, appendix to Heath-Brown,
Invent. Math. 118 (1994), recalled):

* `natCard_selmerGroup_le`: `#Sel₂(E_n) ≤ 4 · #ker M_n`, for every choice `τ` of embeddings of
  separable closures;
* `natCard_selmerGroup_le_pow`: `#Sel₂(E_n) ≤ 2^(2 + corank M_n)`.

The proof is the full 2-descent of `FullDescent.lean`. A Selmer class `c` has three squarefree
coordinates, the square classes of `x`, `x - n`, `x + n`. Adding the Kummer class of one of the
four rational points of order dividing two (`torsionPt`) normalises two of them: for odd `n`,
`x + n` becomes odd and `x - n` positive; for even `n`, `x` and `x + n` become odd. The local
conditions at `∞` and `2` then make both normalised coordinates odd, with `x + n > 0`, and, for
even `n`, `x ≡ 1 (mod 4)`; at the primes `p ∤ 2n` their valuations are even, so they are products
`± ∏ p_j^{X_j}`, `∏ p_j^{Y_j}`; at the primes `p_i` the vector `(X, Y)` is killed by `M_n`
(`MonskyRows.lean`). The map `c ↦ (torsion point, (X, Y))` is injective, since two coordinates
determine the class.

With `det M_n ≠ 0` the bound is `#Sel₂ ≤ 4 = #E_n(ℚ)[2]`, so the Kummer map
`E_n(ℚ)/2E_n(ℚ) → Sel₂` is bijective. This gives **Monsky's criterion**:

* `monsky_finrank_eq_zero`: `E_n(ℚ)` has rank `0`;
* `monsky_not_isCongruentNumber`: `n` is not a congruent number;
* `monsky_sha_two`: `Ш(E_n/ℚ)[2] = 0`;
* `monsky_criterion`: the three together.
-/

open WeierstrassCurve WeierstrassCurve.Affine Module Matrix
open TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.GrossZagier.TunnellCongruentNumber

namespace TauTrack.CongruentDescent

/-! ### The parity of the `2`-adic valuation and the sign -/

/-- The parity of `v₂(N)`. -/
noncomputable def v2 (N : ℤ) : ZMod 2 := (padicValInt 2 N : ZMod 2)

theorem v2_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : v2 (a * b) = v2 a + v2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [v2, padicValInt.mul ha hb, Nat.cast_add]

theorem v2_eq {N N' : ℤ} {k : ℕ} (h : N = 2 ^ k * N') (hN' : Odd N') : v2 N = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [v2, padicValInt_eq_of_eq (p := 2) (by exact_mod_cast h) (not_two_dvd_of_odd hN')]

theorem v2_eq_of_sqEq {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : SqEq (a : ℚ) (b : ℚ)) :
    v2 a = v2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h' := h.map (Rat.castHom ℚ_[2])
  simp only [map_intCast] at h'
  exact congrArg Prod.fst (lam_eq_of_sqEq ha hb h')

theorem padicValInt_two_eq_zero_of_odd {N : ℤ} (h : Odd N) : padicValInt 2 N = 0 :=
  padicValInt.eq_zero_of_not_dvd (not_two_dvd_of_odd h)

theorem odd_of_padicValInt_two_eq_zero {N : ℤ} (hN : N ≠ 0) (h : padicValInt 2 N = 0) : Odd N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hodd
  rw [Int.not_odd_iff_even, even_iff_two_dvd] at hodd
  rcases (padicValInt_dvd_iff (p := 2) 1 N).mp (by simpa using hodd) with h0 | h1
  · exact hN h0
  · omega

/-- **A squarefree integer is odd exactly when `v₂` is even.** -/
theorem odd_iff_v2_eq_zero {N : ℤ} (hsq : Squarefree N) : Odd N ↔ v2 N = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := padicValInt_le_one_of_squarefree (p := 2) hsq
  constructor
  · intro h
    rw [v2, padicValInt_two_eq_zero_of_odd h, Nat.cast_zero]
  · intro h
    unfold v2 at h
    refine odd_of_padicValInt_two_eq_zero hsq.ne_zero ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h0
    · exact h0
    · rw [h0, Nat.cast_one] at h
      exact absurd h one_ne_zero

theorem SqEq.pos_iff {a b : ℚ} (h : SqEq a b) : 0 < a ↔ 0 < b := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_pos_iff_of_pos_right (by positivity)

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### The rational points of order dividing two -/

section Torsion

variable (n : ℕ) [NeZero n]

/-- The rational points `O`, `(0, 0)`, `(n, 0)`, `(-n, 0)` of order dividing two. -/
noncomputable def torsionPt : Option (Fin 3) → (congruentCurve n).toAffine.Point
  | none => 0
  | some i => .some _ _ (nonsingular_rootE_rat n i)

/-- The units `x - e_j` of the points of order dividing two (`3e² - n²` at `x = e_j`). -/
def torsionUnit : Option (Fin 3) → Fin 3 → ℤ
  | none => fun _ ↦ 1
  | some i => (![![-(n : ℤ) ^ 2, -(n : ℤ), n], ![(n : ℤ), 2 * (n : ℤ) ^ 2, 2 * n],
      ![-(n : ℤ), -2 * n, 2 * (n : ℤ) ^ 2]] : Fin 3 → Fin 3 → ℤ) i

theorem coe_congruentUnit_torsionPt (t : Option (Fin 3)) (j : Fin 3) :
    (congruentUnit n j (torsionPt n t) : ℚ) = torsionUnit n t j := by
  cases t with
  | none => simp [torsionPt, torsionUnit, congruentUnit, twoDescentUnit_zero]
  | some i =>
    have hN : ((n : ℤ) : ℚ) ≠ 0 := intCast_n_ne_zero_of_ratAlgebra n ℚ
    by_cases hij : i = j
    · subst hij
      rw [torsionPt, congruentUnit, coe_twoDescentUnit_some_of_eq _ _ _ _ rfl,
        (isCongruentModel_congruentCurve n).neg_polynomialX_evalEval]
      fin_cases i <;> simp [rootE, torsionUnit] <;> ring
    · rw [torsionPt, congruentUnit, coe_twoDescentUnit_some_of_ne _ _ _ _
        (fun h ↦ hij (rootE_injective hN two_ne_zero h))]
      fin_cases i <;> fin_cases j <;> simp [rootE, torsionUnit] at hij ⊢ <;> ring

theorem torsionUnit_ne_zero (t : Option (Fin 3)) (j : Fin 3) : torsionUnit n t j ≠ 0 := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  cases t with
  | none => simp [torsionUnit]
  | some i => fin_cases i <;> fin_cases j <;> simp [torsionUnit, NeZero.ne n]

/-- The class `c + κ(Q_t)`. -/
noncomputable abbrev addTorsion (c : H1 (AbsoluteGaloisGroup ℚ) ((congruentCurve n).TorsionCoeff 2))
    (t : Option (Fin 3)) : H1 (AbsoluteGaloisGroup ℚ) ((congruentCurve n).TorsionCoeff 2) :=
  c + (congruentCurve n).kummerMap 2 isUnit_two_rat (torsionPt n t)

theorem sqEq_selCoord_addTorsion (j : Fin 3) (c) (t : Option (Fin 3)) :
    SqEq ((selCoord n j (addTorsion n c t) : ℤ) : ℚ)
      ((selCoord n j c * torsionUnit n t j : ℤ) : ℚ) := by
  have := sqEq_selCoord_add_kummerMap n j c (torsionPt n t)
  rwa [coe_congruentUnit_torsionPt, ← Int.cast_mul] at this

theorem odd_selCoord_addTorsion_iff (j : Fin 3) (c) (t : Option (Fin 3)) :
    Odd (selCoord n j (addTorsion n c t)) ↔ v2 (selCoord n j c) + v2 (torsionUnit n t j) = 0 := by
  rw [odd_iff_v2_eq_zero (squarefree_selCoord n j _),
    v2_eq_of_sqEq (selCoord_ne_zero n j _)
      (mul_ne_zero (selCoord_ne_zero n j c) (torsionUnit_ne_zero n t j))
      (sqEq_selCoord_addTorsion n j c t),
    v2_mul (selCoord_ne_zero n j c) (torsionUnit_ne_zero n t j)]

theorem pos_selCoord_addTorsion_iff (j : Fin 3) (c) (t : Option (Fin 3)) :
    0 < selCoord n j (addTorsion n c t) ↔ 0 < selCoord n j c * torsionUnit n t j := by
  have := (sqEq_selCoord_addTorsion n j c t).pos_iff
  exact_mod_cast this

theorem addTorsion_mem_selmerGroup
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    {c} (hc : c ∈ (congruentCurve n).selmerGroup τ 2) (t : Option (Fin 3)) :
    addTorsion n c t ∈ (congruentCurve n).selmerGroup τ 2 :=
  add_mem hc ((congruentCurve n).kummerMap_mem_selmerGroup τ isUnit_two_rat _)

/-- **Normalisation for odd `n`**: one of the four points makes `x + n` odd and `x - n`
positive. -/
theorem exists_addTorsion_odd (hn : Odd (n : ℤ)) (c) :
    ∃ t, Odd (selCoord n 2 (addTorsion n c t)) ∧ 0 < selCoord n 1 (addTorsion n c t) := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have v1 : v2 (n : ℤ) = 0 := by rw [v2_eq (k := 0) (by ring) hn]; rfl
  have v2n : v2 (2 * (n : ℤ)) = 1 := by rw [v2_eq (k := 1) (by ring) hn]; rfl
  have v2nn : v2 (2 * (n : ℤ) ^ 2) = 1 := by
    rw [v2_eq (k := 1) (N' := (n : ℤ) ^ 2) (by ring) hn.pow]; rfl
  have v11 : v2 1 = 0 := by rw [v2_eq (k := 0) (by ring) odd_one]; rfl
  have u0 : torsionUnit n none 2 = 1 := rfl
  have u0' : torsionUnit n none 1 = 1 := rfl
  have u1 : torsionUnit n (some 0) 2 = n := rfl
  have u1' : torsionUnit n (some 0) 1 = -(n : ℤ) := rfl
  have u2 : torsionUnit n (some 1) 2 = 2 * n := rfl
  have u2' : torsionUnit n (some 1) 1 = 2 * (n : ℤ) ^ 2 := rfl
  have u3 : torsionUnit n (some 2) 2 = 2 * (n : ℤ) ^ 2 := rfl
  have u3' : torsionUnit n (some 2) 1 = -2 * (n : ℤ) := rfl
  simp only [odd_selCoord_addTorsion_iff, pos_selCoord_addTorsion_iff]
  have hB := selCoord_ne_zero n 1 c
  rcases zmod2_cases (v2 (selCoord n 2 c)) with hA | hA <;>
    rcases lt_or_gt_of_ne hB with hB | hB
  · refine ⟨some 0, ?_, ?_⟩
    · rw [u1, hA, v1, add_zero]
    · rw [u1']
      nlinarith
  · refine ⟨none, ?_, ?_⟩
    · rw [u0, hA, v11, add_zero]
    · rw [u0', mul_one]
      exact hB
  · refine ⟨some 2, ?_, ?_⟩
    · rw [u3, hA, v2nn, zmod2_one_add_one]
    · rw [u3']
      nlinarith
  · refine ⟨some 1, ?_, ?_⟩
    · rw [u2, hA, v2n, zmod2_one_add_one]
    · rw [u2']
      positivity

/-- **Normalisation for even `n = 2m`**: one of the four points makes `x` and `x + n` odd. -/
theorem exists_addTorsion_even {m : ℤ} (hm : Odd m) (hnm : (n : ℤ) = 2 * m) (c) :
    ∃ t, Odd (selCoord n 0 (addTorsion n c t)) ∧ Odd (selCoord n 2 (addTorsion n c t)) := by
  have w0 : v2 1 = 0 := by rw [v2_eq (k := 0) (by ring) odd_one]; rfl
  have w1 : v2 (-(n : ℤ) ^ 2) = 0 := by
    rw [v2_eq (k := 2) (N' := -m ^ 2) (by rw [hnm]; ring) hm.pow.neg]; rfl
  have w2 : v2 (n : ℤ) = 1 := by rw [v2_eq (k := 1) hnm hm]; rfl
  have w3 : v2 (-(n : ℤ)) = 1 := by rw [v2_eq (k := 1) (N' := -m) (by rw [hnm]; ring) hm.neg]; rfl
  have w4 : v2 (2 * (n : ℤ)) = 0 := by
    rw [v2_eq (k := 2) (N' := m) (by rw [hnm]; ring) hm]; rfl
  have w5 : v2 (2 * (n : ℤ) ^ 2) = 1 := by
    rw [v2_eq (k := 3) (N' := m ^ 2) (by rw [hnm]; ring) hm.pow]; rfl
  have u00 : torsionUnit n none 0 = 1 := rfl
  have u02 : torsionUnit n none 2 = 1 := rfl
  have u10 : torsionUnit n (some 0) 0 = -(n : ℤ) ^ 2 := rfl
  have u12 : torsionUnit n (some 0) 2 = n := rfl
  have u20 : torsionUnit n (some 1) 0 = n := rfl
  have u22 : torsionUnit n (some 1) 2 = 2 * n := rfl
  have u30 : torsionUnit n (some 2) 0 = -(n : ℤ) := rfl
  have u32 : torsionUnit n (some 2) 2 = 2 * (n : ℤ) ^ 2 := rfl
  simp only [odd_selCoord_addTorsion_iff]
  rcases zmod2_cases (v2 (selCoord n 0 c)) with h0 | h0 <;>
    rcases zmod2_cases (v2 (selCoord n 2 c)) with h2 | h2
  · exact ⟨none, by rw [u00, h0, w0, add_zero], by rw [u02, h2, w0, add_zero]⟩
  · exact ⟨some 0, by rw [u10, h0, w1, add_zero], by rw [u12, h2, w2, zmod2_one_add_one]⟩
  · exact ⟨some 1, by rw [u20, h0, w2, zmod2_one_add_one], by rw [u22, h2, w4, add_zero]⟩
  · exact ⟨some 2, by rw [u30, h0, w3, zmod2_one_add_one],
      by rw [u32, h2, w5, zmod2_one_add_one]⟩

end Torsion

/-! ### Normalised Selmer classes -/

section Normalised

variable {k : ℕ} {ps : Fin k → ℕ}

/-- The parities `v_{p_j}(N) mod 2`. -/
noncomputable def coordVec (ps : Fin k → ℕ) (N : ℤ) : Fin k → ZMod 2 :=
  fun j ↦ (padicValInt (ps j) N : ZMod 2)

theorem coordVec_neg (N : ℤ) : coordVec ps (-N) = coordVec ps N := by
  funext j
  simp [coordVec, padicValInt, Int.natAbs_neg]

theorem monskyN_pos (hps : OddPrimes ps) (even : Bool) : 0 < monskyN ps even := by
  rw [monskyN]
  refine Nat.mul_pos (by split_ifs <;> norm_num) ?_
  exact Finset.prod_pos fun j _ ↦ (hps.prime j).pos

theorem odd_prod_ps (hps : OddPrimes ps) : Odd (∏ j, (ps j : ℤ)) :=
  Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun j _ ↦ by
    exact_mod_cast (hps.prime j).odd_of_ne_two (hps.ne_two j)

theorem monskyN_false_eq (ps : Fin k → ℕ) : (monskyN ps false : ℤ) = ∏ j, (ps j : ℤ) := by
  rw [monskyN_false]
  push_cast
  rfl

theorem monskyN_true_eq (ps : Fin k → ℕ) : (monskyN ps true : ℤ) = 2 * ∏ j, (ps j : ℤ) := by
  rw [monskyN_true]
  push_cast
  rfl

/-- An odd prime dividing `n` is one of the `p_j`. -/
theorem exists_eq_of_dvd_monskyN (hps : OddPrimes ps) (even : Bool) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (h : (p : ℤ) ∣ (monskyN ps even : ℤ)) : ∃ j, ps j = p := by
  have h' : p ∣ monskyN ps even := Int.natCast_dvd_natCast.mp h
  rw [monskyN] at h'
  rcases hp.prime.dvd_mul.mp h' with hc | hc
  · exfalso
    split_ifs at hc
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hc)
    · exact hp.one_lt.ne' (Nat.dvd_one.mp hc)
  · obtain ⟨j, -, hj⟩ := hp.prime.exists_mem_finset_dvd hc
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq hp (hps.prime j)).mp hj).symm⟩

/-- **The coordinates of a Selmer class are supported on `2n`**: an odd prime dividing a
coordinate divides `n`, hence is one of the `p_j`. -/
theorem exists_eq_of_dvd_selCoord (hps : OddPrimes ps) (even : Bool) [NeZero (monskyN ps even)]
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    {c} (hc : c ∈ (congruentCurve (monskyN ps even)).selmerGroup τ 2) (i : Fin 3)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : (p : ℤ) ∣ selCoord (monskyN ps even) i c) :
    ∃ j, ps j = p := by
  have : Fact p.Prime := ⟨hp⟩
  refine exists_eq_of_dvd_monskyN hps even hp hp2 ?_
  by_contra hpn
  have hev := even_padicValInt_of_localTriple hp2 hpn
    (localTriple_padic_of_mem_selmerGroup _ τ hc p)
  have hle := padicValInt_le_one_of_squarefree (p := p) (squarefree_selCoord _ i c)
  have hpos : 1 ≤ padicValInt p (selCoord (monskyN ps even) i c) := by
    rcases (padicValInt_dvd_iff (p := p) 1 _).mp (by simpa using hdvd) with h0 | h1
    · exact absurd h0 (selCoord_ne_zero _ i c)
    · exact h1
  have hev' : Even (padicValInt p (selCoord (monskyN ps even) i c)) := by
    fin_cases i
    · exact hev.1
    · exact hev.2.1
    · exact hev.2.2
  obtain ⟨r, hr⟩ := hev'
  omega

theorem primes_of_odd_selCoord (hps : OddPrimes ps) (even : Bool) [NeZero (monskyN ps even)]
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    {c} (hc : c ∈ (congruentCurve (monskyN ps even)).selmerGroup τ 2) (i : Fin 3)
    (hodd : Odd (selCoord (monskyN ps even) i c)) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ selCoord (monskyN ps even) i c → ∃ j, ps j = p := by
  intro p hp hdvd
  refine exists_eq_of_dvd_selCoord hps even τ hc i hp ?_ hdvd
  rintro rfl
  exact not_two_dvd_of_odd hodd hdvd

/-- **Odd `n`, normalised classes**: if `x + n` is odd and `x - n` positive, both coordinates are
products `∏ p_j^{X_j}`, `∏ p_j^{Y_j}`, and `M_n (X, Y) = 0`. -/
theorem monskyRows_odd (hps : OddPrimes ps) [NeZero (monskyN ps false)]
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    {c} (hc : c ∈ (congruentCurve (monskyN ps false)).selmerGroup τ 2)
    (hA : Odd (selCoord (monskyN ps false) 2 c)) (hB : 0 < selCoord (monskyN ps false) 1 c) :
    selCoord (monskyN ps false) 2 c =
        primeProd ps (coordVec ps (selCoord (monskyN ps false) 2 c)) ∧
      selCoord (monskyN ps false) 1 c =
        primeProd ps (coordVec ps (selCoord (monskyN ps false) 1 c)) ∧
      monskyMatrix ps false *ᵥ Sum.elim (coordVec ps (selCoord (monskyN ps false) 2 c))
        (coordVec ps (selCoord (monskyN ps false) 1 c)) = 0 := by
  have hnodd : Odd (monskyN ps false : ℤ) := by rw [monskyN_false_eq]; exact odd_prod_ps hps
  have hpos : (0 : ℤ) < monskyN ps false := by exact_mod_cast monskyN_pos hps false
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hApos : 0 < selCoord (monskyN ps false) 2 c :=
    pos_of_localTriple_real hpos (localTriple_real_of_mem_selmerGroup _ τ hc)
  have hBodd : Odd (selCoord (monskyN ps false) 1 c) := by
    have h := even_padicValInt_add_of_localTriple_two hnodd
      (localTriple_padic_of_mem_selmerGroup _ τ hc 2)
    rw [padicValInt_two_eq_zero_of_odd hA, add_zero] at h
    have hle := padicValInt_le_one_of_squarefree (p := 2) (squarefree_selCoord _ 1 c)
    obtain ⟨r, hr⟩ := h
    exact odd_of_padicValInt_two_eq_zero (selCoord_ne_zero _ 1 c) (by omega)
  have hAeq : selCoord (monskyN ps false) 2 c =
      primeProd ps (coordVec ps (selCoord (monskyN ps false) 2 c)) :=
    eq_primeProd hps hApos (squarefree_selCoord _ 2 c)
      (primes_of_odd_selCoord hps false τ hc 2 hA)
  have hBeq : selCoord (monskyN ps false) 1 c =
      primeProd ps (coordVec ps (selCoord (monskyN ps false) 1 c)) :=
    eq_primeProd hps hB (squarefree_selCoord _ 1 c)
      (primes_of_odd_selCoord hps false τ hc 1 hBodd)
  refine ⟨hAeq, hBeq, monskyMatrix_false_mulVec_eq_zero hps _ _ fun i ↦ ?_⟩
  have : Fact (ps i).Prime := ⟨hps.prime i⟩
  have h := lam_of_localTriple (hps.ne_two i) (padicValInt_monskyN hps false i)
    (localTriple_padic_of_mem_selmerGroup _ τ hc (ps i))
  rw [← hAeq, ← hBeq]
  rcases h with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

/-- **Even `n`, normalised classes**: if `x` and `x + n` are odd, then `x = σ ∏ p_j^{X_j}` with
`σ = ±1` and `x ≡ 1 (mod 4)`, `x + n = ∏ p_j^{Y_j}`, and `M_n (X, Y) = 0`. -/
theorem monskyRows_even (hps : OddPrimes ps) [NeZero (monskyN ps true)]
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    {c} (hc : c ∈ (congruentCurve (monskyN ps true)).selmerGroup τ 2)
    (hA₀ : Odd (selCoord (monskyN ps true) 0 c)) (hA₂ : Odd (selCoord (monskyN ps true) 2 c)) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      selCoord (monskyN ps true) 0 c =
        σ * primeProd ps (coordVec ps (selCoord (monskyN ps true) 0 c)) ∧
      selCoord (monskyN ps true) 0 c % 4 = 1 ∧
      selCoord (monskyN ps true) 2 c =
        primeProd ps (coordVec ps (selCoord (monskyN ps true) 2 c)) ∧
      monskyMatrix ps true *ᵥ Sum.elim (coordVec ps (selCoord (monskyN ps true) 0 c))
        (coordVec ps (selCoord (monskyN ps true) 2 c)) = 0 := by
  have hm : Odd (∏ j, (ps j : ℤ)) := odd_prod_ps hps
  have hnm : (monskyN ps true : ℤ) = 2 * ∏ j, (ps j : ℤ) := monskyN_true_eq ps
  have hpos : (0 : ℤ) < monskyN ps true := by exact_mod_cast monskyN_pos hps true
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA₂pos : 0 < selCoord (monskyN ps true) 2 c :=
    pos_of_localTriple_real hpos (localTriple_real_of_mem_selmerGroup _ τ hc)
  have h4 : selCoord (monskyN ps true) 0 c % 4 = 1 := emod_four_of_localTriple_two hnm hm
    (localTriple_padic_of_mem_selmerGroup _ τ hc 2) hA₀ hA₂
  have hA₂eq : selCoord (monskyN ps true) 2 c =
      primeProd ps (coordVec ps (selCoord (monskyN ps true) 2 c)) :=
    eq_primeProd hps hA₂pos (squarefree_selCoord _ 2 c)
      (primes_of_odd_selCoord hps true τ hc 2 hA₂)
  have hσ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ selCoord (monskyN ps true) 0 c =
      σ * primeProd ps (coordVec ps (selCoord (monskyN ps true) 0 c)) := by
    have hprime := primes_of_odd_selCoord hps true τ hc 0 hA₀
    rcases lt_or_gt_of_ne (selCoord_ne_zero _ 0 c) with hneg | hpos'
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h : -selCoord (monskyN ps true) 0 c =
          primeProd ps (coordVec ps (-selCoord (monskyN ps true) 0 c)) :=
        eq_primeProd hps (neg_pos.mpr hneg)
          (fun x hx ↦ squarefree_selCoord _ 0 c x (dvd_neg.mp hx))
          (fun p hp hd ↦ hprime p hp (dvd_neg.mp hd))
      rw [coordVec_neg] at h
      linarith
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_mul]
      exact eq_primeProd hps hpos' (squarefree_selCoord _ 0 c) hprime
  obtain ⟨σ, hσ, hA₀eq⟩ := hσ
  refine ⟨σ, hσ, hA₀eq, h4, hA₂eq, ?_⟩
  refine monskyMatrix_true_mulVec_eq_zero hps _ _ hσ (by rw [← hA₀eq]; exact h4) fun i ↦ ?_
  have : Fact (ps i).Prime := ⟨hps.prime i⟩
  have h := lam_of_localTriple (hps.ne_two i) (padicValInt_monskyN hps true i)
    (localTriple_padic_of_mem_selmerGroup _ τ hc (ps i))
  rw [← hA₀eq, ← hA₂eq]
  rcases h with ⟨h0, -, h2⟩ | ⟨h0, -, h2⟩ | ⟨h0, -, h2⟩ | ⟨h0, -, h2⟩
  · exact Or.inl ⟨h0, h2⟩
  · exact Or.inr (Or.inl ⟨h0, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h2⟩))

end Normalised

/-! ### The bound -/

section Bound

variable {k : ℕ} {ps : Fin k → ℕ}

/-- The kernel of `M_n`. -/
abbrev monskyKer (ps : Fin k → ℕ) (even : Bool) : Type :=
  {v : Fin k ⊕ Fin k → ZMod 2 // monskyMatrix ps even *ᵥ v = 0}

theorem natCard_option_prod (α : Type*) :
    Nat.card (Option (Fin 3) × α) = 4 * Nat.card α := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Option (Fin 3))]
  simp

theorem injective_odd (hps : OddPrimes ps) [NeZero (monskyN ps false)]
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    ∃ g : (congruentCurve (monskyN ps false)).selmerGroup τ 2 → Option (Fin 3) × monskyKer ps false,
      Function.Injective g := by
  have hnodd : Odd (monskyN ps false : ℤ) := by rw [monskyN_false_eq]; exact odd_prod_ps hps
  have key : ∀ c : (congruentCurve (monskyN ps false)).selmerGroup τ 2, ∃ t : Option (Fin 3),
      ∃ v : monskyKer ps false,
        selCoord (monskyN ps false) 2 (addTorsion _ c t) = primeProd ps (v.1 ∘ Sum.inl) ∧
        selCoord (monskyN ps false) 1 (addTorsion _ c t) = primeProd ps (v.1 ∘ Sum.inr) := by
    intro c
    obtain ⟨t, hA, hB⟩ := exists_addTorsion_odd _ hnodd c
    obtain ⟨hAeq, hBeq, hrow⟩ := monskyRows_odd hps τ
      (addTorsion_mem_selmerGroup _ τ c.2 t) hA hB
    refine ⟨t, ⟨_, hrow⟩, ?_, ?_⟩
    · rw [Sum.elim_comp_inl]
      exact hAeq
    · rw [Sum.elim_comp_inr]
      exact hBeq
  choose t v hv using key
  refine ⟨fun c ↦ (t c, v c), fun c₁ c₂ h ↦ ?_⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨ht, hv'⟩ := h
  have e2 : selCoord (monskyN ps false) 2 (addTorsion _ c₁ (t c₁)) =
      selCoord (monskyN ps false) 2 (addTorsion _ c₂ (t c₁)) := by
    rw [(hv c₁).1, ht, (hv c₂).1, hv']
  have e1 : selCoord (monskyN ps false) 1 (addTorsion _ c₁ (t c₁)) =
      selCoord (monskyN ps false) 1 (addTorsion _ c₂ (t c₁)) := by
    rw [(hv c₁).2, ht, (hv c₂).2, hv']
  have := selCoord_injective _ (by decide : (2 : Fin 3) ≠ 1) e2 e1
  exact Subtype.ext (add_right_cancel this)

theorem injective_even (hps : OddPrimes ps) [NeZero (monskyN ps true)]
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    ∃ g : (congruentCurve (monskyN ps true)).selmerGroup τ 2 → Option (Fin 3) × monskyKer ps true,
      Function.Injective g := by
  have hm : Odd (∏ j, (ps j : ℤ)) := odd_prod_ps hps
  have hnm : (monskyN ps true : ℤ) = 2 * ∏ j, (ps j : ℤ) := monskyN_true_eq ps
  have key : ∀ c : (congruentCurve (monskyN ps true)).selmerGroup τ 2, ∃ t : Option (Fin 3),
      ∃ v : monskyKer ps true, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        selCoord (monskyN ps true) 0 (addTorsion _ c t) = σ * primeProd ps (v.1 ∘ Sum.inl) ∧
        selCoord (monskyN ps true) 0 (addTorsion _ c t) % 4 = 1 ∧
        selCoord (monskyN ps true) 2 (addTorsion _ c t) = primeProd ps (v.1 ∘ Sum.inr) := by
    intro c
    obtain ⟨t, hA₀, hA₂⟩ := exists_addTorsion_even _ hm hnm c
    obtain ⟨σ, hσ, hA₀eq, h4, hA₂eq, hrow⟩ := monskyRows_even hps τ
      (addTorsion_mem_selmerGroup _ τ c.2 t) hA₀ hA₂
    refine ⟨t, ⟨_, hrow⟩, σ, hσ, ?_, h4, ?_⟩
    · rw [Sum.elim_comp_inl]
      exact hA₀eq
    · rw [Sum.elim_comp_inr]
      exact hA₂eq
  choose t v σ hσ hv using key
  refine ⟨fun c ↦ (t c, v c), fun c₁ c₂ h ↦ ?_⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨ht, hv'⟩ := h
  have e2 : selCoord (monskyN ps true) 2 (addTorsion _ c₁ (t c₁)) =
      selCoord (monskyN ps true) 2 (addTorsion _ c₂ (t c₁)) := by
    rw [(hv c₁).2.2, ht, (hv c₂).2.2, hv']
  have e0 : selCoord (monskyN ps true) 0 (addTorsion _ c₁ (t c₁)) =
      selCoord (monskyN ps true) 0 (addTorsion _ c₂ (t c₁)) := by
    have hodd : Odd (primeProd ps ((v c₁).1 ∘ Sum.inl)) := by
      rw [primeProd_eq_natCast]
      exact_mod_cast odd_primeProdNat hps _
    have h₁ := (hv c₁).1
    have h₁' := (hv c₁).2.1
    have h₂ := (hv c₂).1
    have h₂' := (hv c₂).2.1
    rw [← ht, ← hv'] at h₂
    rw [← ht] at h₂'
    generalize selCoord (monskyN ps true) 0 (addTorsion _ c₁ (t c₁)) = A₁ at *
    generalize selCoord (monskyN ps true) 0 (addTorsion _ c₂ (t c₁)) = A₂ at *
    generalize primeProd ps ((v c₁).1 ∘ Sum.inl) = P at *
    obtain ⟨r, hr⟩ := hodd
    rcases hσ c₁ with hs₁ | hs₁ <;> rcases hσ c₂ with hs₂ | hs₂ <;>
      rw [hs₁] at h₁ <;> rw [hs₂] at h₂ <;> omega
  have := selCoord_injective _ (by decide : (0 : Fin 3) ≠ 2) e0 e2
  exact Subtype.ext (add_right_cancel this)

/-- **Monsky's bound**: `#Sel₂(E_n) ≤ 4 · #ker M_n`, and `Sel₂(E_n)` is finite. -/
theorem finite_and_natCard_selmerGroup_le (hps : OddPrimes ps) (even : Bool)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Finite ((congruentCurve (monskyN ps even)).selmerGroup τ 2) ∧
      Nat.card ((congruentCurve (monskyN ps even)).selmerGroup τ 2) ≤
        4 * Nat.card (monskyKer ps even) := by
  have : NeZero (monskyN ps even) := ⟨(monskyN_pos hps even).ne'⟩
  obtain ⟨g, hg⟩ : ∃ g : (congruentCurve (monskyN ps even)).selmerGroup τ 2 →
      Option (Fin 3) × monskyKer ps even, Function.Injective g := by
    cases even
    · exact injective_odd hps τ
    · exact injective_even hps τ
  exact ⟨Finite.of_injective g hg,
    (Nat.card_le_card_of_injective g hg).trans (natCard_option_prod _).le⟩

/-- **Monsky's bound**: `#Sel₂(E_n) ≤ 4 · #ker M_n`, for every choice `τ` of embeddings. -/
theorem natCard_selmerGroup_le (hps : OddPrimes ps) (even : Bool)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card ((congruentCurve (monskyN ps even)).selmerGroup τ 2) ≤
      4 * Nat.card {v : Fin k ⊕ Fin k → ZMod 2 // monskyMatrix ps even *ᵥ v = 0} :=
  (finite_and_natCard_selmerGroup_le hps even τ).2

/-- `#ker M_n = 2^(corank M_n)`. -/
theorem natCard_monskyKer (ps : Fin k → ℕ) (even : Bool) :
    Nat.card {v : Fin k ⊕ Fin k → ZMod 2 // monskyMatrix ps even *ᵥ v = 0} =
      2 ^ monskyCorank ps even := by
  set f := (monskyMatrix ps even).mulVecLin
  have e : {v : Fin k ⊕ Fin k → ZMod 2 // monskyMatrix ps even *ᵥ v = 0} ≃ LinearMap.ker f :=
    Equiv.subtypeEquivRight fun v ↦ by simp [f, LinearMap.mem_ker]
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin] at hrk
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, monskyCorank]
  congr 1
  omega

/-- **Monsky's bound**: `#Sel₂(E_n) ≤ 2^(2 + corank M_n)`. -/
theorem natCard_selmerGroup_le_pow (hps : OddPrimes ps) (even : Bool)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card ((congruentCurve (monskyN ps even)).selmerGroup τ 2) ≤
      2 ^ (2 + monskyCorank ps even) := by
  rw [pow_add, ← natCard_monskyKer]
  exact natCard_selmerGroup_le hps even τ

end Bound

/-! ### Monsky's criterion -/

section Criterion

/-- **A 2-Selmer group of order at most four** forces rank `0` and makes the Kummer map
`E_n(ℚ)/2E_n(ℚ) → Sel₂` bijective: `#E_n(ℚ)/2E_n(ℚ) = 2^r · #E_n(ℚ)[2] ≥ 2^r · 4`. -/
theorem finrank_eq_zero_and_bijective_of_natCard_selmerGroup_le_four {n : ℕ} [NeZero n]
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    [Finite ((congruentCurve n).selmerGroup τ 2)]
    (h : Nat.card ((congruentCurve n).selmerGroup τ 2) ≤ 4) :
    finrank ℤ (congruentCurve n).toAffine.Point = 0 ∧
      Function.Bijective ((congruentCurve n).kummerSelmerMap τ isUnit_two_rat) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set κ := (congruentCurve n).kummerSelmerMap τ isUnit_two_rat
  have hinj : Function.Injective κ := (congruentCurve n).kummerSelmerMap_injective τ _
  have : Finite ((congruentCurve n).toAffine.Point ⧸
      (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).range) :=
    Finite.of_injective κ hinj
  have hcard := Nat.card_le_card_of_injective κ hinj
  have := Affine.fg_point_of_numberField (W := (congruentCurve n).toAffine)
  have hidx := AddSubgroup.index_range_nsmul_of_fg (congruentCurve n).toAffine.Point 2
  have hqpos : 0 < Nat.card ((congruentCurve n).toAffine.Point ⧸
      (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).range) := Nat.card_pos
  rw [AddSubgroup.index] at hidx
  have hker0 : Nat.card (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).ker ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hidx
    omega
  have : Finite (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).ker :=
    Nat.finite_of_card_ne_zero hker0
  have h4 := four_le_natCard_ker_two_congruentCurve hn
  have hr : 2 ^ finrank ℤ (congruentCurve n).toAffine.Point * 4 ≤ 4 := by
    calc 2 ^ finrank ℤ (congruentCurve n).toAffine.Point * 4
        ≤ 2 ^ finrank ℤ (congruentCurve n).toAffine.Point *
          Nat.card (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).ker :=
          Nat.mul_le_mul_left _ h4
      _ = _ := hidx.symm
      _ ≤ _ := hcard
      _ ≤ 4 := h
  have hr0 : finrank ℤ (congruentCurve n).toAffine.Point = 0 := by
    by_contra hne
    have : 2 ≤ 2 ^ finrank ℤ (congruentCurve n).toAffine.Point :=
      Nat.le_self_pow hne 2
    omega
  refine ⟨hr0, hinj.bijective_of_nat_card_le ?_⟩
  rw [hidx, hr0, pow_zero, one_mul]
  exact h.trans h4

variable {k : ℕ} {ps : Fin k → ℕ}

theorem natCard_selmerGroup_le_four (hps : OddPrimes ps) (even : Bool)
    (hdet : (monskyMatrix ps even).det ≠ 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card ((congruentCurve (monskyN ps even)).selmerGroup τ 2) ≤ 4 := by
  have h := natCard_selmerGroup_le_pow hps even τ
  rwa [(monskyCorank_eq_zero_iff ps even).mpr hdet, add_zero] at h

/-- **Monsky's criterion, rank**: if `det M_n ≠ 0`, then `E_n(ℚ)` has rank `0`. -/
theorem monsky_finrank_eq_zero (hps : OddPrimes ps) (even : Bool)
    (hdet : (monskyMatrix ps even).det ≠ 0) :
    finrank ℤ (congruentCurve (monskyN ps even)).toAffine.Point = 0 := by
  have : NeZero (monskyN ps even) := ⟨(monskyN_pos hps even).ne'⟩
  let τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion :=
    fun _ ↦ IsSepClosed.lift
  have := (finite_and_natCard_selmerGroup_le hps even τ).1
  exact (finrank_eq_zero_and_bijective_of_natCard_selmerGroup_le_four τ
    (natCard_selmerGroup_le_four hps even hdet τ)).1

/-- **Monsky's criterion, congruent numbers**: if `det M_n ≠ 0`, then `n` is not a congruent
number. -/
theorem monsky_not_isCongruentNumber (hps : OddPrimes ps) (even : Bool)
    (hdet : (monskyMatrix ps even).det ≠ 0) :
    ¬ IsCongruentNumber (monskyN ps even) := by
  rw [isCongruentNumber_iff_finrank_ne_zero (monskyN_pos hps even), not_not]
  exact monsky_finrank_eq_zero hps even hdet

/-- **Monsky's criterion, `Ш[2]`**, for every choice `τ` of embeddings: if `det M_n ≠ 0`, the
2-torsion of the Shafarevich–Tate group of `E_n` vanishes. -/
theorem monsky_shafarevichTateGroup_two (hps : OddPrimes ps) (even : Bool)
    (hdet : (monskyMatrix ps even).det ≠ 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (c : (congruentCurve (monskyN ps even)).shafarevichTateGroup τ) (hc : 2 • c = 0) :
    c = 0 := by
  have : NeZero (monskyN ps even) := ⟨(monskyN_pos hps even).ne'⟩
  have := (finite_and_natCard_selmerGroup_le hps even τ).1
  have hbij := (finrank_eq_zero_and_bijective_of_natCard_selmerGroup_le_four τ
    (natCard_selmerGroup_le_four hps even hdet τ)).2
  obtain ⟨s, hs⟩ := (congruentCurve (monskyN ps even)).selmerShaMap_surjective τ isUnit_two_rat
    ⟨c, AddSubgroup.torsionBy.nsmul_iff.2 hc⟩
  obtain ⟨x, hx⟩ := hbij.2 s
  have h0 := ((congruentCurve (monskyN ps even)).exact_kummerSelmerMap_selmerShaMap τ
    isUnit_two_rat s).mpr ⟨x, hx⟩
  rw [hs] at h0
  exact congrArg Subtype.val h0

/-- **Monsky's criterion, `Ш[2]`**: if `det M_n ≠ 0`, then `Ш(E_n/ℚ)[2] = 0`. -/
theorem monsky_sha_two (hps : OddPrimes ps) (even : Bool)
    (hdet : (monskyMatrix ps even).det ≠ 0) :
    ∀ c ∈ (congruentCurve (monskyN ps even)).sha, 2 • c = 0 → c = 0 := by
  intro c hc h2
  have key := monsky_shafarevichTateGroup_two hps even hdet (fun _ ↦ IsSepClosed.lift) ⟨c, hc⟩
    (Subtype.ext h2)
  exact congrArg Subtype.val key

/-- **Monsky's criterion**: if `det M_n ≠ 0`, then `E_n(ℚ)` has rank `0`, `n` is not a congruent
number, and `Ш(E_n/ℚ)[2] = 0`. -/
theorem monsky_criterion (hps : OddPrimes ps) (even : Bool)
    (hdet : (monskyMatrix ps even).det ≠ 0) :
    finrank ℤ (congruentCurve (monskyN ps even)).toAffine.Point = 0 ∧
      ¬ IsCongruentNumber (monskyN ps even) ∧
      ∀ c ∈ (congruentCurve (monskyN ps even)).sha, 2 • c = 0 → c = 0 :=
  ⟨monsky_finrank_eq_zero hps even hdet, monsky_not_isCongruentNumber hps even hdet,
    monsky_sha_two hps even hdet⟩

end Criterion

end TauTrack.CongruentDescent
