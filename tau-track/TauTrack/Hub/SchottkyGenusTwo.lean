import TauTrack.Hub.CodeTheta
import TauTrack.Hub.SchottkyAllDegrees

/-!
# `J⁽²⁾ = 0` without a dimension fact: joint weight enumerators

`S47/SchottkyCusp.lean` proves `J⁽²⁾ = 0` from Igusa's `S₈(Γ₂) = 0`. This file proves it with no
hypothesis, from the code structure of the two lattices.

**The lattices as Construction A.** `D_{2k}⁺` (`4 ∣ k`) is Construction A of the binary code

  `d_{2k}⁺ = {(a₁, a₁ + ε, …, a_k, a_k + ε) : a ∈ 𝔽₂ᵏ, Σ aᵢ = 0, ε ∈ 𝔽₂}`

(`dCode`): the map `x_{2i} = (z_{2i} + z_{2i+1})/2`, `x_{2i+1} = (z_{2i} − z_{2i+1})/2` (`pairMap`)
carries the integer vectors reducing into the code bijectively onto `D_{2k}⁺`, with
`x·x' = z·z'/2` (`pairMap_mem_iff`, `paramEquiv`, `form_paramEquiv`). `E₈` is `D₈⁺` by TauCeti's
isometry (`e8Param`).

**The theta series as a joint weight enumerator.** By `CodeTheta.tsum_code_factor`, with one
coordinate carrying the `n` integers of an `n`-tuple of vectors, the theta series of degree `n` is

  `Θ⁽ⁿ⁾(Z) = Σ_{c ∈ (d_{2k}⁺)ⁿ} Π_m Θ[c_m](Z)`,  `Θ[α](Z) = Σ_{p ≡ α (2)} exp(πi pᵀ Z p / 2)`

(`siegelTheta_eq_sum_dCodeTuple`, `theta2`): the joint weight enumerator of the code at the `2ⁿ`
second order theta constants.

**A structural count instead of an enumeration.** The condition `Σ aᵢ = 0` is resolved by the
characters of `(ℤ/2)ⁿ` (`sum_sgn`, `sum_zero_sum_prod`), which turns the enumerator into a sum of
`k`-th powers (`sum_dCodeTuple_eq_powerSum`):

  `2ⁿ Θ⁽ⁿ⁾_{D_{2k}⁺}(Z) = Σ_{e, s ∈ (ℤ/2)ⁿ} Q_{e,s}^k`,
  `Q_{e,s} = Σ_α (−1)^{s·α} Θ[α](Z) Θ[α + e](Z)`

(`two_pow_mul_siegelTheta`, `two_pow_mul_siegelTheta_e8`, `two_pow_mul_siegelTheta_d16`), in
**every** degree `n`. (Remarks, not used and not formalised in general: the `Q_{e,s}` are the
squares of the thetanulls of characteristic `(e, s)`, by the addition formula, and `Q_{e,s} = 0`
identically when `e·s` is odd; in degree two the six vanishing terms are visible in
`powerSum_fin_two`.) Hence

  `4ⁿ J⁽ⁿ⁾(Z) = (Σ Q⁴)² − 2ⁿ Σ Q⁸`  (`four_pow_mul_schottkyForm`),

a polynomial of degree 16 in the second order theta constants, in every degree.

**Genus two.** For `n = 2` the right side is the zero polynomial in the four variables
`X₀₀, X₀₁, X₁₀, X₁₁` (`powerSum_four_sq_fin_two`, by `ring`): the joint weight enumerators of
genus two of `d₈⁺ ⊕ d₈⁺` and `d₁₆⁺` are equal. Therefore

* `schottkyVanishes_two`, `schottky_fin_two_eq_zero`, `schottky_two_eq_zero`: **`J⁽²⁾ = 0`**, with
  no hypothesis; `thetaAgree_two`: `Θ⁽²⁾_{E₈⊕E₈} = Θ⁽²⁾_{D₁₆⁺}` (Witt's identity in degree two);
* `isCusp_schottky_three`: `J⁽³⁾` is a cusp form, with no hypothesis;
* `schottky_three_eq_zero`, `isCusp_schottky_four_of_noCusp`, `exists_cusp_ne_zero_four`,
  `not_noCuspForms_four`, `schottky_deg_eq_zero_iff`: the statements of `S47/SchottkyCusp.lean`
  and `Hub/SchottkyAllDegrees.lean` with the single hypothesis `S₈(Γ₃) = 0`;
* `schottkyForm_E8_D16_two_two`, `schottkyForm_E8_D16_one_two`: `S44`'s product statements with
  no hypothesis.

**Genus three does not follow this way.** For `n = 3` the polynomial `(Σ Q⁴)² − 8 Σ Q⁸` in the
eight variables `X_α` is not zero (471 monomials; `scripts/numerics/schottky_genus2_enumerator.py`,
assertion F): the joint weight enumerators of genus three differ, and `J⁽³⁾ = 0` needs the relation
among the second order theta constants of genus three. So `J⁽³⁾ = 0` keeps its hypothesis
`NoCuspForms (Deg 2) 8` here.

The script `scripts/numerics/schottky_genus2_enumerator.py` asserts, in exact arithmetic, the code
facts, the lattice map, the equality of the biweight enumerators by enumeration of the pairs of
codewords (also for the Hamming code of `Hub/CodeTheta.lean` in place of `d₈⁺`), the structural
count against the enumeration, and the polynomial identity.

Classical: Witt (1941) for the identity in degree two, Igusa and Kneser (1967) in degree three;
theta series of Construction A lattices as joint weight enumerators at second order theta
constants (Runge 1993, 1996; Duke 1993). Citations from memory. No novelty claimed.
-/

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SchottkyGenusTwo

open Complex Matrix TauTrack.Siegel TauTrack.S44 TauTrack.S46 TauTrack.S47 TauCeti
  TauCeti.IntegralLattice TauTrack.Hub.CodeTheta
open scoped Real RealInnerProductSpace

/-! ## Characters of `(ℤ/2)ⁿ` -/

section Characters

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem zmod2_eq (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem bitSgn_zero : bitSgn 0 = 1 := by simp [bitSgn]

theorem bitSgn_one : bitSgn 1 = -1 := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [bitSgn, h]

theorem bitSgn_add (x y : ZMod 2) : bitSgn (x + y) = bitSgn x * bitSgn y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq x with rfl | rfl <;> rcases zmod2_eq y with rfl | rfl <;>
    simp [bitSgn_zero, bitSgn_one, h11]

/-- The character `a ↦ (−1)^{s·a}` of `(ℤ/2)ⁿ`. -/
noncomputable def sgn (s a : n → ZMod 2) : ℂ := bitSgn (∑ i, s i * a i)

theorem sgn_zero_right (s : n → ZMod 2) : sgn s 0 = 1 := by simp [sgn, bitSgn_zero]

theorem sgn_add_right (s a b : n → ZMod 2) : sgn s (a + b) = sgn s a * sgn s b := by
  rw [sgn, sgn, sgn, ← bitSgn_add, ← Finset.sum_add_distrib]
  simp [mul_add]

theorem sgn_add_left (s t a : n → ZMod 2) : sgn (s + t) a = sgn s a * sgn t a := by
  rw [sgn, sgn, sgn, ← bitSgn_add, ← Finset.sum_add_distrib]
  simp [add_mul]

theorem sgn_sum {κ : Type*} (S : Finset κ) (s : n → ZMod 2) (a : κ → n → ZMod 2) :
    sgn s (∑ i ∈ S, a i) = ∏ i ∈ S, sgn s (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn_zero_right]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sgn_add_right, ih]

/-- **Orthogonality of characters.** -/
theorem sum_sgn (v : n → ZMod 2) :
    ∑ s : n → ZMod 2, sgn s v = if v = 0 then (2 : ℂ) ^ Fintype.card n else 0 := by
  split_ifs with hv
  · subst hv
    simp [sgn_zero_right, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have hi1 : v i = 1 := (zmod2_eq (v i)).resolve_left hi
    have hd : sgn (Pi.single i 1) v = -1 := by
      rw [sgn, Finset.sum_eq_single i]
      · simp [hi1, bitSgn_one]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have h := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2) : n → ZMod 2))
      fun s : n → ZMod 2 => sgn s v
    simp only [Equiv.coe_addRight, sgn_add_left, hd, mul_neg, mul_one, Finset.sum_neg_distrib] at h
    exact self_eq_neg.mp h.symm

/-- **A sum over tuples with zero sum is a sum of powers of twisted sums** (finite Fourier
inversion on `(ℤ/2)ⁿ`). -/
theorem sum_zero_sum_prod (k : ℕ) (G : (n → ZMod 2) → ℂ) :
    (2 : ℂ) ^ Fintype.card n *
        ∑ a : Fin k → n → ZMod 2, (if ∑ i, a i = 0 then ∏ i, G (a i) else 0) =
      ∑ s : n → ZMod 2, (∑ α, sgn s α * G α) ^ k := by
  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib, ← sgn_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, sum_sgn]
  split_ifs <;> simp

end Characters

/-! ## The code `d_{2k}⁺` and its joint enumerators -/

section Code

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The code `d_{2k}⁺`**: the words `(a₁, a₁ + ε, …, a_k, a_k + ε)` with `Σ aᵢ = 0`, on the
coordinates `Fin k × Fin 2`. -/
def dCode (k : ℕ) : Finset (Fin k × Fin 2 → ZMod 2) :=
  Finset.univ.filter fun c => (∃ ε : ZMod 2, ∀ i, c (i, 0) + c (i, 1) = ε) ∧ ∑ i, c (i, 0) = 0

theorem mem_dCode {k : ℕ} {c : Fin k × Fin 2 → ZMod 2} :
    c ∈ dCode k ↔ (∃ ε : ZMod 2, ∀ i, c (i, 0) + c (i, 1) = ε) ∧ ∑ i, c (i, 0) = 0 := by
  simp [dCode]

/-- The `n`-tuples of words of `d_{2k}⁺`, read coordinate by coordinate: the index set of the
joint weight enumerator of genus `n`. -/
def dCodeTuple (n : Type*) [Fintype n] [DecidableEq n] (k : ℕ) :
    Finset (Fin k × Fin 2 → n → ZMod 2) :=
  Finset.univ.filter fun c => ∀ g, (fun m => c m g) ∈ dCode k

theorem mem_dCodeTuple {k : ℕ} {c : Fin k × Fin 2 → n → ZMod 2} :
    c ∈ dCodeTuple n k ↔ ∀ g, (fun m => c m g) ∈ dCode k := by
  simp [dCodeTuple]

/-- The word `(a₁, a₁ + e, …, a_k, a_k + e)`. -/
def pairWord {k : ℕ} (x : (n → ZMod 2) × (Fin k → n → ZMod 2)) : Fin k × Fin 2 → n → ZMod 2 :=
  fun m => if m.2 = 0 then x.2 m.1 else x.2 m.1 + x.1

theorem zmod2_add_add (x y : ZMod 2) : x + (x + y) = y := by
  revert x y; decide

/-- **The joint enumerator of `d_{2k}⁺` in genus `n`, summed over the glue vector `e` and the
tuples `a` of zero sum.** -/
theorem sum_dCodeTuple {k : ℕ} [NeZero k] (X : (n → ZMod 2) → ℂ) :
    ∑ c ∈ dCodeTuple n k, ∏ m, X (c m) =
      ∑ e : n → ZMod 2, ∑ a : Fin k → n → ZMod 2,
        (if ∑ i, a i = 0 then ∏ i, X (a i) * X (a i + e) else 0) := by
  rw [← Fintype.sum_prod_type' (f := fun (e : n → ZMod 2) (a : Fin k → n → ZMod 2) =>
    if ∑ i, a i = 0 then ∏ i, X (a i) * X (a i + e) else 0), ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ => pairWord x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [mem_dCodeTuple]
    intro g
    rw [mem_dCode]
    refine ⟨⟨x.1 g, fun i => ?_⟩, ?_⟩
    · simp [pairWord, zmod2_add_add]
    · have h := congrFun hx.2 g
      simpa [pairWord, Finset.sum_apply] using h
  · intro x _ y _ hxy
    have ha : x.2 = y.2 := by
      funext i
      have := congrFun hxy (i, 0)
      simpa [pairWord] using this
    have he : x.1 = y.1 := by
      have := congrFun hxy ((0 : Fin k), 1)
      simpa [pairWord, ha] using this
    exact Prod.ext he ha
  · intro c hc
    rw [mem_dCodeTuple] at hc
    have hc' : ∀ g, ∃ ε : ZMod 2, ∀ i, c (i, 0) g + c (i, 1) g = ε :=
      fun g => (mem_dCode.1 (hc g)).1
    choose e he using hc'
    refine ⟨(e, fun i => c (i, 0)), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext g
      simpa [Finset.sum_apply] using (mem_dCode.1 (hc g)).2
    · funext m
      obtain ⟨i, j⟩ := m
      funext g
      fin_cases j
      · simp [pairWord]
      · simp [pairWord, ← he g i, zmod2_add_add]
  · intro x _
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [pairWord, Fin.prod_univ_two]

/-- **The joint enumerator of `d_{2k}⁺` in genus `n` is a sum of `k`-th powers**:
`2ⁿ W(X) = Σ_{e, s} (Σ_α (−1)^{s·α} X_α X_{α+e})^k`. -/
theorem sum_dCodeTuple_eq_powerSum {k : ℕ} [NeZero k] (X : (n → ZMod 2) → ℂ) :
    (2 : ℂ) ^ Fintype.card n * ∑ c ∈ dCodeTuple n k, ∏ m, X (c m) =
      ∑ e : n → ZMod 2, ∑ s : n → ZMod 2, (∑ α, sgn s α * (X α * X (α + e))) ^ k := by
  rw [sum_dCodeTuple, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => sum_zero_sum_prod k fun α => X α * X (α + e)

end Code

/-! ## The power sums, and the identity of genus two -/

section PowerSum

/-- **The power sum** `Σ_{e, s} (Σ_α (−1)^{s·α} X_α X_{α+e})^k` in the `2ⁿ` variables `X_α`,
`α ∈ (ℤ/2)ⁿ`. At the second order theta constants the inner sums are the squares of the
thetanulls with characteristic `(e, s)`; they vanish identically when `e·s` is odd. -/
noncomputable def powerSum {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
    (X : (n → ZMod 2) → ℂ) : ℂ :=
  ∑ e : n → ZMod 2, ∑ s : n → ZMod 2, (∑ α, sgn s α * (X α * X (α + e))) ^ k

theorem sum_zmod2 (f : ZMod 2 → ℂ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

theorem sum_fin_two_zmod2 (F : (Fin 2 → ZMod 2) → ℂ) :
    ∑ a, F a = F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := by
  rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp F, Fintype.sum_prod_type]
  simp only [sum_zmod2, finTwoArrowEquiv_symm_apply]
  ring

theorem powerSum_fin_two (k : ℕ) (X : (Fin 2 → ZMod 2) → ℂ) :
    powerSum k X =
      (X ![0, 0] ^ 2 + X ![0, 1] ^ 2 + X ![1, 0] ^ 2 + X ![1, 1] ^ 2) ^ k +
      (X ![0, 0] ^ 2 - X ![0, 1] ^ 2 + X ![1, 0] ^ 2 - X ![1, 1] ^ 2) ^ k +
      (X ![0, 0] ^ 2 + X ![0, 1] ^ 2 - X ![1, 0] ^ 2 - X ![1, 1] ^ 2) ^ k +
      (X ![0, 0] ^ 2 - X ![0, 1] ^ 2 - X ![1, 0] ^ 2 + X ![1, 1] ^ 2) ^ k +
      (2 * (X ![0, 0] * X ![0, 1] + X ![1, 0] * X ![1, 1])) ^ k +
      (2 * (X ![0, 0] * X ![0, 1] - X ![1, 0] * X ![1, 1])) ^ k +
      (2 * (X ![0, 0] * X ![1, 0] + X ![0, 1] * X ![1, 1])) ^ k +
      (2 * (X ![0, 0] * X ![1, 0] - X ![0, 1] * X ![1, 1])) ^ k +
      (2 * (X ![0, 0] * X ![1, 1] + X ![0, 1] * X ![1, 0])) ^ k +
      (2 * (X ![0, 0] * X ![1, 1] - X ![0, 1] * X ![1, 0])) ^ k +
      6 * (0 : ℂ) ^ k := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [powerSum, sum_fin_two_zmod2, sgn, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_add_cons, Matrix.empty_add_empty, mul_zero,
    mul_one, add_zero, zero_add, h11, bitSgn_zero, bitSgn_one, one_mul, neg_mul]
  ring

/-- **The identity of genus two**: `(Σ_{e,s} Q_{e,s}⁴)² = 4 Σ_{e,s} Q_{e,s}⁸` as polynomials in the
four variables `X₀₀, X₀₁, X₁₀, X₁₁`. In terms of codes: the joint weight enumerators of genus two
of `d₈⁺ ⊕ d₈⁺` and of `d₁₆⁺` are equal. -/
theorem powerSum_four_sq_fin_two (X : (Fin 2 → ZMod 2) → ℂ) :
    powerSum 4 X ^ 2 = 4 * powerSum 8 X := by
  rw [powerSum_fin_two, powerSum_fin_two]
  generalize X ![0, 0] = a
  generalize X ![0, 1] = b
  generalize X ![1, 0] = c
  generalize X ![1, 1] = d
  ring

end PowerSum

/-! ## `D_{2k}⁺` as Construction A of `d_{2k}⁺` -/

section Lattice

variable (k : ℕ)

/-- **The coordinate change** `x_{2i} = (z_{2i} + z_{2i+1})/2`, `x_{2i+1} = (z_{2i} − z_{2i+1})/2`,
which carries the integer vectors reducing into `d_{2k}⁺` onto `D_{2k}⁺`, with `x·x' = z·z'/2`. -/
def pairMap (z : Fin k × Fin 2 → ℚ) : Fin (k * 2) → ℚ := fun m =>
  if (finProdFinEquiv.symm m).2 = 0 then
    (z ((finProdFinEquiv.symm m).1, 0) + z ((finProdFinEquiv.symm m).1, 1)) / 2
  else (z ((finProdFinEquiv.symm m).1, 0) - z ((finProdFinEquiv.symm m).1, 1)) / 2

theorem pairMap_zero (z : Fin k × Fin 2 → ℚ) (i : Fin k) :
    pairMap k z (finProdFinEquiv (i, 0)) = (z (i, 0) + z (i, 1)) / 2 := by
  simp [pairMap]

theorem pairMap_one (z : Fin k × Fin 2 → ℚ) (i : Fin k) :
    pairMap k z (finProdFinEquiv (i, 1)) = (z (i, 0) - z (i, 1)) / 2 := by
  simp [pairMap]

theorem sum_fin_mul_two (F : Fin (k * 2) → ℚ) :
    ∑ m, F m = ∑ i : Fin k, (F (finProdFinEquiv (i, 0)) + F (finProdFinEquiv (i, 1))) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

theorem sum_pairMap_mul (z w : Fin k × Fin 2 → ℚ) :
    ∑ m, pairMap k z m * pairMap k w m = (∑ m, z m * w m) / 2 := by
  rw [sum_fin_mul_two, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairMap_zero, pairMap_one, pairMap_zero, pairMap_one, Fin.sum_univ_two]
  ring

theorem sum_pairMap (z : Fin k × Fin 2 → ℚ) : ∑ m, pairMap k z m = ∑ i, z (i, 0) := by
  rw [sum_fin_mul_two]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairMap_zero, pairMap_one]
  ring

theorem pairMap_injective : Function.Injective (pairMap k) := by
  intro z w h
  funext ⟨i, j⟩
  have h0 := congrFun h (finProdFinEquiv (i, 0))
  have h1 := congrFun h (finProdFinEquiv (i, 1))
  rw [pairMap_zero, pairMap_zero] at h0
  rw [pairMap_one, pairMap_one] at h1
  fin_cases j
  · change z (i, 0) = w (i, 0)
    linarith
  · change z (i, 1) = w (i, 1)
    linarith

theorem intCast_zmod2_eq_zero_iff (a : ℤ) : (a : ZMod 2) = 0 ↔ ∃ t : ℤ, a = 2 * t := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Iff.rfl

variable {k}

/-- **Integer vectors reducing into `d_{2k}⁺` are carried into `D_{2k}⁺`, and no others.** -/
theorem pairMap_mem_iff (hk : Even k) (z : Fin k × Fin 2 → ℤ) :
    pairMap k (fun m => (z m : ℚ)) ∈ (checkerboardPlusCarrier (k * 2)).val ↔
      (fun m => (z m : ZMod 2)) ∈ dCode k := by
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  have hkz : ((k : ℤ) : ZMod 2) = 0 := by
    obtain ⟨r, hr⟩ := hk
    rw [hr]
    push_cast
    exact CharTwo.add_self_eq_zero _
  rw [mem_checkerboardPlusCarrier_iff _ (even_two.mul_left k), checkerboardLattice_carrier,
    mem_dCode, mem_checkerboardCarrier_iff, mem_checkerboardCarrier_iff]
  have hsumx : ∑ m, pairMap k (fun m => (z m : ℚ)) m = ((∑ i, z (i, 0) : ℤ) : ℚ) := by
    rw [sum_pairMap]
    push_cast
    rfl
  have hsums : ∑ m, (pairMap k (fun m => (z m : ℚ)) - checkerboardSpinor (k * 2)) m =
      ((∑ i, z (i, 0) - k : ℤ) : ℚ) := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsumx, checkerboardSpinor, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  constructor
  · rintro (⟨hint, m, hm⟩ | ⟨hint, m, hm⟩)
    · refine ⟨⟨0, fun i => ?_⟩, ?_⟩
      · obtain ⟨u, hu⟩ := hint (finProdFinEquiv (i, 0))
        rw [pairMap_zero] at hu
        have hz : z (i, 0) + z (i, 1) = 2 * u := by
          have : ((z (i, 0) : ℚ) + z (i, 1)) = 2 * u := by linarith
          exact_mod_cast this
        have := congrArg (Int.cast : ℤ → ZMod 2) hz
        push_cast at this
        rw [this]
        simp [show (2 : ZMod 2) = 0 from by decide]
      · rw [hsumx] at hm
        have hz : ∑ i, z (i, 0) = 2 * m := by exact_mod_cast hm
        have := congrArg (Int.cast : ℤ → ZMod 2) hz
        push_cast at this
        rw [this]
        simp [show (2 : ZMod 2) = 0 from by decide]
    · refine ⟨⟨1, fun i => ?_⟩, ?_⟩
      · obtain ⟨u, hu⟩ := hint (finProdFinEquiv (i, 0))
        rw [Pi.sub_apply, pairMap_zero, checkerboardSpinor] at hu
        have hz : z (i, 0) + z (i, 1) = 2 * u + 1 := by
          have : ((z (i, 0) : ℚ) + z (i, 1)) = 2 * u + 1 := by linarith
          exact_mod_cast this
        have := congrArg (Int.cast : ℤ → ZMod 2) hz
        push_cast at this
        rw [this]
        simp [show (2 : ZMod 2) = 0 from by decide]
      · rw [hsums] at hm
        have hz : ∑ i, z (i, 0) = 2 * m + k := by
          have : ∑ i, z (i, 0) - (k : ℤ) = 2 * m := by exact_mod_cast hm
          linarith
        have := congrArg (Int.cast : ℤ → ZMod 2) hz
        push_cast at this
        rw [this]
        have hk' : ((k : ℕ) : ZMod 2) = 0 := by exact_mod_cast hkz
        simp [show (2 : ZMod 2) = 0 from by decide, hk']
  · rintro ⟨⟨ε, hε⟩, hsum⟩
    have hsum' : ∃ m : ℤ, ∑ i, z (i, 0) = 2 * m := by
      rw [← intCast_zmod2_eq_zero_iff]
      push_cast
      exact hsum
    obtain ⟨m, hm⟩ := hsum'
    rcases zmod2_eq ε with rfl | rfl
    · left
      have ht : ∀ i, ∃ t : ℤ, z (i, 0) + z (i, 1) = 2 * t := fun i => by
        rw [← intCast_zmod2_eq_zero_iff]
        push_cast
        exact hε i
      choose t ht using ht
      refine ⟨fun m' => ?_, m, ?_⟩
      · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective m'
        have h : ((z (i, 0) : ℚ) + z (i, 1)) = 2 * t i := by exact_mod_cast ht i
        fin_cases j
        · refine ⟨t i, ?_⟩
          change pairMap k _ (finProdFinEquiv (i, 0)) = _
          rw [pairMap_zero, h]
          ring
        · refine ⟨t i - z (i, 1), ?_⟩
          change pairMap k _ (finProdFinEquiv (i, 1)) = _
          rw [pairMap_one]
          push_cast
          linarith
      · rw [hsumx, hm]
        push_cast
        ring
    · right
      have ht : ∀ i, ∃ t : ℤ, z (i, 0) + z (i, 1) - 1 = 2 * t := fun i => by
        rw [← intCast_zmod2_eq_zero_iff]
        push_cast
        rw [hε i]
        exact sub_self _
      choose t ht using ht
      obtain ⟨r, hr⟩ := hk
      refine ⟨fun m' => ?_, m - r, ?_⟩
      · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective m'
        have h : ((z (i, 0) : ℚ) + z (i, 1)) - 1 = 2 * t i := by exact_mod_cast ht i
        fin_cases j
        · refine ⟨t i, ?_⟩
          change pairMap k _ (finProdFinEquiv (i, 0)) - checkerboardSpinor (k * 2) _ = _
          rw [pairMap_zero, checkerboardSpinor]
          linarith
        · refine ⟨t i - z (i, 1), ?_⟩
          change pairMap k _ (finProdFinEquiv (i, 1)) - checkerboardSpinor (k * 2) _ = _
          rw [pairMap_one, checkerboardSpinor]
          push_cast
          linarith
      · rw [hsums, hm, hr]
        push_cast
        ring

/-- Every vector of `D_{2k}⁺` comes from an integer vector. -/
theorem exists_pairMap_eq {x : Fin (k * 2) → ℚ} (hx : x ∈ (checkerboardPlusCarrier (k * 2)).val) :
    ∃ z : Fin k × Fin 2 → ℤ, pairMap k (fun m => (z m : ℚ)) = x := by
  rw [mem_checkerboardPlusCarrier_iff _ (even_two.mul_left k), checkerboardLattice_carrier,
    mem_checkerboardCarrier_iff, mem_checkerboardCarrier_iff] at hx
  rcases hx with ⟨hint, -⟩ | ⟨hint, -⟩
  · choose u hu using hint
    refine ⟨fun m => if m.2 = 0 then u (finProdFinEquiv (m.1, 0)) + u (finProdFinEquiv (m.1, 1))
      else u (finProdFinEquiv (m.1, 0)) - u (finProdFinEquiv (m.1, 1)), ?_⟩
    funext m'
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective m'
    fin_cases j
    · change pairMap k _ (finProdFinEquiv (i, 0)) = _
      rw [pairMap_zero, hu]
      simp
    · change pairMap k _ (finProdFinEquiv (i, 1)) = _
      rw [pairMap_one, hu]
      simp
  · choose u hu using hint
    simp only [Pi.sub_apply, checkerboardSpinor] at hu
    have hu' : ∀ m, x m = u m + 1 / 2 := fun m => by linarith [hu m]
    refine ⟨fun m => if m.2 = 0 then u (finProdFinEquiv (m.1, 0)) + u (finProdFinEquiv (m.1, 1)) + 1
      else u (finProdFinEquiv (m.1, 0)) - u (finProdFinEquiv (m.1, 1)), ?_⟩
    funext m'
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective m'
    fin_cases j
    · change pairMap k _ (finProdFinEquiv (i, 0)) = _
      rw [pairMap_zero, hu']
      simp
      ring
    · change pairMap k _ (finProdFinEquiv (i, 1)) = _
      rw [pairMap_one, hu']
      simp
      ring

/-- The integer vectors that reduce into `d_{2k}⁺`. -/
abbrev CodeVec (k : ℕ) : Type := {z : Fin k × Fin 2 → ℤ // (fun m => (z m : ZMod 2)) ∈ dCode k}

/-- **`D_{2k}⁺` is Construction A of the code `d_{2k}⁺`**: the vectors of `D_{2k}⁺` are the images
of the integer vectors reducing into the code. -/
noncomputable def paramEquiv (hk : 8 ∣ k * 2) :
    CodeVec k ≃ checkerboardPlusLattice (k * 2) hk :=
  have hk2 : Even k := by
    obtain ⟨r, hr⟩ := hk
    exact ⟨2 * r, by omega⟩
  Equiv.ofBijective
    (fun z => ⟨pairMap k (fun m => (z.1 m : ℚ)), by
      rw [checkerboardPlusLattice_carrier]
      exact (pairMap_mem_iff hk2 z.1).2 z.2⟩)
    ⟨fun z w h => by
      have h0 : pairMap k (fun m => (z.1 m : ℚ)) = pairMap k (fun m => (w.1 m : ℚ)) :=
        congrArg Subtype.val h
      have h1 := pairMap_injective k h0
      exact Subtype.ext (funext fun m => Int.cast_injective (congrFun h1 m)),
     fun x => by
      have hx : (x : Fin (k * 2) → ℚ) ∈ (checkerboardPlusCarrier (k * 2)).val := by
        rw [← checkerboardPlusLattice_carrier (k * 2) hk]
        exact x.2
      obtain ⟨z, hz⟩ := exists_pairMap_eq hx
      exact ⟨⟨z, (pairMap_mem_iff hk2 z).1 (hz ▸ hx)⟩, Subtype.ext hz⟩⟩

theorem coe_paramEquiv (hk : 8 ∣ k * 2) (z : CodeVec k) :
    (paramEquiv hk z : Fin (k * 2) → ℚ) = pairMap k (fun m => (z.1 m : ℚ)) := rfl

/-- The form of `D_{2k}⁺` in the code coordinates: `x·x' = z·z'/2`. -/
theorem form_paramEquiv (hk : 8 ∣ k * 2) (z w : CodeVec k) :
    (checkerboardPlusLattice (k * 2) hk).form (paramEquiv hk z) (paramEquiv hk w) =
      ((∑ m, z.1 m * w.1 m : ℤ) : ℚ) / 2 := by
  rw [checkerboardPlusLattice_form, checkerboardLattice_form_apply, coe_paramEquiv,
    coe_paramEquiv, sum_pairMap_mul]
  push_cast
  rfl

end Lattice

/-! ## The theta series of degree `n` as a joint weight enumerator -/

section Theta

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The term `exp(πi pᵀ Z p / 2)` of the second order theta constants. -/
noncomputable def halfTerm (Z : Matrix n n ℂ) (p : n → ℤ) : ℂ :=
  cexp (π * I * (∑ a, ∑ b, (p a : ℂ) * (p b : ℂ) * Z b a) / 2)

/-- **The second order theta constants** `Θ[α](Z) = Σ_{p ∈ ℤⁿ, p ≡ α (2)} exp(πi pᵀ Z p / 2)`,
`α ∈ (ℤ/2)ⁿ` (the thetanulls `θ[α/2, 0](2Z)` up to the normalisation of `Z`). -/
noncomputable def theta2 (Z : Matrix n n ℂ) (α : n → ZMod 2) : ℂ :=
  ∑' p : n → ℤ, if (fun a => (p a : ZMod 2)) = α then halfTerm Z p else 0

open TauTrack.Hub.ThetaPoisson in
/-- Absolute convergence of the second order theta constants. -/
theorem summable_norm_halfTermMatrix (Z : Matrix n n ℂ) (hZ : (Z.map Complex.im).PosDef) :
    Summable fun p : n → ℤ => ‖halfTerm Z p‖ := by
  have hpd : ((((1 / 2 : ℝ) : ℂ) • Z).map Complex.im).PosDef := by
    have h : ((((1 / 2 : ℝ) : ℂ) • Z).map Complex.im) = (1 / 2 : ℝ) • Z.map Complex.im := by
      ext i j; simp
    rw [h]
    exact hZ.smul (by norm_num)
  have h := summable_norm_thetaTerm (stdLat (κ := Fin 1)) hpd
  let e : (n → ℤ) ≃ (n → stdLat (κ := Fin 1)) :=
    Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) ℤ).symm.trans intEquiv
  refine (e.summable_iff.mpr h).congr fun p => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [thetaTerm, halfTerm]
  congr 1
  have htr : (cx (gramL (e p)) * (((1 / 2 : ℝ) : ℂ) • Z)).trace =
      (∑ a, ∑ b, (p a : ℂ) * (p b : ℂ) * Z b a) / 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cx, Matrix.map_apply,
      gramL_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hin : ⟪((e p a : stdLat (κ := Fin 1)) : PiLp 2 fun _ : Fin 1 => ℝ),
        ((e p b : stdLat (κ := Fin 1)) : PiLp 2 fun _ : Fin 1 => ℝ)⟫ = (p a : ℝ) * (p b : ℝ) := by
      change ⟪intVec _, intVec _⟫ = _
      rw [inner_vecV]
      simp [dotProduct]
    rw [hin]
    push_cast
    ring
  rw [htr]
  ring

/-- **The theta series of the real model of an integral lattice, through a parametrisation of its
vectors.** -/
theorem siegelTheta_realModel_eq_tsum {W : Type*} [AddCommGroup W] [Module ℚ W]
    (M : IntegralLattice W) (hM : M.IsPosDef) {S : Type*} (φ : S ≃ M) (q : S → S → ℚ)
    (hq : ∀ a b, M.form (φ a : W) (φ b : W) = q a b) (Z : Matrix n n ℂ) :
    siegelTheta (M.realModel hM) Z =
      ∑' x : n → S, cexp (π * I * ∑ a, ∑ b, (q (x a) (x b) : ℂ) * Z b a) := by
  rw [siegelTheta, ← (Equiv.piCongrRight fun _ : n =>
    φ.trans (M.realModelCarrierEquiv hM).toEquiv).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [thetaTerm]
  congr 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cx, Matrix.map_apply, gramL_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    coe_realModelCarrierEquiv, inner_realModelMap, hq]
  push_cast
  rfl

variable {k : ℕ}

/-- Tuples of code vectors, coordinate by coordinate. -/
def codeTupleEquiv (n : Type*) [Fintype n] [DecidableEq n] (k : ℕ) :
    {y : Fin k × Fin 2 → n → ℤ // (fun m a => ((y m a : ℤ) : ZMod 2)) ∈ dCodeTuple n k} ≃
      (n → CodeVec k) where
  toFun y := fun a => ⟨fun m => y.1 m a, mem_dCodeTuple.1 y.2 a⟩
  invFun x := ⟨fun m a => (x a).1 m, mem_dCodeTuple.2 fun a => (x a).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The theta series of degree `n` of a lattice with the code coordinates of `d_{2k}⁺` is the
joint weight enumerator of `d_{2k}⁺` at the second order theta constants.** -/
theorem siegelTheta_eq_sum_dCodeTuple {W : Type*} [AddCommGroup W] [Module ℚ W]
    (M : IntegralLattice W) (hM : M.IsPosDef) (φ : CodeVec k ≃ M)
    (hq : ∀ z w, M.form (φ z : W) (φ w : W) = ((∑ m, z.1 m * w.1 m : ℤ) : ℚ) / 2)
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    siegelTheta (M.realModel hM) Z = ∑ c ∈ dCodeTuple n k, ∏ m, theta2 Z (c m) := by
  rw [siegelTheta_realModel_eq_tsum M hM φ _ hq, ← (codeTupleEquiv n k).tsum_eq]
  have hterm : ∀ y : {y : Fin k × Fin 2 → n → ℤ //
      (fun m a => ((y m a : ℤ) : ZMod 2)) ∈ dCodeTuple n k},
      cexp (π * I * ∑ a, ∑ b,
        ((((∑ m, (codeTupleEquiv n k y a).1 m * (codeTupleEquiv n k y b).1 m : ℤ) : ℚ) / 2 : ℚ) : ℂ) *
          Z b a) = ∏ m, halfTerm Z (y.1 m) := fun y => by
    simp only [halfTerm]
    rw [← Complex.exp_sum]
    congr 1
    have h1 : ∀ a b,
        ((((∑ m, (codeTupleEquiv n k y a).1 m * (codeTupleEquiv n k y b).1 m : ℤ) : ℚ) / 2 : ℚ) : ℂ) =
          (∑ m, (y.1 m a : ℂ) * (y.1 m b : ℂ)) / 2 := fun a b => by
      push_cast
      rfl
    simp only [h1, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hterm]
  refine (tsum_subtype {y : Fin k × Fin 2 → n → ℤ |
    (fun m a => ((y m a : ℤ) : ZMod 2)) ∈ dCodeTuple n k}
    (fun y : Fin k × Fin 2 → n → ℤ => ∏ m, halfTerm Z (y m))).trans ?_
  have hind : ∀ y : Fin k × Fin 2 → n → ℤ, Set.indicator {y : Fin k × Fin 2 → n → ℤ |
      (fun m a => ((y m a : ℤ) : ZMod 2)) ∈ dCodeTuple n k}
      (fun y : Fin k × Fin 2 → n → ℤ => ∏ m, halfTerm Z (y m)) y =
      if (fun m => (fun p : n → ℤ => fun a => ((p a : ℤ) : ZMod 2)) (y m)) ∈ dCodeTuple n k then
        ∏ m, halfTerm Z (y m) else 0 := fun y => by
    rw [Set.indicator_apply]
    rfl
  simp_rw [hind]
  exact tsum_code_factor (fun p : n → ℤ => fun a => ((p a : ℤ) : ZMod 2)) (dCodeTuple n k)
    (fun _ p => halfTerm Z p) fun _ => summable_norm_halfTermMatrix Z hZ

/-- **The theta series of degree `n` of `D_{2k}⁺`-type lattices as a sum of `k`-th powers**:
`2ⁿ Θ(Z) = Σ_{e, s} (Σ_α (−1)^{s·α} Θ[α](Z) Θ[α + e](Z))^k`. -/
theorem two_pow_mul_siegelTheta {W : Type*} [AddCommGroup W] [Module ℚ W] [NeZero k]
    (M : IntegralLattice W) (hM : M.IsPosDef) (φ : CodeVec k ≃ M)
    (hq : ∀ z w, M.form (φ z : W) (φ w : W) = ((∑ m, z.1 m * w.1 m : ℤ) : ℚ) / 2)
    {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    (2 : ℂ) ^ Fintype.card n * siegelTheta (M.realModel hM) Z = powerSum k (theta2 Z) := by
  rw [siegelTheta_eq_sum_dCodeTuple M hM φ hq hZ, sum_dCodeTuple_eq_powerSum, powerSum]

end Theta

/-! ## `E₈`, `D₁₆⁺` and the Schottky form -/

section Schottky

open TauTrack.Hub.SchottkyAllDegrees

local notation "ΛE₈" => typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice
local notation "ΛD₁₆" => TauCeti.IntegralLattice.realModel
  (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) (isPosDef_checkerboardPlusLattice _ _)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- TauCeti's isometry `E₈ ≃ D₈⁺`, with the rank written `4 · 2`. -/
noncomputable def e8Isometry :
    Isometry typeE₈RootLattice (checkerboardPlusLattice (4 * 2) (by decide)) :=
  typeE₈IsometryD8Plus

/-- **`E₈` in the coordinates of the code `d₈⁺`.** -/
noncomputable def e8Param : CodeVec 4 ≃ typeE₈RootLattice :=
  (paramEquiv (k := 4) (by decide)).trans e8Isometry.symm.carrierEquiv.toEquiv

theorem form_e8Param (z w : CodeVec 4) :
    typeE₈RootLattice.form (e8Param z : Fin 8 → ℚ) (e8Param w : Fin 8 → ℚ) =
      ((∑ m, z.1 m * w.1 m : ℤ) : ℚ) / 2 := by
  rw [← form_paramEquiv (k := 4) (by decide) z w]
  exact e8Isometry.symm.map_app _ _

/-- **The theta series of `E₈` in every degree**:
`2ⁿ Θ⁽ⁿ⁾_{E₈}(Z) = Σ_{e, s} (Σ_α (−1)^{s·α} Θ[α](Z) Θ[α + e](Z))⁴`. -/
theorem two_pow_mul_siegelTheta_e8 {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    (2 : ℂ) ^ Fintype.card n * siegelTheta ΛE₈ Z = powerSum 4 (theta2 Z) :=
  two_pow_mul_siegelTheta typeE₈RootLattice isPosDef_typeE₈RootLattice e8Param form_e8Param hZ

/-- **The theta series of `D₁₆⁺` in every degree**:
`2ⁿ Θ⁽ⁿ⁾_{D₁₆⁺}(Z) = Σ_{e, s} (Σ_α (−1)^{s·α} Θ[α](Z) Θ[α + e](Z))⁸`. -/
theorem two_pow_mul_siegelTheta_d16 {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    (2 : ℂ) ^ Fintype.card n * siegelTheta ΛD₁₆ Z = powerSum 8 (theta2 Z) :=
  two_pow_mul_siegelTheta (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2))
    (isPosDef_checkerboardPlusLattice _ _) (paramEquiv (k := 8) (dvd_mul_right 8 2))
    (form_paramEquiv (k := 8) (dvd_mul_right 8 2)) hZ

/-- **The Schottky form in every degree as a polynomial in the second order theta constants**:
`4ⁿ J⁽ⁿ⁾(Z) = (Σ Q⁴)² − 2ⁿ Σ Q⁸`, with `Q_{e,s} = Σ_α (−1)^{s·α} Θ[α](Z) Θ[α + e](Z)`. -/
theorem four_pow_mul_schottkyForm {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    (4 : ℂ) ^ Fintype.card n * schottkyForm ΛE₈ ΛD₁₆ Z =
      powerSum 4 (theta2 Z) ^ 2 - (2 : ℂ) ^ Fintype.card n * powerSum 8 (theta2 Z) := by
  rw [← two_pow_mul_siegelTheta_e8 hZ, ← two_pow_mul_siegelTheta_d16 hZ, schottkyForm,
    show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]
  ring

/-- **`Θ⁽²⁾_{E₈}² = Θ⁽²⁾_{D₁₆⁺}` on the Siegel upper half-space of degree two**, with no
hypothesis: S44's `SchottkyVanishes` in degree 2. -/
theorem schottkyVanishes_two : SchottkyVanishes ΛE₈ ΛD₁₆ (Fin 2) := by
  intro Z hZ
  have h := four_pow_mul_schottkyForm hZ.2
  rw [powerSum_four_sq_fin_two, Fintype.card_fin] at h
  have h4 : (4 : ℂ) ^ 2 ≠ 0 := by norm_num
  refine (mul_eq_zero.mp ?_).resolve_left h4
  rw [h]
  ring

/-- **`J⁽²⁾ = 0`**, with no hypothesis (index type `Fin 2`). -/
theorem schottky_fin_two_eq_zero : schottky (Fin 2) = 0 :=
  schottky_eq_zero_iff.2 schottkyVanishes_two

/-- **`J⁽²⁾ = 0`**, with no hypothesis (index type `Deg 1` of `S47/SchottkyCusp.lean`):
`S47.schottky_two_eq_zero` without `S₈(Γ₂) = 0`. -/
theorem schottky_two_eq_zero : schottky (Deg 1) = 0 :=
  (schottky_eq_zero_congr (degEquivFin 1)).mpr schottky_fin_two_eq_zero

/-- **`J⁽²⁾ = 0` on every index type with two elements.** -/
theorem schottky_eq_zero_of_card_eq_two (hn : Fintype.card n = 2) : schottky n = 0 :=
  (schottky_eq_zero_congr ((Fintype.equivFin n).trans (finCongr hn))).mpr schottky_fin_two_eq_zero

/-- **Witt's identity in degree two**: `Θ⁽²⁾_{E₈ ⊕ E₈} = Θ⁽²⁾_{D₁₆⁺}`. -/
theorem thetaAgree_two : ThetaAgree (ZLattice.orthSum ΛE₈ ΛE₈) ΛD₁₆ (Fin 2) := by
  intro Z hZ
  have h := schottkyVanishes_two Z hZ
  rw [schottkyForm_eq_orthSum _ _ hZ] at h
  exact sub_eq_zero.mp h

/-! ### The corollaries of `S44`, `S46`, `S47` with one hypothesis fewer -/

/-- **`J⁽³⁾` is a cusp form**, with no hypothesis. -/
theorem isCusp_schottky_three : (schottky (Deg 2)).IsCusp :=
  isCusp_schottky_birth schottky_two_eq_zero

/-- **`J⁽³⁾ = 0`** from `S₈(Γ₃) = 0` alone. -/
theorem schottky_three_eq_zero (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) : schottky (Deg 2) = 0 :=
  h3 _ isCusp_schottky_three

/-- **If `J⁽³⁾ ≠ 0`, then `S₈(Γ₃) ≠ 0`**: `J⁽³⁾` would be a non-zero cusp form of weight 8 in
degree 3. -/
theorem not_noCuspForms_three_of_ne_zero (h : schottky (Deg 2) ≠ 0) :
    ¬ NoCuspForms (Deg 2) ((8 : ℕ) : ℤ) :=
  fun h3 => h (schottky_three_eq_zero h3)

/-- **`J⁽⁴⁾` is a cusp form**, from `S₈(Γ₃) = 0` alone. -/
theorem isCusp_schottky_four_of_noCusp (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) :
    (schottky (Deg 3)).IsCusp :=
  isCusp_schottky_birth (schottky_three_eq_zero h3)

/-- **`S₈(Γ₃) = 0 ⟹ S₈(Γ₄) ≠ 0`**: `J⁽⁴⁾` is then a non-zero cusp form of weight 8. -/
theorem exists_cusp_ne_zero_four (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) :
    (schottky (Deg 3)).IsCusp ∧ schottky (Deg 3) ≠ 0 :=
  ⟨isCusp_schottky_four_of_noCusp h3, schottky_deg_ne_zero 3 le_rfl⟩

/-- **`S₈(Γ₃) = 0 ⟹ S₈(Γ₄) ≠ 0`.** -/
theorem not_noCuspForms_four (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) :
    ¬ NoCuspForms (Deg 3) ((8 : ℕ) : ℤ) :=
  not_noCuspForms_four_of_three (schottky_three_eq_zero h3)

/-- **`S₈(Γ₃)` and `S₈(Γ₄)` are not both zero.** -/
theorem not_noCuspForms_three_and_four :
    ¬ (NoCuspForms (Deg 2) ((8 : ℕ) : ℤ) ∧ NoCuspForms (Deg 3) ((8 : ℕ) : ℤ)) :=
  fun h => not_noCuspForms_four h.1 h.2

/-- **Under `S₈(Γ₃) = 0`, `J` vanishes in degree `m + 1` exactly when `m + 1 ≤ 3`.** -/
theorem schottky_deg_eq_zero_iff (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) (m : ℕ) :
    schottky (Deg m) = 0 ↔ m ≤ 2 := by
  constructor
  · intro h
    by_contra hm
    exact schottky_deg_ne_zero m (by omega) h
  · intro hm
    interval_cases m
    · exact schottky_one
    · exact schottky_two_eq_zero
    · exact schottky_three_eq_zero h3

/-- **Genus 4, `diag(Z₂, Z₂′)`**, with no hypothesis: the Schottky form vanishes at every product
of two abelian surfaces (`S44.schottkyForm_E8_D16_two_two` without its degree-2 hypothesis). -/
theorem schottkyForm_E8_D16_two_two {Z₂ Z₂' : Matrix (Fin 2) (Fin 2) ℂ} (h : IsSiegel Z₂)
    (h' : IsSiegel Z₂') : schottkyForm ΛE₈ ΛD₁₆ (fromBlocks Z₂ 0 0 Z₂') = 0 :=
  TauTrack.S44.schottkyForm_E8_D16_two_two schottkyVanishes_two h h'

/-- **Genus 3, `diag(Z₁, Z₂)`**, with no hypothesis: the Schottky form of degree 3 vanishes at
every product of an elliptic curve and an abelian surface. -/
theorem schottkyForm_E8_D16_one_two {Z₁ : Matrix (Fin 1) (Fin 1) ℂ} {Z₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : IsSiegel Z₁) (h₂ : IsSiegel Z₂) : schottkyForm ΛE₈ ΛD₁₆ (fromBlocks Z₁ 0 0 Z₂) = 0 :=
  schottkyForm_fromBlocks _ _ schottkyVanishes_E8_D16_one schottkyVanishes_two h₁ h₂

end Schottky

end TauTrack.Hub.SchottkyGenusTwo

