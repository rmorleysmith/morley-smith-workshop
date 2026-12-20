module

public import TauTrack.FontaineLaffaille.RankTwoNonsplitField
public import TauCeti.Analysis.Normed.Group.Ultra
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic

/-!
# Fontaine–Laffaille in rank two: `T*(M)` does not split for `c ≠ 0`

For the extension `M` of `M_j(u)` by `M_0(u₀)` with parameter `c` (`RankTwo`), `1 ≤ j ≤ p − 2`,
the `G_{ℚ_p}`-module `T*(M) = Hom(M, crisPeriod)` has the sub `T*(M_j(u))` and the quotient
`T*(M_0(u₀))` (`RankTwoGalois`).

* **`not_exists_stable_line`**: for `c ≠ 0` no line of `T*(M)` outside the sub is stable under the
  `σ ∈ G_{ℚ_p}` with `σ ϖ = ϖ` (`ϖ^p = p`). So `T*(M)` is a non-split extension
  (`not_exists_galois_splitting`), already over `ℚ_p(ϖ)`.
* **`exists_galois_splitting_of_c_eq_zero`**: for `c = 0` the line of `(x₀, 0)` is stable under
  all of `G_{ℚ_p}`. So `T*(M)` splits exactly when `c = 0` (`galois_splitting_iff`).

The proof. A morphism is a pair `(x₀, x_j)` (`homExtEquiv`), `x₀ = t mod p` with
`t^{p−1} = u₀` (`exists_lift_pow_eq`). Put `A = u₀`, `B = (−1)^j u`, `C = (−1)^j c` in `ℚ_p` and
`R(Z) = A Z^p − B ϖ^j Z − C`.
1. The `p` roots of `R` lie in `O` (`norm_le_one_of_root`), are pairwise at distance more than
   `‖ϖ‖^{p−j}` (`eq_of_root_of_norm_sub_le`), and are simple (`roots_nodup_card`).
2. `z ↦ ϖ^j t z mod p` sends them injectively into the `p` solutions `x_j` over `x₀`; so every
   `x_j` is `ϖ^j t z` for a root `z` (`exists_root_eq_of_sol`).
3. If the line of `(x₀, x_j)` is stable, every `σ` with `σ ϖ = ϖ` moves `z` by at most
   `‖ϖ‖^{p−j}`, so fixes it (step 1). Then `z ∈ ℚ_p(ϖ)` (`exists_eq_sum_varpi_of_fixed`).
4. No root of `R` lies in `ℚ_p(ϖ)` (`not_root_eq_sum_varpi`): writing `z = Σ b_k ϖ^k`, one gets
   `z^p ≡ b_0^p`, so `z − d ϖ^{p−j}` has norm `< 1` for some `d ∈ ℚ_p`. Its `ϖ^0`-coefficient is
   `b_0`, a unit, and the norm gap of `ℚ_p(ϖ)` says that is impossible.

Classical: the `ω^j`-extensions of `1` coming from Fontaine–Laffaille modules
(Fontaine–Laffaille 1982); for `j = 1` Serre's peu ramifié classes (1987). The argument via
`ℚ_p(p^{1/p})` is ours.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing Polynomial
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime] {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-! ## The roots of `A Z^p − B ϖ^j Z − C` -/

section roots

variable {A B C : ℚ_[p]} {j : ℕ}

theorem norm_varpi_le_one : ‖(ϖ : PadicAlgCl p)‖ ≤ 1 := (norm_varpi_lt_one hϖ).le

/-- Roots of `A Z^p = B ϖ^j Z + C` with `‖A‖ = 1`, `‖B‖, ‖C‖ ≤ 1` are integral. -/
theorem norm_le_one_of_root (hA : ‖(A : PadicAlgCl p)‖ = 1) (hB : ‖(B : PadicAlgCl p)‖ ≤ 1)
    (hC : ‖(C : PadicAlgCl p)‖ ≤ 1) {z : PadicAlgCl p}
    (hz : (A : PadicAlgCl p) * z ^ p = B * (ϖ : PadicAlgCl p) ^ j * z + C) : ‖z‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h1 : ‖z‖ ^ p ≤ ‖z‖ := by
    have e := congrArg norm hz
    rw [norm_mul, hA, one_mul, norm_pow] at e
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hC.trans h.le))
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖(B : PadicAlgCl p)‖ * ‖(ϖ : PadicAlgCl p)‖ ^ j * ‖z‖ ≤ 1 * 1 * ‖z‖ := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) (norm_varpi_le_one hϖ)
      _ = ‖z‖ := by ring
  have h2 : ‖z‖ ^ 1 < ‖z‖ ^ p := pow_lt_pow_right₀ h hp.out.one_lt
  rw [pow_one] at h2
  exact lt_irrefl _ (h2.trans_le h1)

/-- With `‖C‖ = 1` the roots are units. -/
theorem norm_eq_one_of_root (hA : ‖(A : PadicAlgCl p)‖ = 1)
    (hB : ‖(B : PadicAlgCl p)‖ ≤ 1) (hC : ‖(C : PadicAlgCl p)‖ = 1) {z : PadicAlgCl p}
    (hz : (A : PadicAlgCl p) * z ^ p = B * (ϖ : PadicAlgCl p) ^ j * z + C) : ‖z‖ = 1 := by
  have hz1 := norm_le_one_of_root hϖ hA hB hC.le hz
  refine le_antisymm hz1 (not_lt.1 fun h ↦ ?_)
  have e : (C : PadicAlgCl p) = A * z ^ p - B * (ϖ : PadicAlgCl p) ^ j * z := by
    rw [hz]; ring
  have : ‖(C : PadicAlgCl p)‖ < 1 := by
    rw [e]
    refine (IsUltrametricDist.norm_sub_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hA, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) h hp.out.ne_zero
    · rw [norm_mul, norm_mul, norm_pow]
      calc ‖(B : PadicAlgCl p)‖ * ‖(ϖ : PadicAlgCl p)‖ ^ j * ‖z‖ ≤ 1 * 1 * ‖z‖ := by
            gcongr
            exact pow_le_one₀ (norm_nonneg _) (norm_varpi_le_one hϖ)
        _ < 1 := by rw [one_mul, one_mul]; exact h
  rw [hC] at this
  exact lt_irrefl _ this

/-- **Separation of the roots**: two integral roots at distance `≤ ‖ϖ‖^{p−j}` are equal. If
`d = z₁ − z₂ ≠ 0`, then `A(d^{p−1} + p z₂ r) = B ϖ^j`: the left side has norm `≤ ‖p‖`, the right
side norm `‖ϖ‖^j > ‖p‖`. -/
theorem eq_of_root_of_norm_sub_le (hj : j ≤ p - 2) (hA : ‖(A : PadicAlgCl p)‖ ≤ 1)
    (hB : ‖(B : PadicAlgCl p)‖ = 1) {z₁ z₂ : PadicAlgCl p} (hz₂ : ‖z₂‖ ≤ 1)
    (h1 : (A : PadicAlgCl p) * z₁ ^ p = B * (ϖ : PadicAlgCl p) ^ j * z₁ + C)
    (h2 : (A : PadicAlgCl p) * z₂ ^ p = B * (ϖ : PadicAlgCl p) ^ j * z₂ + C)
    (hd : ‖z₁ - z₂‖ ≤ ‖(ϖ : PadicAlgCl p)‖ ^ (p - j)) : z₁ = z₂ := by
  have hp2 := hp.out.two_le
  have hr0 := norm_varpi_pos hϖ
  have hr1 := norm_varpi_lt_one hϖ
  obtain ⟨d, rfl⟩ : ∃ d, z₁ = z₂ + d := ⟨z₁ - z₂, by ring⟩
  rw [add_sub_cancel_left] at hd
  by_contra hne
  have hd0 : d ≠ 0 := fun h ↦ hne (by rw [h, add_zero])
  have hd1 : ‖d‖ ≤ 1 := hd.trans (pow_le_one₀ hr0.le hr1.le)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (⟨z₂, Valued.integer.mem_iff.2 hz₂⟩ :
    𝒪[PadicAlgCl p]) ⟨d, Valued.integer.mem_iff.2 hd1⟩
  have hr' : (z₂ + d) ^ p = z₂ ^ p + d ^ p + (p : PadicAlgCl p) * z₂ * d * (r : PadicAlgCl p) := by
    have := congrArg (fun x : 𝒪[PadicAlgCl p] ↦ (x : PadicAlgCl p)) hr
    simpa using this
  have hr1' : ‖(r : PadicAlgCl p)‖ ≤ 1 := Valued.integer.mem_iff.1 r.2
  have hdp : d ^ p = d ^ (p - 1) * d := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  have key : d * ((A : PadicAlgCl p) * (d ^ (p - 1) + p * z₂ * r) -
      B * (ϖ : PadicAlgCl p) ^ j) = 0 := by
    linear_combination h1 - h2 - (A : PadicAlgCl p) * hr' - (A : PadicAlgCl p) * hdp
  have key' := (mul_eq_zero.1 key).resolve_left hd0
  rw [sub_eq_zero] at key'
  have hexp : p ≤ (p - j) * (p - 1) :=
    le_trans (by omega : p ≤ 2 * (p - 1)) (Nat.mul_le_mul_right _ (by omega))
  have hL : ‖(A : PadicAlgCl p) * (d ^ (p - 1) + p * z₂ * r)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hA).trans ?_
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_pow, ← norm_varpi_pow hϖ]
      calc ‖d‖ ^ (p - 1) ≤ (‖(ϖ : PadicAlgCl p)‖ ^ (p - j)) ^ (p - 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hd _
        _ = ‖(ϖ : PadicAlgCl p)‖ ^ ((p - j) * (p - 1)) := by rw [← pow_mul]
        _ ≤ ‖(ϖ : PadicAlgCl p)‖ ^ p := pow_le_pow_of_le_one hr0.le hr1.le hexp
    · rw [norm_mul, norm_mul]
      calc ‖(p : PadicAlgCl p)‖ * ‖z₂‖ * ‖(r : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ * 1 * 1 := by
            gcongr
        _ = ‖(p : PadicAlgCl p)‖ := by ring
  rw [key', norm_mul, hB, one_mul, norm_pow, ← norm_varpi_pow hϖ] at hL
  exact absurd hL (not_le.2 (pow_lt_pow_right_of_lt_one₀ hr0 hr1 (by omega)))

/-- The roots as a polynomial: monic of degree `p` (`A ≠ 0`). -/
noncomputable def rootPoly (A B C : ℚ_[p]) (j : ℕ) : (PadicAlgCl p)[X] :=
  X ^ p - (Polynomial.C ((B : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ j / A) * X +
    Polynomial.C ((C : PadicAlgCl p) / A))

omit hϖ in
theorem rootPoly_natDegree : (rootPoly (ϖ := ϖ) A B C j).natDegree = p := by
  rw [rootPoly, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact natDegree_linear_le.trans_lt hp.out.one_lt

omit hϖ in
theorem eval_rootPoly_eq_zero_iff (hA : (A : PadicAlgCl p) ≠ 0) (z : PadicAlgCl p) :
    (rootPoly (ϖ := ϖ) A B C j).eval z = 0 ↔
      (A : PadicAlgCl p) * z ^ p = B * (ϖ : PadicAlgCl p) ^ j * z + C := by
  simp only [rootPoly, eval_sub, eval_pow, eval_X, eval_add, eval_mul, eval_C]
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    field_simp
    linear_combination h

/-- **The `p` roots are simple**: at a double root, `p z^{p−1} = B ϖ^j / A` would have norm
`≤ ‖p‖ < ‖ϖ‖^j`. -/
theorem roots_nodup_card (hj : j < p) (hA : ‖(A : PadicAlgCl p)‖ = 1)
    (hB : ‖(B : PadicAlgCl p)‖ = 1) (hC : ‖(C : PadicAlgCl p)‖ ≤ 1) :
    (rootPoly (ϖ := ϖ) A B C j).roots.Nodup ∧
      (rootPoly (ϖ := ϖ) A B C j).roots.card = p := by
  classical
  have hA0 : (A : PadicAlgCl p) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hA; exact zero_ne_one hA
  have hR0 : rootPoly (ϖ := ϖ) A B C j ≠ 0 := fun h ↦ by
    have := rootPoly_natDegree (ϖ := ϖ) (A := A) (B := B) (C := C) (j := j)
    rw [h, natDegree_zero] at this
    exact hp.out.ne_zero this.symm
  refine ⟨Multiset.nodup_iff_count_le_one.2 fun z ↦ ?_, ?_⟩
  · rw [count_roots]
    by_contra hz
    push Not at hz
    obtain ⟨h0, h1⟩ := (one_lt_rootMultiplicity_iff_isRoot hR0).1 hz
    have hz' := (eval_rootPoly_eq_zero_iff (ϖ := ϖ) (B := B) (C := C) (j := j) hA0 z).1 h0
    have hz1 := norm_le_one_of_root hϖ hA hB.le hC hz'
    have hd : (p : PadicAlgCl p) * z ^ (p - 1) = B * (ϖ : PadicAlgCl p) ^ j / A := by
      have := h1
      simp only [IsRoot, rootPoly, derivative_sub, derivative_add, derivative_X_pow,
        derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one, add_zero,
        eval_sub, eval_mul, eval_C, eval_pow, eval_X] at this
      linear_combination this
    have hn := congrArg norm hd
    rw [norm_div, norm_mul, norm_mul, hB, hA, one_mul, div_one, norm_pow, norm_pow] at hn
    have hle : ‖(p : PadicAlgCl p)‖ * ‖z‖ ^ (p - 1) ≤ ‖(ϖ : PadicAlgCl p)‖ ^ p := by
      rw [norm_varpi_pow hϖ]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)
    rw [hn] at hle
    exact absurd hle (not_le.2 (pow_lt_pow_right_of_lt_one₀ (norm_varpi_pos hϖ)
      (norm_varpi_lt_one hϖ) hj))
  · rw [IsAlgClosed.card_roots_eq_natDegree, rootPoly_natDegree]

/-- **No root of `R` lies in `ℚ_p(ϖ)`.** If `z = Σ_{k<p} b_k ϖ^k`, then `z^p ≡ b_0^p mod p`, so
`w = z − (d/p) ϖ^{p−j}` has `‖w‖ ≤ ‖ϖ‖^{p−j} < 1` with `d = (A b_0^p − C)/B ∈ ℚ_p`; but the
`ϖ^0`-coefficient of `w` is the unit `b_0`, and the norm gap gives `‖w‖ ≥ 1`. -/
theorem not_root_eq_sum_varpi (hj1 : 1 ≤ j) (hj : j < p) (hA : ‖(A : PadicAlgCl p)‖ = 1)
    (hB : ‖(B : PadicAlgCl p)‖ = 1) (hC : ‖(C : PadicAlgCl p)‖ = 1) {z : PadicAlgCl p}
    (hz : (A : PadicAlgCl p) * z ^ p = B * (ϖ : PadicAlgCl p) ^ j * z + C) (b : ℕ → ℚ_[p])
    (hb : z = ∑ i ∈ Finset.range p, (b i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i) : False := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hr0 := norm_varpi_pos hϖ
  have hr1 := norm_varpi_lt_one hϖ
  have hz1 : ‖z‖ = 1 := norm_eq_one_of_root hϖ hA hB.le hC hz
  have hbk : ∀ k < p, ‖(b k : PadicAlgCl p)‖ ≤ 1 := fun k hk ↦
    norm_coe_le_one_of_mul_varpi_pow hϖ hk
      ((norm_coe_mul_varpi_pow_le_norm_sum hϖ b hk).trans (by rw [← hb, hz1]))
  set y : PadicAlgCl p := ∑ i ∈ Finset.range (p - 1),
    (b (i + 1) : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i with hy
  have hzy : z = b 0 + ϖ * y := by
    have e := Finset.sum_range_succ'
      (fun i ↦ (b i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i) (p - 1)
    rw [Nat.sub_add_cancel hp1] at e
    rw [hb, e, hy, Finset.mul_sum, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hy1 : ‖y‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi ↦ ?_
    rw [norm_mul, norm_pow]
    rw [Finset.mem_range] at hi
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hbk _ (by omega))).trans
      (pow_le_one₀ (norm_nonneg _) hr1.le)
  have hϖy : ‖(ϖ : PadicAlgCl p) * y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right hr0.le hy1).trans_lt hr1
  have hb0 : ‖(b 0 : PadicAlgCl p)‖ = 1 := by
    have e : (b 0 : PadicAlgCl p) = z + -(ϖ * y) := by rw [hzy]; ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hz1]; exact hϖy.ne'),
      norm_neg, hz1, max_eq_left hϖy.le]
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out
    (⟨b 0, Valued.integer.mem_iff.2 hb0.le⟩ : 𝒪[PadicAlgCl p])
    ⟨ϖ * y, Valued.integer.mem_iff.2 hϖy.le⟩
  have hr' : ((b 0 : PadicAlgCl p) + ϖ * y) ^ p = (b 0 : PadicAlgCl p) ^ p + (ϖ * y) ^ p +
      (p : PadicAlgCl p) * (b 0) * (ϖ * y) * (r : PadicAlgCl p) := by
    have := congrArg (fun x : 𝒪[PadicAlgCl p] ↦ (x : PadicAlgCl p)) hr
    simpa using this
  have hr1' : ‖(r : PadicAlgCl p)‖ ≤ 1 := Valued.integer.mem_iff.1 r.2
  set η : PadicAlgCl p := y ^ p + (b 0) * ϖ * y * r with hη
  have hexp : z ^ p = (b 0 : PadicAlgCl p) ^ p + p * η := by
    rw [hzy, hr', mul_pow, coe_varpi_pow hϖ, hη]
    ring
  have hη1 : ‖η‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hy1
    · rw [norm_mul, norm_mul, norm_mul]
      calc ‖(b 0 : PadicAlgCl p)‖ * ‖(ϖ : PadicAlgCl p)‖ * ‖y‖ * ‖(r : PadicAlgCl p)‖ ≤
          1 * 1 * 1 * 1 := by gcongr; exact hb0.le
        _ = 1 := by ring
  have hB0 : (B : PadicAlgCl p) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hB
    exact zero_ne_one hB
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set D : ℚ_[p] := (A * b 0 ^ p - C) / B with hD
  have hDE : (B : PadicAlgCl p) * (D : PadicAlgCl p) = A * (b 0 : PadicAlgCl p) ^ p - C := by
    rw [hD, map_div₀, map_sub, map_mul, map_pow]
    field_simp
  have hDp : ((D / p : ℚ_[p]) : PadicAlgCl p) * p = D := by
    rw [map_div₀, map_natCast]
    field_simp
  have hsplit : (ϖ : PadicAlgCl p) ^ p = ϖ ^ j * ϖ ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj.le]
  set w : PadicAlgCl p := z - ((D / p : ℚ_[p]) : PadicAlgCl p) * ϖ ^ (p - j) with hw
  have hBpw : (B : PadicAlgCl p) * p * w = ϖ ^ (p - j) * ((A : PadicAlgCl p) * p * η) := by
    rw [hw]
    linear_combination (-(B : PadicAlgCl p) * z) * coe_varpi_pow hϖ +
      ((B : PadicAlgCl p) * z) * hsplit - (ϖ : PadicAlgCl p) ^ (p - j) * hz +
      ((ϖ : PadicAlgCl p) ^ (p - j) * A) * hexp - (ϖ : PadicAlgCl p) ^ (p - j) * hDE -
      ((B : PadicAlgCl p) * ϖ ^ (p - j)) * hDp
  have hw1 : ‖w‖ < 1 := by
    have e := congrArg norm hBpw
    rw [norm_mul, norm_mul, hB, one_mul, norm_mul, norm_mul, norm_mul, hA, one_mul,
      norm_pow] at e
    have hpn : 0 < ‖(p : PadicAlgCl p)‖ := norm_natCast_p_pos
    have hw' : ‖w‖ = ‖(ϖ : PadicAlgCl p)‖ ^ (p - j) * ‖η‖ :=
      mul_left_cancel₀ hpn.ne' (by rw [e]; ring)
    rw [hw']
    calc ‖(ϖ : PadicAlgCl p)‖ ^ (p - j) * ‖η‖ ≤ ‖(ϖ : PadicAlgCl p)‖ ^ (p - j) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact pow_lt_one₀ hr0.le hr1 (by omega)
  set e : ℕ → ℚ_[p] := fun k ↦ b k - if k = p - j then D / p else 0 with he
  have hwsum : w = ∑ i ∈ Finset.range p, (e i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i := by
    simp only [he, map_sub, sub_mul, Finset.sum_sub_distrib, ← hb, hw]
    congr 1
    simp [apply_ite (algebraMap ℚ_[p] (PadicAlgCl p)), ite_mul, Finset.sum_ite_eq',
      Finset.mem_range, show p - j < p by omega]
  have h0 := norm_coe_mul_varpi_pow_le_norm_sum hϖ e (m := 0) hp.out.pos
  rw [← hwsum, pow_zero, mul_one] at h0
  have he0 : e 0 = b 0 := by simp [he, show (0 : ℕ) ≠ p - j by omega]
  rw [he0, hb0] at h0
  exact absurd (h0.trans_lt hw1) (lt_irrefl 1)

end roots

/-! ## From solutions to roots -/

/-- The lifted coefficients `(−1)^j a ∈ ℚ_p` of `R`, for `a ∈ 𝔽_p`. -/
noncomputable def liftCoef (j : ℕ) (a : ZMod p) : ℚ_[p] := (-1) ^ j * (a.val : ℚ_[p])

omit hϖ in
theorem coe_liftCoef (j : ℕ) (a : ZMod p) :
    ((liftCoef j a : ℚ_[p]) : PadicAlgCl p) = (-1) ^ j * (a.val : PadicAlgCl p) := by
  simp only [liftCoef, map_mul, map_pow, map_neg, map_one, map_natCast]

omit hϖ in
theorem norm_liftCoef_le (j : ℕ) (a : ZMod p) :
    ‖((liftCoef j a : ℚ_[p]) : PadicAlgCl p)‖ ≤ 1 := by
  rw [coe_liftCoef, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    ← Subring.coe_natCast]
  exact Valued.integer.mem_iff.1 (SetLike.coe_mem _)

omit hϖ in
theorem norm_liftCoef (j : ℕ) {a : ZMod p} (ha : a ≠ 0) :
    ‖((liftCoef j a : ℚ_[p]) : PadicAlgCl p)‖ = 1 := by
  rw [coe_liftCoef, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    ← Subring.coe_natCast]
  exact norm_eq_one_of_mk_eq_algebraMap ha (mk_natCast_val a)

/-- A root `z ∈ O` of `R` gives the solution `ϖ^j t z` of `φ_j x = c x₀ + u x` over
`x₀ = t mod p`, `t^{p−1} = u₀`. -/
theorem sol_of_root {j : ℕ} (hj : j < p) {u₀ u c : ZMod p} {t z : 𝒪[PadicAlgCl p]}
    (ht : t ^ (p - 1) = ((u₀.val : ℕ) : 𝒪[PadicAlgCl p]))
    (hz : ((liftCoef 0 u₀ : ℚ_[p]) : PadicAlgCl p) * (z : PadicAlgCl p) ^ p =
      (liftCoef j u : ℚ_[p]) * (ϖ : PadicAlgCl p) ^ j * z + (liftCoef j c : ℚ_[p])) :
    ∃ h : Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * z) ∈ (crisPeriod hϖ).fil (j : ℤ),
      (crisPeriod hϖ).phi j ⟨_, h⟩ = c • Ideal.Quotient.mk (pIdeal p) t +
        u • Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * z) := by
  have hxz : Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * z) =
      Ideal.Quotient.mk (pIdeal p) ϖ ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) (t * z) := by
    rw [Int.toNat_natCast, ← map_pow, ← map_mul, mul_assoc]
  refine ⟨(crisPeriod_mem_fil hϖ).2 ⟨_, hxz.symm⟩, ?_⟩
  rw [crisPeriod_phi_eq hϖ (Int.natCast_nonneg j) (by exact_mod_cast hj) hxz]
  have key : ((-1 : 𝒪[PadicAlgCl p]) ^ j * (t * z) ^ p) =
      ((c.val : ℕ) : 𝒪[PadicAlgCl p]) * t + ((u.val : ℕ) : 𝒪[PadicAlgCl p]) * (ϖ ^ j * t * z) := by
    apply Subtype.ext
    have ht' := congrArg (fun x : 𝒪[PadicAlgCl p] ↦ (x : PadicAlgCl p)) ht
    rw [coe_liftCoef, coe_liftCoef, coe_liftCoef, pow_zero, one_mul] at hz
    simp only [SubmonoidClass.coe_pow, Subring.coe_natCast] at ht'
    push_cast
    have hs : ((-1 : PadicAlgCl p) ^ j) ^ 2 = 1 := neg_one_pow_sq (PadicAlgCl p) j
    have htp : (t : PadicAlgCl p) ^ p = (t : PadicAlgCl p) ^ (p - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    rw [mul_pow]
    linear_combination ((-1) ^ j * (z : PadicAlgCl p) ^ p) * htp +
      ((-1) ^ j * (t : PadicAlgCl p) * (z : PadicAlgCl p) ^ p) * ht' +
      ((-1) ^ j * (t : PadicAlgCl p)) * hz +
      ((u.val : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ j * t * z + (c.val : PadicAlgCl p) * t) * hs
  show ((-1) ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) (t * z) ^ p : WildPeriod p) =
    c • Ideal.Quotient.mk (pIdeal p) t + u • Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * z)
  rw [Algebra.smul_def, Algebra.smul_def, ← mk_natCast_val u, ← mk_natCast_val c,
    Int.toNat_natCast, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← key]
  simp

/-- Shifting by one solution identifies the solutions of `φ_i x = v + a x` with those of
`φ_i x = a x`. -/
def solShiftEquiv {W : Type*} [CommRing W] (E : FilteredFrobeniusModule (RingHom.id W) (0 : W))
    {i : ℤ} {a : W} {v y₁ : E} (hy₁ : ∃ h : y₁ ∈ E.fil i, E.phi i ⟨y₁, h⟩ = v + a • y₁) :
    {y : E // ∃ h : y ∈ E.fil i, E.phi i ⟨y, h⟩ = v + a • y} ≃
      {y : E // ∃ h : y ∈ E.fil i, E.phi i ⟨y, h⟩ = a • y} where
  toFun y := ⟨y.1 - y₁, by
    obtain ⟨h, hφ⟩ := y.2
    obtain ⟨h₁, hφ₁⟩ := hy₁
    refine ⟨sub_mem h h₁, ?_⟩
    have e : (⟨y.1 - y₁, sub_mem h h₁⟩ : E.fil i) = ⟨y.1, h⟩ - ⟨y₁, h₁⟩ := rfl
    rw [e, map_sub, hφ, hφ₁, smul_sub]
    abel⟩
  invFun y := ⟨y.1 + y₁, by
    obtain ⟨h, hφ⟩ := y.2
    obtain ⟨h₁, hφ₁⟩ := hy₁
    refine ⟨add_mem h h₁, ?_⟩
    have e : (⟨y.1 + y₁, add_mem h h₁⟩ : E.fil i) = ⟨y.1, h⟩ + ⟨y₁, h₁⟩ := rfl
    rw [e, map_add, hφ, hφ₁, smul_add]
    abel⟩
  left_inv y := Subtype.ext (sub_add_cancel _ _)
  right_inv y := Subtype.ext (add_sub_cancel_right _ _)

/-- **A nonzero `x₀` with `φ_0 x₀ = u₀ x₀` lifts to `t ∈ O` with `t^{p−1} = u₀`**: a lift `t₀`
is a unit (else `x₀ = 0`), so `‖t₀^{p−1} − u₀‖ ≤ ‖p‖` and Hensel (`exists_pow_eq_near`) moves it
to an exact root within `‖p‖`. -/
theorem exists_lift_pow_eq {u₀ : ZMod p} (hu₀ : u₀ ≠ 0) {x₀ : WildPeriod p} (hx₀ : x₀ ≠ 0)
    (h0 : x₀ ∈ (crisPeriod hϖ).fil 0) (hφ0 : (crisPeriod hϖ).phi 0 ⟨x₀, h0⟩ = u₀ • x₀) :
    ∃ t : 𝒪[PadicAlgCl p], t ^ (p - 1) = ((u₀.val : ℕ) : 𝒪[PadicAlgCl p]) ∧
      Ideal.Quotient.mk (pIdeal p) t = x₀ := by
  obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective x₀
  set c : 𝒪[PadicAlgCl p] := ((u₀.val : ℕ) : 𝒪[PadicAlgCl p]) with hcdef
  have hc : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap hu₀ (mk_natCast_val u₀)
  have e0 := crisPeriod_phi_eq hϖ (le_refl (0 : ℤ)) (by exact_mod_cast hp.out.pos)
    (x := Ideal.Quotient.mk (pIdeal p) t₀) (z := Ideal.Quotient.mk (pIdeal p) t₀) (by simp) h0
  have h1 : Ideal.Quotient.mk (pIdeal p) (t₀ ^ p) = Ideal.Quotient.mk (pIdeal p) (c * t₀) := by
    have := e0.symm.trans hφ0
    rw [Int.toNat_zero, pow_zero] at this
    rw [map_pow, map_mul, hcdef, mk_natCast_val, ← Algebra.smul_def]
    exact (one_mul _).symm.trans this
  rw [mk_eq_mk_iff] at h1
  push_cast at h1
  have hpn := norm_natCast_p_pos (p := p)
  have ht1 : ‖(t₀ : PadicAlgCl p)‖ = 1 := by
    refine le_antisymm (Valued.integer.mem_iff.1 t₀.2) (not_lt.1 fun hlt ↦ hx₀ ?_)
    rw [mk_eq_zero_iff]
    rcases eq_or_ne (t₀ : PadicAlgCl p) 0 with h | h
    · rw [h, norm_zero]
      exact hpn.le
    have hpos : 0 < ‖(t₀ : PadicAlgCl p)‖ := norm_pos_iff.2 h
    have hlt' : ‖(t₀ : PadicAlgCl p) ^ p‖ < ‖-((c : PadicAlgCl p) * t₀)‖ := by
      rw [norm_pow, norm_neg, norm_mul, hc, one_mul]
      exact pow_lt_self_of_lt_one₀ hpos hlt hp.out.one_lt
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt'.ne,
      max_eq_right hlt'.le, norm_neg, norm_mul, hc, one_mul] at h1
    exact h1
  have hfac : (t₀ : PadicAlgCl p) ^ p - c * t₀ = t₀ * ((t₀ : PadicAlgCl p) ^ (p - 1) - c) := by
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le, mul_comm]
  rw [hfac, norm_mul, ht1, one_mul] at h1
  obtain ⟨β, hβ, hβn⟩ := exists_pow_eq_near hc (h1.trans_lt norm_natCast_p_lt_one)
  refine ⟨β, hβ, ?_⟩
  rw [mk_eq_mk_iff, norm_sub_rev, hβn]
  exact h1

/-- **Every solution over `x₀ = t mod p` comes from a root of `R`**: the roots give `p` distinct
solutions (`eq_of_root_of_norm_sub_le`), and there are exactly `p` (`nat_card_sol_cris`). -/
theorem exists_root_eq_of_sol {j : ℕ} (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) {t : 𝒪[PadicAlgCl p]}
    (ht : t ^ (p - 1) = ((u₀.val : ℕ) : 𝒪[PadicAlgCl p])) {y : WildPeriod p}
    (hy : ∃ h : y ∈ (crisPeriod hϖ).fil (j : ℤ),
      (crisPeriod hϖ).phi j ⟨y, h⟩ = c • Ideal.Quotient.mk (pIdeal p) t + u • y) :
    ∃ z : 𝒪[PadicAlgCl p], ((liftCoef 0 u₀ : ℚ_[p]) : PadicAlgCl p) * (z : PadicAlgCl p) ^ p =
      (liftCoef j u : ℚ_[p]) * (ϖ : PadicAlgCl p) ^ j * z + (liftCoef j c : ℚ_[p]) ∧
      y = Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * z) := by
  classical
  have hp2 := hp.out.two_le
  have hj' : j ≤ p := by omega
  have hA := norm_liftCoef 0 hu₀
  have hB := norm_liftCoef j hu
  have hC := norm_liftCoef_le j c
  have hA0 : ((liftCoef 0 u₀ : ℚ_[p]) : PadicAlgCl p) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hA
    exact zero_ne_one hA
  obtain ⟨hnd, hcard⟩ := roots_nodup_card hϖ (A := liftCoef 0 u₀) (B := liftCoef j u)
    (C := liftCoef j c) (j := j) (by omega) hA hB hC
  set R := rootPoly (ϖ := ϖ) (liftCoef 0 u₀) (liftCoef j u) (liftCoef j c) j with hR
  have hroot : ∀ z ∈ R.roots, ((liftCoef 0 u₀ : ℚ_[p]) : PadicAlgCl p) * z ^ p =
      (liftCoef j u : ℚ_[p]) * (ϖ : PadicAlgCl p) ^ j * z + (liftCoef j c : ℚ_[p]) := by
    intro z hz
    have hR0 : R ≠ 0 := fun h ↦ by
      rw [h, roots_zero] at hcard
      exact hp.out.ne_zero hcard.symm
    rw [mem_roots hR0, IsRoot] at hz
    exact (eval_rootPoly_eq_zero_iff hA0 z).1 hz
  have hint : ∀ z ∈ R.roots, ‖z‖ ≤ 1 := fun z hz ↦
    norm_le_one_of_root hϖ hA hB.le hC (hroot z hz)
  have ht1 : ‖(t : PadicAlgCl p)‖ = 1 := by
    refine norm_eq_one_of_pow_eq (n := p - 1) (by omega) ?_
    rw [← SubmonoidClass.coe_pow, ht, Subring.coe_natCast, ← Subring.coe_natCast]
    exact norm_eq_one_of_mk_eq_algebraMap hu₀ (mk_natCast_val u₀)
  let toO : R.roots.toFinset → 𝒪[PadicAlgCl p] := fun z ↦
    ⟨z.1, Valued.integer.mem_iff.2 (hint z.1 (Multiset.mem_toFinset.1 z.2))⟩
  let F : R.roots.toFinset → {x : WildPeriod p // ∃ h : x ∈ (crisPeriod hϖ).fil (j : ℤ),
      (crisPeriod hϖ).phi j ⟨x, h⟩ = c • Ideal.Quotient.mk (pIdeal p) t + u • x} := fun z ↦
    ⟨Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * toO z),
      sol_of_root hϖ (by omega) ht (hroot z.1 (Multiset.mem_toFinset.1 z.2))⟩
  have hF : Function.Injective F := by
    intro z₁ z₂ h
    have h' : Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * toO z₁) =
        Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * toO z₂) := congrArg Subtype.val h
    rw [mk_eq_mk_iff] at h'
    push_cast at h'
    have e : (ϖ : PadicAlgCl p) ^ j * t * z₁.1 - ϖ ^ j * t * z₂.1 =
        (ϖ : PadicAlgCl p) ^ j * t * (z₁.1 - z₂.1) := by ring
    rw [e, norm_mul, norm_mul, ht1, mul_one, norm_pow, ← norm_varpi_pow hϖ,
      ← pow_mul_pow_sub ‖(ϖ : PadicAlgCl p)‖ hj'] at h'
    have hd := le_of_mul_le_mul_left h' (pow_pos (norm_varpi_pos hϖ) j)
    exact Subtype.ext (eq_of_root_of_norm_sub_le hϖ hj hA.le hB
      (hint z₂.1 (Multiset.mem_toFinset.1 z₂.2)) (hroot z₁.1 (Multiset.mem_toFinset.1 z₁.2))
      (hroot z₂.1 (Multiset.mem_toFinset.1 z₂.2)) hd)
  have hcS : Nat.card {x : WildPeriod p // ∃ h : x ∈ (crisPeriod hϖ).fil (j : ℤ),
      (crisPeriod hϖ).phi j ⟨x, h⟩ = c • Ideal.Quotient.mk (pIdeal p) t + u • x} = p := by
    exact (Nat.card_congr (solShiftEquiv (crisPeriod hϖ) hy)).trans (nat_card_sol_cris hϖ hu hj)
  have hcR : Nat.card R.roots.toFinset = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd, hcard]
  have : Finite {x : WildPeriod p // ∃ h : x ∈ (crisPeriod hϖ).fil (j : ℤ),
      (crisPeriod hϖ).phi j ⟨x, h⟩ = c • Ideal.Quotient.mk (pIdeal p) t + u • x} :=
    Nat.finite_of_card_ne_zero (by rw [hcS]; exact hp.out.ne_zero)
  obtain ⟨z, hz⟩ := (hF.bijective_of_nat_card_le (by rw [hcS, hcR])).2 ⟨y, hy⟩
  exact ⟨toO z, hroot z.1 (Multiset.mem_toFinset.1 z.2), (congrArg Subtype.val hz).symm⟩

/-! ## Non-splitting -/

/-- **`T*(M)` has no Galois-stable line outside the sub when `c ≠ 0`**, already for the
`σ ∈ G_{ℚ_p}` fixing `ϖ = p^{1/p}`. A line spanned by `f` with `f(e₀) ≠ 0` would make the root
`z` of `R` with `f(e_j) = ϖ^j t z` fixed by `Gal(ℚ̄_p/ℚ_p(ϖ))`, so `z ∈ ℚ_p(ϖ)`; but no root of
`R` lies there (`not_root_eq_sum_varpi`). -/
theorem not_exists_stable_line {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (hc : c ≠ 0) :
    ¬ ∃ f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ, f.hom ((1 : ZMod p), (0 : ZMod p)) ≠ 0 ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ (ϖ : PadicAlgCl p) = ϖ →
        ∃ l : ZMod p,
          (f ≫ crisPeriodGal σ hϖ).hom ((1 : ZMod p), (0 : ZMod p)) = l • f.hom (1, 0) ∧
          (f ≫ crisPeriodGal σ hϖ).hom ((0 : ZMod p), (1 : ZMod p)) = l • f.hom (0, 1) := by
  rintro ⟨f, hf0, hstab⟩
  have hp2 := hp.out.two_le
  have hj' : j ≤ p := by omega
  obtain ⟨h0, h1, hφ0, hφ1⟩ := (homExtEquiv hj1 (crisPeriod hϖ) f).2
  have h0' : f.hom ((1 : ZMod p), (0 : ZMod p)) ∈ (crisPeriod hϖ).fil 0 := h0
  have hφ0' : (crisPeriod hϖ).phi 0 ⟨f.hom (1, 0), h0'⟩ = u₀ • f.hom (1, 0) := hφ0
  have h1' : f.hom ((0 : ZMod p), (1 : ZMod p)) ∈ (crisPeriod hϖ).fil (j : ℤ) := h1
  have hφ1' : (crisPeriod hϖ).phi j ⟨f.hom (0, 1), h1'⟩ =
      c • f.hom (1, 0) + u • f.hom (0, 1) := hφ1
  obtain ⟨t, ht, htx⟩ := exists_lift_pow_eq hϖ hu₀ hf0 h0' hφ0'
  rw [← htx] at hφ1'
  obtain ⟨z, hz, hyz⟩ := exists_root_eq_of_sol hϖ hj hu₀ hu ht
    (y := f.hom ((0 : ZMod p), (1 : ZMod p))) ⟨h1', hφ1'⟩
  have hA := norm_liftCoef 0 hu₀
  have hB := norm_liftCoef j hu
  have hC := norm_liftCoef j hc
  have hz1 : ‖(z : PadicAlgCl p)‖ ≤ 1 := Valued.integer.mem_iff.1 z.2
  have ht1 : ‖(t : PadicAlgCl p)‖ = 1 := by
    refine norm_eq_one_of_pow_eq (n := p - 1) (by omega) ?_
    rw [← SubmonoidClass.coe_pow, ht]
    exact norm_eq_one_of_mk_eq_algebraMap hu₀ (mk_natCast_val u₀)
  have hfix : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ (ϖ : PadicAlgCl p) = ϖ →
      σ (z : PadicAlgCl p) = z := by
    intro σ hσ
    obtain ⟨l, e1, e2⟩ := hstab σ hσ
    have e1' : galWild σ (Ideal.Quotient.mk (pIdeal p) t) =
        l • Ideal.Quotient.mk (pIdeal p) t := by
      rw [htx]
      exact e1
    have e2' : galWild σ (Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * z)) =
        l • Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * t * z) := by
      rw [← hyz]
      exact e2
    have hgϖ : galInteger σ ϖ = ϖ := Subtype.ext (by rw [coe_galInteger_apply]; exact hσ)
    rw [galWild_mk] at e1'
    rw [galWild_mk, map_mul (galInteger σ), map_mul (galInteger σ), map_pow, hgϖ] at e2'
    have e3 : Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * galInteger σ t * galInteger σ z) =
        Ideal.Quotient.mk (pIdeal p) (ϖ ^ j * galInteger σ t * z) := by
      rw [e2', map_mul (Ideal.Quotient.mk (pIdeal p)) (ϖ ^ j * galInteger σ t),
        map_mul (Ideal.Quotient.mk (pIdeal p)) (ϖ ^ j), e1', map_mul, map_mul,
        Algebra.smul_def, Algebra.smul_def]
      ring
    rw [mk_eq_mk_iff] at e3
    push_cast at e3
    rw [coe_galInteger_apply, coe_galInteger_apply] at e3
    have e : (ϖ : PadicAlgCl p) ^ j * σ t * σ z - ϖ ^ j * σ t * z =
        (ϖ : PadicAlgCl p) ^ j * σ t * (σ z - z) := by ring
    rw [e, norm_mul, norm_mul, AlgEquiv.norm_apply, ht1, mul_one, norm_pow,
      ← norm_varpi_pow hϖ, ← pow_mul_pow_sub ‖(ϖ : PadicAlgCl p)‖ hj'] at e3
    have hd := le_of_mul_le_mul_left e3 (pow_pos (norm_varpi_pos hϖ) j)
    have hσz : ((liftCoef 0 u₀ : ℚ_[p]) : PadicAlgCl p) * (σ z) ^ p =
        (liftCoef j u : ℚ_[p]) * (ϖ : PadicAlgCl p) ^ j * σ z + (liftCoef j c : ℚ_[p]) := by
      have := congrArg σ hz
      simpa only [map_mul, map_add, map_pow, AlgEquiv.commutes, hσ] using this
    exact eq_of_root_of_norm_sub_le hϖ hj hA.le hB hz1 hσz hz hd
  obtain ⟨b, hb⟩ := exists_eq_sum_varpi_of_fixed hϖ hfix
  exact not_root_eq_sum_varpi hϖ hj1 (by omega) hA hB hC hz b hb

/-- **`T*(M)` is a non-split extension for `c ≠ 0`**: no morphism `f` with `f ∘ ι ≠ 0`
(`ι : M_0(u₀) → M`) spans a `G_{ℚ_p}`-stable line. -/
theorem not_exists_galois_splitting {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (hc : c ≠ 0) :
    ¬ ∃ f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ, extIncl j hj1 u₀ u c ≫ f ≠ 0 ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ l : ZMod p,
        ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal σ hϖ).hom m = l • f.hom m := by
  rintro ⟨f, hf, hst⟩
  refine not_exists_stable_line hϖ hj1 hj hu₀ hu hc ⟨f, fun h ↦ hf ?_, fun σ _ ↦ ?_⟩
  · refine hom_ext (LinearMap.ext_ring ?_)
    exact h
  · obtain ⟨l, hl⟩ := hst σ
    exact ⟨l, hl _, hl _⟩

/-! ## The converse -/

/-- **For `c = 0`, `T*(M)` splits**: `x₀ = t mod p` (`t^{p−1} = u₀`) and `x_j = 0` give `f` with
`f ∘ ι ≠ 0`, and `σ t = η t` with `η^{p−1} = 1` makes its line `G_{ℚ_p}`-stable, with
eigenvalue `η mod p`. -/
theorem exists_galois_splitting_of_c_eq_zero {j : ℕ} (hj1 : 1 ≤ j) {u₀ u : ZMod p}
    (hu₀ : u₀ ≠ 0) :
    ∃ f : extModule j hj1 u₀ u 0 ⟶ crisPeriod hϖ, extIncl j hj1 u₀ u 0 ≫ f ≠ 0 ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ l : ZMod p,
        ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal σ hϖ).hom m = l • f.hom m := by
  have hp2 := hp.out.two_le
  have hc : ‖(((u₀.val : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_mk_eq_algebraMap hu₀ (mk_natCast_val u₀)
  obtain ⟨t, ht⟩ := exists_pow_eq_of_norm_eq_one hc
  have ht1 : ‖(t : PadicAlgCl p)‖ = 1 := by
    refine norm_eq_one_of_pow_eq (n := p - 1) (by omega) ?_
    rw [← SubmonoidClass.coe_pow, ht]
    exact hc
  have ht0 : t ≠ 0 := fun h ↦ by
    rw [h, ZeroMemClass.coe_zero, norm_zero] at ht1
    exact zero_ne_one ht1
  have h0 : Ideal.Quotient.mk (pIdeal p) t ∈ (crisPeriod hϖ).fil 0 :=
    (crisPeriod_mem_fil hϖ).2 ⟨Ideal.Quotient.mk (pIdeal p) t, by simp⟩
  have hφ0 : (crisPeriod hϖ).phi 0 ⟨_, h0⟩ = u₀ • Ideal.Quotient.mk (pIdeal p) t := by
    rw [crisPeriod_phi_eq hϖ (le_refl (0 : ℤ)) (by exact_mod_cast hp.out.pos)
      (z := Ideal.Quotient.mk (pIdeal p) t) (by simp) h0, Int.toNat_zero, pow_zero]
    refine (one_mul (M := WildPeriod p) _).trans ?_
    have ht' : t ^ p = t ^ (p - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    rw [← map_pow, ht', ht, map_mul, mk_natCast_val, Algebra.smul_def]
  obtain ⟨f, hf⟩ : ∃ f : extModule j hj1 u₀ u 0 ⟶ crisPeriod hϖ,
      ((homExtEquiv hj1 (crisPeriod hϖ) f : crisPeriod hϖ × crisPeriod hϖ)) =
        (Ideal.Quotient.mk (pIdeal p) t, 0) :=
    ⟨(homExtEquiv hj1 (crisPeriod hϖ)).symm
      ⟨(Ideal.Quotient.mk (pIdeal p) t, 0), h0, zero_mem _, hφ0, by
        rw [zero_smul, smul_zero, add_zero]
        exact ((crisPeriod hϖ).phi j).map_zero⟩, by rw [Equiv.apply_symm_apply]; rfl⟩
  have hf10 : f.hom ((1 : ZMod p), (0 : ZMod p)) = Ideal.Quotient.mk (pIdeal p) t :=
    congrArg Prod.fst hf
  have hf01 : f.hom ((0 : ZMod p), (1 : ZMod p)) = 0 := congrArg Prod.snd hf
  have hne : (Ideal.Quotient.mk (pIdeal p) t : WildPeriod p) ≠ 0 := fun h ↦ by
    rw [mk_eq_zero_iff, ht1] at h
    exact (not_le.2 norm_natCast_p_lt_one) h
  refine ⟨f, fun h ↦ hne (hf10.symm.trans (congrArg (fun g ↦ g.hom (1 : ZMod p)) h)), fun σ ↦ ?_⟩
  obtain ⟨η, hη, hη1⟩ := exists_galInteger_eq_mul_of_pow σ ht0 (n := p - 1) (by
    rw [← SubmonoidClass.coe_pow, ht, Subring.coe_natCast, map_natCast])
  set l := redRoot (η : PadicAlgCl p)
  have key : galWild σ (Ideal.Quotient.mk (pIdeal p) t) = l • Ideal.Quotient.mk (pIdeal p) t := by
    rw [galWild_mk, hη, map_mul, mk_eq_algebraMap_redRoot hη1, Algebra.smul_def, mul_comm]
  have k1 : (f ≫ crisPeriodGal σ hϖ).hom ((1 : ZMod p), (0 : ZMod p)) = l • f.hom (1, 0) :=
    (congrArg (galWild σ) hf10).trans (key.trans (congrArg (fun x : WildPeriod p ↦ l • x)
      hf10.symm))
  have k0 : (f ≫ crisPeriodGal σ hϖ).hom ((0 : ZMod p), (1 : ZMod p)) = l • f.hom (0, 1) :=
    (congrArg (galWild σ) hf01).trans ((map_zero _).trans ((smul_zero l).symm.trans
      (congrArg (fun x : WildPeriod p ↦ l • x) hf01.symm)))
  refine ⟨l, fun m ↦ ?_⟩
  have e3 : m.1 • (l • f.hom ((1 : ZMod p), (0 : ZMod p))) +
      m.2 • (l • f.hom ((0 : ZMod p), (1 : ZMod p))) =
        l • (m.1 • f.hom ((1 : ZMod p), (0 : ZMod p)) +
          m.2 • f.hom ((0 : ZMod p), (1 : ZMod p))) := by
    rw [smul_add, smul_comm m.1 l, smul_comm m.2 l]
  exact (extHom_apply hj1 (f ≫ crisPeriodGal σ hϖ) m).trans
    ((congrArg₂ (fun a b : crisPeriod hϖ ↦ m.1 • a + m.2 • b) k1 k0).trans
      (e3.trans (congrArg (fun x : crisPeriod hϖ ↦ l • x) (extHom_apply hj1 f m).symm)))

/-- **`T*(M)` splits as a `G_{ℚ_p}`-module exactly when `c = 0`** (`1 ≤ j ≤ p − 2`,
`u₀, u ≠ 0`): a `G_{ℚ_p}`-stable line on which restriction to `M_0(u₀)` is nonzero exists iff
`c = 0`. -/
theorem galois_splitting_iff {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) :
    (∃ f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ, extIncl j hj1 u₀ u c ≫ f ≠ 0 ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ l : ZMod p,
        ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal σ hϖ).hom m = l • f.hom m) ↔ c = 0 := by
  refine ⟨fun h ↦ by_contra fun hc ↦ not_exists_galois_splitting hϖ hj1 hj hu₀ hu hc h, ?_⟩
  rintro rfl
  exact exists_galois_splitting_of_c_eq_zero hϖ hj1 hu₀

end TauTrack.FontaineLaffaille
