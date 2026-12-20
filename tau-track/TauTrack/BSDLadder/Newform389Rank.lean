module

public import TauTrack.BSDLadder.Newform389
public import TauTrack.BSDLadder.Newform389Shell778
public import TauTrack.BSDLadder.Newform389Bound
public import TauTrack.BSDLadder.Rank389Poly
public import TauTrack.BSDLadder.Rank389Clause

/-!
# The theta newform of level 389 has analytic rank exactly two

`newform389 = ½ Σ vₖ θₖ` (`Newform389.lean`). Here its remaining coefficients and bounds are
read off the lattices, and the second-derivative criterion of `Rank389Mellin.lean` is applied to
it with no input.

* `qExpansion_newform389_coeff_389`: **`a₃₈₉ = 1`**, from the shells `Q = 778` of the fourteen
  lattices with `vₖ ≠ 0` (`Newform389Shell778.lean`).
* `abs_R_le`, `abs_cθ_le`: **`|aₘ| ≤ 252 m²` for every `m`**: `|aₘ| ≤ ½ Σ |vₖ| rₖ(2m)` and the
  box bound `rₖ(n) ≤ 9 n²` (`Newform389Bound.lean`).
* `series389θ_ge`: **`Σ aₘ K(m x) ≥ 0.43`**, `x = 2π/√389`: the terms `m ≤ 20` as in
  `Rank389Clause.series389_ge` (the coefficients agree with those of 389a1, `an389`), the terms
  `21 ≤ m ≤ 66` with `|aₘ| ≤ m²` (read off `an389`), the tail `m ≥ 67` with `|aₘ| ≤ 252 m²`.
* `analyticRank_newform389`: **the analytic rank of `newform389` is exactly 2**, unconditionally
  (`analyticRank_eq_two_of_series_C`; the lower bound is S52's modular-symbols certificate).
* `card389_*`, `traces389_below_62`, `traces389_at_389`: **witnesses for the trace input
  `Traces389 newform389`**: `a_p(f) = p − #E(𝔽_p)_aff` for the eighteen primes `p ≤ 61`
  (point counts by the kernel) and `a₃₈₉(f) = 1` = the trace at the bad prime.
* `analyticOrderNatAt_eq_finrank_389a1_theta`: with `Traces389 newform389` (Eichler–Shimura for
  this form), the rank clause of BSD for 389a1.

## The named input

Only the last item uses one: `Traces389 newform389` (Rank389Clause), `a_p(f) = a_p(E)` at every
prime. True: Eichler–Shimura for `X₀(389)` (`[memory]`), equivalently the modularity of 389a1. It
does not contain the conclusion (it says nothing about `L` at `s = 1` or about `E(ℚ)`). Witness:
`traces389_below_62` and `traces389_at_389`.

Lane D of the 8 Dec 2026 push (round 3).

**Update (14 Dec 2026).** The named inputs of the 389a1 strand are theorems: `coeffs389 : Coeffs389`,
`rel389`, `traces389` and the rank clause `analyticOrderNatAt_eq_finrank_389a1` with no hypothesis are in
`BSDLadder/Coeffs389/Proof.lean` (Kronecker certificate to `q⁶⁵⁰`). The conditional statements of this file
are kept as stated; they are the steps of that proof.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real WeierstrassCurve TauCeti HeckeRing.GL2 ArithmeticFunction Filter

noncomputable section

namespace TauTrack.BSDLadder.Newform389

open TauTrack.S51 TauTrack.S52 TauTrack.S56 TauTrack.BSDLadder.Rank389

/-! ### `a₃₈₉ = 1` -/

theorem R_389 : R 389 = 2 := by
  have e : (2 * ((389 : ℕ) : ℤ)) = 778 := by norm_num
  simp only [R, e, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [vv, vList, rep_778_0, rep_778_1, rep_778_2, rep_778_4, rep_778_5, rep_778_6, rep_778_8,
    rep_778_9, rep_778_11, rep_778_13, rep_778_14, rep_778_15, rep_778_17, rep_778_20]

/-- **`a₃₈₉ = 1`.** -/
theorem qExpansion_newform389_coeff_389 :
    (qExpansion 1 newform389.toCuspForm).coeff 389 = 1 := by
  rw [qExpansion_newform389_coeff, R_389]
  norm_num

/-! ### The coefficient bound -/

theorem R_zero : R 0 = 0 := by
  have h := qExpansion_newform389_coeff_eq 0 (by norm_num)
  rw [qExpansion_newform389_coeff] at h
  have h' : (R 0 : ℂ) = 0 := by simpa [an389] using h
  exact_mod_cast h'

theorem abs_vv_le (k : ℕ) : |vv k| ≤ 1 := by
  rcases lt_or_ge k 22 with hk | hk
  · interval_cases k <;> simp [vv, vList]
  · rw [vv_eq_zero k hk]
    simp

/-- **`|R(m)| ≤ 504 m²`.** -/
theorem abs_R_le (m : ℕ) : |R m| ≤ 504 * (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [R_zero]
  have hb : ∀ k ∈ Finset.range 22, |vv k * (rep (Gs k) (2 * m) : ℤ)| ≤ |vv k| * (36 * m ^ 2) := by
    intro k hk
    rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := rep_Gs_le k (Finset.mem_range.mp hk) (2 * m) (by omega)
    have e : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
    rw [e] at h
    have h' : ((rep (Gs k) (2 * m) : ℕ) : ℤ) ≤ ((9 * (2 * m) ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    linarith
  calc |R m| ≤ ∑ k ∈ Finset.range 22, |vv k * (rep (Gs k) (2 * m) : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range 22, |vv k| * (36 * m ^ 2) := Finset.sum_le_sum hb
    _ = (∑ k ∈ Finset.range 22, |vv k|) * (36 * m ^ 2) := by rw [Finset.sum_mul]
    _ = 504 * (m : ℤ) ^ 2 := by
        simp [Finset.sum_range_succ, vv, vList]
        ring

/-- The real coefficients `aₘ = R(m)/2` of the newform. -/
def cθ (m : ℕ) : ℝ := (R m : ℝ) / 2

theorem coeff_newform389_eq_cθ (m : ℕ) :
    (qExpansion 1 newform389.toCuspForm).coeff m = (cθ m : ℂ) := by
  rw [qExpansion_newform389_coeff, cθ]
  push_cast
  ring

/-- **`|aₘ| ≤ 252 m²` for every `m`.** -/
theorem abs_cθ_le (m : ℕ) : |cθ m| ≤ 252 * (m : ℝ) ^ 2 := by
  have h := abs_R_le m
  have h' : |(R m : ℝ)| ≤ 504 * (m : ℝ) ^ 2 := by exact_mod_cast h
  rw [cθ, abs_div, abs_two]
  linarith

theorem cθ_eq (m : ℕ) (hm : m < 67) : cθ m = (an389.getD m 0 : ℝ) := by
  have h := qExpansion_newform389_coeff_eq m hm
  rw [coeff_newform389_eq_cθ] at h
  exact_mod_cast h

theorem an389_sq : ∀ m < 67, |an389.getD m 0| ≤ (m : ℤ) ^ 2 := by decide

theorem v389_eq : ∀ m < 21, an389.getD m 0 = v389.getD m 0 := by decide

theorem cθ_eq_c389 (m : ℕ) (hm : m < 21) : cθ m = c389 m := by
  rw [cθ_eq m (by omega), c389, LFunction_E389Q_eq m hm, v389_eq m hm]

/-! ### The series -/

/-- `|aₘ K(m x)| ≤ B · 2 · 3.1392³ · 0.7272^m` when `|aₘ| ≤ B m²`, `m ≥ 1`. -/
theorem abs_term_le {m : ℕ} (hm : 1 ≤ m) {a B : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ B * (m : ℝ) ^ 2) :
    |a * K (m * x389)| ≤ B * (2 * 3.1392 ^ 3) * 0.7272 ^ m := by
  have hK := K_mul_x389_le m hm
  have hK0 := K_nonneg (m * x389)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [abs_mul, abs_of_nonneg hK0]
  calc |a| * K (m * x389) ≤ B * (m : ℝ) ^ 2 * (2 * 0.7272 ^ m * 3.1392 ^ 3 / (m : ℝ) ^ 3) :=
        mul_le_mul ha hK hK0 (by positivity)
    _ = B * (2 * 3.1392 ^ 3) * 0.7272 ^ m / m := by
        field_simp
    _ ≤ B * (2 * 3.1392 ^ 3) * 0.7272 ^ m := div_le_self (by positivity) hm1

theorem summableθ : Summable fun m : ℕ ↦ cθ m * K (m * x389) :=
  summable_c_mul_K_C (by norm_num) abs_cθ_le

/-- The tail `m ≥ 67`. -/
theorem tailθ_ge :
    -(252 * (2 * 3.1392 ^ 3) * 0.7272 ^ 67 / (1 - 0.7272)) ≤
      ∑' m : ℕ, cθ (m + 67) * K (((m + 67 : ℕ) : ℝ) * x389) := by
  have hs := (summable_nat_add_iff (f := fun m : ℕ ↦ cθ m * K (m * x389)) 67).2 summableθ
  have hg : Summable fun m : ℕ ↦ -(252 * (2 * 3.1392 ^ 3) * 0.7272 ^ 67) * (0.7272 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgeom : ∑' m : ℕ, -(252 * (2 * 3.1392 ^ 3) * 0.7272 ^ 67) * (0.7272 : ℝ) ^ m =
      -(252 * (2 * 3.1392 ^ 3) * 0.7272 ^ 67 / (1 - 0.7272)) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [← hgeom]
  refine hg.tsum_le_tsum (fun m ↦ ?_) hs
  have h := (abs_term_le (m := m + 67) (by omega) (by norm_num : (0 : ℝ) ≤ 252)
    (abs_cθ_le _)).trans_eq (by ring : (252 : ℝ) * (2 * 3.1392 ^ 3) * 0.7272 ^ (m + 67) =
      252 * (2 * 3.1392 ^ 3) * 0.7272 ^ 67 * 0.7272 ^ m)
  have habs := neg_abs_le (cθ (m + 67) * K (((m + 67 : ℕ) : ℝ) * x389))
  linarith

/-- The middle terms `21 ≤ m ≤ 66`. -/
theorem midθ_ge :
    -((2 * 3.1392 ^ 3) * (0.7272 ^ 21 / (1 - 0.7272))) ≤
      ∑ m ∈ Finset.Ico 21 67, cθ m * K (m * x389) := by
  have hterm : ∀ m ∈ Finset.Ico 21 67,
      -((2 * 3.1392 ^ 3) * (0.7272 : ℝ) ^ m) ≤ cθ m * K (m * x389) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hc : |cθ m| ≤ 1 * (m : ℝ) ^ 2 := by
      rw [cθ_eq m hm.2, one_mul]
      exact_mod_cast an389_sq m hm.2
    have h := abs_term_le (m := m) (by omega) (by norm_num : (0 : ℝ) ≤ 1) hc
    have habs := neg_abs_le (cθ m * K (m * x389))
    linarith
  have hgeom : ∑ m ∈ Finset.Ico 21 67, (0.7272 : ℝ) ^ m ≤ 0.7272 ^ 21 / (1 - 0.7272) := by
    rw [geom_sum_Ico (by norm_num) (by norm_num)]
    have h1 : ((0.7272 : ℝ) ^ 67 - 0.7272 ^ 21) / (0.7272 - 1) =
        (0.7272 ^ 21 - 0.7272 ^ 67) / (1 - 0.7272) := by
      rw [div_eq_div_iff (by norm_num) (by norm_num)]
      ring
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have : (0 : ℝ) ≤ 0.7272 ^ 67 := by positivity
    linarith
  calc -((2 * 3.1392 ^ 3) * (0.7272 ^ 21 / (1 - 0.7272)))
      ≤ -((2 * 3.1392 ^ 3) * ∑ m ∈ Finset.Ico 21 67, (0.7272 : ℝ) ^ m) := by
        have : (0 : ℝ) ≤ 2 * 3.1392 ^ 3 := by norm_num
        nlinarith
    _ = ∑ m ∈ Finset.Ico 21 67, -((2 * 3.1392 ^ 3) * (0.7272 : ℝ) ^ m) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    _ ≤ ∑ m ∈ Finset.Ico 21 67, cθ m * K (m * x389) := Finset.sum_le_sum hterm

/-- **`Σ aₘ K(m x) ≥ 0.43`** for the theta newform. -/
theorem series389θ_ge : (0.43 : ℝ) ≤ ∑' m : ℕ, cθ m * K (m * x389) := by
  rw [← summableθ.sum_add_tsum_nat_add 67, ← Finset.sum_range_add_sum_Ico _ (by norm_num :
    21 ≤ 67)]
  have ht := tailθ_ge
  have hm := midθ_ge
  have hhead : ∑ m ∈ Finset.range 21, cθ m * K (m * x389) =
      ∑ m ∈ Finset.range 21, c389 m * K (m * x389) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [cθ_eq_c389 m (Finset.mem_range.mp hm)]
  rw [hhead]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have f1 : (3.779 : ℝ) ≤ c389 1 * K (((1 : ℕ) : ℝ) * x389) := by
    rw [c389, a389_one]; simpa using K_x389_ge
  have f2 : -(2 * 1.0064 : ℝ) ≤ c389 2 * K (((2 : ℕ) : ℝ) * x389) := by
    rw [c389, a389_two]; push_cast; linarith [K_two_x389_le]
  have f3 : -(2 * 0.3167 : ℝ) ≤ c389 3 * K (((3 : ℕ) : ℝ) * x389) := by
    rw [c389, a389_three]; push_cast; linarith [K_three_x389_le]
  have f4 := term_ge 4 (by norm_num) a389_four
  have f5 := term_ge 5 (by norm_num) a389_five
  have f6 := term_ge 6 (by norm_num) a389_six
  have f7 := term_ge 7 (by norm_num) a389_seven
  have f8 := term_ge 8 (by norm_num) a389_eight
  have f9 := term_ge 9 (by norm_num) a389_nine
  have f10 := term_ge 10 (by norm_num) a389_ten
  have f11 := term_ge 11 (by norm_num) a389_eleven
  have f12 := term_ge 12 (by norm_num) a389_twelve
  have f13 := term_ge 13 (by norm_num) a389_thirteen
  have f14 := term_ge 14 (by norm_num) a389_fourteen
  have f15 := term_ge 15 (by norm_num) a389_fifteen
  have f16 := term_ge 16 (by norm_num) a389_sixteen
  have f17 := term_ge 17 (by norm_num) a389_seventeen
  have f18 := term_ge 18 (by norm_num) a389_eighteen
  have f19 := term_ge 19 (by norm_num) a389_nineteen
  have f20 := term_ge 20 (by norm_num) a389_twenty
  norm_num at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 ht hm ⊢
  have f0 : c389 0 * K 0 = 0 := by simp [c389]
  linarith

/-! ### Rank two -/

/-- **The analytic rank of the theta newform of level 389 is exactly 2.** -/
theorem analyticRank_newform389 :
    newform389.analyticRank (by norm_num : (0 : ℤ) < 2) = 2 :=
  analyticRank_eq_two_of_series_C newform389_χ qExpansion_newform389_coeff_two
    qExpansion_newform389_coeff_389 coeff_newform389_eq_cθ (by norm_num) abs_cθ_le
    (lt_of_lt_of_le (by norm_num) series389θ_ge).ne'

/-! ### Witnesses for the trace input -/

theorem card389_23 : Nat.card (Pts389 23) = 27 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_29 : Nat.card (Pts389 29) = 35 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_31 : Nat.card (Pts389 31) = 27 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_37 : Nat.card (Pts389 37) = 45 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_41 : Nat.card (Pts389 41) = 44 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_43 : Nat.card (Pts389 43) = 31 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_47 : Nat.card (Pts389 47) = 49 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_53 : Nat.card (Pts389 53) = 59 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_59 : Nat.card (Pts389 59) = 56 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card389_61 : Nat.card (Pts389 61) = 69 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `a_p(f) = p − #E(𝔽_p)_aff` from a point count and the coefficient list. -/
theorem trace_of_card {p : ℕ} [Fact p.Prime] (hp : p < 67) {n : ℕ} (hn : Nat.card (Pts389 p) = n)
    (h : an389.getD p 0 = (p : ℤ) - n) :
    (qExpansion 1 newform389.toCuspForm).coeff p =
      ((curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) := by
  rw [qExpansion_newform389_coeff_eq p hp, frobeniusTrace_curve389a1, hn, h]

/-- **Witness for `Traces389 newform389`**: it holds at the eighteen primes `p ≤ 61`. -/
theorem traces389_below_62 (p : ℕ) [Fact p.Prime] (hp : p ≤ 61) :
    (qExpansion 1 newform389.toCuspForm).coeff p =
      ((curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) := by
  have hpr : p.Prime := Fact.out
  interval_cases p <;> first
    | (norm_num at hpr; done)
    | exact trace_of_card (by norm_num) card389_two (by decide)
    | exact trace_of_card (by norm_num) card389_three (by decide)
    | exact trace_of_card (by norm_num) card389_five (by decide)
    | exact trace_of_card (by norm_num) card389_seven (by decide)
    | exact trace_of_card (by norm_num) card389_eleven (by decide)
    | exact trace_of_card (by norm_num) card389_thirteen (by decide)
    | exact trace_of_card (by norm_num) card389_seventeen (by decide)
    | exact trace_of_card (by norm_num) card389_nineteen (by decide)
    | exact trace_of_card (by norm_num) card389_23 (by decide)
    | exact trace_of_card (by norm_num) card389_29 (by decide)
    | exact trace_of_card (by norm_num) card389_31 (by decide)
    | exact trace_of_card (by norm_num) card389_37 (by decide)
    | exact trace_of_card (by norm_num) card389_41 (by decide)
    | exact trace_of_card (by norm_num) card389_43 (by decide)
    | exact trace_of_card (by norm_num) card389_47 (by decide)
    | exact trace_of_card (by norm_num) card389_53 (by decide)
    | exact trace_of_card (by norm_num) card389_59 (by decide)
    | exact trace_of_card (by norm_num) card389_61 (by decide)

/-- **Witness for `Traces389 newform389` at the bad prime**: `a₃₈₉(f) = 1` is the trace of
Frobenius of the nodal reduction (split multiplicative). -/
theorem traces389_at_389 :
    (qExpansion 1 newform389.toCuspForm).coeff 389 =
      ((curve389a1.map (Int.castRingHom (ZMod 389))).frobeniusTrace : ℂ) := by
  rw [qExpansion_newform389_coeff_389, ← LFunction_E389Q_prime_eq_trace 389, a389_389]
  simp

/-- **The rank clause of BSD for 389a1 from the trace input for the theta newform**: every
continuation of `L(E, s)` to an open set containing 1 vanishes there to order
`rank E(ℚ) = 2`. -/
theorem analyticOrderNatAt_eq_finrank_389a1_theta (htr : Traces389 newform389) ⦃F : ℂ → ℂ⦄
    ⦃U : Set ℂ⦄ (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = Module.finrank ℤ E389Q.toAffine.Point :=
  analyticOrderNatAt_eq_finrank_389a1_of_traces newform389_χ htr hF h₁

end TauTrack.BSDLadder.Newform389
