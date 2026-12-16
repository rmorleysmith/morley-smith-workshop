/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankThree.K3
import TauTrack.RankTwoTwist.KGrid

/-!
# Two-sided bounds for `Σ aₘ K₃(m x)` from lines on a grid

`RankTwoTwist/KGrid.lean` one power of `log` higher. On a grid `1 = g₀ < g₁ < ⋯ < g_G`,
`K₃(y) = ∫₁^∞ log³ t · e^{−yt} dt` is bounded

* `sum_piece3_le_K3`: **from below** by lines `0 ≤ α + βt ≤ log t` on each `[gᵢ, gᵢ₊₁]` (chords);
* `K3_le_sum_piece3`: **from above** by lines `log t ≤ α + βt` on each `[gᵢ, gᵢ₊₁]` and on
  `[g_G, ∞)` (tangents);

each piece being `∫ₐᵇ (α + βt)³ e^{−yt} dt = e^{−ya} Q(a) − e^{−yb} Q(b)` in closed form
(`K3.lean`). Summed over `m` with `y = m x`, the pieces at a grid point `a` are four power series in
`z = e^{−xa}` (`sum_mul_exp_cubQ`):

  `Σₘ wₘ e^{−mxa} Q_{mx}(a) = ℓ³ x⁻¹ H₁(z) + 3βℓ² x⁻² H₂(z) + 6β²ℓ x⁻³ H₃(z) + 6β³ x⁻⁴ H₄(z)`,
  `ℓ = α + βa`, `H_s(z) = Σ_{m ≤ M} wₘ m⁻ˢ zᵐ` (`RankTwoTwist.Grid.H`);

and `sum_c_mul_K3_ge` bounds `Σ_{m ≤ M} cₘ K₃(m x)` below by the chords for `cₘ > 0` and the
tangents for `cₘ < 0`, in terms of `H_s` at the grid points. The comparison of `log` with its chords
and tangents is concavity (`RankTwoTwist.Grid.line_le_log`, `log_le_tangent`).
-/

open Real MeasureTheory Set Filter Topology
open TauTrack.RankTwoTwist.Grid (H pos neg line_le_log line_nonneg log_le_tangent one_le_grid)

noncomputable section

namespace TauTrack.RankThree.Grid3

/-- The closed form `e^{−ya} Q(a) − e^{−yb} Q(b)` of `∫ₐᵇ (α + βt)³ e^{−yt} dt`. -/
def piece3 (α β y a b : ℝ) : ℝ := exp (-y * a) * cubQ α β y a - exp (-y * b) * cubQ α β y b

/-! ### The pieces -/

theorem piece3_eq_integral (α β : ℝ) {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    piece3 α β y a b = ∫ t in a..b, (α + β * t) ^ 3 * exp (-y * t) :=
  (integral_cub_mul_exp_interval α β hy a b).symm

theorem piece3_le_integral {α β y a b : ℝ} (hy : 0 < y) (ha : 0 < a) (hab : a ≤ b)
    (hline : ∀ t ∈ Icc a b, 0 ≤ α + β * t ∧ α + β * t ≤ log t) :
    piece3 α β y a b ≤ ∫ t in a..b, log t ^ 3 * exp (-y * t) := by
  rw [piece3_eq_integral α β hy]
  refine intervalIntegral.integral_mono_on hab
    ((by fun_prop : Continuous fun t : ℝ ↦ (α + β * t) ^ 3 * exp (-y * t)).intervalIntegrable a b)
    (intervalIntegrable_log_cube_mul_exp y ha (ha.trans_le hab)) fun t ht ↦ ?_
  obtain ⟨h0, h1⟩ := hline t ht
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 3) (exp_pos _).le

theorem integral_le_piece3 {α β y a b : ℝ} (hy : 0 < y) (ha : 1 ≤ a) (hab : a ≤ b)
    (hline : ∀ t, 1 ≤ t → log t ≤ α + β * t) :
    ∫ t in a..b, log t ^ 3 * exp (-y * t) ≤ piece3 α β y a b := by
  rw [piece3_eq_integral α β hy]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  refine intervalIntegral.integral_mono_on hab
    (intervalIntegrable_log_cube_mul_exp y ha0 (ha0.trans_le hab))
    ((by fun_prop : Continuous fun t : ℝ ↦ (α + β * t) ^ 3 * exp (-y * t)).intervalIntegrable a b)
    fun t ht ↦ ?_
  have ht1 : 1 ≤ t := ha.trans ht.1
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (log_nonneg ht1) (hline t ht1) 3)
    (exp_pos _).le

/-- `∫₁^{g_n} log³ t e^{−yt} dt` is the sum of the integrals over the pieces. -/
theorem integral_grid_eq3 {y : ℝ} {G : ℕ} {g : ℕ → ℝ} (hg0 : g 0 = 1)
    (hmono : ∀ i < G, g i ≤ g (i + 1)) :
    ∀ n ≤ G, ∫ t in (1 : ℝ)..g n, log t ^ 3 * exp (-y * t) =
      ∑ i ∈ Finset.range n, ∫ t in g i..g (i + 1), log t ^ 3 * exp (-y * t) := by
  have h1 := one_le_grid hg0 hmono
  intro n hn
  induction n with
  | zero => simp [hg0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_cube_mul_exp y one_pos (zero_lt_one.trans_le (h1 n (by omega))))
      (intervalIntegrable_log_cube_mul_exp y (zero_lt_one.trans_le (h1 n (by omega)))
        (zero_lt_one.trans_le (h1 (n + 1) hn)))).symm

/-- **`K₃(y)` is at least the sum of the pieces of lines `0 ≤ α + βt ≤ log t`.** -/
theorem sum_piece3_le_K3 {y : ℝ} (hy : 0 < y) (G : ℕ) (g α β : ℕ → ℝ) (hg0 : g 0 = 1)
    (hmono : ∀ i < G, g i ≤ g (i + 1))
    (hline : ∀ i < G, ∀ t ∈ Icc (g i) (g (i + 1)), 0 ≤ α i + β i * t ∧ α i + β i * t ≤ log t) :
    ∑ i ∈ Finset.range G, piece3 (α i) (β i) y (g i) (g (i + 1)) ≤ K3 y := by
  have h1 := one_le_grid hg0 hmono
  calc ∑ i ∈ Finset.range G, piece3 (α i) (β i) y (g i) (g (i + 1))
      ≤ ∑ i ∈ Finset.range G, ∫ t in g i..g (i + 1), log t ^ 3 * exp (-y * t) :=
        Finset.sum_le_sum fun i hi ↦ piece3_le_integral hy
          (zero_lt_one.trans_le (h1 i (by simp at hi; omega))) (hmono i (by simpa using hi))
          (hline i (by simpa using hi))
    _ = ∫ t in (1 : ℝ)..g G, log t ^ 3 * exp (-y * t) := (integral_grid_eq3 hg0 hmono G le_rfl).symm
    _ ≤ K3 y := by
        rw [intervalIntegral.integral_of_le (h1 G le_rfl), K3]
        refine setIntegral_mono_set (integrableOn_K3 hy)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦
            log_cube_mul_exp_nonneg y ht.out.le)) (Eventually.of_forall fun t ht ↦ ?_)
        exact (show (1 : ℝ) < t from ht.1 : t ∈ Ioi (1 : ℝ))

/-- **`K₃(y)` is at most the sum of the pieces of lines `log t ≤ α + βt`**, the last on
`[g_G, ∞)`. -/
theorem K3_le_sum_piece3 {y : ℝ} (hy : 0 < y) (G : ℕ) (g α β : ℕ → ℝ) (hg0 : g 0 = 1)
    (hmono : ∀ i < G, g i ≤ g (i + 1))
    (hline : ∀ i ≤ G, ∀ t, 1 ≤ t → log t ≤ α i + β i * t) :
    K3 y ≤ ∑ i ∈ Finset.range G, piece3 (α i) (β i) y (g i) (g (i + 1)) +
      exp (-y * g G) * cubQ (α G) (β G) y (g G) := by
  have h1 := one_le_grid hg0 hmono
  have hG := h1 G le_rfl
  have hsplit : K3 y = (∫ t in (1 : ℝ)..g G, log t ^ 3 * exp (-y * t)) +
      ∫ t in Ioi (g G), log t ^ 3 * exp (-y * t) := by
    rw [K3, intervalIntegral.integral_of_le hG, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi ((integrableOn_K3 hy).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_K3 hy).mono_set (Ioi_subset_Ioi hG)), Ioc_union_Ioi_eq_Ioi hG]
  rw [hsplit, integral_grid_eq3 hg0 hmono G le_rfl]
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) ?_
  · have hi' : i < G := by simpa using hi
    exact integral_le_piece3 hy (h1 i hi'.le) (hmono i hi') (hline i hi'.le)
  · have hnn : ∀ t, g G < t → 0 ≤ α G + β G * t := fun t ht ↦
      (log_nonneg (hG.trans ht.le)).trans (hline G le_rfl t (hG.trans ht.le))
    rw [← integral_Ioi_cub_mul_exp hy hnn]
    refine setIntegral_mono_on ((integrableOn_K3 hy).mono_set (Ioi_subset_Ioi hG))
      (integrableOn_cub_mul_exp hy hnn) measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : 1 ≤ t := hG.trans (le_of_lt ht)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (log_nonneg ht1) (hline G le_rfl t ht1) 3) (exp_pos _).le

/-! ### Sums over `m` -/

/-- `T₃(ℓ, β; H₁, …, H₄) = ℓ³ u H₁ + 3βℓ² u² H₂ + 6β²ℓ u³ H₃ + 6β³ u⁴ H₄`, `u = 1/x`. -/
def T3 (ℓ β u h₁ h₂ h₃ h₄ : ℝ) : ℝ :=
  ℓ ^ 3 * u * h₁ + 3 * β * ℓ ^ 2 * u ^ 2 * h₂ + 6 * β ^ 2 * ℓ * u ^ 3 * h₃ + 6 * β ^ 3 * u ^ 4 * h₄

/-- **The pieces at a grid point, summed over `m`**:
`Σₘ wₘ e^{−mxa} Q_{mx}(a) = T₃(α + βa, β; H₁, …, H₄)` at `z = e^{−xa}`. -/
theorem sum_mul_exp_cubQ {x : ℝ} (hx : 0 < x) (M : ℕ) (w : ℕ → ℝ) (α β a : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, w m * (exp (-((m : ℝ) * x) * a) * cubQ α β ((m : ℝ) * x) a) =
      T3 (α + β * a) β x⁻¹ (H M 1 w (exp (-x * a))) (H M 2 w (exp (-x * a)))
        (H M 3 w (exp (-x * a))) (H M 4 w (exp (-x * a))) := by
  simp only [T3, H, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : (0 : ℝ) < m := by
    have := (Finset.mem_Icc.1 hm).1
    exact_mod_cast this
  have he : exp (-((m : ℝ) * x) * a) = exp (-x * a) ^ m := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [he, cubQ]
  field_simp

/-- `piece` summed over `m` at `y = m x`. -/
theorem sum_mul_piece3 {x : ℝ} (hx : 0 < x) (M : ℕ) (w : ℕ → ℝ) (α β a b : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, w m * piece3 α β ((m : ℝ) * x) a b =
      T3 (α + β * a) β x⁻¹ (H M 1 w (exp (-x * a))) (H M 2 w (exp (-x * a)))
          (H M 3 w (exp (-x * a))) (H M 4 w (exp (-x * a))) -
        T3 (α + β * b) β x⁻¹ (H M 1 w (exp (-x * b))) (H M 2 w (exp (-x * b)))
          (H M 3 w (exp (-x * b))) (H M 4 w (exp (-x * b))) := by
  rw [← sum_mul_exp_cubQ hx, ← sum_mul_exp_cubQ hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [piece3]
  ring

/-- **The finite part of the series, from below**: with chords `0 ≤ αᵢ + βᵢ t ≤ log t` on the
pieces and tangents `log t ≤ α'ᵢ + β'ᵢ t`,
`Σ_{m ≤ M} cₘ K₃(mx) ≥ Σᵢ [T⁺(gᵢ) − T⁺(gᵢ₊₁)] − (Σᵢ [T⁻(gᵢ) − T⁻(gᵢ₊₁)] + T⁻_G(g_G))`. -/
theorem sum_c_mul_K3_ge {x : ℝ} (hx : 0 < x) (M : ℕ) (c : ℕ → ℝ) (G : ℕ) (g α β α' β' : ℕ → ℝ)
    (hg0 : g 0 = 1) (hmono : ∀ i < G, g i ≤ g (i + 1))
    (hlow : ∀ i < G, ∀ t ∈ Icc (g i) (g (i + 1)), 0 ≤ α i + β i * t ∧ α i + β i * t ≤ log t)
    (hup : ∀ i ≤ G, ∀ t, 1 ≤ t → log t ≤ α' i + β' i * t) :
    (∑ i ∈ Finset.range G,
        (T3 (α i + β i * g i) (β i) x⁻¹ (H M 1 (pos c) (exp (-x * g i)))
            (H M 2 (pos c) (exp (-x * g i))) (H M 3 (pos c) (exp (-x * g i)))
              (H M 4 (pos c) (exp (-x * g i))) -
          T3 (α i + β i * g (i + 1)) (β i) x⁻¹ (H M 1 (pos c) (exp (-x * g (i + 1))))
            (H M 2 (pos c) (exp (-x * g (i + 1)))) (H M 3 (pos c) (exp (-x * g (i + 1))))
              (H M 4 (pos c) (exp (-x * g (i + 1)))))) -
      ((∑ i ∈ Finset.range G,
          (T3 (α' i + β' i * g i) (β' i) x⁻¹ (H M 1 (neg c) (exp (-x * g i)))
              (H M 2 (neg c) (exp (-x * g i))) (H M 3 (neg c) (exp (-x * g i)))
                (H M 4 (neg c) (exp (-x * g i))) -
            T3 (α' i + β' i * g (i + 1)) (β' i) x⁻¹ (H M 1 (neg c) (exp (-x * g (i + 1))))
              (H M 2 (neg c) (exp (-x * g (i + 1)))) (H M 3 (neg c) (exp (-x * g (i + 1))))
                (H M 4 (neg c) (exp (-x * g (i + 1)))))) +
        T3 (α' G + β' G * g G) (β' G) x⁻¹ (H M 1 (neg c) (exp (-x * g G)))
          (H M 2 (neg c) (exp (-x * g G))) (H M 3 (neg c) (exp (-x * g G)))
            (H M 4 (neg c) (exp (-x * g G)))) ≤
      ∑ m ∈ Finset.Icc 1 M, c m * K3 (m * x) := by
  have hpos : ∀ m, 0 ≤ pos c m := fun m ↦ le_max_right _ _
  have hneg : ∀ m, 0 ≤ neg c m := fun m ↦ le_max_right _ _
  have hc : ∀ m, c m = pos c m - neg c m := fun m ↦ by
    simp only [pos, neg]
    rcases le_total 0 (c m) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  -- the bounds for each `m`
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      pos c m * ∑ i ∈ Finset.range G, piece3 (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) -
        neg c m * (∑ i ∈ Finset.range G, piece3 (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) +
          exp (-((m : ℝ) * x) * g G) * cubQ (α' G) (β' G) ((m : ℝ) * x) (g G)) ≤
        c m * K3 (m * x) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by
      have := (Finset.mem_Icc.1 hm).1
      exact_mod_cast this
    have hy : 0 < (m : ℝ) * x := mul_pos hm0 hx
    rw [hc m, sub_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (sum_piece3_le_K3 hy G g α β hg0 hmono hlow)
      (hpos m)) (mul_le_mul_of_nonneg_left (K3_le_sum_piece3 hy G g α' β' hg0 hmono hup) (hneg m))
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
  have A : ∑ m ∈ Finset.Icc 1 M, pos c m *
      ∑ i ∈ Finset.range G, piece3 (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) =
      ∑ i ∈ Finset.range G, ∑ m ∈ Finset.Icc 1 M,
        pos c m * piece3 (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have B : ∑ m ∈ Finset.Icc 1 M, neg c m *
      ∑ i ∈ Finset.range G, piece3 (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) =
      ∑ i ∈ Finset.range G, ∑ m ∈ Finset.Icc 1 M,
        neg c m * piece3 (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hsplit : ∑ m ∈ Finset.Icc 1 M,
      (pos c m * ∑ i ∈ Finset.range G, piece3 (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) -
        neg c m * (∑ i ∈ Finset.range G, piece3 (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) +
          exp (-((m : ℝ) * x) * g G) * cubQ (α' G) (β' G) ((m : ℝ) * x) (g G))) =
      ∑ m ∈ Finset.Icc 1 M, pos c m *
          ∑ i ∈ Finset.range G, piece3 (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) -
        (∑ m ∈ Finset.Icc 1 M, neg c m *
            ∑ i ∈ Finset.range G, piece3 (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) +
          ∑ m ∈ Finset.Icc 1 M, neg c m *
            (exp (-((m : ℝ) * x) * g G) * cubQ (α' G) (β' G) ((m : ℝ) * x) (g G))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [mul_add]
  rw [hsplit, A, B, sum_mul_exp_cubQ hx,
    Finset.sum_congr rfl fun i _ ↦ sum_mul_piece3 hx M (pos c) (α i) (β i) (g i) (g (i + 1)),
    Finset.sum_congr rfl fun i _ ↦ sum_mul_piece3 hx M (neg c) (α' i) (β' i) (g i) (g (i + 1))]

end TauTrack.RankThree.Grid3
