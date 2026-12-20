/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.KCert

/-!
# Two-sided bounds for `Σ aₘ K(m x)` from lines on a grid

`KCert.lean` bounds `K(x)` from below and the `K(m x)` with `aₘ < 0` from above by a single
tangent each, which suffices at level `10051`. At the larger levels of the rank-two family the
series cancels more (`Σ |aₘ| K(m x)` is up to `25` times `Σ aₘ K(m x)`), and every term needs a
bound of relative error below one percent. This file bounds `K(y) = ∫₁^∞ log² t · e^{−yt} dt` on a
grid `1 = g₀ < g₁ < ⋯ < g_G`:

* `sum_piece_le_K`: **from below** by lines `0 ≤ α + βt ≤ log t` on each `[gᵢ, gᵢ₊₁]` (chords);
* `K_le_sum_piece`: **from above** by lines `log t ≤ α + βt` on each `[gᵢ, gᵢ₊₁]` and on `[g_G, ∞)`
  (tangents);

each piece being `∫ₐᵇ (α + βt)² e^{−yt} dt = e^{−ya} Q(a) − e^{−yb} Q(b)` in closed form
(`BSDLadder/Rank389Integrals.lean`). Summed over `m` with `y = m x`, the pieces at a grid point `a`
are three power series in `z = e^{−xa}` (`sum_mul_exp_sqQ`):

  `Σₘ wₘ e^{−mxa} Q_{mx}(a) = ℓ² x⁻¹ H₁(z) + 2βℓ x⁻² H₂(z) + 2β² x⁻³ H₃(z)`,
  `ℓ = α + βa`, `H_s(z) = Σ_{m ≤ M} wₘ m⁻ˢ zᵐ`;

and `sum_c_mul_K_ge` bounds `Σ_{m ≤ M} cₘ K(m x)` below by the chords for `cₘ > 0` and the tangents
for `cₘ < 0`, in terms of `H_s` at the grid points. The comparison of `log` with its chords and
tangents is concavity; the series is that of J. Buhler, B. Gross, D. Zagier (Math. Comp. 44
(1985)) and J. Cremona (*Algorithms for modular elliptic curves*, §2.13).
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open TauTrack.BSDLadder.Rank389 (K sqQ integrableOn_K K_nonneg log_sq_mul_exp_nonneg
  intervalIntegrable_log_sq_mul_exp integral_sq_mul_exp_interval integral_Ioi_sq_mul_exp
  integrableOn_sq_mul_exp sq_mul_exp_nonneg)

noncomputable section

namespace TauTrack.RankTwoTwist.Grid

/-- The closed form `e^{−ya} Q(a) − e^{−yb} Q(b)` of `∫ₐᵇ (α + βt)² e^{−yt} dt`. -/
def piece (α β y a b : ℝ) : ℝ := exp (-y * a) * sqQ α β y a - exp (-y * b) * sqQ α β y b

/-! ### Lines below and above `log` -/

/-- **A line below `log` at both ends of `[a, b]` is below `log` on `[a, b]`** (concavity). -/
theorem line_le_log {a b α β t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hta : a ≤ t) (htb : t ≤ b)
    (hla : α + β * a ≤ log a) (hlb : α + β * b ≤ log b) : α + β * t ≤ log t := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · obtain rfl : t = a := le_antisymm htb hta
    exact hla
  set θ := (t - a) / (b - a) with hθ
  have hba : 0 < b - a := sub_pos.2 hlt
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba.le
  have hθ1 : θ ≤ 1 := (div_le_one hba).2 (by linarith)
  have ht : t = (1 - θ) * a + θ * b := by
    rw [hθ]
    field_simp
    ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show a ∈ Ioi (0 : ℝ) from ha)
    (show b ∈ Ioi (0 : ℝ) from ha.trans_le hab) (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
  simp only [smul_eq_mul] at hconc
  rw [← ht] at hconc
  have hline : α + β * t = (1 - θ) * (α + β * a) + θ * (α + β * b) := by
    rw [ht]
    ring
  rw [hline]
  have h1 : (1 - θ) * (α + β * a) ≤ (1 - θ) * log a :=
    mul_le_mul_of_nonneg_left hla (by linarith)
  have h2 : θ * (α + β * b) ≤ θ * log b := mul_le_mul_of_nonneg_left hlb hθ0
  linarith

/-- A line nonnegative at both ends of `[a, b]` is nonnegative on `[a, b]`. -/
theorem line_nonneg {a b α β t : ℝ} (hab : a ≤ b) (hta : a ≤ t) (htb : t ≤ b)
    (hla : 0 ≤ α + β * a) (hlb : 0 ≤ α + β * b) : 0 ≤ α + β * t := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · obtain rfl : t = a := le_antisymm htb hta
    exact hla
  have hba : 0 < b - a := sub_pos.2 hlt
  have ht : α + β * t = ((b - t) * (α + β * a) + (t - a) * (α + β * b)) / (b - a) := by
    field_simp
    ring
  rw [ht]
  exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hla) (mul_nonneg (by linarith) hlb))
    hba.le

/-- **The tangent of `log` at `c` lies above `log`**: `log t ≤ log c − 1 + t/c`. -/
theorem log_le_tangent {c t : ℝ} (hc : 0 < c) (ht : 0 < t) : log t ≤ log c - 1 + c⁻¹ * t := by
  have h := log_le_sub_one_of_pos (div_pos ht hc)
  rw [log_div ht.ne' hc.ne'] at h
  rw [inv_mul_eq_div]
  linarith

/-! ### The pieces -/

theorem piece_eq_integral (α β : ℝ) {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    piece α β y a b = ∫ t in a..b, (α + β * t) ^ 2 * exp (-y * t) :=
  (integral_sq_mul_exp_interval α β hy a b).symm

theorem piece_le_integral {α β y a b : ℝ} (hy : 0 < y) (ha : 0 < a) (hab : a ≤ b)
    (hline : ∀ t ∈ Icc a b, 0 ≤ α + β * t ∧ α + β * t ≤ log t) :
    piece α β y a b ≤ ∫ t in a..b, log t ^ 2 * exp (-y * t) := by
  rw [piece_eq_integral α β hy]
  refine intervalIntegral.integral_mono_on hab
    ((by fun_prop : Continuous fun t : ℝ ↦ (α + β * t) ^ 2 * exp (-y * t)).intervalIntegrable a b)
    (intervalIntegrable_log_sq_mul_exp y ha (ha.trans_le hab)) fun t ht ↦ ?_
  obtain ⟨h0, h1⟩ := hline t ht
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (exp_pos _).le

theorem integral_le_piece {α β y a b : ℝ} (hy : 0 < y) (ha : 1 ≤ a) (hab : a ≤ b)
    (hline : ∀ t, 1 ≤ t → log t ≤ α + β * t) :
    ∫ t in a..b, log t ^ 2 * exp (-y * t) ≤ piece α β y a b := by
  rw [piece_eq_integral α β hy]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  refine intervalIntegral.integral_mono_on hab
    (intervalIntegrable_log_sq_mul_exp y ha0 (ha0.trans_le hab))
    ((by fun_prop : Continuous fun t : ℝ ↦ (α + β * t) ^ 2 * exp (-y * t)).intervalIntegrable a b)
    fun t ht ↦ ?_
  have ht1 : 1 ≤ t := ha.trans ht.1
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (log_nonneg ht1) (hline t ht1) 2)
    (exp_pos _).le

theorem one_le_grid {G : ℕ} {g : ℕ → ℝ} (hg0 : g 0 = 1) (hmono : ∀ i < G, g i ≤ g (i + 1)) :
    ∀ i ≤ G, 1 ≤ g i := by
  intro i hi
  induction i with
  | zero => exact hg0.ge
  | succ i ih => exact (ih (by omega)).trans (hmono i (by omega))

/-- `∫₁^{g_n} log² t e^{−yt} dt` is the sum of the integrals over the pieces. -/
theorem integral_grid_eq {y : ℝ} {G : ℕ} {g : ℕ → ℝ} (hg0 : g 0 = 1)
    (hmono : ∀ i < G, g i ≤ g (i + 1)) :
    ∀ n ≤ G, ∫ t in (1 : ℝ)..g n, log t ^ 2 * exp (-y * t) =
      ∑ i ∈ Finset.range n, ∫ t in g i..g (i + 1), log t ^ 2 * exp (-y * t) := by
  have h1 := one_le_grid hg0 hmono
  intro n hn
  induction n with
  | zero => simp [hg0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_sq_mul_exp y one_pos (zero_lt_one.trans_le (h1 n (by omega))))
      (intervalIntegrable_log_sq_mul_exp y (zero_lt_one.trans_le (h1 n (by omega)))
        (zero_lt_one.trans_le (h1 (n + 1) hn)))).symm

/-- **`K(y)` is at least the sum of the pieces of lines `0 ≤ α + βt ≤ log t`.** -/
theorem sum_piece_le_K {y : ℝ} (hy : 0 < y) (G : ℕ) (g α β : ℕ → ℝ) (hg0 : g 0 = 1)
    (hmono : ∀ i < G, g i ≤ g (i + 1))
    (hline : ∀ i < G, ∀ t ∈ Icc (g i) (g (i + 1)), 0 ≤ α i + β i * t ∧ α i + β i * t ≤ log t) :
    ∑ i ∈ Finset.range G, piece (α i) (β i) y (g i) (g (i + 1)) ≤ K y := by
  have h1 := one_le_grid hg0 hmono
  calc ∑ i ∈ Finset.range G, piece (α i) (β i) y (g i) (g (i + 1))
      ≤ ∑ i ∈ Finset.range G, ∫ t in g i..g (i + 1), log t ^ 2 * exp (-y * t) :=
        Finset.sum_le_sum fun i hi ↦ piece_le_integral hy
          (zero_lt_one.trans_le (h1 i (by simp at hi; omega))) (hmono i (by simpa using hi))
          (hline i (by simpa using hi))
    _ = ∫ t in (1 : ℝ)..g G, log t ^ 2 * exp (-y * t) := (integral_grid_eq hg0 hmono G le_rfl).symm
    _ ≤ K y := by
        rw [intervalIntegral.integral_of_le (h1 G le_rfl), K]
        refine setIntegral_mono_set (integrableOn_K hy)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ ↦
            log_sq_mul_exp_nonneg y t)) (Eventually.of_forall fun t ht ↦ ?_)
        exact (show (1 : ℝ) < t from ht.1 : t ∈ Ioi (1 : ℝ))

/-- **`K(y)` is at most the sum of the pieces of lines `log t ≤ α + βt`**, the last on
`[g_G, ∞)`. -/
theorem K_le_sum_piece {y : ℝ} (hy : 0 < y) (G : ℕ) (g α β : ℕ → ℝ) (hg0 : g 0 = 1)
    (hmono : ∀ i < G, g i ≤ g (i + 1))
    (hline : ∀ i ≤ G, ∀ t, 1 ≤ t → log t ≤ α i + β i * t) :
    K y ≤ ∑ i ∈ Finset.range G, piece (α i) (β i) y (g i) (g (i + 1)) +
      exp (-y * g G) * sqQ (α G) (β G) y (g G) := by
  have h1 := one_le_grid hg0 hmono
  have hG := h1 G le_rfl
  have hsplit : K y = (∫ t in (1 : ℝ)..g G, log t ^ 2 * exp (-y * t)) +
      ∫ t in Ioi (g G), log t ^ 2 * exp (-y * t) := by
    rw [K, intervalIntegral.integral_of_le hG, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi ((integrableOn_K hy).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_K hy).mono_set (Ioi_subset_Ioi hG)), Ioc_union_Ioi_eq_Ioi hG]
  rw [hsplit, integral_grid_eq hg0 hmono G le_rfl]
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) ?_
  · have hi' : i < G := by simpa using hi
    exact integral_le_piece hy (h1 i hi'.le) (hmono i hi') (hline i hi'.le)
  · rw [← integral_Ioi_sq_mul_exp _ _ hy]
    refine setIntegral_mono_on ((integrableOn_K hy).mono_set (Ioi_subset_Ioi hG))
      (integrableOn_sq_mul_exp _ _ hy _) measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : 1 ≤ t := hG.trans (le_of_lt ht)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (log_nonneg ht1) (hline G le_rfl t ht1) 2) (exp_pos _).le

/-! ### Sums over `m` -/

/-- `H_s(w, z) = Σ_{1 ≤ m ≤ M} wₘ m⁻ˢ zᵐ`. -/
def H (M s : ℕ) (w : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, w m / (m : ℝ) ^ s * z ^ m

/-- `T(ℓ, β; H₁, H₂, H₃) = ℓ² u H₁ + 2βℓ u² H₂ + 2β² u³ H₃`, `u = 1/x`. -/
def T (ℓ β u h₁ h₂ h₃ : ℝ) : ℝ :=
  ℓ ^ 2 * u * h₁ + 2 * β * ℓ * u ^ 2 * h₂ + 2 * β ^ 2 * u ^ 3 * h₃

/-- **The pieces at a grid point, summed over `m`**:
`Σₘ wₘ e^{−mxa} Q_{mx}(a) = T(α + βa, β; H₁, H₂, H₃)` at `z = e^{−xa}`. -/
theorem sum_mul_exp_sqQ {x : ℝ} (hx : 0 < x) (M : ℕ) (w : ℕ → ℝ) (α β a : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, w m * (exp (-((m : ℝ) * x) * a) * sqQ α β ((m : ℝ) * x) a) =
      T (α + β * a) β x⁻¹ (H M 1 w (exp (-x * a))) (H M 2 w (exp (-x * a)))
        (H M 3 w (exp (-x * a))) := by
  simp only [T, H, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : (0 : ℝ) < m := by
    have := (Finset.mem_Icc.1 hm).1
    exact_mod_cast this
  have he : exp (-((m : ℝ) * x) * a) = exp (-x * a) ^ m := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [he, sqQ]
  field_simp

/-- `piece` summed over `m` at `y = m x`. -/
theorem sum_mul_piece {x : ℝ} (hx : 0 < x) (M : ℕ) (w : ℕ → ℝ) (α β a b : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, w m * piece α β ((m : ℝ) * x) a b =
      T (α + β * a) β x⁻¹ (H M 1 w (exp (-x * a))) (H M 2 w (exp (-x * a)))
          (H M 3 w (exp (-x * a))) -
        T (α + β * b) β x⁻¹ (H M 1 w (exp (-x * b))) (H M 2 w (exp (-x * b)))
          (H M 3 w (exp (-x * b))) := by
  rw [← sum_mul_exp_sqQ hx, ← sum_mul_exp_sqQ hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [piece]
  ring

/-- The positive and negative parts. -/
def pos (c : ℕ → ℝ) (m : ℕ) : ℝ := max (c m) 0
def neg (c : ℕ → ℝ) (m : ℕ) : ℝ := max (-c m) 0

/-- **The finite part of the series, from below**: with chords `0 ≤ αᵢ + βᵢ t ≤ log t` on the
pieces and tangents `log t ≤ α'ᵢ + β'ᵢ t`,
`Σ_{m ≤ M} cₘ K(mx) ≥ Σᵢ [T⁺(gᵢ) − T⁺(gᵢ₊₁)] − (Σᵢ [T⁻(gᵢ) − T⁻(gᵢ₊₁)] + T⁻_G(g_G))`. -/
theorem sum_c_mul_K_ge {x : ℝ} (hx : 0 < x) (M : ℕ) (c : ℕ → ℝ) (G : ℕ) (g α β α' β' : ℕ → ℝ)
    (hg0 : g 0 = 1) (hmono : ∀ i < G, g i ≤ g (i + 1))
    (hlow : ∀ i < G, ∀ t ∈ Icc (g i) (g (i + 1)), 0 ≤ α i + β i * t ∧ α i + β i * t ≤ log t)
    (hup : ∀ i ≤ G, ∀ t, 1 ≤ t → log t ≤ α' i + β' i * t) :
    (∑ i ∈ Finset.range G,
        (T (α i + β i * g i) (β i) x⁻¹ (H M 1 (pos c) (exp (-x * g i)))
            (H M 2 (pos c) (exp (-x * g i))) (H M 3 (pos c) (exp (-x * g i))) -
          T (α i + β i * g (i + 1)) (β i) x⁻¹ (H M 1 (pos c) (exp (-x * g (i + 1))))
            (H M 2 (pos c) (exp (-x * g (i + 1)))) (H M 3 (pos c) (exp (-x * g (i + 1)))))) -
      ((∑ i ∈ Finset.range G,
          (T (α' i + β' i * g i) (β' i) x⁻¹ (H M 1 (neg c) (exp (-x * g i)))
              (H M 2 (neg c) (exp (-x * g i))) (H M 3 (neg c) (exp (-x * g i))) -
            T (α' i + β' i * g (i + 1)) (β' i) x⁻¹ (H M 1 (neg c) (exp (-x * g (i + 1))))
              (H M 2 (neg c) (exp (-x * g (i + 1)))) (H M 3 (neg c) (exp (-x * g (i + 1)))))) +
        T (α' G + β' G * g G) (β' G) x⁻¹ (H M 1 (neg c) (exp (-x * g G)))
          (H M 2 (neg c) (exp (-x * g G))) (H M 3 (neg c) (exp (-x * g G)))) ≤
      ∑ m ∈ Finset.Icc 1 M, c m * K (m * x) := by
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
      pos c m * ∑ i ∈ Finset.range G, piece (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) -
        neg c m * (∑ i ∈ Finset.range G, piece (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) +
          exp (-((m : ℝ) * x) * g G) * sqQ (α' G) (β' G) ((m : ℝ) * x) (g G)) ≤
        c m * K (m * x) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by
      have := (Finset.mem_Icc.1 hm).1
      exact_mod_cast this
    have hy : 0 < (m : ℝ) * x := mul_pos hm0 hx
    rw [hc m, sub_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (sum_piece_le_K hy G g α β hg0 hmono hlow)
      (hpos m)) (mul_le_mul_of_nonneg_left (K_le_sum_piece hy G g α' β' hg0 hmono hup) (hneg m))
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
  have A : ∑ m ∈ Finset.Icc 1 M, pos c m *
      ∑ i ∈ Finset.range G, piece (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) =
      ∑ i ∈ Finset.range G, ∑ m ∈ Finset.Icc 1 M,
        pos c m * piece (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have B : ∑ m ∈ Finset.Icc 1 M, neg c m *
      ∑ i ∈ Finset.range G, piece (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) =
      ∑ i ∈ Finset.range G, ∑ m ∈ Finset.Icc 1 M,
        neg c m * piece (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hsplit : ∑ m ∈ Finset.Icc 1 M,
      (pos c m * ∑ i ∈ Finset.range G, piece (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) -
        neg c m * (∑ i ∈ Finset.range G, piece (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) +
          exp (-((m : ℝ) * x) * g G) * sqQ (α' G) (β' G) ((m : ℝ) * x) (g G))) =
      ∑ m ∈ Finset.Icc 1 M, pos c m *
          ∑ i ∈ Finset.range G, piece (α i) (β i) ((m : ℝ) * x) (g i) (g (i + 1)) -
        (∑ m ∈ Finset.Icc 1 M, neg c m *
            ∑ i ∈ Finset.range G, piece (α' i) (β' i) ((m : ℝ) * x) (g i) (g (i + 1)) +
          ∑ m ∈ Finset.Icc 1 M, neg c m *
            (exp (-((m : ℝ) * x) * g G) * sqQ (α' G) (β' G) ((m : ℝ) * x) (g G))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [mul_add]
  rw [hsplit, A, B, sum_mul_exp_sqQ hx,
    Finset.sum_congr rfl fun i _ ↦ sum_mul_piece hx M (pos c) (α i) (β i) (g i) (g (i + 1)),
    Finset.sum_congr rfl fun i _ ↦ sum_mul_piece hx M (neg c) (α' i) (β' i) (g i) (g (i + 1))]

end TauTrack.RankTwoTwist.Grid
