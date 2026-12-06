import Mathlib
import TauTrack.S73.DyadicShell

/-!
# Finite-time blow-up for the infinite dyadic model (S73 F2)

S73-PLAN §4 and §9.2, modelling only. The infinite inviscid dyadic model

  `a_j' = λ^{j−1} a_{j−1}² − λ^j a_j a_{j+1}`,  `j ≥ 0`,  (`a_{−1} = 0`)

of Desnyansky–Novikov, Katz–Pavlović and Cheskidov. A *regular solution* on `(t₀, T)` is a family
`a_j(t)` solving the system with a uniform decay bound `|a_j(t)| ≤ K ρ^j`. The weights are
`1 < q < λ` and `qλρ² < 1` (in Sobolev terms: `q = λ^β`, `ρ = λ^{−s}`, `0 < β < 1`,
`s > (β + 1)/2`).

* `tsum_field`: for the linear moment `H = ∑ q^j a_j`, `∑ q^j F_j = qS − X` with
  `S = ∑ (qλ)^j a_j²` and `X = ∑ (qλ)^j a_j a_{j+1}` (the inflow is the outflow shifted by one);
* `cross_le`: `X ≤ S`, so `H' ≥ (q − 1) S`;
* `sq_tsum_le`, `sq_moment_le`: Cauchy–Schwarz against `∑ (q/λ)^j = (1 − q/λ)⁻¹`,
  `(1 − q/λ) H² ≤ S`;
* `riccati_ineq`: `(q − 1)(1 − q/λ) H² ≤ ∑ q^j F_j`;
* `hasDerivAt_moment`: termwise differentiation of `H` under the decay bound;
* `lifespan_le`: **a regular solution with `H(0) > 0` lives at most
  `1/((q − 1)(1 − q/λ) H(0))`**, through `DyadicShell.lifespan_le_of_riccati`;
* `hasDerivAt_energy`, `energy_const`: along a regular solution the energy `∑ a_j²` is constant
  (the flux telescopes to zero at infinity), so the blow-up is not energy growth.

Positivity of the data is not needed: `H' ≥ (q − 1) S ≥ 0` for every regular solution, as in
Kiselev–Zlatoš. With `q = λ^β`, the constant `(1 − q/λ)⁻¹ = (1 − λ^{β−1})⁻¹` is the Euler factor
at `λ` at the point `1 − β`.

Classical sources: Katz–Pavlović (Trans. AMS 357, 2005), Kiselev–Zlatoš (IMRN 2005), Waleffe
(Proc. AMS 134, 2006), Cheskidov (Trans. AMS 360, 2008), Jeong–Li (2014). The route here (one linear
moment, the shift, one Cauchy–Schwarz) is our own write-up; the classical results are its
calibration.
-/

open Finset Filter Topology

namespace TauTrack.S73.DyadicBlowup

/-! ### The infinite field -/

/-- The inflow into shell `j`: `λ^{j−1} a_{j−1}²`, none into shell `0`. -/
noncomputable def inflow (lam : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else lam ^ (j - 1) * a (j - 1) ^ 2

/-- The infinite inviscid dyadic vector field. -/
noncomputable def field (lam : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  inflow lam a j - lam ^ j * a j * a (j + 1)

@[simp] lemma inflow_zero (lam : ℝ) (a : ℕ → ℝ) : inflow lam a 0 = 0 := by simp [inflow]

@[simp] lemma inflow_succ (lam : ℝ) (a : ℕ → ℝ) (j : ℕ) :
    inflow lam a (j + 1) = lam ^ j * a j ^ 2 := by simp [inflow]

/-! ### Weights and decay -/

/-- The standing assumptions on the weights: `1 < q < λ`, `ρ > 0`, `qλρ² < 1`. -/
structure Weights (lam q ρ : ℝ) : Prop where
  one_lt_lam : 1 < lam
  one_lt_q : 1 < q
  q_lt_lam : q < lam
  rho_pos : 0 < ρ
  key : q * lam * ρ ^ 2 < 1

/-- Uniform geometric decay `|a_j| ≤ K ρ^j`. -/
def Decays (K ρ : ℝ) (a : ℕ → ℝ) : Prop := ∀ j, |a j| ≤ K * ρ ^ j

variable {lam q ρ K : ℝ} {a : ℕ → ℝ}

namespace Weights

variable (hw : Weights lam q ρ)
include hw

lemma lam_pos : 0 < lam := by linarith [hw.one_lt_lam]

lemma q_pos : 0 < q := by linarith [hw.one_lt_q]

lemma ql_nonneg : 0 ≤ q * lam := (mul_pos hw.q_pos hw.lam_pos).le

lemma one_le_ql : 1 ≤ q * lam := by nlinarith [hw.one_lt_q, hw.one_lt_lam]

lemma geo_nonneg : 0 ≤ q * lam * ρ ^ 2 := mul_nonneg hw.ql_nonneg (sq_nonneg ρ)

lemma qrho_lt_one : q * ρ < 1 := by
  have hρ := hw.rho_pos
  have hqρ : 0 < q * ρ := mul_pos hw.q_pos hρ
  have h2 : (q * ρ) ^ 2 < 1 := by
    have : q * (q * ρ ^ 2) < lam * (q * ρ ^ 2) :=
      mul_lt_mul_of_pos_right hw.q_lt_lam (mul_pos hw.q_pos (pow_pos hρ 2))
    nlinarith [hw.key]
  nlinarith

lemma rho_lt_one : ρ < 1 := by
  have := hw.qrho_lt_one
  nlinarith [hw.one_lt_q, hw.rho_pos]

lemma qdivl_lt_one : q / lam < 1 := (div_lt_one hw.lam_pos).2 hw.q_lt_lam

lemma lrho3_lt_one : lam * ρ ^ 3 < 1 := by
  have h1 := hw.key
  have hρ := hw.rho_pos
  have hρ1 := hw.rho_lt_one
  have : lam * ρ ^ 2 * ρ < lam * ρ ^ 2 * q :=
    mul_lt_mul_of_pos_left (by linarith [hw.one_lt_q]) (mul_pos hw.lam_pos (pow_pos hρ 2))
  nlinarith

end Weights

lemma Decays.K_nonneg (ha : Decays K ρ a) : 0 ≤ K := by
  simpa using (abs_nonneg (a 0)).trans (ha 0)

lemma Decays.abs_mul_le (ha : Decays K ρ a) (hρ : 0 ≤ ρ) (i k : ℕ) :
    |a i * a k| ≤ K ^ 2 * ρ ^ (i + k) := by
  have hK := ha.K_nonneg
  rw [abs_mul]
  calc |a i| * |a k| ≤ (K * ρ ^ i) * (K * ρ ^ k) :=
        mul_le_mul (ha i) (ha k) (abs_nonneg _) (by positivity)
    _ = K ^ 2 * ρ ^ (i + k) := by ring

/-- The pointwise Cauchy–Schwarz bound `(∑ f)² ≤ (∑ g)(∑ f²/g)`, through partial sums. -/
theorem sq_tsum_le {f g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (hf : Summable f) (hg' : Summable g)
    (hfg : Summable fun i => f i ^ 2 / g i) :
    (∑' i, f i) ^ 2 ≤ (∑' i, g i) * ∑' i, f i ^ 2 / g i := by
  have hlim : Tendsto (fun n => (∑ i ∈ range n, f i) ^ 2) atTop (𝓝 ((∑' i, f i) ^ 2)) :=
    hf.hasSum.tendsto_sum_nat.pow 2
  have hG : 0 ≤ ∑' i, g i := tsum_nonneg fun i => (hg i).le
  have hF : 0 ≤ ∑' i, f i ^ 2 / g i := tsum_nonneg fun i => div_nonneg (sq_nonneg _) (hg i).le
  refine le_of_tendsto' hlim fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using mul_nonneg hG hF
  · have hpos : 0 < ∑ i ∈ range n, g i :=
      sum_pos (fun i _ => hg i) (nonempty_range_iff.2 hn.ne')
    have h1 := Finset.sq_sum_div_le_sum_sq_div (range n) f (fun i _ => hg i)
    rw [div_le_iff₀ hpos] at h1
    calc (∑ i ∈ range n, f i) ^ 2 ≤ (∑ i ∈ range n, f i ^ 2 / g i) * ∑ i ∈ range n, g i := h1
      _ ≤ (∑' i, f i ^ 2 / g i) * ∑' i, g i :=
          mul_le_mul (hfg.sum_le_tsum _ fun i _ => div_nonneg (sq_nonneg _) (hg i).le)
            (hg'.sum_le_tsum _ fun i _ => (hg i).le) hpos.le hF
      _ = (∑' i, g i) * ∑' i, f i ^ 2 / g i := mul_comm _ _

/-! ### Summability -/

section Summable

variable (hw : Weights lam q ρ) (ha : Decays K ρ a)
include hw ha

lemma summable_moment : Summable fun j => q ^ j * a j := by
  have hq := hw.q_pos
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_pos hq hw.rho_pos).le hw.qrho_lt_one).mul_left K)
    fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq j)]
  calc q ^ j * |a j| ≤ q ^ j * (K * ρ ^ j) :=
        mul_le_mul_of_nonneg_left (ha j) (pow_nonneg hq.le j)
    _ = K * (q * ρ) ^ j := by ring

lemma summable_sq : Summable fun j => (q * lam) ^ j * a j ^ 2 := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hw.geo_nonneg hw.key).mul_left (K ^ 2)) fun j => ?_
  have hp : 0 ≤ (q * lam) ^ j := pow_nonneg hw.ql_nonneg j
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]
  calc (q * lam) ^ j * a j ^ 2 = (q * lam) ^ j * |a j * a j| := by rw [abs_mul_self, sq]
    _ ≤ (q * lam) ^ j * (K ^ 2 * ρ ^ (j + j)) :=
        mul_le_mul_of_nonneg_left (ha.abs_mul_le hw.rho_pos.le j j) hp
    _ = K ^ 2 * (q * lam * ρ ^ 2) ^ j := by ring

lemma summable_cross : Summable fun j => (q * lam) ^ j * (a j * a (j + 1)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hw.geo_nonneg hw.key).mul_left (K ^ 2 * ρ)) fun j => ?_
  have hp : 0 ≤ (q * lam) ^ j := pow_nonneg hw.ql_nonneg j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  calc (q * lam) ^ j * |a j * a (j + 1)| ≤ (q * lam) ^ j * (K ^ 2 * ρ ^ (j + (j + 1))) :=
        mul_le_mul_of_nonneg_left (ha.abs_mul_le hw.rho_pos.le j (j + 1)) hp
    _ = K ^ 2 * ρ * (q * lam * ρ ^ 2) ^ j := by ring

lemma summable_sq_succ : Summable fun j => (q * lam) ^ j * a (j + 1) ^ 2 := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hw.geo_nonneg hw.key).mul_left (K ^ 2 * ρ ^ 2)) fun j => ?_
  have hp : 0 ≤ (q * lam) ^ j := pow_nonneg hw.ql_nonneg j
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]
  calc (q * lam) ^ j * a (j + 1) ^ 2 = (q * lam) ^ j * |a (j + 1) * a (j + 1)| := by
        rw [abs_mul_self, sq]
    _ ≤ (q * lam) ^ j * (K ^ 2 * ρ ^ ((j + 1) + (j + 1))) :=
        mul_le_mul_of_nonneg_left (ha.abs_mul_le hw.rho_pos.le (j + 1) (j + 1)) hp
    _ = K ^ 2 * ρ ^ 2 * (q * lam * ρ ^ 2) ^ j := by ring

lemma summable_inflow : Summable fun j => q ^ j * inflow lam a j := by
  refine (summable_nat_add_iff 1).1 ?_
  exact ((summable_sq hw ha).mul_left q).congr fun j => by simp only [inflow_succ]; ring

/-! ### The moment identity and inequality -/

/-- `∑ q^j F_j = q S − X`: the inflow sum is the energy sum shifted by one shell. -/
theorem tsum_field :
    ∑' j, q ^ j * field lam a j =
      q * ∑' j, (q * lam) ^ j * a j ^ 2 - ∑' j, (q * lam) ^ j * (a j * a (j + 1)) := by
  have e : (fun j => q ^ j * field lam a j) =
      fun j => q ^ j * inflow lam a j - (q * lam) ^ j * (a j * a (j + 1)) :=
    funext fun j => by rw [field, mul_pow]; ring
  rw [e, (summable_inflow hw ha).tsum_sub (summable_cross hw ha)]
  congr 1
  rw [(summable_inflow hw ha).tsum_eq_zero_add]
  simp only [inflow_zero, inflow_succ, mul_zero, zero_add]
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by ring

/-- The cross term is at most the weighted energy: `X ≤ S`. -/
theorem cross_le :
    ∑' j, (q * lam) ^ j * (a j * a (j + 1)) ≤ ∑' j, (q * lam) ^ j * a j ^ 2 := by
  have hS := summable_sq hw ha
  have hX := summable_cross hw ha
  have hY := summable_sq_succ hw ha
  have h2 : 2 * ∑' j, (q * lam) ^ j * (a j * a (j + 1)) ≤
      ∑' j, (q * lam) ^ j * a j ^ 2 + ∑' j, (q * lam) ^ j * a (j + 1) ^ 2 := by
    rw [← tsum_mul_left, ← hS.tsum_add hY]
    refine (hX.mul_left 2).tsum_le_tsum (fun j => ?_) (hS.add hY)
    have hp : 0 ≤ (q * lam) ^ j := pow_nonneg hw.ql_nonneg j
    nlinarith [mul_nonneg hp (sq_nonneg (a j - a (j + 1)))]
  have hS1 : Summable fun j => (q * lam) ^ (j + 1) * a (j + 1) ^ 2 :=
    (summable_nat_add_iff 1).2 hS
  have h3 : ∑' j, (q * lam) ^ j * a (j + 1) ^ 2 ≤
      ∑' j, (q * lam) ^ (j + 1) * a (j + 1) ^ 2 := by
    refine hY.tsum_le_tsum (fun j => ?_) hS1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw.one_le_ql (Nat.le_succ j))
      (sq_nonneg _)
  have h4 : ∑' j, (q * lam) ^ j * a j ^ 2 =
      (q * lam) ^ 0 * a 0 ^ 2 + ∑' j, (q * lam) ^ (j + 1) * a (j + 1) ^ 2 :=
    hS.tsum_eq_zero_add
  have h5 : 0 ≤ (q * lam) ^ 0 * a 0 ^ 2 := by simp [sq_nonneg]
  linarith

/-- `(1 − q/λ) H² ≤ S`. -/
theorem sq_moment_le :
    (1 - q / lam) * (∑' j, q ^ j * a j) ^ 2 ≤ ∑' j, (q * lam) ^ j * a j ^ 2 := by
  have hl := hw.lam_pos
  have hq := hw.q_pos
  have hr0 : 0 ≤ q / lam := (div_pos hq hl).le
  have hterm : ∀ j : ℕ, (q ^ j * a j) ^ 2 / (q / lam) ^ j = (q * lam) ^ j * a j ^ 2 := by
    intro j
    rw [div_pow, mul_pow]
    field_simp
    ring
  have h := sq_tsum_le (f := fun j => q ^ j * a j) (g := fun j => (q / lam) ^ j)
    (fun j => pow_pos (div_pos hq hl) j) (summable_moment hw ha)
    (summable_geometric_of_lt_one hr0 hw.qdivl_lt_one)
    ((summable_sq hw ha).congr fun j => (hterm j).symm)
  rw [tsum_congr hterm, tsum_geometric_of_lt_one hr0 hw.qdivl_lt_one] at h
  have hc : 0 < 1 - q / lam := sub_pos.2 hw.qdivl_lt_one
  calc (1 - q / lam) * (∑' j, q ^ j * a j) ^ 2
      ≤ (1 - q / lam) * ((1 - q / lam)⁻¹ * ∑' j, (q * lam) ^ j * a j ^ 2) :=
        mul_le_mul_of_nonneg_left h hc.le
    _ = ∑' j, (q * lam) ^ j * a j ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- **The Riccati inequality**: `(q − 1)(1 − q/λ) H² ≤ ∑ q^j F_j = H'`. -/
theorem riccati_ineq :
    (q - 1) * (1 - q / lam) * (∑' j, q ^ j * a j) ^ 2 ≤ ∑' j, q ^ j * field lam a j := by
  rw [tsum_field hw ha]
  have h1 := cross_le hw ha
  have h2 := sq_moment_le hw ha
  have hq : 0 < q - 1 := by linarith [hw.one_lt_q]
  calc (q - 1) * (1 - q / lam) * (∑' j, q ^ j * a j) ^ 2
      = (q - 1) * ((1 - q / lam) * (∑' j, q ^ j * a j) ^ 2) := by ring
    _ ≤ (q - 1) * ∑' j, (q * lam) ^ j * a j ^ 2 := mul_le_mul_of_nonneg_left h2 hq.le
    _ ≤ _ := by linarith

end Summable

/-! ### Termwise differentiation -/

/-- A summable bound for `|q^j F_j|` under `|a_j| ≤ K ρ^j`. -/
noncomputable def derivBound (lam q ρ K : ℝ) : ℕ → ℝ
  | 0 => K ^ 2 * ρ
  | j + 1 => K ^ 2 * q * (1 + lam * ρ ^ 3) * (q * lam * ρ ^ 2) ^ j

lemma norm_field_le (hq : 0 ≤ q) (hl : 0 ≤ lam) (hρ : 0 ≤ ρ) (ha : Decays K ρ a) (j : ℕ) :
    ‖q ^ j * field lam a j‖ ≤ derivBound lam q ρ K j := by
  cases j with
  | zero =>
    have e : q ^ 0 * field lam a 0 = -(a 0 * a 1) := by simp [field]
    rw [e, norm_neg, Real.norm_eq_abs]
    calc |a 0 * a 1| ≤ K ^ 2 * ρ ^ (0 + 1) := ha.abs_mul_le hρ 0 1
      _ = derivBound lam q ρ K 0 := by simp [derivBound]
  | succ j =>
    have e : q ^ (j + 1) * field lam a (j + 1) =
        q ^ (j + 1) * lam ^ j * (a j * a j) -
          q ^ (j + 1) * lam ^ (j + 1) * (a (j + 1) * a (j + 1 + 1)) := by
      simp only [field, inflow_succ]; ring
    have hA : 0 ≤ q ^ (j + 1) * lam ^ j := mul_nonneg (pow_nonneg hq _) (pow_nonneg hl _)
    have hB : 0 ≤ q ^ (j + 1) * lam ^ (j + 1) := mul_nonneg (pow_nonneg hq _) (pow_nonneg hl _)
    rw [e, Real.norm_eq_abs]
    calc |q ^ (j + 1) * lam ^ j * (a j * a j) -
          q ^ (j + 1) * lam ^ (j + 1) * (a (j + 1) * a (j + 1 + 1))|
        ≤ |q ^ (j + 1) * lam ^ j * (a j * a j)| +
            |q ^ (j + 1) * lam ^ (j + 1) * (a (j + 1) * a (j + 1 + 1))| := abs_sub _ _
      _ = q ^ (j + 1) * lam ^ j * |a j * a j| +
            q ^ (j + 1) * lam ^ (j + 1) * |a (j + 1) * a (j + 1 + 1)| := by
          rw [abs_mul, abs_mul (q ^ (j + 1) * lam ^ (j + 1)), abs_of_nonneg hA,
            abs_of_nonneg hB]
      _ ≤ q ^ (j + 1) * lam ^ j * (K ^ 2 * ρ ^ (j + j)) +
            q ^ (j + 1) * lam ^ (j + 1) * (K ^ 2 * ρ ^ ((j + 1) + (j + 1 + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left (ha.abs_mul_le hρ j j) hA)
            (mul_le_mul_of_nonneg_left (ha.abs_mul_le hρ (j + 1) (j + 1 + 1)) hB)
      _ = derivBound lam q ρ K (j + 1) := by simp only [derivBound]; ring

lemma summable_derivBound (hw : Weights lam q ρ) : Summable (derivBound lam q ρ K) := by
  refine (summable_nat_add_iff 1).1 ?_
  exact ((summable_geometric_of_lt_one hw.geo_nonneg hw.key).mul_left
    (K ^ 2 * q * (1 + lam * ρ ^ 3))).congr fun j => by simp [derivBound]

/-- A regular solution on `(t₀, T)`: the infinite system holds, with uniform decay. -/
structure RegularSolution (lam K ρ t₀ T : ℝ) (a : ℕ → ℝ → ℝ) : Prop where
  hasDerivAt : ∀ j, ∀ t ∈ Set.Ioo t₀ T, HasDerivAt (a j) (field lam (fun i => a i t) j) t
  decays : ∀ t ∈ Set.Ioo t₀ T, Decays K ρ fun j => a j t

variable {t₀ T : ℝ} {b : ℕ → ℝ → ℝ}

theorem hasDerivAt_moment (hw : Weights lam q ρ) (hs : RegularSolution lam K ρ t₀ T b) {t : ℝ}
    (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun t => ∑' j, q ^ j * b j t) (∑' j, q ^ j * field lam (fun i => b i t) j) t :=
  hasDerivAt_tsum_of_isPreconnected (summable_derivBound hw) isOpen_Ioo isPreconnected_Ioo
    (g := fun j t => q ^ j * b j t) (g' := fun j t => q ^ j * field lam (fun i => b i t) j)
    (fun j y hy => (hs.hasDerivAt j y hy).const_mul (q ^ j))
    (fun j y hy => norm_field_le hw.q_pos.le hw.lam_pos.le hw.rho_pos.le (hs.decays y hy) j) ht
    (summable_moment hw (hs.decays t ht)) ht

/-- **Finite lifespan.** A regular solution of the infinite dyadic model on `(t₀, T)`, `t₀ < 0`,
with `H(0) = ∑ q^j a_j(0) > 0`, has `T ≤ 1/((q − 1)(1 − q/λ) H(0))`. -/
theorem lifespan_le (hw : Weights lam q ρ) (hs : RegularSolution lam K ρ t₀ T b) (ht₀ : t₀ < 0)
    (hH : 0 < ∑' j, q ^ j * b j 0) :
    T ≤ 1 / ((q - 1) * (1 - q / lam) * ∑' j, q ^ j * b j 0) := by
  have hc : 0 < (q - 1) * (1 - q / lam) :=
    mul_pos (by linarith [hw.one_lt_q]) (sub_pos.2 hw.qdivl_lt_one)
  have hsub : ∀ t ∈ Set.Ico 0 T, t ∈ Set.Ioo t₀ T := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  exact DyadicShell.lifespan_le_of_riccati (M := fun t => ∑' j, q ^ j * b j t) hc hH
    (fun t ht => hasDerivAt_moment hw hs (hsub t ht))
    (fun t ht => riccati_ineq hw (hs.decays t (hsub t ht)))

/-- Non-negative data, not all zero, have `H(0) > 0`. -/
lemma moment_pos (hw : Weights lam q ρ) (ha : Decays K ρ a) (h0 : ∀ j, 0 ≤ a j) {k : ℕ}
    (hk : 0 < a k) : 0 < ∑' j, q ^ j * a j :=
  (summable_moment hw ha).tsum_pos (fun j => mul_nonneg (pow_nonneg hw.q_pos.le j) (h0 j)) k
    (mul_pos (pow_pos hw.q_pos k) hk)

/-! ### Energy conservation for regular solutions -/

lemma summable_sq_plain (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : Decays K ρ a) :
    Summable fun j => a j ^ 2 := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (sq_nonneg ρ)
    (by nlinarith)).mul_left (K ^ 2)) fun j => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_self]
  calc |a j * a j| ≤ K ^ 2 * ρ ^ (j + j) := ha.abs_mul_le hρ j j
    _ = K ^ 2 * (ρ ^ 2) ^ j := by ring

lemma summable_flux (hw : Weights lam q ρ) (ha : Decays K ρ a) :
    Summable fun j => DyadicShell.flux lam a j := by
  have hl := hw.lam_pos
  have hρ := hw.rho_pos
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (mul_nonneg hl.le (pow_nonneg hρ.le 3)) hw.lrho3_lt_one).mul_left (K ^ 3 * ρ)) fun j => ?_
  have hp : 0 ≤ lam ^ j := pow_nonneg hl.le j
  have h1 : |a j| ^ 2 ≤ (K * ρ ^ j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
  rw [Real.norm_eq_abs, DyadicShell.flux, abs_mul, abs_mul, abs_of_nonneg hp, abs_pow]
  calc lam ^ j * |a j| ^ 2 * |a (j + 1)| ≤ lam ^ j * (K * ρ ^ j) ^ 2 * (K * ρ ^ (j + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hp) (ha (j + 1)) (abs_nonneg _)
          (mul_nonneg hp (sq_nonneg _))
    _ = K ^ 3 * ρ * (lam * ρ ^ 3) ^ j := by ring

/-- `∑ a_j F_j = 0`: the flux telescopes, and vanishes at infinity. -/
theorem tsum_mul_field (hw : Weights lam q ρ) (ha : Decays K ρ a) :
    ∑' j, a j * field lam a j = 0 := by
  have hF := summable_flux hw ha
  have hin : Summable fun j => a j * inflow lam a j :=
    (summable_nat_add_iff 1).1 (hF.congr fun j => by
      simp only [DyadicShell.flux, inflow_succ]; ring)
  have e : (fun j => a j * field lam a j) =
      fun j => a j * inflow lam a j - DyadicShell.flux lam a j :=
    funext fun j => by simp only [field, DyadicShell.flux]; ring
  rw [e, hin.tsum_sub hF, hin.tsum_eq_zero_add]
  simp only [inflow_zero, inflow_succ, mul_zero, zero_add]
  rw [sub_eq_zero]
  exact tsum_congr fun j => by simp only [DyadicShell.flux]; ring

/-- Along a regular solution the energy has derivative `2 ∑ a_j F_j = 0`. -/
theorem hasDerivAt_energy (hw : Weights lam q ρ) (hs : RegularSolution lam K ρ t₀ T b) {t : ℝ}
    (ht : t ∈ Set.Ioo t₀ T) : HasDerivAt (fun t => ∑' j, b j t ^ 2) 0 t := by
  have hl := hw.lam_pos
  have hρ := hw.rho_pos
  have hu : Summable fun j => 2 * K * ρ ^ j * derivBound lam 1 ρ K j := by
    refine (summable_nat_add_iff 1).1 ?_
    refine ((summable_geometric_of_lt_one (mul_nonneg hl.le (pow_nonneg hρ.le 3))
      hw.lrho3_lt_one).mul_left
      (2 * K * ρ * (K ^ 2 * (1 + lam * ρ ^ 3)))).congr fun j => ?_
    simp only [derivBound]; ring
  have hbound : ∀ j, ∀ y ∈ Set.Ioo t₀ T,
      ‖2 * b j y * field lam (fun i => b i y) j‖ ≤ 2 * K * ρ ^ j * derivBound lam 1 ρ K j := by
    intro j y hy
    have hK := (hs.decays y hy).K_nonneg
    have h1 := norm_field_le zero_le_one hl.le hρ.le (hs.decays y hy) j
    rw [one_pow, one_mul] at h1
    have h2 : |b j y| ≤ K * ρ ^ j := hs.decays y hy j
    rw [norm_mul, norm_mul, Real.norm_eq_abs (b j y), Real.norm_two]
    calc 2 * |b j y| * ‖field lam (fun i => b i y) j‖
        ≤ 2 * (K * ρ ^ j) * derivBound lam 1 ρ K j :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two) h1 (norm_nonneg _)
            (mul_nonneg zero_le_two (mul_nonneg hK (pow_nonneg hρ.le j)))
      _ = 2 * K * ρ ^ j * derivBound lam 1 ρ K j := by ring
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun j t => b j t ^ 2) (g' := fun j t => 2 * b j t * field lam (fun i => b i t) j)
    (fun j y hy => by
      have := (hs.hasDerivAt j y hy).pow 2
      convert this using 1
      push_cast; ring)
    hbound ht (summable_sq_plain hρ.le hw.rho_lt_one (hs.decays t ht)) ht
  have h0 : ∑' j, 2 * b j t * field lam (fun i => b i t) j = 0 := by
    have := tsum_mul_field hw (hs.decays t ht)
    rw [show (fun j => 2 * b j t * field lam (fun i => b i t) j) =
      fun j => 2 * (b j t * field lam (fun i => b i t) j) from funext fun j => by ring,
      tsum_mul_left, this, mul_zero]
  rwa [h0] at hd

/-- **Energy conservation** for regular solutions. -/
theorem energy_const (hw : Weights lam q ρ) (hs : RegularSolution lam K ρ t₀ T b) {t s : ℝ}
    (ht : t ∈ Set.Ioo t₀ T) (hs' : s ∈ Set.Ioo t₀ T) :
    ∑' j, b j t ^ 2 = ∑' j, b j s ^ 2 :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ hy => (hasDerivAt_energy hw hs hy).differentiableAt.differentiableWithinAt)
    (fun _ hy => (hasDerivAt_energy hw hs hy).deriv) ht hs'

end TauTrack.S73.DyadicBlowup
