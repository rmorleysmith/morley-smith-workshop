import TauTrack.S73.DyadicBlowup

/-!
# Blow-up for the viscous dyadic model with weak dissipation (S73 F2, continued)

S73-PLAN §9.2, modelling only. The viscous dyadic model

  `a_j' = λ^{j−1} a_{j−1}² − λ^j a_j a_{j+1} − ν κ^j a_j`

with dissipation `ν κ^j` (`κ = λ^{2α}`). The estimate of `DyadicBlowup` carries over, the
dissipation costing a constant:

* `sq_visc_le`: Cauchy–Schwarz against `∑ (qκ²/λ)^j`, `(∑ (qκ)^j a_j)² ≤ (1 − qκ²/λ)⁻¹ S`;
* `riccati_visc`: `c H² − D ≤ H'` with `c = (q − 1)(1 − q/λ)/2`,
  `D = ν² / (2 (q − 1)(1 − qκ²/λ))`;
* `lifespan_le_of_riccati_sub`: `M' ≥ cM² − D` with `cM(0)² > 2D` gives `T ≤ 2/(c M(0))`
  (first `M ≥ M(0)` by Mathlib's ODE comparison, then `DyadicShell.lifespan_le_of_riccati`);
* `lifespan_le_visc`: **regular solutions with large `H(0)` have finite lifespan** whenever
  `qκ² < λ`; with `q = λ^β`, `κ = λ^{2α}` this is `β + 4α < 1`, the range `α < 1/4` of
  Katz–Pavlović (Cheskidov's sharper `α < 1/3` is not reached by this estimate).
-/

open Finset Filter Topology

namespace TauTrack.S73.DyadicViscous

open DyadicBlowup

/-- The viscous dyadic vector field. -/
noncomputable def fieldV (lam ν κ : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  field lam a j - ν * κ ^ j * a j

/-- Weights for the viscous model: those of `DyadicBlowup` and `qκ² < λ`. -/
structure ViscWeights (lam q ρ κ : ℝ) : Prop extends Weights lam q ρ where
  kappa_pos : 0 < κ
  visc : q * κ ^ 2 / lam < 1

variable {lam q ρ κ K ν : ℝ} {a : ℕ → ℝ}

lemma ViscWeights.qkr_lt_one (hw : ViscWeights lam q ρ κ) : q * κ * ρ < 1 := by
  have hl := hw.lam_pos
  have hq := hw.q_pos
  have hk := hw.kappa_pos
  have hρ := hw.rho_pos
  have h1 : q * κ ^ 2 < lam := (div_lt_one hl).1 hw.visc
  have h2 := hw.key
  have hpos : 0 < q * κ * ρ := by positivity
  have : (q * κ * ρ) ^ 2 < 1 := by
    have e : (q * κ * ρ) ^ 2 * lam = (q * κ ^ 2) * (q * lam * ρ ^ 2) := by ring
    have h3 : (q * κ ^ 2) * (q * lam * ρ ^ 2) < lam * 1 :=
      mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    nlinarith
  nlinarith

section Summable

variable (hw : ViscWeights lam q ρ κ) (ha : Decays K ρ a)
include hw ha

lemma summable_visc : Summable fun j => (q * κ) ^ j * a j := by
  have hq := hw.q_pos
  have hk := hw.kappa_pos
  have hρ := hw.rho_pos
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hw.qkr_lt_one).mul_left K) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (mul_pos hq hk) j)]
  calc (q * κ) ^ j * |a j| ≤ (q * κ) ^ j * (K * ρ ^ j) :=
        mul_le_mul_of_nonneg_left (ha j) (pow_nonneg (mul_pos hq hk).le j)
    _ = K * (q * κ * ρ) ^ j := by ring

/-- `(∑ (qκ)^j a_j)² ≤ (1 − qκ²/λ)⁻¹ S`. -/
theorem sq_visc_le :
    (∑' j, (q * κ) ^ j * a j) ^ 2 ≤
      (1 - q * κ ^ 2 / lam)⁻¹ * ∑' j, (q * lam) ^ j * a j ^ 2 := by
  have hl := hw.lam_pos
  have hq := hw.q_pos
  have hk := hw.kappa_pos
  have hr0 : 0 ≤ q * κ ^ 2 / lam := by positivity
  have hterm : ∀ j : ℕ, ((q * κ) ^ j * a j) ^ 2 / (q * κ ^ 2 / lam) ^ j =
      (q * lam) ^ j * a j ^ 2 := by
    intro j
    rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
    field_simp
    ring
  have h := sq_tsum_le (f := fun j => (q * κ) ^ j * a j) (g := fun j => (q * κ ^ 2 / lam) ^ j)
    (fun j => pow_pos (by positivity) j) (summable_visc hw ha)
    (summable_geometric_of_lt_one hr0 hw.visc)
    ((summable_sq hw.toWeights ha).congr fun j => (hterm j).symm)
  rwa [tsum_congr hterm, tsum_geometric_of_lt_one hr0 hw.visc] at h

lemma summable_fieldV_parts : Summable fun j => q ^ j * field lam a j := by
  have e : (fun j => q ^ j * field lam a j) =
      fun j => q ^ j * inflow lam a j - (q * lam) ^ j * (a j * a (j + 1)) :=
    funext fun j => by rw [field, mul_pow]; ring
  rw [e]
  exact (summable_inflow hw.toWeights ha).sub (summable_cross hw.toWeights ha)

/-- `H' = ∑ q^j F_j − ν ∑ (qκ)^j a_j`. -/
theorem tsum_fieldV :
    ∑' j, q ^ j * fieldV lam ν κ a j =
      ∑' j, q ^ j * field lam a j - ν * ∑' j, (q * κ) ^ j * a j := by
  have e : (fun j => q ^ j * fieldV lam ν κ a j) =
      fun j => q ^ j * field lam a j - ν * ((q * κ) ^ j * a j) :=
    funext fun j => by rw [fieldV, mul_pow]; ring
  rw [e, (summable_fieldV_parts hw ha).tsum_sub ((summable_visc hw ha).mul_left ν),
    tsum_mul_left]

/-- **The viscous Riccati inequality**: `c H² − D ≤ H'`. -/
theorem riccati_visc :
    (q - 1) * (1 - q / lam) / 2 * (∑' j, q ^ j * a j) ^ 2 -
        ν ^ 2 / (2 * ((q - 1) * (1 - q * κ ^ 2 / lam))) ≤
      ∑' j, q ^ j * fieldV lam ν κ a j := by
  rw [tsum_fieldV hw ha]
  set S := ∑' j, (q * lam) ^ j * a j ^ 2 with hSdef
  set V := ∑' j, (q * κ) ^ j * a j with hVdef
  set H := ∑' j, q ^ j * a j with hHdef
  have h1 : (q - 1) * S ≤ ∑' j, q ^ j * field lam a j := by
    rw [tsum_field hw.toWeights ha]
    have := cross_le hw.toWeights ha
    linarith
  have h2 : (1 - q / lam) * H ^ 2 ≤ S := sq_moment_le hw.toWeights ha
  have h3 : V ^ 2 ≤ (1 - q * κ ^ 2 / lam)⁻¹ * S := sq_visc_le hw ha
  have hq : 0 < q - 1 := by linarith [hw.one_lt_q]
  have hv : 0 < 1 - q * κ ^ 2 / lam := sub_pos.2 hw.visc
  set t := (q - 1) * (1 - q * κ ^ 2 / lam) with htdef
  have ht : 0 < t := mul_pos hq hv
  -- AM-GM: `νV ≤ (t/2) V² + ν²/(2t)`
  have h4 : ν * V ≤ t / 2 * V ^ 2 + ν ^ 2 / (2 * t) := by
    have : 0 ≤ (t * V - ν) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by positivity)
    have e : t / 2 * V ^ 2 + ν ^ 2 / (2 * t) - ν * V = (t * V - ν) ^ 2 / (2 * t) := by
      field_simp; ring
    linarith
  -- `(t/2) V² ≤ (q − 1) S / 2`
  have h5 : t / 2 * V ^ 2 ≤ (q - 1) * S / 2 := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ t / 2)
    calc t / 2 * V ^ 2 ≤ t / 2 * ((1 - q * κ ^ 2 / lam)⁻¹ * S) := this
      _ = (q - 1) * S / 2 := by rw [htdef]; field_simp
  have h6 : (q - 1) * (1 - q / lam) / 2 * H ^ 2 ≤ (q - 1) * S / 2 := by
    have := mul_le_mul_of_nonneg_left h2 hq.le
    linarith
  linarith

end Summable

/-! ### Riccati with a constant -/

/-- `M' ≥ cM² − D` with `c M(0)² > 2D`: `M` stays above `M(0)`, then `M' ≥ (c/2) M²`. -/
theorem lifespan_le_of_riccati_sub {M M' : ℝ → ℝ} {c D T : ℝ} (hc : 0 < c) (hM0 : 0 < M 0)
    (hD : 2 * D < c * M 0 ^ 2) (hd : ∀ t ∈ Set.Ico 0 T, HasDerivAt M (M' t) t)
    (hineq : ∀ t ∈ Set.Ico 0 T, c * M t ^ 2 - D ≤ M' t) : T ≤ 2 / (c * M 0) := by
  have hcm : 0 < c * M 0 ^ 2 := by positivity
  have hgap : D < c * M 0 ^ 2 := by
    rcases le_or_gt 0 D with h | h
    · linarith
    · linarith
  -- `M ≥ M(0)` on `[0, T)`
  have hge : ∀ t ∈ Set.Ico 0 T, M 0 ≤ M t := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht.2⟩
    have key := image_le_of_deriv_right_lt_deriv_boundary (f := fun x => -M x)
      (f' := fun x => -M' x) (a := 0) (b := t) (B := fun _ => -M 0) (B' := fun _ => 0)
      (fun x hx => (hd x (hsub hx)).continuousAt.neg.continuousWithinAt)
      (fun x hx => (hd x (hsub (Set.Ico_subset_Icc_self hx))).neg.hasDerivWithinAt)
      le_rfl (fun _ => hasDerivAt_const _ _)
      (fun x hx hfx => by
        have h1 := hineq x (hsub (Set.Ico_subset_Icc_self hx))
        have h2 : M x = M 0 := by simpa using hfx
        rw [h2] at h1
        show -M' x < 0
        linarith)
      ⟨ht.1, le_rfl⟩
    simpa using key
  have hc2 : 0 < c / 2 := by positivity
  have := DyadicShell.lifespan_le_of_riccati (M := M) (M' := M') (c := c / 2) (T := T) hc2 hM0 hd
    (fun t ht => by
      have h1 := hineq t ht
      have h2 := hge t ht
      have h3 : M 0 ^ 2 ≤ M t ^ 2 := pow_le_pow_left₀ hM0.le h2 2
      nlinarith)
  calc T ≤ 1 / (c / 2 * M 0) := this
    _ = 2 / (c * M 0) := by field_simp

/-! ### The viscous lifespan -/

/-- A summable bound for `|q^j F^ν_j|`. -/
lemma norm_fieldV_le (hw : ViscWeights lam q ρ κ) (ha : Decays K ρ a) (j : ℕ) :
    ‖q ^ j * fieldV lam ν κ a j‖ ≤
      derivBound lam q ρ K j + |ν| * (K * (q * κ * ρ) ^ j) := by
  have hq := hw.q_pos
  have hk := hw.kappa_pos
  have e : q ^ j * fieldV lam ν κ a j = q ^ j * field lam a j - ν * ((q * κ) ^ j * a j) := by
    rw [fieldV, mul_pow]; ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add
    (norm_field_le hq.le hw.lam_pos.le hw.rho_pos.le ha j) ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (pow_pos (mul_pos hq hk) j)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ν)
  calc (q * κ) ^ j * |a j| ≤ (q * κ) ^ j * (K * ρ ^ j) :=
        mul_le_mul_of_nonneg_left (ha j) (pow_nonneg (mul_pos hq hk).le j)
    _ = K * (q * κ * ρ) ^ j := by ring

/-- A regular solution of the viscous model on `(t₀, T)`. -/
structure RegularSolutionV (lam ν κ K ρ t₀ T : ℝ) (a : ℕ → ℝ → ℝ) : Prop where
  hasDerivAt : ∀ j, ∀ t ∈ Set.Ioo t₀ T, HasDerivAt (a j) (fieldV lam ν κ (fun i => a i t) j) t
  decays : ∀ t ∈ Set.Ioo t₀ T, Decays K ρ fun j => a j t

variable {t₀ T : ℝ} {b : ℕ → ℝ → ℝ}

theorem hasDerivAt_momentV (hw : ViscWeights lam q ρ κ)
    (hs : RegularSolutionV lam ν κ K ρ t₀ T b) {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun t => ∑' j, q ^ j * b j t)
      (∑' j, q ^ j * fieldV lam ν κ (fun i => b i t) j) t := by
  have hq := hw.q_pos
  have hk := hw.kappa_pos
  have hρ := hw.rho_pos
  have hu : Summable fun j => derivBound lam q ρ K j + |ν| * (K * (q * κ * ρ) ^ j) :=
    (summable_derivBound hw.toWeights).add
      (((summable_geometric_of_lt_one (by positivity) hw.qkr_lt_one).mul_left K).mul_left |ν|)
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun j t => q ^ j * b j t) (g' := fun j t => q ^ j * fieldV lam ν κ (fun i => b i t) j)
    (fun j y hy => (hs.hasDerivAt j y hy).const_mul (q ^ j))
    (fun j y hy => norm_fieldV_le hw (hs.decays y hy) j) ht
    (summable_moment hw.toWeights (hs.decays t ht)) ht

/-- **Viscous blow-up for large data.** If `qκ² < λ` and
`ν² / ((q − 1)(1 − qκ²/λ)) < (q − 1)(1 − q/λ)/2 · H(0)²`, a regular solution on `(t₀, T)`,
`t₀ < 0`, has `T ≤ 4/((q − 1)(1 − q/λ) H(0))`. -/
theorem lifespan_le_visc (hw : ViscWeights lam q ρ κ) (hs : RegularSolutionV lam ν κ K ρ t₀ T b)
    (ht₀ : t₀ < 0) (hH : 0 < ∑' j, q ^ j * b j 0)
    (hlarge : ν ^ 2 / ((q - 1) * (1 - q * κ ^ 2 / lam)) <
      (q - 1) * (1 - q / lam) / 2 * (∑' j, q ^ j * b j 0) ^ 2) :
    T ≤ 4 / ((q - 1) * (1 - q / lam) * ∑' j, q ^ j * b j 0) := by
  have hq : 0 < q - 1 := by linarith [hw.one_lt_q]
  have hc : 0 < (q - 1) * (1 - q / lam) / 2 :=
    by have := sub_pos.2 hw.qdivl_lt_one; positivity
  have hsub : ∀ t ∈ Set.Ico 0 T, t ∈ Set.Ioo t₀ T := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hD : 2 * (ν ^ 2 / (2 * ((q - 1) * (1 - q * κ ^ 2 / lam)))) <
      (q - 1) * (1 - q / lam) / 2 * (∑' j, q ^ j * b j 0) ^ 2 := by
    have hv : 0 < 1 - q * κ ^ 2 / lam := sub_pos.2 hw.visc
    have e : 2 * (ν ^ 2 / (2 * ((q - 1) * (1 - q * κ ^ 2 / lam)))) =
        ν ^ 2 / ((q - 1) * (1 - q * κ ^ 2 / lam)) := by field_simp
    rw [e]; exact hlarge
  have := lifespan_le_of_riccati_sub (M := fun t => ∑' j, q ^ j * b j t) hc hH hD
    (fun t ht => hasDerivAt_momentV hw hs (hsub t ht))
    (fun t ht => riccati_visc hw (hs.decays t (hsub t ht)))
  calc T ≤ 2 / ((q - 1) * (1 - q / lam) / 2 * ∑' j, q ^ j * b j 0) := this
    _ = 4 / ((q - 1) * (1 - q / lam) * ∑' j, q ^ j * b j 0) := by
        have : 0 < 1 - q / lam := sub_pos.2 hw.qdivl_lt_one
        field_simp
        ring

/-! ### The hypotheses can be met -/

/-- `λ = 4`, `q = 2` (`β = 1/2`), `ρ = 1/4` (`s = 1`): `qλρ² = 1/2`. -/
theorem weights_witness : Weights 4 2 (1 / 4) := ⟨by norm_num, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

/-- With `κ = 1` (`α = 0`, plain damping): `qκ²/λ = 1/2`. -/
theorem viscWeights_witness : ViscWeights 4 2 (1 / 4) 1 :=
  ⟨weights_witness, by norm_num, by norm_num⟩

end TauTrack.S73.DyadicViscous
