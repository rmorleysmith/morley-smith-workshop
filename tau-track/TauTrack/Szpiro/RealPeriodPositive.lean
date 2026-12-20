module

public import TauTrack.Szpiro.RealPeriodLattice
public import TauTrack.S51.ManinInput
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
public import TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples

/-!
# The real period when `Δ > 0`: two real components, `Ω = 2ω`

TauCeti's real period of a Weierstrass curve `W` over `ℝ` is
`W.realPeriod = 2 · ∫_{Ψ₂Sq > 0} dx/√Ψ₂Sq(x)` (`WeierstrassCurve.realPeriod_def`), with
`Ψ₂Sq = (2y + a₁x + a₃)²`. The factor `2` counts the two branches `±y` over each `x`, so this is
`∫_{E(ℝ)} |dx/(2y + a₁x + a₃)|`, the period in the Birch–Swinnerton-Dyer formula, taken over the
whole of `E(ℝ)`. When `Δ > 0` the set `Ψ₂Sq > 0` is `(e₁, e₂) ∪ (e₃, ∞)` (the egg and the identity
component), and each contributes `ω/2`, where `ω` is the least positive real period of the lattice.
So **TauCeti's `realPeriod` is `2ω` when `Δ > 0`**, and `ω` when `Δ < 0` (`RealPeriodLattice`).

* `cubic_reP_half`, `reP_half_lt_reP`, `image_reP_Ioo`, `cubic_pos_of_reP_half_lt`,
  `setLIntegral_Ioi_inv_sqrt_cubic`: for any lattice `Λ` with real invariants `G₂`, `G₃` (either
  sign of `G₂³ − 27G₃²`) and real points `ℤω`, `e = ℘(ω/2)` is the largest real root of
  `4X³ − G₂X − G₃`, the cubic is positive on `(e, ∞)`, and `∫_e^∞ dX/√(4X³ − G₂X − G₃) = ω/2`.
  The map `t ↦ ℘(t)` carries `(0, ω/2)` onto `(e, ∞)` (Weierstrass); that it stays above `e` is the
  intermediate value theorem, since `℘'(t) ≠ 0` on `(0, ω/2)`.
* `realPeriod_eq_two_mul_of_lattice`, `realPeriod_baseChange_eq_two_mul`: **if `Δ > 0` then
  `Ω = 2ω`.** The cubic splits over `ℝ` (its discriminant `(12e² − G₂)²(G₂ − 3e²)` is positive),
  TauCeti's `WeierstrassCurve.realPeriodLIntegral_eq_two_mul_setLIntegral_Ioi` (the egg integral
  equals the outer integral, by a Möbius substitution) reduces `Ω` to the outer integral, and the
  outer integral is `ω/2`.
* `exists_real_period`, `exists_isRealPeriod_periodLattice`: the witness. The real points of a
  lattice with real invariants are `ℤω` for some `ω > 0`: the lattice is stable under complex
  conjugation, so `z + z̄ = 2 Re z` lies in it, and a discrete subgroup of `ℝ` is cyclic.
* `Δ_E37Q`, `isGlobalMinimal_E37Q`, `minimalRealPeriod_E37Q`, `minimalRealPeriod_E37Q_eq_two_mul`,
  `exists_minimalRealPeriod_E37Q`: **for 37a1, `y² + y = x³ − x` (`Δ = 37`, `c₄ = 48`, globally
  minimal), the minimal real period is `2ω`, `ω` the least positive real point of the period
  lattice of `dx/(2y + 1)`** (`S51.IsRealPeriod`, on TauCeti's `periodLattice`). The curve is
  written `curve37a1.baseChange ℚ`, which is S51's and Szpiro's `E37Q`. (Numerically
  `Ω ≈ 5.98692`, `ω ≈ 2.99346`; not asserted.)

Classical links reached: the rectangular-lattice description of the real period for `Δ > 0`
(Cremona, *Algorithms for modular elliptic curves*, §3.7; Silverman, *Advanced topics*, V.2),
through our lattice-to-integral bridge (`RealPeriodLattice`) and TauCeti's Möbius substitution.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory TauCeti TauCeti.WorkedExamples
open scoped PeriodPair ComplexConjugate

namespace TauTrack.Szpiro.RealPeriod

variable (L : PeriodPair)

/-! ### The outer half-period integral, for either sign of the discriminant -/

/-- The cubic is negative far to the left. -/
theorem cubic_neg_of_le {G₂ G₃ X : ℝ} (hX : X ≤ -(1 + |G₂| + |G₃|)) :
    4 * X ^ 3 - G₂ * X - G₃ < 0 := by
  have hu : 1 ≤ -X := by linarith [abs_nonneg G₂, abs_nonneg G₃]
  have h1 : G₂ * (-X) ≤ |G₂| * (-X) := mul_le_mul_of_nonneg_right (le_abs_self G₂) (by linarith)
  have h2 : -G₃ ≤ |G₃| * (-X) := by nlinarith [neg_abs_le G₃, abs_nonneg G₃]
  have h3 : (|G₂| + |G₃|) * (-X) ≤ (-X - 1) * (-X) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4 : (-X) * (-X) ≤ (-X) ^ 3 := by nlinarith
  nlinarith

section Outer

variable {ω : ℝ} (hω : 0 < ω) (hreal : ∀ z ∈ L.lattice, z.im = 0 → ∃ n : ℤ, z = n * ω)
  (hωL : (ω : ℂ) ∈ L.lattice) {G₂ G₃ : ℝ} (h₂ : L.g₂ = G₂) (h₃ : L.g₃ = G₃)
include hω hreal hωL h₂ h₃

/-- `e = ℘(ω/2)` is a root of `4X³ − G₂X − G₃`: `℘'(ω/2) = 0` since `ω ∈ Λ`. -/
theorem cubic_reP_half : 4 * reP L (ω / 2) ^ 3 - G₂ * reP L (ω / 2) - G₃ = 0 := by
  have hh := ofReal_notMem L hω hreal (r := ω / 2) (by positivity) (by linarith)
  have h0 : ℘'[L] ((ω / 2 : ℝ) : ℂ) = 0 :=
    (derivWeierstrassP_eq_zero_iff L hh).mpr (by push_cast; ring_nf; exact hωL)
  have := re_derivWeierstrassP_sq L h₂ h₃ hh
  rw [h0, zero_re] at this
  simp only [reP]
  linarith [this]

omit hωL in
/-- On `(0, ω/2)`, `4℘³ − G₂℘ − G₃ = (℘')² > 0`. -/
theorem cubic_reP_pos {t : ℝ} (ht : t ∈ Ioo 0 (ω / 2)) :
    0 < 4 * reP L t ^ 3 - G₂ * reP L t - G₃ := by
  have hnot := ofReal_notMem L hω hreal ht.1 (by linarith [ht.2])
  change 0 < 4 * (℘[L] t).re ^ 3 - G₂ * (℘[L] t).re - G₃
  rw [← re_derivWeierstrassP_sq L h₂ h₃ hnot]
  refine sq_pos_of_ne_zero fun h0 ↦ ?_
  have hz : ℘'[L] t = 0 := by rw [derivWeierstrassP_ofReal L h₂ h₃, h0, ofReal_zero]
  have h2t := (derivWeierstrassP_eq_zero_iff L hnot).mp hz
  exact ofReal_notMem L hω hreal (r := 2 * t) (by linarith [ht.1]) (by linarith [ht.2])
    (by push_cast; exact h2t)

omit hωL in
/-- `℘(t) → +∞` as `t → 0⁺`: `|℘(t)| → ∞`, and `℘(t)` cannot be very negative since the cubic is
positive at `℘(t)`. -/
theorem exists_lt_reP (y : ℝ) : ∃ t ∈ Ioo 0 (ω / 2), y < reP L t := by
  have hof : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := continuous_ofReal.tendsto 0
      rw [ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ofReal_ne_zero.mpr (ne_of_gt hs)
  have h1 := (CurveLift.tendsto_weierstrassP_cobounded L L.lattice.zero_mem).comp hof
  have h2 := (tendsto_norm_atTop_iff_cobounded.mpr h1).eventually_gt_atTop
    (|y| + (1 + |G₂| + |G₃|))
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (ω / 2) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨t, ht1, ht2⟩ := (h2.and h3).exists
  refine ⟨t, ht2, ?_⟩
  have hp := cubic_reP_pos L hω hreal h₂ h₃ ht2
  simp only [Function.comp_apply] at ht1
  rw [weierstrassP_ofReal L h₂ h₃, norm_real, Real.norm_eq_abs] at ht1
  change |y| + (1 + |G₂| + |G₃|) < |reP L t| at ht1
  by_contra hle
  have hle' : reP L t ≤ y := not_lt.mp hle
  have hneg : reP L t ≤ -(1 + |G₂| + |G₃|) := by
    cases abs_cases (reP L t) <;> cases abs_cases y <;>
      linarith [abs_nonneg G₂, abs_nonneg G₃]
  linarith [cubic_neg_of_le hneg]

/-- **`℘(t) > ℘(ω/2)` on `(0, ω/2)`.** Otherwise, by the intermediate value theorem, `℘` would
take the value `e = ℘(ω/2)` inside `(0, ω/2)`, where `(℘')² = 4e³ − G₂e − G₃ = 0`; but `℘' ≠ 0`
there. -/
theorem reP_half_lt_reP {t : ℝ} (ht : t ∈ Ioo 0 (ω / 2)) : reP L (ω / 2) < reP L t := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨t₁, ht₁, hy₁⟩ := exists_lt_reP L hω hreal h₂ h₃ (reP L (ω / 2))
  have hsub : uIcc t t₁ ⊆ Ioo 0 (ω / 2) := ordConnected_Ioo.uIcc_subset ht ht₁
  have hcont : ContinuousOn (reP L) (uIcc t t₁) := fun s hs ↦
    (hasDerivAt_reP L (ofReal_notMem L hω hreal (hsub hs).1
      (by linarith [(hsub hs).2]))).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hse⟩ := intermediate_value_uIcc hcont (mem_uIcc.mpr (Or.inl ⟨hle, hy₁.le⟩))
  have := cubic_reP_pos L hω hreal h₂ h₃ (hsub hs)
  rw [hse, cubic_reP_half L hω hreal hωL h₂ h₃] at this
  exact lt_irrefl _ this

/-- **`℘` maps `(0, ω/2)` onto `(℘(ω/2), ∞)`.** -/
theorem image_reP_Ioo : reP L '' Ioo 0 (ω / 2) = Ioi (reP L (ω / 2)) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact reP_half_lt_reP L hω hreal hωL h₂ h₃ ht
  · intro hy
    obtain ⟨t₁, ht₁, hy₁⟩ := exists_lt_reP L hω hreal h₂ h₃ y
    have hcont : ContinuousOn (reP L) (Icc t₁ (ω / 2)) := fun s hs ↦
      (hasDerivAt_reP L (ofReal_notMem L hω hreal (by linarith [hs.1, ht₁.1])
        (by linarith [hs.2]))).continuousAt.continuousWithinAt
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' ht₁.2.le hcont ⟨le_of_lt hy, hy₁.le⟩
    refine ⟨t, ⟨by linarith [ht.1, ht₁.1], lt_of_le_of_ne ht.2 ?_⟩, hft⟩
    rintro rfl
    exact (ne_of_lt (show reP L (ω / 2) < y from hy)) hft

/-- The cubic is positive on `(℘(ω/2), ∞)`: `℘(ω/2)` is its largest real root. -/
theorem cubic_pos_of_reP_half_lt {X : ℝ} (hX : reP L (ω / 2) < X) :
    0 < 4 * X ^ 3 - G₂ * X - G₃ := by
  have hX' : X ∈ reP L '' Ioo 0 (ω / 2) := by
    rw [image_reP_Ioo L hω hreal hωL h₂ h₃]
    exact hX
  obtain ⟨t, ht, rfl⟩ := hX'
  exact cubic_reP_pos L hω hreal h₂ h₃ ht

/-- **The outer half-period integral.** `∫_e^∞ dX/√(4X³ − G₂X − G₃) = ω/2` with `e = ℘(ω/2)`, for
either sign of `G₂³ − 27G₃²` (Weierstrass's substitution `X = ℘(t)`). -/
theorem setLIntegral_Ioi_inv_sqrt_cubic :
    ∫⁻ X in Ioi (reP L (ω / 2)), ENNReal.ofReal (√(4 * X ^ 3 - G₂ * X - G₃))⁻¹ =
      ENNReal.ofReal (ω / 2) := by
  have hnot : ∀ t ∈ Ioo 0 (ω / 2), (t : ℂ) ∉ L.lattice :=
    fun t ht ↦ ofReal_notMem L hω hreal ht.1 (by linarith [ht.2])
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_reP L (hnot t ht)).hasDerivWithinAt)
    (injOn_reP L hω hreal h₂ h₃) (fun X ↦ ENNReal.ofReal (√(4 * X ^ 3 - G₂ * X - G₃))⁻¹)
  rw [image_reP_Ioo L hω hreal hωL h₂ h₃] at hcv
  rw [hcv]
  have hone : ∀ t ∈ Ioo 0 (ω / 2), ENNReal.ofReal |(℘'[L] t).re| *
      ENNReal.ofReal (√(4 * reP L t ^ 3 - G₂ * reP L t - G₃))⁻¹ = 1 := by
    intro t ht
    have hpos := cubic_reP_pos L hω hreal h₂ h₃ ht
    unfold reP at hpos ⊢
    rw [← re_derivWeierstrassP_sq L h₂ h₃ (hnot t ht)] at hpos ⊢
    rw [Real.sqrt_sq_eq_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr fun h ↦ by simp [h] at hpos), ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun measurableSet_Ioo hone, setLIntegral_const, one_mul,
    Real.volume_Ioo, sub_zero]

end Outer

/-! ### `Δ > 0`: the real period is twice the least positive real period -/

/-- At a root `e` of `4X³ − G₂X − G₃`: `G₂³ − 27G₃² = (12e² − G₂)²(G₂ − 3e²)`. -/
theorem disc_eq_of_root {G₂ G₃ e : ℝ} (h : 4 * e ^ 3 - G₂ * e - G₃ = 0) :
    G₂ ^ 3 - 27 * G₃ ^ 2 = (12 * e ^ 2 - G₂) ^ 2 * (G₂ - 3 * e ^ 2) := by
  linear_combination 27 * (G₃ + 4 * e ^ 3 - G₂ * e) * h

/-- **The real period is twice the least positive real period** (`Δ > 0`). Let `W` be a
Weierstrass curve over `ℝ` with `Δ > 0`, and `Λ` a lattice with `g₂ = c₄/12`, `g₃ = c₆/216` whose
real points are `ℤω`, `ω > 0`. Then TauCeti's real period `Ω(W) = 2∫_{Ψ₂Sq > 0} dx/√Ψ₂Sq(x)`, an
integral over both real components, is `2ω`. -/
theorem realPeriod_eq_two_mul_of_lattice (W : WeierstrassCurve ℝ) (hΔ : 0 < W.Δ) {L : PeriodPair}
    (h₂ : L.g₂ = ((W.c₄ / 12 : ℝ) : ℂ)) (h₃ : L.g₃ = ((W.c₆ / 216 : ℝ) : ℂ)) {ω : ℝ}
    (hω : 0 < ω) (hωL : (ω : ℂ) ∈ L.lattice)
    (hreal : ∀ z ∈ L.lattice, z.im = 0 → ∃ n : ℤ, z = n * ω) :
    W.realPeriod = 2 * ω := by
  have hD : (W.c₄ / 12) ^ 3 - 27 * (W.c₆ / 216) ^ 2 = W.Δ := by
    linear_combination (-1 / 1728 : ℝ) * W.c_relation
  set e := reP L (ω / 2) with he
  have hroot := cubic_reP_half L hω hreal hωL h₂ h₃
  rw [← he] at hroot
  have hpos : ∀ X, e < X → 0 < 4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216 :=
    fun X hX ↦ cubic_pos_of_reP_half_lt L hω hreal hωL h₂ h₃ hX
  have hkey := disc_eq_of_root hroot
  rw [hD] at hkey
  -- the other two roots `(−e ± s)/2`, `s = √(G₂ − 3e²)`
  have hs : 0 < W.c₄ / 12 - 3 * e ^ 2 := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (12 * e ^ 2 - W.c₄ / 12)) (not_lt.mp h)
    linarith
  obtain ⟨s, hs2, hs0⟩ : ∃ s : ℝ, s ^ 2 = W.c₄ / 12 - 3 * e ^ 2 ∧ 0 < s :=
    ⟨_, Real.sq_sqrt hs.le, Real.sqrt_pos.mpr hs⟩
  have hr : 4 * ((-e - s) / 2) ^ 3 - W.c₄ / 12 * ((-e - s) / 2) - W.c₆ / 216 = 0 := by
    linear_combination hroot + ((-e - s) / 2 - e) * hs2
  have hre : (-e - s) / 2 < e := by
    rcases lt_or_ge ((-e - s) / 2) e with h | h
    · exact h
    exfalso
    rcases h.lt_or_eq with h' | h'
    · linarith [hpos _ h']
    · have hse : s = -3 * e := by linarith
      have hG : W.c₄ / 12 = 12 * e ^ 2 := by rw [hse] at hs2; linarith
      rw [hG, sub_self] at hkey
      linarith
  -- in the coordinate `x = X − b₂/12` of `W`
  have hΨ := eval_Ψ₂Sq_eq W
  have : W.IsElliptic := (WeierstrassCurve.isElliptic_iff W).mpr (isUnit_iff_ne_zero.mpr hΔ.ne')
  have hroot' : W.Ψ₂Sq.IsRoot (e - W.b₂ / 12) := by
    show W.Ψ₂Sq.eval (e - W.b₂ / 12) = 0
    rw [hΨ, sub_add_cancel, hroot]
  have hpos' : ∀ ⦃x⦄, e - W.b₂ / 12 < x → 0 < W.Ψ₂Sq.eval x := fun x hx ↦ by
    rw [hΨ]
    exact hpos _ (by linarith)
  have h₀ : 0 ≤ W.Ψ₂Sq.eval ((-e - s) / 2 - W.b₂ / 12) := by
    rw [hΨ, sub_add_cancel, hr]
  obtain ⟨e₁, e₂, h₁₂, h₂₃, hfac⟩ := WeierstrassCurve.Affine.exists_Ψ₂Sq_eq_prod_three_roots
    (W := W) hroot' hpos' (x₀ := (-e - s) / 2 - W.b₂ / 12) (by linarith) h₀
  have hL := W.realPeriodLIntegral_eq_two_mul_setLIntegral_Ioi h₁₂ h₂₃ hfac
  -- translate the outer integral by `b₂/12`
  set F : ℝ → ENNReal := fun X ↦ ENNReal.ofReal (√(4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216))⁻¹
    with hF
  have hshift : ∀ x, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ = F (x + W.b₂ / 12) := fun x ↦ by
    rw [hF, hΨ]
  have hind : ∀ x, (Ioi (e - W.b₂ / 12)).indicator (fun x ↦ F (x + W.b₂ / 12)) x =
      (Ioi e).indicator F (x + W.b₂ / 12) := fun x ↦ by
    simp only [indicator, mem_Ioi]
    split_ifs <;> first | rfl | (exfalso; linarith)
  have hout : ∫⁻ x in Ioi (e - W.b₂ / 12), ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ =
      ENNReal.ofReal (ω / 2) := by
    simp_rw [hshift]
    rw [← lintegral_indicator measurableSet_Ioi]
    simp_rw [hind]
    rw [lintegral_add_right_eq_self ((Ioi e).indicator F) (W.b₂ / 12),
      lintegral_indicator measurableSet_Ioi]
    exact setLIntegral_Ioi_inv_sqrt_cubic L hω hreal hωL h₂ h₃
  rw [W.realPeriod_def, hL, hout, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

/-- **The real period of a curve over `ℚ` with `Δ > 0` is twice the least positive real point of
its period lattice.** -/
theorem realPeriod_baseChange_eq_two_mul (W : WeierstrassCurve ℚ) [W.IsElliptic] (hΔ : 0 < W.Δ)
    {ω : ℝ} (hω : 0 < ω) (hωL : (ω : ℂ) ∈ (W.baseChange ℂ).periodLattice)
    (hreal : ∀ z ∈ (W.baseChange ℂ).periodLattice, z.im = 0 → ∃ n : ℤ, z = n * ω) :
    (W.baseChange ℝ).realPeriod = 2 * ω := by
  obtain ⟨L, hL, h₂, h₃⟩ := exists_periodPair_baseChange W
  refine realPeriod_eq_two_mul_of_lattice _ ?_ h₂ h₃ hω (hL ▸ hωL) (hL ▸ hreal)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_ratCast]
  exact_mod_cast hΔ

/-! ### The witness: the real points of a lattice with real invariants are `ℤω` -/

/-- **The real points of a lattice with real invariants are `ℤω` for some `ω > 0`.** The lattice
is stable under complex conjugation (`conj_mem_lattice`), so `z + z̄ = 2 Re z` is a real lattice
point; `2 Re ω₁` and `2 Re ω₂` are not both zero, since `ω₁, ω₂` are `ℝ`-independent; and a
discrete subgroup of `ℝ` is cyclic. -/
theorem exists_real_period {G₂ G₃ : ℝ} (h₂ : L.g₂ = G₂) (h₃ : L.g₃ = G₃) :
    ∃ ω : ℝ, 0 < ω ∧ (ω : ℂ) ∈ L.lattice ∧ ∀ z ∈ L.lattice, z.im = 0 → ∃ n : ℤ, z = n * ω := by
  let S : AddSubgroup ℝ := L.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hS : ∀ r : ℝ, r ∈ S ↔ (r : ℂ) ∈ L.lattice := fun r ↦ Iff.rfl
  have : DiscreteTopology S := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun x : S ↦ (⟨(x : ℝ), (hS x).mp x.2⟩ : L.lattice)) ?_ ?_
    · exact (continuous_ofReal.comp continuous_subtypeVal).subtype_mk _
    · intro a b h
      have h' : ((a : ℝ) : ℂ) = ((b : ℝ) : ℂ) := congrArg Subtype.val h
      exact Subtype.ext (by exact_mod_cast h')
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq S).mp
    (AddSubgroup.isAddCyclic_iff_discreteTopology.mpr this)
  have hre : ∀ z ∈ L.lattice, ((2 * z.re : ℝ) : ℂ) ∈ L.lattice := fun z hz ↦ by
    rw [← add_conj]
    exact add_mem hz (conj_mem_lattice L h₂ h₃ hz)
  obtain ⟨r, hr0, hrL⟩ : ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) ∈ L.lattice := by
    by_cases h1 : L.ω₁.re = 0
    · by_cases h2 : L.ω₂.re = 0
      · exfalso
        obtain ⟨-, hb⟩ := LinearIndependent.pair_iff.mp L.indep L.ω₂.im (-L.ω₁.im) (by
          apply Complex.ext <;> simp [h1, h2]
          ring)
        have h0 : L.ω₁ = 0 := Complex.ext (by simpa using h1) (by simpa using hb)
        exact L.indep.ne_zero 0 (by simpa using h0)
      · exact ⟨2 * L.ω₂.re, mul_ne_zero two_ne_zero h2, hre _ L.ω₂_mem_lattice⟩
    · exact ⟨2 * L.ω₁.re, mul_ne_zero two_ne_zero h1, hre _ L.ω₁_mem_lattice⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hr : r ∈ S := (hS r).mpr hrL
    rw [← hg, AddSubgroup.mem_zmultiples_iff] at hr
    obtain ⟨k, hk⟩ := hr
    exact hr0 (by simpa using hk.symm)
  have hgS : ∀ r : ℝ, (r : ℂ) ∈ L.lattice ↔ ∃ k : ℤ, k * g = r := fun r ↦ by
    rw [← hS, ← hg, AddSubgroup.mem_zmultiples_iff]
    simp only [zsmul_eq_mul]
  refine ⟨|g|, abs_pos.mpr hg0, ?_, ?_⟩
  · rw [hgS]
    rcases abs_choice g with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨-1, by rw [h]; simp⟩
  · intro z hz hzi
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzi])
    rw [hz'] at hz ⊢
    obtain ⟨k, hk⟩ := (hgS _).mp hz
    rcases abs_choice g with h | h
    · exact ⟨k, by rw [h, ← hk]; push_cast; ring⟩
    · exact ⟨-k, by rw [h, ← hk]; push_cast; ring⟩

/-- The real points of the period lattice of a curve over `ℚ` are `ℤω` for some `ω > 0`. -/
theorem exists_isRealPeriod_periodLattice (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ ω : ℝ, S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω := by
  obtain ⟨L, hL, h₂, h₃⟩ := exists_periodPair_baseChange W
  rw [← hL]
  exact exists_real_period L h₂ h₃

/-- **`Ω = 2ω` for a curve over `ℚ` with `Δ > 0`**, with the least positive real period `ω` as a
witness. -/
theorem exists_realPeriod_baseChange_eq_two_mul (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hΔ : 0 < W.Δ) : ∃ ω : ℝ, S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω ∧
      (W.baseChange ℝ).realPeriod = 2 * ω := by
  obtain ⟨ω, hω, hωL, hreal⟩ := exists_isRealPeriod_periodLattice W
  exact ⟨ω, ⟨hω, hωL, hreal⟩, realPeriod_baseChange_eq_two_mul W hΔ hω hωL hreal⟩

/-! ### 37a1: `y² + y = x³ − x`, `Δ = 37` -/

/-- The discriminant of 37a1 over `ℚ` is `37` (S51's `E37Q` is `curve37a1.baseChange ℚ`). -/
theorem Δ_E37Q : (curve37a1.baseChange ℚ).Δ = 37 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]

/-- `y² + y = x³ − x` is globally minimal: `Δ = 37` and `c₄ = 48` are coprime. -/
theorem isGlobalMinimal_E37Q : WeierstrassCurve.IsGlobalMinimal ℤ (curve37a1.baseChange ℚ) := by
  refine WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve37a1 ?_
  rw [Δ_curve37a1, c₄_curve37a1, Int.isCoprime_iff_gcd_eq_one]
  norm_num

theorem minimalRealPeriod_E37Q : (curve37a1.baseChange ℚ).minimalRealPeriod =
    ((curve37a1.baseChange ℚ).baseChange ℝ).realPeriod :=
  isGlobalMinimal_E37Q.minimalRealPeriod_eq

/-- **The real period of 37a1 is twice the least positive real period of its period lattice.**
If `ω` is the least positive real point of the lattice of periods of `dx/(2y + 1)` on
`y² + y = x³ − x` over `ℂ` (TauCeti's `periodLattice`), then `Ω(37a1) = 2ω`: `Δ = 37 > 0`, two real
components, each of length `ω`. -/
theorem minimalRealPeriod_E37Q_eq_two_mul {ω : ℝ}
    (h : S51.IsRealPeriod ((curve37a1.baseChange ℚ).baseChange ℂ).periodLattice.toAddSubgroup ω) :
    (curve37a1.baseChange ℚ).minimalRealPeriod = 2 * ω := by
  rw [minimalRealPeriod_E37Q]
  exact realPeriod_baseChange_eq_two_mul _ (by rw [Δ_E37Q]; norm_num) h.1 h.2.1 h.2.2

/-- The same with the witness: `Ω(37a1) = 2ω` for the least positive real period `ω`. -/
theorem exists_minimalRealPeriod_E37Q : ∃ ω : ℝ,
    S51.IsRealPeriod ((curve37a1.baseChange ℚ).baseChange ℂ).periodLattice.toAddSubgroup ω ∧
      (curve37a1.baseChange ℚ).minimalRealPeriod = 2 * ω := by
  obtain ⟨ω, h⟩ := exists_isRealPeriod_periodLattice (curve37a1.baseChange ℚ)
  exact ⟨ω, h, minimalRealPeriod_E37Q_eq_two_mul h⟩

end TauTrack.Szpiro.RealPeriod
