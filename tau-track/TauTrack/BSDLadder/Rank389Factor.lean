module

public import TauTrack.BSDLadder.Rank37Derivative

/-!
# The level and gamma factor at `s = 1`, and the exact value `L′(37a1, 1) = 2·(2π/√37)·S`

TauCeti's Fricke-completed `L`-function of a cusp form `f` of weight `k` is
`Λ_N(s) = N^{s/2} Λ(f, s)` (`CuspForm.frickeCompletedL_eq_cpow_mul_Λ`), and Mathlib's `L(f, s)` is
`Λ(f, s) · 2/Γ_ℂ(s)` off `s = 0` (`ModularForm.L_apply_of_ne_zero`). So near any `s ≠ 0`,

  `L(f, s) = Λ_N(s) · h_N(s)`,  `h_N(s) = N^{−s/2} · 2/Γ_ℂ(s)`,

with `h_N` entire. This file records the consequences at the centre `s = 1` used by the rank-one
and rank-two rungs of the ladder.

* `L_eq_mul_levelFactor`, `differentiable_levelFactor`, `levelFactor_one`: the factorisation and
  **`h_N(1) = 2π/√N`** (from `Γ_ℂ(1) = 1/π`).
* `hasDerivAt_L_one_of_eq_zero`: **if `Λ_N(1) = 0` then `L′(f, 1) = (2π/√N) Λ_N′(1)`.**
* `deriv_deriv_L_one_of_eq_zero`: **if `Λ_N(1) = Λ_N′(1) = 0` then
  `L″(f, 1) = (2π/√N) Λ_N″(1)`** (used for 389a1, `Rank389Clause.lean`).
* `analyticOrderAt_eq_two_of_deriv_deriv_ne_zero`: an analytic function of order at least 2 at a
  point with non-zero second derivative there has order exactly 2.
* `deriv_L_newform37`: **`L′(f₃₇, 1) = 2xS` exactly**, with `x = 2π/√37` and
  `S = Σ aₘ J(m x)` the series of `Rank37Derivative.lean`; `deriv_L_newform37_pos`: it is positive.

Classical source: the factor `(√N/2π)^s Γ(s)` of the completed `L`-function of a weight-2 newform
(J. Cremona, *Algorithms for modular elliptic curves*, 2nd ed. (1997), §2.13).

Lane D of the 8 Dec 2026 push (round 2).
-/

@[expose] public section

open Real Filter Topology

noncomputable section

namespace TauTrack.BSDLadder.Rank389

open TauTrack.BSDLadder.Newform37 TauTrack.BSDLadder.Rank37

/-- The factor `h_N(s) = N^{−s/2} · 2/Γ_ℂ(s)`, with `L(f, s) = Λ_N(s) h_N(s)` for `s ≠ 0`. -/
def levelFactor (N : ℕ) (s : ℂ) : ℂ := ((N : ℂ) ^ (s / 2))⁻¹ * (2 * (Complex.Gammaℂ s)⁻¹)

theorem cpow_half_ne_zero {N : ℕ} (hN : N ≠ 0) (s : ℂ) : (N : ℂ) ^ (s / 2) ≠ 0 := fun h ↦
  (Nat.cast_ne_zero.2 hN) ((Complex.cpow_eq_zero_iff _ _).mp h).1

/-- `h_N` is entire. -/
theorem differentiable_levelFactor {N : ℕ} (hN : N ≠ 0) : Differentiable ℂ (levelFactor N) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (N : ℂ) ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl (Nat.cast_ne_zero.2 hN))
  exact (h1.inv (cpow_half_ne_zero hN s)).mul
    ((Complex.differentiable_Gammaℂ_inv s).const_mul 2)

/-- **`L(f, s) = Λ_N(s) · h_N(s)`** for `s ≠ 0`. -/
theorem L_eq_mul_levelFactor {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (N : ℕ+) (hk : 0 < k) {s : ℂ} (hs : s ≠ 0) :
    ModularForm.L hk f s = CuspForm.frickeCompletedL f N s * levelFactor N s := by
  have h2 := cpow_half_ne_zero N.ne_zero s
  rw [ModularForm.L_apply_of_ne_zero hk f hs, CuspForm.frickeCompletedL_eq_cpow_mul_Λ f N hk s,
    levelFactor, div_eq_mul_inv]
  rw [show ((N : ℕ) : ℂ) ^ (s / 2) * ModularForm.Λ hk f s *
      ((((N : ℕ) : ℂ) ^ (s / 2))⁻¹ * (2 * (Complex.Gammaℂ s)⁻¹)) =
      ModularForm.Λ hk f s * (((N : ℕ) : ℂ) ^ (s / 2) *
        ((((N : ℕ) : ℂ) ^ (s / 2))⁻¹ * (2 * (Complex.Gammaℂ s)⁻¹))) by ring,
    mul_inv_cancel_left₀ h2]

theorem L_eventuallyEq_mul_levelFactor {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (N : ℕ+) (hk : 0 < k) :
    ModularForm.L hk f =ᶠ[𝓝 1] (CuspForm.frickeCompletedL f N * levelFactor N) := by
  filter_upwards [eventually_ne_nhds one_ne_zero] with z hz
  exact L_eq_mul_levelFactor f N hk hz

/-- **`h_N(1) = 2π/√N`.** -/
theorem levelFactor_one {N : ℕ} (hN : N ≠ 0) :
    levelFactor N 1 = ((2 * π / Real.sqrt N : ℝ) : ℂ) := by
  have hs : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
  have h : (N : ℂ) ^ ((1 : ℂ) / 2) = ((Real.sqrt N : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg N)]
    push_cast
    rfl
  have hsc : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [levelFactor, h, Complex.Gammaℂ_one]
  push_cast
  field_simp

/-- **If `Λ_N(1) = 0` then `L′(f, 1) = Λ_N′(1) · h_N(1)`.** -/
theorem hasDerivAt_L_one_of_eq_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (N : ℕ+) (hk : 0 < k) {d : ℂ}
    (h0 : CuspForm.frickeCompletedL f N 1 = 0)
    (hd : HasDerivAt (CuspForm.frickeCompletedL f N) d 1) :
    HasDerivAt (ModularForm.L hk f) (d * levelFactor N 1) 1 := by
  have hh := ((differentiable_levelFactor N.ne_zero) 1).hasDerivAt
  have hprod := hd.mul hh
  rw [h0, zero_mul, add_zero] at hprod
  exact hprod.congr_of_eventuallyEq (L_eventuallyEq_mul_levelFactor f N hk)

/-- **If `Λ_N(1) = Λ_N′(1) = 0` then `L″(f, 1) = Λ_N″(1) · h_N(1)`.** -/
theorem deriv_deriv_L_one_of_eq_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (N : ℕ+) (hk : 0 < k)
    (h0 : CuspForm.frickeCompletedL f N 1 = 0)
    (h1 : deriv (CuspForm.frickeCompletedL f N) 1 = 0) :
    deriv (deriv (ModularForm.L hk f)) 1 =
      deriv (deriv (CuspForm.frickeCompletedL f N)) 1 * levelFactor N 1 := by
  set F := CuspForm.frickeCompletedL f N with hFdef
  set h := levelFactor N with hhdef
  have hF : Differentiable ℂ F := CuspForm.differentiable_frickeCompletedL f N
  have hH : Differentiable ℂ h := differentiable_levelFactor N.ne_zero
  have hprod : deriv (F * h) = fun z ↦ deriv F z * h z + F z * deriv h z := by
    funext z
    exact deriv_mul (hF z) (hH z)
  have hdF : DifferentiableAt ℂ (deriv F) 1 := ((hF.analyticAt 1).deriv).differentiableAt
  have hdH : DifferentiableAt ℂ (deriv h) 1 := ((hH.analyticAt 1).deriv).differentiableAt
  have hD : HasDerivAt (fun z ↦ deriv F z * h z + F z * deriv h z)
      (deriv (deriv F) 1 * h 1 + deriv F 1 * deriv h 1 +
        (deriv F 1 * deriv h 1 + F 1 * deriv (deriv h) 1)) 1 :=
    (hdF.hasDerivAt.mul (hH 1).hasDerivAt).add ((hF 1).hasDerivAt.mul hdH.hasDerivAt)
  rw [(L_eventuallyEq_mul_levelFactor f N hk).deriv.deriv_eq, hprod, hD.deriv, h0, h1]
  ring

/-- An analytic function vanishing to order at least 2 at `x`, with non-zero second derivative
there, vanishes to order exactly 2. -/
theorem analyticOrderAt_eq_two_of_deriv_deriv_ne_zero {F : ℂ → ℂ} {x : ℂ} (hF : AnalyticAt ℂ F x)
    (h2 : 2 ≤ analyticOrderAt F x) (hd : deriv (deriv F) x ≠ 0) : analyticOrderAt F x = 2 := by
  have hF0 : F x = 0 := by
    by_contra h
    rw [hF.analyticOrderAt_eq_zero.2 h] at h2
    exact absurd h2 (by norm_num)
  have e1 := hF.analyticOrderAt_deriv_add_one
  simp only [hF0, sub_zero] at e1
  have hd1 : AnalyticAt ℂ (deriv F) x := hF.deriv
  have hF1 : deriv F x = 0 := by
    by_contra h
    rw [hd1.analyticOrderAt_eq_zero.2 h, zero_add] at e1
    rw [← e1] at h2
    exact absurd h2 (by norm_num)
  have e2 := hd1.analyticOrderAt_deriv_add_one
  simp only [hF1, sub_zero] at e2
  rw [hd1.deriv.analyticOrderAt_eq_zero.2 hd, zero_add] at e2
  rw [← e1, ← e2]
  rfl

/-! ### The exact value of `L′(f₃₇, 1)` -/

/-- **`L′(f₃₇, 1) = 2xS`**, with `x = 2π/√37` and `S = Σ aₘ J(m x)` (`Rank37Derivative.lean`). -/
theorem deriv_L_newform37 :
    deriv (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm) 1 =
      ((2 * xi * S37 : ℝ) : ℂ) := by
  have h := hasDerivAt_L_one_of_eq_zero newform37.toCuspForm N37 (by norm_num : (0 : ℤ) < 2)
    Λ37_one hasDerivAt_Λ37_S37
  rw [h.deriv, levelFactor_one (by norm_num), show ((N37 : ℕ) : ℝ) = (37 : ℕ) from rfl,
    sqrt_natCast_37, xi]
  push_cast
  ring

/-- **`L′(f₃₇, 1) > 0`.** -/
theorem deriv_L_newform37_pos :
    0 < (deriv (ModularForm.L (by norm_num : (0 : ℤ) < 2) newform37.toCuspForm) 1).re := by
  rw [deriv_L_newform37, Complex.ofReal_re]
  exact mul_pos (mul_pos two_pos xi_pos) S37_pos

end TauTrack.BSDLadder.Rank389
