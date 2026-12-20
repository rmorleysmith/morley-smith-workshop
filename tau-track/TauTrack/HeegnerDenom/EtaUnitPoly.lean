/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.FrobCongDenom
public import TauTrack.S51.EtaQuotientPrime
public import TauTrack.S52.EtaPairForm

/-!
# Polynomial-in-eta-unit Fricke–Bézout certificates and the uniform prime-level eta unit

Generalises `HeegnerDenom.DenomBridge.FrickeBezout.ofEtaUnit` and `DenomBaseOne.ofEtaUnit` from
linear denominators `t - a` to arbitrary polynomials `D(t)` in an eta unit `t`, and constructs
the uniform eta unit `t_N = (η(τ)/η(Nτ))^{2d}` for every `N > 1` where `(N - 1)/12 = n/d` in
lowest terms.

Main results:

* `reciprocalScaled c₀ D`: the reciprocal-scaled polynomial `X^{deg D} · D(c₀ / X)` in `ℚ[X]`,
  satisfying `aeval x (reciprocalScaled c₀ D) = x ^ D.natDegree * aeval (c₀ / x) D` for `x ≠ 0`.
* `isGamma0Fn_aeval`: `IsGamma0Fn N ℚ` is closed under polynomial evaluation over `ℚ`.
* `DenomBridge.FrickeBezout.ofEtaUnitPoly`: given `t ∈ IsGamma0Fn N ℚ` with
  `t τ · t (w_N τ) = c₀ ≠ 0`, `D ∈ ℚ[X]` with `d = D(t)`, and `IsCoprime D (reciprocalScaled c₀ D)`,
  produces a `FrickeBezout` certificate with `u = U(t)`, `v = V(t) · t^{deg D}`, `m = 1` from
  `U · D + V · D* = 1`.
* `DenomBaseOne.ofEtaUnitPoly`: derives all eight `K`-rational values `(d₀, A₀, C₀, df₀, Af₀, Cf₀,
  u₀, v₀)` for `ofEtaUnitPoly` from `yK` and `t₀ ∈ K` with `ιK t₀ = t τ₁`.
* `etaUnitDen N` (`d = 12 / gcd(N - 1, 12)`), `etaUnit N` (`t_N = (η(τ)/η(Nτ))^{2d}`):
  - `etaUnit_eq_div`: `etaUnit N τ = (η τ / η (N * τ)) ^ (2 * d)`.
  - `etaUnit_mul_fricke`: `etaUnit N τ * etaUnit N (fricke N τ) = N ^ d` for every `1 < N`.
  - `isGamma0Fn_etaUnit`: `IsGamma0Fn N ℚ (etaUnit N)` for every `1 < N`.
  - `etaQuotientOrder_etaUnit_zero`, `natCast_mul_etaQuotientOrder_etaUnit_one`: cusp orders `-n`
    at `∞` and width-multiplied order `n = cuspidalIndex N` at `0`.
  - `etaUnitDen_eq_one_of_mod_twelve`, `etaUnit_eq_sq_of_mod_twelve`,
    `etaUnit_mul_fricke_of_mod_twelve`: specialization to `N ≡ 1 (mod 12)` (`d = 1`,
    `t_N = (η/η_N)²`, `t_N · (t_N ∘ w_N) = N`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open Complex Filter Function PowerSeries WeierstrassCurve
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open scoped MatrixGroups Topology Real WeierstrassCurve NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

open TauTrack TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.PeriodBridge
open TauTrack.S52

/-! ## Public meromorphic / `coeffSeries ℚ` closure helpers -/

theorem coeffSeries_rat_inv {x : LaurentSeries ℂ} (hx : x ∈ coeffSeries ℚ) :
    x⁻¹ ∈ coeffSeries ℚ := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a⁻¹, map_inv₀ (HahnSeries.mapRingHom (algebraMap ℚ ℂ)) a⟩

theorem coeffSeries_rat_div {x y : LaurentSeries ℂ}
    (hx : x ∈ coeffSeries ℚ) (hy : y ∈ coeffSeries ℚ) : x / y ∈ coeffSeries ℚ := by
  rw [div_eq_mul_inv]
  exact mul_mem hx (coeffSeries_rat_inv hy)

theorem coeffSeries_rat_sub {x y : LaurentSeries ℂ}
    (hx : x ∈ coeffSeries ℚ) (hy : y ∈ coeffSeries ℚ) : x - y ∈ coeffSeries ℚ := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, map_sub (HahnSeries.mapRingHom (algebraMap ℚ ℂ)) a b⟩

theorem coeffSeries_rat_neg {x : LaurentSeries ℂ} (hx : x ∈ coeffSeries ℚ) :
    -x ∈ coeffSeries ℚ := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, map_neg (HahnSeries.mapRingHom (algebraMap ℚ ℂ)) a⟩

theorem coeffSeries_rat_const (c : ℚ) :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun _ : ℍ ↦ (c : ℂ)) ∈ coeffSeries ℚ := by
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_const]
  exact ⟨HahnSeries.C c, by simp⟩

/-- A modular form on `Γ₀(N)` with integral `q`-expansion is meromorphic at `i∞` with
`laurentQExpansion` in `coeffSeries ℚ`. -/
theorem mer_and_coeff_rat_of_mf {N : ℕ} {k : ℤ}
    (M : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (MZ : ℤ⟦X⟧)
    (hM : PowerSeries.map (Int.castRingHom ℂ) MZ = qExpansion 1 M) :
    MeromorphicAt (cuspFunction 1 M) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 M ∈ coeffSeries ℚ := by
  have han : AnalyticAt ℂ (cuspFunction 1 M) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero M one_pos (one_mem_strictPeriods_Gamma0_map N)
  refine ⟨han.meromorphicAt, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han, ← hM]
  refine ⟨(PowerSeries.map (Int.castRingHom ℚ) MZ : LaurentSeries ℚ), ?_⟩
  ext n
  simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, PowerSeries.coeff_coe]
  split_ifs with hn
  · simp
  · simp [PowerSeries.coeff_map]

theorem mer_and_coeff_rat_div {F G : ℍ → ℂ}
    (hF : MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 (F / G)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (F / G) ∈ coeffSeries ℚ := by
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div hF.1 hG.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_div hF.1 hG.1]
  exact coeffSeries_rat_div hF.2 hG.2

theorem mer_and_coeff_rat_add {F G : ℍ → ℂ}
    (hF : MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 (F + G)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (F + G) ∈ coeffSeries ℚ := by
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add hF.1 hG.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_add hF.1 hG.1]
  exact add_mem hF.2 hG.2

theorem mer_and_coeff_rat_sub {F G : ℍ → ℂ}
    (hF : MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 (F - G)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (F - G) ∈ coeffSeries ℚ := by
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hF.1 hG.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_sub hF.1 hG.1]
  exact coeffSeries_rat_sub hF.2 hG.2

theorem mer_and_coeff_rat_mul {F G : ℍ → ℂ}
    (hF : MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 (F * G)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (F * G) ∈ coeffSeries ℚ := by
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hF.1 hG.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul hF.1 hG.1]
  exact mul_mem hF.2 hG.2

theorem mer_and_coeff_rat_const (c : ℚ) :
    MeromorphicAt (cuspFunction 1 (fun _ : ℍ ↦ (c : ℂ))) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun _ : ℍ ↦ (c : ℂ)) ∈ coeffSeries ℚ :=
  ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _, coeffSeries_rat_const c⟩

theorem mer_and_coeff_rat_of_eventuallyEq {F G : ℍ → ℂ}
    (hFG : F =ᶠ[atImInfty] G)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ := by
  have hcf : cuspFunction 1 F =ᶠ[𝓝[≠] 0] cuspFunction 1 G := by
    filter_upwards [self_mem_nhdsWithin,
      (UpperHalfPlane.tendsto_comap_im_ofComplex.comp
        (Function.Periodic.invQParam_tendsto one_pos)).eventually hFG] with q hq hq'
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq]
    exact hq'
  refine ⟨hG.1.congr hcf.symm, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq one_pos hFG]
  exact hG.2

private theorem hasFPowerSeriesOnBall_of_rep {A : ℤ⟦X⟧} {F : ℂ → ℂ} (hRep : Rep A F) :
    HasFPowerSeriesOnBall F
      (FormalMultilinearSeries.ofScalars (𝕜 := ℂ) ℂ (fun n ↦ (A.coeff n : ℂ))) 0 1 := by
  let c : ℕ → ℂ := fun n ↦ (A.coeff n : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars (𝕜 := ℂ) ℂ c
  change HasFPowerSeriesOnBall F p 0 1
  refine ⟨?_, by simp, ?_⟩
  · refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    have ht_top : t ≠ ⊤ := ne_top_of_lt ht
    have ht_real : t.toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top ht
    have ht_nn : 0 ≤ t.toReal := ENNReal.toReal_nonneg
    have hq : ‖(t.toReal : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg ht_nn] using ht_real
    obtain ⟨hs, -⟩ := hRep (t.toReal : ℂ) hq
    obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.bddAbove_range
    rw [← ENNReal.coe_toNNReal ht_top]
    refine FormalMultilinearSeries.le_radius_of_bound p C fun n ↦ ?_
    have hnorm : ‖p n‖ * (t.toNNReal : ℝ) ^ n = ‖c n * (t.toReal : ℂ) ^ n‖ := by
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht_nn]
      rfl
    rw [hnorm]
    exact hC ⟨n, rfl⟩
  · intro y hy
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] at hy
    obtain ⟨hs, he⟩ := hRep y hy
    rw [zero_add, ← he]
    have hterm : ∀ n, p n (fun _ : Fin n ↦ y) = c n * y ^ n := fun n ↦ by
      change (FormalMultilinearSeries.ofScalars (𝕜 := ℂ) ℂ c n) (fun _ : Fin n ↦ y) = c n * y ^ n
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    simp_rw [hterm]
    exact hs.of_norm.hasSum

/-- A function `τ ↦ F (qParam 1 τ)` represented on the unit disc by an integral power series `A`
is analytic at `q = 0` with `laurentQExpansion 1` in `coeffSeries ℚ`. -/
theorem mer_and_coeff_rat_of_rep {A : ℤ⟦X⟧} {F : ℂ → ℂ} (hRep : Rep A F) :
    MeromorphicAt (cuspFunction 1 (fun τ : ℍ ↦ F (Periodic.qParam 1 (τ : ℂ)))) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ : ℍ ↦ F (Periodic.qParam 1 (τ : ℂ))) ∈
        coeffSeries ℚ := by
  have hF_series := hasFPowerSeriesOnBall_of_rep hRep
  have hF_an : AnalyticAt ℂ F 0 := ⟨_, 1, hF_series⟩
  let g : ℍ → ℂ := fun τ ↦ F (Periodic.qParam 1 (τ : ℂ))
  have hcf_ne : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → cuspFunction 1 g q = F q := by
    intro q hq hq1
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq1 hq
    simp only [cuspFunction, g, Periodic.cuspFunction_eq_of_ne_zero 1 _ hq, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos him, Periodic.qParam_right_inv one_ne_zero hq]
  have hcf_ev : cuspFunction 1 g =ᶠ[𝓝[≠] 0] F := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hq1
    exact hcf_ne q hq (by simpa [Metric.mem_ball, dist_zero_right] using hq1)
  have hcf_zero : cuspFunction 1 g 0 = F 0 := by
    have hlim : Tendsto (cuspFunction 1 g) (𝓝[≠] 0) (𝓝 (F 0)) :=
      (hF_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hcf_ev.symm
    change Periodic.cuspFunction 1 (g ∘ UpperHalfPlane.ofComplex) 0 = F 0
    rw [Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    exact hlim.limUnder_eq
  have hcf_nhds : cuspFunction 1 g =ᶠ[𝓝 0] F := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq1
    by_cases hq : q = 0
    · rw [hq, hcf_zero]
    · exact hcf_ne q hq (by simpa [Metric.mem_ball, dist_zero_right] using hq1)
  have han : AnalyticAt ℂ (cuspFunction 1 g) 0 := hF_an.congr hcf_nhds.symm
  refine ⟨han.meromorphicAt, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han]
  have hqexp : qExpansion 1 g = PowerSeries.map (Int.castRingHom ℂ) A := by
    ext n
    rw [PowerSeries.coeff_map, Int.coe_castRingHom]
    refine (TauCeti.UpperHalfPlane.qExpansion_coeff_unique (f := g) (c := fun m ↦ (A.coeff m : ℂ))
      one_pos han (fun τ ↦ ?_) n).symm
    have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
    obtain ⟨hs, he⟩ := hRep _ hq
    dsimp only [g]
    rw [← he]
    simpa only [smul_eq_mul] using hs.of_norm.hasSum
  rw [hqexp]
  refine ⟨(PowerSeries.map (Int.castRingHom ℚ) A : LaurentSeries ℚ), ?_⟩
  ext n
  simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, PowerSeries.coeff_coe]
  split_ifs with hn
  · simp
  · simp [PowerSeries.coeff_map]

/-- `IsGamma0Fn N ℚ` is closed under polynomial evaluation over `ℚ`. -/
theorem isGamma0Fn_aeval {N : ℕ} [NeZero N] {t : ℍ → ℂ} (ht : IsGamma0Fn N ℚ t)
    (P : Polynomial ℚ) :
    IsGamma0Fn N ℚ (fun τ ↦ Polynomial.aeval (t τ) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun τ ↦ Polynomial.aeval (t τ) (p + q)) =
        (fun τ ↦ Polynomial.aeval (t τ) p) + (fun τ ↦ Polynomial.aeval (t τ) q) := by
      funext τ; simp [map_add]
    rw [h]
    exact hp.add hq
  | monomial n a =>
    have h : (fun τ ↦ Polynomial.aeval (t τ) (Polynomial.monomial n a)) =
        (fun _ ↦ (a : ℂ)) * (fun τ ↦ t τ ^ n) := by
      funext τ
      simp [Polynomial.aeval_monomial]
    rw [h]
    exact (IsGamma0Fn.const a).mul (ht.pow n)

/-! ## Reciprocal-scaled polynomial and `FrickeBezout.ofEtaUnitPoly` -/

/-- The reciprocal-scaled polynomial `D*(X) = X^{deg D} · D(c₀ / X)` in `ℚ[X]`. -/
def reciprocalScaled (c₀ : ℚ) (D : Polynomial ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (D.natDegree + 1),
    Polynomial.monomial (D.natDegree - i) (D.coeff i * c₀ ^ i)

/-- Evaluation of `reciprocalScaled c₀ D` at any nonzero element `x` of a `ℚ`-algebra field `L`:
`D*(x) = x^{deg D} · D(c₀ / x)`. -/
theorem aeval_reciprocalScaled {L : Type*} [Field L] [Algebra ℚ L]
    (c₀ : ℚ) (D : Polynomial ℚ) {x : L} (hx : x ≠ 0) :
    Polynomial.aeval x (reciprocalScaled c₀ D) =
      x ^ D.natDegree * Polynomial.aeval ((c₀ : L) / x) D := by
  rw [reciprocalScaled, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ D.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.aeval_monomial, Algebra.smul_def, map_mul, map_pow, eq_ratCast, eq_ratCast,
    div_pow]
  have hxpow : x ^ i ≠ 0 := pow_ne_zero i hx
  have hsplit : x ^ D.natDegree = x ^ (D.natDegree - i) * x ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  rw [hsplit]
  field_simp [hxpow]

/-- Evaluation of `reciprocalScaled c₀ D` at an eta unit `t` satisfying `t τ · t (w_N τ) = c₀`:
`D*(t τ) = t τ ^ (deg D) · D(t (w_N τ))`. -/
theorem aeval_reciprocalScaled_fricke {N : ℕ} [NeZero N] {t : ℍ → ℂ} {c₀ : ℚ} (hc₀ : c₀ ≠ 0)
    (hfr : ∀ τ : ℍ, t τ * t (fricke N τ) = (c₀ : ℂ)) (D : Polynomial ℚ) (τ : ℍ) :
    Polynomial.aeval (t τ) (reciprocalScaled c₀ D) =
      t τ ^ D.natDegree * Polynomial.aeval (t (fricke N τ)) D := by
  have ht0 : t τ ≠ 0 := by
    intro h0
    have h := hfr τ
    rw [h0, zero_mul] at h
    exact hc₀ (Rat.cast_eq_zero.mp h.symm)
  have hdiv : (c₀ : ℂ) / t τ = t (fricke N τ) :=
    div_eq_of_eq_mul ht0 ((hfr τ).symm.trans (mul_comm _ _))
  rw [aeval_reciprocalScaled c₀ D ht0, hdiv]

/-- **Polynomial-in-eta-unit constructor for `FrickeBezout` (explicit Bézout witnesses)**:
given `t ∈ IsGamma0Fn N ℚ` with `t τ · t (w_N τ) = c₀ ≠ 0`, `P ∈ ℚ[X]` with `D.d = P(t)`,
and `U, V ∈ ℚ[X]` satisfying `U · P + V · P* = 1`, produces a `FrickeBezout` certificate
with `u = U(t)`, `v = V(t) · t^{deg P}`, `m = 1`. -/
def DenomBridge.FrickeBezout.ofEtaUnitPolyExplicit {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (hε : ε = 1 ∨ ε = -1) (t : ℍ → ℂ) (ht : IsGamma0Fn N ℚ t) (c₀ : ℚ) (hc₀ : c₀ ≠ 0)
    (hfr : ∀ τ : ℍ, t τ * t (fricke N τ) = (c₀ : ℂ))
    (P U V : Polynomial ℚ) (hUV : U * P + V * reciprocalScaled c₀ P = 1)
    (hd_eq : ∀ τ : ℍ, D.d τ = Polynomial.aeval (t τ) P) :
    D.FrickeBezout fr where
  hε := hε
  u := fun τ ↦ Polynomial.aeval (t τ) U
  v := fun τ ↦ Polynomial.aeval (t τ) V * t τ ^ P.natDegree
  m := 1
  hu := isGamma0Fn_aeval ht U
  hv := (isGamma0Fn_aeval ht V).mul (ht.pow P.natDegree)
  hm := one_ne_zero
  bezout τ := by
    have heval := congrArg (Polynomial.aeval (t τ)) hUV
    simp only [map_add, map_mul, map_one] at heval
    rw [aeval_reciprocalScaled_fricke hc₀ hfr P τ] at heval
    rw [hd_eq τ, hd_eq (fricke N τ), Rat.cast_one]
    linear_combination heval

/-- **Polynomial-in-eta-unit constructor for `FrickeBezout`**:
given `t ∈ IsGamma0Fn N ℚ` with `t τ · t (w_N τ) = c₀ ≠ 0`, `P ∈ ℚ[X]` with `D.d = P(t)`,
and `IsCoprime P (reciprocalScaled c₀ P)` in `ℚ[X]`, produces a `FrickeBezout` certificate
with `u = U(t)`, `v = V(t) · t^{deg P}`, `m = 1` from `U · P + V · P* = 1`. -/
def DenomBridge.FrickeBezout.ofEtaUnitPoly {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (hε : ε = 1 ∨ ε = -1) (t : ℍ → ℂ) (ht : IsGamma0Fn N ℚ t) (c₀ : ℚ) (hc₀ : c₀ ≠ 0)
    (hfr : ∀ τ : ℍ, t τ * t (fricke N τ) = (c₀ : ℂ))
    (P : Polynomial ℚ) (hcop : IsCoprime P (reciprocalScaled c₀ P))
    (hd_eq : ∀ τ : ℍ, D.d τ = Polynomial.aeval (t τ) P) :
    D.FrickeBezout fr :=
  DenomBridge.FrickeBezout.ofEtaUnitPolyExplicit hε t ht c₀ hc₀ hfr P
    hcop.choose hcop.choose_spec.choose hcop.choose_spec.choose_spec hd_eq

private theorem map_aeval_rat {K : Type*} [Field K] [Algebra ℚ K]
    (ιK : K →+* ℂ) (t₀ : K) (Q : Polynomial ℚ) :
    ιK (Polynomial.aeval t₀ Q) = Polynomial.aeval (ιK t₀) Q := by
  have hcomp : ιK.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := Subsingleton.elim _ _
  have h := Polynomial.hom_eval₂ Q (algebraMap ℚ K) ιK t₀
  simp only [Polynomial.aeval_def] at h ⊢
  rw [h, hcomp]

/-- **Polynomial-in-eta-unit constructor for `DenomBaseOne`**: automatically derives all eight
`K`-rational values `(d₀, A₀, C₀, df₀, Af₀, Cf₀, u₀, v₀)` for `FrickeBezout.ofEtaUnitPoly` from
`yK` and `t₀ : K` (`ιK t₀ = t τ₁`) whenever neither `d(τ₁)` nor `d(w_N τ₁)` vanishes. -/
def DenomBaseOne.ofEtaUnitPoly {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    {hε : ε = 1 ∨ ε = -1} {t : ℍ → ℂ} {ht : IsGamma0Fn N ℚ t} {c₀ : ℚ} {hc₀ : c₀ ≠ 0}
    {hfr : ∀ τ : ℍ, t τ * t (fricke N τ) = (c₀ : ℂ)}
    {P : Polynomial ℚ} {hcop : IsCoprime P (reciprocalScaled c₀ P)}
    {hd_eq : ∀ τ : ℍ, D.d τ = Polynomial.aeval (t τ) P}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [NumberField.IsTotallyComplex K]
    [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1)
    (H : HeegnerPrime K N) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (ιK : K →+* ℂ) (τ₁ : ℍ) (yK : (W⁄K).toAffine.Point)
    (hyK_C : mapPointKToC W K ιK yK = D.base.param τ₁)
    (hlat_top : ((scaleGL N • τ₁).periodPair.lattice : Set ℂ) =
      ιK '' (Set.range (algebraMap (𝓞 K) K)))
    (hlat_bot : (((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr (Fact.out : N.Prime).ne_zero)) •
      τ₁.periodPair).lattice : Set ℂ) =
      ιK '' (algebraMap (𝓞 K) K '' (H.𝔫' : Set (𝓞 K))))
    (hconj_τ₁ : conjPointC W (D.base.param τ₁) = ε • D.base.param τ₁ + ratPointC W fr.T₀)
    (t₀ : K) (ht₀ : ιK t₀ = t τ₁) (ht₀_ne : t₀ ≠ 0)
    (hd₁_ne : D.d τ₁ ≠ 0) (hdf₁_ne : D.d (fricke N τ₁) ≠ 0) :
    DenomBaseOne D fr
      (DenomBridge.FrickeBezout.ofEtaUnitPoly hε t ht c₀ hc₀ hfr P hcop hd_eq) K hK := by
  have ht_neC : t τ₁ ≠ 0 := by rw [← ht₀]; exact (map_ne_zero ιK).mpr ht₀_ne
  have htf₀ : ιK ((c₀ : K) / t₀) = t (fricke N τ₁) := by
    rw [map_div₀, map_ratCast, ht₀]
    exact (eq_div_of_mul_eq ht_neC ((mul_comm _ _).trans (hfr τ₁))).symm
  let d₀ : K := Polynomial.aeval t₀ P
  let df₀ : K := Polynomial.aeval ((c₀ : K) / t₀) P
  have hd₀_eq : ιK d₀ = D.d τ₁ := by
    dsimp only [d₀]; rw [map_aeval_rat, ht₀, hd_eq]
  have hdf₀_eq : ιK df₀ = D.d (fricke N τ₁) := by
    dsimp only [df₀]; rw [map_aeval_rat, htf₀, hd_eq]
  have hex1 : ∃ x₁ y₁ : K, ιK x₁ = D.A τ₁ / D.d τ₁ ^ 2 ∧ ιK y₁ = D.C τ₁ / D.d τ₁ ^ 3 := by
    cases hy : yK with
    | zero =>
      exfalso
      obtain ⟨_, e⟩ := D.param_eq_some τ₁ hd₁_ne
      have h0 : mapPointKToC W K ιK yK = 0 := by rw [hy]; exact map_zero _
      rw [hyK_C, e] at h0
      cases h0
    | some x₁ y₁ hns₁ =>
      obtain ⟨_, e1⟩ := mapPointKToC_some W K ιK hns₁
      obtain ⟨_, e2⟩ := D.param_eq_some τ₁ hd₁_ne
      have h0 := hyK_C
      rw [hy, e1, e2, Affine.Point.some.injEq] at h0
      exact ⟨x₁, y₁, h0.1, h0.2⟩
  let yKf : (W⁄K).toAffine.Point := ε • yK + mapPointQToK W K fr.T₀
  have hyKf_C : mapPointKToC W K ιK yKf = D.base.param (fricke N τ₁) := by
    dsimp only [yKf]
    rw [map_add, map_zsmul, hyK_C, mapPointKToC_mapPointQToK, fr.param_fricke]
  have hex2 : ∃ xf yf : K,
      ιK xf = D.A (fricke N τ₁) / D.d (fricke N τ₁) ^ 2 ∧
      ιK yf = D.C (fricke N τ₁) / D.d (fricke N τ₁) ^ 3 := by
    cases hy : yKf with
    | zero =>
      exfalso
      obtain ⟨_, e⟩ := D.param_eq_some (fricke N τ₁) hdf₁_ne
      have h0 : mapPointKToC W K ιK yKf = 0 := by rw [hy]; exact map_zero _
      rw [hyKf_C, e] at h0
      cases h0
    | some xf yf hns₂ =>
      obtain ⟨_, e1⟩ := mapPointKToC_some W K ιK hns₂
      obtain ⟨_, e2⟩ := D.param_eq_some (fricke N τ₁) hdf₁_ne
      have h0 := hyKf_C
      rw [hy, e1, e2, Affine.Point.some.injEq] at h0
      exact ⟨xf, yf, h0.1, h0.2⟩
  refine
    { hdiscr := hdiscr
      hCl := hCl
      H := H
      hmul := hmul
      hne := hne
      ιK := ιK
      τ₁ := τ₁
      yK := yK
      hyK_C := hyK_C
      hlat_top := hlat_top
      hlat_bot := hlat_bot
      hconj_τ₁ := hconj_τ₁
      d₀ := d₀
      A₀ := hex1.choose * d₀ ^ 2
      C₀ := hex1.choose_spec.choose * d₀ ^ 3
      df₀ := df₀
      Af₀ := hex2.choose * df₀ ^ 2
      Cf₀ := hex2.choose_spec.choose * df₀ ^ 3
      u₀ := Polynomial.aeval t₀ hcop.choose
      v₀ := Polynomial.aeval t₀ hcop.choose_spec.choose * t₀ ^ P.natDegree
      hd₀ := hd₀_eq
      hA₀ := by
        rw [map_mul, map_pow, hex1.choose_spec.choose_spec.1, hd₀_eq,
          div_mul_cancel₀ _ (pow_ne_zero 2 hd₁_ne)]
      hC₀ := by
        rw [map_mul, map_pow, hex1.choose_spec.choose_spec.2, hd₀_eq,
          div_mul_cancel₀ _ (pow_ne_zero 3 hd₁_ne)]
      hdf₀ := hdf₀_eq
      hAf₀ := by
        rw [map_mul, map_pow, hex2.choose_spec.choose_spec.1, hdf₀_eq,
          div_mul_cancel₀ _ (pow_ne_zero 2 hdf₁_ne)]
      hCf₀ := by
        rw [map_mul, map_pow, hex2.choose_spec.choose_spec.2, hdf₀_eq,
          div_mul_cancel₀ _ (pow_ne_zero 3 hdf₁_ne)]
      hu₀ := by
        change ιK (Polynomial.aeval t₀ hcop.choose) = Polynomial.aeval (t τ₁) hcop.choose
        rw [map_aeval_rat, ht₀]
      hv₀ := by
        change ιK (Polynomial.aeval t₀ hcop.choose_spec.choose * t₀ ^ P.natDegree) =
          Polynomial.aeval (t τ₁) hcop.choose_spec.choose * t τ₁ ^ P.natDegree
        rw [map_mul, map_pow, map_aeval_rat, ht₀] }

/-! ## Uniform prime-level eta unit `t_N = (η(τ)/η(Nτ))^{2d}` -/

/-- The reduced denominator `d = 12 / gcd(N - 1, 12)` of `(N - 1)/12 = n/d`. -/
def etaUnitDen (N : ℕ) : ℕ := 12 / (N - 1).gcd 12

theorem etaRootExponent_eq_two_mul_etaUnitDen (N : ℕ) :
    etaRootExponent N = 2 * etaUnitDen N := by
  have hdvd : (N - 1).gcd 12 ∣ 12 := Nat.gcd_dvd_right _ _
  have h24 : 24 = 2 * 12 := by norm_num
  rw [etaRootExponent, etaUnitDen, h24, Nat.mul_div_assoc 2 hdvd]

theorem etaUnitDen_eq_den {N : ℕ} (hN : N ≠ 0) :
    etaUnitDen N = (((N : ℚ) - 1) / 12).den :=
  (TauCeti.den_natCast_sub_one_div_twelve hN).symm

theorem etaUnitDen_pos (N : ℕ) : 0 < etaUnitDen N := by
  rw [etaUnitDen]
  exact Nat.div_pos (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ (by norm_num))

theorem two_mul_etaUnitDen_mul_sub_one (N : ℕ) :
    2 * etaUnitDen N * (N - 1) = 24 * cuspidalIndex N := by
  rw [← etaRootExponent_eq_two_mul_etaUnitDen, etaRootExponent_mul]

/-- The uniform eta unit `t_N(τ) = (η(τ)/η(Nτ))^{2d}` for `N > 1`, where
`(N - 1)/12 = n/d` in lowest terms (`n = cuspidalIndex N`, `d = etaUnitDen N`). -/
def etaUnit (N : ℕ) (τ : ℍ) : ℂ :=
  etaQuotient N (rootExponents N (etaRootExponent N)) τ

theorem etaUnit_eq_div {N : ℕ} (hN : 1 < N) (τ : ℍ) :
    etaUnit N τ = (η (τ : ℂ) / η ((N : ℂ) * (τ : ℂ))) ^ (2 * etaUnitDen N) := by
  rw [etaUnit, etaQuotient_rootExponents hN, etaRootExponent_eq_two_mul_etaUnitDen,
    div_eq_mul_inv, mul_pow, inv_pow, zpow_neg, zpow_natCast, zpow_natCast]

theorem etaUnit_ne_zero (N : ℕ) (τ : ℍ) : etaUnit N τ ≠ 0 :=
  etaQuotient_rootExponents_ne_zero _ τ

theorem etaUnit_smul {N : ℕ} (hN : 1 < N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    etaUnit N (γ • τ) = etaUnit N τ :=
  etaRoot_smul hN hγ τ

/-- **Fricke law for the uniform eta unit**: `t_N(τ) · t_N(w_N τ) = N^d` for every `N > 1`. -/
theorem etaUnit_mul_fricke {N : ℕ} (hN : 1 < N) [NeZero N] (τ : ℍ) :
    etaUnit N τ * etaUnit N (fricke N τ) = ((N : ℂ) ^ etaUnitDen N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hNτ_im : 0 < ((N : ℂ) * (τ : ℂ)).im := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul]
    exact mul_pos hNpos τ.im_pos
  have hfr_pt : ((fricke N τ : ℍ) : ℂ) = -1 / ((N : ℂ) * (τ : ℂ)) := by
    rw [coe_fricke]
  have hNfr_pt : (N : ℂ) * ((fricke N τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [hfr_pt]; field_simp [hN0, hτ0]
  have hη1 : η ((fricke N τ : ℍ) : ℂ) =
      Complex.sqrt (-Complex.I * ((N : ℂ) * (τ : ℂ))) * η ((N : ℂ) * (τ : ℂ)) := by
    rw [hfr_pt, eta_neg_one_div hNτ_im]
  have hη2 : η ((N : ℂ) * ((fricke N τ : ℍ) : ℂ)) =
      Complex.sqrt (-Complex.I * (τ : ℂ)) * η (τ : ℂ) := by
    rw [hNfr_pt, eta_neg_one_div τ.im_pos]
  have hsq : (η (τ : ℂ) / η ((N : ℂ) * (τ : ℂ))) ^ 2 *
      (η ((fricke N τ : ℍ) : ℂ) / η ((N : ℂ) * ((fricke N τ : ℍ) : ℂ))) ^ 2 = (N : ℂ) := by
    rw [hη1, hη2, div_pow, div_pow, mul_pow, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt]
    have h1 := ModularForm.eta_ne_zero τ.im_pos
    have h2 := ModularForm.eta_ne_zero hNτ_im
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [h1, h2, hI, hτ0]
  rw [etaUnit_eq_div hN τ, etaUnit_eq_div hN (fricke N τ), pow_mul, pow_mul, ← mul_pow, hsq]

theorem etaUnit_fricke {N : ℕ} (hN : 1 < N) [NeZero N] (τ : ℍ) :
    etaUnit N (fricke N τ) = ((N : ℂ) ^ etaUnitDen N) / etaUnit N τ :=
  eq_div_of_mul_eq (etaUnit_ne_zero N τ) ((mul_comm _ _).trans (etaUnit_mul_fricke hN τ))

private theorem eta_natCast_mul_prod (d : ℕ) (τ : ℂ) :
    η ((d : ℂ) * τ) = Periodic.qParam 24 ((d : ℂ) * τ) *
      ∏' n : ℕ, (1 - (Periodic.qParam 1 τ ^ d) ^ (n + 1)) := by
  have h3 : ∀ n : ℕ, eta_q n ((d : ℂ) * τ) = (Periodic.qParam 1 τ ^ d) ^ (n + 1) := by
    intro n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, h3]

private theorem etaUnit_eq_div_rep {N : ℕ} (hN : 1 < N) (τ : ℍ) :
    etaUnit N τ =
      ((∏' n : ℕ, (1 - Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ (2 * etaUnitDen N)) /
      (Periodic.qParam 1 (τ : ℂ) ^ cuspidalIndex N *
        (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ N) ^ (n + 1))) ^ (2 * etaUnitDen N)) := by
  have h1 := eta_natCast_mul_prod 1 (τ : ℂ)
  have hN' := eta_natCast_mul_prod N (τ : ℂ)
  push_cast at h1
  rw [one_mul, pow_one] at h1
  rw [etaUnit_eq_div hN, h1, hN', div_pow, mul_pow, mul_pow]
  have hq : Periodic.qParam 24 (τ : ℂ) ^ (2 * etaUnitDen N) /
      Periodic.qParam 24 ((N : ℂ) * (τ : ℂ)) ^ (2 * etaUnitDen N) =
      (Periodic.qParam 1 (τ : ℂ) ^ cuspidalIndex N)⁻¹ := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_sub, ← Complex.exp_neg]
    congr 1
    have hmul := two_mul_etaUnitDen_mul_sub_one N
    have hmulC : (2 * (etaUnitDen N : ℂ)) * ((N : ℂ) - 1) =
        24 * (cuspidalIndex N : ℂ) := by
      have hcast : ((2 * etaUnitDen N * (N - 1) : ℕ) : ℂ) = ((24 * cuspidalIndex N : ℕ) : ℂ) :=
        congrArg Nat.cast hmul
      push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hcast
      exact hcast
    set z : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)
    have h24 : (24 : ℂ) ≠ 0 := by norm_num
    have h1' : ((2 * etaUnitDen N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) / ((24 : ℝ) : ℂ)) -
        ((2 * etaUnitDen N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((N : ℂ) * (τ : ℂ)) / ((24 : ℝ) : ℂ)) =
        -((cuspidalIndex N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) / ((1 : ℝ) : ℂ))) := by
      have hz1 : 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) = z := rfl
      have hzN : 2 * (Real.pi : ℂ) * Complex.I * ((N : ℂ) * (τ : ℂ)) = (N : ℂ) * z := by
        dsimp only [z]; ring
      rw [hz1, hzN, Complex.ofReal_ofNat, Complex.ofReal_one, div_one, Nat.cast_mul, Nat.cast_ofNat]
      calc (2 * (etaUnitDen N : ℂ)) * (z / 24) - (2 * (etaUnitDen N : ℂ)) * ((N : ℂ) * z / 24)
          = -(((2 * (etaUnitDen N : ℂ)) * ((N : ℂ) - 1)) * z / 24) := by ring
        _ = -((24 * (cuspidalIndex N : ℂ)) * z / 24) := by rw [hmulC]
        _ = -((cuspidalIndex N : ℂ) * z) := by field_simp [h24]
    exact h1'
  rw [mul_div_mul_comm, hq, inv_mul_eq_div, div_div, mul_comm (Periodic.qParam 1 (τ : ℂ) ^ _)]

private theorem mer_and_coeff_etaUnit {N : ℕ} (hN : 1 < N) :
    MeromorphicAt (cuspFunction 1 (etaUnit N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (etaUnit N) ∈ coeffSeries ℚ := by
  have hN0 : N ≠ 0 := by omega
  have h2d : 2 * etaUnitDen N ≠ 0 := by have := etaUnitDen_pos N; omega
  have hci : cuspidalIndex N ≠ 0 := (TauCeti.cuspidalIndex_pos hN).ne'
  let Fnum : ℂ → ℂ := fun q ↦ (∏' n : ℕ, (1 - q ^ (n + 1))) ^ (2 * etaUnitDen N)
  let Fden : ℂ → ℂ := fun q ↦
    q ^ cuspidalIndex N * (∏' n : ℕ, (1 - (q ^ N) ^ (n + 1))) ^ (2 * etaUnitDen N)
  have hnum : Rep (pentagonalSeries ℤ ^ (2 * etaUnitDen N)) Fnum :=
    Rep.euler.pow h2d
  have hden : Rep (PowerSeries.X ^ cuspidalIndex N *
        (PowerSeries.expand N hN0 (pentagonalSeries ℤ)) ^ (2 * etaUnitDen N)) Fden :=
    (Rep.var.pow hci).mul ((rep_expand Rep.euler N hN0).pow h2d)
  have heq : etaUnit N =
      (fun τ : ℍ ↦ Fnum (Periodic.qParam 1 (τ : ℂ))) /
      (fun τ : ℍ ↦ Fden (Periodic.qParam 1 (τ : ℂ))) := by
    funext τ
    exact etaUnit_eq_div_rep hN τ
  rw [heq]
  exact mer_and_coeff_rat_div
    (mer_and_coeff_rat_of_rep (F := Fnum) hnum)
    (mer_and_coeff_rat_of_rep (F := Fden) hden)

/-- **Uniform eta unit lemma**: for every `N > 1`, `t_N = (η(τ)/η(Nτ))^{2d}` lies in
`IsGamma0Fn N ℚ`, where `(N - 1)/12 = n/d` in lowest terms. -/
theorem isGamma0Fn_etaUnit {N : ℕ} (hN : 1 < N) [NeZero N] :
    IsGamma0Fn N ℚ (etaUnit N) where
  mdiff := mdifferentiable_etaQuotient N (rootExponents N (etaRootExponent N))
  inv _ hγ τ := etaUnit_smul hN hγ τ
  mer := (mer_and_coeff_etaUnit hN).1
  coeff := (mer_and_coeff_etaUnit hN).2
  mer_fricke := by
    have h : etaUnit N ∘ fricke N =
        (fun _ : ℍ ↦ ((((N : ℚ) ^ etaUnitDen N) : ℚ) : ℂ)) / etaUnit N := by
      funext τ
      simp only [Function.comp_apply, Pi.div_apply, etaUnit_fricke hN, Rat.cast_pow, Rat.cast_natCast]
    rw [h]
    exact (mer_and_coeff_rat_div (mer_and_coeff_rat_const ((N : ℚ) ^ etaUnitDen N))
      (mer_and_coeff_etaUnit hN)).1
  coeff_fricke := by
    have h : etaUnit N ∘ fricke N =
        (fun _ : ℍ ↦ ((((N : ℚ) ^ etaUnitDen N) : ℚ) : ℂ)) / etaUnit N := by
      funext τ
      simp only [Function.comp_apply, Pi.div_apply, etaUnit_fricke hN, Rat.cast_pow, Rat.cast_natCast]
    rw [h]
    exact (mer_and_coeff_rat_div (mer_and_coeff_rat_const ((N : ℚ) ^ etaUnitDen N))
      (mer_and_coeff_etaUnit hN)).2

/-- At the cusp `∞`, `etaUnit N` has order `-n = -cuspidalIndex N`. -/
theorem etaQuotientOrder_etaUnit_zero {N : ℕ} (hN : 1 < N) :
    etaQuotientOrder N (rootExponents N (etaRootExponent N)) 0 = -(cuspidalIndex N : ℚ) :=
  etaQuotientOrder_etaRoot_zero hN

/-- At the cusp `0` (width `N`), `etaUnit N` has width-multiplied order `n = cuspidalIndex N`. -/
theorem natCast_mul_etaQuotientOrder_etaUnit_one {N : ℕ} (hN : 1 < N) :
    (N : ℚ) * etaQuotientOrder N (rootExponents N (etaRootExponent N)) 1 = cuspidalIndex N :=
  natCast_mul_etaQuotientOrder_etaRoot_one hN

/-! ### Specialization to `N ≡ 1 (mod 12)` (e.g. `N = 37, 73, 109`) -/

theorem etaUnitDen_eq_one_of_mod_twelve {N : ℕ} (h12 : 12 ∣ N - 1) :
    etaUnitDen N = 1 := by
  rw [etaUnitDen, Nat.gcd_eq_right h12, Nat.div_self (by norm_num)]

theorem etaUnit_eq_sq_of_mod_twelve {N : ℕ} (hN : 1 < N) (h12 : 12 ∣ N - 1) (τ : ℍ) :
    etaUnit N τ = (η (τ : ℂ) / η ((N : ℂ) * (τ : ℂ))) ^ 2 := by
  rw [etaUnit_eq_div hN, etaUnitDen_eq_one_of_mod_twelve h12, mul_one]

theorem etaUnit_mul_fricke_of_mod_twelve {N : ℕ} (hN : 1 < N) [NeZero N] (h12 : 12 ∣ N - 1)
    (τ : ℍ) :
    etaUnit N τ * etaUnit N (fricke N τ) = (N : ℂ) := by
  rw [etaUnit_mul_fricke hN, etaUnitDen_eq_one_of_mod_twelve h12, pow_one]

end TauTrack.HeegnerDenom
