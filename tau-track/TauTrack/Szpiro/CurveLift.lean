module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Lifting a solution of `y'² = 4y³ − g₂y − g₃` through `℘`

Let `Λ` be a lattice with invariants `g₂, g₃`, and let `p, q, e` be holomorphic on a connected
open set `U ⊆ ℂ` with

  `q² = 4p³ − g₂p − g₃`,   `p' = e'·q`,   `e' ≠ 0`,

and `q(z₀) ≠ 0` at one point. Then there is a constant `c` with

  `e(z) + c ∉ Λ`,   `℘_Λ(e(z) + c) = p(z)`,   `℘'_Λ(e(z) + c) = q(z)`   for all `z ∈ U`

(`exists_lift`). In the language of differentials: a holomorphic map `z ↦ (p, q)` into the curve
`E_Λ : Y² = 4X³ − g₂X − g₃` pulls the invariant differential `dX/Y` back to `de`, and then `e + c`
is the elliptic logarithm of `(p, q)` along `U`. This is Weierstrass's uniformization read
backwards: the inverse of `z ↦ (℘(z), ℘'(z))` is `∫ dX/Y`.

## Proof

* `exists_eventually_lift`: near `z₀`, choose `w₀ ∉ Λ` with `℘(w₀) = p(z₀)`, `℘'(w₀) = q(z₀)`
  (TauCeti's surjectivity of `℘`, and `℘(−w) = ℘(w)`, `℘'(−w) = −℘'(w)` to fix the sign). Since
  `℘'(w₀) ≠ 0`, `℘` is a local biholomorphism at `w₀` (Mathlib's inverse function theorem), and
  `W = ℘⁻¹ ∘ p` has `W' = p'/℘'(W) = p'/q = e'`; so `W − e` is constant.
* `exists_lift`: the set of points near which `℘(e + c) = p` is open, and closed in `U`: at a
  limit point `z₁`, either `e(z₁) + c ∉ Λ` and the identity theorem extends the equation over a
  disc, or `e(z₁) + c ∈ Λ` and `℘(e + c) → ∞` (`tendsto_weierstrassP_cobounded`, the double pole)
  while `p → p(z₁)`, which is impossible. The `℘'` identity follows by differentiating.

## Main results

* `TauTrack.Szpiro.CurveLift.tendsto_weierstrassP_cobounded`: `℘(z) → ∞` as `z → l ∈ Λ`.
* `TauTrack.Szpiro.CurveLift.exists_eventually_lift`, `exists_lift`.
* `TauTrack.Szpiro.CurveLift.sub_mem_lattice_of_eq`: equal `(℘, ℘')` values force a difference
  in `Λ` (TauCeti's `weierstrassPoint_eq_weierstrassPoint_iff`).
* `TauTrack.Szpiro.CurveLift.derivWeierstrassP_comp_eq`: if `℘_Λ ∘ e = ℘_{Λ'} ∘ e` on an open
  set where `e' ≠ 0`, then `℘'_Λ ∘ e = ℘'_{Λ'} ∘ e` there.

## References

* K. Weierstrass, *Formeln und Lehrsätze zum Gebrauche der elliptischen Functionen* (ed.
  H. A. Schwarz, 1893).
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., VI.3 (the elliptic logarithm).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped PeriodPair

namespace TauTrack.Szpiro.CurveLift

variable (L : PeriodPair)

/-- **`℘` has a pole at every period**: `℘(z) → ∞` as `z → l ∈ Λ`, `z ≠ l` (order `−2`,
Mathlib's `order_weierstrassP`). -/
theorem tendsto_weierstrassP_cobounded {l : ℂ} (hl : l ∈ L.lattice) :
    Tendsto ℘[L] (𝓝[≠] l) (Bornology.cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg (by rw [L.order_weierstrassP l hl]; decide)

/-- Equal values of `(℘, ℘')` off `Λ` force `z − w ∈ Λ`. -/
theorem sub_mem_lattice_of_eq {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (h₁ : ℘[L] z = ℘[L] w) (h₂ : ℘'[L] z = ℘'[L] w) : z - w ∈ L.lattice := by
  rw [← L.weierstrassPoint_eq_weierstrassPoint_iff, L.weierstrassPoint_of_notMem hz,
    L.weierstrassPoint_of_notMem hw]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨h₁, by rw [h₂]⟩

/-- **The local lift.** If `p, e` are holomorphic near `z₀`, `q` is continuous at `z₀`,
`q² = 4p³ − g₂p − g₃`, `p' = e'q` near `z₀` and `q(z₀) ≠ 0`, then `℘(e + c) = p` near `z₀` for
some constant `c`, with `e + c ∉ Λ`. -/
theorem exists_eventually_lift {p q e : ℂ → ℂ} {z₀ : ℂ}
    (hp : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ p z) (he : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ e z)
    (hq : ContinuousAt q z₀)
    (hcurve : ∀ᶠ z in 𝓝 z₀, q z ^ 2 = 4 * p z ^ 3 - L.g₂ * p z - L.g₃)
    (hder : ∀ᶠ z in 𝓝 z₀, deriv p z = deriv e z * q z) (hq₀ : q z₀ ≠ 0) :
    ∃ c, ∀ᶠ z in 𝓝 z₀, e z + c ∉ L.lattice ∧ ℘[L] (e z + c) = p z := by
  -- a point `w₀ ∉ Λ` with `(℘, ℘')(w₀) = (p, q)(z₀)`
  obtain ⟨w₀, hw₀, hpw₀, hqw₀⟩ : ∃ w₀ ∉ L.lattice, ℘[L] w₀ = p z₀ ∧ ℘'[L] w₀ = q z₀ := by
    obtain ⟨w, hw, hpw⟩ := L.exists_weierstrassP_eq (p z₀)
    have hsq : ℘'[L] w ^ 2 = q z₀ ^ 2 := by
      rw [L.derivWeierstrassP_sq w hw, hpw, hcurve.self_of_nhds]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨w, hw, hpw, h⟩
    · refine ⟨-w, fun h' ↦ hw (by simpa using neg_mem h'), by rw [L.weierstrassP_neg, hpw], ?_⟩
      rw [L.derivWeierstrassP_neg, h, neg_neg]
  have hd₀ : ℘'[L] w₀ ≠ 0 := hqw₀ ▸ hq₀
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hstrict : HasStrictDerivAt ℘[L] (℘'[L] w₀) w₀ := by
    have h := (L.analyticOnNhd_weierstrassP w₀ hw₀).hasStrictDerivAt
    rwa [(L.hasDerivAt_weierstrassP hw₀).deriv] at h
  -- the local inverse `Φ⁻¹` of `℘` at `w₀`
  set Φ := (hstrict.hasStrictFDerivAt_equiv hd₀).toOpenPartialHomeomorph ℘[L] with hΦ
  have hw₀s : w₀ ∈ Φ.source :=
    (hstrict.hasStrictFDerivAt_equiv hd₀).mem_toOpenPartialHomeomorph_source
  have hx₀ : p z₀ ∈ Φ.target := by
    rw [← hpw₀]
    exact (hstrict.hasStrictFDerivAt_equiv hd₀).image_mem_toOpenPartialHomeomorph_target
  have hsymm₀ : Φ.symm (p z₀) = w₀ := by
    rw [← hpw₀]
    exact Φ.left_inv hw₀s
  have hoff : ∀ᶠ w in 𝓝 w₀, w ∉ L.lattice := hopen.mem_nhds hw₀
  have hgood : ∀ᶠ w in 𝓝 (Φ.symm (p z₀)), w ∉ L.lattice ∧ ℘'[L] w ≠ 0 := by
    rw [hsymm₀]
    exact hoff.and ((L.analyticOnNhd_derivWeierstrassP w₀ hw₀).continuousAt.eventually_ne hd₀)
  have hpc : ContinuousAt p z₀ := hp.self_of_nhds.continuousAt
  have hWc : ContinuousAt (fun z ↦ Φ.symm (p z)) z₀ :=
    ContinuousAt.comp (g := Φ.symm) (Φ.continuousAt_symm hx₀) hpc
  have hT : ∀ᶠ z in 𝓝 z₀, p z ∈ Φ.target := hpc.preimage_mem_nhds (Φ.open_target.mem_nhds hx₀)
  have hG : ∀ᶠ z in 𝓝 z₀, Φ.symm (p z) ∉ L.lattice ∧ ℘'[L] (Φ.symm (p z)) ≠ 0 :=
    hWc.eventually hgood
  -- `℘'(W) = q` near `z₀`, by continuity of the sign
  have hcont : ContinuousAt (fun z ↦ ℘'[L] (Φ.symm (p z)) + q z) z₀ :=
    ContinuousAt.add (ContinuousAt.comp_of_eq (g := ℘'[L]) (f := fun z ↦ Φ.symm (p z))
      (L.analyticOnNhd_derivWeierstrassP w₀ hw₀).continuousAt hWc hsymm₀) hq
  have hne : ∀ᶠ z in 𝓝 z₀, ℘'[L] (Φ.symm (p z)) + q z ≠ 0 := by
    apply hcont.eventually_ne
    simp only [hsymm₀, hqw₀, ← two_mul]
    exact mul_ne_zero two_ne_zero hq₀
  have hQ : ∀ᶠ z in 𝓝 z₀, ℘'[L] (Φ.symm (p z)) = q z := by
    filter_upwards [hne, hT, hG, hcurve] with z h1 h2 h3 h4
    have h5 : ℘[L] (Φ.symm (p z)) = p z := Φ.right_inv h2
    have h6 := L.derivWeierstrassP_sq _ h3.1
    rw [h5, ← h4] at h6
    have h7 : (℘'[L] (Φ.symm (p z)) - q z) * (℘'[L] (Φ.symm (p z)) + q z) = 0 := by
      linear_combination h6
    exact sub_eq_zero.mp ((mul_eq_zero.mp h7).resolve_right h1)
  -- `W' = e'` near `z₀`
  have hWd : ∀ᶠ z in 𝓝 z₀, HasDerivAt (fun z ↦ Φ.symm (p z)) (deriv e z) z := by
    filter_upwards [hT, hG, hQ, hp, hder] with z hzT hzG hzQ hzp hzd
    have h1 : HasDerivAt Φ.symm (℘'[L] (Φ.symm (p z)))⁻¹ (p z) :=
      Φ.hasDerivAt_symm hzT hzG.2 (L.hasDerivAt_weierstrassP hzG.1)
    have h2 := h1.comp z hzp.hasDerivAt
    rw [hzQ, hzd] at h2
    have hqz : q z ≠ 0 := hzQ ▸ hzG.2
    exact h2.congr_deriv (by field_simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hWd.and (he.and hG))
  have hconst : ∀ z ∈ Metric.ball z₀ ε, Φ.symm (p z) - e z = Φ.symm (p z₀) - e z₀ := by
    intro z hz
    refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ ε).isPreconnected
      (f := fun z ↦ Φ.symm (p z) - e z) ?_ ?_ hz (Metric.mem_ball_self hε)
    · intro y hy
      exact ((hball y hy).1.differentiableAt.sub (hball y hy).2.1).differentiableWithinAt
    · intro y hy
      exact ((hball y hy).1.sub (hball y hy).2.1.hasDerivAt).deriv.trans (sub_self _)
  refine ⟨Φ.symm (p z₀) - e z₀, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z₀ hε, hT] with z hz hzT
  have hW : e z + (Φ.symm (p z₀) - e z₀) = Φ.symm (p z) := by linear_combination -hconst z hz
  rw [hW]
  exact ⟨(hball z hz).2.2.1, Φ.right_inv hzT⟩

/-- **The elliptic logarithm along a connected open set.** Let `p, e` be holomorphic on a
connected open `U ⊆ ℂ` with `q² = 4p³ − g₂(Λ)p − g₃(Λ)`, `p' = e'q`, `e' ≠ 0` on `U`, and
`q(z₀) ≠ 0`, `q` continuous at `z₀`, for one `z₀ ∈ U`. Then for some constant `c`,
`e + c` avoids `Λ` on `U` and `(℘_Λ, ℘'_Λ)(e + c) = (p, q)`. -/
theorem exists_lift {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {p q e : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p U) (he : DifferentiableOn ℂ e U)
    (hcurve : ∀ z ∈ U, q z ^ 2 = 4 * p z ^ 3 - L.g₂ * p z - L.g₃)
    (hder : ∀ z ∈ U, deriv p z = deriv e z * q z) (he' : ∀ z ∈ U, deriv e z ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hq : ContinuousAt q z₀) (hq₀ : q z₀ ≠ 0) :
    ∃ c, ∀ z ∈ U, e z + c ∉ L.lattice ∧ ℘[L] (e z + c) = p z ∧ ℘'[L] (e z + c) = q z := by
  have hUn : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have hpU : ∀ z ∈ U, DifferentiableAt ℂ p z := fun z hz ↦ hp.differentiableAt (hU.mem_nhds hz)
  have heU : ∀ z ∈ U, DifferentiableAt ℂ e z := fun z hz ↦ he.differentiableAt (hU.mem_nhds hz)
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  obtain ⟨c, hc⟩ := exists_eventually_lift L (eventually_of_mem hUn hpU)
    (eventually_of_mem hUn heU) hq (eventually_of_mem hUn hcurve) (eventually_of_mem hUn hder)
    hq₀
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℂ,
      S = {z | ∀ᶠ w in 𝓝 z, e w + c ∉ L.lattice ∧ ℘[L] (e w + c) = p w} := ⟨_, rfl⟩
  have hS : ∀ z, z ∈ S ↔ ∀ᶠ w in 𝓝 z, e w + c ∉ L.lattice ∧ ℘[L] (e w + c) = p w := by
    intro z
    rw [hSdef]
    rfl
  have hSo : IsOpen S := by
    rw [hSdef]
    exact isOpen_setOfPred_eventually_nhds
  have hUS : U ⊆ S := by
    refine hUc.subset_of_closure_inter_subset hSo ⟨z₀, hz₀, (hS z₀).2 hc⟩ ?_
    rintro z₁ ⟨hz₁S, hz₁U⟩
    have hec : ContinuousAt (fun w ↦ e w + c) z₁ :=
      (heU z₁ hz₁U).continuousAt.add continuousAt_const
    by_cases hmem : e z₁ + c ∈ L.lattice
    · -- a pole of `℘(e + c)` cannot be a limit of points where it equals `p`
      exfalso
      have : (𝓝[S] z₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₁S
      have h1 : ∀ᶠ w in 𝓝[S] z₁, e w + c ∉ L.lattice ∧ ℘[L] (e w + c) = p w :=
        eventually_nhdsWithin_of_forall fun w hw ↦ ((hS w).1 hw).self_of_nhds
      have h2 : Tendsto (fun w ↦ e w + c) (𝓝[S] z₁) (𝓝[≠] (e z₁ + c)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hec.tendsto.mono_left nhdsWithin_le_nhds,
          h1.mono fun w hw h ↦ hw.1 (by rw [Set.mem_singleton_iff.mp h]; exact hmem)⟩
      have h3 := (tendsto_weierstrassP_cobounded L hmem).comp h2
      have h4 : Tendsto p (𝓝[S] z₁) (𝓝 (p z₁)) :=
        (hpU z₁ hz₁U).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h5 : Tendsto p (𝓝[S] z₁) (Bornology.cobounded ℂ) :=
        h3.congr' (h1.mono fun w hw ↦ hw.2)
      exact not_tendsto_atTop_of_tendsto_nhds h4.norm (tendsto_norm_atTop_iff_cobounded.mpr h5)
    · -- off `Λ`, the identity theorem on a disc
      have hV : IsOpen (U ∩ (fun w ↦ e w + c) ⁻¹' (L.lattice : Set ℂ)ᶜ) :=
        (he.continuousOn.add continuousOn_const).isOpen_inter_preimage hU hopen
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV z₁ ⟨hz₁U, hmem⟩
      obtain ⟨z₂, hz₂B, hz₂S⟩ :=
        (mem_closure_iff.mp hz₁S) _ Metric.isOpen_ball (Metric.mem_ball_self hε)
      have han1 : AnalyticOnNhd ℂ (fun w ↦ ℘[L] (e w + c)) (Metric.ball z₁ ε) := by
        intro w hw
        have hwV := hball hw
        have hea : AnalyticAt ℂ (fun w ↦ e w + c) w :=
          ((he.analyticOnNhd hU) w hwV.1).add analyticAt_const
        have hwL : e w + c ∈ (L.lattice : Set ℂ)ᶜ := hwV.2
        exact AnalyticAt.comp (g := ℘[L]) (f := fun w ↦ e w + c)
          (L.analyticOnNhd_weierstrassP (e w + c) hwL) hea
      have han2 : AnalyticOnNhd ℂ p (Metric.ball z₁ ε) :=
        fun w hw ↦ (hp.analyticOnNhd hU) w (hball hw).1
      have hz₂ : (fun w ↦ ℘[L] (e w + c)) =ᶠ[𝓝 z₂] p :=
        ((hS z₂).1 hz₂S).mono fun w hw ↦ hw.2
      have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2
        (convex_ball z₁ ε).isPreconnected hz₂B hz₂
      refine (hS z₁).2 ?_
      filter_upwards [Metric.ball_mem_nhds z₁ hε] with w hw
      exact ⟨(hball hw).2, heq hw⟩
  refine ⟨c, fun z hz ↦ ?_⟩
  have hzS := (hS z).1 (hUS hz)
  obtain ⟨h1, h2⟩ := hzS.self_of_nhds
  refine ⟨h1, h2, ?_⟩
  have hd1 : HasDerivAt (fun w ↦ ℘[L] (e w + c)) (℘'[L] (e z + c) * deriv e z) z :=
    HasDerivAt.comp (h₂ := ℘[L]) (h := fun w ↦ e w + c) z (L.hasDerivAt_weierstrassP h1)
      ((heU z hz).hasDerivAt.add_const c)
  have hd2 : deriv (fun w ↦ ℘[L] (e w + c)) z = deriv p z :=
    Filter.EventuallyEq.deriv_eq (hzS.mono fun w hw ↦ hw.2)
  rw [hd1.deriv, hder z hz] at hd2
  exact mul_right_cancel₀ (he' z hz) (hd2.trans (mul_comm _ _))

/-- If `℘_Λ ∘ e = ℘_{Λ'} ∘ e` on an open set where `e` is holomorphic with `e' ≠ 0` and avoids
both lattices, then `℘'_Λ ∘ e = ℘'_{Λ'} ∘ e` there. -/
theorem derivWeierstrassP_comp_eq {L' : PeriodPair} {U : Set ℂ} (hU : IsOpen U) {e : ℂ → ℂ}
    (he : DifferentiableOn ℂ e U) (he' : ∀ z ∈ U, deriv e z ≠ 0)
    (hL : ∀ z ∈ U, e z ∉ L.lattice) (hL' : ∀ z ∈ U, e z ∉ L'.lattice)
    (h : ∀ z ∈ U, ℘[L] (e z) = ℘[L'] (e z)) {z : ℂ} (hz : z ∈ U) :
    ℘'[L] (e z) = ℘'[L'] (e z) := by
  have hez := (he.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hd1 : HasDerivAt (fun w ↦ ℘[L] (e w)) (℘'[L] (e z) * deriv e z) z :=
    HasDerivAt.comp (h₂ := ℘[L]) (h := e) z (L.hasDerivAt_weierstrassP (hL z hz)) hez
  have hd2 : HasDerivAt (fun w ↦ ℘[L'] (e w)) (℘'[L'] (e z) * deriv e z) z :=
    HasDerivAt.comp (h₂ := ℘[L']) (h := e) z (L'.hasDerivAt_weierstrassP (hL' z hz)) hez
  have hd : deriv (fun w ↦ ℘[L] (e w)) z = deriv (fun w ↦ ℘[L'] (e w)) z :=
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hz) h)
  rw [hd1.deriv, hd2.deriv] at hd
  exact mul_right_cancel₀ (he' z hz) hd

end TauTrack.Szpiro.CurveLift
