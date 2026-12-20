/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDBridge.InvariantsBridge
public import TauTrack.BSDBridge.LSeriesBridge
public import TauTrack.BSDBridge.ShaBridge
public import TauTrack.Index11.ShaTrivial

/-!
# General BSD bridge and unconditional weak & strong BSD for `11a1`

This module combines the analytic bridge (`BSDBridge/LSeriesBridge.lean`), the arithmetic invariants
bridge (`BSDBridge/InvariantsBridge.lean`), and the canonical Tate–Shafarevich isomorphism
(`BSDBridge/ShaBridge.lean`) into a complete equivalence over `ℚ` between Tau Ceti's
`WeierstrassCurve.BirchSwinnertonDyer` and the `WeakBSD`/`StrongBSD` statements of
`google-deepmind/formal-conjectures` (`BSDBridge/Statements.lean`), and instantiates both
unconditionally for `11a1` (`curve11a2.baseChange ℚ`).

## Main results

* `TauTrack.BSDBridge.bsdQuotient_eq`: for every elliptic curve `E / ℚ` with finite `E.sha`,
  `FormalConjectures.bsdQuotient E.toAffine = E.bsdQuotient`.
* `TauTrack.BSDBridge.weakBSD_iff_analyticOrderAt_eq_finrank`: given an entire continuation of
  `L(E, s)`, `FormalConjectures.WeakBSD E.toAffine` is equivalent to Tau Ceti's rank clause.
* `TauTrack.BSDBridge.strongBSD_of_birchSwinnertonDyer` and
  `TauTrack.BSDBridge.strongBSD_iff_birchSwinnertonDyer_and_finite_sha`: given an entire
  continuation of `L(E, s)`, `FormalConjectures.StrongBSD E.toAffine` is equivalent to
  `E.BirchSwinnertonDyer ∧ Finite E.sha`.
* `TauTrack.BSDBridge.weakBSD_curve11a1`: **unconditional `WeakBSD` for `11a1`** in the vocabulary
  of `google-deepmind/formal-conjectures`.
* `TauTrack.BSDBridge.strongBSD_curve11a1`: **unconditional `StrongBSD` for `11a1`** in the
  vocabulary of `google-deepmind/formal-conjectures`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.BSDBridge

open Filter Topology WeierstrassCurve TauCeti TauCeti.WorkedExamples
open TauTrack.BSDBridge.FormalConjectures

/-! ### 1. General BSD quotient and `StrongBSD` / `WeakBSD` bridges over `ℚ` -/

/-- **BSD quotient bridge over `ℚ`**: for every elliptic curve `E / ℚ` with finite `E.sha`, the
`bsdQuotient` of `formal-conjectures` equals Tau Ceti's `E.bsdQuotient`. -/
theorem bsdQuotient_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] [Finite E.sha] :
    FormalConjectures.bsdQuotient E.toAffine = E.bsdQuotient := by
  rw [FormalConjectures.bsdQuotient, WeierstrassCurve.bsdQuotient_def,
    period_eq_minimalRealPeriod E, regulator_eq E, natCard_tateShafarevich_eq_natCard_sha E,
    tamagawaProduct_eq E, sqrt_abs_discr_rat, one_mul]

/-- **General strong BSD bridge (Tau Ceti → `formal-conjectures`)**: for any elliptic curve
`E / ℚ`, Tau Ceti's `E.BirchSwinnertonDyer`, finiteness of `E.sha`, and an entire continuation of
`L(E, s)` imply `FormalConjectures.StrongBSD E.toAffine`. -/
theorem strongBSD_of_birchSwinnertonDyer (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hBSD : E.BirchSwinnertonDyer) [Finite E.sha]
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) :
    FormalConjectures.StrongBSD E.toAffine := by
  obtain ⟨F, hF⟩ := hcont
  have hAn : AnalyticAt ℂ F 1 := hF.analyticOnNhd 1 (Set.mem_univ 1)
  have hord : analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point :=
    hBSD.analyticOrderAt_eq_finrank hF (Set.mem_univ 1)
  have hfin : analyticOrderAt F 1 ≠ ⊤ := by
    rw [hord]
    exact ENat.natCast_ne_top _
  refine ⟨F, hasMeromorphicContinuation_of_isContinuationOn_univ hF,
    meromorphicOrderAt_eq_natCast_of_analyticAt hAn hord,
    (finite_tateShafarevich_iff_finite_sha E).mpr ‹Finite E.sha›, ?_⟩
  rw [meromorphicTrailingCoeffAt_eq_iteratedDeriv_div_factorial hAn hfin,
    hBSD.leadingCoeff_eq_bsdQuotient hF (Set.mem_univ 1), bsdQuotient_eq E]

/-- Recover `analyticOrderAt F z = n` from `meromorphicOrderAt F z = n` for a function analytic at
`z`. -/
theorem analyticOrderAt_eq_natCast_of_meromorphicOrderAt_eq {F : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F z) (hord : meromorphicOrderAt F z = (n : ℤ)) :
    analyticOrderAt F z = (n : ℕ∞) := by
  rw [hF.meromorphicOrderAt_eq] at hord
  cases h : analyticOrderAt F z with
  | top =>
    rw [h] at hord
    exact absurd hord WithTop.top_ne_coe
  | coe m =>
    rw [h] at hord
    change ((m : ℤ) : WithTop ℤ) = ((n : ℤ) : WithTop ℤ) at hord
    have hmn : m = n := Int.natCast_inj.mp (WithTop.coe_inj.mp hord)
    exact congrArg Nat.cast hmn

/-- **Weak BSD converse over `ℚ`**: given an entire continuation of `L(E, s)`,
`FormalConjectures.WeakBSD E.toAffine` implies Tau Ceti's rank clause for every continuation `F` of
`L(E, s)` to an open connected domain `U` containing `1`. -/
theorem analyticOrderAt_eq_finrank_of_weakBSD (E : WeierstrassCurve ℚ)
    (hcont : ∃ F₀, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F₀ Set.univ)
    (hWeak : FormalConjectures.WeakBSD E.toAffine) :
    ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨F₀, hF₀⟩ := hcont
  obtain ⟨L, hL, hordL⟩ := hWeak
  have hF₀_mero : FormalConjectures.HasMeromorphicContinuation E F₀ :=
    hasMeromorphicContinuation_of_isContinuationOn_univ hF₀
  have hordF₀_mero : meromorphicOrderAt F₀ 1 = (Module.finrank ℤ E.toAffine.Point : ℤ) :=
    (meromorphicOrderAt_congr (hF₀_mero.unique hL 1)).trans hordL
  have hordF₀ : analyticOrderAt F₀ 1 = Module.finrank ℤ E.toAffine.Point :=
    analyticOrderAt_eq_natCast_of_meromorphicOrderAt_eq
      (hF₀.analyticOnNhd 1 (Set.mem_univ 1)) hordF₀_mero
  intro F U hF h₁
  have hEq : F =ᶠ[𝓝 1] F₀ :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁)
      (hF.eqOn_of_subset hF₀ (Set.subset_univ U))
  exact (analyticOrderAt_congr hEq).trans hordF₀

/-- **Exact weak BSD equivalence over `ℚ`**: for any elliptic curve `E / ℚ` admitting an entire
continuation of `L(E, s)`, `FormalConjectures.WeakBSD E.toAffine` is equivalent to Tau Ceti's rank
clause. -/
theorem weakBSD_iff_analyticOrderAt_eq_finrank (E : WeierstrassCurve ℚ)
    (hcont : ∃ F₀, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F₀ Set.univ) :
    FormalConjectures.WeakBSD E.toAffine ↔
      ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
        LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
          analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point :=
  ⟨analyticOrderAt_eq_finrank_of_weakBSD E hcont, weakBSD_of_analyticOrderAt_eq_finrank E hcont⟩

/-- **Strong BSD converse over `ℚ`**: given an entire continuation of `L(E, s)`,
`FormalConjectures.StrongBSD E.toAffine` implies both Tau Ceti's `E.BirchSwinnertonDyer` and
`Finite E.sha`. -/
theorem birchSwinnertonDyer_and_finite_sha_of_strongBSD (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hcont : ∃ F₀, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F₀ Set.univ)
    (hStrong : FormalConjectures.StrongBSD E.toAffine) :
    E.BirchSwinnertonDyer ∧ Finite E.sha := by
  obtain ⟨F₀, hF₀⟩ := hcont
  obtain ⟨L, hL, hordL, hfinL, htrailL⟩ := hStrong
  have hfin_sha : Finite E.sha := (finite_tateShafarevich_iff_finite_sha E).mp hfinL
  have hF₀_mero : FormalConjectures.HasMeromorphicContinuation E F₀ :=
    hasMeromorphicContinuation_of_isContinuationOn_univ hF₀
  have hEq_L : F₀ =ᶠ[𝓝[≠] 1] L := hF₀_mero.unique hL 1
  have hrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point :=
    analyticOrderAt_eq_finrank_of_weakBSD E ⟨F₀, hF₀⟩ ⟨L, hL, hordL⟩
  refine ⟨⟨hrank, ?_⟩, hfin_sha⟩
  intro _ F U hF h₁
  have hEq_F : F =ᶠ[𝓝 1] F₀ :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁)
      (hF.eqOn_of_subset hF₀ (Set.subset_univ U))
  have hAn : AnalyticAt ℂ F 1 := hF.analyticOnNhd 1 h₁
  have hfin_ord : analyticOrderAt F 1 ≠ ⊤ := by
    rw [hrank hF h₁]
    exact ENat.natCast_ne_top _
  have htrail_eq : meromorphicTrailingCoeffAt F 1 = meromorphicTrailingCoeffAt L 1 :=
    meromorphicTrailingCoeffAt_congr_nhdsNE ((hEq_F.filter_mono nhdsWithin_le_nhds).trans hEq_L)
  rw [← meromorphicTrailingCoeffAt_eq_iteratedDeriv_div_factorial hAn hfin_ord, htrail_eq,
    htrailL, bsdQuotient_eq E]

/-- **Exact strong BSD equivalence over `ℚ`**: for any elliptic curve `E / ℚ` admitting an entire
continuation of `L(E, s)`, `FormalConjectures.StrongBSD E.toAffine` is equivalent to
`E.BirchSwinnertonDyer ∧ Finite E.sha`. -/
theorem strongBSD_iff_birchSwinnertonDyer_and_finite_sha (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hcont : ∃ F₀, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F₀ Set.univ) :
    FormalConjectures.StrongBSD E.toAffine ↔ E.BirchSwinnertonDyer ∧ Finite E.sha :=
  ⟨birchSwinnertonDyer_and_finite_sha_of_strongBSD E hcont, fun ⟨hBSD, hfin⟩ ↦
    @strongBSD_of_birchSwinnertonDyer E _ hBSD hfin hcont⟩

/-! ### 2. Unconditional weak & strong BSD for `11a1` (`curve11a2.baseChange ℚ`) -/

/-- The L-series of `11a1` has an entire analytic continuation in the sense of
`formal-conjectures`. -/
theorem hasAnalyticContinuation_curve11a1 :
    ∃ L, FormalConjectures.HasAnalyticContinuation (curve11a2.baseChange ℚ) L := by
  obtain ⟨F, hF⟩ := TauTrack.BSDLadder.Level11BSDConsolidation.exists_isContinuationOn_univ_curve11a2
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF⟩

/-- **`tateShafarevich (11a1/ℚ) = ⊥`**, unconditionally, in the vocabulary of
`formal-conjectures`. -/
theorem tateShafarevich_curve11a1_eq_bot :
    FormalConjectures.tateShafarevich (curve11a2.baseChange ℚ).toAffine = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have h0 : tateShafarevichEquivSha (curve11a2.baseChange ℚ) ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    set y := (tateShafarevichEquivSha (curve11a2.baseChange ℚ) ⟨x, hx⟩).val
    have hmem : y ∈ (curve11a2.baseChange ℚ).sha :=
      (tateShafarevichEquivSha (curve11a2.baseChange ℚ) ⟨x, hx⟩).property
    rw [TauTrack.Index11.sha_curve11a2_eq_bot, AddSubgroup.mem_bot] at hmem
    exact hmem
  exact congrArg Subtype.val
    ((tateShafarevichEquivSha (curve11a2.baseChange ℚ)).map_eq_zero_iff.mp h0)

/-- **`tateShafarevich (11a1/ℚ)` is finite**, unconditionally. -/
theorem finite_tateShafarevich_curve11a1 :
    Finite (FormalConjectures.tateShafarevich (curve11a2.baseChange ℚ).toAffine) :=
  (finite_tateShafarevich_iff_finite_sha (curve11a2.baseChange ℚ)).mpr
    TauTrack.Index11.finite_sha_curve11a2

/-- **`Nat.card (tateShafarevich (11a1/ℚ)) = 1`**, unconditionally. -/
theorem natCard_tateShafarevich_curve11a1 :
    Nat.card (FormalConjectures.tateShafarevich (curve11a2.baseChange ℚ).toAffine) = 1 := by
  rw [natCard_tateShafarevich_eq_natCard_sha, TauTrack.Index11.natCard_sha_curve11a2]

/-- The BSD quotient of `11a1` in the vocabulary of `formal-conjectures` is `Ω(11a1) / 5`. -/
theorem bsdQuotient_curve11a1_eq_period_div_five :
    FormalConjectures.bsdQuotient (curve11a2.baseChange ℚ).toAffine =
      FormalConjectures.period (curve11a2.baseChange ℚ) / 5 := by
  rw [bsdQuotient_eq, TauTrack.Index11.bsdQuotient_curve11a2_eq_period_div_five,
    period_eq_minimalRealPeriod]

/-- **Unconditional weak Birch–Swinnerton-Dyer conjecture for `11a1`**
(`curve11a2.baseChange ℚ`, `y² + y = x³ - x² - 10x - 20`) in the vocabulary of
`google-deepmind/formal-conjectures`. -/
theorem weakBSD_curve11a1 :
    FormalConjectures.WeakBSD (curve11a2.baseChange ℚ).toAffine :=
  weakBSD_of_birchSwinnertonDyer (curve11a2.baseChange ℚ)
    TauTrack.Index11.birchSwinnertonDyer_curve11a2
    TauTrack.BSDLadder.Level11BSDConsolidation.exists_isContinuationOn_univ_curve11a2

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `11a1`**
(`curve11a2.baseChange ℚ`, `y² + y = x³ - x² - 10x - 20`) in the vocabulary of
`google-deepmind/formal-conjectures`, with no hypotheses. -/
theorem strongBSD_curve11a1 :
    FormalConjectures.StrongBSD (curve11a2.baseChange ℚ).toAffine :=
  strongBSD_of_birchSwinnertonDyer (curve11a2.baseChange ℚ)
    TauTrack.Index11.birchSwinnertonDyer_curve11a2
    TauTrack.BSDLadder.Level11BSDConsolidation.exists_isContinuationOn_univ_curve11a2

end TauTrack.BSDBridge
