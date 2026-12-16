/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.BSDBridge.LSeriesBridge
import TauTrack.BSDLadder.Coeffs389.Proof
import TauTrack.BSDLadder.EichlerShimura37
import TauTrack.BSDLadder.RankClause
import TauTrack.GrossZagier.TunnellCongruentNumber

/-!
# Unconditional `WeakBSD` for all curves in the corpus with a proved rank clause

This module instantiates `FormalConjectures.WeakBSD` (from `BSDBridge/Statements.lean`)
unconditionally — with no hypotheses — for every elliptic curve over `ℚ` beyond `11a1` whose BSD
rank clause is proved in the corpus:

* `weakBSD_27a3`: `27a3` (`TauTrack.S56.E27Q`, `y² + y = x³`, rank `0`);
* `weakBSD_32a2`: `32a2` (`TauTrack.S56.E32Q`, `y² = x³ - x`, rank `0`);
* `weakBSD_288a1`: `288a1` (`congruentCurve 3`, `y² = x³ - 9x`, rank `0`);
* `weakBSD_37a1`: `37a1` (`TauTrack.S51.E37Q`, `y² + y = x³ - x`, rank `1`);
* `weakBSD_389a1`: `389a1` (`TauTrack.S52.E389Q`, `y² + y = x³ + x² - 2x`, rank `2`).

It also bridges Tunnell's congruent-number criterion (`n ≡ 3 (mod 8)`) directly to
`FormalConjectures.WeakBSD`: `tunnell_congruent_number_iff_of_weakBSD`.
-/

noncomputable section

namespace TauTrack.BSDBridge

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti ModularForm
open TauTrack.BSDBridge.FormalConjectures

/-! ### 1. Rank-0 curves: `27a3`, `32a2`, `288a1` -/

/-- **Unconditional `WeakBSD` for `27a3`** (`y² + y = x³`, rank `0`) in the vocabulary of
`google-deepmind/formal-conjectures`. -/
theorem weakBSD_27a3 :
    FormalConjectures.WeakBSD TauTrack.S56.E27Q.toAffine :=
  weakBSD_of_analyticOrderAt_eq_finrank TauTrack.S56.E27Q
    TauTrack.BSDLadder.exists_isContinuationOn_univ_27a3
    TauTrack.BSDLadder.analyticOrderAt_eq_finrank_27a3

/-- **Unconditional `WeakBSD` for `32a2`** (`y² = x³ - x`, rank `0`) in the vocabulary of
`google-deepmind/formal-conjectures`. -/
theorem weakBSD_32a2 :
    FormalConjectures.WeakBSD TauTrack.S56.E32Q.toAffine :=
  weakBSD_of_analyticOrderAt_eq_finrank TauTrack.S56.E32Q
    TauTrack.GrossZagier.TunnellCongruentNumber.exists_isContinuationOn_univ_E32Q
    TauTrack.GrossZagier.TunnellCongruentNumber.analyticOrderAt_eq_finrank_E32Q

/-- **Unconditional `WeakBSD` for `288a1`** (`congruentCurve 3`, `y² = x³ - 9x`, rank `0`) in the
vocabulary of `google-deepmind/formal-conjectures`. -/
theorem weakBSD_288a1 :
    FormalConjectures.WeakBSD
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 3).toAffine :=
  weakBSD_of_analyticOrderAt_eq_finrank
    (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 3)
    (TauTrack.GrossZagier.TunnellCongruentNumber.exists_isContinuationOn_univ_congruentCurve
      Nat.prime_three.squarefree (by decide))
    TauTrack.GrossZagier.TunnellCongruentNumber.analyticOrderAt_eq_finrank_congruentCurve_three

/-! ### 2. Rank-1 curve: `37a1` -/

/-- **Unconditional `WeakBSD` for `37a1`** (`y² + y = x³ - x`, rank `1`) in the vocabulary of
`google-deepmind/formal-conjectures`. -/
theorem weakBSD_37a1 :
    FormalConjectures.WeakBSD TauTrack.S51.E37Q.toAffine :=
  weakBSD_of_analyticOrderAt_eq_finrank TauTrack.S51.E37Q
    TauTrack.BSDLadder.EichlerShimura37.exists_isContinuationOn_univ_E37Q
    TauTrack.BSDLadder.EichlerShimura37.analyticOrderAt_eq_finrank_E37Q

/-! ### 3. Rank-2 curve: `389a1` -/

/-- Entire analytic continuation of `L(389a1, s)` from unconditional modularity
(`TauTrack.BSDLadder.X0ThreeEightyNine.coeff_eq_LFunction_389a1`). -/
theorem exists_isContinuationOn_univ_E389Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ TauTrack.S52.E389Q.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff
    TauTrack.BSDLadder.Newform389.newform389.toCuspForm
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at h
  have ha : (fun n ↦ (qExpansion 1 TauTrack.BSDLadder.Newform389.newform389.toCuspForm).coeff n) =
      ((↑) ∘ TauTrack.S52.E389Q.LFunction : ℕ → ℂ) := by
    funext n
    exact TauTrack.BSDLadder.X0ThreeEightyNine.coeff_eq_LFunction_389a1 n
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **Unconditional `WeakBSD` for `389a1`** (`y² + y = x³ + x² - 2x`, rank `2`) in the vocabulary
of `google-deepmind/formal-conjectures`. -/
theorem weakBSD_389a1 :
    FormalConjectures.WeakBSD TauTrack.S52.E389Q.toAffine := by
  refine weakBSD_of_analyticOrderAt_eq_finrank TauTrack.S52.E389Q
    exists_isContinuationOn_univ_E389Q fun F U hF h₁ ↦ ?_
  have hne : analyticOrderAt F 1 ≠ ⊤ :=
    hF.analyticOrderAt_ne_top
      ⟨1, one_ne_zero, by simp [TauTrack.S52.E389Q.isMultiplicative_LFunction.map_one]⟩ h₁
  rw [← ENat.natCast_toNat hne]
  exact congrArg Nat.cast
    (TauTrack.BSDLadder.X0ThreeEightyNine.analyticOrderNatAt_eq_finrank_389a1 hF h₁)

/-! ### 4. Tunnell's congruent-number criterion from `FormalConjectures.WeakBSD` -/

/-- **Tunnell's criterion (`n ≡ 3 (mod 8)`) from `FormalConjectures.WeakBSD`**: for every
squarefree `n ≡ 3 (mod 8)`, assuming `FormalConjectures.WeakBSD (congruentCurve n).toAffine`, `n`
is a congruent number iff `(tunnellSeries 1).coeff n = 0`. -/
theorem tunnell_congruent_number_iff_of_weakBSD {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hWeak : FormalConjectures.WeakBSD
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve n).toAffine) :
    TauTrack.GrossZagier.TunnellCongruentNumber.IsCongruentNumber n ↔
      (TauTrack.Siegel.Tunnell.tunnellSeries 1).coeff n = 0 := by
  obtain ⟨F, hF⟩ :=
    TauTrack.GrossZagier.TunnellCongruentNumber.exists_isContinuationOn_univ_congruentCurve
      hn_sq hn8
  obtain ⟨L, hL, hordL⟩ := hWeak
  have hAn : AnalyticAt ℂ F 1 := hF.analyticOnNhd 1 (Set.mem_univ 1)
  have hordF_mero : meromorphicOrderAt F 1 =
      (Module.finrank ℤ
        (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve n).toAffine.Point : ℤ) :=
    (meromorphicOrderAt_congr
      ((hasMeromorphicContinuation_of_isContinuationOn_univ hF).unique hL 1)).trans hordL
  have hrank0_iff :
      Module.finrank ℤ
        (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve n).toAffine.Point = 0 ↔
      F 1 ≠ 0 := by
    rw [← hAn.analyticOrderAt_eq_zero, hAn.meromorphicOrderAt_eq] at *
    cases h : analyticOrderAt F 1 with
    | top =>
      rw [h] at hordF_mero
      exact absurd hordF_mero WithTop.top_ne_coe
    | coe m =>
      rw [h] at hordF_mero
      change ((m : ℤ) : WithTop ℤ) =
        ((Module.finrank ℤ
          (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve n).toAffine.Point : ℤ) :
            WithTop ℤ) at hordF_mero
      have hm : m = Module.finrank ℤ
          (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve n).toAffine.Point :=
        Int.natCast_inj.mp (WithTop.coe_inj.mp hordF_mero)
      simp [hm]
  rw [TauTrack.GrossZagier.TunnellCongruentNumber.isCongruentNumber_iff_finrank_ne_zero (by omega),
    ne_eq, hrank0_iff, not_not,
    TauTrack.GrossZagier.TunnellCongruentNumber.L_congruentCurve_one_eq_zero_iff
      hn_sq hn8 hF (Set.mem_univ 1)]

end TauTrack.BSDBridge
