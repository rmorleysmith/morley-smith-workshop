/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDBridge.LSeriesBridge
public import TauTrack.BSDLadder.Analytic43
public import TauTrack.BSDLadder.Curve17a1
public import TauTrack.BSDLadder.Curve19a1
public import TauTrack.BSDLadder.EichlerShimura37b
public import TauTrack.BSDLadder.Modularity53
public import TauTrack.BSDLadder.Modularity61
public import TauTrack.BSDLadder.Rank37bValue
public import TauTrack.GrossZagier.TunnellCongruentNumber

/-!
# Analytic continuation and central order in `formal-conjectures` vocabulary for further curves

This module transfers the unconditional entire continuations and central-order / parity theorems
proved in the corpus for curves whose exact algebraic Mordell–Weil rank is not yet formalized into
the vocabulary of `google-deepmind/formal-conjectures` (`BSDBridge/Statements.lean`):

* **Analytic rank `0` (`L(E, 1) > 0`)**:
  - `17a1` (`E17Q`): `hasAnalyticContinuation_17a1`, `weakBSD_17a1_iff_finrank_eq_zero`;
  - `19a1` (`E19Q`): `hasAnalyticContinuation_19a1`, `weakBSD_19a1_iff_finrank_eq_zero`;
  - `37b1` (`E37bQ`): `hasAnalyticContinuation_37b1`, `weakBSD_37b1_iff_finrank_eq_zero`;
  - `congruentCurve 11` & `congruentCurve 19`: `hasAnalyticContinuation_congruentCurve_eleven`,
    `hasAnalyticContinuation_congruentCurve_nineteen`, and their `WeakBSD ↔ rank = 0` reductions.
* **Odd analytic order (`L(E, 1) = 0`, `Odd (ord_{s=1} L)`)**:
  - `43a1` (`E43Q`): `hasAnalyticContinuation_43a1`;
  - `53a1` (`E53Q`): `hasAnalyticContinuation_53a1`;
  - `61a1` (`E61Q`): `hasAnalyticContinuation_61a1`.
* **Congruent-number family (`n` squarefree, `n ≡ 3 (mod 8)`)**:
  - `hasAnalyticContinuation_congruentCurve`: entire continuation for every squarefree
    `n ≡ 3 (mod 8)`;
  - `hasAnalyticContinuation_congruentCurve_219`: entire continuation with `L(E₂₁₉, 1) = 0` and
    `1 ≤ meromorphicOrderAt L 1`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.BSDBridge

open WeierstrassCurve TauCeti
open TauTrack.BSDBridge.FormalConjectures

/-- If `L` is a meromorphic continuation of `E` with `meromorphicOrderAt L 1 = r`, then
`FormalConjectures.WeakBSD E.toAffine` holds iff `Module.finrank ℤ E.toAffine.Point = r`. -/
theorem weakBSD_iff_finrank_eq_of_meromorphicOrderAt {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} {r : ℕ}
    (hL : HasMeromorphicContinuation E L) (hord : meromorphicOrderAt L 1 = (r : ℤ)) :
    WeakBSD E.toAffine ↔ Module.finrank ℤ E.toAffine.Point = r := by
  constructor
  · rintro ⟨F, hF, hordF⟩
    have heq : ((r : ℤ) : WithTop ℤ) = ((Module.finrank ℤ E.toAffine.Point : ℤ) : WithTop ℤ) :=
      hord.symm.trans ((meromorphicOrderAt_congr (hL.unique hF 1)).trans hordF)
    exact (Int.natCast_inj.mp (WithTop.coe_inj.mp heq)).symm
  · intro hr
    exact ⟨L, hL, by rw [hord, hr]; rfl⟩

private theorem meromorphicOrderAt_eq_natCast_of_continuation {E : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) :
    meromorphicOrderAt F 1 = (analyticOrderNatAt F 1 : ℤ) := by
  have hne : analyticOrderAt F 1 ≠ ⊤ :=
    hF.analyticOrderAt_ne_top
      ⟨1, one_ne_zero, by simp [E.isMultiplicative_LFunction.map_one]⟩ (Set.mem_univ 1)
  exact meromorphicOrderAt_eq_natCast_of_analyticAt
    (hF.analyticOnNhd 1 (Set.mem_univ 1)) (ENat.natCast_toNat hne).symm

/-! ### 1. Analytic rank 0: `17a1`, `19a1`, `37b1` -/

/-- **Unconditional entire continuation and analytic rank `0` for `17a1`** in the vocabulary of
`formal-conjectures`. -/
theorem hasAnalyticContinuation_17a1 :
    ∃ L, HasAnalyticContinuation TauTrack.BSDLadder.Level17.E17Q L ∧
      meromorphicOrderAt L 1 = 0 ∧ ∃ r : ℝ, 0 < r ∧ L 1 = r := by
  obtain ⟨F, hF⟩ := TauTrack.BSDLadder.Level17.exists_isContinuationOn_univ_E17Q
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF,
    meromorphicOrderAt_eq_natCast_of_analyticAt (hF.analyticOnNhd 1 (Set.mem_univ 1))
      (TauTrack.BSDLadder.Level17.analyticOrderAt_E17Q hF (Set.mem_univ 1)),
    TauTrack.BSDLadder.Level17.continuation_E17Q_one_pos hF (Set.mem_univ 1)⟩

/-- `WeakBSD` for `17a1` is equivalent to `Module.finrank ℤ E17Q.toAffine.Point = 0`. -/
theorem weakBSD_17a1_iff_finrank_eq_zero :
    WeakBSD TauTrack.BSDLadder.Level17.E17Q.toAffine ↔
      Module.finrank ℤ TauTrack.BSDLadder.Level17.E17Q.toAffine.Point = 0 := by
  obtain ⟨L, hL, hord, -⟩ := hasAnalyticContinuation_17a1
  exact weakBSD_iff_finrank_eq_of_meromorphicOrderAt hL.hasMeromorphicContinuation hord

/-- **Unconditional entire continuation and analytic rank `0` for `19a1`** in the vocabulary of
`formal-conjectures`. -/
theorem hasAnalyticContinuation_19a1 :
    ∃ L, HasAnalyticContinuation TauTrack.BSDLadder.Level19.E19Q L ∧
      meromorphicOrderAt L 1 = 0 ∧ ∃ r : ℝ, 0 < r ∧ L 1 = r := by
  obtain ⟨F, hF⟩ := TauTrack.BSDLadder.Level19.exists_isContinuationOn_univ_E19Q
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF,
    meromorphicOrderAt_eq_natCast_of_analyticAt (hF.analyticOnNhd 1 (Set.mem_univ 1))
      (TauTrack.BSDLadder.Level19.analyticOrderAt_E19Q hF (Set.mem_univ 1)),
    TauTrack.BSDLadder.Level19.continuation_E19Q_one_pos hF (Set.mem_univ 1)⟩

/-- `WeakBSD` for `19a1` is equivalent to `Module.finrank ℤ E19Q.toAffine.Point = 0`. -/
theorem weakBSD_19a1_iff_finrank_eq_zero :
    WeakBSD TauTrack.BSDLadder.Level19.E19Q.toAffine ↔
      Module.finrank ℤ TauTrack.BSDLadder.Level19.E19Q.toAffine.Point = 0 := by
  obtain ⟨L, hL, hord, -⟩ := hasAnalyticContinuation_19a1
  exact weakBSD_iff_finrank_eq_of_meromorphicOrderAt hL.hasMeromorphicContinuation hord

/-- **Unconditional entire continuation and analytic rank `0` for `37b1`** in the vocabulary of
`formal-conjectures`. -/
theorem hasAnalyticContinuation_37b1 :
    ∃ L, HasAnalyticContinuation TauTrack.BSDLadder.EichlerShimura37b.E37bQ L ∧
      meromorphicOrderAt L 1 = 0 ∧ ∃ r : ℝ, 0 < r ∧ L 1 = r := by
  obtain ⟨F, hF⟩ := TauTrack.BSDLadder.EichlerShimura37b.exists_isContinuationOn_univ_E37bQ
  have hval : F 1 = ModularForm.L two_pos TauTrack.S52.cusp37b 1 :=
    TauTrack.BSDLadder.EichlerShimura37b.eq_L_cusp37b_one hF (Set.mem_univ 1)
  have hre : F 1 =
      (((ModularForm.L two_pos TauTrack.S52.cusp37b 1).re : ℝ) : ℂ) := by
    rw [hval]
    exact TauTrack.BSDLadder.Rank37b.L_cusp37b_one_eq_re
  have hpos : 0 < (ModularForm.L two_pos TauTrack.S52.cusp37b 1).re :=
    TauTrack.BSDLadder.Rank37b.L_cusp37b_one_re_pos
  have hne : F 1 ≠ 0 := by
    rw [hre]
    exact_mod_cast hpos.ne'
  have hord : analyticOrderAt F 1 = 0 :=
    ((hF.analyticOnNhd 1 (Set.mem_univ 1)).analyticOrderAt_eq_zero).mpr hne
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF,
    meromorphicOrderAt_eq_natCast_of_analyticAt (hF.analyticOnNhd 1 (Set.mem_univ 1)) hord,
    _, hpos, hre⟩

/-- `WeakBSD` for `37b1` is equivalent to `Module.finrank ℤ E37bQ.toAffine.Point = 0`. -/
theorem weakBSD_37b1_iff_finrank_eq_zero :
    WeakBSD TauTrack.BSDLadder.EichlerShimura37b.E37bQ.toAffine ↔
      Module.finrank ℤ TauTrack.BSDLadder.EichlerShimura37b.E37bQ.toAffine.Point = 0 := by
  obtain ⟨L, hL, hord, -⟩ := hasAnalyticContinuation_37b1
  exact weakBSD_iff_finrank_eq_of_meromorphicOrderAt hL.hasMeromorphicContinuation hord

/-! ### 2. Odd analytic order: `43a1`, `53a1`, `61a1` -/

/-- **Unconditional entire continuation and odd central vanishing order for `43a1`** in the
vocabulary of `formal-conjectures`. -/
theorem hasAnalyticContinuation_43a1 :
    ∃ L, HasAnalyticContinuation TauTrack.BSDLadder.Curve43.E43Q L ∧
      L 1 = 0 ∧ ∃ k : ℕ, Odd k ∧ meromorphicOrderAt L 1 = (k : ℤ) := by
  obtain ⟨F, hF, hF1, hodd⟩ := TauTrack.BSDLadder.Analytic43.exists_continuation_E43Q_one_eq_zero
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF, hF1,
    analyticOrderNatAt F 1, hodd, meromorphicOrderAt_eq_natCast_of_continuation hF⟩

/-- **Unconditional entire continuation and odd central vanishing order for `53a1`** in the
vocabulary of `formal-conjectures`. -/
theorem hasAnalyticContinuation_53a1 :
    ∃ L, HasAnalyticContinuation TauTrack.BSDLadder.Level53.E53Q L ∧
      L 1 = 0 ∧ ∃ k : ℕ, Odd k ∧ meromorphicOrderAt L 1 = (k : ℤ) := by
  obtain ⟨F, hF, hF1, hodd⟩ := TauTrack.BSDLadder.Level53.exists_continuation_E53Q_one_eq_zero
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF, hF1,
    analyticOrderNatAt F 1, hodd, meromorphicOrderAt_eq_natCast_of_continuation hF⟩

/-- **Unconditional entire continuation and odd central vanishing order for `61a1`** in the
vocabulary of `formal-conjectures`. -/
theorem hasAnalyticContinuation_61a1 :
    ∃ L, HasAnalyticContinuation TauTrack.BSDLadder.Level61.E61Q L ∧
      L 1 = 0 ∧ ∃ k : ℕ, Odd k ∧ meromorphicOrderAt L 1 = (k : ℤ) := by
  obtain ⟨F, hF, hF1, hodd⟩ := TauTrack.BSDLadder.Level61.exists_continuation_E61Q_one_eq_zero
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF, hF1,
    analyticOrderNatAt F 1, hodd, meromorphicOrderAt_eq_natCast_of_continuation hF⟩

/-! ### 3. Congruent-number family (`n` squarefree, `n ≡ 3 (mod 8)`) -/

/-- **Unconditional entire continuation for every `congruentCurve n`** with squarefree
`n ≡ 3 (mod 8)`. -/
theorem hasAnalyticContinuation_congruentCurve {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3) :
    ∃ L, HasAnalyticContinuation
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve n) L := by
  obtain ⟨F, hF⟩ :=
    TauTrack.GrossZagier.TunnellCongruentNumber.exists_isContinuationOn_univ_congruentCurve
      hn_sq hn8
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF⟩

/-- **Unconditional analytic rank `0` for `congruentCurve 11`** (`y² = x³ - 121x`). -/
theorem hasAnalyticContinuation_congruentCurve_eleven :
    ∃ L, HasAnalyticContinuation
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 11) L ∧
      meromorphicOrderAt L 1 = 0 := by
  have hsq11 : Squarefree (11 : ℕ) := (by decide : Nat.Prime 11).squarefree
  obtain ⟨F, hF⟩ :=
    TauTrack.GrossZagier.TunnellCongruentNumber.exists_isContinuationOn_univ_congruentCurve
      hsq11 (by decide)
  have hne : F 1 ≠ 0 :=
    TauTrack.GrossZagier.TunnellCongruentNumber.L_congruentCurve_eleven_one_ne_zero
      hF (Set.mem_univ 1)
  have hord : analyticOrderAt F 1 = 0 :=
    ((hF.analyticOnNhd 1 (Set.mem_univ 1)).analyticOrderAt_eq_zero).mpr hne
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF,
    meromorphicOrderAt_eq_natCast_of_analyticAt (hF.analyticOnNhd 1 (Set.mem_univ 1)) hord⟩

/-- `WeakBSD` for `congruentCurve 11` is equivalent to `rank = 0`. -/
theorem weakBSD_congruentCurve_eleven_iff_finrank_eq_zero :
    WeakBSD (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 11).toAffine ↔
      Module.finrank ℤ
        (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 11).toAffine.Point = 0 := by
  obtain ⟨L, hL, hord⟩ := hasAnalyticContinuation_congruentCurve_eleven
  exact weakBSD_iff_finrank_eq_of_meromorphicOrderAt hL.hasMeromorphicContinuation hord

/-- **Unconditional analytic rank `0` for `congruentCurve 19`** (`y² = x³ - 361x`). -/
theorem hasAnalyticContinuation_congruentCurve_nineteen :
    ∃ L, HasAnalyticContinuation
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 19) L ∧
      meromorphicOrderAt L 1 = 0 := by
  have hsq19 : Squarefree (19 : ℕ) := (by decide : Nat.Prime 19).squarefree
  obtain ⟨F, hF⟩ :=
    TauTrack.GrossZagier.TunnellCongruentNumber.exists_isContinuationOn_univ_congruentCurve
      hsq19 (by decide)
  have hne : F 1 ≠ 0 :=
    TauTrack.GrossZagier.TunnellCongruentNumber.L_congruentCurve_nineteen_one_ne_zero
      hF (Set.mem_univ 1)
  have hord : analyticOrderAt F 1 = 0 :=
    ((hF.analyticOnNhd 1 (Set.mem_univ 1)).analyticOrderAt_eq_zero).mpr hne
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF,
    meromorphicOrderAt_eq_natCast_of_analyticAt (hF.analyticOnNhd 1 (Set.mem_univ 1)) hord⟩

/-- `WeakBSD` for `congruentCurve 19` is equivalent to `rank = 0`. -/
theorem weakBSD_congruentCurve_nineteen_iff_finrank_eq_zero :
    WeakBSD (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 19).toAffine ↔
      Module.finrank ℤ
        (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 19).toAffine.Point = 0 := by
  obtain ⟨L, hL, hord⟩ := hasAnalyticContinuation_congruentCurve_nineteen
  exact weakBSD_iff_finrank_eq_of_meromorphicOrderAt hL.hasMeromorphicContinuation hord

/-- **Unconditional central vanishing for `congruentCurve 219`**: `L(E₂₁₉, s)` has an entire
continuation vanishing at `s = 1` to finite order `≥ 1` (while `rank E₂₁₉(ℚ) ≥ 1`). -/
theorem hasAnalyticContinuation_congruentCurve_219 :
    ∃ L, HasAnalyticContinuation
      (TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 219) L ∧
      L 1 = 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ meromorphicOrderAt L 1 = (k : ℤ) := by
  have hsq219 : Squarefree (219 : ℕ) := by
    rw [show (219 : ℕ) = 3 * 73 by norm_num, Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 73).squarefree⟩
  obtain ⟨F, hF⟩ :=
    TauTrack.GrossZagier.TunnellCongruentNumber.exists_isContinuationOn_univ_congruentCurve
      hsq219 (by decide)
  have hF1 : F 1 = 0 :=
    TauTrack.GrossZagier.TunnellCongruentNumber.L_congruentCurve_219_one_eq_zero
      hF (Set.mem_univ 1)
  have hne_top : analyticOrderAt F 1 ≠ ⊤ :=
    hF.analyticOrderAt_ne_top
      ⟨1, one_ne_zero, by simp [(TauTrack.GrossZagier.TunnellCongruentNumber.congruentCurve 219).isMultiplicative_LFunction.map_one]⟩
      (Set.mem_univ 1)
  have hk_ne : analyticOrderNatAt F 1 ≠ 0 := by
    intro h0
    have hord0 : analyticOrderAt F 1 = 0 := by
      rw [← ENat.natCast_toNat hne_top]
      exact congrArg Nat.cast h0
    exact ((hF.analyticOnNhd 1 (Set.mem_univ 1)).analyticOrderAt_eq_zero.mp hord0) hF1
  exact ⟨F, hasAnalyticContinuation_of_isContinuationOn_univ hF, hF1,
    analyticOrderNatAt F 1, Nat.one_le_iff_ne_zero.mpr hk_ne,
    meromorphicOrderAt_eq_natCast_of_continuation hF⟩

end TauTrack.BSDBridge
