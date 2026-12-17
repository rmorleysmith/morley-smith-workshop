/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung0
import TauTrack.RankLadder.Rung2
import TauTrack.RankLadder.Rung3
import TauTrack.RankLadder.Geometric.Level11
import TauTrack.RankLadder.Geometric.Level19
import TauTrack.RankLadder.Geometric.Level37
import TauTrack.RankLadder.Geometric.Level67
import TauTrack.RankLadder.Geometric.Level109
import TauTrack.GrossPrime.Q11GrossSmall

/-!
# The rungs of the corpus, geometrically

The round-one rungs (`RankLadder/Rung0` to `Rung3`) re-read by where `e(D)` lies.

* **Rung `0`, `E₉₉ = 11a1 ⊗ χ₋₃`**: `e₁₁(−3) = (0, 2) ∉ ψ^⊥` (`emb11_m3_not_mem_psiPerp`), so
  `ord_twist99_of_geometry`: **`ord_{s=1} L(f₁₁ ⊗ χ₋₃, s) = 0`** from the geometric rule, with
  Gross's Proposition 6.4 at `D = −3` from the corpus (`GrossPrime.Q11.prop64_11_neg_three`);
  `ladder99_parity_eq`: `π = [e₁₁(−3) = 0] = 0`.
* **Rung `2`, the eight pairs of STRUCTURES 1.322**: `0 ≠ e(D) ∈ ψ^⊥` at each
  (`emb_N_mD_ne_zero`, `emb_N_mD_mem_psiPerp`); `two_le_ord_N_mD_of_geometry`:
  **`ord ≥ 2` from the geometry alone** (with the corpus's Proposition 6.4 at `(N, D)`, and the
  root number and `L(f, 1) ≠ 0` of the round-one certificate); `ladder_N_mD_parity_eq`.
* **Level `37`, unconditionally** (Gross's formula at 37 has no input): for every fundamental
  `−150 ≤ D < 0` prime to 37,
  - `L37.analyticOrderAt_eq_zero`: **`e₃₇(D) ∉ ψ^⊥ ⇒ ord_{s=1} L(37b1 ⊗ χ_D, s) = 0`**;
  - `L37.two_le_analyticOrderAt`: **`0 ≠ e₃₇(D) ∈ ψ^⊥ ⇒ ord ≥ 2`** (in this range:
    `D ∈ {−23, −31, −59, −87, −116}`);
  - `L37.odd_analyticOrderNatAt`: **`e₃₇(D) = 0 ⇒ ord` odd**.
* **Rung `3`, `37b1 ⊗ χ₋₁₃₉`**: `emb37_m139`: **`e₃₇(−139) = 0`**; `parityBit_139_of_geometry`;
  `odd_ord_139`: **`ord_{s=1} L(37b1 ⊗ χ₋₁₃₉, s)` is odd, unconditionally**;
  `three_le_ord_139_of_geometry`: `≥ 3` when the Heegner trace is torsion, under
  `RankThree.GrossZagier bridge37b`; `ladder139_parity_eq`.
-/

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic ModularForm CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.RankThree (GrossZagier)

noncomputable section

namespace TauTrack.RankLadder.Geometric.Rungs

open TauTrack.RankLadder

/-! ### Rung `0`: `E₉₉` -/

/-- **`e₁₁(−3) = (0, 2)` is off `ψ^⊥`**: `Σ ψᵢ eᵢ = −2`. -/
theorem emb11_m3_not_mem_psiPerp :
    natVec (TauTrack.GrossPrime.Q11.emb11 (-3)) ∉ psiPerp TauTrack.TernarySplit.Q11.psi11_0 := by
  rw [mem_psiPerp, L11.emb_m3]
  simp [natVec, Fin.sum_univ_succ, TauTrack.TernarySplit.Q11.psi11_0]

/-- `f₁₁ ≠ 0`. -/
theorem eta11Form_ne_zero : TauTrack.eta11Form ≠ 0 :=
  ne_zero_of_coeff_one_ne_zero (coeff_one_ne_zero TauTrack.Corners.Twists.Twist99.hcoeff_curve99)

/-- **Rung `0` from the geometry: `ord_{s=1} L(f₁₁ ⊗ χ₋₃, s) = 0`.** -/
theorem ord_twist99_of_geometry :
    analyticOrderAt (ModularForm.L two_pos
      (twistChiD 11 TauTrack.GrossPrime.isFundamentalDiscr_neg_three TauTrack.eta11Form)) 1 = 0 :=
  GrossLevel.analyticOrderAt_eq_zero_of_not_mem_psiPerp (Λ := L11.level) eta11Form_ne_zero
    (by norm_num) (by decide)
    (L11.eichlerVanishing TauTrack.GrossPrime.isFundamentalDiscr_neg_three (by norm_num) (by norm_num))
    TauTrack.GrossPrime.Q11.prop64_11_neg_three emb11_m3_not_mem_psiPerp

/-- **The parity bit of `E₉₉` is `[e₁₁(−3) = 0]`.** -/
theorem ladder99_parity_eq :
    Rung0.ladder99.parity = if TauTrack.GrossPrime.Q11.emb11 (-3) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung0.ladder99 _
    (L11.emb_eq_zero_iff (D := -3) _ (by norm_num) (by norm_num))

/-! ### Rung `2`: the eight pairs -/
/-- `e_{19}(−23) ≠ 0`: `19` is inert in `ℚ(√−23)`. -/
theorem emb_19_m23_ne_zero : TauTrack.GrossPrime.Q19.emb19 (-23) ≠ 0 := by
  rw [L19.emb_m23]
  decide

/-- **`e_{19}(−23) ∈ ψ^⊥`.** -/
theorem emb_19_m23_mem_psiPerp : natVec (TauTrack.GrossPrime.Q19.emb19 (-23)) ∈ psiPerp TauTrack.TernarySplit.Q19.psi19_0 := by
  rw [mem_psiPerp, L19.emb_m23]
  norm_num [natVec, Fin.sum_univ_succ, TauTrack.TernarySplit.Q19.psi19_0]

/-- **`ord_{s=1} L(f_{19} ⊗ χ₋23, s) ≥ 2` from the geometry.** -/
theorem two_le_ord_19_m23_of_geometry :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 19 TauTrack.GrossPrime.Q19.fund_m23 TauTrack.BSDLadder.Level19.cusp19)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := L19.level) Rung2.ladder_19_m23.hf
    (by norm_num) (by decide) (L19.eichlerVanishing TauTrack.GrossPrime.Q19.fund_m23 (by norm_num) (by norm_num))
    TauTrack.GrossPrime.Q19.prop64_19_m23 emb_19_m23_ne_zero emb_19_m23_mem_psiPerp Rung2.ladder_19_m23.hL

/-- **The parity bit of `f_{19} ⊗ χ₋23` is `[e_{19}(−23) = 0]`.** -/
theorem ladder_19_m23_parity_eq :
    Rung2.ladder_19_m23.parity = if TauTrack.GrossPrime.Q19.emb19 (-23) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung2.ladder_19_m23 _
    (L19.emb_eq_zero_iff (D := -23) _ (by norm_num) (by norm_num))

/-- `e_{11}(−47) ≠ 0`: `11` is inert in `ℚ(√−47)`. -/
theorem emb_11_m47_ne_zero : TauTrack.GrossPrime.Q11.emb11 (-47) ≠ 0 := by
  rw [L11.emb_m47]
  decide

/-- **`e_{11}(−47) ∈ ψ^⊥`.** -/
theorem emb_11_m47_mem_psiPerp : natVec (TauTrack.GrossPrime.Q11.emb11 (-47)) ∈ psiPerp TauTrack.TernarySplit.Q11.psi11_0 := by
  rw [mem_psiPerp, L11.emb_m47]
  norm_num [natVec, Fin.sum_univ_succ, TauTrack.TernarySplit.Q11.psi11_0]

/-- **`ord_{s=1} L(f_{11} ⊗ χ₋47, s) ≥ 2` from the geometry.** -/
theorem two_le_ord_11_m47_of_geometry :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 11 TauTrack.GrossPrime.Q11.fund_m47 TauTrack.eta11Form)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := L11.level) Rung2.ladder_11_m47.hf
    (by norm_num) (by decide) (L11.eichlerVanishing TauTrack.GrossPrime.Q11.fund_m47 (by norm_num) (by norm_num))
    TauTrack.GrossPrime.Q11.prop64_11_m47 emb_11_m47_ne_zero emb_11_m47_mem_psiPerp Rung2.ladder_11_m47.hL

/-- **The parity bit of `f_{11} ⊗ χ₋47` is `[e_{11}(−47) = 0]`.** -/
theorem ladder_11_m47_parity_eq :
    Rung2.ladder_11_m47.parity = if TauTrack.GrossPrime.Q11.emb11 (-47) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung2.ladder_11_m47 _
    (L11.emb_eq_zero_iff (D := -47) _ (by norm_num) (by norm_num))

/-- `e_{11}(−103) ≠ 0`: `11` is inert in `ℚ(√−103)`. -/
theorem emb_11_m103_ne_zero : TauTrack.GrossPrime.Q11.emb11 (-103) ≠ 0 := by
  rw [L11.emb_m103]
  decide

/-- **`e_{11}(−103) ∈ ψ^⊥`.** -/
theorem emb_11_m103_mem_psiPerp : natVec (TauTrack.GrossPrime.Q11.emb11 (-103)) ∈ psiPerp TauTrack.TernarySplit.Q11.psi11_0 := by
  rw [mem_psiPerp, L11.emb_m103]
  norm_num [natVec, Fin.sum_univ_succ, TauTrack.TernarySplit.Q11.psi11_0]

/-- **`ord_{s=1} L(f_{11} ⊗ χ₋103, s) ≥ 2` from the geometry.** -/
theorem two_le_ord_11_m103_of_geometry :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 11 TauTrack.GrossPrime.Q11.fund_m103 TauTrack.eta11Form)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := L11.level) Rung2.ladder_11_m103.hf
    (by norm_num) (by decide) (L11.eichlerVanishing TauTrack.GrossPrime.Q11.fund_m103 (by norm_num) (by norm_num))
    TauTrack.GrossPrime.Q11.prop64_11_m103 emb_11_m103_ne_zero emb_11_m103_mem_psiPerp Rung2.ladder_11_m103.hL

/-- **The parity bit of `f_{11} ⊗ χ₋103` is `[e_{11}(−103) = 0]`.** -/
theorem ladder_11_m103_parity_eq :
    Rung2.ladder_11_m103.parity = if TauTrack.GrossPrime.Q11.emb11 (-103) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung2.ladder_11_m103 _
    (L11.emb_eq_zero_iff (D := -103) _ (by norm_num) (by norm_num))

/-- `e_{19}(−83) ≠ 0`: `19` is inert in `ℚ(√−83)`. -/
theorem emb_19_m83_ne_zero : TauTrack.GrossPrime.Q19.emb19 (-83) ≠ 0 := by
  rw [L19.emb_m83]
  decide

/-- **`e_{19}(−83) ∈ ψ^⊥`.** -/
theorem emb_19_m83_mem_psiPerp : natVec (TauTrack.GrossPrime.Q19.emb19 (-83)) ∈ psiPerp TauTrack.TernarySplit.Q19.psi19_0 := by
  rw [mem_psiPerp, L19.emb_m83]
  norm_num [natVec, Fin.sum_univ_succ, TauTrack.TernarySplit.Q19.psi19_0]

/-- **`ord_{s=1} L(f_{19} ⊗ χ₋83, s) ≥ 2` from the geometry.** -/
theorem two_le_ord_19_m83_of_geometry :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 19 TauTrack.GrossPrime.Q19.fund_m83 TauTrack.BSDLadder.Level19.cusp19)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := L19.level) Rung2.ladder_19_m83.hf
    (by norm_num) (by decide) (L19.eichlerVanishing TauTrack.GrossPrime.Q19.fund_m83 (by norm_num) (by norm_num))
    TauTrack.GrossPrime.Q19.prop64_19_m83 emb_19_m83_ne_zero emb_19_m83_mem_psiPerp Rung2.ladder_19_m83.hL

/-- **The parity bit of `f_{19} ⊗ χ₋83` is `[e_{19}(−83) = 0]`.** -/
theorem ladder_19_m83_parity_eq :
    Rung2.ladder_19_m83.parity = if TauTrack.GrossPrime.Q19.emb19 (-83) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung2.ladder_19_m83 _
    (L19.emb_eq_zero_iff (D := -83) _ (by norm_num) (by norm_num))

/-- `e_{109}(−59) ≠ 0`: `109` is inert in `ℚ(√−59)`. -/
theorem emb_109_m59_ne_zero : TauTrack.GrossPrime.Q109.emb109 (-59) ≠ 0 := by
  rw [L109.emb_m59]
  decide

/-- **`e_{109}(−59) ∈ ψ^⊥`.** -/
theorem emb_109_m59_mem_psiPerp : natVec (TauTrack.GrossPrime.Q109.emb109 (-59)) ∈ psiPerp TauTrack.TernarySplit.Q109.psi109_0 := by
  rw [mem_psiPerp, L109.emb_m59]
  norm_num [natVec, Fin.sum_univ_succ, TauTrack.TernarySplit.Q109.psi109_0]

/-- **`ord_{s=1} L(f_{109} ⊗ χ₋59, s) ≥ 2` from the geometry.** -/
theorem two_le_ord_109_m59_of_geometry :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 109 TauTrack.GrossPrime.Q109.fund_m59 TauTrack.Level109.cusp109)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := L109.level) Rung2.ladder_109_m59.hf
    (by norm_num) (by decide) (L109.eichlerVanishing TauTrack.GrossPrime.Q109.fund_m59 (by norm_num) (by norm_num))
    TauTrack.GrossPrime.Q109.prop64_109_m59 emb_109_m59_ne_zero emb_109_m59_mem_psiPerp Rung2.ladder_109_m59.hL

/-- **The parity bit of `f_{109} ⊗ χ₋59` is `[e_{109}(−59) = 0]`.** -/
theorem ladder_109_m59_parity_eq :
    Rung2.ladder_109_m59.parity = if TauTrack.GrossPrime.Q109.emb109 (-59) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung2.ladder_109_m59 _
    (L109.emb_eq_zero_iff (D := -59) _ (by norm_num) (by norm_num))

/-- `e_{67}(−83) ≠ 0`: `67` is inert in `ℚ(√−83)`. -/
theorem emb_67_m83_ne_zero : TauTrack.GrossPrime.Q67.emb67 (-83) ≠ 0 := by
  rw [L67.emb_m83]
  decide

/-- **`e_{67}(−83) ∈ ψ^⊥`.** -/
theorem emb_67_m83_mem_psiPerp : natVec (TauTrack.GrossPrime.Q67.emb67 (-83)) ∈ psiPerp TauTrack.TernarySplit.Q67.psi67_0 := by
  rw [mem_psiPerp, L67.emb_m83]
  norm_num [natVec, Fin.sum_univ_succ, TauTrack.TernarySplit.Q67.psi67_0]

/-- **`ord_{s=1} L(f_{67} ⊗ χ₋83, s) ≥ 2` from the geometry.** -/
theorem two_le_ord_67_m83_of_geometry :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 67 TauTrack.GrossPrime.Q67.fund_m83 TauTrack.Level67.cusp67)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := L67.level) Rung2.ladder_67_m83.hf
    (by norm_num) (by decide) (L67.eichlerVanishing TauTrack.GrossPrime.Q67.fund_m83 (by norm_num) (by norm_num))
    TauTrack.GrossPrime.Q67.prop64_67_m83 emb_67_m83_ne_zero emb_67_m83_mem_psiPerp Rung2.ladder_67_m83.hL

/-- **The parity bit of `f_{67} ⊗ χ₋83` is `[e_{67}(−83) = 0]`.** -/
theorem ladder_67_m83_parity_eq :
    Rung2.ladder_67_m83.parity = if TauTrack.GrossPrime.Q67.emb67 (-83) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung2.ladder_67_m83 _
    (L67.emb_eq_zero_iff (D := -83) _ (by norm_num) (by norm_num))

/-- `e_{109}(−67) ≠ 0`: `109` is inert in `ℚ(√−67)`. -/
theorem emb_109_m67_ne_zero : TauTrack.GrossPrime.Q109.emb109 (-67) ≠ 0 := by
  rw [L109.emb_m67]
  decide

/-- **`e_{109}(−67) ∈ ψ^⊥`.** -/
theorem emb_109_m67_mem_psiPerp : natVec (TauTrack.GrossPrime.Q109.emb109 (-67)) ∈ psiPerp TauTrack.TernarySplit.Q109.psi109_0 := by
  rw [mem_psiPerp, L109.emb_m67]
  norm_num [natVec, Fin.sum_univ_succ, TauTrack.TernarySplit.Q109.psi109_0]

/-- **`ord_{s=1} L(f_{109} ⊗ χ₋67, s) ≥ 2` from the geometry.** -/
theorem two_le_ord_109_m67_of_geometry :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 109 TauTrack.GrossPrime.Q109.fund_m67 TauTrack.Level109.cusp109)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := L109.level) Rung2.ladder_109_m67.hf
    (by norm_num) (by decide) (L109.eichlerVanishing TauTrack.GrossPrime.Q109.fund_m67 (by norm_num) (by norm_num))
    TauTrack.GrossPrime.Q109.prop64_109_m67 emb_109_m67_ne_zero emb_109_m67_mem_psiPerp Rung2.ladder_109_m67.hL

/-- **The parity bit of `f_{109} ⊗ χ₋67` is `[e_{109}(−67) = 0]`.** -/
theorem ladder_109_m67_parity_eq :
    Rung2.ladder_109_m67.parity = if TauTrack.GrossPrime.Q109.emb109 (-67) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung2.ladder_109_m67 _
    (L109.emb_eq_zero_iff (D := -67) _ (by norm_num) (by norm_num))

/-- `e_{67}(−131) ≠ 0`: `67` is inert in `ℚ(√−131)`. -/
theorem emb_67_m131_ne_zero : TauTrack.GrossPrime.Q67.emb67 (-131) ≠ 0 := by
  rw [L67.emb_m131]
  decide

/-- **`e_{67}(−131) ∈ ψ^⊥`.** -/
theorem emb_67_m131_mem_psiPerp : natVec (TauTrack.GrossPrime.Q67.emb67 (-131)) ∈ psiPerp TauTrack.TernarySplit.Q67.psi67_0 := by
  rw [mem_psiPerp, L67.emb_m131]
  norm_num [natVec, Fin.sum_univ_succ, TauTrack.TernarySplit.Q67.psi67_0]

/-- **`ord_{s=1} L(f_{67} ⊗ χ₋131, s) ≥ 2` from the geometry.** -/
theorem two_le_ord_67_m131_of_geometry :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 67 TauTrack.GrossPrime.Q67.fund_m131 TauTrack.Level67.cusp67)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := L67.level) Rung2.ladder_67_m131.hf
    (by norm_num) (by decide) (L67.eichlerVanishing TauTrack.GrossPrime.Q67.fund_m131 (by norm_num) (by norm_num))
    TauTrack.GrossPrime.Q67.prop64_67_m131 emb_67_m131_ne_zero emb_67_m131_mem_psiPerp Rung2.ladder_67_m131.hL

/-- **The parity bit of `f_{67} ⊗ χ₋131` is `[e_{67}(−131) = 0]`.** -/
theorem ladder_67_m131_parity_eq :
    Rung2.ladder_67_m131.parity = if TauTrack.GrossPrime.Q67.emb67 (-131) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung2.ladder_67_m131 _
    (L67.emb_eq_zero_iff (D := -131) _ (by norm_num) (by norm_num))

/-! ### Level `37`, unconditionally -/

namespace L37

open TauTrack.GrossPrime (emb37 psi37b)

/-- `a₁(f_b) ≠ 0`. -/
theorem coeff_one_cusp37b : (qExpansion 1 TauTrack.S52.cusp37b).coeff 1 ≠ 0 :=
  coeff_one_ne_zero Rung3.hcoeff_139

theorem cusp37b_ne_zero : TauTrack.S52.cusp37b ≠ 0 :=
  ne_zero_of_coeff_one_ne_zero coeff_one_cusp37b

/-- **Off `ψ^⊥` at 37: `ord_{s=1} L(37b1 ⊗ χ_D, s) = 0`**, for every fundamental `−150 ≤ D < 0`
prime to 37, unconditionally. -/
theorem analyticOrderAt_eq_zero {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hlo : -150 ≤ D) (hneg : D < 0) (hcop : Nat.Coprime 37 D.natAbs)
    (he : natVec (emb37 D) ∉ psiPerp psi37b) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 37 hD TauTrack.S52.cusp37b)) 1 = 0 :=
  GrossLevel.analyticOrderAt_eq_zero_of_not_mem_psiPerp (Λ := Geometric.L37.level) cusp37b_ne_zero
    hneg hcop (Geometric.L37.eichlerVanishing hD hlo hneg) trivial he

/-- **On `ψ^⊥ ∖ 0` at 37: `ord_{s=1} L(37b1 ⊗ χ_D, s) ≥ 2`**, for every fundamental
`−150 ≤ D < 0` prime to 37, unconditionally. -/
theorem two_le_analyticOrderAt {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hlo : -150 ≤ D) (hneg : D < 0) (hcop : Nat.Coprime 37 D.natAbs) (he0 : emb37 D ≠ 0)
    (he : natVec (emb37 D) ∈ psiPerp psi37b) :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 37 hD TauTrack.S52.cusp37b)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := Geometric.L37.level)
    Rung3.hasRootNumber_cusp37b hneg hcop (Geometric.L37.eichlerVanishing hD hlo hneg) trivial he0 he
    TauTrack.GrossZagier.GrossDefiniteFormula.L_cusp37b_one_ne_zero

/-- **At `e₃₇(D) = 0`: `ord_{s=1} L(37b1 ⊗ χ_D, s)` is odd**, for every fundamental
`−150 ≤ D < 0` prime to 37. -/
theorem odd_analyticOrderNatAt {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hlo : -150 ≤ D) (hneg : D < 0) (hcop : Nat.Coprime 37 D.natAbs) (he : emb37 D = 0) :
    Odd (analyticOrderNatAt (ModularForm.L two_pos (twistChiD 37 hD TauTrack.S52.cusp37b)) 1) :=
  GrossLevel.odd_analyticOrderNatAt_of_emb_eq_zero (Λ := Geometric.L37.level)
    Rung3.hasRootNumber_cusp37b hneg hcop coeff_one_cusp37b
    (Geometric.L37.eichlerVanishing hD hlo hneg) he

end L37

/-! ### Rung `3`: `37b1 ⊗ χ₋₁₃₉` -/

open TauTrack.RankThree.Neg139 (fund_m139)

/-- **`e₃₇(−139) = 0`**: `37` splits in `ℚ(√−139)`; the CM points of discriminant `−139` lie on
`X₀(37)`. -/
theorem emb37_m139 : TauTrack.GrossPrime.emb37 (-139) = 0 := by
  rw [Geometric.L37.emb_m139]
  decide

/-- **`π₋₁₃₉ = 1` from the geometry.** -/
theorem parityBit_139_of_geometry : parityBit fund_m139 37 = 1 := by
  rw [Geometric.L37.parityBit_eq_ite fund_m139 (by norm_num) (by norm_num)]
  simp [emb37_m139]

/-- **`ord_{s=1} L(37b1 ⊗ χ₋₁₃₉, s)` is odd**, unconditionally. -/
theorem odd_ord_139 :
    Odd (analyticOrderNatAt (ModularForm.L two_pos
      (twistChiD 37 fund_m139 TauTrack.S52.cusp37b)) 1) :=
  L37.odd_analyticOrderNatAt fund_m139 (by norm_num) (by norm_num) (by decide) emb37_m139

/-- **`ord_{s=1} L(37b1 ⊗ χ₋₁₃₉, s) ≥ 3`** from `e₃₇(−139) = 0`, when the Heegner trace of
discriminant `−139` is torsion, under `RankThree.GrossZagier bridge37b`. -/
theorem three_le_ord_139_of_geometry (htors : Rung3.heegnerDatum139.IsTorsion)
    (hGZ : GrossZagier TauTrack.Bridge37b.bridge37b) :
    (3 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos
      (twistChiD 37 fund_m139 TauTrack.S52.cusp37b)) 1 :=
  GrossLevel.three_le_analyticOrderAt_of_emb_eq_zero (Λ := Geometric.L37.level)
    Rung3.heegnerDatum139 hGZ Rung3.hasRootNumber_cusp37b (by norm_num) (by decide)
    (Geometric.L37.eichlerVanishing fund_m139 (by norm_num) (by norm_num)) emb37_m139
    TauTrack.GrossZagier.GrossDefiniteFormula.L_cusp37b_one_ne_zero htors

/-- **The parity bit of the rung-`3` certificate is `[e₃₇(−139) = 0]`.** -/
theorem ladder139_parity_eq
    (hrank : Module.finrank ℤ TauTrack.RankThree.Neg139.EQ.toAffine.Point ≤ 3)
    (htors : ∃ m : ℕ, 0 < m ∧
      m • TauTrack.RankThree.heegnerTrace TauTrack.Bridge37b.bridge37b
        TauTrack.RankThree.Neg139.heegnerQ = 0)
    (hGZ : GrossZagier TauTrack.Bridge37b.bridge37b) :
    (Rung3.ladder139 hrank htors hGZ).parity =
      if TauTrack.GrossPrime.emb37 (-139) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite (Rung3.ladder139 hrank htors hGZ) _
    (Geometric.L37.emb_eq_zero_iff (D := -139) _ (by norm_num) (by norm_num))

end TauTrack.RankLadder.Geometric.Rungs
