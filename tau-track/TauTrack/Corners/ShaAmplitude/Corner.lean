/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.EveryD11
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.Corners.ShaAmplitude.Gross17m643

/-!
# The corner factor: `s_D = ψ_c w_c h(D) / u_D` when Gross's point sits on one class

Let `B` be the definite quaternion algebra ramified at `N` and `∞`, with maximal orders `O_i`
(`i` running over the classes), weights `w_i = #O_i^×/2`, and let `ψ` be the eigenvector of the
newform `f`. For an imaginary quadratic order `O_D` with `u = #O_D^×/2`, let `e_i(D)` be the
number of embeddings `O_D → O_i`, so that `h_i(D) = e_i(D)·u/(2w_i)` counts the optimal
embeddings modulo `O_i^×`; Eichler's relation (Eichler 1955; Gross 1987, §1) is

  `Σ_i e_i(D)·u/(2w_i) = h(D)`.

Gross's amplitude is `m(D) = Σ_i ψ_i e_i(D)`. If the embeddings of `O_D` land in a single class
`c`, Eichler's relation fixes `e_c(D) = 2 h(D) w_c / u`, so

  `s_D = m(D)/2 = ψ_c w_c h(D) / u`,

and the Birch–Swinnerton-Dyer quotient of the twist, `s_D² / |u_D|`, carries the weight of the
corner class squared:

  `#Ш · ∏ c_p / #tors² = (ψ_c w_c h(D) / u)² / |u_D|`.

* `corner_amplitude`: the general statement, for any finite set of classes, with Eichler's
  relation as hypothesis.
* At level 11 (classes `O₁`, `O₂`, `w = (2, 3)`, `ψ = (1, −1)`), with the hexagonal class `O₂`
  as corner: `grossM11_mul_unitIndex_of_corner`, `birchSwinnertonDyer_corner11_iff`:
  **BSD for `11a1 ⊗ χ_D` (odd `D`) with finite `Ш` holds exactly when `rank = 0`, `Ш` is finite
  and `#Ш · ∏ c_p / #tors² = (3 h(D) / u)²`.**
* Instances, with `h(D)` the number of primitive reduced forms of discriminant `D`
  (TauCeti's `primitiveReducedForms`; `classNumber_eq_card_primitiveReducedForms` identifies it
  with the class number of `ℚ(√D)`) and the embedding counts evaluated in the kernel, so that
  Eichler's relation is checked, not assumed:

  | `D`    | `h` | `u` | `(e₁, e₂)` | `#Ш · ∏ c_p / #tors²` |
  |--------|-----|-----|------------|------------------------|
  | `−3`   | 1   | 3   | (0, 2)     | `(3·1/3)² = 1`         |
  | `−67`  | 1   | 1   | (0, 6)     | `(3·1)² = 9`           |
  | `−235` | 2   | 1   | (0, 12)    | `(3·2)² = 36`          |
  | `−427` | 2   | 1   | (0, 12)    | `(3·2)² = 36`          |

  At `D = −3` the corner weight `w_c = 3` is cancelled by `u = 3`, the units of `ℤ[ρ]`. PARI
  (`sha_amplitude_table.tsv`): `#Ш = 9` at `−67`, `−235`, `−427`, with `∏ c_p = 1, 4, 4`.

Classical links (recalled): M. Eichler, *Zur Zahlentheorie der Quaternionen-Algebren* (1955);
B. Gross, *Heights and the special values of L-series* (1987), §1 and Prop. 11.2. No novelty is
claimed.
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.WorkedExamples TauCeti.Multiquadratic
open TauTrack.S48
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.S75.TwistFricke (chiD)

namespace TauTrack.Corners.ShaAmplitude

/-- **The corner factor.** If the embedding counts `e` are supported on the class `c` and satisfy
Eichler's relation `Σ_i e_i·u/(2w_i) = h`, then Gross's amplitude `m = Σ_i ψ_i e_i` satisfies
`m · u = 2 ψ_c w_c h`, i.e. `s = m/2 = ψ_c w_c h / u`. -/
theorem corner_amplitude {ι : Type*} [Fintype ι] (ψ : ι → ℤ) (w e : ι → ℕ) (u h : ℕ) (c : ι)
    (hw : w c ≠ 0) (hsupp : ∀ i, i ≠ c → e i = 0)
    (heich : ∑ i, (e i : ℚ) * u / (2 * w i) = h) :
    ((∑ i, ψ i * e i : ℤ) : ℚ) * u = 2 * ψ c * w c * h := by
  classical
  have h1 : ∑ i, (e i : ℚ) * u / (2 * w i) = (e c : ℚ) * u / (2 * w c) :=
    Finset.sum_eq_single c (fun i _ hi ↦ by rw [hsupp i hi]; simp) (by simp)
  have h2 : (∑ i, ψ i * e i : ℤ) = ψ c * e c :=
    Finset.sum_eq_single c (fun i _ hi ↦ by rw [hsupp i hi]; simp) (by simp)
  rw [h1] at heich
  have hw' : (w c : ℚ) ≠ 0 := by exact_mod_cast hw
  rw [h2]
  push_cast
  field_simp at heich
  linear_combination (ψ c : ℚ) * heich

/-! ### Level 11 -/

namespace Level11

/-- `u = #O_D^×/2` for an imaginary quadratic discriminant: `3` at `−3`, `2` at `−4`, else `1`. -/
def unitIndex (D : ℤ) : ℕ := if D = -3 then 3 else if D = -4 then 2 else 1

/-- `h(D)`: the number of primitive reduced forms of discriminant `D < 0`. -/
def classNo (D : ℤ) : ℕ := (TauCeti.primitiveReducedForms D.natAbs).card

/-- **The corner factor at level 11.** If the embeddings of `O_D` all land in the hexagonal class
`O₂` (`e₁(D) = 0`) and Eichler's relation `u(e₁/4 + e₂/6) = h` holds, then
`m₁₁(D) · u = −6 h`: `s_D = ψ₂ w₂ h / u = −3h/u`. -/
theorem grossM11_mul_unitIndex_of_corner {D : ℤ} {u h : ℕ} (h1 : emb1 D = 0)
    (heich : (emb1 D : ℚ) * u / 4 + (emb2 D : ℚ) * u / 6 = h) :
    (grossM11 D : ℚ) * u = -6 * h := by
  have hc := corner_amplitude (ι := Fin 2) ![1, -1] ![2, 3] ![emb1 D, emb2 D] u h 1
    (by decide) (fun i hi ↦ by fin_cases i <;> simp_all) (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination heich)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rw [grossM11]
  push_cast at hc ⊢
  linear_combination hc

/-- **The corner class enters the BSD quotient as `w_c²`.** For odd `D < 0` fundamental with
`χ_D(11) = −1`, Gross's point on the hexagonal class (`e₁(D) = 0`), Eichler's relation and
`h ≠ 0`: BSD for `11a1 ⊗ χ_D` with finite `Ш` holds exactly when `rank = 0`, `Ш` is finite and
`#Ш · ∏ c_p / #tors² = (3h/u)²`. -/
theorem birchSwinnertonDyer_corner11_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    [(E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] {u h : ℕ} (hu : u ≠ 0) (hh : h ≠ 0)
    (h1 : emb1 D = 0) (heich : (emb1 D : ℚ) * u / 4 + (emb2 D : ℚ) * u / 6 = h) :
    (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E11Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (3 * h / u : ℝ) ^ 2 := by
  have hm := grossM11_mul_unitIndex_of_corner h1 heich
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hmq : (grossM11 D : ℚ) = -6 * h / u := by field_simp; linear_combination hm
  have hm0 : grossM11 D ≠ 0 := by
    intro h0
    rw [h0] at hm
    have : (h : ℚ) = 0 := by push_cast at hm; linarith
    exact hh (by exact_mod_cast this)
  have hval : (grossM11 D : ℝ) ^ 2 / 4 = (3 * h / u : ℝ) ^ 2 := by
    have hmr : (grossM11 D : ℝ) = -6 * h / u := by exact_mod_cast hmq
    rw [hmr]
    ring
  rw [← hval]
  exact birchSwinnertonDyer_twist11_iff hD_neg hD_fund hodd hχ11 htn hm0

/-! ### The embedding counts beyond `|D| = 120` -/

/-- The box for `T₁ ≤ 427`. -/
theorem tf_S1_bound427 (a b c : ℤ) (h : tf S1 a b c ≤ 427) :
    (-(10 : ℕ) ≤ a ∧ a ≤ (10 : ℕ)) ∧ (-(6 : ℕ) ≤ b ∧ b ≤ (6 : ℕ)) ∧
      (-(6 : ℕ) ≤ c ∧ c ≤ (6 : ℕ)) := by
  have e : tf S1 a b c = 4 * a ^ 2 + 11 * b ^ 2 + 12 * c ^ 2 + 4 * a * c := by
    simp [tf, S1]
    ring
  rw [e] at h
  refine ⟨abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_⟩ <;> push_cast
  · nlinarith [sq_nonneg (a + 6 * c), sq_nonneg b]
  · nlinarith [sq_nonneg (2 * a + c), sq_nonneg c]
  · nlinarith [sq_nonneg (2 * a + c), sq_nonneg b]

/-- The box for `T₂ ≤ 427`. -/
theorem tf_S2_bound427 (a b c : ℤ) (h : tf S2 a b c ≤ 427) :
    (-(12 : ℕ) ≤ a ∧ a ≤ (12 : ℕ)) ∧ (-(6 : ℕ) ≤ b ∧ b ≤ (6 : ℕ)) ∧
      (-(6 : ℕ) ≤ c ∧ c ≤ (6 : ℕ)) := by
  have e : tf S2 a b c = 3 * a ^ 2 + 15 * b ^ 2 + 16 * c ^ 2 + 2 * a * b + 4 * a * c +
      16 * b * c := by
    simp [tf, S2]
    ring
  rw [e] at h
  refine ⟨abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_, abs_le_of_sq_lt ?_⟩ <;> push_cast
  · nlinarith [sq_nonneg (a + 15 * b + 8 * c), sq_nonneg (a + 8 * c)]
  · nlinarith [sq_nonneg (3 * a + b + 2 * c), sq_nonneg (b + 2 * c)]
  · nlinarith [sq_nonneg (3 * a + b + 2 * c), sq_nonneg (2 * b + c)]

theorem emb1_eq_ternCount {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 427) :
    emb1 (-(n : ℤ)) = ternCount S1 10 6 6 n := by
  rw [emb1, ncard_embSet_O1 (by omega), neg_neg,
    ncard_ternSet_eq S1 n 10 6 6 fun a b c h ↦ tf_S1_bound427 a b c (by rw [h]; exact_mod_cast hn)]

theorem emb2_eq_ternCount {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 427) :
    emb2 (-(n : ℤ)) = ternCount S2 12 6 6 n := by
  rw [emb2, ncard_embSet_O2 (by omega), neg_neg,
    ncard_ternSet_eq S2 n 12 6 6 fun a b c h ↦ tf_S2_bound427 a b c (by rw [h]; exact_mod_cast hn)]

theorem emb_m235 : emb1 (-235) = 0 ∧ emb2 (-235) = 12 := by
  rw [show (-235 : ℤ) = -((235 : ℕ) : ℤ) from rfl, emb1_eq_ternCount (by norm_num) (by norm_num),
    emb2_eq_ternCount (by norm_num) (by norm_num)]
  decide +kernel

theorem emb_m427 : emb1 (-427) = 0 ∧ emb2 (-427) = 12 := by
  rw [show (-427 : ℤ) = -((427 : ℕ) : ℤ) from rfl, emb1_eq_ternCount (by norm_num) (by norm_num),
    emb2_eq_ternCount (by norm_num) (by norm_num)]
  decide +kernel

theorem emb_m67 : emb1 (-67) = 0 ∧ emb2 (-67) = 6 := by
  rw [show (-67 : ℤ) = -((67 : ℕ) : ℤ) from rfl, emb1_eq_ternCount (by norm_num) (by norm_num),
    emb2_eq_ternCount (by norm_num) (by norm_num)]
  decide +kernel

theorem emb_m3 : emb1 (-3) = 0 ∧ emb2 (-3) = 2 := by
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, emb1_eq_ternCount (by norm_num) (by norm_num),
    emb2_eq_ternCount (by norm_num) (by norm_num)]
  decide +kernel

theorem classNo_m3 : classNo (-3) = 1 := by decide +kernel
theorem classNo_m67 : classNo (-67) = 1 := by decide +kernel
theorem classNo_m235 : classNo (-235) = 2 := by decide +kernel
theorem classNo_m427 : classNo (-427) = 2 := by decide +kernel

/-! ### The characters and discriminants -/

theorem chiD_eleven_of_legendreSym {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (h : legendreSym 11 D = -1) : chiD hD (11 : ZMod D.natAbs) = -1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h1 := fundamentalDiscriminantChar_natCast_eq_legendreSym hD (q := 11) (by norm_num)
  rw [chiD, fundamentalDiscriminantCharCast_apply]
  have e : (11 : ZMod D.natAbs) = (((11 : ℕ) : ℤ) : ZMod D.natAbs) := by push_cast; rfl
  rw [e, h1, h]
  norm_num

theorem legendreSym_eleven_of_mod {D : ℤ} {k : ℕ} (hk : D % 11 = k)
    (h : TauTrack.GrossPrime.eulerChi 11 k = -1) : legendreSym 11 D = -1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [legendreSym.mod, show ((11 : ℕ) : ℤ) = 11 from rfl, hk,
    TauTrack.GrossPrime.legendreSym_eq_eulerChi (by norm_num), h]

theorem fund_m235 : Int.IsFundamentalDiscr (-235) := by
  have h : Squarefree (235 : ℕ) := by
    rw [show (235 : ℕ) = 5 * 47 from rfl, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, Nat.prime_five.squarefree, (by norm_num : Nat.Prime 47).squarefree⟩
  exact GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 h (by norm_num)

theorem fund_m427 : Int.IsFundamentalDiscr (-427) := by
  have h : Squarefree (427 : ℕ) := by
    rw [show (427 : ℕ) = 7 * 61 from rfl, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree,
      (by norm_num : Nat.Prime 61).squarefree⟩
  exact GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 h (by norm_num)

instance instNeZero_m235 : NeZero (-235 : ℤ).natAbs := ⟨by decide⟩
instance instNeZero_m427 : NeZero (-427 : ℤ).natAbs := ⟨by decide⟩

theorem chi11_m235 : chiD fund_m235 (11 : ZMod (-235 : ℤ).natAbs) = -1 :=
  chiD_eleven_of_legendreSym fund_m235 (legendreSym_eleven_of_mod (k := 7) (by norm_num) (by decide))

theorem chi11_m427 : chiD fund_m427 (11 : ZMod (-427 : ℤ).natAbs) = -1 :=
  chiD_eleven_of_legendreSym fund_m427 (legendreSym_eleven_of_mod (k := 2) (by norm_num) (by decide))

/-! ### The four corner twists -/

instance isElliptic_twist_m235 : (E11Q.quadraticTwistOf 1 59).IsElliptic :=
  E11Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

instance isElliptic_twist_m427 : (E11Q.quadraticTwistOf 1 107).IsElliptic :=
  E11Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`11a1 ⊗ χ₋₂₃₅`**: BSD with finite `Ш` holds exactly when `rank = 0`, `Ш` is finite and
`#Ш · ∏ c_p / #tors² = (3·h(−235))² = 36`. -/
theorem birchSwinnertonDyer_m235_iff :
    (E11Q.quadraticTwistOf 1 59).BirchSwinnertonDyer ∧ Finite (E11Q.quadraticTwistOf 1 59).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 1 59).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 1 59).sha,
          shaQuotient (E11Q.quadraticTwistOf 1 59) = 36 := by
  have := isElliptic_twist11 (t := 1) (n := 59) (by norm_num)
  have h := birchSwinnertonDyer_corner11_iff (D := -235) (by norm_num) fund_m235 (by norm_num)
    chi11_m235 (t := 1) (n := 59) (by norm_num) (u := 1) (h := classNo (-235)) one_ne_zero
    (by rw [classNo_m235]; norm_num) emb_m235.1
    (by rw [emb_m235.1, emb_m235.2, classNo_m235]; norm_num)
  rw [classNo_m235] at h
  norm_num at h
  simpa using h

set_option linter.concreteInstances false in
/-- **`11a1 ⊗ χ₋₄₂₇`**: BSD with finite `Ш` holds exactly when `rank = 0`, `Ш` is finite and
`#Ш · ∏ c_p / #tors² = (3·h(−427))² = 36`. -/
theorem birchSwinnertonDyer_m427_iff :
    (E11Q.quadraticTwistOf 1 107).BirchSwinnertonDyer ∧
        Finite (E11Q.quadraticTwistOf 1 107).sha ↔
      Module.finrank ℤ (E11Q.quadraticTwistOf 1 107).toAffine.Point = 0 ∧
        ∃ _ : Finite (E11Q.quadraticTwistOf 1 107).sha,
          shaQuotient (E11Q.quadraticTwistOf 1 107) = 36 := by
  have := isElliptic_twist11 (t := 1) (n := 107) (by norm_num)
  have h := birchSwinnertonDyer_corner11_iff (D := -427) (by norm_num) fund_m427 (by norm_num)
    chi11_m427 (t := 1) (n := 107) (by norm_num) (u := 1) (h := classNo (-427)) one_ne_zero
    (by rw [classNo_m427]; norm_num) emb_m427.1
    (by rw [emb_m427.1, emb_m427.2, classNo_m427]; norm_num)
  rw [classNo_m427] at h
  norm_num at h
  simpa using h

/-- **The corner at `−67` through Eichler's relation**: `(3·h(−67)/u)² = 9`. -/
theorem corner_m67 : (3 * classNo (-67) / unitIndex (-67) : ℝ) ^ 2 = 9 ∧
    emb1 (-67) = 0 ∧
    (emb1 (-67) : ℚ) * unitIndex (-67) / 4 + (emb2 (-67) : ℚ) * unitIndex (-67) / 6 =
      classNo (-67) := by
  refine ⟨?_, emb_m67.1, ?_⟩
  · rw [classNo_m67, show unitIndex (-67) = 1 by decide]; norm_num
  · rw [emb_m67.1, emb_m67.2, classNo_m67, show unitIndex (-67) = 1 by decide]; norm_num

/-- **The corner at `−3`: `w_c = 3` cancelled by `u = 3`**: `(3·h(−3)/u)² = 1`. -/
theorem corner_m3 : (3 * classNo (-3) / unitIndex (-3) : ℝ) ^ 2 = 1 ∧
    emb1 (-3) = 0 ∧
    (emb1 (-3) : ℚ) * unitIndex (-3) / 4 + (emb2 (-3) : ℚ) * unitIndex (-3) / 6 =
      classNo (-3) := by
  refine ⟨?_, emb_m3.1, ?_⟩
  · rw [classNo_m3, show unitIndex (-3) = 3 by decide]; norm_num
  · rw [emb_m3.1, emb_m3.2, classNo_m3, show unitIndex (-3) = 3 by decide]; norm_num

end Level11

end TauTrack.Corners.ShaAmplitude
