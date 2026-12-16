/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TernarySplit.Q11Eigen
import TauTrack.TernarySplit.Q17Eigen
import TauTrack.TernarySplit.Q19Eigen
import TauTrack.TernarySplit.Q73Eigen
import TauTrack.TernarySplit.Q89Eigen
import TauTrack.TernarySplit.Q113Eigen
import TauTrack.S48.Torsion11
import TauTrack.GenusOneBSD.PrimeLevelInvariants
import TauTrack.Level73.StrongBSD73
import TauTrack.NeumannSetzer.Descent

/-!
# Torsion is the precision of the fluctuation

For a prime `p` and an elliptic curve `E` of conductor `p`, the Brandt eigenvector `ψ_E` of `E`
(an integer vector on the classes of maximal orders, `Σ_i ψ_E(i)/w_i = 0`) is congruent to a
constant vector modulo `#E(ℚ)_tors` and modulo no larger integer: the Eisenstein congruence of
Mazur (1977), seen on the definite side. And `#E(ℚ)_tors` divides the numerator of `(p − 1)/12`.

* `exists_const_dvd_iff`: **`v ≡ c` (constant) modulo `t` for some `c` iff `t` divides
  `gcd_i (v_i − v_0)`**; so the largest such `t` is that gcd, the precision of `v` as a constant.
* For each of the six curves (11a, 17a, 19a, 73a, 89b, 113a2 in the classes of the corpus):
  `psiE{p}` is the corpus eigenvector `φ = w·ψ` as integers (`phi{p}_0 = psiE{p}`);
  `card_torsion{p}` is `#E(ℚ)_tors` from the corpus (at 113 proved here: `#E(𝔽₃) = 2` and the
  2-torsion point `(−1, 0)`); `torsion_precision{p}`: **`ψ_E` is constant modulo `t` iff
  `t ∣ #E(ℚ)_tors`**; `card_torsion{p}_dvd_num`: **`#E(ℚ)_tors ∣ num((p − 1)/12)`**.

| `p` | `#E(ℚ)_tors` | `num((p − 1)/12)` |
|---|---|---|
| 11 | 5 | 5 |
| 17 | 4 | 4 |
| 19 | 3 | 3 |
| 73 | 2 | 6 |
| 89 | 2 | 22 |
| 113 | 2 | 28 |

Classical: B. Mazur, *Modular curves and the Eisenstein ideal* (1977), II.9 and II.16; B. Gross,
*Heights and the special values of L-series* (1987), §3. No novelty is claimed.
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Corners.Trace

open TauTrack.TernarySplit

/-! ## Precision as a constant -/

/-- **A vector is constant modulo `t` iff `t` divides the gcd of its differences.** -/
theorem exists_const_dvd_iff {ι : Type*} [Fintype ι] (v : ι → ℤ) (i₀ : ι) (t : ℤ) :
    (∃ c, ∀ i, t ∣ v i - c) ↔ t ∣ Finset.univ.gcd (fun i ↦ v i - v i₀) := by
  rw [Finset.dvd_gcd_iff]
  constructor
  · rintro ⟨c, hc⟩ i _
    have := dvd_sub (hc i) (hc i₀)
    rwa [sub_sub_sub_cancel_right] at this
  · intro h
    exact ⟨v i₀, fun i ↦ h i (Finset.mem_univ i)⟩

/-! ## Level 11: `11a`, `#E(ℚ)_tors = 5` -/

section Level11
open TauTrack.TernarySplit.Q11

/-- The corpus eigenvector `φ = w·ψ` of `11a`, as integers: `(2, −3)`. -/
def psiE11 : Fin 2 → ℤ := fun j ↦ (w11 j : ℤ) * psi11_0 j

theorem phi11_0_eq (j : Fin 2) : phi11_0 j = (psiE11 j : ℚ) := by
  simp [phi11_0, psiE11]

theorem card_torsion11 :
    Nat.card (AddCommGroup.torsion (curve11_0.baseChange ℚ).toAffine.Point) = 5 :=
  TauTrack.S48.card_torsion_curve11a2

/-- **`ψ_{11a}` is constant modulo `t` iff `t ∣ #E(ℚ)_tors = 5`.** -/
theorem torsion_precision11 (t : ℤ) :
    (∃ c, ∀ i, t ∣ psiE11 i - c) ↔
      t ∣ (Nat.card (AddCommGroup.torsion (curve11_0.baseChange ℚ).toAffine.Point) : ℤ) := by
  rw [exists_const_dvd_iff psiE11 0, card_torsion11,
    show Finset.univ.gcd (fun i ↦ psiE11 i - psiE11 0) = 5 by decide +kernel]
  rfl

theorem card_torsion11_dvd_num :
    (Nat.card (AddCommGroup.torsion (curve11_0.baseChange ℚ).toAffine.Point) : ℤ) ∣
      (((11 : ℚ) - 1) / 12).num := by
  rw [card_torsion11]
  decide +kernel

end Level11

/-! ## Level 17: `17a1`, `#E(ℚ)_tors = 4` -/

section Level17
open TauTrack.TernarySplit.Q17

/-- The corpus eigenvector `φ = w·ψ` of `17a1`, as integers: `(3, −1)`. -/
def psiE17 : Fin 2 → ℤ := fun j ↦ (w17 j : ℤ) * psi17_0 j

theorem phi17_0_eq (j : Fin 2) : phi17_0 j = (psiE17 j : ℚ) := by
  simp [phi17_0, psiE17]

theorem card_torsion17 :
    Nat.card (AddCommGroup.torsion (curve17_0.baseChange ℚ).toAffine.Point) = 4 :=
  TauTrack.GenusOneBSD.card_torsion_E17Q

/-- **`ψ_{17a}` is constant modulo `t` iff `t ∣ #E(ℚ)_tors = 4`.** -/
theorem torsion_precision17 (t : ℤ) :
    (∃ c, ∀ i, t ∣ psiE17 i - c) ↔
      t ∣ (Nat.card (AddCommGroup.torsion (curve17_0.baseChange ℚ).toAffine.Point) : ℤ) := by
  rw [exists_const_dvd_iff psiE17 0, card_torsion17,
    show Finset.univ.gcd (fun i ↦ psiE17 i - psiE17 0) = 4 by decide +kernel]
  rfl

theorem card_torsion17_dvd_num :
    (Nat.card (AddCommGroup.torsion (curve17_0.baseChange ℚ).toAffine.Point) : ℤ) ∣
      (((17 : ℚ) - 1) / 12).num := by
  rw [card_torsion17]
  decide +kernel

end Level17

/-! ## Level 19: `19a1`, `#E(ℚ)_tors = 3` -/

section Level19
open TauTrack.TernarySplit.Q19

/-- The corpus eigenvector `φ = w·ψ` of `19a1`, as integers: `(2, −1)`. -/
def psiE19 : Fin 2 → ℤ := fun j ↦ (w19 j : ℤ) * psi19_0 j

theorem phi19_0_eq (j : Fin 2) : phi19_0 j = (psiE19 j : ℚ) := by
  simp [phi19_0, psiE19]

theorem card_torsion19 :
    Nat.card (AddCommGroup.torsion (curve19_0.baseChange ℚ).toAffine.Point) = 3 :=
  TauTrack.GenusOneBSD.card_torsion_E19Q

/-- **`ψ_{19a}` is constant modulo `t` iff `t ∣ #E(ℚ)_tors = 3`.** -/
theorem torsion_precision19 (t : ℤ) :
    (∃ c, ∀ i, t ∣ psiE19 i - c) ↔
      t ∣ (Nat.card (AddCommGroup.torsion (curve19_0.baseChange ℚ).toAffine.Point) : ℤ) := by
  rw [exists_const_dvd_iff psiE19 0, card_torsion19,
    show Finset.univ.gcd (fun i ↦ psiE19 i - psiE19 0) = 3 by decide +kernel]
  rfl

theorem card_torsion19_dvd_num :
    (Nat.card (AddCommGroup.torsion (curve19_0.baseChange ℚ).toAffine.Point) : ℤ) ∣
      (((19 : ℚ) - 1) / 12).num := by
  rw [card_torsion19]
  decide +kernel

end Level19

/-! ## Level 73: `73a1`, `#E(ℚ)_tors = 2` -/

section Level73
open TauTrack.TernarySplit.Q73

/-- The corpus eigenvector `φ = w·ψ` of `73a1`, as integers. -/
def psiE73 : Fin 6 → ℤ := fun j ↦ (w73 j : ℤ) * psi73_0 j

theorem phi73_0_eq (j : Fin 6) : phi73_0 j = (psiE73 j : ℚ) := by
  simp [phi73_0, psiE73]

theorem card_torsion73 :
    Nat.card (AddCommGroup.torsion (curve73_0.baseChange ℚ).toAffine.Point) = 2 :=
  TauTrack.Level73.card_torsion_E73Q

/-- **`ψ_{73a}` is constant modulo `t` iff `t ∣ #E(ℚ)_tors = 2`.** -/
theorem torsion_precision73 (t : ℤ) :
    (∃ c, ∀ i, t ∣ psiE73 i - c) ↔
      t ∣ (Nat.card (AddCommGroup.torsion (curve73_0.baseChange ℚ).toAffine.Point) : ℤ) := by
  rw [exists_const_dvd_iff psiE73 0, card_torsion73,
    show Finset.univ.gcd (fun i ↦ psiE73 i - psiE73 0) = 2 by decide +kernel]
  rfl

theorem card_torsion73_dvd_num :
    (Nat.card (AddCommGroup.torsion (curve73_0.baseChange ℚ).toAffine.Point) : ℤ) ∣
      (((73 : ℚ) - 1) / 12).num := by
  rw [card_torsion73]
  decide +kernel

end Level73

/-! ## Level 89: `[1, 1, 0, −1, 0]`, `#E(ℚ)_tors = 2` -/

section Level89
open TauTrack.TernarySplit.Q89

/-- The corpus eigenvector `φ = w·ψ` of `[1, 1, 0, −1, 0]`, as integers. -/
def psiE89 : Fin 8 → ℤ := fun j ↦ (w89 j : ℤ) * psi89_0 j

theorem phi89_0_eq (j : Fin 8) : phi89_0 j = (psiE89 j : ℚ) := by
  simp [phi89_0, psiE89]

/-- `[1, 1, 0, −1, 0]` is the Neumann–Setzer curve `nsE2 1` (`89 = 5² + 64`). -/
theorem card_torsion89 :
    Nat.card (AddCommGroup.torsion (curve89_0.baseChange ℚ).toAffine.Point) = 2 :=
  TauTrack.NeumannSetzer.card_torsion_nsE2 (k := 1) (N := 89) (by norm_num) (by norm_num)

/-- **`ψ_{89}` is constant modulo `t` iff `t ∣ #E(ℚ)_tors = 2`.** -/
theorem torsion_precision89 (t : ℤ) :
    (∃ c, ∀ i, t ∣ psiE89 i - c) ↔
      t ∣ (Nat.card (AddCommGroup.torsion (curve89_0.baseChange ℚ).toAffine.Point) : ℤ) := by
  rw [exists_const_dvd_iff psiE89 0, card_torsion89,
    show Finset.univ.gcd (fun i ↦ psiE89 i - psiE89 0) = 2 by decide +kernel]
  rfl

theorem card_torsion89_dvd_num :
    (Nat.card (AddCommGroup.torsion (curve89_0.baseChange ℚ).toAffine.Point) : ℤ) ∣
      (((89 : ℚ) - 1) / 12).num := by
  rw [card_torsion89]
  decide +kernel

end Level89

/-! ## Level 113: `113a2 = [1, 1, 1, −2, −2]`, `#E(ℚ)_tors = 2` -/

section Level113
open TauTrack.TernarySplit.Q113

/-- The corpus eigenvector `φ = w·ψ` of `[1, 1, 1, −2, −2]`, as integers. -/
def psiE113 : Fin 10 → ℤ := fun j ↦ (w113 j : ℤ) * psi113_0 j

theorem phi113_0_eq (j : Fin 10) : phi113_0 j = (psiE113 j : ℚ) := by
  simp [phi113_0, psiE113]

instance isElliptic_curve113_0 : (curve113_0.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact IsUnit.mk0 _ (by norm_num)

theorem curve113_0_equation_iff (q : ℕ) (x y : ZMod q) :
    (curve113_0.map (Int.castRingHom (ZMod q))).toAffine.Equation x y ↔
      y ^ 2 + x * y + y = x ^ 3 + x ^ 2 - 2 * x - 2 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `#E(𝔽₃) = 2`. -/
theorem card_point_curve113_0_zmod_three :
    Nat.card (curve113_0.map (Int.castRingHom (ZMod 3))).toAffine.Point = 2 := by
  have hcount : Nat.card (curve113_0.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 //
        xy.2 ^ 2 + xy.1 * xy.2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 2 * xy.1 - 2} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : (curve113_0.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        curve113_0_equation_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

theorem nonsingular_T113 : (curve113_0.baseChange ℚ).toAffine.Nonsingular (-1) 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp [WeierstrassCurve.baseChange]
  norm_num

/-- **The rational 2-torsion point `(−1, 0)` of `113a2`.** -/
def T113 : (curve113_0.baseChange ℚ).toAffine.Point := .some (-1) 0 nonsingular_T113

theorem two_nsmul_T113 : 2 • T113 = 0 := by
  rw [two_nsmul, T113, Affine.Point.add_self_of_Y_eq]
  simp [Affine.negY, WeierstrassCurve.baseChange]

theorem addOrderOf_T113 : addOrderOf T113 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact addOrderOf_eq_prime two_nsmul_T113 (Affine.Point.some_ne_zero _)

/-- **`#113a2(ℚ)_tors = 2`**: the torsion divides `#E(𝔽₃) = 2`, and `(−1, 0)` has order `2`. -/
theorem card_torsion113 :
    Nat.card (AddCommGroup.torsion (curve113_0.baseChange ℚ).toAffine.Point) = 2 := by
  have hdvd : Nat.card (AddCommGroup.torsion (curve113_0.baseChange ℚ).toAffine.Point) ∣ 2 := by
    rw [← card_point_curve113_0_zmod_three]
    exact TauTrack.GenusOneBSD.card_torsion_dvd_card_zmod curve113_0 (q := 3) (by norm_num)
      (by norm_num) (by rw [Δ_curve113_0]; norm_num)
  have hmem : T113 ∈ AddCommGroup.torsion (curve113_0.baseChange ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr (addOrderOf_pos_iff.mp (by rw [addOrderOf_T113]; norm_num))
  have h2dvd : 2 ∣ Nat.card (AddCommGroup.torsion (curve113_0.baseChange ℚ).toAffine.Point) := by
    have h := addOrderOf_dvd_natCard
      (⟨T113, hmem⟩ : AddCommGroup.torsion (curve113_0.baseChange ℚ).toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe, addOrderOf_T113] at h
  exact Nat.dvd_antisymm hdvd h2dvd

/-- **`ψ_{113}` is constant modulo `t` iff `t ∣ #E(ℚ)_tors = 2`.** -/
theorem torsion_precision113 (t : ℤ) :
    (∃ c, ∀ i, t ∣ psiE113 i - c) ↔
      t ∣ (Nat.card (AddCommGroup.torsion (curve113_0.baseChange ℚ).toAffine.Point) : ℤ) := by
  rw [exists_const_dvd_iff psiE113 0, card_torsion113,
    show Finset.univ.gcd (fun i ↦ psiE113 i - psiE113 0) = 2 by decide +kernel]
  rfl

theorem card_torsion113_dvd_num :
    (Nat.card (AddCommGroup.torsion (curve113_0.baseChange ℚ).toAffine.Point) : ℤ) ∣
      (((113 : ℚ) - 1) / 12).num := by
  rw [card_torsion113]
  decide +kernel

end Level113

end TauTrack.Corners.Trace
