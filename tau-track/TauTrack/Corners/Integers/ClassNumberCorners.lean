import TauTrack.MassFormula.UniformLevels
import TauTrack.Corners.Integers.GenusCorners
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Prime

/-!
# The class number of `B_{p,∞}` as mass plus corner defects

Let `O` be a maximal order of the definite quaternion algebra `B_{p,∞}` ramified at `p` and `∞`,
with left ideal classes `I_1, …, I_h` and right orders `O_i`. Write `w_i = #O_i^× / 2`.
Eichler's mass formula is `∑ 1/#O_i^× = (p − 1)/24` (the normalisation of `MassFormula`), that
is `∑ 1/w_i = (p − 1)/12`. **This file uses the second normalisation**: the volume is
`∑ 1/w_i = (p − 1)/12`, the weights are `1/w_i`, and a class of weight `1/w` carries the defect
`1 − 1/w`. The class number is the number of classes, so it is the volume plus the defects:

`h = (p − 1)/12 + ∑_i (1 − 1/w_i)`.

For `p ≥ 5` the only weights are `w = 1, 2, 3`. A class with `w = 2` contains `ℤ[i]` (the square
corner, `D = −4`) and one with `w = 3` contains `ℤ[ρ]` (the hexagonal corner, `D = −3`). They
carry the defects `1/2` and `2/3`, the same numbers as the cone defects `1 − 1/2` and `1 − 1/3`
of the elliptic points in Gauss–Bonnet.

## Main results

* `ClassList.sum_inv_w`: the mass `∑ 1/w_i = (p − 1)/12`, from `ClassList.mass`.
* `ClassList.card_leftClass_eq_mass_add_defect`: **`h = (p − 1)/12 + ∑ (1 − 1/w_i)`** for every
  class list of `B_{p,∞}` at every prime, from `ClassList.complete_unconditional`;
  `ClassList.card_leftClass_eq_mass_add_defect'` is the same over the classes themselves, with
  `w = #O_R(I)^×/2`.
* `ClassList.card_leftClass_sub_genus`: for every prime `p ≥ 5` and every class list,
  `h − (g(X₀(p)) + 1) = ∑ (1 − 1/w_i) − (½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)])`. So `h = g + 1`
  exactly when the defects of the classes match the corners that do not split in `X₀(p)`.
* `ClassList.corner_counts_mod`: for every prime `p ≥ 5` and every class list with all
  `w_i ∈ {1, 2, 3}`, the mass formula alone forces `#{w = 2} ≡ [p ≡ 3 (4)] (mod 2)` and
  `#{w = 3} ≡ [p ≡ 2 (3)] (mod 3)`.
* `CornerW`, `ClassList.corner_package`: under the corner data (all `w_i ∈ {1, 2, 3}`, exactly
  `[p ≡ 3 (4)]` classes with `w = 2` and `[p ≡ 2 (3)]` with `w = 3`; decidable from the list):
  `h = (p − 1)/12 + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)]`, the number of classes with `#O^× = 4` is
  `[p ≡ 3 (4)]`, the number with `#O^× = 6` is `[p ≡ 2 (3)]`, and `h = g(X₀(p)) + 1`.
* `corners{p}` for the thirteen `MassFormula` levels
  `p = 11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197`: the four statements with the
  numbers evaluated.
* `card_leftClass_eleven_eq_finrank_modularForm`: at `p = 11`,
  `h = dim M₂(Γ₀(11)) = dim S₂(Γ₀(11)) + 1 = 2`.

## References

* M. Eichler, *Über die Idealklassenzahl total definiter Quaternionenalgebren*, Math. Z. 43
  (1938); *Zur Zahlentheorie der Quaternionen-Algebren*, J. reine angew. Math. 195 (1955).
* M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*, Abh. Math. Sem.
  Hamburg 14 (1941) (`h` = the number of supersingular `j`).
* B. Gross, *Heights and the special values of L-series*, CMS Conf. Proc. 7 (1987), §1.
* J. Voight, *Quaternion Algebras*, ch. 25 and 30.

No novelty is claimed.
-/

noncomputable section

open Quaternion TauCeti TauCeti.RiemannSurface CongruenceSubgroup
open scoped MatrixGroups

namespace TauTrack.Corners.Integers

open TauTrack.MassFormula TauTrack.TernarySplit

variable {c₁ c₃ : ℚ} {p h : ℕ} [NeZero h]

namespace ClassList

variable (C : TauTrack.MassFormula.ClassList p c₁ c₃ h)

/-- **Eichler's mass in the normalisation `w = #O^×/2`**: `∑ 1/w_i = (p − 1)/12`. -/
theorem sum_inv_w [NeZero p] : ∑ j, (1 : ℚ) / C.w j = ((p : ℚ) - 1) / 12 := by
  have hm := C.mass
  simp only [C.card_units] at hm
  push_cast at hm
  have e : ∑ j, (1 : ℚ) / C.w j = 2 * ∑ j, (1 : ℚ) / (2 * C.w j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [e, hm]
  ring

/-- **The class number is the mass plus the corner defects**, for every class list of `B_{p,∞}`:
`h = (p − 1)/12 + ∑ (1 − 1/w_i)`. -/
theorem card_leftClass_eq_mass_add_defect :
    (Nat.card (LeftClass (C.O 0)) : ℚ) = ((p : ℚ) - 1) / 12 + ∑ j, (1 - 1 / (C.w j : ℚ)) := by
  have : NeZero p := ⟨(C.glue 0 0).hq.ne_zero⟩
  rw [C.complete_unconditional.1, Finset.sum_sub_distrib, sum_inv_w C]
  simp

/-- **The same over the classes**: `h = (p − 1)/12 + ∑ᶠ_{[I]} (1 − 1/w(I))`, with
`w(I) = #O_R(I)^×/2`. -/
theorem card_leftClass_eq_mass_add_defect' :
    (Nat.card (LeftClass (C.O 0)) : ℚ) =
      ((p : ℚ) - 1) / 12 + ∑ᶠ c : LeftClass (C.O 0), (1 - 2 / (c.unitCount : ℚ)) := by
  rw [card_leftClass_eq_mass_add_defect C,
    ← finsum_comp_equiv (C.classEquiv C.classOf_surjective_unconditional),
    finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  show (1 : ℚ) - 1 / C.w j = 1 - 2 / ((C.classOf j).unitCount : ℚ)
  rw [C.unitCount_classOf, C.card_units]
  push_cast
  have hw : (C.w j : ℚ) ≠ 0 := by exact_mod_cast (C.w_pos j).ne'
  field_simp

/-- **Class number against genus, at every prime `p ≥ 5`.**
`h − (g(X₀(p)) + 1) = ∑ (1 − 1/w_i) − (½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)])`. The second bracket is the
defect of the corners that do not split in `X₀(p)`. -/
theorem card_leftClass_sub_genus [Fact p.Prime] (h5 : 5 ≤ p) :
    (Nat.card (LeftClass (C.O 0)) : ℚ) - (RiemannSurface.genus (X0 p) + 1) =
      ∑ j, (1 - 1 / (C.w j : ℚ)) -
        ((1 / 2) * (if p % 4 = 3 then 1 else 0) + (2 / 3) * (if p % 3 = 2 then 1 else 0)) := by
  rw [card_leftClass_eq_mass_add_defect C, genus_X0_prime_of_five_le p h5]
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4 <;>
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h3' | h3' <;>
    simp only [h4, h3', show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 2 by decide,
      ite_true, ite_false] <;> ring

/-- **The mass forces the corners modulo their orders.** For a prime `p ≥ 5` and a class list
whose weights are all `1`, `2` or `3`, `12 h = p − 1 + 6 #{w = 2} + 8 #{w = 3}`; hence
`#{w = 2} ≡ [p ≡ 3 (4)] (mod 2)` and `#{w = 3} ≡ [p ≡ 2 (3)] (mod 3)`. -/
theorem corner_counts_mod [Fact p.Prime] (h5 : 5 ≤ p)
    (hw : ∀ j, C.w j = 1 ∨ C.w j = 2 ∨ C.w j = 3) :
    (Finset.univ.filter fun j ↦ C.w j = 2).card % 2 = (if p % 4 = 3 then 1 else 0) ∧
      (Finset.univ.filter fun j ↦ C.w j = 3).card % 3 = (if p % 3 = 2 then 1 else 0) := by
  have hdef := card_leftClass_eq_mass_add_defect C
  have hsplit : ∑ j, (1 - 1 / (C.w j : ℚ)) =
      (1 / 2) * ((Finset.univ.filter fun j ↦ C.w j = 2).card : ℚ) +
        (2 / 3) * ((Finset.univ.filter fun j ↦ C.w j = 3).card : ℚ) := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hw j with h | h | h <;> simp [h] <;> norm_num
  rw [hsplit] at hdef
  set a := (Finset.univ.filter fun j ↦ C.w j = 2).card
  set b := (Finset.univ.filter fun j ↦ C.w j = 3).card
  have key : (12 * Nat.card (LeftClass (C.O 0)) : ℤ) = p - 1 + 6 * a + 8 * b := by
    have : ((12 * Nat.card (LeftClass (C.O 0)) : ℤ) : ℚ) = ((p - 1 + 6 * a + 8 * b : ℤ) : ℚ) := by
      push_cast
      rw [hdef]
      ring
    exact_mod_cast this
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  constructor <;> split_ifs <;> omega

end ClassList

/-- **The corner data of a list of weights at `p`**: every weight is `1`, `2` or `3`, exactly
`[p ≡ 3 (4)]` of them are `2` (the square corner) and exactly `[p ≡ 2 (3)]` are `3` (the
hexagonal corner). For a given list this is a finite check. -/
def CornerW (p h : ℕ) (w : Fin h → ℕ) : Prop :=
  (∀ j, w j = 1 ∨ w j = 2 ∨ w j = 3) ∧
    (Finset.univ.filter fun j ↦ w j = 2).card = (if p % 4 = 3 then 1 else 0) ∧
    (Finset.univ.filter fun j ↦ w j = 3).card = (if p % 3 = 2 then 1 else 0)

instance (p h : ℕ) (w : Fin h → ℕ) : Decidable (CornerW p h w) := by
  unfold CornerW
  infer_instance

namespace ClassList

variable (C : TauTrack.MassFormula.ClassList p c₁ c₃ h)

theorem natCard_unitCount_eq (hsurj : Function.Surjective C.classOf) (m : ℕ) :
    Nat.card {c : LeftClass (C.O 0) // c.unitCount = 2 * m} =
      (Finset.univ.filter fun j ↦ C.w j = m).card := by
  rw [← Nat.card_congr ((C.classEquiv hsurj).subtypeEquiv (p := fun j ↦ C.w j = m)
    (q := fun c ↦ c.unitCount = 2 * m) fun j ↦ ?_)]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · show C.w j = m ↔ (C.classOf j).unitCount = 2 * m
    rw [C.unitCount_classOf, C.card_units]
    omega

/-- **The corner package.** Under the corner data, at a prime `p ≥ 5`:
1. `h = (p − 1)/12 + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)]`;
2. the classes with `#O_R(I)^× = 4` (the square corner) number `[p ≡ 3 (4)]`;
3. the classes with `#O_R(I)^× = 6` (the hexagonal corner) number `[p ≡ 2 (3)]`;
4. `h = g(X₀(p)) + 1`. -/
theorem corner_package [Fact p.Prime] (h5 : 5 ≤ p) (hw : CornerW p h C.w) :
    (Nat.card (LeftClass (C.O 0)) : ℚ) = ((p : ℚ) - 1) / 12 +
        (1 / 2) * (if p % 4 = 3 then 1 else 0) + (2 / 3) * (if p % 3 = 2 then 1 else 0) ∧
      Nat.card {c : LeftClass (C.O 0) // c.unitCount = 4} = (if p % 4 = 3 then 1 else 0) ∧
      Nat.card {c : LeftClass (C.O 0) // c.unitCount = 6} = (if p % 3 = 2 then 1 else 0) ∧
      Nat.card (LeftClass (C.O 0)) = RiemannSurface.genus (X0 p) + 1 := by
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hsplit : ∑ j, (1 - 1 / (C.w j : ℚ)) =
      (1 / 2) * ((Finset.univ.filter fun j ↦ C.w j = 2).card : ℚ) +
        (2 / 3) * ((Finset.univ.filter fun j ↦ C.w j = 3).card : ℚ) := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hw1 j with h | h | h <;> simp [h] <;> norm_num
  have hcard := card_leftClass_eq_mass_add_defect C
  rw [hsplit, hw2, hw3] at hcard
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcard]
    split_ifs <;> push_cast <;> ring
  · rw [show (4 : ℕ) = 2 * 2 from rfl, natCard_unitCount_eq C C.classOf_surjective_unconditional,
      hw2]
  · rw [show (6 : ℕ) = 2 * 3 from rfl, natCard_unitCount_eq C C.classOf_surjective_unconditional,
      hw3]
  · have hsub := card_leftClass_sub_genus C h5
    rw [hsplit, hw2, hw3] at hsub
    have : (Nat.card (LeftClass (C.O 0)) : ℚ) = (RiemannSurface.genus (X0 p) : ℚ) + 1 := by
      split_ifs at hsub <;> push_cast at hsub <;> linarith
    exact_mod_cast this

end ClassList

/-! ### The thirteen levels

At each level the corner data is a finite check on the weights of `TernarySplit`. -/

theorem cornerW11 : CornerW 11 2 Level11.classList11.w :=
  (by decide : CornerW 11 2 Q11.w11)

/-- **Level 11** (`11 ≡ 3 (mod 4)`, `11 ≡ 2 (mod 3)`): `h = 2 = (11 − 1)/12 + 1/2 + 2/3`, with 1 class of `#O^× = 4` and 1 of `#O^× = 6`, and `h = g(X₀(11)) + 1`. -/
theorem corners11 :
    (Nat.card (LeftClass (Q11.order11 0)) : ℚ) = ((11 : ℚ) - 1) / 12 + 1 / 2 + 2 / 3 ∧
      Nat.card {c : LeftClass (Q11.order11 0) // c.unitCount = 4} = 1 ∧
      Nat.card {c : LeftClass (Q11.order11 0) // c.unitCount = 6} = 1 ∧
      Nat.card (LeftClass (Q11.order11 0)) = RiemannSurface.genus (X0 11) + 1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level11.classList11 (by norm_num) cornerW11
  norm_num at h ⊢
  exact h

theorem cornerW17 : CornerW 17 2 Level17.classList17.w :=
  (by decide : CornerW 17 2 Q17.w17)

/-- **Level 17** (`17 ≡ 1 (mod 4)`, `17 ≡ 2 (mod 3)`): `h = 2 = (17 − 1)/12 + 2/3`, with 0 class of `#O^× = 4` and 1 of `#O^× = 6`, and `h = g(X₀(17)) + 1`. -/
theorem corners17 :
    (Nat.card (LeftClass (Q17.order17 0)) : ℚ) = ((17 : ℚ) - 1) / 12 + 2 / 3 ∧
      Nat.card {c : LeftClass (Q17.order17 0) // c.unitCount = 4} = 0 ∧
      Nat.card {c : LeftClass (Q17.order17 0) // c.unitCount = 6} = 1 ∧
      Nat.card (LeftClass (Q17.order17 0)) = RiemannSurface.genus (X0 17) + 1 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level17.classList17 (by norm_num) cornerW17
  norm_num at h ⊢
  exact h

theorem cornerW19 : CornerW 19 2 Level19.classList19.w :=
  (by decide : CornerW 19 2 Q19.w19)

/-- **Level 19** (`19 ≡ 3 (mod 4)`, `19 ≡ 1 (mod 3)`): `h = 2 = (19 − 1)/12 + 1/2`, with 1 class of `#O^× = 4` and 0 of `#O^× = 6`, and `h = g(X₀(19)) + 1`. -/
theorem corners19 :
    (Nat.card (LeftClass (Q19.order19 0)) : ℚ) = ((19 : ℚ) - 1) / 12 + 1 / 2 ∧
      Nat.card {c : LeftClass (Q19.order19 0) // c.unitCount = 4} = 1 ∧
      Nat.card {c : LeftClass (Q19.order19 0) // c.unitCount = 6} = 0 ∧
      Nat.card (LeftClass (Q19.order19 0)) = RiemannSurface.genus (X0 19) + 1 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level19.classList19 (by norm_num) cornerW19
  norm_num at h ⊢
  exact h

theorem cornerW43 : CornerW 43 4 Level43.classList43.w :=
  (by decide : CornerW 43 4 Q43.w43)

/-- **Level 43** (`43 ≡ 3 (mod 4)`, `43 ≡ 1 (mod 3)`): `h = 4 = (43 − 1)/12 + 1/2`, with 1 class of `#O^× = 4` and 0 of `#O^× = 6`, and `h = g(X₀(43)) + 1`. -/
theorem corners43 :
    (Nat.card (LeftClass (Q43.order43 0)) : ℚ) = ((43 : ℚ) - 1) / 12 + 1 / 2 ∧
      Nat.card {c : LeftClass (Q43.order43 0) // c.unitCount = 4} = 1 ∧
      Nat.card {c : LeftClass (Q43.order43 0) // c.unitCount = 6} = 0 ∧
      Nat.card (LeftClass (Q43.order43 0)) = RiemannSurface.genus (X0 43) + 1 := by
  have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level43.classList43 (by norm_num) cornerW43
  norm_num at h ⊢
  exact h

theorem cornerW53 : CornerW 53 5 Level53.classList53.w :=
  (by decide : CornerW 53 5 Q53.w53)

/-- **Level 53** (`53 ≡ 1 (mod 4)`, `53 ≡ 2 (mod 3)`): `h = 5 = (53 − 1)/12 + 2/3`, with 0 class of `#O^× = 4` and 1 of `#O^× = 6`, and `h = g(X₀(53)) + 1`. -/
theorem corners53 :
    (Nat.card (LeftClass (Q53.order53 0)) : ℚ) = ((53 : ℚ) - 1) / 12 + 2 / 3 ∧
      Nat.card {c : LeftClass (Q53.order53 0) // c.unitCount = 4} = 0 ∧
      Nat.card {c : LeftClass (Q53.order53 0) // c.unitCount = 6} = 1 ∧
      Nat.card (LeftClass (Q53.order53 0)) = RiemannSurface.genus (X0 53) + 1 := by
  have : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level53.classList53 (by norm_num) cornerW53
  norm_num at h ⊢
  exact h

theorem cornerW61 : CornerW 61 5 Level61.classList61.w :=
  (by decide : CornerW 61 5 Q61.w61)

/-- **Level 61** (`61 ≡ 1 (mod 4)`, `61 ≡ 1 (mod 3)`): `h = 5 = (61 − 1)/12`, with 0 class of `#O^× = 4` and 0 of `#O^× = 6`, and `h = g(X₀(61)) + 1`. -/
theorem corners61 :
    (Nat.card (LeftClass (Q61.order61 0)) : ℚ) = ((61 : ℚ) - 1) / 12 ∧
      Nat.card {c : LeftClass (Q61.order61 0) // c.unitCount = 4} = 0 ∧
      Nat.card {c : LeftClass (Q61.order61 0) // c.unitCount = 6} = 0 ∧
      Nat.card (LeftClass (Q61.order61 0)) = RiemannSurface.genus (X0 61) + 1 := by
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level61.classList61 (by norm_num) cornerW61
  norm_num at h ⊢
  exact h

theorem cornerW67 : CornerW 67 6 Level67.classList67.w :=
  (by decide : CornerW 67 6 Q67.w67)

/-- **Level 67** (`67 ≡ 3 (mod 4)`, `67 ≡ 1 (mod 3)`): `h = 6 = (67 − 1)/12 + 1/2`, with 1 class of `#O^× = 4` and 0 of `#O^× = 6`, and `h = g(X₀(67)) + 1`. -/
theorem corners67 :
    (Nat.card (LeftClass (Q67.order67 0)) : ℚ) = ((67 : ℚ) - 1) / 12 + 1 / 2 ∧
      Nat.card {c : LeftClass (Q67.order67 0) // c.unitCount = 4} = 1 ∧
      Nat.card {c : LeftClass (Q67.order67 0) // c.unitCount = 6} = 0 ∧
      Nat.card (LeftClass (Q67.order67 0)) = RiemannSurface.genus (X0 67) + 1 := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level67.classList67 (by norm_num) cornerW67
  norm_num at h ⊢
  exact h

theorem cornerW73 : CornerW 73 6 Level73.classList73.w :=
  (by decide : CornerW 73 6 Q73.w73)

/-- **Level 73** (`73 ≡ 1 (mod 4)`, `73 ≡ 1 (mod 3)`): `h = 6 = (73 − 1)/12`, with 0 class of `#O^× = 4` and 0 of `#O^× = 6`, and `h = g(X₀(73)) + 1`. -/
theorem corners73 :
    (Nat.card (LeftClass (Q73.order73 0)) : ℚ) = ((73 : ℚ) - 1) / 12 ∧
      Nat.card {c : LeftClass (Q73.order73 0) // c.unitCount = 4} = 0 ∧
      Nat.card {c : LeftClass (Q73.order73 0) // c.unitCount = 6} = 0 ∧
      Nat.card (LeftClass (Q73.order73 0)) = RiemannSurface.genus (X0 73) + 1 := by
  have : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level73.classList73 (by norm_num) cornerW73
  norm_num at h ⊢
  exact h

theorem cornerW89 : CornerW 89 8 Level89.classList89.w :=
  (by decide : CornerW 89 8 Q89.w89)

/-- **Level 89** (`89 ≡ 1 (mod 4)`, `89 ≡ 2 (mod 3)`): `h = 8 = (89 − 1)/12 + 2/3`, with 0 class of `#O^× = 4` and 1 of `#O^× = 6`, and `h = g(X₀(89)) + 1`. -/
theorem corners89 :
    (Nat.card (LeftClass (Q89.order89 0)) : ℚ) = ((89 : ℚ) - 1) / 12 + 2 / 3 ∧
      Nat.card {c : LeftClass (Q89.order89 0) // c.unitCount = 4} = 0 ∧
      Nat.card {c : LeftClass (Q89.order89 0) // c.unitCount = 6} = 1 ∧
      Nat.card (LeftClass (Q89.order89 0)) = RiemannSurface.genus (X0 89) + 1 := by
  have : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level89.classList89 (by norm_num) cornerW89
  norm_num at h ⊢
  exact h

theorem cornerW109 : CornerW 109 9 Level109.classList109.w :=
  (by decide : CornerW 109 9 Q109.w109)

/-- **Level 109** (`109 ≡ 1 (mod 4)`, `109 ≡ 1 (mod 3)`): `h = 9 = (109 − 1)/12`, with 0 class of `#O^× = 4` and 0 of `#O^× = 6`, and `h = g(X₀(109)) + 1`. -/
theorem corners109 :
    (Nat.card (LeftClass (Q109.order109 0)) : ℚ) = ((109 : ℚ) - 1) / 12 ∧
      Nat.card {c : LeftClass (Q109.order109 0) // c.unitCount = 4} = 0 ∧
      Nat.card {c : LeftClass (Q109.order109 0) // c.unitCount = 6} = 0 ∧
      Nat.card (LeftClass (Q109.order109 0)) = RiemannSurface.genus (X0 109) + 1 := by
  have : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level109.classList109 (by norm_num) cornerW109
  norm_num at h ⊢
  exact h

theorem cornerW113 : CornerW 113 10 Level113.classList113.w :=
  (by decide : CornerW 113 10 Q113.w113)

/-- **Level 113** (`113 ≡ 1 (mod 4)`, `113 ≡ 2 (mod 3)`): `h = 10 = (113 − 1)/12 + 2/3`, with 0 class of `#O^× = 4` and 1 of `#O^× = 6`, and `h = g(X₀(113)) + 1`. -/
theorem corners113 :
    (Nat.card (LeftClass (Q113.order113 0)) : ℚ) = ((113 : ℚ) - 1) / 12 + 2 / 3 ∧
      Nat.card {c : LeftClass (Q113.order113 0) // c.unitCount = 4} = 0 ∧
      Nat.card {c : LeftClass (Q113.order113 0) // c.unitCount = 6} = 1 ∧
      Nat.card (LeftClass (Q113.order113 0)) = RiemannSurface.genus (X0 113) + 1 := by
  have : Fact (Nat.Prime 113) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level113.classList113 (by norm_num) cornerW113
  norm_num at h ⊢
  exact h

theorem cornerW163 : CornerW 163 14 Level163.classList163.w :=
  (by decide : CornerW 163 14 Q163.w163)

/-- **Level 163** (`163 ≡ 3 (mod 4)`, `163 ≡ 1 (mod 3)`): `h = 14 = (163 − 1)/12 + 1/2`, with 1 class of `#O^× = 4` and 0 of `#O^× = 6`, and `h = g(X₀(163)) + 1`. -/
theorem corners163 :
    (Nat.card (LeftClass (Q163.order163 0)) : ℚ) = ((163 : ℚ) - 1) / 12 + 1 / 2 ∧
      Nat.card {c : LeftClass (Q163.order163 0) // c.unitCount = 4} = 1 ∧
      Nat.card {c : LeftClass (Q163.order163 0) // c.unitCount = 6} = 0 ∧
      Nat.card (LeftClass (Q163.order163 0)) = RiemannSurface.genus (X0 163) + 1 := by
  have : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level163.classList163 (by norm_num) cornerW163
  norm_num at h ⊢
  exact h

theorem cornerW197 : CornerW 197 17 Level197.classList197.w :=
  (by decide : CornerW 197 17 Q197.w197)

/-- **Level 197** (`197 ≡ 1 (mod 4)`, `197 ≡ 2 (mod 3)`): `h = 17 = (197 − 1)/12 + 2/3`, with 0 class of `#O^× = 4` and 1 of `#O^× = 6`, and `h = g(X₀(197)) + 1`. -/
theorem corners197 :
    (Nat.card (LeftClass (Q197.order197 0)) : ℚ) = ((197 : ℚ) - 1) / 12 + 2 / 3 ∧
      Nat.card {c : LeftClass (Q197.order197 0) // c.unitCount = 4} = 0 ∧
      Nat.card {c : LeftClass (Q197.order197 0) // c.unitCount = 6} = 1 ∧
      Nat.card (LeftClass (Q197.order197 0)) = RiemannSurface.genus (X0 197) + 1 := by
  have : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  have h := ClassList.corner_package Level197.classList197 (by norm_num) cornerW197
  norm_num at h ⊢
  exact h

/-- **At level `11`, `h = dim M₂(Γ₀(11)) = dim S₂(Γ₀(11)) + 1`**: the two left ideal classes of
`B_{11,∞}` match the weight-two modular forms of level `11`, the Eisenstein series and the form of
`11a` (Eichler's basis problem, here as a count). -/
theorem card_leftClass_eleven_eq_finrank_modularForm :
    Nat.card (LeftClass (Q11.order11 0)) =
      Module.finrank ℂ (ModularForm ((Gamma0 11).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [ModularForm.finrank_weight_two_Gamma0_prime 11, (corners11).2.2.2,
    genus_X0_eleven_eq_finrank_cuspForm]

end TauTrack.Corners.Integers
