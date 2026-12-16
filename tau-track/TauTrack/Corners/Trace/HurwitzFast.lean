/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Trace.Shapes

/-!
# Hurwitz class numbers by a short enumeration

TauCeti defines `hurwitzClassNumber D` through `reducedForms D`, a filter of the box
`1 ≤ a ≤ √(D/3)`, `|b| ≤ √(D/3)`, `1 ≤ c ≤ D/3`: about `(D/3)²` triples. For the kernel this is
too slow beyond `D ≈ 100`. Here the reduced forms are listed by `(a, b)` alone, with
`c = (b² + D)/(4a)` forced by the discriminant: about `D/3` pairs.

* `redList D`: the forms `⟨a, b, (b² + D)/(4a)⟩` with `1 ≤ a ≤ √(D/3)`, `|b| ≤ a`, `4a ∣ b² + D`,
  that are reduced.
* `mem_redList`: **for `D ≠ 0`, `redList D` has exactly the elements of `reducedForms D`**;
  `nodup_redList`: no repetitions.
* `hurwitzClassNumber_eq_fastH`: **`H(D) = fastH D`**, the weighted count over `redList D`;
  `hurwitzClassNumber_eq_fastH6`: `6 H(D)` is the integer `fastH6 D`.

No novelty is claimed: this is the classical enumeration of reduced forms (Cohen, *A Course in
Computational Algebraic Number Theory*, Algorithm 5.3.5).
-/

namespace TauTrack.Corners.Trace

open TauCeti TauCeti.BinaryQuadraticForm

/-- The reduced forms of discriminant `−D` with first coefficient `a`, by the middle coefficient
`b = k − a`, `0 ≤ k ≤ 2a`. -/
def redRow (D a : ℕ) : List (BinaryQuadraticForm ℤ) :=
  (List.range (2 * a + 1)).filterMap fun k : ℕ ↦
    if (((k : ℤ) - a) * ((k : ℤ) - a) + D) % (4 * a) = 0 ∧
        IsReducedForm ⟨a, (k : ℤ) - a, (((k : ℤ) - a) * ((k : ℤ) - a) + D) / (4 * a)⟩ then
      some ⟨a, (k : ℤ) - a, (((k : ℤ) - a) * ((k : ℤ) - a) + D) / (4 * a)⟩
    else none

/-- The reduced forms of discriminant `−D`, by first coefficient `a = i + 1 ≤ √(D/3)`. -/
def redList (D : ℕ) : List (BinaryQuadraticForm ℤ) :=
  (List.range (D / 3).sqrt).flatMap fun i : ℕ ↦ redRow D (i + 1)

theorem mem_redRow {D a : ℕ} {f : BinaryQuadraticForm ℤ} :
    f ∈ redRow D a ↔ ∃ k < 2 * a + 1,
      ((((k : ℤ) - a) * ((k : ℤ) - a) + D) % (4 * a) = 0 ∧
        IsReducedForm ⟨a, (k : ℤ) - a, (((k : ℤ) - a) * ((k : ℤ) - a) + D) / (4 * a)⟩) ∧
      f = ⟨a, (k : ℤ) - a, (((k : ℤ) - a) * ((k : ℤ) - a) + D) / (4 * a)⟩ := by
  simp only [redRow, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    split_ifs at h with hc
    exact ⟨k, hk, hc, (Option.some.inj h).symm⟩
  · rintro ⟨k, hk, hc, rfl⟩
    exact ⟨k, hk, by rw [ite_eq_left hc]⟩

theorem a_of_mem_redRow {D a : ℕ} {f : BinaryQuadraticForm ℤ} (h : f ∈ redRow D a) :
    f.a = a := by
  obtain ⟨k, -, -, rfl⟩ := mem_redRow.mp h
  rfl

/-- **The short enumeration lists exactly the reduced forms.** -/
theorem mem_redList {D : ℕ} (hD : D ≠ 0) {f : BinaryQuadraticForm ℤ} :
    f ∈ redList D ↔ f ∈ reducedForms D := by
  rw [mem_reducedForms hD]
  simp only [redList, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, -, hf⟩
    obtain ⟨k, -, ⟨hdvd, hred⟩, rfl⟩ := mem_redRow.mp hf
    refine ⟨?_, hred⟩
    rw [discrim_def, discrim]
    have h4 : (4 * ((i + 1 : ℕ) : ℤ)) * ((((k : ℤ) - (i + 1 : ℕ)) * ((k : ℤ) - (i + 1 : ℕ)) + D) /
        (4 * ((i + 1 : ℕ) : ℤ))) = ((k : ℤ) - (i + 1 : ℕ)) * ((k : ℤ) - (i + 1 : ℕ)) + D :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdvd)
    dsimp only
    linear_combination (-1 : ℤ) * h4
  · rintro ⟨hd, hred⟩
    obtain ⟨a, b, c⟩ := f
    have ha : 0 < a := a_pos_of_mem_reducedForms ((mem_reducedForms hD).mpr ⟨hd, hred⟩)
    rw [discrim_def, discrim] at hd
    dsimp only at hd ha
    obtain ⟨hba, hac, -⟩ := isReducedForm_iff.mp hred
    dsimp only at hba hac
    have hb1 := abs_le.mp hba
    lift a to ℕ using ha.le
    have hb2 : b * b ≤ (a : ℤ) * a := by nlinarith [hb1.1, hb1.2]
    have hac2 : (a : ℤ) * a ≤ a * c := mul_le_mul_of_nonneg_left hac (by positivity)
    -- `3 a² ≤ D`, so `a ≤ √(D/3)`
    have h3' : a * a * 3 ≤ D := by exact_mod_cast (by nlinarith : (a : ℤ) * a * 3 ≤ D)
    have hsq : a ≤ (D / 3).sqrt := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by norm_num)).mpr h3')
    have ha1 : 1 ≤ a := by exact_mod_cast ha
    refine ⟨a - 1, by omega, ?_⟩
    rw [show a - 1 + 1 = a by omega, mem_redRow]
    have hk : 0 ≤ b + a := by linarith [hb1.1]
    have hk' : (((b + a).toNat : ℕ) : ℤ) = b + a := Int.toNat_of_nonneg hk
    refine ⟨(b + a).toNat, ?_, ?_⟩
    · have : (((b + a).toNat : ℕ) : ℤ) < 2 * a + 1 := by rw [hk']; linarith [hb1.2]
      exact_mod_cast this
    have hkb : (((b + a).toNat : ℕ) : ℤ) - a = b := by rw [hk']; ring
    rw [hkb]
    have hbD : b * b + D = 4 * a * c := by linear_combination hd
    have hc : (b * b + D) / (4 * (a : ℤ)) = c := by
      rw [hbD]
      exact Int.mul_ediv_cancel_left c (by omega)
    rw [hc]
    exact ⟨⟨by rw [hbD]; exact Int.mul_emod_right _ _, hred⟩, rfl⟩

theorem b_of_mem_redRow_fun {D a k : ℕ} {f : BinaryQuadraticForm ℤ}
    (h : f ∈ (if (((k : ℤ) - a) * ((k : ℤ) - a) + D) % (4 * a) = 0 ∧
        IsReducedForm ⟨a, (k : ℤ) - a, (((k : ℤ) - a) * ((k : ℤ) - a) + D) / (4 * a)⟩ then
      some (⟨a, (k : ℤ) - a, (((k : ℤ) - a) * ((k : ℤ) - a) + D) / (4 * a)⟩ : BinaryQuadraticForm ℤ)
    else none)) : f.b = (k : ℤ) - a := by
  split_ifs at h
  · rw [Option.mem_def, Option.some.injEq] at h
    rw [← h]
  · exact absurd h (by simp)

theorem nodup_redRow (D a : ℕ) : (redRow D a).Nodup := by
  refine List.Nodup.filterMap ?_ List.nodup_range
  intro k k' f hk hk'
  have e1 := b_of_mem_redRow_fun hk
  have e2 := b_of_mem_redRow_fun hk'
  rw [e1] at e2
  omega

theorem nodup_redList (D : ℕ) : (redList D).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ nodup_redRow D (i + 1), ?_⟩
  refine List.pairwise_lt_range.imp fun {i j} hij ↦ ?_
  show List.Disjoint (redRow D (i + 1)) (redRow D (j + 1))
  intro f hi hj
  have h1 := a_of_mem_redRow hi
  have h2 := a_of_mem_redRow hj
  rw [h1] at h2
  have : i + 1 = j + 1 := by exact_mod_cast h2
  omega

/-- The weighted count of the reduced forms of discriminant `−D`, over the short enumeration. -/
def fastH (D : ℕ) : ℚ := ((redList D).map reducedFormWeight).sum

/-- **`H(D)` by the short enumeration**, for `D ≠ 0`. -/
theorem hurwitzClassNumber_eq_fastH {D : ℕ} (hD : D ≠ 0) : hurwitzClassNumber D = fastH D := by
  rw [hurwitzClassNumber_of_ne_zero hD, fastH, ← List.sum_toFinset _ (nodup_redList D)]
  congr 1
  ext f
  rw [List.mem_toFinset, mem_redList hD]

/-! ## Six times the Hurwitz class number, in integers -/

/-- Six times `reducedFormWeight`: `3` for `⟨a, 0, a⟩`, `2` for `⟨a, a, a⟩`, `6` otherwise. -/
def weight6 (f : BinaryQuadraticForm ℤ) : ℤ :=
  if f.b = 0 ∧ f.a = f.c then 3 else if f.a = f.b ∧ f.b = f.c then 2 else 6

theorem reducedFormWeight_eq_weight6 (f : BinaryQuadraticForm ℤ) :
    reducedFormWeight f = (weight6 f : ℚ) / 6 := by
  unfold reducedFormWeight weight6
  split_ifs <;> norm_num

/-- `6 H(D)` by the short enumeration, an integer. -/
def fastH6 (D : ℕ) : ℤ := ((redList D).map weight6).sum

theorem sum_map_reducedFormWeight (l : List (BinaryQuadraticForm ℤ)) :
    (l.map reducedFormWeight).sum = ((l.map weight6).sum : ℚ) / 6 := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, reducedFormWeight_eq_weight6]
    push_cast
    ring

theorem fastH_eq_fastH6 (D : ℕ) : fastH D = (fastH6 D : ℚ) / 6 :=
  sum_map_reducedFormWeight (redList D)

/-- **`6 H(D)` is the integer `fastH6 D`**, for `D ≠ 0`. -/
theorem hurwitzClassNumber_eq_fastH6 {D : ℕ} (hD : D ≠ 0) :
    hurwitzClassNumber D = (fastH6 D : ℚ) / 6 := by
  rw [hurwitzClassNumber_eq_fastH hD, fastH_eq_fastH6]

end TauTrack.Corners.Trace
