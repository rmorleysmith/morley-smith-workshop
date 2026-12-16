/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerBridge.Instances.QuadraticSplit
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers

/-!
# Arithmetic of `Kneg67 = ℚ(√−67)` and split primes above `37` and `17`

Sets up the class-number-one imaginary quadratic field `Kneg67 = QuadraticAlgebra ℚ (-17) 1 = ℚ(√−67)`
(`ω² = ω − 17`, `discr = −67`, `h(Kneg67) = 1`) for the T019 Stage-4 depth-`n` instance `37a1`:

* `Kneg67`, `finrank_Kneg67`, `isGalois_Kneg67`, `isTotallyComplex_Kneg67`, `discr_Kneg67`,
  `hdiscr_Kneg67`, `hCl_Kneg67`.
* `s67 : ℂ := Real.sqrt 67 * I` with `s67_sq : s67 ^ 2 = -67`, complex embedding `ιKneg67`
  sending `ω ↦ (1 + √−67)/2`, and Galois conjugation `galConjKneg67`.
* `heegnerPrime37Neg67 : HeegnerPrime Kneg67 37` with `𝔫 = (37, ω + 4)` and `𝔫' = (37, ω − 5)`,
  matching the CM point `τ₁ = (ω − 5)/37 = (−9 + √−67)/74`, with `𝔫 * 𝔫' = (37)` and `𝔫 ≠ 𝔫'`.
* `evalMod17_Kneg67 : 𝓞 Kneg67 →+* ZMod 17` sending `ω ↦ 0` (since `17 ∣ 0² − 0 + 17`), giving
  the split-prime witness `l = 17` for `y_K ∉ 9 • E(Kneg67)`.
-/

open Complex NumberField QuadraticAlgebra
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Index11 TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances
open scoped Real NumberField

noncomputable section

namespace TauTrack.KolyvaginDeep

/-- The imaginary quadratic field `ℚ(√−67)` as `QuadraticAlgebra ℚ (-17) 1` (`ω² = ω − 17`). -/
abbrev Kneg67 : Type := QuadraticAlgebra ℚ (-17) 1

instance fact_neg67 : Fact (∀ r : ℚ, r ^ 2 ≠ (-17 : ℚ) + 1 * r) :=
  fact_of_one_add_four_mul_neg (by norm_num)

theorem finrank_Kneg67 : Module.finrank ℚ Kneg67 = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ Kneg67

instance isGalois_Kneg67 : IsGalois ℚ Kneg67 :=
  isGalois_quadraticAlgebra_one (d := -67) (by norm_num) (by norm_num)

instance isTotallyComplex_Kneg67 : NumberField.IsTotallyComplex Kneg67 :=
  isTotallyComplex_quadraticAlgebra_one (d := -67) (by norm_num) (by norm_num)

theorem discr_Kneg67 : NumberField.discr Kneg67 = -67 :=
  discr_quadraticAlgebra_one (d := -67) (by norm_num) (by norm_num)
    (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree (by norm_num)

theorem hdiscr_Kneg67 : NumberField.discr Kneg67 ≠ -4 ∧ NumberField.discr Kneg67 ≠ -3 := by
  rw [discr_Kneg67]; decide

theorem hCl_Kneg67 : Nat.card (Pic (intAddMulOrder Kneg67 1)) = 1 := by
  rw [card_pic_intAddMulOrder_one, Nat.card_eq_fintype_card]
  exact TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants
    finrank_Kneg67 discr_Kneg67 (by simp)

theorem squarefree_67 : Squarefree (4 * (17 : ℤ) - 1) :=
  (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree

/-- `√(−67) = √67 · i` in `ℂ`. -/
def s67 : ℂ := ((Real.sqrt 67 : ℝ) : ℂ) * I

theorem s67_sq : s67 ^ 2 = -67 := by
  rw [s67, mul_pow, I_sq, mul_neg_one, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem s67_im : s67.im = Real.sqrt 67 := by
  simp [s67]

theorem s67_re : s67.re = 0 := by
  simp [s67]

/-- Complex embedding `Kneg67 →+* ℂ` sending `ω ↦ (1 + √−67) / 2`. -/
def ιKneg67 : Kneg67 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * ((1 + s67) / 2)
  map_one' := by
    change ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * ((1 + s67) / 2) = 1
    norm_num
  map_zero' := by simp
  map_mul' z w := by
    change ((z.re * w.re + (-17) * z.im * w.im : ℚ) : ℂ) +
        ((z.re * w.im + z.im * w.re + 1 * z.im * w.im : ℚ) : ℂ) * ((1 + s67) / 2) =
      ((z.re : ℂ) + (z.im : ℂ) * ((1 + s67) / 2)) * ((w.re : ℂ) + (w.im : ℂ) * ((1 + s67) / 2))
    push_cast
    linear_combination -(z.im : ℂ) * (w.im : ℂ) / 4 * s67_sq
  map_add' z w := by
    change ((z.re + w.re : ℚ) : ℂ) + ((z.im + w.im : ℚ) : ℂ) * ((1 + s67) / 2) = _
    push_cast; ring

theorem ιKneg67_mk (a b : ℚ) :
    ιKneg67 (⟨a, b⟩ : Kneg67) = (a : ℂ) + (b : ℂ) * ((1 + s67) / 2) := rfl

theorem ιKneg67_omega : ιKneg67 (QuadraticAlgebra.omega : Kneg67) = (1 + s67) / 2 := by
  rw [show (QuadraticAlgebra.omega : Kneg67) = ⟨0, 1⟩ from rfl, ιKneg67_mk]
  norm_num

/-- Heegner prime above `37` in `Kneg67`: `𝔫 = (37, ω + 4)` and `𝔫' = (37, ω − 5)`. -/
def heegnerPrime37Neg67 : HeegnerPrime Kneg67 37 :=
  splitHeegnerPrime (m := 17) squarefree_67 (by norm_num : Nat.Prime 37)
    (r := -4) (by decide) (by decide)

theorem heegnerPrime37Neg67_mul :
    heegnerPrime37Neg67.𝔫 * heegnerPrime37Neg67.𝔫' = Ideal.span {(37 : 𝓞 Kneg67)} :=
  splitIdeal_mul_splitIdeal' (m := 17) (by norm_num : Nat.Prime 37) (r := -4)
    (by decide) (by decide)

theorem heegnerPrime37Neg67_ne : heegnerPrime37Neg67.𝔫 ≠ heegnerPrime37Neg67.𝔫' :=
  splitIdeal_ne_splitIdeal' (m := 17) squarefree_67 (by norm_num : Nat.Prime 37)
    (r := -4) (by decide) (by decide)

/-- Every element of `heegnerPrime37Neg67.𝔫' = (37, ω − 5)` has the form `37 a + b (ω − 5)`. -/
theorem mem_heegnerPrime37Neg67_𝔫'_iff (z : 𝓞 Kneg67) :
    z ∈ heegnerPrime37Neg67.𝔫' ↔
      ∃ a b : ℤ, z = (37 : 𝓞 Kneg67) * (a : 𝓞 Kneg67) +
        (b : 𝓞 Kneg67) * (omegaInt 17 - (5 : 𝓞 Kneg67)) := by
  have hdef : heegnerPrime37Neg67.𝔫' = Ideal.span {(37 : 𝓞 Kneg67), omegaInt 17 - (5 : 𝓞 Kneg67)} := by
    change splitIdeal' (m := 17) 37 (-4) = _
    unfold splitIdeal'
    congr 1
    push_cast
    ring_nf
  rw [hdef, Ideal.mem_span_pair]
  constructor
  · rintro ⟨c, d, hcd⟩
    obtain ⟨c₁, c₂, rfl⟩ := exists_int_coords_ringOfIntegers (m := 17) squarefree_67 c
    obtain ⟨d₁, d₂, rfl⟩ := exists_int_coords_ringOfIntegers (m := 17) squarefree_67 d
    have hωsq := omegaInt_sq 17
    refine ⟨c₁ + d₂ * (-1) + 5 * c₂, 37 * c₂ + d₁ - 4 * d₂, ?_⟩
    rw [← hcd]
    push_cast
    linear_combination (d₂ : 𝓞 Kneg67) * hωsq
  · rintro ⟨a, b, rfl⟩
    exact ⟨(a : 𝓞 Kneg67), (b : 𝓞 Kneg67), by ring⟩

/-- Ring homomorphism `𝓞 Kneg67 →+* ZMod 17` sending `ω ↦ 0` (`17 ∣ 0² − 0 + 17`). -/
def evalMod17_Kneg67 : 𝓞 Kneg67 →+* ZMod 17 :=
  evalModHom (m := 17) squarefree_67 (N := 17) (r := 0) (by decide)

theorem evalMod17_Kneg67_intCast (n : ℤ) : evalMod17_Kneg67 (n : 𝓞 Kneg67) = (n : ZMod 17) :=
  map_intCast evalMod17_Kneg67 n

theorem evalMod17_Kneg67_surjective : Function.Surjective evalMod17_Kneg67 := by
  intro y
  refine ⟨(y.val : 𝓞 Kneg67), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

end TauTrack.KolyvaginDeep
