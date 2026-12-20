module

public import TauTrack.Braiding.Cocycle
public import Mathlib.Basic.Complex.Basic

/-!
# The four braidings of `ℤ/2`; the semion (S76)

For `ζ⁴ = 1`, `ω(a, b, c) = ζ^{2abc}` is a 3-cocycle on `ℤ/2` and `c(a, b) = ζ^{ab}` completes it
to an abelian cocycle (`twoCocycle`, `twoBraiding`), with `R^{gg} = ζ` and `F^{ggg} = ζ²`. The four
values of `ζ` give `ℤ/2`-graded spaces (`1`), super vector spaces (`-1`) and the semion and
anti-semion (`±i`, associator `-1`). Over `ℂ`, `semion` has `R^{gg} = i`, `F^{ggg} = -1`, and its
associator is not a normalised coboundary (`semion_not_coboundary`).
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti

variable {K : Type*} [CommRing K]

/-- The exponent `0` or `1` of an element of `ℤ/2`, written multiplicatively. -/
abbrev ex (a : Multiplicative (ZMod 2)) : ℕ := (Multiplicative.toAdd a).val

theorem pow_eq_pow_of_mod_four {ζ : Kˣ} (hζ : ζ ^ 4 = 1) {m n : ℕ} (h : m % 4 = n % 4) :
    ζ ^ m = ζ ^ n := by
  rw [pow_eq_pow_mod m hζ, pow_eq_pow_mod n hζ, h]

/-- The 3-cocycle `ω(a, b, c) = ζ^{2abc}` on `ℤ/2`, for `ζ⁴ = 1`. -/
def twoCocycle (ζ : Kˣ) (hζ : ζ ^ 4 = 1) : Cocycle3 (Multiplicative (ZMod 2)) K where
  ω a b c := ζ ^ (2 * (ex a * ex b * ex c))
  cocycle a b c d := by
    simp only [← pow_add]
    apply pow_eq_pow_of_mod_four hζ
    revert a b c d
    decide
  normalised a c := by simp [ex]

theorem twoCocycle_ω (ζ : Kˣ) (hζ : ζ ^ 4 = 1) (a b c : Multiplicative (ZMod 2)) :
    (twoCocycle ζ hζ).ω a b c = ζ ^ (2 * (ex a * ex b * ex c)) := rfl

theorem inv_pow_two_mul {ζ : Kˣ} (hζ : ζ ^ 4 = 1) (n : ℕ) : (ζ ^ (2 * n))⁻¹ = ζ ^ (2 * n) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, ← two_mul, ← mul_assoc, pow_mul, show 2 * 2 = 4 from rfl, hζ, one_pow]

/-- The braiding `c(a, b) = ζ^{ab}` over the associator `ζ^{2abc}` of `ℤ/2`. For `ζ = 1, -1` it
is the trivial and the super braiding; for `ζ² = -1` it is the **semion** (and, for the other
root, the anti-semion). -/
def twoBraiding (ζ : Kˣ) (hζ : ζ ^ 4 = 1) : AbelianCocycle (twoCocycle ζ hζ) where
  c a b := ζ ^ (ex a * ex b)
  hexagon_forward a b d := by
    simp only [twoCocycle_ω, ← pow_add]
    apply pow_eq_pow_of_mod_four hζ
    revert a b d
    decide
  hexagon_reverse a b d := by
    simp only [twoCocycle_ω, inv_pow_two_mul hζ, ← pow_add]
    apply pow_eq_pow_of_mod_four hζ
    revert a b d
    decide

/-- The R-symbols of `ζ`: `R^{gg}_1 = ζ` for the generator `g`. -/
theorem twoBraiding_R_gen (ζ : Kˣ) (hζ : ζ ^ 4 = 1)
    (i j : Fin ((FusionRules.ofMul (Multiplicative (ZMod 2))).N
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) 1)) :
    (ofAbelianCocycle (twoBraiding ζ hζ)).R _ _ _ i j = ζ := by
  rw [ofAbelianCocycle_R]
  simp [twoBraiding, ex, show ZMod.val (1 : ZMod 2) = 1 from rfl]

/-- The F-symbols of `ζ`: `F^{ggg}_g = ζ²`. -/
theorem twoCocycle_F_gen (ζ : Kˣ) (hζ : ζ ^ 4 = 1)
    (x : (FusionRules.ofMul (Multiplicative (ZMod 2))).Left (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
    (y : (FusionRules.ofMul (Multiplicative (ZMod 2))).Right (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) :
    (ofCocycle (twoCocycle ζ hζ)).F _ _ _ _ x y = (ζ ^ 2 : Kˣ) := by
  rw [ofCocycle_F, twoCocycle_ω]
  simp [ex, show ZMod.val (1 : ZMod 2) = 1 from rfl]

/-- `i` as a unit of `ℂ`. -/
noncomputable def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem unitI_pow_four : unitI ^ 4 = 1 := Units.ext (by simp [unitI, Complex.I_pow_four])

/-- **The semion**: `ℤ/2` with associator `F^{ggg}_g = -1` and braiding `R^{gg}_1 = i`. -/
noncomputable def semion : RSymbols (ofCocycle (twoCocycle unitI unitI_pow_four)) :=
  ofAbelianCocycle (twoBraiding unitI unitI_pow_four)

theorem semion_R_gen
    (i j : Fin ((FusionRules.ofMul (Multiplicative (ZMod 2))).N
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) 1)) :
    semion.R _ _ _ i j = Complex.I :=
  twoBraiding_R_gen unitI unitI_pow_four i j

theorem semion_F_gen
    (x : (FusionRules.ofMul (Multiplicative (ZMod 2))).Left (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
    (y : (FusionRules.ofMul (Multiplicative (ZMod 2))).Right (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) :
    (ofCocycle (twoCocycle unitI unitI_pow_four)).F _ _ _ _ x y = -1 := by
  rw [twoCocycle_F_gen, Units.val_pow_eq_pow_val]
  simp [unitI, Complex.I_sq]

/-- **The semion's associator is not a normalised coboundary**: otherwise the generator would
braid with itself by `±1` (`TauTrack.Braiding.AbelianCocycle.self_ne_of_coboundary`). -/
theorem semion_not_coboundary :
    ¬ ∃ u : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ,
      (∀ a, u a 1 = 1) ∧ (∀ a, u 1 a = 1) ∧ ∀ a b c, (twoCocycle unitI unitI_pow_four).ω a b c =
        u b c * u a (b * c) * (u (a * b) c)⁻¹ * (u a b)⁻¹ := by
  rintro ⟨u, hu, hu', hω⟩
  refine (twoBraiding unitI unitI_pow_four).self_ne_of_coboundary two_ne_zero u hu hu' hω
    (g := Multiplicative.ofAdd 1) rfl Complex.I_sq ?_
  simp [twoBraiding, ex, unitI, show ZMod.val (1 : ZMod 2) = 1 from rfl]

end TauTrack.Braiding
