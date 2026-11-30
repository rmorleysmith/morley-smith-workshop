import TauTrack.S56.KunnethTrace
import TauCeti.AlgebraicGeometry.EllipticCurve.CharacterSum

/-!
# The twists of `E_i` and `E_ρ` by the four characters of `ℚ(ζ₁₂)`

The `ℚ(ζ₁₂)` table (`docs/ZETA12-GALOIS-TABLE.md`) has four rows `1, χ₋₄, χ₋₃, χ₁₂`. Twisting a
curve by a quadratic character `χ_d` multiplies its Frobenius traces by `χ_d(p)`. For the two CM
curves the twist by the curve's own character changes nothing, because the trace vanishes at the
inert primes. So the four twists of each curve fall into two classes:

* `E_i : y² = x³ − x` (32a): the twists by `1` and `χ₋₄` have the traces of `E_i`; the twists by
  `χ₋₃` and `χ₁₂` have the traces of `y² = x³ − 9x` (conductor 288).
* `E_ρ : y² + y = x³` (27a3), that is `y² = x³ + 16`: the twists by `1` and `χ₋₃` have the traces of
  `E_ρ`; the twists by `χ₋₄` and `χ₁₂` have the traces of `y² = x³ − 16`, and also of
  `y² = x³ + 432` (conductor 432).

## Main results

* `frobeniusTrace_shortW_twist`: **`a_q(y² = x³ + ad²x + bd³) = χ(d)·a_q(y² = x³ + ax + b)`** over
  every finite field of odd characteristic, by `x ↦ dx` in the character sum.
* `frobeniusTrace_curve27_eq_shortRho`: `y² + y = x³` and `y² = x³ + 16` have the same trace at
  every odd `p`.
* `frobeniusTrace_twist288_eq` (`χ(3)` and `χ(−3)`), `frobeniusTrace_twist432_eq` (`χ(−1)`),
  `frobeniusTrace_twist432b_eq` (`χ(3)`): the twists as curves.
* `quadraticChar_neg_one_mul_frobeniusTrace_curve32`, `quadraticChar_neg_three_mul_frobeniusTrace_curve27`:
  **the twist by the curve's own CM character is invisible**: `χ₋₄(p)a_p(E_i) = a_p(E_i)` and
  `χ₋₃(p)a_p(E_ρ) = a_p(E_ρ)`.
* `twist_rows_curve32`, `twist_rows_curve27`: the four rows collapse to two trace sequences per curve.

Ranks: `Rank432.lean` (`y² = x³ − 16` has rank 0); `y² = x³ − 9x` in `Rank288.lean`.

Credits: quadratic twists (Hecke; Shimura); the vanishing at inert primes is Deuring's. ZETA12 BSD
lead.
-/

open WeierstrassCurve Polynomial

namespace TauTrack.Zeta12

open TauTrack.S54 TauTrack.S56

section ShortWeierstrass

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The short Weierstrass curve `y² = x³ + ax + b`. -/
def shortW (a b : F) : WeierstrassCurve F := ⟨0, 0, 0, a, b⟩

instance (a b : F) : (shortW a b).IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem frobeniusTrace_shortW (hF : ringChar F ≠ 2) (a b : F) :
    (shortW a b).frobeniusTrace = -∑ x : F, quadraticChar F (x ^ 3 + a * x + b) := by
  rw [frobeniusTrace_eq_neg_sum_quadraticChar_of_isCharNeTwoNF _ hF]
  simp [shortW]

/-- **Twisting moves the character sum by `χ(d)`**: substitute `x = du`. -/
theorem sum_quadraticChar_twist (a b d : F) (hd : d ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 3 + a * d ^ 2 * x + b * d ^ 3) =
      quadraticChar F d * ∑ x : F, quadraticChar F (x ^ 3 + a * x + b) := by
  rw [← Fintype.sum_equiv (Equiv.mulLeft₀ d hd)
    (fun u ↦ quadraticChar F ((d * u) ^ 3 + a * d ^ 2 * (d * u) + b * d ^ 3)) _ (fun _ ↦ rfl),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h : (d * u) ^ 3 + a * d ^ 2 * (d * u) + b * d ^ 3 = d ^ 2 * (d * (u ^ 3 + a * u + b)) := by
    ring
  rw [h, map_mul, map_mul, map_pow, quadraticChar_sq_one hd, one_mul]

/-- **The trace of a quadratic twist**: `a_q(y² = x³ + ad²x + bd³) = χ(d)·a_q(y² = x³ + ax + b)`. -/
theorem frobeniusTrace_shortW_twist (hF : ringChar F ≠ 2) (a b d : F) (hd : d ≠ 0) :
    (shortW (a * d ^ 2) (b * d ^ 3)).frobeniusTrace =
      quadraticChar F d * (shortW a b).frobeniusTrace := by
  rw [frobeniusTrace_shortW hF, frobeniusTrace_shortW hF, mul_neg, ← sum_quadraticChar_twist a b d hd]

end ShortWeierstrass

/-! ### The curves -/

/-- `y² = x³ − 9x`: the twist of `E_i` by `χ₋₃` and by `χ₁₂` (conductor 288). -/
def twist288 (F : Type*) [Field F] : WeierstrassCurve F := shortW (-9) 0

/-- `y² = x³ + 16`, the model of `E_ρ : y² + y = x³` after `(x, y) ↦ (4x, 8y + 4)`. -/
def shortRho (F : Type*) [Field F] : WeierstrassCurve F := shortW 0 16

/-- `y² = x³ − 16`: the twist of `E_ρ` by `χ₋₄` (conductor 432). -/
def twist432 (F : Type*) [Field F] : WeierstrassCurve F := shortW 0 (-16)

/-- `y² = x³ + 432`: the twist of `E_ρ` by `χ₁₂` (conductor 432). -/
def twist432b (F : Type*) [Field F] : WeierstrassCurve F := shortW 0 432

variable (p : ℕ) [hp : Fact p.Prime]

theorem three_ne_zero_zmod (h3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h0
  have h0' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h0'
  exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h0')

theorem ringChar_zmod_ne_two (h2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact h2

theorem curve32_eq_shortW : curve32 (ZMod p) = shortW (-1) 0 := rfl

/-- **`E_i ⊗ χ₋₃ = E_i ⊗ χ₁₂ = y² = x³ − 9x`**: `a_p = χ(3)·a_p(E_i) = χ(−3)·a_p(E_i)`. -/
theorem frobeniusTrace_twist288_eq (h2 : p ≠ 2) (h3 : p ≠ 3) :
    (twist288 (ZMod p)).frobeniusTrace =
        quadraticChar (ZMod p) 3 * (curve32 (ZMod p)).frobeniusTrace ∧
      (twist288 (ZMod p)).frobeniusTrace =
        quadraticChar (ZMod p) (-3) * (curve32 (ZMod p)).frobeniusTrace := by
  have h30 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod p h3
  have hn : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr h30
  rw [curve32_eq_shortW, twist288]
  refine ⟨?_, ?_⟩
  · rw [← frobeniusTrace_shortW_twist (ringChar_zmod_ne_two p h2) _ _ _ h30]
    congr 2 <;> ring
  · rw [← frobeniusTrace_shortW_twist (ringChar_zmod_ne_two p h2) _ _ _ hn]
    congr 2 <;> ring

/-- `y² = x³ − 16` is the twist of `y² = x³ + 16` by `χ(−1)`. -/
theorem frobeniusTrace_twist432_eq (h2 : p ≠ 2) :
    (twist432 (ZMod p)).frobeniusTrace =
      quadraticChar (ZMod p) (-1) * (shortRho (ZMod p)).frobeniusTrace := by
  rw [shortRho, ← frobeniusTrace_shortW_twist (ringChar_zmod_ne_two p h2) _ _ _
    (neg_ne_zero.mpr one_ne_zero), twist432]
  congr 2 <;> ring

/-- `y² = x³ + 432` is the twist of `y² = x³ + 16` by `χ(3)`. -/
theorem frobeniusTrace_twist432b_eq (h2 : p ≠ 2) (h3 : p ≠ 3) :
    (twist432b (ZMod p)).frobeniusTrace =
      quadraticChar (ZMod p) 3 * (shortRho (ZMod p)).frobeniusTrace := by
  have h30 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod p h3
  rw [shortRho, ← frobeniusTrace_shortW_twist (ringChar_zmod_ne_two p h2) _ _ _ h30, twist432b]
  congr 2 <;> norm_num

/-- **`y² + y = x³` and `y² = x³ + 16` have the same trace at every odd `p`**: the `2`-division
polynomials are `4x³ + 1` and `4x³ + 64 = 64(4(x/4)³ + 1)`, and `64` is a square. -/
theorem frobeniusTrace_curve27_eq_shortRho (h2 : p ≠ 2) :
    (curve27 (ZMod p)).frobeniusTrace = (shortRho (ZMod p)).frobeniusTrace := by
  have hF := ringChar_zmod_ne_two p h2
  have h20 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  have h40 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h20 h20
  have h8 : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = 2 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h20 h40
  have e27 : ∀ x : ZMod p, (curve27 (ZMod p)).Ψ₂Sq.eval x = 4 * x ^ 3 + 1 := fun x ↦ by
    simp [Ψ₂Sq, curve27, b₂, b₄, b₆]
  have eR : ∀ x : ZMod p, (shortRho (ZMod p)).Ψ₂Sq.eval x = 4 * x ^ 3 + 64 := fun x ↦ by
    simp [Ψ₂Sq, shortRho, shortW, b₂, b₄, b₆]; norm_num
  rw [frobeniusTrace_eq_neg_sum_quadraticChar _ hF, frobeniusTrace_eq_neg_sum_quadraticChar _ hF]
  simp only [e27, eR]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (4 : ZMod p) h40) _ _ fun u ↦ ?_
  change _ = quadraticChar (ZMod p) (4 * (4 * u) ^ 3 + 64)
  have e : (4 : ZMod p) * (4 * u) ^ 3 + 64 = 8 ^ 2 * (4 * u ^ 3 + 1) := by ring
  rw [e, map_mul, quadraticChar_sq_one' h8, one_mul]

/-! ### The own-character twists are invisible -/

/-- `χ₋₄(p)·a_p(E_i) = a_p(E_i)`: either `−1` is a square, or the trace vanishes. -/
theorem quadraticChar_neg_one_mul_frobeniusTrace_curve32 :
    quadraticChar (ZMod p) (-1) * (curve32 (ZMod p)).frobeniusTrace =
      (curve32 (ZMod p)).frobeniusTrace := by
  by_cases h : p % 4 = 1
  · have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq, one_mul]
  · rw [frobeniusTrace_curve32_inert p h, mul_zero]

/-- At `p ≡ 1 (mod 3)`, `−3 = (2ω + 1)²` for a cube root of unity `ω ≠ 1` in `𝔽_p`. -/
theorem isSquare_neg_three_of_mod_three (h : p % 3 = 1) : IsSquare (-3 : ZMod p) := by
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have hg3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg1 : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hg
    norm_num at hg
  set ω : ZMod p := (g : ZMod p)
  have hω3 : ω ^ 3 = 1 := by
    change (g : ZMod p) ^ 3 = 1
    rw [← Units.val_pow_eq_pow_val, hg3, Units.val_one]
  have hω1 : ω - 1 ≠ 0 := by
    intro h0
    apply hg1
    ext
    change (g : ZMod p) = 1
    linear_combination h0
  have hq : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp this).resolve_left hω1
  exact ⟨2 * ω + 1, by linear_combination (-4) * hq⟩

/-- `χ₋₃(p)·a_p(E_ρ) = a_p(E_ρ)`: either `−3` is a square, or the trace vanishes. -/
theorem quadraticChar_neg_three_mul_frobeniusTrace_curve27 (h3 : p ≠ 3) :
    quadraticChar (ZMod p) (-3) * (curve27 (ZMod p)).frobeniusTrace =
      (curve27 (ZMod p)).frobeniusTrace := by
  by_cases h : p % 3 = 1
  · have h30 : (-3 : ZMod p) ≠ 0 := by
      intro h0
      have h0' : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h0
      rw [ZMod.natCast_eq_zero_iff] at h0'
      have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h0'
      exact h3 this
    rw [(quadraticChar_one_iff_isSquare h30).mpr (isSquare_neg_three_of_mod_three p h), one_mul]
  · rw [frobeniusTrace_curve27_inert p h, mul_zero]

/-! ### Two trace sequences per curve -/

/-- **The four twists of `E_i`**, at `p ≥ 5`: by `χ₋₄` the traces of `E_i`, by `χ₋₃` and by `χ₁₂`
(`χ₁₂ = χ₋₄χ₋₃`) the traces of `y² = x³ − 9x`. -/
theorem twist_rows_curve32 (h2 : p ≠ 2) (h3 : p ≠ 3) :
    quadraticChar (ZMod p) (-1) * (curve32 (ZMod p)).frobeniusTrace =
        (curve32 (ZMod p)).frobeniusTrace ∧
      quadraticChar (ZMod p) (-3) * (curve32 (ZMod p)).frobeniusTrace =
        (twist288 (ZMod p)).frobeniusTrace ∧
      quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (-3) *
          (curve32 (ZMod p)).frobeniusTrace = (twist288 (ZMod p)).frobeniusTrace := by
  have h1 := quadraticChar_neg_one_mul_frobeniusTrace_curve32 p
  have h288 := (frobeniusTrace_twist288_eq p h2 h3).2
  refine ⟨h1, h288.symm, ?_⟩
  rw [mul_assoc, mul_comm (quadraticChar (ZMod p) (-3)), ← mul_assoc, h1, h288, mul_comm]

/-- **The four twists of `E_ρ`**, at `p ≥ 5`: by `χ₋₃` the traces of `E_ρ`, by `χ₋₄` and by `χ₁₂`
the traces of `y² = x³ − 16`, which are also those of `y² = x³ + 432`. -/
theorem twist_rows_curve27 (h2 : p ≠ 2) (h3 : p ≠ 3) :
    quadraticChar (ZMod p) (-3) * (curve27 (ZMod p)).frobeniusTrace =
        (curve27 (ZMod p)).frobeniusTrace ∧
      quadraticChar (ZMod p) (-1) * (curve27 (ZMod p)).frobeniusTrace =
        (twist432 (ZMod p)).frobeniusTrace ∧
      quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (-3) *
          (curve27 (ZMod p)).frobeniusTrace = (twist432 (ZMod p)).frobeniusTrace ∧
      (twist432b (ZMod p)).frobeniusTrace = (twist432 (ZMod p)).frobeniusTrace := by
  have h1 := quadraticChar_neg_three_mul_frobeniusTrace_curve27 p h3
  have h432 := frobeniusTrace_twist432_eq p h2
  have hs := frobeniusTrace_curve27_eq_shortRho p h2
  have h432b := frobeniusTrace_twist432b_eq p h2 h3
  -- `χ(3) = χ(−1)χ(−3)`
  have h3m : quadraticChar (ZMod p) 3 =
      quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (-3) := by
    rw [← map_mul]; norm_num
  refine ⟨h1, by rw [h432, hs], ?_, ?_⟩
  · rw [mul_assoc, h1, h432, hs]
  · rw [h432b, h432, h3m, ← hs, mul_assoc, h1]
