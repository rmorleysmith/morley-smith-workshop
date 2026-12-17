/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.TernaryShell

/-!
# Quarter-turn projections of the A₂ transverse gap

Apply the cyclic group character projectors for rotation of the complex
transverse coordinate. Oddness reduces each four-term average to two terms.
On the first joint shell of TernaryShell, the two projections start in
degrees three and five. No action on the entire Siegel domain is assumed.
-/

open Complex

noncomputable section

namespace TauTrack.Corners.InertTwists
namespace TernaryShell

/-- For λ² = −1 and f odd, project onto the λ-eigenspace of z ↦ iz. -/
def quarterPart (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (f z - a * f (I * z))

theorem quarterPart_sum (a : ℂ) (f : ℂ → ℂ) :
    quarterPart a f + quarterPart (-a) f = f := by
  funext z
  simp only [Pi.add_apply, quarterPart]
  ring

theorem quarterPart_rotate {a : ℂ} (ha : a^2 = -1) {f : ℂ → ℂ}
    (hf : ∀ z, f (-z) = -f z) (z : ℂ) :
    quarterPart a f (I * z) = a * quarterPart a f z := by
  rw [quarterPart, quarterPart, ← mul_assoc I I, I_mul_I, neg_one_mul, hf]
  linear_combination (f (I * z) / 2) * ha

theorem quarterPart_projections {a : ℂ} (ha : a^2 = -1) {f : ℂ → ℂ}
    (hf : ∀ z, f (-z) = -f z) :
    quarterPart a (quarterPart a f) = quarterPart a f ∧
      quarterPart (-a) (quarterPart a f) = 0 := by
  constructor <;> funext z <;>
    rw [quarterPart, quarterPart_rotate ha hf]
  · linear_combination -(quarterPart a f z / 2) * ha
  · rw [Pi.zero_apply]
    linear_combination (quarterPart a f z / 2) * ha

theorem gap_odd (c z : ℂ) : gap c (-z) = -gap c z := by
  simp only [gap, pair_same, pair_opposite, mul_neg, exp_neg, inv_inv]
  ring

private theorem gap_smooth (c : ℂ) (n : ℕ) :
    ContDiffAt ℂ n (gap c) 0 := by
  have he : gap c = fun z : ℂ =>
      (3 * exp (c*z)^2 + 6 * exp (-(c*z))) -
      (3 * exp (-(c*z))^2 + 6 * exp (c*z)) := by
    funext z
    simp only [gap, pair_same, pair_opposite, exp_neg]
  rw [he]
  fun_prop

theorem quarterPart_deriv (a c : ℂ) (n : ℕ) :
    iteratedDeriv n (quarterPart a (gap c)) 0 =
      (2 : ℂ)⁻¹ * (1 - a * I^n) * iteratedDeriv n (gap c) 0 := by
  have he : quarterPart a (gap c) = fun z => (2 : ℂ)⁻¹ * (gap c z - a * gap (I*c) z) := by
    funext z
    simp only [quarterPart, gap, show c * (I * z) = I * c * z by ring]
  rw [he, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub (gap_smooth c n) (contDiffAt_const.mul (gap_smooth (I*c) n)),
    iteratedDeriv_const_mul_field, transverse_deriv, transverse_deriv, mul_pow]
  ring

/-- Only the derivatives of orders 1 mod 4 survive in the i-projection,
and only those of orders 3 mod 4 survive in the −i-projection. -/
theorem quarterPart_residues (c : ℂ) (n : ℕ) :
    iteratedDeriv n (quarterPart I (gap c)) 0 =
      (if n % 4 = 1 then iteratedDeriv n (gap c) 0 else 0) ∧
    iteratedDeriv n (quarterPart (-I) (gap c)) 0 =
      (if n % 4 = 3 then iteratedDeriv n (gap c) 0 else 0) := by
  have he : (-1 : ℂ)^n = (I^(n%4))^2 := by
    rw [← I_pow_eq_pow_mod, ← pow_mul, mul_comm n 2, pow_mul, I_sq]
  rw [quarterPart_deriv, quarterPart_deriv, transverse_deriv, I_pow_eq_pow_mod, he]
  have h : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases n % 4 <;> norm_num

theorem quarterPart_leading (c : ℂ) (hc : c ≠ 0) :
    (∀ n < 3, iteratedDeriv n (quarterPart (-I) (gap c)) 0 = 0) ∧
    iteratedDeriv 3 (quarterPart (-I) (gap c)) 0 = 36 * c^3 ∧
    iteratedDeriv 3 (quarterPart (-I) (gap c)) 0 ≠ 0 ∧
    (∀ n < 5, iteratedDeriv n (quarterPart I (gap c)) 0 = 0) ∧
    iteratedDeriv 5 (quarterPart I (gap c)) 0 = 180 * c^5 ∧
    iteratedDeriv 5 (quarterPart I (gap c)) 0 ≠ 0 := by
  have h3 := third_contact c hc
  have h5 : iteratedDeriv 5 (quarterPart I (gap c)) 0 = 180 * c^5 := by
    rw [(quarterPart_residues c 5).1, transverse_deriv]
    norm_num
  rw [(quarterPart_residues c 3).2, ite_eq_left (by decide)]
  refine ⟨?_,h3.2.1,h3.2.2,?_,h5,h5.symm ▸ mul_ne_zero (by norm_num) (pow_ne_zero _ hc)⟩
  · intro n hn
    rw [(quarterPart_residues c n).2, h3.1 n hn]
    simp
  · intro n hn
    rw [(quarterPart_residues c n).1]
    split
    · exact h3.1 n (by omega)
    · rfl

/-- The first joint shell has exact period four under quarter-turns.
The cubic transverse derivative alone detects the stabilizer. -/
theorem gap_rotation_iff (c : ℂ) (hc : c ≠ 0) (n : ℕ) :
    (∀ z : ℂ, gap c (I^n * z) = gap c z) ↔ 4 ∣ n := by
  constructor
  · intro h
    have he : gap (I^n * c) = gap c := by
      funext z
      rw [← h z, gap, gap, show I^n * c * z = c * (I^n * z) by ring]
    have hd := congrArg (fun f : ℂ → ℂ => iteratedDeriv 3 f 0) he
    change iteratedDeriv 3 (gap _) 0 = iteratedDeriv 3 (gap _) 0 at hd
    rw [transverse_deriv, transverse_deriv, mul_pow] at hd
    have h3 : (I ^ n)^3 = 1 := by
      apply mul_right_cancel₀ (third_contact c hc).2.2
      rw [transverse_deriv]
      linear_combination hd
    have hi : I^n = 1 := by
      calc
        I^n = I^n * (I^n)^3 := by rw [h3, mul_one]
        _ = (I^n)^4 := by ring
        _ = 1 := by rw [← pow_mul, mul_comm n 4, pow_mul, I_pow_four, one_pow]
    exact (Complex.isPrimitiveRoot_I.pow_eq_one_iff_dvd n).mp hi
  · rintro ⟨k,rfl⟩ z
    rw [pow_mul, I_pow_four, one_pow, one_mul]

end TernaryShell
end TauTrack.Corners.InertTwists
