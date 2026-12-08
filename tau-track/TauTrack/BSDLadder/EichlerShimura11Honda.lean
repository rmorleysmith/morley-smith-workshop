import TauTrack.BSDLadder.HondaParametrization
import TauTrack.Szpiro.EichlerShimura11

/-!
# Eichler–Shimura at level 11 by Honda's route

**Theorem** (`frobeniusTrace_curve11a2_eq_newform11'`). For every prime `p ≠ 11`, `a_p(E) = a(p)`,
where `E : y² + y = x³ − x² − 10x − 20` is 11a1 and `f = η(z)²η(11z)² = ∑ a(n)qⁿ`. This is a second
proof of `Szpiro.EichlerShimura.frobeniusTrace_curve11a2_eq_newform11` that uses no bound: neither
Hasse's `a_p² ≤ 4p`, nor Hecke's `|a(p)| ≤ p + 1`, nor the congruence modulo `5`.

## The argument

1. **Fricke's functions over `ℤ_p`**, `p ≥ 7`: with `u = 12000`, `h = f/q`, lane E's `F = uF₄` and
   `G' = hθF − 2F(h + θh)` (`G = qG'`), put `A = F/(uh²)` and `B = G'/(uh⁴)`. Lane E's ring
   identities, stated over any commutative ring, give `θA − 2A = hB` (`theta_A_eq`) and, from
   Sturm's identity `relZ`, `B² = 4A³ − 4A²q² − 40Aq⁴ − 79q⁶` (`sq_B_eq`): the curve
   `(2y + 1)² = 4x³ + b₂x² + 2b₄x + b₆` at `x = A/q²`, `2y + 1 = B/q³`.
2. **Honda**: `HondaParam.frobeniusTrace_eq_of_param_int` (the coordinates `z = −x/y`,
   `w = −1/y` at the cusp, the invariant differential `ω ↦ f dq/q`, `log_E(z) = ∑ a(n)qⁿ/n`, and
   `FormalEichlerShimura.frobeniusTrace_eq_of_subst_log`) with the Hecke relations
   `newform11_hecke1`, `newform11_hecke2` gives `a_p(E) = a(p)` (`frobeniusTrace_of_seven_le`).
3. `p = 2, 3, 5` by counting points (lane E's `frobeniusTrace_two`, `_three`, `_five`).

## The logarithm identity and lane E's Cartier set-up

The logarithm identity comes cheaply. Lane E's two ring identities (`sq_B_eq`, `theta_A_eq`) are
stated over an arbitrary commutative ring, so they apply verbatim over `ℤ_p⟦q⟧` with
`Ring.inverse` in place of the inverse over `𝔽_p`; `relZ` is over `ℤ`. Only lane E's Cartier step
(`Cartier.frobeniusTrace_eq_coeff_pred`) is specific to `𝔽_p`, and it is not used. The new
ingredients are generic and live in `HondaParametrization.lean`: the `w`-equation and the
invariant differential for every curve with `a₁ = 0`, `a₃ = 1`.

## Classical links

* T. Honda (1968, 1970): the formal group of `E` is the one with logarithm `∑ a(n)qⁿ/n`;
  Eichler–Shimura `T_p = F + V` at level 11 follows without bounds `[memory]`.
* R. Fricke: the parametrization of `X₀(11)` by `F₄`, `G₈` (lane E's `X0ElevenCurve.lean`).
* The Cartier operator (lane E) sees only `a_p mod p`; the logarithm over `ℚ_p` sees `a_p`.

Lane D of the 8 Dec 2026 push, round 5.
-/

open PowerSeries WeierstrassCurve TauCeti TauCeti.WorkedExamples

noncomputable section

namespace TauTrack.BSDLadder.EichlerShimura11Honda

open TauTrack.Szpiro TauTrack.Szpiro.EichlerShimura TauTrack.BSDLadder.HondaParam
  TauTrack.BSDLadder.FormalES

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The Hecke relations of `η(z)²η(11z)²` at `p ≠ 11` -/

theorem newform11_hecke2 {m : ℕ} (hm : ¬ p ∣ m) : newform11 (p * m) = newform11 p * newform11 m :=
  newform11_mul_coprime ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm)

theorem newform11_hecke1 (h11 : p ≠ 11) (m : ℕ) :
    newform11 (p * (p * m)) = newform11 p * newform11 (p * m) - p * newform11 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [newform11_zero]
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.out.ne_one
  have hc (k : ℕ) : Nat.Coprime (p ^ k) m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm')
  rw [show p * (p * (p ^ e * m')) = p ^ (e + 2) * m' by ring,
    show p * (p ^ e * m') = p ^ (e + 1) * m' by ring, newform11_mul_coprime (hc _),
    newform11_mul_coprime (hc _), newform11_mul_coprime (hc _),
    newform11_prime_pow hp.out h11 e]
  ring

/-! ## `12000` is a unit in `ℤ_p` for `p ≥ 7` -/

theorem not_dvd_twelveThousand (hp7 : 7 ≤ p) : ¬ p ∣ 12000 := by
  have hp' := hp.out
  intro h1
  rw [show 12000 = 2 ^ 5 * (3 * 5 ^ 3) by norm_num] at h1
  rcases (Nat.Prime.dvd_mul hp').mp h1 with h | h
  · have := Nat.le_of_dvd (by norm_num) (hp'.dvd_of_dvd_pow h)
    omega
  · rcases (Nat.Prime.dvd_mul hp').mp h with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · have := Nat.le_of_dvd (by norm_num) (hp'.dvd_of_dvd_pow h)
      omega

theorem isUnit_twelveThousand (hp7 : 7 ≤ p) : IsUnit (12000 : ℤ_[p]) := by
  exact_mod_cast isUnit_natCast_padicInt (not_dvd_twelveThousand hp7)

/-! ## Eichler–Shimura at `p ≥ 7` -/

theorem b_curve11a2_padic :
    ((curve11a2.b₂ : ℤ) : ℤ_[p]) = -4 ∧ 2 * ((curve11a2.b₄ : ℤ) : ℤ_[p]) = -40 ∧
      ((curve11a2.b₆ : ℤ) : ℤ_[p]) = -79 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [b₂, b₄, b₆]

/-- **Eichler–Shimura at `p ≥ 7`, `p ≠ 11`, by Honda's route.** -/
theorem frobeniusTrace_of_seven_le (hp7 : 7 ≤ p) (h11 : p ≠ 11) :
    (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p := by
  have hp2 : p ≠ 2 := by omega
  set c : ℤ_[p] := Ring.inverse 12000 with hc
  set h := map (Int.castRingHom ℤ_[p]) hZ with hh
  set F := map (Int.castRingHom ℤ_[p]) FZ with hF
  set G' := h * Cartier.theta F - 2 * (F * (h + Cartier.theta h)) with hG'
  set hi := Ring.inverse h with hhi'
  have hX : map (Int.castRingHom ℤ_[p]) gZ = X * h := by rw [gZ_eq, map_mul, map_X]
  have hθX : Cartier.theta (X : ℤ_[p]⟦X⟧) = X := by
    simpa using Cartier.theta_X_pow (R := ℤ_[p]) 1
  have hGX : map (Int.castRingHom ℤ_[p]) GZ = X * G' := by
    rw [GZ, map_sub, map_mul, map_mul, map_mul, Cartier.map_theta, Cartier.map_theta, hX,
      Cartier.theta_mul, hθX, map_ofNat, hG']
    ring
  have hrel := congrArg (PowerSeries.map (Int.castRingHom ℤ_[p])) relZ
  simp only [map_mul, map_pow, map_sub, map_ofNat, hGX, hX, ← hF] at hrel
  have hrel' : 12000 * G' ^ 2 = h ^ 2 * (4 * F ^ 3 - 4 * 12000 * F ^ 2 * X ^ 2 * h ^ 2 -
      40 * 12000 ^ 2 * F * X ^ 4 * h ^ 4 - 79 * 12000 ^ 3 * X ^ 6 * h ^ 6) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℤ_[p])))
    linear_combination hrel
  have h0 : constantCoeff h = 1 := by
    rw [hh, ← coeff_zero_eq_constantCoeff_apply, coeff_map, hZ, coeff_mk, zero_add,
      newform11_one, map_one]
  have F0 : constantCoeff F = 12000 := by
    rw [hF, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_FZ, map_ofNat]
  have hcu : (12000 : ℤ_[p]) * c = 1 := Ring.mul_inverse_cancel _ (isUnit_twelveThousand hp7)
  have hhi : h * hi = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one))
  have huu : (12000 : ℤ_[p]⟦X⟧) * C c = 1 := by
    rw [← map_ofNat C 12000, ← map_mul, hcu, map_one]
  have hthi : Cartier.theta h * hi + h * Cartier.theta hi = 0 := by
    rw [← Cartier.theta_mul, hhi, Cartier.theta_one]
  have hB := sq_B_eq hhi huu hrel'
  have hθA : Cartier.theta (C c * F * hi ^ 2) =
      C c * (Cartier.theta F * hi ^ 2 + F * (2 * hi * Cartier.theta hi)) := by
    rw [Cartier.theta_mul, Cartier.theta_C_mul, Cartier.theta_pow]
    norm_num
    ring
  have hθ : Cartier.theta (C c * F * hi ^ 2) - 2 * (C c * F * hi ^ 2) =
      h * (C c * G' * hi ^ 4) := by
    rw [hθA, hG']
    exact theta_A_eq hhi hthi
  have hi0 : constantCoeff hi = 1 := by
    have := congrArg constantCoeff hhi
    rwa [map_mul, h0, one_mul, map_one] at this
  have h11' : (11 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp (by exact_mod_cast h)
    exact h11 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hd)
  have : (curve11a2.map (Int.castRingHom (ZMod p))).IsElliptic := by
    rw [map_eq_baseChange]
    exact TauTrack.ElevenFive.isElliptic_E11 h11'
  obtain ⟨e2, e4, e6⟩ := b_curve11a2_padic (p := p)
  refine frobeniusTrace_eq_of_param_int hp2 curve11a2 rfl rfl (A := C c * F * hi ^ 2)
    (B := C c * G' * hi ^ 4) (h := h) ?_ ?_ hθ ?_ (b := newform11) ?_ (newform11_hecke1 h11)
    (fun m hm ↦ newform11_hecke2 hm)
  · rw [map_mul, map_mul, constantCoeff_C, F0, map_pow, hi0, one_pow, mul_one, mul_comm, hcu]
  · have G0 : constantCoeff G' = -24000 := by
      rw [hG', map_sub, map_mul, map_mul, map_mul, map_add, h0, F0, Cartier.constantCoeff_theta,
        Cartier.constantCoeff_theta, map_ofNat]
      norm_num
    rw [map_mul, map_mul, constantCoeff_C, G0, map_pow, hi0, one_pow, mul_one]
    linear_combination (-2) * hcu
  · rw [e2, e4, e6, hB]
    simp only [map_neg, map_ofNat]
    ring
  · intro n
    rw [hh, coeff_map, hZ, coeff_mk, eq_intCast]

/-- **Eichler–Shimura at `11`, without bounds**: `a_p(E) = a(p)` for every prime `p ≠ 11`, where
`E : y² + y = x³ − x² − 10x − 20` (11a1) and `f = η(z)²η(11z)²`. Same statement as lane E's
`frobeniusTrace_curve11a2_eq_newform11`. -/
theorem frobeniusTrace_curve11a2_eq_newform11' (p : ℕ) [Fact p.Prime] (h11 : p ≠ 11) :
    (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p := by
  have hp' := (Fact.out : p.Prime)
  by_cases hp7 : 7 ≤ p
  · exact frobeniusTrace_of_seven_le hp7 h11
  · obtain rfl | rfl | rfl : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;> first | omega | exact absurd hp' (by norm_num)
    · rw [frobeniusTrace_two, newform11_two]
    · rw [frobeniusTrace_three, X0Eleven.newform11_eq_gT (by norm_num)]
      rfl
    · rw [frobeniusTrace_five, X0Eleven.newform11_eq_gT (by norm_num)]
      rfl

end TauTrack.BSDLadder.EichlerShimura11Honda
