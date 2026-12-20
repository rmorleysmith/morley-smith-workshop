module

public import Mathlib
public import TauTrack.Braiding.ShimuraLift

/-!
# The Shimura correspondence on every square class

A half-integral weight form `∑ b(n) qⁿ` of weight `e + 3/2` is not multiplicative; its
coefficients split into square classes `t·□`. Shimura's relations make each ray `m ↦ b(t m²)` a
module over the multiplicative functions: it is `b(t)` times one multiplicative function, whose
local factors are the eigenform's, divided by the twisted factor `1 − χ_t(p)pᵉX`. So

  `∑_m b(t m²) m^{−s} = b(t) · L(f, s) / L(s − e, χ_t)`,      `χ_t(m) = (−t/m)` for odd `m`,

and the twisted lift `A_t = (χ_t(d)dᵉ) ⋆ b(t·□)` is `b(t)` times the same Euler product for every
`t`. In the Witt language of `Hub/LocalFactors.lean`, the ray at `p` is the virtual vector
`[α_p] + [β_p] − [χ_t(p)pᵉ]`, and the twist adds back the Teichmüller vector `[χ_t(p)pᵉ]`.

* `rayChi`, `twPow`, `twInv`: `χ_t`, the coefficients `χ_t(m)mᵉ` of `L(s − e, χ_t)`, and its
  Dirichlet inverse `μχ_t·mᵉ` (`twPow_mul_twInv`).
* `RayAt`, `ray_local`, `ray_eq`: Hecke data along the powers of `p` in the class `t·□`, and the
  global ray identity **`b(t m²) = b(t)·H(m)`** with `H` the Euler product of
  `(1 − tw_pX)/(1 − λ_pX + c_pX²)`.
* `twLift_eq_eulerProduct`, `ray_eq_twInv_mul`: **`A_t = b(t) · ∏_p (1 − λ_pX + c_pX²)⁻¹`**, and
  the ray as `b(t) · (μχ_tmᵉ) ⋆ ∏_p (1 − λ_pX + c_pX²)⁻¹`.
* `HeckeRelW`, `rayAt_of_heckeRelW`, `rayAt_two`: the local data from the `T(p²)` relation in
  weight `e + 3/2` at odd `p` with `p² ∤ t`, and from `b(4n) = λ₂ b(n)` at `p = 2`.
* `twLift_eq_of_heckeRelW`, `ray_eq_of_heckeRelW`, `twLift_mul_eq`: the global statements, and
  **the independence of `t`**: `b(1)·A_t = b(t)·A_1`.
* `twPow_four_one`, `twLift_four_one`, `heckeRelW_four`: at `e = 4`, `t = 1` these are
  `ShimuraLift`'s `chiPow`, `lift` and `HeckeRel`.
* `LSeries_twPow`, `LSeries_twPow_mul_twInv`, `LSeries_ray`: analytically, wherever the ray
  series converges and `Re s > e + 1`, **`∑_m b(tm²)m^{−s} = b(t) L(a, s)/L(s − e, χ_t)`**, with
  `L(s − e, χ_t) = ∑ χ_t(n)nᵉ n^{−s}` non-zero there.
* `abs_cubeSum_P4Z_le`, `LSeries_ray_P4Z`: `|b(n)| ≤ 5n²(2n + 1)³` for the cubic harmonic, so for
  `Re s > 11` the weight-`11/2` ray is `b(t) L(a, s)/L(s − 4, χ_t)`, given the `T(p²)` relations.
* `hurwitz_twLift`: **every square class of a degree-4 ternary theta series lifts to the same
  quaternionic theta series**, `4 b_F(1) A_t(n) = b_F(t) ∑_{N(γ) = n} F(γiγ̄)`.
* `heckeRelW_zero_iff`, `cubeSum_four_mul_const`, `r3_ray`: at `e = 0` the relation is Hurwitz's
  recursion for `r₃`; the ray identity is `r₃(t m²) = r₃(t)·((μχ_t) ⋆ σ₁^{odd})(m)` for every `m`,
  which is the identity of `S73/RayEuler.lean` (there for odd `m`).
* `shell3_eq_empty`, `cubeSum_class_seven`, `r3_class_seven`: **the empty classes**: for
  `t ≡ 7 (mod 8)` the whole class `t·□` vanishes. For `P₄` these are the classes where
  `L(f ⊗ χ_{−t}, s)` has root number `−1` (calibration, Note 10 of l-functions-and-physics).

Classical: Shimura (1973) for the correspondence, its independence of `t` and the ray identity
as `L(f, s)/L(s − e, χ_t)` (the form of his main theorem); Hurwitz (1907) and Cohen (1975) at
weight `3/2`. No novelty is claimed. The Euler products are built on
`TauTrack.CauchyDirichlet.Bell` and Mathlib's `eulerProduct`.
-/

@[expose] public section

open Finset ArithmeticFunction PowerSeries
open scoped ArithmeticFunction.Moebius

namespace TauTrack.Braiding.ShimuraRay

open TauTrack.Braiding.ShimuraLift TauTrack.Braiding.HopfCount

/-! ## The ray character and the twisted powers -/

/-- The character of the square class `t·□`: `χ_t(m) = (−t/m)` for odd `m`, `0` for even `m`. -/
def rayChi (t : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m ↦ if Odd m then jacobiSym (-(t : ℤ)) m else 0, by simp⟩

theorem rayChi_apply (t m : ℕ) : rayChi t m = if Odd m then jacobiSym (-(t : ℤ)) m else 0 := rfl

theorem rayChi_mul (t a b : ℕ) : rayChi t (a * b) = rayChi t a * rayChi t b := by
  simp only [rayChi_apply, Nat.odd_mul]
  by_cases ha : Odd a
  · by_cases hb : Odd b
    · simp only [ha, hb, and_self, ite_true]
      exact jacobiSym.mul_right' _ ha.pos.ne' hb.pos.ne'
    · simp [hb]
  · simp [ha]

theorem rayChi_one (t : ℕ) : rayChi t 1 = 1 := by simp [rayChi_apply]

theorem rayChi_two (t : ℕ) : rayChi t 2 = 0 := by
  simp [rayChi_apply, show ¬ Odd 2 by decide]

theorem rayChi_trichotomy (t m : ℕ) : rayChi t m = 0 ∨ rayChi t m = 1 ∨ rayChi t m = -1 := by
  rw [rayChi_apply]
  split_ifs
  · exact jacobiSym.trichotomy _ _
  · exact Or.inl rfl

/-- `χ_t(m)mᵉ`: the coefficients of `L(s − e, χ_t)`. -/
def twPow (e t : ℕ) : ArithmeticFunction ℤ := ⟨fun m ↦ rayChi t m * (m : ℤ) ^ e, by simp⟩

theorem twPow_apply (e t m : ℕ) : twPow e t m = rayChi t m * (m : ℤ) ^ e := rfl

theorem twPow_mul (e t a b : ℕ) : twPow e t (a * b) = twPow e t a * twPow e t b := by
  simp only [twPow_apply, rayChi_mul, Nat.cast_mul]
  ring

theorem twPow_one (e t : ℕ) : twPow e t 1 = 1 := by simp [twPow_apply, rayChi_one]

theorem twPow_isMultiplicative (e t : ℕ) : (twPow e t).IsMultiplicative :=
  ⟨twPow_one e t, fun {a b} _ ↦ twPow_mul e t a b⟩

theorem twPow_pow (e t p k : ℕ) : twPow e t (p ^ k) = twPow e t p ^ k := by
  induction k with
  | zero => simp [twPow_one]
  | succ k ih => rw [pow_succ, twPow_mul, ih, pow_succ]

theorem twPow_two (e t : ℕ) : twPow e t 2 = 0 := by simp [twPow_apply, rayChi_two]

/-- At `e = 4`, `t = 1` the twisted powers are `ShimuraLift.chiPow`: `(−1/m) = χ₄(m)`. -/
theorem twPow_four_one : twPow 4 1 = chiPow := by
  ext m
  rw [twPow_apply, chiPow_apply, rayChi_apply]
  congr 1
  split_ifs with hm
  · rw [Nat.cast_one, jacobiSym.at_neg_one hm]
  · have h2 : m % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hm)
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    simp only [h2, ↓reduceIte]

/-- The Dirichlet inverse of `twPow`: `μ(m)χ_t(m)mᵉ`, the coefficients of `1/L(s − e, χ_t)`. -/
def twInv (e t : ℕ) : ArithmeticFunction ℤ := (μ : ArithmeticFunction ℤ).pmul (twPow e t)

theorem twInv_isMultiplicative (e t : ℕ) : (twInv e t).IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul (twPow_isMultiplicative e t)

theorem bell_twPow (e t : ℕ) {p : ℕ} :
    TauTrack.bell p (twPow e t) * TauTrack.heckePoly (twPow e t p) 0 = 1 :=
  TauTrack.bell_mul_heckePoly_eq_one_iff.mpr ⟨twPow_one e t, rfl, fun k ↦ by
    rw [twPow_pow, twPow_pow]; ring⟩

theorem bell_twInv (e t : ℕ) {p : ℕ} (hp : p.Prime) :
    TauTrack.bell p (twInv e t) = TauTrack.heckePoly (twPow e t p) 0 := by
  ext j
  rw [TauTrack.coeff_bell, twInv, pmul_apply, twPow_pow]
  simp only [TauTrack.heckePoly, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X,
    _root_.map_zero, zero_mul]
  rcases j with _ | _ | j
  · simp
  · simp [moebius_apply_prime hp]
  · rw [moebius_apply_prime_pow hp (by omega)]
    simp

theorem twPow_mul_twInv (e t : ℕ) : twPow e t * twInv e t = 1 := by
  refine TauTrack.eq_of_bell_eq ((twPow_isMultiplicative e t).mul (twInv_isMultiplicative e t))
    isMultiplicative_one fun p hp ↦ ?_
  rw [TauTrack.bell_mul hp, bell_twInv e t hp, bell_twPow, TauTrack.bell_one hp.one_lt]

/-! ## Rays and the twisted lift -/

/-- The ray of the square class `t·□`: `m ↦ b(t m²)`. -/
def ray (b : ℕ → ℤ) (t : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m ↦ if m = 0 then 0 else b (t * m ^ 2), by simp⟩

theorem ray_apply (b : ℕ → ℤ) (t : ℕ) {m : ℕ} (hm : m ≠ 0) : ray b t m = b (t * m ^ 2) := by
  simp [ray, hm]

/-- **The Shimura lift of the class `t·□`** in weight `e + 3/2`:
`A_t(n) = ∑_{d ∣ n} χ_t(d) dᵉ b(t n²/d²)`. -/
def twLift (e : ℕ) (b : ℕ → ℤ) (t : ℕ) : ArithmeticFunction ℤ := twPow e t * ray b t

theorem twLift_apply (e : ℕ) (b : ℕ → ℤ) (t n : ℕ) :
    twLift e b t n = ∑ d ∈ n.divisors, rayChi t d * (d : ℤ) ^ e * b (t * (n / d) ^ 2) := by
  rw [twLift, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (f := fun x y ↦ twPow e t x * ray b t y)]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [ray_apply b t (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne',
    twPow_apply]

/-- At `e = 4`, `t = 1` the twisted lift is `ShimuraLift.lift`. -/
theorem twLift_four_one (b : ℕ → ℤ) : twLift 4 b 1 = lift b := by
  have : ray b 1 = sqAF b := by
    ext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [ray_apply b 1 hm, sqAF_apply b hm, one_mul]
  rw [twLift, lift, twPow_four_one, this]

/-! ## Hecke data along a ray -/

/-- **Hecke data at `p` on the class `t·□`**, for `p ∤ m`: `b(t(pm)²) = (λ − tw) b(tm²)` and
`b(t(p^{r+2}m)²) = λ b(t(p^{r+1}m)²) − c b(t(pʳm)²)`. -/
structure RayAt (b : ℕ → ℤ) (t p : ℕ) (tw lam c : ℤ) : Prop where
  first : ∀ m, ¬ p ∣ m → b (t * (p * m) ^ 2) = (lam - tw) * b (t * m ^ 2)
  step : ∀ m r, ¬ p ∣ m → b (t * (p ^ (r + 2) * m) ^ 2) =
    lam * b (t * (p ^ (r + 1) * m) ^ 2) - c * b (t * (p ^ r * m) ^ 2)

/-- The local factor of a ray: `(1 − tw·X)/(1 − λX + cX²)`. -/
noncomputable def rayFactor (tw lam c : ℕ → ℤ) (q : ℕ) : ℤ⟦X⟧ :=
  TauTrack.heckePoly (tw q) 0 * invOfUnit (TauTrack.heckePoly (lam q) (c q)) 1

theorem constantCoeff_rayFactor (tw lam c : ℕ → ℤ) (q : ℕ) :
    constantCoeff (rayFactor tw lam c q) = 1 := by
  simp [rayFactor, TauTrack.heckePoly]

/-- The multiplicative function with local factors `rayFactor`. -/
noncomputable def rayEuler (tw lam c : ℕ → ℤ) : ArithmeticFunction ℤ :=
  eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (rayFactor tw lam c q)

theorem rayEuler_isMultiplicative (tw lam c : ℕ → ℤ) : (rayEuler tw lam c).IsMultiplicative :=
  TauTrack.isMultiplicative_eulerProduct_ofPowerSeries _ fun q ↦ constantCoeff_rayFactor tw lam c q

theorem bell_rayEuler (tw lam c : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    TauTrack.bell p (rayEuler tw lam c) = rayFactor tw lam c p :=
  TauTrack.bell_eulerProduct (fun q : Nat.Primes ↦ rayFactor tw lam c q)
    (fun q ↦ constantCoeff_rayFactor tw lam c q) ⟨p, hp⟩

theorem bell_rayEuler_mul (tw lam c : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    TauTrack.bell p (rayEuler tw lam c) * TauTrack.heckePoly (lam p) (c p) =
      TauTrack.heckePoly (tw p) 0 := by
  rw [bell_rayEuler tw lam c hp, rayFactor, mul_assoc, mul_comm (invOfUnit _ _),
    mul_invOfUnit _ _ (by simp [TauTrack.heckePoly]), mul_one]

theorem rayEuler_rec (tw lam c : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    rayEuler tw lam c 1 = 1 ∧ rayEuler tw lam c p = lam p - tw p ∧ ∀ e,
      rayEuler tw lam c (p ^ (e + 2)) =
        lam p * rayEuler tw lam c (p ^ (e + 1)) - c p * rayEuler tw lam c (p ^ e) := by
  have h := bell_rayEuler_mul tw lam c hp
  have hn := fun n ↦ congrArg (PowerSeries.coeff n) h
  simp only [TauTrack.coeff_mul_heckePoly, TauTrack.coeff_bell] at hn
  have h0 := hn 0
  have h1 := hn 1
  simp [TauTrack.heckePoly] at h0 h1
  refine ⟨h0, ?_, fun e ↦ ?_⟩
  · rw [h0] at h1
    linear_combination h1
  · have h2 := hn (e + 2)
    simp only [show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega,
      ite_eq_left (show 1 ≤ e + 2 by omega), ite_eq_left (show 2 ≤ e + 2 by omega)] at h2
    simp only [TauTrack.heckePoly, map_add, map_sub, coeff_one, coeff_C_mul, coeff_X,
      coeff_X_pow] at h2
    simp at h2
    linear_combination h2

/-- Along the powers of `p`, `b(t(pʳm)²) = H(pʳ) b(tm²)`. -/
theorem ray_local {b : ℕ → ℤ} {t : ℕ} {tw lam c : ℕ → ℤ} {p : ℕ} (hp : p.Prime)
    (h : RayAt b t p (tw p) (lam p) (c p)) {m : ℕ} (hm : ¬ p ∣ m) :
    ∀ r, b (t * (p ^ r * m) ^ 2) = rayEuler tw lam c (p ^ r) * b (t * m ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := rayEuler_rec tw lam c hp
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp [h0]
    | 1 => simp [h.first m hm, h1]
    | r + 2 =>
      rw [h.step m r hm, ih (r + 1) (by omega), ih r (by omega), h2]
      ring

/-- **The ray identity**: `b(t m²) = H(m) · b(t)` for every `m`, given Hecke data at every
prime. -/
theorem ray_eq {b : ℕ → ℤ} {t : ℕ} {tw lam c : ℕ → ℤ}
    (h : ∀ p, p.Prime → RayAt b t p (tw p) (lam p) (c p)) (n : ℕ) :
    ray b t n = rayEuler tw lam c n * b t := by
  have := eq_mul_of_local (f := ray b t) (rayEuler_isMultiplicative tw lam c)
    (fun p k m hp hpm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact absurd (dvd_zero p) hpm
      have hk : p ^ k * m ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm0.ne'
      rw [ray_apply b t hk, ray_apply b t hm0.ne']
      exact ray_local hp (h p hp) hpm k) n
  rwa [ray_apply b t one_ne_zero, one_pow, mul_one] at this

/-- The Euler product `∏_p (1 − λ_pX + c_pX²)⁻¹`. -/
noncomputable def heckeEuler (lam c : ℕ → ℤ) : ArithmeticFunction ℤ :=
  eulerProduct fun q : Nat.Primes ↦
    ofPowerSeries q (invOfUnit (TauTrack.heckePoly (lam q) (c q)) 1)

theorem constantCoeff_heckeInv (lam c : ℕ → ℤ) (q : Nat.Primes) :
    constantCoeff (invOfUnit (TauTrack.heckePoly (lam q) (c q)) 1) = 1 := by
  simp

theorem heckeEuler_isMultiplicative (lam c : ℕ → ℤ) : (heckeEuler lam c).IsMultiplicative :=
  TauTrack.isMultiplicative_eulerProduct_ofPowerSeries _ (constantCoeff_heckeInv lam c)

/-- With the twist `tw = χ_t(p)pᵉ`, the ray factor is `1/L(s − e, χ_t)` times the eigenform's
Euler product. -/
theorem rayEuler_eq_twInv_mul (e t : ℕ) (lam c : ℕ → ℤ) :
    rayEuler (fun q ↦ twPow e t q) lam c = twInv e t * heckeEuler lam c := by
  refine TauTrack.eq_of_bell_eq (rayEuler_isMultiplicative _ lam c)
    ((twInv_isMultiplicative e t).mul (heckeEuler_isMultiplicative lam c)) fun p hp ↦ ?_
  rw [bell_rayEuler _ lam c hp, TauTrack.bell_mul hp, bell_twInv e t hp, heckeEuler,
    TauTrack.bell_eulerProduct _ (constantCoeff_heckeInv lam c) ⟨p, hp⟩, rayFactor]

/-- `χ_t(p)pᵉ ⋆ rayEuler = heckeEuler`: the twist adds back the Teichmüller factor. -/
theorem twPow_mul_rayEuler (e t : ℕ) (lam c : ℕ → ℤ) :
    twPow e t * rayEuler (fun q ↦ twPow e t q) lam c = heckeEuler lam c := by
  rw [rayEuler_eq_twInv_mul, ← mul_assoc, twPow_mul_twInv, one_mul]

/-- **The twisted lift** of a ray with Hecke data: `A_t = b(t) · ∏_p (1 − λ_pX + c_pX²)⁻¹`. -/
theorem twLift_eq_eulerProduct (e : ℕ) (b : ℕ → ℤ) (t : ℕ) (lam c : ℕ → ℤ)
    (h : ∀ p, p.Prime → RayAt b t p (twPow e t p) (lam p) (c p)) (n : ℕ) :
    twLift e b t n = b t * heckeEuler lam c n := by
  rw [← twPow_mul_rayEuler e t lam c, twLift, ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [ray_eq (tw := fun q ↦ twPow e t q) h]
  ring

/-- **The ray as a quotient of `L`-series**, formally: `b(t·□) = b(t) · (μχ_tmᵉ) ⋆ heckeEuler`,
i.e. `∑ b(tm²) m^{−s} = b(t) L(f, s)/L(s − e, χ_t)`. -/
theorem ray_eq_twInv_mul (e : ℕ) (b : ℕ → ℤ) (t : ℕ) (lam c : ℕ → ℤ)
    (h : ∀ p, p.Prime → RayAt b t p (twPow e t p) (lam p) (c p)) (n : ℕ) :
    ray b t n = b t * (twInv e t * heckeEuler lam c) n := by
  rw [ray_eq (tw := fun q ↦ twPow e t q) h n, rayEuler_eq_twInv_mul, mul_comm]

/-! ## The local data from `T(p²)` -/

/-- **The Hecke operator `T(p²)` in weight `e + 3/2`** at an odd prime `p`, as an eigen-relation:
`b(p²n) + (−n/p) pᵉ b(n) + p^{2e+1} b(n/p²) = λ b(n)`, the last term only when `p² ∣ n`. -/
def HeckeRelW (e : ℕ) (b : ℕ → ℤ) (p : ℕ) (lam : ℤ) : Prop :=
  ∀ n : ℕ, b (p ^ 2 * n) + jacobiSym (-(n : ℤ)) p * (p : ℤ) ^ e * b n +
    (if p ^ 2 ∣ n then (p : ℤ) ^ (2 * e + 1) * b (n / p ^ 2) else 0) = lam * b n

/-- At `e = 4` this is `ShimuraLift.HeckeRel` (weight `11/2`). -/
theorem heckeRelW_four {b : ℕ → ℤ} {p : ℕ} {lam : ℤ} : HeckeRelW 4 b p lam ↔ HeckeRel b p lam :=
  Iff.rfl

theorem rayAt_of_heckeRelW {e : ℕ} {b : ℕ → ℤ} {t p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : ¬ p ^ 2 ∣ t) {lam : ℤ} (h : HeckeRelW e b p lam) :
    RayAt b t p (twPow e t p) lam ((p : ℤ) ^ (2 * e + 1)) where
  first m hm := by
    have e' := h (t * m ^ 2)
    have hJ : jacobiSym (-((t * m ^ 2 : ℕ) : ℤ)) p = rayChi t p := by
      have hcop : Int.gcd (m : ℤ) p = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
      rw [rayChi_apply]
      simp only [hp.odd_of_ne_two hp2, ↓reduceIte]
      rw [show -((t * m ^ 2 : ℕ) : ℤ) = -(t : ℤ) * (m : ℤ) ^ 2 by push_cast; ring,
        jacobiSym.mul_left, jacobiSym.sq_one' hcop, mul_one]
    have hnd : ¬ p ^ 2 ∣ t * m ^ 2 := fun hd ↦ ht <|
      (Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)).dvd_of_dvd_mul_right hd
    rw [hJ] at e'
    simp only [hnd, ↓reduceIte] at e'
    rw [twPow_apply, show t * (p * m) ^ 2 = p ^ 2 * (t * m ^ 2) by ring]
    linear_combination e'
  step m r hm := by
    have e' := h (t * (p ^ (r + 1) * m) ^ 2)
    have hpn : p ∣ t * (p ^ (r + 1) * m) ^ 2 :=
      Dvd.dvd.mul_left (dvd_pow (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
        two_ne_zero) _
    have hJ : jacobiSym (-((t * (p ^ (r + 1) * m) ^ 2 : ℕ) : ℤ)) p = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hp.ne_zero, ?_⟩
      rw [Int.neg_gcd, Int.gcd_natCast_natCast, Nat.gcd_eq_right hpn]
      exact hp.one_lt.ne'
    have hd : p ^ 2 ∣ t * (p ^ (r + 1) * m) ^ 2 :=
      ⟨t * (p ^ r * m) ^ 2, by ring⟩
    have hq : t * (p ^ (r + 1) * m) ^ 2 / p ^ 2 = t * (p ^ r * m) ^ 2 := by
      rw [show t * (p ^ (r + 1) * m) ^ 2 = p ^ 2 * (t * (p ^ r * m) ^ 2) by ring,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
    simp only [hd, ↓reduceIte] at e'
    rw [hJ, hq, show p ^ 2 * (t * (p ^ (r + 1) * m) ^ 2) = t * (p ^ (r + 2) * m) ^ 2 by
      ring] at e'
    linear_combination e'

/-- At `p = 2`, `b(4n) = λ₂ b(n)` gives the local factor `1/(1 − λ₂X)` on every class. -/
theorem rayAt_two (e : ℕ) {b : ℕ → ℤ} (t : ℕ) {lam2 : ℤ}
    (h2 : ∀ n, b (2 ^ 2 * n) = lam2 * b n) : RayAt b t 2 (twPow e t 2) lam2 0 where
  first m _ := by
    rw [show t * (2 * m) ^ 2 = 2 ^ 2 * (t * m ^ 2) by ring, h2, twPow_two, sub_zero]
  step m r _ := by
    rw [show t * (2 ^ (r + 2) * m) ^ 2 = 2 ^ 2 * (t * (2 ^ (r + 1) * m) ^ 2) by ring, h2]
    ring

/-- The local data: `λ₂` and `c₂ = 0` at `2`; `λ_p` and `c_p = p^{2e+1}` at odd `p`. -/
def lamW (lam2 : ℤ) (lam : ℕ → ℤ) (q : ℕ) : ℤ := if q = 2 then lam2 else lam q

def cW (e q : ℕ) : ℤ := if q = 2 then 0 else (q : ℤ) ^ (2 * e + 1)

theorem rayAt_of_rels (e : ℕ) {b : ℕ → ℤ} {t : ℕ} {lam2 : ℤ} {lam : ℕ → ℤ}
    (h2 : ∀ n, b (2 ^ 2 * n) = lam2 * b n)
    (hrel : ∀ p, p.Prime → p ≠ 2 → HeckeRelW e b p (lam p))
    (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) :
    ∀ p, p.Prime → RayAt b t p (twPow e t p) (lamW lam2 lam p) (cW e p) := by
  intro p hp
  by_cases h : p = 2
  · subst h
    simpa [lamW, cW] using rayAt_two e t h2
  · simpa [lamW, cW, h] using rayAt_of_heckeRelW hp h (ht p hp h) (hrel p hp h)

/-- **The twisted Shimura lift** in weight `e + 3/2`. If `b(4n) = λ₂ b(n)` and `b` satisfies the
`T(p²)` eigen-relations at every odd prime, then for every `t` with no odd square factor
`A_t(n) = ∑_{d ∣ n} χ_t(d)dᵉ b(tn²/d²) = b(t) a(n)`, with
`∑ a(n)n^{−s} = (1 − λ₂2^{−s})⁻¹ ∏_{p odd} (1 − λ_pp^{−s} + p^{2e+1−2s})⁻¹`. -/
theorem twLift_eq_of_heckeRelW (e : ℕ) (b : ℕ → ℤ) (t : ℕ) (lam2 : ℤ) (lam : ℕ → ℤ)
    (h2 : ∀ n, b (2 ^ 2 * n) = lam2 * b n)
    (hrel : ∀ p, p.Prime → p ≠ 2 → HeckeRelW e b p (lam p))
    (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) (n : ℕ) :
    twLift e b t n = b t * heckeEuler (lamW lam2 lam) (cW e) n :=
  twLift_eq_eulerProduct e b t _ _ (rayAt_of_rels e h2 hrel ht) n

/-- **The ray identity** in weight `e + 3/2`: `b(t m²) = b(t) · ((μχ_tmᵉ) ⋆ a)(m)`, i.e.
`∑_m b(tm²)m^{−s} = b(t) L(a, s)/L(s − e, χ_t)`. -/
theorem ray_eq_of_heckeRelW (e : ℕ) (b : ℕ → ℤ) (t : ℕ) (lam2 : ℤ) (lam : ℕ → ℤ)
    (h2 : ∀ n, b (2 ^ 2 * n) = lam2 * b n)
    (hrel : ∀ p, p.Prime → p ≠ 2 → HeckeRelW e b p (lam p))
    (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) {m : ℕ} (hm : m ≠ 0) :
    b (t * m ^ 2) = b t * (twInv e t * heckeEuler (lamW lam2 lam) (cW e)) m := by
  rw [← ray_apply b t hm]
  exact ray_eq_twInv_mul e b t _ _ (rayAt_of_rels e h2 hrel ht) m

theorem not_sq_dvd_one {p : ℕ} (hp : p.Prime) : ¬ p ^ 2 ∣ 1 := fun h ↦
  (Nat.one_lt_pow two_ne_zero hp.one_lt).ne' (Nat.eq_one_of_dvd_one h)

/-- **The independence of `t`**: every square class lifts to the same form,
`b(1) A_t = b(t) A_1`. -/
theorem twLift_mul_eq (e : ℕ) (b : ℕ → ℤ) (t : ℕ) (lam2 : ℤ) (lam : ℕ → ℤ)
    (h2 : ∀ n, b (2 ^ 2 * n) = lam2 * b n)
    (hrel : ∀ p, p.Prime → p ≠ 2 → HeckeRelW e b p (lam p))
    (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) (n : ℕ) :
    b 1 * twLift e b t n = b t * twLift e b 1 n := by
  rw [twLift_eq_of_heckeRelW e b t lam2 lam h2 hrel ht,
    twLift_eq_of_heckeRelW e b 1 lam2 lam h2 hrel (fun p hp _ ↦ not_sq_dvd_one hp)]
  ring

/-! ## The ray as a quotient of `L`-series -/

theorem norm_rayChi_le (t n : ℕ) : ‖((rayChi t n : ℤ) : ℂ)‖ ≤ 1 := by
  rcases rayChi_trichotomy t n with h | h | h <;> simp [h]

theorem norm_twPow_le (e t n : ℕ) : ‖((twPow e t n : ℤ) : ℂ)‖ ≤ (n : ℝ) ^ e := by
  rw [twPow_apply, Int.cast_mul, norm_mul]
  push_cast
  rw [norm_pow, Complex.norm_natCast]
  exact mul_le_of_le_one_left (by positivity) (norm_rayChi_le t n)

theorem norm_twInv_le (e t n : ℕ) : ‖((twInv e t n : ℤ) : ℂ)‖ ≤ (n : ℝ) ^ e := by
  rw [twInv, pmul_apply, Int.cast_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_twPow_le e t n)
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one

theorem LSeriesSummable_of_pow_bound {f : ℕ → ℂ} {e : ℕ} (C : ℝ)
    (hf : ∀ n, n ≠ 0 → ‖f n‖ ≤ C * (n : ℝ) ^ e) {s : ℂ} (hs : (e : ℝ) + 1 < s.re) :
    LSeriesSummable f s :=
  LSeriesSummable_of_le_const_mul_rpow hs ⟨C, fun n hn ↦ by
    rw [show (e : ℝ) + 1 - 1 = (e : ℕ) by ring, Real.rpow_natCast]
    exact hf n hn⟩

theorem LSeriesSummable_twPow (e t : ℕ) {s : ℂ} (hs : (e : ℝ) + 1 < s.re) :
    LSeriesSummable (fun n ↦ ((twPow e t n : ℤ) : ℂ)) s :=
  LSeriesSummable_of_pow_bound 1 (fun n _ ↦ by rw [one_mul]; exact norm_twPow_le e t n) hs

theorem LSeriesSummable_twInv (e t : ℕ) {s : ℂ} (hs : (e : ℝ) + 1 < s.re) :
    LSeriesSummable (fun n ↦ ((twInv e t n : ℤ) : ℂ)) s :=
  LSeriesSummable_of_pow_bound 1 (fun n _ ↦ by rw [one_mul]; exact norm_twInv_le e t n) hs

/-- `∑ χ_t(n)nᵉ n^{−s} = L(s − e, χ_t)`. -/
theorem LSeries_twPow (e t : ℕ) (s : ℂ) :
    LSeries (fun n ↦ ((twPow e t n : ℤ) : ℂ)) s =
      LSeries (fun n ↦ ((rayChi t n : ℤ) : ℂ)) (s - e) := by
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, twPow_apply, Int.cast_mul,
    Complex.cpow_sub _ _ hn', Complex.cpow_natCast]
  push_cast
  field_simp

/-- `L(s − e, χ_t) · ∑ μ(n)χ_t(n)nᵉ n^{−s} = 1` for `Re s > e + 1`. -/
theorem LSeries_twPow_mul_twInv (e t : ℕ) {s : ℂ} (hs : (e : ℝ) + 1 < s.re) :
    LSeries (fun n ↦ ((twPow e t n : ℤ) : ℂ)) s *
      LSeries (fun n ↦ ((twInv e t n : ℤ) : ℂ)) s = 1 := by
  have h := LSeries_mul' (f := ((twPow e t : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (g := ((twInv e t : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (s := s)
    (by simpa [intCoe_apply] using LSeriesSummable_twPow e t hs)
    (by simpa [intCoe_apply] using LSeriesSummable_twInv e t hs)
  rw [← intCoe_mul, twPow_mul_twInv, intCoe_one, one_eq_delta, LSeries_delta,
    Pi.one_apply] at h
  simpa [intCoe_apply] using h.symm

theorem LSeries_twPow_ne_zero (e t : ℕ) {s : ℂ} (hs : (e : ℝ) + 1 < s.re) :
    LSeries (fun n ↦ ((twPow e t n : ℤ) : ℂ)) s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (LSeries_twPow_mul_twInv e t hs)

/-- **The ray series as a quotient of `L`-series**: where `∑ b(tm²)m^{−s}` converges and
`Re s > e + 1`, `∑_m b(tm²)m^{−s} = b(t) L(a, s)/L(s − e, χ_t)`. -/
theorem LSeries_ray (e : ℕ) (b : ℕ → ℤ) (t : ℕ) (lam c : ℕ → ℤ)
    (h : ∀ p, p.Prime → RayAt b t p (twPow e t p) (lam p) (c p)) {s : ℂ}
    (hs : (e : ℝ) + 1 < s.re) (hray : LSeriesSummable (fun m ↦ ((ray b t m : ℤ) : ℂ)) s) :
    LSeries (fun m ↦ ((ray b t m : ℤ) : ℂ)) s =
      b t * LSeries (fun n ↦ ((heckeEuler lam c n : ℤ) : ℂ)) s /
        LSeries (fun n ↦ ((twPow e t n : ℤ) : ℂ)) s := by
  rw [eq_div_iff (LSeries_twPow_ne_zero e t hs)]
  have hm := LSeries_mul' (f := ((twPow e t : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (g := ((ray b t : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (s := s)
    (by simpa [intCoe_apply] using LSeriesSummable_twPow e t hs)
    (by simpa [intCoe_apply] using hray)
  rw [← intCoe_mul] at hm
  simp only [intCoe_apply] at hm
  rw [mul_comm, ← hm]
  have hc : (fun n ↦ (((twPow e t * ray b t) n : ℤ) : ℂ)) =
      (b t : ℂ) • fun n ↦ ((heckeEuler lam c n : ℤ) : ℂ) := by
    ext n
    rw [← twLift, twLift_eq_eulerProduct e b t lam c h n, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  rw [hc, LSeries_smul]

/-! ## Growth of the ternary sums and the `L`-series of the weight-`11/2` rays -/

theorem card_shell3_le (n : ℕ) : ((shell3 n).card : ℝ) ≤ (2 * n + 1) ^ 3 := by
  have h := card_filter_le (Fintype.piFinset fun _ : Fin 3 ↦ Icc (-(n : ℤ)) n)
    fun x ↦ ∑ i, x i ^ 2 = n
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc,
    show (n : ℤ) + 1 - -(n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    at h
  exact_mod_cast h

theorem abs_P4Z_le (y : Fin 3 → ℤ) :
    |P4Z y| ≤ 5 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 2 := by
  rw [abs_le]
  constructor <;> unfold P4Z <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2),
    mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 1)), mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2)),
    mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 2)), pow_two_nonneg (y 0 ^ 2),
    pow_two_nonneg (y 1 ^ 2), pow_two_nonneg (y 2 ^ 2)]

theorem abs_cubeSum_P4Z_le (n : ℕ) : |(cubeSum P4Z n : ℝ)| ≤ 5 * n ^ 2 * (2 * n + 1) ^ 3 := by
  have h1 : |(cubeSum P4Z n : ℝ)| ≤ ∑ y ∈ shell3 n, |(P4Z y : ℝ)| := by
    rw [cubeSum, Int.cast_sum]
    exact abs_sum_le_sum_abs _ _
  have h2 : ∀ y ∈ shell3 n, |(P4Z y : ℝ)| ≤ 5 * n ^ 2 := by
    intro y hy
    have := abs_P4Z_le y
    rw [mem_shell3, Fin.sum_univ_three] at hy
    rw [hy] at this
    exact_mod_cast this
  calc |(cubeSum P4Z n : ℝ)| ≤ ∑ y ∈ shell3 n, |(P4Z y : ℝ)| := h1
    _ ≤ (shell3 n).card * (5 * n ^ 2) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ h2
    _ ≤ (2 * n + 1) ^ 3 * (5 * n ^ 2) :=
        mul_le_mul_of_nonneg_right (card_shell3_le n) (by positivity)
    _ = 5 * n ^ 2 * (2 * n + 1) ^ 3 := by ring

theorem norm_ray_P4Z_le (t m : ℕ) (hm : m ≠ 0) :
    ‖((ray (cubeSum P4Z) t m : ℤ) : ℂ)‖ ≤ 5 * t ^ 2 * (2 * t + 1) ^ 3 * (m : ℝ) ^ 10 := by
  rw [ray_apply _ t hm, Complex.norm_intCast]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have h := abs_cubeSum_P4Z_le (t * m ^ 2)
  push_cast at h
  refine h.trans ?_
  have h3 : 2 * ((t : ℝ) * m ^ 2) + 1 ≤ (2 * t + 1) * m ^ 2 := by nlinarith
  calc 5 * ((t : ℝ) * m ^ 2) ^ 2 * (2 * (t * m ^ 2) + 1) ^ 3
      ≤ 5 * ((t : ℝ) * m ^ 2) ^ 2 * ((2 * t + 1) * m ^ 2) ^ 3 := by gcongr
    _ = 5 * t ^ 2 * (2 * t + 1) ^ 3 * (m : ℝ) ^ 10 := by ring

/-- **The weight-`11/2` rays as quotients of `L`-series.** Given the `T(p²)` relations at odd
`p`, for every `t` with no odd square factor and `Re s > 11`,
`∑_m b(tm²) m^{−s} = b(t) L(a, s)/L(s − 4, χ_t)`, `b(n) = ∑_{|y|² = n} P₄(y)`, with
`∑ a(n)n^{−s} = (1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_pp^{−s} + p^{9−2s})⁻¹`. -/
theorem LSeries_ray_P4Z (lam : ℕ → ℤ)
    (hrel : ∀ p, p.Prime → p ≠ 2 → HeckeRel (cubeSum P4Z) p (lam p)) {t : ℕ}
    (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) {s : ℂ} (hs : 11 < s.re) :
    LSeries (fun m ↦ ((ray (cubeSum P4Z) t m : ℤ) : ℂ)) s =
      cubeSum P4Z t * LSeries (fun n ↦ ((heckeEuler (lamW 16 lam) (cW 4) n : ℤ) : ℂ)) s /
        LSeries (fun m ↦ ((rayChi t m : ℤ) : ℂ)) (s - 4) := by
  rw [show s - 4 = s - ((4 : ℕ) : ℂ) by norm_num, ← LSeries_twPow]
  refine LSeries_ray 4 _ t _ _ (rayAt_of_rels 4 (cubeSum_four_mul P4Z_smul) hrel ht)
    (by push_cast; linarith) ?_
  exact LSeriesSummable_of_pow_bound (e := 10) _ (norm_ray_P4Z_le t)
    (by push_cast; linarith)

/-! ## Weight `11/2`: every class lifts to the Hurwitz theta series -/

/-- **Every square class of a degree-4 ternary theta series lifts to the same quaternionic theta
series.** Given the `T(p²)` relations at odd `p`, for every `t` with no odd square factor,
`4 b_F(1) A_t(n) = b_F(t) ∑_{N(γ) = n} F(γiγ̄)`. -/
theorem hurwitz_twLift {F : (Fin 3 → ℤ) → ℤ} (hF : ∀ (d : ℤ) y, F (d • y) = d ^ 4 * F y)
    (lam : ℕ → ℤ) (hrel : ∀ p, p.Prime → p ≠ 2 → HeckeRel (cubeSum F) p (lam p)) {t : ℕ}
    (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) {n : ℕ} (hn : 0 < n) :
    4 * cubeSum F 1 * twLift 4 (cubeSum F) t n = cubeSum F t * ∑ V ∈ hur n, F (hopfH V) := by
  rw [sum_hur_eq_lift hF hn, ← twLift_four_one, mul_assoc,
    twLift_mul_eq 4 (cubeSum F) t 16 lam (cubeSum_four_mul hF) hrel ht n]
  ring

/-! ## Weight `3/2`: Hurwitz's recursion for `r₃` -/

/-- At `e = 0`, `λ = p + 1` the relation is Hurwitz's recursion
`r(p²n) = (p + 1 − (−n/p)) r(n) − p r(n/p²)` (the form of `S73.RayEuler.HurwitzRecAt`). -/
theorem heckeRelW_zero_iff {b : ℕ → ℤ} {p : ℕ} :
    HeckeRelW 0 b p (p + 1) ↔ ∀ n : ℕ, b (p ^ 2 * n) = ((p : ℤ) + 1 - jacobiSym (-(n : ℤ)) p) *
      b n - if p ^ 2 ∣ n then (p : ℤ) * b (n / p ^ 2) else 0 := by
  refine forall_congr' fun n ↦ ?_
  split_ifs <;> constructor <;> intro h <;> simp only [pow_zero, mul_one, mul_zero, add_zero,
    zero_add, pow_one] at h ⊢ <;> linear_combination h

/-- `b(4n) = c b(n)` whenever `F(2y) = c F(y)`; for `F = 1` this is `r₃(4n) = r₃(n)`. -/
theorem cubeSum_four_mul_of {F : (Fin 3 → ℤ) → ℤ} {c : ℤ} (hF : ∀ y, F ((2 : ℤ) • y) = c * F y)
    (n : ℕ) : cubeSum F (2 ^ 2 * n) = c * cubeSum F n := by
  have e := sum_shell3_dvd (d := 2) (by norm_num) n F
  simp only [Nat.cast_ofNat] at e
  rw [filter_true_of_mem fun x hx ↦ two_dvd_of_shell_four hx] at e
  rw [cubeSum, e, cubeSum, Finset.mul_sum]
  exact sum_congr rfl fun y _ ↦ hF y

/-- `r₃(n) = #{y ∈ ℤ³ : |y|² = n}`. -/
def r3 (n : ℕ) : ℤ := cubeSum (fun _ ↦ 1) n

/-- **The ray of `r₃`** (Hurwitz; Cohen–Eisenstein in weight `3/2`): given Hurwitz's recursion at
every odd prime, for every `t` with no odd square factor and every `m ≥ 1`,
`r₃(tm²) = r₃(t)·((μχ_t) ⋆ a)(m)` with `∑ a(m)m^{−s} = (1 − 2^{−s})⁻¹ ∏_{p odd}
((1 − p^{−s})(1 − p^{1−s}))⁻¹ = (1 − 2^{1−s}) ζ(s) ζ(s − 1)`. -/
theorem r3_ray (hrec : ∀ p, p.Prime → p ≠ 2 → HeckeRelW 0 r3 p (p + 1)) {t : ℕ}
    (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) {m : ℕ} (hm : m ≠ 0) :
    r3 (t * m ^ 2) = r3 t * (twInv 0 t * heckeEuler (lamW 1 fun p ↦ p + 1) (cW 0)) m :=
  ray_eq_of_heckeRelW 0 r3 t 1 (fun p ↦ p + 1)
    (fun n ↦ cubeSum_four_mul_of (F := fun _ ↦ 1) (c := 1) (fun _ ↦ (one_mul 1).symm) n)
    hrec ht hm

/-! ## The empty classes: `t ≡ 7 (mod 8)` -/

theorem sq_emod_eight (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  rcases (show a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨
      a % 8 = 6 ∨ a % 8 = 7 by omega) with h | h | h | h | h | h | h | h <;>
    simp [pow_two, Int.mul_emod, h]

/-- No sum of three squares is `7 mod 8`. -/
theorem shell3_eq_empty {n : ℕ} (hn : n % 8 = 7) : shell3 n = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_shell3, Fin.sum_univ_three] at hx
  have h0 := sq_emod_eight (x 0)
  have h1 := sq_emod_eight (x 1)
  have h2 := sq_emod_eight (x 2)
  generalize x 0 ^ 2 = s0 at hx h0
  generalize x 1 ^ 2 = s1 at hx h1
  generalize x 2 ^ 2 = s2 at hx h2
  omega

/-- **The empty classes.** If `t ≡ 7 (mod 8)` and `F(2y) = cF(y)`, then `b_F(tm²) = 0` for every
`m`: the whole class `t·□` vanishes. For `P₄` these are the classes where the root number of
`L(f ⊗ χ_{−t}, s)` is `−1`, so that the central value vanishes (calibration, Note 10). -/
theorem cubeSum_class_seven {F : (Fin 3 → ℤ) → ℤ} {c : ℤ} (hF : ∀ y, F ((2 : ℤ) • y) = c * F y)
    {t : ℕ} (ht : t % 8 = 7) {m : ℕ} (hm : m ≠ 0) : cubeSum F (t * m ^ 2) = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show t * (k + k) ^ 2 = 2 ^ 2 * (t * k ^ 2) by ring, cubeSum_four_mul_of hF,
        ih k (by omega) (by omega), mul_zero]
    · rw [cubeSum, shell3_eq_empty, sum_empty]
      have h8 : (2 * k + 1) ^ 2 % 8 = 1 := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> ring_nf <;> omega
      rw [Nat.mul_mod, h8, ht]

/-- The easy half of Legendre's three-square theorem: `r₃(4ʲ(8k + 7)) = 0`, as `r₃(tm²) = 0` for
`t ≡ 7 (mod 8)`, `m ≥ 1`. -/
theorem r3_class_seven {t : ℕ} (ht : t % 8 = 7) {m : ℕ} (hm : m ≠ 0) : r3 (t * m ^ 2) = 0 :=
  cubeSum_class_seven (F := fun _ ↦ 1) (c := 1) (fun _ ↦ (one_mul 1).symm) ht hm

end TauTrack.Braiding.ShimuraRay
