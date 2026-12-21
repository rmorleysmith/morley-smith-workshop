module

public import Mathlib
public import TauTrack.Braiding.HopfCount
public import TauTrack.CauchyDirichlet.IsogenyCycles
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.Zeta12.JacobiHecke

/-!
# The Shimura lift as a quaternionic theta series

The ternary theta series `∑ b_F(n) qⁿ`, `b_F(n) = ∑_{|y|² = n} F(y)` with `F` a harmonic of
degree `4` on `ℤ³`, has weight `3/2 + 4 = 11/2`. Its Shimura lift (with `t = 1`) has coefficients
`A(n) = ∑_{d ∣ n} χ₄(d) d⁴ b_F(n²/d²)`. This file proves:

* `sum_r₂_content`, `sum_hur_eq_lift`: **the lift is a quaternionic theta series**,
  `∑_{N(γ) = n} F(γiγ̄) = 4 A(n)` over the Hurwitz order, for every `F` homogeneous of degree `4`.
  The input is the Hopf count `#{γ : N(γ) = n, γiγ̄ = x} = r₂(c(x))` of `HopfCount.lean` and
  `r₂(c) = 4 ∑_{d ∣ c} χ₄(d)`.
* `lift_eq_eulerProduct`: **the formal lift.** If `b` satisfies Hecke relations at every prime
  (`HeckeAt`), then `A = b(1) · ∏_p (1 − λ_p p^{−s} + c_p p^{−2s})⁻¹`, through the Bell series of
  `n ↦ b(n²)`, which is `b(1)(1 − χ₄(p)p⁴X)/(1 − λ_pX + c_pX²)` at each `p`.
* `heckeAt_two`, `heckeAt_of_rel`: the local data from `b_F(4n) = 16 b_F(n)` at `p = 2`, and from
  the `T(p²)` eigen-relation `HeckeRel` at odd `p`, with `c_p = p⁹`.
* `hurwitz_eq_eulerProduct`: **the joint statement.** Given the `T(p²)` relations with eigenvalues
  `λ_p` at odd `p`, `∑_{N(γ) = n} F(γiγ̄) = 4 b_F(1) a(n)` with
  `∑ a(n) n^{−s} = (1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_p p^{−s} + p^{9−2s})⁻¹`.
* `P4Z`, `cubeSum_P4Z_one`, `heckeRel_three_one`: the cubic harmonic (`S73`'s normalisation),
  `b(1) = 12`, and a kernel-checked instance of `HeckeRel` at `p = 3`, `λ₃ = −156`.

The `T(p²)` relations for `F = P₄` at every odd prime are a hypothesis here. S73 proves them from
Pall's quaternion-neighbour count (`S73/JointHecke.heckeRel_P4Z`, which imports this file), and
`JointHecke.joint_weight_ten` discharges the hypothesis of `HurwitzTheta.hasSum_eulerProduct`.

Credits: Shimura (1973) for the correspondence; Niwa (1975) and Shintani (1975) for theta lifts;
Kohnen (1980) for the plus space; Hurwitz (1919) for the order; Pall (1940) and Venkov (1929) for
the quaternionic counts; Ponomarev (1970s) for ternary theta series and quaternion algebras. The
Euler product is built on `TauTrack.CauchyDirichlet.Bell` and Mathlib's `eulerProduct`.
-/

@[expose] public section

namespace TauTrack.Braiding.ShimuraLift

open Finset TauTrack.Braiding.HopfCount ArithmeticFunction PowerSeries

/-- The points of the shell `|x|² = d²m` divisible by `d` are `d • (shell m)`. -/
theorem sum_shell3_dvd {R : Type*} [AddCommMonoid R] {d : ℕ} (hd : 0 < d) (m : ℕ)
    (F : (Fin 3 → ℤ) → R) :
    ∑ x ∈ (shell3 (d ^ 2 * m)).filter (fun x ↦ ∀ i, (d : ℤ) ∣ x i), F x =
      ∑ y ∈ shell3 m, F ((d : ℤ) • y) := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (shell3 (d ^ 2 * m)).filter (fun x ↦ ∀ i, (d : ℤ) ∣ x i) =
      (shell3 m).image ((d : ℤ) • ·) := by
    ext x
    simp only [mem_filter, mem_shell3, mem_image]
    constructor
    · rintro ⟨hx, hdx⟩
      refine ⟨fun i ↦ x i / d, ?_, ?_⟩
      · have : ∀ i, x i = d * (x i / d) := fun i ↦ (Int.mul_ediv_cancel' (hdx i)).symm
        rw [Fin.sum_univ_three] at hx ⊢
        rw [this 0, this 1, this 2] at hx
        push_cast at hx
        have : (d : ℤ) ^ 2 * ((x 0 / d) ^ 2 + (x 1 / d) ^ 2 + (x 2 / d) ^ 2) =
            (d : ℤ) ^ 2 * m := by linear_combination hx
        exact mul_left_cancel₀ (pow_ne_zero 2 hd') this
      · funext i
        simp [Int.mul_ediv_cancel' (hdx i)]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, fun i ↦ ⟨y i, by simp⟩⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, hy]
      push_cast; ring
  rw [e, sum_image]
  intro a _ b _ h
  exact smul_right_injective _ hd' h

theorem content_ne_zero {n : ℕ} (hn : 0 < n) {x : Fin 3 → ℤ} (hx : x ∈ shell3 (n ^ 2)) :
    content x ≠ 0 := by
  intro h
  have : ∀ i, x i = 0 := fun i ↦ by
    have := content_dvd x i
    rw [h] at this
    simpa using this
  rw [mem_shell3] at hx
  have h0 : ((n ^ 2 : ℕ) : ℤ) = 0 := by rw [← hx]; simp [this]
  have h1 : n ^ 2 = 0 := by exact_mod_cast h0
  exact (pow_pos hn 2).ne' h1

/-- A divisor of every coordinate of a point of `|x|² = n²` divides `n`. -/
theorem dvd_of_dvd_coords {n d : ℕ} {x : Fin 3 → ℤ} (hx : x ∈ shell3 (n ^ 2))
    (h : ∀ i, (d : ℤ) ∣ x i) : d ∣ n := by
  rw [mem_shell3] at hx
  have h2 : (d : ℤ) ^ 2 ∣ (n : ℤ) ^ 2 := by
    rw [show (n : ℤ) ^ 2 = ((n ^ 2 : ℕ) : ℤ) by push_cast; rfl, ← hx]
    exact Finset.dvd_sum fun i _ ↦ pow_dvd_pow_of_dvd (h i) 2
  exact (Nat.pow_dvd_pow_iff two_ne_zero).mp (by exact_mod_cast h2)

/-- **The coefficient identity.** For `F` homogeneous of degree `4`,
`∑_{|x|² = n²} r₂(c(x)) F(x) = 4 ∑_{d ∣ n} χ₄(d) d⁴ ∑_{|y|² = (n/d)²} F(y)`. -/
theorem sum_r₂_content {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (F : (Fin 3 → ℤ) → R) (hF : ∀ (d : ℤ) y, F (d • y) = (d : R) ^ 4 * F y) :
    ∑ x ∈ shell3 (n ^ 2), (S48.r₂ (content x) : R) * F x =
      4 * ∑ d ∈ n.divisors, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : R) * (d : R) ^ 4 *
        ∑ y ∈ shell3 ((n / d) ^ 2), F y := by
  have step1 : ∀ x ∈ shell3 (n ^ 2), (S48.r₂ (content x) : R) * F x =
      4 * ∑ d ∈ (content x).divisors, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : R) * F x := by
    intro x hx
    have e := CauchyDirichlet.r₂_eq (content_ne_zero hn hx)
    rw [CauchyDirichlet.gaussAF_apply] at e
    have e' : (S48.r₂ (content x) : R) = 4 * ∑ d ∈ (content x).divisors,
        ((ZMod.χ₄ (d : ZMod 4) : ℤ) : R) := by
      have := congrArg (Int.cast : ℤ → R) e
      push_cast at this
      exact this
    rw [e', mul_assoc, Finset.sum_mul]
  rw [sum_congr rfl step1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm' (t' := n.divisors)
    (s' := fun d ↦ (shell3 (n ^ 2)).filter fun x ↦ ∀ i, (d : ℤ) ∣ x i)]
  · refine sum_congr rfl fun d hd ↦ ?_
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    rw [← Finset.mul_sum, mul_assoc]
    congr 1
    have e : n ^ 2 = d ^ 2 * (n / d) ^ 2 := by
      rw [← mul_pow, Nat.mul_div_cancel' hdn]
    rw [e, sum_shell3_dvd hd0, Finset.mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hF]
    push_cast
    ring
  · intro x d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hx, hdc, -⟩
      have hdx : ∀ i, (d : ℤ) ∣ x i := fun i ↦
        (Int.natCast_dvd_natCast.mpr hdc).trans (content_dvd x i)
      exact ⟨⟨hx, hdx⟩, dvd_of_dvd_coords hx hdx, hn.ne'⟩
    · rintro ⟨⟨hx, hdx⟩, -, -⟩
      exact ⟨hx, Int.natCast_dvd_natCast.mp (dvd_content hdx), content_ne_zero hn hx⟩

/-! ## The formal lift -/

/-- `d ↦ χ₄(d) d⁴`, the twisting factor of the lift in weight `11/2`. -/
def chiPow : ArithmeticFunction ℤ := ⟨fun n ↦ ZMod.χ₄ (n : ZMod 4) * (n : ℤ) ^ 4, by simp⟩

@[simp] theorem chiPow_apply (n : ℕ) : chiPow n = ZMod.χ₄ (n : ZMod 4) * (n : ℤ) ^ 4 := rfl

theorem chiPow_mul (m n : ℕ) : chiPow (m * n) = chiPow m * chiPow n := by
  simp only [chiPow_apply, Nat.cast_mul, map_mul]
  ring

theorem chiPow_isMultiplicative : chiPow.IsMultiplicative :=
  ⟨by simp, fun {m n} _ ↦ chiPow_mul m n⟩

theorem chiPow_pow (p k : ℕ) : chiPow (p ^ k) = chiPow p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, chiPow_mul, ih, pow_succ]

/-- `n ↦ b(n²)` as an arithmetic function. -/
def sqAF (b : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n ↦ if n = 0 then 0 else b (n ^ 2), by simp⟩

theorem sqAF_apply (b : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) : sqAF b n = b (n ^ 2) := by simp [sqAF, hn]

/-- **The Shimura lift** of `∑ b(n) qⁿ` in weight `11/2` (with `t = 1`):
`A(n) = ∑_{d ∣ n} χ₄(d) d⁴ b(n²/d²)`, the Dirichlet product of `χ₄(d)d⁴` and `b(n²)`. -/
def lift (b : ℕ → ℤ) : ArithmeticFunction ℤ := chiPow * sqAF b

theorem lift_apply (b : ℕ → ℤ) (n : ℕ) :
    lift b n = ∑ d ∈ n.divisors, chiPow d * b ((n / d) ^ 2) := by
  rw [lift, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a c ↦ chiPow a * sqAF b c)]
  refine sum_congr rfl fun d hd ↦ ?_
  have hn := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have : n / d ≠ 0 := by
    have := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    omega
  rw [sqAF_apply b this]

/-- The theta coefficients `b_F(m) = ∑_{|y|² = m} F(y)`. -/
def cubeSum (F : (Fin 3 → ℤ) → ℤ) (m : ℕ) : ℤ := ∑ y ∈ shell3 m, F y

/-- **Quaternionic theta = Shimura lift.** For `F` homogeneous of degree `4`,
`∑_{N(γ) = n} F(γiγ̄) = 4 A(n)` over the Hurwitz quaternions, `A` the lift of `b_F`. -/
theorem sum_hur_eq_lift {F : (Fin 3 → ℤ) → ℤ} (hF : ∀ (d : ℤ) y, F (d • y) = d ^ 4 * F y)
    {n : ℕ} (hn : 0 < n) :
    ∑ V ∈ hur n, F (hopfH V) = 4 * lift (cubeSum F) n := by
  rw [sum_hur_hopf hn, lift_apply]
  simp_rw [nsmul_eq_mul]
  rw [sum_r₂_content hn F (by simpa using hF)]
  simp [cubeSum, chiPow_apply, mul_assoc]

/-! ## The Euler product from Hecke relations -/

/-- **Hecke data at a prime `p`** for the coefficients `b(m²p^{2r})`, `p ∤ m`:
`b(p²m²) = (λ − χ₄(p)p⁴) b(m²)` and `b(p^{2r+4}m²) = λ b(p^{2r+2}m²) − c b(p^{2r}m²)`. -/
structure HeckeAt (b : ℕ → ℤ) (p : ℕ) (lam c : ℤ) : Prop where
  first : ∀ m, ¬ p ∣ m → b (p ^ 2 * m ^ 2) = (lam - chiPow p) * b (m ^ 2)
  step : ∀ m r, ¬ p ∣ m → b (p ^ (2 * (r + 2)) * m ^ 2) =
    lam * b (p ^ (2 * (r + 1)) * m ^ 2) - c * b (p ^ (2 * r) * m ^ 2)

/-- The local factor of `n ↦ b(n²)/b(1)`: `(1 − χ₄(p)p⁴X)/(1 − λX + cX²)`. -/
noncomputable def sqFactor (lam c : ℕ → ℤ) (q : ℕ) : ℤ⟦X⟧ :=
  TauTrack.heckePoly (chiPow q) 0 * invOfUnit (TauTrack.heckePoly (lam q) (c q)) 1

theorem constantCoeff_sqFactor (lam c : ℕ → ℤ) (q : ℕ) : constantCoeff (sqFactor lam c q) = 1 := by
  simp [sqFactor, TauTrack.heckePoly]

/-- The multiplicative function with local factors `sqFactor`. -/
noncomputable def sqEuler (lam c : ℕ → ℤ) : ArithmeticFunction ℤ :=
  eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (sqFactor lam c q)

theorem sqEuler_isMultiplicative (lam c : ℕ → ℤ) : (sqEuler lam c).IsMultiplicative :=
  TauTrack.isMultiplicative_eulerProduct_ofPowerSeries _ fun q ↦ constantCoeff_sqFactor lam c q

theorem bell_sqEuler (lam c : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    TauTrack.bell p (sqEuler lam c) * TauTrack.heckePoly (lam p) (c p) =
      TauTrack.heckePoly (chiPow p) 0 := by
  have := TauTrack.bell_eulerProduct (fun q : Nat.Primes ↦ sqFactor lam c q)
    (fun q ↦ constantCoeff_sqFactor lam c q) ⟨p, hp⟩
  rw [sqEuler, this, sqFactor, mul_assoc, mul_comm (invOfUnit _ _), mul_invOfUnit _ _ (by
    simp [TauTrack.heckePoly]), mul_one]

theorem sqEuler_rec (lam c : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    sqEuler lam c 1 = 1 ∧ sqEuler lam c p = lam p - chiPow p ∧ ∀ e,
      sqEuler lam c (p ^ (e + 2)) =
        lam p * sqEuler lam c (p ^ (e + 1)) - c p * sqEuler lam c (p ^ e) := by
  have h := bell_sqEuler lam c hp
  have hn := fun n ↦ congrArg (PowerSeries.coeff n) h
  simp only [TauTrack.coeff_mul_heckePoly, TauTrack.coeff_bell] at hn
  have h0 := hn 0
  have h1 := hn 1
  simp [TauTrack.heckePoly, -chiPow_apply] at h0 h1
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

/-- Along the powers of `p`, `b(p^{2r}m²) = H(p^r) b(m²)`. -/
theorem sq_local {b : ℕ → ℤ} {lam c : ℕ → ℤ} {p : ℕ} (hp : p.Prime)
    (h : HeckeAt b p (lam p) (c p)) {m : ℕ} (hm : ¬ p ∣ m) :
    ∀ r, b (p ^ (2 * r) * m ^ 2) = sqEuler lam c (p ^ r) * b (m ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := sqEuler_rec lam c hp
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp [h0]
    | 1 => simp [h.first m hm, h1]
    | r + 2 =>
      rw [h.step m r hm, ih (r + 1) (by omega), ih r (by omega), h2]
      ring

/-- A function that factors along every prime power is `f(1)` times a multiplicative one. -/
theorem eq_mul_of_local {f H : ArithmeticFunction ℤ} (hH : H.IsMultiplicative)
    (hloc : ∀ p k m, p.Prime → ¬ p ∣ m → f (p ^ k * m) = H (p ^ k) * f m) (n : ℕ) :
    f n = H n * f 1 := by
  have key : ∀ a, a ≠ 0 → ∀ m, Nat.Coprime a m → f (a * m) = H a * f m := by
    intro a
    induction a using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      intro _ m hm
      exact hloc p k m hp fun hpm ↦ by
        have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hm
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hpm)
    | zero => intro h; exact absurd rfl h
    | one => intro _ m _; simp [hH.map_one]
    | coprime a b _ _ hab iha ihb =>
      intro hab0 m hm
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      have ham : Nat.Coprime a (b * m) :=
        Nat.Coprime.mul_right hab (Nat.Coprime.coprime_mul_right hm)
      have hbm : Nat.Coprime b m := Nat.Coprime.coprime_mul_left hm
      rw [mul_assoc, iha ha0 _ ham, ihb hb0 _ hbm, hH.map_mul_of_coprime hab, mul_assoc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simpa using key n hn.ne' 1 (Nat.coprime_one_right n)

/-- **The formal Shimura lift.** If the coefficients `b` satisfy Hecke relations at every
prime, the lift is `b(1)` times the Euler product `∏_p (1 − λ_p p^{−s} + c_p p^{−2s})⁻¹`. -/
theorem lift_eq_eulerProduct (b : ℕ → ℤ) (lam c : ℕ → ℤ)
    (h : ∀ p, p.Prime → HeckeAt b p (lam p) (c p)) (n : ℕ) :
    lift b n = b 1 * eulerProduct (fun q : Nat.Primes ↦
      ofPowerSeries q (invOfUnit (TauTrack.heckePoly (lam q) (c q)) 1)) n := by
  set H := sqEuler lam c
  have hsq : ∀ n, sqAF b n = H n * b 1 := by
    intro n
    have := eq_mul_of_local (f := sqAF b) (sqEuler_isMultiplicative lam c) (fun p k m hp hpm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact absurd (dvd_zero p) hpm
      have hk : p ^ k * m ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm0.ne'
      rw [sqAF_apply b hk, sqAF_apply b hm0.ne', mul_pow, ← pow_mul, mul_comm k 2]
      exact sq_local hp (h p hp) hpm k) n
    rwa [sqAF_apply b one_ne_zero, one_pow] at this
  have hE : chiPow * H = eulerProduct (fun q : Nat.Primes ↦
      ofPowerSeries q (invOfUnit (TauTrack.heckePoly (lam q) (c q)) 1)) := by
    have hc : ∀ q : Nat.Primes,
        constantCoeff (invOfUnit (TauTrack.heckePoly (lam q) (c q)) 1) = 1 :=
      fun q ↦ by simp
    refine TauTrack.eq_of_bell_eq (chiPow_isMultiplicative.mul (sqEuler_isMultiplicative lam c))
      (TauTrack.isMultiplicative_eulerProduct_ofPowerSeries _ hc) fun p hp ↦ ?_
    rw [TauTrack.bell_eulerProduct _ hc ⟨p, hp⟩, TauTrack.bell_mul hp]
    have hg : TauTrack.bell p chiPow * TauTrack.heckePoly (chiPow p) 0 = 1 :=
      TauTrack.bell_mul_heckePoly_eq_one_iff.mpr ⟨by simp, rfl, fun e ↦ by
        rw [chiPow_pow, chiPow_pow]; ring⟩
    have hu := mul_invOfUnit (TauTrack.heckePoly (lam p) (c p)) 1 (by simp [TauTrack.heckePoly])
    set Q := TauTrack.heckePoly (lam p) (c p)
    calc TauTrack.bell p chiPow * TauTrack.bell p H
        = TauTrack.bell p chiPow * TauTrack.bell p H * (Q * invOfUnit Q 1) := by
          rw [hu, mul_one]
      _ = TauTrack.bell p chiPow * (TauTrack.bell p H * Q) * invOfUnit Q 1 := by ring
      _ = _ := by rw [bell_sqEuler lam c hp, hg, one_mul]
  rw [← hE, lift, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [hsq]
  ring

/-! ## The prime `2` and the `T(p²)` relations -/

theorem sq_emod_four (a : ℤ) : (a % 2 = 0 ∧ a ^ 2 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 2 % 4 = 1) := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | h
  · left
    refine ⟨by omega, ?_⟩
    rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring]
    simp
  · right
    exact ⟨Int.odd_iff.mp h, Int.sq_emod_four_eq_one_of_odd h⟩

/-- A sum of three squares divisible by `4` has all three even. -/
theorem two_dvd_of_shell_four {n : ℕ} {x : Fin 3 → ℤ} (hx : x ∈ shell3 (2 ^ 2 * n)) (i : Fin 3) :
    (2 : ℤ) ∣ x i := by
  rw [mem_shell3, Fin.sum_univ_three] at hx
  have h0 := sq_emod_four (x 0)
  have h1 := sq_emod_four (x 1)
  have h2 := sq_emod_four (x 2)
  generalize x 0 ^ 2 = s0 at hx h0
  generalize x 1 ^ 2 = s1 at hx h1
  generalize x 2 ^ 2 = s2 at hx h2
  push_cast at hx
  fin_cases i <;> simp <;> omega

/-- `b_F(4n) = 16 b_F(n)` for `F` homogeneous of degree `4`. -/
theorem cubeSum_four_mul {F : (Fin 3 → ℤ) → ℤ} (hF : ∀ (d : ℤ) y, F (d • y) = d ^ 4 * F y)
    (n : ℕ) : cubeSum F (2 ^ 2 * n) = 16 * cubeSum F n := by
  have e := sum_shell3_dvd (d := 2) (by norm_num) n F
  simp only [Nat.cast_ofNat] at e
  rw [filter_true_of_mem fun x hx ↦ two_dvd_of_shell_four hx] at e
  rw [cubeSum, e, cubeSum, Finset.mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [hF]
  norm_num

/-- At `p = 2` the lift has local factor `1/(1 − 16X)`: `λ₂ = 16`, `c₂ = 0`. -/
theorem heckeAt_two {F : (Fin 3 → ℤ) → ℤ} (hF : ∀ (d : ℤ) y, F (d • y) = d ^ 4 * F y) :
    HeckeAt (cubeSum F) 2 16 0 where
  first m _ := by
    rw [cubeSum_four_mul hF]
    have : chiPow 2 = 0 := by simp [chiPow_apply]
    rw [this]
    ring
  step m r _ := by
    rw [show 2 ^ (2 * (r + 2)) * m ^ 2 = 2 ^ 2 * (2 ^ (2 * (r + 1)) * m ^ 2) by ring,
      cubeSum_four_mul hF]
    ring

/-- **The Hecke operator `T(p²)` in weight `11/2`** at an odd prime `p` (level `4`, trivial
character), as an eigen-relation: `b(p²n) + (−n/p) p⁴ b(n) + p⁹ b(n/p²) = λ b(n)`, the last term
present only when `p² ∣ n`. This is the shape of `heckeB` in `S73/QuaternionNeighbours.lean`. -/
def HeckeRel (b : ℕ → ℤ) (p : ℕ) (lam : ℤ) : Prop :=
  ∀ n : ℕ, b (p ^ 2 * n) + jacobiSym (-(n : ℤ)) p * (p : ℤ) ^ 4 * b n +
    (if p ^ 2 ∣ n then (p : ℤ) ^ 9 * b (n / p ^ 2) else 0) = lam * b n

theorem heckeAt_of_rel {b : ℕ → ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {lam : ℤ}
    (h : HeckeRel b p lam) : HeckeAt b p lam ((p : ℤ) ^ 9) where
  first m hm := by
    have e := h (m ^ 2)
    have hJ : jacobiSym (-((m ^ 2 : ℕ) : ℤ)) p = ZMod.χ₄ (p : ZMod 4) := by
      have hcop : Int.gcd (m : ℤ) p = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm))
      rw [show -((m ^ 2 : ℕ) : ℤ) = -1 * (m : ℤ) ^ 2 by push_cast; ring, jacobiSym.mul_left,
        jacobiSym.sq_one' hcop, mul_one, jacobiSym.at_neg_one (hp.odd_of_ne_two hp2)]
    have hnd : ¬ p ^ 2 ∣ m ^ 2 := fun hd ↦ hm ((Nat.pow_dvd_pow_iff two_ne_zero).mp hd)
    rw [hJ] at e
    simp only [hnd, ↓reduceIte] at e
    rw [chiPow_apply]
    linear_combination e
  step m r hm := by
    have e := h (p ^ (2 * (r + 1)) * m ^ 2)
    have hpn : p ∣ p ^ (2 * (r + 1)) * m ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    have hJ : jacobiSym (-((p ^ (2 * (r + 1)) * m ^ 2 : ℕ) : ℤ)) p = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hp.ne_zero, ?_⟩
      rw [Int.neg_gcd, Int.gcd_natCast_natCast, Nat.gcd_eq_right hpn]
      exact hp.one_lt.ne'
    have hd : p ^ 2 ∣ p ^ (2 * (r + 1)) * m ^ 2 :=
      dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    have hq : p ^ (2 * (r + 1)) * m ^ 2 / p ^ 2 = p ^ (2 * r) * m ^ 2 := by
      rw [show 2 * (r + 1) = 2 + 2 * r by ring, pow_add, mul_assoc,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
    simp only [hd, ↓reduceIte] at e
    rw [hJ, hq, show p ^ 2 * (p ^ (2 * (r + 1)) * m ^ 2) = p ^ (2 * (r + 2)) * m ^ 2 by
      ring] at e
    linear_combination e

/-- The local data of the lift: `λ₂ = 16`, `c₂ = 0`, and `c_p = p⁹` at odd `p`. -/
def lamLift (lam : ℕ → ℤ) (q : ℕ) : ℤ := if q = 2 then 16 else lam q

def cLift (q : ℕ) : ℤ := if q = 2 then 0 else (q : ℤ) ^ 9

/-- **The Shimura lift of a Hecke eigenform is a quaternionic theta series.** Let `F` be
homogeneous of degree `4` on `ℤ³`, and suppose `b_F(n) = ∑_{|y|² = n} F(y)` satisfies the
`T(p²)` eigen-relations with eigenvalues `λ_p` at every odd prime. Then over the Hurwitz order,
`∑_{N(γ) = n} F(γiγ̄) = 4 b_F(1) a(n)` with `a` the Euler product
`∏_{p odd} (1 − λ_p p^{−s} + p^{9−2s})⁻¹ · (1 − 2^{4−s})⁻¹`. -/
theorem hurwitz_eq_eulerProduct {F : (Fin 3 → ℤ) → ℤ}
    (hF : ∀ (d : ℤ) y, F (d • y) = d ^ 4 * F y) (lam : ℕ → ℤ)
    (hrel : ∀ p, p.Prime → p ≠ 2 → HeckeRel (cubeSum F) p (lam p)) {n : ℕ} (hn : 0 < n) :
    ∑ V ∈ hur n, F (hopfH V) = 4 * cubeSum F 1 * eulerProduct (fun q : Nat.Primes ↦
      ofPowerSeries q (invOfUnit (TauTrack.heckePoly (lamLift lam q) (cLift q)) 1)) n := by
  rw [sum_hur_eq_lift hF hn, lift_eq_eulerProduct _ (lamLift lam) cLift, mul_assoc]
  intro p hp
  by_cases h2 : p = 2
  · subst h2
    simpa [lamLift, cLift] using heckeAt_two hF
  · simpa [lamLift, cLift, h2] using heckeAt_of_rel hp h2 (hrel p hp h2)

/-! ## The cubic harmonic -/

/-- The cubic harmonic `P₄ = 5(x⁴ + y⁴ + z⁴) − 3(x² + y² + z²)²` (the normalisation of
`S73.QuaternionNeighbours.P4`), harmonic and homogeneous of degree `4`. -/
def P4Z (x : Fin 3 → ℤ) : ℤ :=
  5 * (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4) - 3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2

theorem P4Z_smul (d : ℤ) (y : Fin 3 → ℤ) : P4Z (d • y) = d ^ 4 * P4Z y := by
  simp only [P4Z, Pi.smul_apply, smul_eq_mul]
  ring

theorem cubeSum_P4Z_one : cubeSum P4Z 1 = 12 := by
  rw [cubeSum]
  decide

theorem cubeSum_P4Z_nine : cubeSum P4Z 9 = -900 := by decide +kernel

/-- **Witness** that `HeckeRel (cubeSum P4Z) 3 (−156)` is not vacuous: its instance at `n = 1`,
`b(9) + (−1/3)·3⁴·b(1) = −156·b(1)`, with `−156 = a₃` of the level-`2` newform of weight `10`. -/
theorem heckeRel_three_one :
    cubeSum P4Z (3 ^ 2 * 1) + jacobiSym (-((1 : ℕ) : ℤ)) 3 * (3 : ℤ) ^ 4 * cubeSum P4Z 1 +
      (if 3 ^ 2 ∣ 1 then (3 : ℤ) ^ 9 * cubeSum P4Z (1 / 3 ^ 2) else 0) = -156 * cubeSum P4Z 1 := by
  rw [show 3 ^ 2 * 1 = 9 by norm_num, cubeSum_P4Z_nine, cubeSum_P4Z_one, Nat.cast_one,
    jacobiSym.at_neg_one (by decide)]
  decide

end TauTrack.Braiding.ShimuraLift
