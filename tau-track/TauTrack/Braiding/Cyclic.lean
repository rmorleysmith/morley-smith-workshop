module

public import TauTrack.Braiding.Cocycle
public import TauTrack.Braiding.Quadratic
public import Mathlib.Data.ZMod.Basic

/-!
# Braidings of `ℤ/n` over the carry cocycle (S76)

Write elements of `ℤ/n` by their residues `0 ≤ a < n`. The **carry** `carry(b, c)` is `1` when
`b + c ≥ n` and `0` otherwise, so `(b + c)ᵛᵃˡ + n · carry(b, c) = b + c`
(`val_add_add_carry`). Carries are associative (`carry_assoc`).

* **The carry cocycle** `ω(a, b, c) = ε^{a · carry(b, c)}`, for `ε^n = 1`, is a normalised
  3-cocycle (`carryCocycle`). The two sides of the cocycle identity have exponents that differ by
  `n · carry(a, b) · carry(c, d)`.
* **The cyclic braiding.** For `n` even and `ζ^{2n} = 1`, `c(a, b) = ζ^{ab}` is an abelian
  3-cocycle over the carry cocycle with `ε = ζ^n` (`cyclicBraiding`). Each hexagon is an exact
  identity of exponents, from `val_add_add_carry` and `carry_comm`. The self-braiding is
  `ζ^{a²}`.

Every quadratic form on `ℤ/n` with `n` even is `a ↦ ζ^{a²}` for some `ζ` with `ζ^{2n} = 1`, so
this realises each of them as a braiding (`cyclicBraiding_quadForm`, with `ζ = q(1)`;
`QuadForm.gen_pow_two_mul` gives `q(1)^{2n} = 1`). At `n = 2`, `carry(b, c) = bc`, and the
family is the `twoBraiding` family of `Semion.lean`.

## References

* S. Eilenberg and S. Mac Lane, *Cohomology theory of abelian groups and homotopy theory* I–IV,
  Proc. Natl. Acad. Sci. USA (1950–1954); the abelian cocycles of cyclic groups.
* A. Joyal and R. Street, *Braided tensor categories*, Adv. Math. 102 (1993).
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti

section Carry

variable (n : ℕ) [NeZero n]

/-- The carry of `b + c` in `ZMod n`: `1` when the residues add up to `n` or more, else `0`. -/
def carry (b c : ZMod n) : ℕ := (b.val + c.val) / n

theorem val_add_add_carry (b c : ZMod n) : (b + c).val + n * carry n b c = b.val + c.val := by
  rw [carry, ZMod.val_add, Nat.mod_add_div]

omit [NeZero n] in
theorem carry_comm (b c : ZMod n) : carry n b c = carry n c b := by
  rw [carry, carry, add_comm]

theorem carry_zero_left (c : ZMod n) : carry n 0 c = 0 := by
  rw [carry, ZMod.val_zero, zero_add]
  exact Nat.div_eq_of_lt (ZMod.val_lt c)

/-- **Carries are associative**: adding `b + c + d` in either order wraps around `n` the same
number of times. -/
theorem carry_assoc (b c d : ZMod n) :
    carry n c d + carry n b (c + d) = carry n b c + carry n (b + c) d := by
  have h1 := val_add_add_carry n c d
  have h2 := val_add_add_carry n b (c + d)
  have h3 := val_add_add_carry n b c
  have h4 := val_add_add_carry n (b + c) d
  rw [← add_assoc] at h2
  refine Nat.eq_of_mul_eq_mul_left (NeZero.pos n) ?_
  rw [mul_add, mul_add]
  generalize n * carry n c d = x1 at *
  generalize n * carry n b (c + d) = x2 at *
  generalize n * carry n b c = x3 at *
  generalize n * carry n (b + c) d = x4 at *
  omega

end Carry

section Cocycle

variable {K : Type*} [CommSemiring K] (n : ℕ) [NeZero n]

/-- **The carry cocycle** `ω(a, b, c) = ε^{a · carry(b, c)}` on `ℤ/n`, for `ε^n = 1`. -/
def carryCocycle (ε : Kˣ) (hε : ε ^ n = 1) : Cocycle3 (Multiplicative (ZMod n)) K where
  ω a b c := ε ^ (a.toAdd.val * carry n b.toAdd c.toAdd)
  cocycle a b c d := by
    simp only [toAdd_mul, ← pow_add]
    generalize Multiplicative.toAdd a = x
    generalize Multiplicative.toAdd b = y
    generalize Multiplicative.toAdd c = z
    generalize Multiplicative.toAdd d = w
    have e1 := congrArg (· * carry n z w) (val_add_add_carry n x y)
    have e2 := congrArg (x.val * ·) (carry_assoc n y z w)
    have key : (x + y).val * carry n z w + x.val * carry n y (z + w) +
        n * (carry n x y * carry n z w) =
        x.val * carry n y z + x.val * carry n (y + z) w + y.val * carry n z w := by
      nlinarith [e1, e2]
    rw [← key, pow_add ε _ (n * _), pow_mul ε n, hε, one_pow, mul_one]
  normalised a c := by simp [carry_zero_left]

end Cocycle

section Braiding

variable {K : Type*} [CommSemiring K] (n : ℕ) [NeZero n]

omit [NeZero n] in
theorem pow_pow_self_eq_one {ζ : Kˣ} (hn : Even n) (hζ : ζ ^ (2 * n) = 1) : (ζ ^ n) ^ n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [← pow_mul, show (m + m) * (m + m) = 2 * (m + m) * m by ring, pow_mul, hζ, one_pow]

omit [NeZero n] in
theorem inv_pow_pow_self {ζ : Kˣ} (hζ : ζ ^ (2 * n) = 1) (k : ℕ) :
    ((ζ ^ n) ^ k)⁻¹ = (ζ ^ n) ^ k := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← mul_pow, ← pow_add, ← two_mul, hζ, one_pow]

/-- **The braiding of `ℤ/n` with self-braiding `ζ^{a²}`** (`n` even, `ζ^{2n} = 1`):
`c(a, b) = ζ^{ab}` on residues `0 ≤ a, b < n`, over the carry cocycle with `ε = ζ^n`. -/
def cyclicBraiding (hn : Even n) (ζ : Kˣ) (hζ : ζ ^ (2 * n) = 1) :
    AbelianCocycle (carryCocycle (K := K) n (ζ ^ n) (pow_pow_self_eq_one n hn hζ)) where
  c a b := ζ ^ (a.toAdd.val * b.toAdd.val)
  hexagon_forward a b d := by
    simp only [carryCocycle, toAdd_mul, ← pow_mul, ← pow_add]
    congr 1
    generalize Multiplicative.toAdd a = x
    generalize Multiplicative.toAdd b = y
    generalize Multiplicative.toAdd d = w
    have e := congrArg (x.val * ·) (val_add_add_carry n y w)
    have hc := carry_comm n w x
    rw [hc]
    nlinarith [e]
  hexagon_reverse a b d := by
    simp only [carryCocycle, toAdd_mul, inv_pow_pow_self n hζ]
    simp only [← pow_mul, ← pow_add]
    congr 1
    generalize Multiplicative.toAdd a = x
    generalize Multiplicative.toAdd b = y
    generalize Multiplicative.toAdd d = w
    have e := congrArg (· * w.val) (val_add_add_carry n x y)
    have hc := carry_comm n w y
    rw [hc]
    nlinarith [e]

theorem cyclicBraiding_c (hn : Even n) (ζ : Kˣ) (hζ : ζ ^ (2 * n) = 1)
    (a b : Multiplicative (ZMod n)) :
    (cyclicBraiding n hn ζ hζ).c a b = ζ ^ (a.toAdd.val * b.toAdd.val) := rfl

end Braiding

section Realisation

variable {K : Type*} [CommSemiring K] (n : ℕ) [NeZero n]

/-- The generator `1` of `ℤ/n`, written multiplicatively. -/
abbrev gen : Multiplicative (ZMod n) := Multiplicative.ofAdd 1

theorem eq_gen_pow (a : Multiplicative (ZMod n)) : a = gen n ^ a.toAdd.val := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

omit [NeZero n] in
theorem gen_pow_self : gen n ^ n = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_self, toAdd_one]

omit [NeZero n] in
/-- The value of a quadratic form on the generator of `ℤ/n` is a `2n`-th root of unity:
`q(1)^{2n} = polar(1, 1)^n = polar(n · 1, 1) = 1`. -/
theorem QuadForm.gen_pow_two_mul (q : QuadForm (Multiplicative (ZMod n)) K) :
    q (gen n) ^ (2 * n) = 1 := by
  rw [pow_mul, ← q.polar_self]
  have h : q.polar (gen n ^ n) (gen n) = q.polar (gen n) (gen n) ^ n := by
    rw [_root_.map_pow, MonoidHom.pow_apply]
  rw [← h, gen_pow_self, _root_.map_one, MonoidHom.one_apply]

/-- **Every quadratic form on `ℤ/n`, `n` even, is a self-braiding**: the cyclic braiding at
`ζ = q(1)` has `c(a, a) = q(a)`, because `q(a) = q(1)^{a²}`. -/
theorem cyclicBraiding_quadForm (hn : Even n) (q : QuadForm (Multiplicative (ZMod n)) K)
    (a : Multiplicative (ZMod n)) :
    (cyclicBraiding n hn (q (gen n)) (q.gen_pow_two_mul n)).c a a = q a := by
  rw [cyclicBraiding_c, show q a = q (gen n ^ a.toAdd.val) by rw [← eq_gen_pow], q.map_pow, sq]

end Realisation

end TauTrack.Braiding
