/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.HurwitzClassNumber
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The shape side of Eichler's trace formula at prime level

Eichler's trace formula for the Brandt matrices of the quaternion algebra ramified at a prime `p`
and `∞` reads, for `m` prime to `p`,

  `tr B(m) = (p − 1)/12 · [m a square] + ½ Σ_{s ∈ ℤ, s² < 4m} H_p(4m − s²)`,

where `H_p(N)` counts the imaginary quadratic orders of discriminant `d = −N/f²` (the
two-dimensional lattices with complex multiplication, "CM shapes"), each weighted by `h(d)/u(d)`
and by the local factor `1 − (d/p)` that counts how it embeds at `p`. This file defines that side.

* `classNo n`: `h(−n)`, the number of primitive reduced forms of discriminant `−n` (TauCeti's
  `primitiveReducedForms`), which is the number of proper classes of primitive positive-definite
  forms (`TauCeti.BinaryQuadraticForm.nat_card_posDefProperClass`).
* `cornerWeight n`: **`½` at the square corner `n = 4`, `⅓` at the hexagonal corner `n = 3`, `1`
  otherwise**; it is `1/u(d)` with `u(d) = #O_d^×/2`. `classNo_mul_cornerWeight`: `h·w` is the
  weighted count of the primitive reduced forms of `TauCeti.reducedFormWeight`.
* `hurwitzClassNumber_eq_sum`: **Hurwitz's class number as a sum over orders**,
  `H(N) = Σ_{f² ∣ N} h(−N/f²)·w(−N/f²)` (from TauCeti's
  `hurwitzClassNumber_eq_sum_card_primitiveReducedForms`).
* `shapeCount p N`: **`H_p(N) = Σ_{f² ∣ N, p² ∤ N/f²} h(d)·w(d)·(1 − (d/p))`**, `d = −N/f²`, with the
  Jacobi (for prime `p`, Legendre) symbol. For odd `p`, `p² ∤ d` says that the conductor of `d` is
  prime to `p`, the condition for an order of discriminant `d` to embed in a maximal order of the
  algebra ramified at `p`.
* `shapeCount_eq_of_not_dvd`: **`H_p(N) = (1 − (−N/p))·H(N)` when `p² ∤ N`**: the shape count is
  TauCeti's Hurwitz class number times the local factor at `p`.
  `shapeCount_eq_of_dvd`: `H_p(N) = H_p(N/p²)` when `p² ∣ N`.
* `eulerSym`, `jacobiSym_eq_eulerSym`: Euler's criterion as a computable function, for odd primes.
* `traceSet m`: the integers `s` with `s² < 4m` (`mem_traceSet`); `shapeSide p m`: the right side of
  the trace formula.

Classical (recalled): M. Eichler, *Zur Zahlentheorie der Quaternionen-Algebren* (1955) and *The
basis problem for modular forms and the traces of the Hecke operators* (1973); A. Hurwitz (1885) for
the class number relations; B. Gross, *Heights and the special values of L-series* (1987), §1;
J. Voight, *Quaternion Algebras* (2021). No novelty is claimed.
-/

@[expose] public section

open Finset

namespace TauTrack.Corners.Trace

open TauCeti TauCeti.BinaryQuadraticForm

/-! ## Class numbers with the corner weights -/

/-- `h(−n)`: the number of primitive reduced forms of discriminant `−n`, i.e. of proper classes of
primitive positive-definite binary forms (`nat_card_posDefProperClass`). -/
def classNo (n : ℕ) : ℕ := #(primitiveReducedForms n)

/-- **The corner weight** `1/u(−n)`, `u = #O^×/2`: `½` at the square corner (`n = 4`, the order
`ℤ[i]`), `⅓` at the hexagonal corner (`n = 3`, the order `ℤ[ρ]`), `1` otherwise. -/
def cornerWeight (n : ℕ) : ℚ := if n = 4 then 1 / 2 else if n = 3 then 1 / 3 else 1

@[simp] theorem cornerWeight_four : cornerWeight 4 = 1 / 2 := rfl

@[simp] theorem cornerWeight_three : cornerWeight 3 = 1 / 3 := rfl

theorem cornerWeight_of_ne {n : ℕ} (h4 : n ≠ 4) (h3 : n ≠ 3) : cornerWeight n = 1 := by
  simp [cornerWeight, h4, h3]

/-- `h(−n)·w(−n)` is TauCeti's weighted count of the primitive reduced forms of discriminant `−n`. -/
theorem classNo_mul_cornerWeight (n : ℕ) :
    (classNo n : ℚ) * cornerWeight n = ∑ f ∈ primitiveReducedForms n, reducedFormWeight f := by
  rw [sum_reducedFormWeight_primitiveReducedForms, classNo]
  by_cases h4 : n = 4
  · subst h4
    simp only [cornerWeight_four, show (4 : ℕ) ≠ 3 by decide, ite_false, ite_true]
    ring
  · by_cases h3 : n = 3
    · subst h3
      simp only [cornerWeight_three, ite_true]
      ring
    · simp only [cornerWeight_of_ne h4 h3, h4, h3, ite_false]
      ring

/-- `h(−4) = 1`: the only primitive reduced form is `x² + y²`. -/
theorem classNo_four : classNo 4 = 1 := by decide +kernel

/-- `h(−3) = 1`: the only primitive reduced form is `x² + xy + y²`. -/
theorem classNo_three : classNo 3 = 1 := by decide +kernel

/-- **Hurwitz's class number as a sum over orders**: `H(N) = Σ_{f² ∣ N} h(−N/f²)·w(−N/f²)`, with
the corner weights `½` and `⅓`. -/
theorem hurwitzClassNumber_eq_sum {N : ℕ} (hN : N ≠ 0) :
    hurwitzClassNumber N =
      ∑ f ∈ N.divisors with f ^ 2 ∣ N, (classNo (N / f ^ 2) : ℚ) * cornerWeight (N / f ^ 2) := by
  rw [hurwitzClassNumber_eq_sum_card_primitiveReducedForms hN]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [classNo_mul_cornerWeight, sum_reducedFormWeight_primitiveReducedForms]

/-! ## The shape count `H_p` -/

/-- **`H_p(N)`, the CM shapes of discriminant `−N/f²` that fit at `p`**:
`Σ_{f² ∣ N, p² ∤ N/f²} h(d)·w(d)·(1 − (d/p))` with `d = −N/f²`, the corner weight `w(d)` (`½`
at `d = −4`, `⅓` at `d = −3`) and the Jacobi symbol `(d/p)`. -/
def shapeCount (p N : ℕ) : ℚ :=
  ∑ f ∈ N.divisors with f ^ 2 ∣ N ∧ ¬ p ^ 2 ∣ N / f ^ 2,
    (classNo (N / f ^ 2) : ℚ) * cornerWeight (N / f ^ 2) *
      (1 - jacobiSym (-((N / f ^ 2 : ℕ) : ℤ)) p)

/-- **`H_p(N) = (1 − (−N/p))·H(N)` when `p² ∤ N`**: the shape count is the Hurwitz class number
times the local factor at `p`. -/
theorem shapeCount_eq_of_not_dvd {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hpN : ¬ p ^ 2 ∣ N) :
    shapeCount p N = (1 - jacobiSym (-(N : ℤ)) p) * hurwitzClassNumber N := by
  rw [hurwitzClassNumber_eq_sum hN, Finset.mul_sum, shapeCount]
  have hfilt : ({f ∈ N.divisors | f ^ 2 ∣ N ∧ ¬ p ^ 2 ∣ N / f ^ 2} : Finset ℕ) =
      {f ∈ N.divisors | f ^ 2 ∣ N} := by
    refine Finset.filter_congr fun f _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ hpN ?_⟩⟩
    exact h'.trans (Nat.div_dvd_of_dvd h)
  rw [hfilt]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hf2 : f ^ 2 ∣ N := (Finset.mem_filter.mp hf).2
  have hpf : ¬ p ∣ f := fun h ↦ hpN ((pow_dvd_pow_of_dvd h 2).trans hf2)
  have hcop : Int.gcd (f : ℤ) (p : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpf)
  have hJ : jacobiSym (-((N / f ^ 2 : ℕ) : ℤ)) p = jacobiSym (-(N : ℤ)) p := by
    have hN' : (-(N : ℤ)) = (-((N / f ^ 2 : ℕ) : ℤ)) * (f : ℤ) ^ 2 := by
      rw [neg_mul]
      congr 1
      exact_mod_cast (Nat.div_mul_cancel hf2).symm
    rw [hN', jacobiSym.mul_left, jacobiSym.sq_one' hcop, mul_one]
  rw [hJ]
  ring

/-- If `f² ∣ N`, `p² ∣ N` and `p² ∤ N/f²` for a prime `p`, then `p ∣ f`. -/
theorem prime_dvd_of_sq_dvd {p N f : ℕ} (hp : p.Prime) (hf : f ^ 2 ∣ N) (hpN : p ^ 2 ∣ N)
    (hpf : ¬ p ^ 2 ∣ N / f ^ 2) : p ∣ f := by
  by_contra h
  have hcop : Nat.Coprime (f ^ 2) (p ^ 2) :=
    Nat.Coprime.pow 2 2 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h))
  exact hpf (Nat.dvd_div_of_mul_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hf hpN))

/-- **`H_p(N) = H_p(N/p²)` when `p² ∣ N`**: an order whose conductor is divisible by `p` does not
embed, so only the orders of `N/p²` count. -/
theorem shapeCount_eq_of_dvd {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hpN : p ^ 2 ∣ N) :
    shapeCount p N = shapeCount p (N / p ^ 2) := by
  have hp0 : 0 < p := hp.pos
  have hpp : 0 < p ^ 2 := by positivity
  have hN' : N / p ^ 2 ≠ 0 := by
    intro h
    rw [Nat.div_eq_zero_iff_lt hpp] at h
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hpN) (not_le.mpr h)
  have hNe : N = p ^ 2 * (N / p ^ 2) := (Nat.mul_div_cancel' hpN).symm
  rw [shapeCount, shapeCount]
  refine Finset.sum_nbij' (fun f ↦ f / p) (fun g ↦ g * p) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Nat.mem_divisors] at hf ⊢
    obtain ⟨⟨-, -⟩, hf2, hpf⟩ := hf
    obtain ⟨g, rfl⟩ := prime_dvd_of_sq_dvd hp hf2 hpN hpf
    rw [Nat.mul_div_cancel_left g hp0]
    have hg2 : g ^ 2 ∣ N / p ^ 2 := by
      rw [mul_pow] at hf2
      exact Nat.dvd_div_of_mul_dvd hf2
    have he : N / p ^ 2 / g ^ 2 = N / (p * g) ^ 2 := by
      rw [Nat.div_div_eq_div_mul, mul_pow]
    exact ⟨⟨(dvd_pow_self g two_ne_zero).trans hg2, hN'⟩, hg2, by rw [he]; exact hpf⟩
  · intro g hg
    simp only [Finset.mem_filter, Nat.mem_divisors] at hg ⊢
    obtain ⟨⟨-, -⟩, hg2, hpg⟩ := hg
    have hgp2 : (g * p) ^ 2 ∣ N := by
      rw [mul_pow, hNe, mul_comm (g ^ 2)]
      exact Nat.mul_dvd_mul_left _ hg2
    have he : N / (g * p) ^ 2 = N / p ^ 2 / g ^ 2 := by
      rw [Nat.div_div_eq_div_mul, mul_pow, mul_comm (p ^ 2)]
    exact ⟨⟨(dvd_pow_self (g * p) two_ne_zero).trans hgp2, hN⟩, hgp2, by rw [he]; exact hpg⟩
  · intro f hf
    simp only [Finset.mem_filter, Nat.mem_divisors] at hf
    obtain ⟨⟨-, -⟩, hf2, hpf⟩ := hf
    exact Nat.div_mul_cancel (prime_dvd_of_sq_dvd hp hf2 hpN hpf)
  · intro g _
    exact Nat.mul_div_cancel g hp0
  · intro f hf
    simp only [Finset.mem_filter, Nat.mem_divisors] at hf
    obtain ⟨⟨-, -⟩, hf2, hpf⟩ := hf
    obtain ⟨g, rfl⟩ := prime_dvd_of_sq_dvd hp hf2 hpN hpf
    rw [Nat.mul_div_cancel_left g hp0, Nat.div_div_eq_div_mul, mul_pow]

/-! ## Euler's criterion, computably -/

/-- **Euler's criterion as a computable function**: `(a/p)` read off `a^((p−1)/2) mod p`. -/
def eulerSym (a : ℤ) (p : ℕ) : ℤ :=
  if (a % p).toNat ^ (p / 2) % p = 0 then 0
  else if (a % p).toNat ^ (p / 2) % p = 1 then 1 else -1

/-- **The Jacobi symbol at an odd prime is Euler's `a^((p−1)/2) mod p`.** -/
theorem jacobiSym_eq_eulerSym {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) :
    jacobiSym a p = eulerSym a p := by
  have := Fact.mk hp
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key : ((legendreSym p a : ℤ) : ZMod p).val = (a % p).toNat ^ (p / 2) % p := by
    rw [legendreSym.eq_pow]
    have ha : (a : ZMod p) = (((a % p).toNat : ℕ) : ZMod p) := by
      have h1 : (((a % p).toNat : ℕ) : ℤ) = a % p := Int.toNat_of_nonneg (Int.emod_nonneg a hp0)
      rw [← Int.cast_natCast, h1, ZMod.intCast_mod]
    rw [ha, ← Nat.cast_pow, ZMod.val_natCast]
  unfold eulerSym
  by_cases ha : (a : ZMod p) = 0
  · have h0 : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha
    rw [h0, Int.cast_zero, ZMod.val_zero] at key
    rw [← key, h0]
    simp
  · rcases legendreSym.eq_one_or_neg_one p ha with h | h
    · rw [h, Int.cast_one, ZMod.val_one] at key
      rw [← key, h]
      simp
    · rw [h] at key ⊢
      have h0 : (a % p).toNat ^ (p / 2) % p ≠ 0 := by
        rw [← key, Ne, ZMod.val_eq_zero]
        push_cast
        exact neg_ne_zero.mpr one_ne_zero
      have h1 : (a % p).toNat ^ (p / 2) % p ≠ 1 := by
        rw [← key]
        intro e
        rw [← ZMod.val_one p] at e
        have e' : (((-1 : ℤ) : ℤ) : ZMod p) = 1 := ZMod.val_injective p e
        rw [Int.cast_neg, Int.cast_one] at e'
        exact ZMod.neg_one_ne_one e'
      simp [h0, h1]

/-! ## The traces and the shape side -/

/-- The traces `s ∈ ℤ` with `s² < 4m`, found inside `[−2m, 2m]` (`mem_traceSet`). -/
def traceSet (m : ℕ) : Finset ℤ := {s ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m) | s ^ 2 < 4 * m}

/-- **`traceSet m` is the set of all integers `s` with `s² < 4m`.** -/
theorem mem_traceSet {m : ℕ} {s : ℤ} : s ∈ traceSet m ↔ s ^ 2 < 4 * m := by
  simp only [traceSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · by_contra hs
    nlinarith [not_le.mp hs]
  · by_contra hs
    nlinarith [not_le.mp hs]

/-- **The shape side of Eichler's trace formula**:
`(p − 1)/12 · [m a square] + ½ Σ_{s ∈ ℤ, s² < 4m} H_p(4m − s²)`. -/
def shapeSide (p m : ℕ) : ℚ :=
  (if IsSquare m then ((p : ℚ) - 1) / 12 else 0) +
    1 / 2 * ∑ s ∈ traceSet m, shapeCount p ((4 * m : ℤ) - s ^ 2).toNat

/-- **The shape side written out**, with the corner weights `½` and `⅓` displayed. -/
theorem shapeSide_eq (p m : ℕ) :
    shapeSide p m =
      (if IsSquare m then ((p : ℚ) - 1) / 12 else 0) + 1 / 2 * ∑ s ∈ traceSet m,
        ∑ f ∈ (((4 * m : ℤ) - s ^ 2).toNat).divisors with
            f ^ 2 ∣ ((4 * m : ℤ) - s ^ 2).toNat ∧ ¬ p ^ 2 ∣ ((4 * m : ℤ) - s ^ 2).toNat / f ^ 2,
          (classNo (((4 * m : ℤ) - s ^ 2).toNat / f ^ 2) : ℚ) *
            (if ((4 * m : ℤ) - s ^ 2).toNat / f ^ 2 = 4 then 1 / 2
              else if ((4 * m : ℤ) - s ^ 2).toNat / f ^ 2 = 3 then 1 / 3 else 1) *
            (1 - jacobiSym (-((((4 * m : ℤ) - s ^ 2).toNat / f ^ 2 : ℕ) : ℤ)) p) :=
  rfl

end TauTrack.Corners.Trace
