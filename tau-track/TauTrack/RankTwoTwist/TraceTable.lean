/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.TwistRule

/-!
# Tables of `aₙ(E)` for a curve of prime conductor, checked by the kernel

For the series certificates of the rank-two family the coefficients `aₙ` are needed up to `n ≈ 2000`.
They are computed here from a list `tbl`, checked entry by entry against a witness:

* at an odd prime `p`, `a_p = −Σ_{x mod p} (Ψ₂Sq(x)/p)` (TauCeti's
  `WeierstrassCurve.frobeniusTrace_eq_neg_sum_quadraticChar`), the Legendre symbols by Euler's
  criterion (`GrossPrime.eulerChi`): `frobeniusTrace_eq_neg_legSum`, `O(p)` operations;
* at `p = 2`, the trace is given;
* at `pᵏ`, `k ≥ 2`, the Hecke recurrence at a good prime and `a(Nᵏ) = a_N a(N^{k−1})` at `N`;
* at `n = ab`, `gcd(a, b) = 1`, multiplicativity.

`table_sound` proves `aₙ(E) = tbl[n]` for `n ≤ M` from the checks, by strong induction.
`twistList` multiplies the table by `χ₋q(n) = (n/q)` (`TwistRule.LFunction_twist`).
-/

@[expose] public section

open WeierstrassCurve Finset ArithmeticFunction
open TauTrack.GrossPrime (eulerChi legendreSym_eq_eulerChi)

namespace TauTrack.RankTwoTwist.Table

/-! ### Traces by Legendre sums -/

/-- `Σ_{x < k} ((((c₃x + c₂)x + c₁)x + c₀)/p)`, the symbols by Euler's criterion. -/
def legSum (p c₃ c₂ c₁ c₀ : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => legSum p c₃ c₂ c₁ c₀ k + eulerChi p ((((c₃ * k + c₂) * k + c₁) * k + c₀) % p)

theorem legSum_eq_sum (p c₃ c₂ c₁ c₀ k : ℕ) :
    legSum p c₃ c₂ c₁ c₀ k = ∑ x ∈ range k, eulerChi p ((((c₃ * x + c₂) * x + c₁) * x + c₀) % p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [legSum, ih, sum_range_succ]

theorem eulerChi_mod (p n : ℕ) : eulerChi p (n % p) = eulerChi p n := by
  simp [eulerChi]

/-- `Ψ₂Sq` modulo `p`, with coefficients reduced to natural numbers. -/
def psiCoeffs (b₂ b₄ b₆ : ℤ) (p : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (4 % p, (b₂ % p).toNat, ((2 * b₄) % p).toNat, (b₆ % p).toNat)

/-- The trace `−Σ_x (Ψ₂Sq(x)/p)` at an odd prime. -/
def traceLeg (b₂ b₄ b₆ : ℤ) (p : ℕ) : ℤ :=
  -legSum p (psiCoeffs b₂ b₄ b₆ p).1 (psiCoeffs b₂ b₄ b₆ p).2.1 (psiCoeffs b₂ b₄ b₆ p).2.2.1
    (psiCoeffs b₂ b₄ b₆ p).2.2.2 p

theorem cast_toNat_emod (b : ℤ) (p : ℕ) [NeZero p] :
    (((b % p).toNat : ℕ) : ZMod p) = (b : ZMod p) := by
  have h0 : 0 ≤ b % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne p)
  rw [show (((b % p).toNat : ℕ) : ZMod p) = (((b % p).toNat : ℤ) : ZMod p) by norm_cast,
    Int.toNat_of_nonneg h0, ZMod.intCast_mod]

/-- **The trace at an odd prime as a sum of Legendre symbols**, `O(p)` operations. -/
theorem frobeniusTrace_eq_traceLeg (E : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    (E.map (Int.castRingHom (ZMod p))).frobeniusTrace = traceLeg E.b₂ E.b₄ E.b₆ p := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [frobeniusTrace_eq_neg_sum_quadraticChar _ hch, traceLeg, legSum_eq_sum, neg_inj]
  symm
  refine Finset.sum_nbij' (fun k : ℕ ↦ (k : ZMod p)) (fun x ↦ x.val) (by simp)
    (fun x _ ↦ by simpa using ZMod.val_lt x) (fun k hk ↦ ZMod.val_cast_of_lt (mem_range.1 hk))
    (fun x _ ↦ ZMod.natCast_zmod_val x) fun k _ ↦ ?_
  simp only [psiCoeffs]
  rw [← legendreSym_eq_eulerChi hp2, legendreSym]
  congr 1
  simp only [Ψ₂Sq, map_b₂, map_b₄, map_b₆, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eq_intCast]
  push_cast
  rw [cast_toNat_emod, cast_toNat_emod, cast_toNat_emod]
  push_cast
  ring

/-! ### Primality by trial division -/

/-- Trial division by every `2 ≤ d < p`. -/
def primeTD (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d ↦ decide (d < 2) || decide (p % d ≠ 0)

theorem prime_of_primeTD {p : ℕ} (h : primeTD p = true) : p.Prime := by
  simp only [primeTD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  refine Nat.prime_def_lt'.2 ⟨h.1, fun m hm hmp hdvd ↦ ?_⟩
  rcases h.2 m hmp with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

/-! ### The table -/

/-- The check of the entry `n`: `w = (0, a, b)` for `n = ab`, `gcd(a, b) = 1`; `w = (1, p, k)` for
`n = pᵏ`. -/
def checkStep (b₂ b₄ b₆ : ℤ) (N : ℕ) (a₂ : ℤ) (tbl : List ℤ) (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  if w.1 = 0 then
    decide (2 ≤ w.2.1) && decide (2 ≤ w.2.2) && decide (w.2.1 * w.2.2 = n) &&
      decide (Nat.gcd w.2.1 w.2.2 = 1) &&
      decide (tbl.getD n 0 = tbl.getD w.2.1 0 * tbl.getD w.2.2 0)
  else
    decide (1 ≤ w.2.2) && decide (w.2.1 ^ w.2.2 = n) && primeTD w.2.1 &&
      (if w.2.2 = 1 then
        decide (tbl.getD n 0 = if w.2.1 = 2 then a₂ else traceLeg b₂ b₄ b₆ w.2.1)
      else if w.2.1 = N then
        decide (tbl.getD n 0 = tbl.getD w.2.1 0 * tbl.getD (w.2.1 ^ (w.2.2 - 1)) 0)
      else
        decide (tbl.getD n 0 = tbl.getD w.2.1 0 * tbl.getD (w.2.1 ^ (w.2.2 - 1)) 0 -
          w.2.1 * tbl.getD (w.2.1 ^ (w.2.2 - 2)) 0))

/-- The checks of the entries `lo ≤ n < hi`. -/
def checkRange (b₂ b₄ b₆ : ℤ) (N : ℕ) (a₂ : ℤ) (tbl : List ℤ) (wit : List (ℕ × ℕ × ℕ))
    (lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all fun n ↦ checkStep b₂ b₄ b₆ N a₂ tbl n (wit.getD n (0, 0, 0))

theorem checkStep_of_checkRange {b₂ b₄ b₆ : ℤ} {N : ℕ} {a₂ : ℤ} {tbl : List ℤ}
    {wit : List (ℕ × ℕ × ℕ)} {lo hi : ℕ} (h : checkRange b₂ b₄ b₆ N a₂ tbl wit lo hi = true)
    {n : ℕ} (h1 : lo ≤ n) (h2 : n < hi) :
    checkStep b₂ b₄ b₆ N a₂ tbl n (wit.getD n (0, 0, 0)) = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range'_1] at h
  exact h n ⟨h1, by omega⟩

/-- **The table is correct**: from the checks, `aₙ(E) = tbl[n]` for `n ≤ M`. -/
theorem table_sound (E : WeierstrassCurve ℤ) (N : ℕ) (hN : N.Prime) (hN2 : N ≠ 2)
    (hgood : ∀ p : ℕ, p.Prime → p ≠ N → ¬ (p : ℤ) ∣ E.Δ) (hNΔ : (N : ℤ) ∣ E.Δ)
    (hN12 : ¬ (N : ℤ) ^ 12 ∣ E.Δ) (a₂ : ℤ)
    (h2 : (E.map (Int.castRingHom (ZMod 2))).frobeniusTrace = a₂)
    (tbl : List ℤ) (wit : List (ℕ × ℕ × ℕ)) (M : ℕ) (h0 : tbl.getD 0 0 = 0)
    (h1 : tbl.getD 1 0 = 1)
    (hsteps : ∀ n, 2 ≤ n → n ≤ M → checkStep E.b₂ E.b₄ E.b₆ N a₂ tbl n (wit.getD n (0, 0, 0)) = true) :
    ∀ n ≤ M, (E.baseChange ℚ).LFunction n = tbl.getD n 0 := by
  have hmul := (E.baseChange ℚ).isMultiplicative_LFunction
  -- the trace at a prime, in the form of the table
  have htrace : ∀ p : ℕ, p.Prime → (E.baseChange ℚ).LFunction p =
      if p = 2 then a₂ else traceLeg E.b₂ E.b₄ E.b₆ p := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hval : (E.baseChange ℚ).LFunction p = (E.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
      by_cases hpN : p = N
      · subst hpN
        have := LFunction_baseChange_prime_pow_of_dvd (E := E) p hNΔ hN12 1
        simpa using this
      · exact LFunction_baseChange_prime E p (hgood p hp hpN)
    rw [hval]
    split_ifs with hp2
    · subst hp2; exact h2
    · exact frobeniusTrace_eq_traceLeg E p hp2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnM
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [h0, ArithmeticFunction.map_zero]
      · rw [h1, hmul.map_one]
    have hs := hsteps n hn hnM
    set w := wit.getD n (0, 0, 0)
    by_cases hk : w.1 = 0
    · -- `n = ab`
      simp only [checkStep, hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨⟨ha, hb⟩, hab⟩, hcop⟩, hval⟩ := hs
      have han : w.2.1 < n := by rw [← hab]; nlinarith
      have hbn : w.2.2 < n := by rw [← hab]; nlinarith
      rw [hval, ← hab, hmul.map_mul_of_coprime hcop, ih _ han (by omega), ih _ hbn (by omega)]
    simp only [checkStep, hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hk0, hpow⟩, hpr⟩, hrest⟩ := hs
    have hp := prime_of_primeTD hpr
    have : Fact w.2.1.Prime := ⟨hp⟩
    have hp1 : 1 < w.2.1 := hp.one_lt
    by_cases hk1 : w.2.2 = 1
    · -- `n = p`
      simp only [hk1, ↓reduceIte, decide_eq_true_eq] at hrest
      rw [hrest, ← hpow, hk1, pow_one, htrace _ hp]
    simp only [hk1, ↓reduceIte] at hrest
    have hk2 : 2 ≤ w.2.2 := by omega
    have hlt1 : w.2.1 < n := by
      rw [← hpow]
      calc w.2.1 = w.2.1 ^ 1 := (pow_one _).symm
        _ < w.2.1 ^ w.2.2 := Nat.pow_lt_pow_right hp1 (by omega)
    have hlt2 : w.2.1 ^ (w.2.2 - 1) < n := by
      rw [← hpow]
      exact Nat.pow_lt_pow_right hp1 (by omega)
    obtain ⟨e, he⟩ : ∃ e, w.2.2 = e + 2 := ⟨w.2.2 - 2, by omega⟩
    by_cases hpN : w.2.1 = N
    · -- `n = Nᵏ`
      simp only [hpN, ↓reduceIte, decide_eq_true_eq] at hrest
      rw [hpN] at hlt1 hlt2 hpow
      rw [hrest, ← ih _ hlt1 (by omega), ← ih _ hlt2 (by omega), ← hpow]
      have : Fact N.Prime := ⟨hN⟩
      have hpk : ∀ e, (E.baseChange ℚ).LFunction (N ^ e) =
          (E.map (Int.castRingHom (ZMod N))).frobeniusTrace ^ e := fun e ↦
        LFunction_baseChange_prime_pow_of_dvd (E := E) N hNΔ hN12 e
      have e1 : (E.baseChange ℚ).LFunction N = (E.map (Int.castRingHom (ZMod N))).frobeniusTrace := by
        simpa using hpk 1
      rw [hpk, e1, hpk, he, show e + 2 - 1 = e + 1 by omega, pow_succ' _ (e + 1)]
    · -- `n = pᵏ`, `p ≠ N`
      simp only [hpN, ↓reduceIte, decide_eq_true_eq] at hrest
      have hlt3 : w.2.1 ^ (w.2.2 - 2) < n := by
        rw [← hpow]
        exact Nat.pow_lt_pow_right hp1 (by omega)
      have hg := hgood _ hp hpN
      rw [hrest, ← ih _ hlt1 (by omega), ← ih _ hlt2 (by omega), ← ih _ hlt3 (by omega), ← hpow,
        he, show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega,
        LFunction_baseChange_prime_pow_add_two E _ hg e, LFunction_baseChange_prime E _ hg]

/-! ### The twisted table -/

/-- `[χ(m) a_m, χ(m+1) a_{m+1}, …]` with `χ = (·/q)`. -/
def twistList (q : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | m, a :: as => eulerChi q m * a :: twistList q (m + 1) as

theorem getD_twistList (q : ℕ) : ∀ (l : List ℤ) (m i : ℕ),
    (twistList q m l).getD i 0 = eulerChi q (m + i) * l.getD i 0
  | [], m, i => by simp [twistList]
  | a :: as, m, 0 => by simp [twistList]
  | a :: as, m, i + 1 => by
    simp only [twistList, List.getD_cons_succ]
    rw [getD_twistList q as (m + 1) i]
    congr 2
    ring

theorem length_twistList (q : ℕ) : ∀ (l : List ℤ) (m : ℕ), (twistList q m l).length = l.length
  | [], _ => rfl
  | _ :: as, m => by simp [twistList, length_twistList q as (m + 1)]

end TauTrack.RankTwoTwist.Table
