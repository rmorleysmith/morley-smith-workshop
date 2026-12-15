/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.BSDLadder.X0ThirtySevenBCurve
import TauTrack.Heegner.Level37Forms

/-!
# Level-37 shells up to `q⁷⁶` and Kronecker evaluation helpers

Extends the level-37 lattice shell tables of `BSDLadder/X0ThirtySevenBShells.lean` (`q⁶³`) to `q⁷⁶`,
adds the first `77` coefficients of `E₄`, the pentagonal series `P = ∏(1 − qⁿ)` up to `q⁷⁶`
(`14` nonzero terms) and `P(q³⁷)` (`1 − q³⁷ − q⁷⁴`), and provides modular-reduction Kronecker
certificate combinators (`cert_one`, `cert_emod`, `cert_powMod`, `cert_X_pow`, `cert_etaSeries`)
so intermediate products stay bounded modulo `B ^ (N + 1)`.
-/

open PowerSeries
open scoped ArithmeticFunction.sigma

namespace TauTrack.HeegnerDenom

open TauTrack.S52 TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
  TauTrack.BSDLadder.X0ThirtySevenB TauTrack.BSDLadder.X0ThreeEightyNine
  TauTrack.Heegner.Level37

/-! ## Additional Kronecker certificate combinators -/

/-- `Cert` for the constant series `1`. -/
theorem cert_one (B : ℤ) (N : ℕ) : Cert B N 1 1 1 := by
  refine ⟨?_, ?_⟩
  · have hev : ev B N 1 = 1 := by
      rw [ev, Finset.sum_eq_single 0]
      · simp
      · intro n _ hn; simp [coeff_one, hn]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    rw [hev]
  · have hnu : nu N 1 = 1 := by
      rw [nu, Finset.sum_eq_single 0]
      · simp
      · intro n _ hn; simp [coeff_one, hn]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    rw [hnu]

/-- Reducing the certificate evaluation modulo `B ^ (N + 1)` preserves `Cert`. -/
theorem cert_emod {B : ℤ} {N : ℕ} {A : ℤ⟦X⟧} {e m : ℤ} (h : Cert B N A e m) :
    Cert B N A (e % B ^ (N + 1)) m :=
  ⟨h.1.trans (Int.mod_modEq e (B ^ (N + 1))).symm, h.2⟩

/-- Modular multiplication for Kronecker evaluations. -/
def mulMod (B : ℤ) (N : ℕ) (a b : ℤ) : ℤ := (a * b) % B ^ (N + 1)

/-- Modular exponentiation for Kronecker evaluations (keeps intermediates `< B ^ (N + 1)`). -/
def powMod (B : ℤ) (N : ℕ) (e : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => mulMod B N (powMod B N e k) e

/-- `Cert` for a product, reducing the evaluation modulo `B ^ (N + 1)`. -/
theorem cert_mulMod {B : ℤ} {N : ℕ} {A A' : ℤ⟦X⟧} {e e' m m' : ℤ}
    (h : Cert B N A e m) (h' : Cert B N A' e' m') :
    Cert B N (A * A') (mulMod B N e e') (m * m') :=
  cert_emod (h.mul h')

/-- `Cert` for `A ^ k` with modular reduction at every step. -/
theorem cert_powMod {B : ℤ} {N : ℕ} {A : ℤ⟦X⟧} {e m : ℤ} (h : Cert B N A e m) (k : ℕ) :
    Cert B N (A ^ k) (powMod B N e k) (m ^ k) := by
  induction k with
  | zero => simpa [powMod] using cert_one B N
  | succ k ih =>
    rw [pow_succ, powMod, pow_succ]
    exact cert_mulMod ih h

/-- `Cert` for `X ^ k` when `k ≤ N`. -/
theorem cert_X_pow (B : ℤ) {N k : ℕ} (hk : k ≤ N) : Cert B N (X ^ k) (B ^ k) 1 := by
  refine ⟨?_, ?_⟩
  · have hev : ev B N (X ^ k) = B ^ k := by
      rw [ev, Finset.sum_eq_single k]
      · simp
      · intro n _ hn; simp [coeff_X_pow, hn]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [hev]
  · have hnu : nu N (X ^ k) = 1 := by
      rw [nu, Finset.sum_eq_single k]
      · simp
      · intro n _ hn; simp [coeff_X_pow, hn]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [hnu]

theorem agreeTo_take {M N : ℕ} {A : ℤ⟦X⟧} {sh : List ℕ} (h : AgreeTo N A (zN sh)) (hMN : M ≤ N) :
    AgreeTo M A (zN (sh.take (M + 1))) := by
  intro n hn
  rw [h n (hn.trans hMN), zN, zN]
  have hlt : n < M + 1 := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]

/-! ## Level-37 lattice shells up to `q⁷⁶` -/

/-- `r_A(2m)` for `m = 0, …, 76`. -/
def sh76A : List ℕ := [
    1, 2, 2, 4, 2, 4, 8, 4, 10, 6, 12, 12, 16, 4, 16, 16, 26, 20, 26, 16, 28, 20, 24, 24, 40,
    14, 28, 20, 40, 12, 48, 16, 42, 36, 36, 32, 66, 2, 40, 32, 60, 16, 64, 40, 48, 52, 48, 36,
    88, 30, 62, 56, 76, 32, 80, 48, 80, 56, 60, 56, 112, 52, 64, 72, 74, 56, 96, 40, 68, 72,
    96, 28, 130, 64, 2, 76, 88]

/-- `r_B(2m)` for `m = 0, …, 76`. -/
def sh76B : List ℕ := [
    1, 0, 2, 2, 6, 4, 8, 6, 10, 10, 12, 6, 20, 12, 16, 16, 18, 8, 26, 12, 28, 22, 24, 12, 40,
    24, 28, 30, 36, 24, 48, 24, 42, 30, 36, 32, 58, 0, 40, 40, 60, 34, 64, 24, 60, 52, 48, 30,
    80, 42, 62, 44, 60, 38, 80, 48, 80, 52, 60, 32, 112, 36, 64, 68, 90, 56, 96, 48, 92, 60,
    96, 58, 130, 42, 2, 86, 96]

/-- `r_C(2m)` for `m = 0, …, 76`. -/
def sh76C : List ℕ := [
    1, 2, 0, 0, 6, 2, 14, 4, 10, 14, 16, 4, 12, 6, 18, 22, 18, 14, 14, 14, 24, 24, 34, 20, 40,
    18, 32, 16, 36, 24, 36, 16, 50, 48, 36, 34, 74, 0, 40, 42, 60, 16, 58, 34, 44, 40, 44, 24,
    96, 30, 64, 50, 64, 36, 98, 58, 80, 54, 48, 52, 124, 36, 72, 64, 74, 60, 66, 52, 80, 60,
    92, 52, 130, 52, 4, 84, 92]

theorem hist76A : boxPow (2 ^ 16) 76 q37A 9 6 4 2 = pack (2 ^ 16) sh76A := by
  decide +kernel

theorem hist76B : boxPow (2 ^ 16) 76 q37B 6 6 5 4 = pack (2 ^ 16) sh76B := by
  decide +kernel

theorem hist76C : boxPow (2 ^ 16) 76 q37C 9 4 4 4 = pack (2 ^ 16) sh76C := by
  decide +kernel

theorem agree76A : AgreeTo 76 tA (zN sh76A) :=
  agree_of_boxPow37 (by norm_num) gramA q37A qf_gramA 9 6 4 2 sh76A
    (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist76A

theorem agree76B : AgreeTo 76 tB (zN sh76B) :=
  agree_of_boxPow37 (by norm_num) gramB q37B qf_gramB 6 6 5 4 sh76B
    (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist76B

theorem agree76C : AgreeTo 76 tC (zN sh76C) :=
  agree_of_boxPow37 (by norm_num) gramC q37C qf_gramC 9 4 4 4 sh76C
    (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) hist76C

def sh76 : ℕ → List ℕ
  | 0 => sh76A
  | 1 => sh76B
  | _ => sh76C

theorem agree76 (k : ℕ) : AgreeTo 76 (th37 k) (zN (sh76 k)) := by
  rcases k with _ | _ | k
  exacts [agree76A, agree76B, agree76C]

theorem length_sh76 (k : ℕ) : (sh76 k).length = 77 := by
  rcases k with _ | _ | k <;> rfl

/-! ## `E₄` up to `q⁷⁶` -/

/-- Coefficients of `E₄` for `n = 0, …, 76`. -/
def e4L76 : List ℕ := [
    1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400, 181680, 272160, 319680, 490560,
    527520, 743040, 846720, 1123440, 1179360, 1635120, 1646400, 2207520, 2311680, 2877120,
    2920320, 3931200, 3780240, 4747680, 4905600, 6026880, 5853600, 7620480, 7150080, 8987760,
    8951040, 10614240, 10402560, 13262640, 12156960, 14817600, 14770560, 17690400, 16541280,
    20805120, 19081920, 23336640, 22891680, 26282880, 24917760, 31456320, 28318320, 34022160,
    33022080, 38508960, 35730720, 44150400, 40279680, 48297600, 46099200, 52682400, 49291200,
    61810560, 54475680, 64350720, 62497920, 71902320, 66467520, 80559360, 72183360, 86093280,
    81768960, 93623040, 85898880, 106282800, 93364320, 109412640, 105846720, 120187200]

private def e4CoeffNat (n : ℕ) : ℕ :=
  if n = 0 then 1 else 240 * ((Finset.range (n + 1)).filter (fun d ↦ d ≠ 0 ∧ d ∣ n)).sum (fun d ↦ d ^ 3)

private theorem e4CoeffNat_eq (n : ℕ) :
    (e4CoeffNat n : ℤ) = if n = 0 then 1 else 240 * (σ 3 n : ℤ) := by
  unfold e4CoeffNat
  split_ifs with h0
  · simp
  · have hsum : ((Finset.range (n + 1)).filter (fun d ↦ d ≠ 0 ∧ d ∣ n)).sum (fun d ↦ d ^ 3) =
        σ 3 n := by
      rw [ArithmeticFunction.sigma_apply]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hd0, hdn⟩
        exact ⟨hdn, h0⟩
      · rintro ⟨hdn, _⟩
        refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdn), ?_, hdn⟩
        intro hd0
        rw [hd0, zero_dvd_iff] at hdn
        exact h0 hdn
    rw [hsum]
    push_cast
    rfl

private theorem e4L76_spec : ∀ n ≤ 76, e4L76.getD n 0 = e4CoeffNat n := by decide +kernel

theorem agree76_e4Z : AgreeTo 76 e4Z (zN e4L76) := by
  intro n hn
  rw [e4Z, coeff_mk, zN, e4L76_spec n hn, e4CoeffNat_eq n]

theorem length_e4L76 : e4L76.length = 77 := rfl

/-! ## Pentagonal series `P = ∏(1 − qⁿ)` and `etaSeries a b` up to `q⁷⁶` -/

theorem pent_bound76 {k : ℤ} (h : pentagonal k ≤ 76) : -6 ≤ k ∧ k ≤ 7 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h154 : 154 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have h77 : 77 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

/-- Pairs `(pentagonal k, (-1)^k)` for `k ∈ [-6, 7]` (all pentagonal numbers `≤ 76`). -/
def pentTerms76 : List (ℕ × ℤ) :=
  [(0, 1), (1, -1), (2, -1), (5, 1), (7, 1), (12, -1), (15, -1),
   (22, 1), (26, 1), (35, -1), (40, -1), (51, 1), (57, 1), (70, -1)]

/-- Coefficient lookup for `P` up to `q⁷⁶`. -/
def pentCoeff76 (n : ℕ) : ℤ :=
  (pentTerms76.find? (fun p ↦ p.1 == n)).map Prod.snd |>.getD 0

private theorem pentCoeff76_val :
    ∀ k ∈ Finset.Icc (-6 : ℤ) 7, ((Int.negOnePow k : ℤˣ) : ℤ) = pentCoeff76 (pentagonal k) := by
  decide +kernel

private theorem pentCoeff76_nonzero :
    ∀ m ≤ 76, pentCoeff76 m ≠ 0 → ∃ k ∈ Finset.Icc (-6 : ℤ) 7, pentagonal k = m := by
  decide +kernel

/-- Exact coefficients of `P = ∏(1 − qⁿ)` up to `q⁷⁶`. -/
theorem agree76_pent : AgreeTo 76 (pentagonalSeries ℤ) pentCoeff76 := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound76 hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pentCoeff76_val k (Finset.mem_Icc.mpr hk)
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pentCoeff76_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

/-- Evaluation of `P` truncated at `q^N` (`N ≤ 76`). -/
def evPent (B : ℤ) (N : ℕ) : ℤ :=
  (pentTerms76.filter (fun p ↦ p.1 ≤ N)).map (fun p ↦ p.2 * B ^ p.1) |>.sum

/-- `ℓ¹` norm of `P` truncated at `q^N` (`N ≤ 76`). -/
def nuPent (N : ℕ) : ℤ :=
  ((pentTerms76.filter (fun p ↦ p.1 ≤ N)).length : ℤ)

private theorem sum_pentCoeff76_eq (B : ℤ) (N : ℕ) (hN : N ≤ 76) :
    ∑ n ∈ Finset.range (N + 1), pentCoeff76 n * B ^ n = evPent B N := by
  have hnodup : (pentTerms76.map Prod.fst).Nodup := by decide
  have hall : ∀ n ∈ Finset.range (N + 1),
      pentCoeff76 n * B ^ n =
        ∑ p ∈ (pentTerms76.filter (fun p ↦ p.1 ≤ N)).toFinset,
          if p.1 = n then p.2 * B ^ p.1 else 0 := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hspec : ∀ m ≤ 76,
        pentCoeff76 m =
          ((pentTerms76.filter (fun p ↦ p.1 == m)).map Prod.snd).sum := by decide +kernel
    have h1 := hspec n (hnN.trans hN)
    rw [h1, ← List.sum_map_mul_right]
    have hnd : (pentTerms76.filter (fun p ↦ p.1 ≤ N)).Nodup :=
      (List.Nodup.of_map Prod.fst hnodup).filter _
    have hfilter : (pentTerms76.filter (fun p ↦ p.1 == n)).map (fun p ↦ p.2 * B ^ n) =
        ((pentTerms76.filter (fun p ↦ p.1 ≤ N)).filter (fun p ↦ p.1 == n)).map
          (fun p ↦ p.2 * B ^ p.1) := by
      rw [List.filter_filter]
      have heq : (fun p : ℕ × ℤ ↦ (p.1 == n) && decide (p.1 ≤ N)) = (fun p ↦ p.1 == n) := by
        funext p
        by_cases hpn : p.1 = n
        · subst hpn; simp [hnN]
        · simp [hpn]
      rw [heq]
      refine List.map_congr_left fun p hp ↦ ?_
      have hpn : p.1 = n := beq_iff_eq.mp (List.mem_filter.mp hp).2
      rw [hpn]
    rw [hfilter, ← List.sum_toFinset _ (hnd.filter _)]
    have htf : ((pentTerms76.filter (fun p ↦ p.1 ≤ N)).filter (fun p ↦ p.1 == n)).toFinset =
        (pentTerms76.filter (fun p ↦ p.1 ≤ N)).toFinset.filter (fun p ↦ p.1 = n) := by
      ext p; simp; tauto
    rw [htf, Finset.sum_filter]
  calc ∑ n ∈ Finset.range (N + 1), pentCoeff76 n * B ^ n
      = ∑ n ∈ Finset.range (N + 1),
          ∑ p ∈ (pentTerms76.filter (fun p ↦ p.1 ≤ N)).toFinset,
            if p.1 = n then p.2 * B ^ p.1 else 0 := Finset.sum_congr rfl hall
    _ = ∑ p ∈ (pentTerms76.filter (fun p ↦ p.1 ≤ N)).toFinset,
          ∑ n ∈ Finset.range (N + 1), if p.1 = n then p.2 * B ^ p.1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ (pentTerms76.filter (fun p ↦ p.1 ≤ N)).toFinset, p.2 * B ^ p.1 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpN : p.1 ≤ N := by
          have := List.mem_toFinset.mp hp
          simpa using (List.mem_filter.mp this).2
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
    _ = evPent B N := by
        have hnd : (pentTerms76.filter (fun p ↦ p.1 ≤ N)).Nodup :=
          (List.Nodup.of_map Prod.fst hnodup).filter _
        rw [evPent, ← List.sum_toFinset _ hnd]

private theorem sum_abs_pentCoeff76_eq (N : ℕ) (hN : N ≤ 76) :
    ∑ n ∈ Finset.range (N + 1), |pentCoeff76 n| = nuPent N := by
  have h1 : ∀ N ≤ 76, (Finset.range (N + 1)).sum (fun n ↦ |pentCoeff76 n|) = nuPent N := by
    decide +kernel
  exact h1 N hN

/-- **`Cert` for `P = ∏(1 − qⁿ)` up to `q^N` (`N ≤ 76`).** -/
theorem cert_pent (B : ℤ) {N : ℕ} (hN : N ≤ 76) :
    Cert B N (pentagonalSeries ℤ) (evPent B N) (nuPent N) := by
  refine ⟨?_, ?_⟩
  · have hev : ev B N (pentagonalSeries ℤ) = evPent B N := by
      rw [ev, ← sum_pentCoeff76_eq B N hN]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [agree76_pent n ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hN)]
    rw [hev]
  · have hnu : nu N (pentagonalSeries ℤ) = nuPent N := by
      rw [nu, ← sum_abs_pentCoeff76_eq N hN]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [agree76_pent n ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hN)]
    rw [hnu]

/-- Evaluation of `P(q³⁷)` truncated at `q^N` (`N ≤ 76`). -/
def evPent37 (B : ℤ) (N : ℕ) : ℤ :=
  1 - (if 37 ≤ N then B ^ 37 else 0) - (if 74 ≤ N then B ^ 74 else 0)

/-- `ℓ¹` norm of `P(q³⁷)` truncated at `q^N` (`N ≤ 76`). -/
def nuPent37 (N : ℕ) : ℤ :=
  1 + (if 37 ≤ N then 1 else 0) + (if 74 ≤ N then 1 else 0)

private theorem coeff_expand37_pent {n : ℕ} (hn : n ≤ 76) :
    coeff n (PowerSeries.expand 37 (by norm_num) (pentagonalSeries ℤ)) =
      if n = 0 then 1 else if n = 37 then -1 else if n = 74 then -1 else 0 := by
  rw [PowerSeries.coeff_expand]
  by_cases hd : 37 ∣ n
  · rw [ite_eq_left hd]
    obtain ⟨q, rfl⟩ := hd
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl | rfl
    · simpa [pentCoeff76, pentTerms76] using agree76_pent 0 (by norm_num)
    · simpa [pentCoeff76, pentTerms76] using agree76_pent 1 (by norm_num)
    · simpa [pentCoeff76, pentTerms76] using agree76_pent 2 (by norm_num)
  · rw [ite_eq_right hd]
    have h0 : n ≠ 0 := fun h ↦ hd (by rw [h]; exact dvd_zero 37)
    have h37 : n ≠ 37 := fun h ↦ hd (by rw [h])
    have h74 : n ≠ 74 := fun h ↦ hd (by rw [h]; exact ⟨2, rfl⟩)
    simp [h0, h37, h74]

/-- **`Cert` for `P(q³⁷)` up to `q^N` (`N ≤ 76`).** -/
theorem cert_expand37_pent (B : ℤ) {N : ℕ} (hN : N ≤ 76) :
    Cert B N (PowerSeries.expand 37 (by norm_num) (pentagonalSeries ℤ))
      (evPent37 B N) (nuPent37 N) := by
  have hterm : ∀ n ∈ Finset.range (N + 1),
      coeff n (PowerSeries.expand 37 (by norm_num) (pentagonalSeries ℤ)) =
        (if n = 0 then 1 else 0) + (if n = 37 then -1 else 0) + (if n = 74 then -1 else 0) := by
    intro n hn
    rw [coeff_expand37_pent ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hN)]
    split_ifs <;> omega
  refine ⟨?_, ?_⟩
  · have hev : ev B N (PowerSeries.expand 37 (by norm_num) (pentagonalSeries ℤ)) =
        evPent37 B N := by
      rw [ev]
      calc ∑ n ∈ Finset.range (N + 1),
              coeff n (PowerSeries.expand 37 (by norm_num) (pentagonalSeries ℤ)) * B ^ n
          = ∑ n ∈ Finset.range (N + 1),
              ((if n = 0 then B ^ n else 0) + (if n = 37 then -B ^ n else 0) +
                (if n = 74 then -B ^ n else 0)) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [hterm n hn]
            split_ifs <;> ring
        _ = (∑ n ∈ Finset.range (N + 1), if n = 0 then B ^ n else 0) +
            (∑ n ∈ Finset.range (N + 1), if n = 37 then -B ^ n else 0) +
            (∑ n ∈ Finset.range (N + 1), if n = 74 then -B ^ n else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = evPent37 B N := by
            simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, ↓reduceIte,
              pow_zero, evPent37]
            have h37 : (37 < N + 1) ↔ (37 ≤ N) := Nat.lt_succ_iff
            have h74 : (74 < N + 1) ↔ (74 ≤ N) := Nat.lt_succ_iff
            simp only [h37, h74]
            split_ifs <;> ring
    rw [hev]
  · have hnu : nu N (PowerSeries.expand 37 (by norm_num) (pentagonalSeries ℤ)) =
        nuPent37 N := by
      rw [nu]
      calc ∑ n ∈ Finset.range (N + 1),
              |coeff n (PowerSeries.expand 37 (by norm_num) (pentagonalSeries ℤ))|
          = ∑ n ∈ Finset.range (N + 1),
              ((if n = 0 then (1 : ℤ) else 0) + (if n = 37 then 1 else 0) +
                (if n = 74 then 1 else 0)) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [hterm n hn]
            split_ifs <;> first | omega | norm_num
        _ = (∑ n ∈ Finset.range (N + 1), if n = 0 then (1 : ℤ) else 0) +
            (∑ n ∈ Finset.range (N + 1), if n = 37 then (1 : ℤ) else 0) +
            (∑ n ∈ Finset.range (N + 1), if n = 74 then (1 : ℤ) else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = nuPent37 N := by
            simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, ↓reduceIte, nuPent37]
            have h37 : (37 < N + 1) ↔ (37 ≤ N) := Nat.lt_succ_iff
            have h74 : (74 < N + 1) ↔ (74 ≤ N) := Nat.lt_succ_iff
            simp only [h37, h74]
    rw [hnu]

/-- Evaluation of `etaSeries a b` up to `q^N` (`37 - 3a ≤ N ≤ 76`). -/
def evEta (B : ℤ) (N a b : ℕ) : ℤ :=
  mulMod B N (mulMod B N (B ^ (37 - 3 * a)) (powMod B N (evPent B N) (2 * a)))
    (powMod B N (evPent37 B N) (2 * b))

/-- `ℓ¹` bound of `etaSeries a b` up to `q^N` (`37 - 3a ≤ N ≤ 76`). -/
def nuEta (N a b : ℕ) : ℤ :=
  (nuPent N) ^ (2 * a) * (nuPent37 N) ^ (2 * b)

/-- **`Cert` for `etaSeries a b`** up to `q^N` (`37 - 3a ≤ N ≤ 76`). -/
theorem cert_etaSeries (B : ℤ) {N a b : ℕ} (ha : 37 - 3 * a ≤ N) (hN : N ≤ 76) :
    Cert B N (etaSeries a b) (evEta B N a b) (nuEta N a b) := by
  have h1 := cert_mulMod (cert_X_pow B ha) (cert_powMod (cert_pent B hN) (2 * a))
  have h2 := cert_mulMod h1 (cert_powMod (cert_expand37_pent B hN) (2 * b))
  simpa only [etaSeries, evEta, nuEta, one_mul] using h2

/-! ## Truncated series certificates at arbitrary `N ≤ 76` -/

theorem cert_th_N (B : ℤ) {N : ℕ} (hN : N ≤ 76) (k : ℕ) :
    Cert B N (th37 k) (packI B ((sh76 k).take (N + 1))) (packI 1 ((sh76 k).take (N + 1))) :=
  cert_of_agree B (agreeTo_take (agree76 k) hN)
    (by rw [List.length_take, length_sh76]; omega)

theorem cert_dth_N (B : ℤ) {N : ℕ} (hN : N ≤ 76) (k : ℕ) :
    Cert B N (Szpiro.Cartier.theta (th37 k))
      (packD B 0 ((sh76 k).take (N + 1))) (packD 1 0 ((sh76 k).take (N + 1))) :=
  cert_theta_of_agree B (agreeTo_take (agree76 k) hN)
    (by rw [List.length_take, length_sh76]; omega)

theorem cert_e4Z_N (B : ℤ) {N : ℕ} (hN : N ≤ 76) :
    Cert B N e4Z (packI B (e4L76.take (N + 1))) (packI 1 (e4L76.take (N + 1))) :=
  cert_of_agree B (agreeTo_take agree76_e4Z hN)
    (by rw [List.length_take, length_e4L76]; omega)

end TauTrack.HeegnerDenom
