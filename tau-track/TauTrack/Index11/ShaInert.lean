module

public import TauTrack.BSDLadder.Level11BSDConsolidation
public import TauTrack.Index11.AllPrimes

/-!
# `Ш(11a1/ℚ)[p] = 0` for every prime inert in `ℚ(√−7)` or in `ℚ(√−2)`

`nsmul_ne_twistPointNeg7` and `nsmul_ne_twistPointNeg8` (`AllPrimes.lean`) give hypothesis (h5) of
Kolyvagin's theorem for 11a1 (`kolyvagin_11a1_Kneg7_unconditional`,
`kolyvagin_11a1_Kneg2_unconditional`) at every odd prime: the Heegner points over `ℚ(√−7)` and
`ℚ(√−2)` are divisible by no odd prime.

* `heegnerPoint_not_mem_nsmul`, `heegnerPointNeg8_not_mem_nsmul`: (h5) for every `n ≥ 3`.
* `torsionBy_sha_curve11a2_eq_bot_of_inert_neg7`: `Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 5` with
  `(−7/p) = −1`.
* `torsionBy_sha_curve11a2_eq_bot_of_inert_neg8`: the same for every prime `p ≠ 5` with
  `(−8/p) = −1`.
* `torsionBy_sha_curve11a2_eq_bot_of_inert`: **`Ш(11a1/ℚ)[p] = 0` for every prime `p` with
  `(−7/p) = −1` or `(−8/p) = −1`** (`p = 5` by the `5`-isogeny descent).
* `torsionBy_sha_curve11a2_eq_bot_of_mod`: the same in congruence form, `p ≡ 3, 5, 6 (mod 7)` or
  `p ≡ 5, 7 (mod 8)`.
* `birchSwinnertonDyer_curve11a2_of_sha_split`: **the Birch–Swinnerton-Dyer conjecture for 11a1
  follows from `Ш(11a1/ℚ)[p] = 0` at the primes split in both fields**
  (`(−7/p) = (−8/p) = 1`); `birchSwinnertonDyer_curve11a2_of_sha_mod` is the congruence form,
  `p ≡ 1, 2, 4 (mod 7)` and `p ≡ 1, 3 (mod 8)`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.WorkedExamples

namespace TauTrack.Index11

open TauTrack.S48 TauTrack.S52 TauTrack.Kolyvagin TauTrack.BSDLadder
open TauTrack.BSDLadder.Level11BSDConsolidation TauTrack.Heegner.Level11HeegnerSystem
open TauTrack.BSDLadder.Velu11 TauTrack.Szpiro TauTrack.Szpiro.SelmerDual

attribute [local instance] fact_neg7 fact_neg2

/-! ### (h5) at every `n ≥ 3` -/

/-- **The Heegner point of 11a1 over `ℚ(√−7)` is divisible by no `n ≥ 3`.** -/
theorem heegnerPoint_not_mem_nsmul {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {ω : K} (hω : ω ^ 2 = ω - 2) {n : ℕ}
    (hn : 3 ≤ n) (Q : (curveK K).toAffine.Point) : n • Q ≠ heegnerPoint hω := by
  simpa using heegnerPoint_ne_nsmul_add_of hω (nsmul_ne_twistPointNeg7 hn) Q 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by simp⟩)

/-- **The Heegner point of 11a1 over `ℚ(√−2)` is divisible by no `n ≥ 3`.** -/
theorem heegnerPointNeg8_not_mem_nsmul {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {s : K} (hs : s ^ 2 = -2) {n : ℕ}
    (hn : 3 ≤ n) (Q : (curveK K).toAffine.Point) : n • Q ≠ heegnerPointNeg8 hs :=
  heegnerPointNeg8_not_mem_nsmul_of hs (nsmul_ne_twistPointNeg8 hn) Q

/-! ### `Ш[p] = 0` at the inert primes -/

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 5` inert in `ℚ(√−7)`.** -/
theorem torsionBy_sha_curve11a2_eq_bot_of_inert_neg7 {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hjac : jacobiSym (-7) p = -1) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hjac
  have hp11 : p ≠ 11 := by
    rintro rfl
    norm_num at hjac
  exact (kolyvagin_11a1_Kneg7_unconditional hp2 hp5 hp11 (by rw [discr_Kneg7]; exact hjac)
    (heegnerPoint_not_mem_nsmul omega_sq_neg7
      (lt_of_le_of_ne hp.two_le (Ne.symm hp2)))).2

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 5` inert in `ℚ(√−2)`.** -/
theorem torsionBy_sha_curve11a2_eq_bot_of_inert_neg8 {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hjac : jacobiSym (-8) p = -1) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hjac
  have hp11 : p ≠ 11 := by
    rintro rfl
    norm_num at hjac
  exact (kolyvagin_11a1_Kneg2_unconditional hp2 hp5 hp11 (by rw [discr_Kneg2]; exact hjac)
    (heegnerPointNeg8_not_mem_nsmul omega_sq_neg2
      (lt_of_le_of_ne hp.two_le (Ne.symm hp2)))).2

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p` inert in `ℚ(√−7)` or in `ℚ(√−2)`.** -/
theorem torsionBy_sha_curve11a2_eq_bot_of_inert {p : ℕ} (hp : p.Prime)
    (hjac : jacobiSym (-7) p = -1 ∨ jacobiSym (-8) p = -1) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  by_cases hp5 : p = 5
  · subst hp5
    exact torsionBy_sha_five_E11Q
  · rcases hjac with h | h
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert_neg7 hp hp5 h
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert_neg8 hp hp5 h

/-! ### Congruence forms -/

/-- For odd `b`: `(−7/b) = −1` if `b ≡ 3, 5, 6 (mod 7)`, and `(−7/b) = 1` if
`b ≡ 1, 2, 4 (mod 7)`. -/
theorem jacobiSym_neg_seven {b : ℕ} (hb : Odd b) :
    ((b % 7 = 3 ∨ b % 7 = 5 ∨ b % 7 = 6) → jacobiSym (-7) b = -1) ∧
      ((b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 4) → jacobiSym (-7) b = 1) := by
  have key : ∀ r : ℕ, r < 28 → r % 2 = 1 →
      ((r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6) → jacobiSym (-7) r = -1) ∧
        ((r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4) → jacobiSym (-7) r = 1) := by
    intro r hr hodd
    interval_cases r <;> simp at hodd ⊢ <;> norm_num
  have e : jacobiSym (-7) b = jacobiSym (-7) (b % 28) := jacobiSym.mod_right (-7) hb
  have h7 : b % 7 = (b % 28) % 7 := by omega
  rw [e, h7]
  exact key _ (Nat.mod_lt _ (by norm_num)) (by have := Nat.odd_iff.mp hb; omega)

/-- For odd `b`: `(−8/b) = −1` if `b ≡ 5, 7 (mod 8)`, and `(−8/b) = 1` if `b ≡ 1, 3 (mod 8)`. -/
theorem jacobiSym_neg_eight {b : ℕ} (hb : Odd b) :
    ((b % 8 = 5 ∨ b % 8 = 7) → jacobiSym (-8) b = -1) ∧
      ((b % 8 = 1 ∨ b % 8 = 3) → jacobiSym (-8) b = 1) := by
  have key : ∀ r : ℕ, r < 32 → r % 2 = 1 →
      ((r % 8 = 5 ∨ r % 8 = 7) → jacobiSym (-8) r = -1) ∧
        ((r % 8 = 1 ∨ r % 8 = 3) → jacobiSym (-8) r = 1) := by
    intro r hr hodd
    interval_cases r <;> simp at hodd ⊢ <;> norm_num
  have e : jacobiSym (-8) b = jacobiSym (-8) (b % 32) := jacobiSym.mod_right (-8) hb
  have h8 : b % 8 = (b % 32) % 8 := by omega
  rw [e, h8]
  exact key _ (Nat.mod_lt _ (by norm_num)) (by have := Nat.odd_iff.mp hb; omega)

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p ≡ 3, 5, 6 (mod 7)` and every prime
`p ≡ 5, 7 (mod 8)`.** -/
theorem torsionBy_sha_curve11a2_eq_bot_of_mod {p : ℕ} (hp : p.Prime)
    (hmod : (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∨ (p % 8 = 5 ∨ p % 8 = 7)) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  by_cases hp2 : p = 2
  · subst hp2
    exact sha_torsionBy_two_E11Q
  have hodd : Odd p := hp.odd_of_ne_two hp2
  refine torsionBy_sha_curve11a2_eq_bot_of_inert hp ?_
  rcases hmod with h | h
  · exact Or.inl ((jacobiSym_neg_seven hodd).1 h)
  · exact Or.inr ((jacobiSym_neg_eight hodd).1 h)

/-! ### The Birch–Swinnerton-Dyer conjecture from the split primes -/

/-- **The Birch–Swinnerton-Dyer conjecture for 11a1 from `Ш[p] = 0` at the primes split in both
`ℚ(√−7)` and `ℚ(√−2)`.** -/
theorem birchSwinnertonDyer_curve11a2_of_sha_split
    (hsha : ∀ p : ℕ, p.Prime → jacobiSym (-7) p = 1 → jacobiSym (-8) p = 1 →
      AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥) :
    (curve11a2.baseChange ℚ).BirchSwinnertonDyer := by
  rw [birchSwinnertonDyer_curve11a2_iff]
  intro hfin
  refine natCard_eq_one_of_torsionBy_prime fun p hp ↦ ?_
  by_cases hp2 : p = 2
  · subst hp2
    exact sha_torsionBy_two_E11Q
  by_cases hp7 : p = 7
  · subst hp7
    exact torsionBy_sha_curve11a2_eq_bot_of_inert hp (Or.inr (by norm_num))
  have : NeZero p := ⟨hp.ne_zero⟩
  have h7 : jacobiSym (-7) p ≠ 0 := by
    rw [Ne, jacobiSym.eq_zero_iff_not_coprime, not_not]
    exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp7)
  have h8 : jacobiSym (-8) p ≠ 0 := by
    rw [Ne, jacobiSym.eq_zero_iff_not_coprime, not_not]
    exact Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  rcases jacobiSym.trichotomy (-7) p with h | h | h
  · exact absurd h h7
  · rcases jacobiSym.trichotomy (-8) p with h' | h' | h'
    · exact absurd h' h8
    · exact hsha p hp h h'
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert hp (Or.inr h')
  · exact torsionBy_sha_curve11a2_eq_bot_of_inert hp (Or.inl h)

/-- **The Birch–Swinnerton-Dyer conjecture for 11a1 from `Ш[p] = 0` at the primes
`p ≡ 1, 2, 4 (mod 7)` with `p ≡ 1, 3 (mod 8)`.** The first such primes are `11, 43, 67, 107`. -/
theorem birchSwinnertonDyer_curve11a2_of_sha_mod
    (hsha : ∀ p : ℕ, p.Prime → (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → (p % 8 = 1 ∨ p % 8 = 3) →
      AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥) :
    (curve11a2.baseChange ℚ).BirchSwinnertonDyer := by
  refine birchSwinnertonDyer_curve11a2_of_sha_split fun p hp h7 h8 ↦ ?_
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h8
  have hodd : Odd p := hp.odd_of_ne_two hp2
  refine hsha p hp ?_ ?_
  · by_contra hc
    have h7' : p % 7 ≠ 0 := by
      intro h0
      have : p = 7 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
      subst this
      norm_num at h7
    have := (jacobiSym_neg_seven hodd).1 (by omega)
    rw [h7] at this
    norm_num at this
  · by_contra hc
    have := (jacobiSym_neg_eight hodd).1 (by have := Nat.odd_iff.mp hodd; omega)
    rw [h8] at this
    norm_num at this

end TauTrack.Index11
