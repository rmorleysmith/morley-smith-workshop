/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CentralValue32.TunnellAllN

/-!
# The root number of `E_n` as a functional equation

For every squarefree `n ≥ 1` there is a cusp form `f` of weight `2` on `Γ₁(M)` whose
`q`-expansion is the `L`-series of `E_n : y² = x³ − n²x`, with
`M = 32n²` for odd `n` and `M = 16n²` for even `n`, such that

  `Λ(2 − s) = ε(n) Λ(s)`,  `Λ(s) = M^{s/2}(2π)^{−s}Γ(s)L(f, s)`,

with **`ε(n) = +1` for `n ≡ 1, 2, 3 (mod 8)`** and `ε(n) = −1` for `n ≡ 5, 6, 7 (mod 8)`
(`exists_cuspForm_congruentCurve_functional_equation`). `TunnellAllN.lean` uses the sign `−1` for
the classes `5, 6, 7` (central zero); the sign `+1` for the classes `1, 2, 3` is new here
(`docs/TUNNELL-ALL-N.md` §10 point 2).

The twist is chosen with a character prime to the level, so Birch's lemma
(`FrickeLevel.twistForm_functional_equation`, `docs/TUNNELL-ALL-N.md` §2) applies:

* `n` odd: `f = f₃₂ ⊗ χ_D` with `D = n` (`n ≡ 1 (mod 4)`) or `D = −n` (`n ≡ 3 (mod 4)`), level
  `32n²`, sign `−c₀χ_D(−32)/32 = χ_D(−2) = sign(D)χ₈(D)` (`twistChiD_eta32_functional_equation`).
* `n = 2m`: `f = g ⊗ χ_D`, `g = f₃₂ ⊗ χ₈` of level `64`, with `D = m` (`m ≡ 1 (mod 4)`,
  `qExpansion_twist_gForm_eq_congruentCurve_of_pos`) or `D = −m` (`m ≡ 3 (mod 4)`), level
  `64m² = 16n²`, sign `χ_D(−64)·(−c₀/64) = χ_D(−1) = sign(D)` (`twist_gForm_functional_equation`).

For `n ≡ 1, 2 (mod 8)` the corpus attaches `D = −4n` resp. `D = −8m` to `E_n` (Tunnell's
discriminants, `TunnellAllN.lean` §4), which are not prime to `32`; the characters `χ_n` and
`χ_m` used here give the same `L`-series and are prime to the level. The levels `32n²` (odd `n`)
and `16n²` (even `n`) are the conductors of `E_n` (recalled).
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup WeierstrassCurve TauCeti PowerSeries
  Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauTrack.CongruentDescent

open TauTrack.CentralValue32 TauTrack.GrossZagier TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.GrossZagier.TunnellQuaternions (eta32FormGamma0 coe_eta32FormGamma0)
open TauTrack.S75.TwistFricke (chiD chiD_neg_two chiD_neg_two_of_neg coprime_two_natAbs
  isFundamentalDiscr_neg)
open TauTrack.S56 (E32Q modularity_32a)
open TauCeti.Multiquadratic

/-! ### The functional equations at levels `32D²` and `64D²` -/

/-- **`Λ(f₃₂ ⊗ χ_D, 2 − s) = χ_D(−2) Λ(f₃₂ ⊗ χ_D, s)`** at level `32D²`, for odd fundamental
`D`. -/
theorem twistChiD_eta32_functional_equation {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hodd : Odd D) [NeZero D.natAbs] (s : ℂ) :
    CuspForm.frickeCompletedL (twistChiD 32 hD eta32FormGamma0)
        ((32 * D.natAbs ^ 2).toPNat (NeZero.pos _)) (2 - s) =
      chiD hD (-2) * CuspForm.frickeCompletedL (twistChiD 32 hD eta32FormGamma0)
        ((32 * D.natAbs ^ 2).toPNat (NeZero.pos _)) s := by
  have hcop : Nat.Coprime 32 D.natAbs := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
    exact Nat.Coprime.pow_left 5 (coprime_two_natAbs hodd)
  rw [twistChiD_eq_twistForm, FrickeLevel.twistForm_functional_equation eta32FormGamma0
    (c₀ := -32) (fun z ↦ by simp only [coe_eta32FormGamma0]; exact eta32Form_frickeGL_smul z)
    (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) hcop s]
  have h2 := chiD_two_mul_self hD hodd
  have e : (-((32 : ℕ) : ZMod D.natAbs)) = (-2) * (2 * 2) * (2 * 2) := by push_cast; ring
  simp only [e, map_mul, h2]
  ring

/-- **`Λ(g ⊗ χ_D, 2 − s) = χ_D(−1) Λ(g ⊗ χ_D, s)`** at level `64D²`, for odd fundamental `D`,
where `g = f₃₂ ⊗ χ₈`. -/
theorem twist_gForm_functional_equation {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : Odd D)
    [NeZero D.natAbs] (s : ℂ) :
    CuspForm.frickeCompletedL (FrickeLevel.twistForm gForm (chiD hD))
        ((64 * D.natAbs ^ 2).toPNat (NeZero.pos _)) (2 - s) =
      chiD hD (-1) * CuspForm.frickeCompletedL (FrickeLevel.twistForm gForm (chiD hD))
        ((64 * D.natAbs ^ 2).toPNat (NeZero.pos _)) s := by
  have hcop : Nat.Coprime 64 D.natAbs := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
    exact Nat.Coprime.pow_left 6 (coprime_two_natAbs hodd)
  rw [FrickeLevel.twistForm_functional_equation gForm (c₀ := -64) gForm_frickeGL_smul
    (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) hcop s]
  have h2 := chiD_two_mul_self hD hodd
  have e : (-((64 : ℕ) : ZMod D.natAbs)) = (-1) * (2 * 2) * (2 * 2) * (2 * 2) := by
    push_cast; ring
  simp only [e, map_mul, h2]
  ring

/-! ### The class `2`: `E_{2m}` is the twist of `g` by `χ_m` -/

/-- **`a_k(E_{2m}) = χ_m(k) χ₈(k) a_k(E₁)`** for squarefree `2m`, `m` fundamental. -/
theorem congruentCurve_two_mul_LFunction_eq_of_pos {m : ℕ} (hsq : Squarefree (2 * m))
    (hD : Int.IsFundamentalDiscr (m : ℤ)) (k : ℕ) :
    (congruentCurve (2 * m)).LFunction k =
      fundamentalDiscriminantChar (m : ℤ) hD (k : ZMod (m : ℤ).natAbs) *
        ZMod.χ₈ (k : ZMod 8) * E32Q.LFunction k := by
  have hn : 0 < 2 * m := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hsq; exact not_squarefree_zero hsq
  have hnotdvd : ∀ p, p.Prime → p ≠ 2 → ¬ p ∣ 2 * m → ¬ p ∣ m := fun p _ _ hpn h ↦
    hpn (Dvd.dvd.mul_left h 2)
  have hleg : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      fundamentalDiscriminantChar (m : ℤ) hD (p : ZMod (m : ℤ).natAbs) =
        legendreSym p (m : ℤ) := fun p _ hp2 ↦ by
    simpa using fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp2
  refine congruentCurve_LFunction_eq_of_twist hn hsq
    (fun k ↦ fundamentalDiscriminantChar (m : ℤ) hD (k : ZMod (m : ℤ).natAbs) *
      ZMod.χ₈ (k : ZMod 8)) (by simp) (fun a b ↦ by simp only [Nat.cast_mul, map_mul]; ring)
    ?_ ?_ ?_ k
  · intro p hp hp2 hpn
    have hpm : p ∣ m :=
      ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left hpn
    have h0 : fundamentalDiscriminantChar (m : ℤ) hD (p : ZMod (m : ℤ).natAbs) = 0 := by
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      have hpD : p ∣ (m : ℤ).natAbs := by simpa using hpm
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hpD)
    simp only [h0, zero_mul]
  · intro p hp hp2 hpn
    have : Fact p.Prime := ⟨hp⟩
    have hm0 : ((m : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnotdvd p hp hp2 hpn
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    rw [mul_pow, hleg p hp2, legendreSym.sq_one p hm0, chi8_natCast_sq_of_odd hodd, one_mul]
  · intro p hpF hp4 hpn
    have hp2 : p ≠ 2 := by omega
    rw [hleg p hp2, show -(((2 * m : ℕ) : ℤ)) = 2 * ((-1) * (m : ℤ)) by push_cast; ring,
      legendreSym.mul, legendreSym.mul, legendreSym.at_two hp2, legendreSym.at_neg_one hp2,
      ZMod.χ₄_nat_one_mod_four hp4]
    ring

/-- **The `q`-expansion of `g ⊗ χ_m` is the `L`-series of `E_{2m}`** for `m` fundamental. -/
theorem qExpansion_twist_gForm_eq_congruentCurve_of_pos {m : ℕ} (hsq : Squarefree (2 * m))
    (hD : Int.IsFundamentalDiscr (m : ℤ)) [NeZero (m : ℤ).natAbs] (k : ℕ) :
    (qExpansion 1 (FrickeLevel.twistForm gForm (chiD hD))).coeff k =
      ((congruentCurve (2 * m)).LFunction k : ℂ) := by
  rw [FrickeLevel.qExpansion_twistForm_coeff, qExpansion_gForm_coeff,
    congruentCurve_two_mul_LFunction_eq_of_pos hsq hD k, modularity_32a]
  simp only [chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  ring

/-! ### `E_n` for every squarefree `n` -/

/-- Odd `n`: the form `f₃₂ ⊗ χ_D`, `D = ±n`, of level `32n²`, with sign `χ_D(−2)`. -/
theorem exists_cuspForm_congruentCurve_odd {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDn : D = -n ∨ D = n) [NeZero D.natAbs] (hodd : Odd D) :
    ∃ (M : ℕ) (hM : 0 < M) (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2),
      M = 32 * n ^ 2 ∧
      (∀ k, (qExpansion 1 f).coeff k = ((congruentCurve n).LFunction k : ℂ)) ∧
      ∀ s, CuspForm.frickeCompletedL f (M.toPNat hM) (2 - s) =
        chiD hD (-2) * CuspForm.frickeCompletedL f (M.toPNat hM) s := by
  refine ⟨32 * D.natAbs ^ 2, NeZero.pos _, twistChiD 32 hD eta32FormGamma0, ?_,
    qExpansion_twistChiD_eta32_eq_congruentCurve hn hsq hD (hDn.imp id Or.inl),
    twistChiD_eta32_functional_equation hD hodd⟩
  rcases hDn with rfl | rfl <;> simp

/-- `n = 2m`: the form `g ⊗ χ_D`, `D = ±m`, of level `64m²`, with sign `χ_D(−1)`. -/
theorem exists_cuspForm_congruentCurve_even {m : ℕ} (hsq : Squarefree (2 * m)) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDm : D = m ∨ D = -m) [NeZero D.natAbs] (hodd : Odd D) :
    ∃ (M : ℕ) (hM : 0 < M) (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2),
      M = 16 * (2 * m) ^ 2 ∧
      (∀ k, (qExpansion 1 f).coeff k = ((congruentCurve (2 * m)).LFunction k : ℂ)) ∧
      ∀ s, CuspForm.frickeCompletedL f (M.toPNat hM) (2 - s) =
        chiD hD (-1) * CuspForm.frickeCompletedL f (M.toPNat hM) s := by
  refine ⟨64 * D.natAbs ^ 2, NeZero.pos _, FrickeLevel.twistForm gForm (chiD hD), ?_,
    ?_, twist_gForm_functional_equation hD hodd⟩
  · rcases hDm with rfl | rfl <;> simp <;> ring
  · rcases hDm with rfl | rfl
    · exact qExpansion_twist_gForm_eq_congruentCurve_of_pos hsq hD
    · exact qExpansion_twist_gForm_eq_congruentCurve hsq hD

/-- **The root number of `E_n`**: for squarefree `n`, a cusp form `f` of weight `2` and level
`M = 32n²` (`n` odd) or `16n²` (`n` even) has the `L`-series of `E_n` as its `q`-expansion, and
its completed `L`-function `Λ(s) = M^{s/2}(2π)^{−s}Γ(s)L(f, s)` satisfies
`Λ(2 − s) = ε Λ(s)`, with `ε = +1` for `n ≡ 1, 2, 3 (mod 8)` and `ε = −1` for
`n ≡ 5, 6, 7 (mod 8)`. -/
theorem exists_cuspForm_congruentCurve_functional_equation {n : ℕ} (hsq : Squarefree n) :
    ∃ (M : ℕ) (hM : 0 < M) (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2),
      M = (if n % 2 = 1 then 32 else 16) * n ^ 2 ∧
      (∀ k, (qExpansion 1 f).coeff k = ((congruentCurve n).LFunction k : ℂ)) ∧
      ∀ s, CuspForm.frickeCompletedL f (M.toPNat hM) (2 - s) =
        (if n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 then 1 else -1) *
          CuspForm.frickeCompletedL f (M.toPNat hM) s := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hsq; exact not_squarefree_zero hsq
  have h4 := not_four_dvd_of_squarefree hsq
  by_cases hn2 : n % 2 = 1
  · rw [ite_eq_left hn2]
    by_cases h41 : n % 4 = 1
    · have hD := isFundamentalDiscr_natCast hsq h41
      have : NeZero (n : ℤ).natAbs := hD.neZero_natAbs
      have hodd : Odd (n : ℤ) := by rw [Int.odd_natCast, Nat.odd_iff]; omega
      obtain ⟨M, hM, f, hMeq, hq, hfe⟩ :=
        exists_cuspForm_congruentCurve_odd hn hsq hD (Or.inr rfl) hodd
      refine ⟨M, hM, f, hMeq, hq, fun s ↦ ?_⟩
      rw [hfe, chiD_neg_two, Int.sign_eq_one_of_pos (by omega), ZMod.χ₈_int_eq_if_mod_eight]
      by_cases h81 : n % 8 = 1
      · rw [ite_eq_left (Or.inl h81), ite_eq_right (by omega), ite_eq_left (by omega)]
        norm_num
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        norm_num
    · have h43 : n % 4 = 3 := by omega
      have hD := isFundamentalDiscr_neg h43 hsq
      have : NeZero (-(n : ℤ)).natAbs := hD.neZero_natAbs
      have hodd : Odd (-(n : ℤ)) := by rw [odd_neg, Int.odd_natCast, Nat.odd_iff]; omega
      obtain ⟨M, hM, f, hMeq, hq, hfe⟩ :=
        exists_cuspForm_congruentCurve_odd hn hsq hD (Or.inl rfl) hodd
      refine ⟨M, hM, f, hMeq, hq, fun s ↦ ?_⟩
      rw [hfe, chiD_neg_two_of_neg hD h43]
      by_cases h87 : n % 8 = 7
      · rw [ite_eq_left h87, ite_eq_right (by omega)]
      · rw [ite_eq_right h87, ite_eq_left (by omega)]
  · rw [ite_eq_right hn2]
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hmsq : Squarefree m := hsq.of_mul_right
    by_cases h41 : m % 4 = 1
    · have hD := isFundamentalDiscr_natCast hmsq h41
      have : NeZero (m : ℤ).natAbs := hD.neZero_natAbs
      have hodd : Odd (m : ℤ) := by rw [Int.odd_natCast, Nat.odd_iff]; omega
      obtain ⟨M, hM, f, hMeq, hq, hfe⟩ :=
        exists_cuspForm_congruentCurve_even hsq hD (Or.inl rfl) hodd
      refine ⟨M, hM, f, hMeq, hq, fun s ↦ ?_⟩
      have hm1 : chiD hD (-1) = 1 := by
        simp only [chiD, fundamentalDiscriminantCharCast_apply,
          fundamentalDiscriminantChar_neg_one, Int.sign_eq_one_of_pos (by omega : (0 : ℤ) < m)]
        norm_num
      rw [hfe, hm1, ite_eq_left (by omega)]
    · have h43 : m % 4 = 3 := by omega
      have hD := isFundamentalDiscr_neg h43 hmsq
      have : NeZero (-(m : ℤ)).natAbs := hD.neZero_natAbs
      have hodd : Odd (-(m : ℤ)) := by rw [odd_neg, Int.odd_natCast, Nat.odd_iff]; omega
      obtain ⟨M, hM, f, hMeq, hq, hfe⟩ :=
        exists_cuspForm_congruentCurve_even hsq hD (Or.inr rfl) hodd
      refine ⟨M, hM, f, hMeq, hq, fun s ↦ ?_⟩
      have hm1 : chiD hD (-1) = -1 := by
        simp only [chiD, fundamentalDiscriminantCharCast_apply,
          fundamentalDiscriminantChar_neg_one,
          Int.sign_eq_neg_one_of_neg (by omega : -(m : ℤ) < 0)]
        norm_num
      rw [hfe, hm1, ite_eq_right (by omega)]

/-- **The sign `+1` in the classes `1, 2, 3`**: for squarefree `n ≡ 1, 2, 3 (mod 8)` the completed
`L`-function of `E_n` (through a cusp form of level `32n²` or `16n²` whose `q`-expansion is the
`L`-series of `E_n`) satisfies `Λ(2 − s) = Λ(s)`. -/
theorem exists_cuspForm_congruentCurve_functional_equation_plus {n : ℕ} (hsq : Squarefree n)
    (hn8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) :
    ∃ (M : ℕ) (hM : 0 < M) (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2),
      M = (if n % 2 = 1 then 32 else 16) * n ^ 2 ∧
      (∀ k, (qExpansion 1 f).coeff k = ((congruentCurve n).LFunction k : ℂ)) ∧
      ∀ s, CuspForm.frickeCompletedL f (M.toPNat hM) (2 - s) =
        CuspForm.frickeCompletedL f (M.toPNat hM) s := by
  obtain ⟨M, hM, f, hMeq, hq, hfe⟩ := exists_cuspForm_congruentCurve_functional_equation hsq
  exact ⟨M, hM, f, hMeq, hq, fun s ↦ by rw [hfe, ite_eq_left hn8, one_mul]⟩

end TauTrack.CongruentDescent
