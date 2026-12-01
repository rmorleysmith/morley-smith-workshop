import TauTrack.S69.Eta26Form

/-!
# The character of an eta quotient is multiplicative in the exponents

The eta-quotient criterion of Newman, Gordon–Hughes and Ligozat (TauCeti,
`DedekindEta/Nebentypus.lean`) attaches to an admissible exponent vector `r` of level `N` and
weight `k` the character `χ_r(d) = ((−1)^k ∏_δ δ^{r_δ} / d)` modulo `N` (`etaQuotientChar`).
Since the Kronecker symbol is multiplicative in its numerator,

  `χ_{r + s} = χ_r · χ_s`   (`etaQuotientChar_add`).

So the admissible exponent vectors of level `N` form an additive monoid graded by the character,
and those with trivial character form a submonoid. This is the corrected form of the June 2026
statement "admissibility is linear" (`docs/FUGUE-RECHECK-2026-12-01.md` §4), which put every
admissible eta quotient on `Γ₀(N)` and left out the nebentypus.
-/

open TauCeti TauCeti.ModularForm

namespace TauTrack.S69.EtaCharMul

/-- `(δ / d) ≠ 0` for `δ ∣ N` and `d` prime to `N`. -/
theorem kroneckerSym_ne_zero_of_dvd {N : ℕ} {δ : ℕ} (hδ : δ ∣ N) {d : ℤ}
    (hd : IsCoprime d N) : (kroneckerSym δ d : ℂ) ≠ 0 := by
  rw [Int.cast_ne_zero, Ne, kroneckerSym_eq_zero_iff, not_not, ← Int.isCoprime_iff_gcd_eq_one]
  exact hd.symm.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hδ)

theorem kroneckerSym_neg_one_ne_zero (d : ℤ) : (kroneckerSym (-1) d : ℂ) ≠ 0 := by
  rw [Int.cast_ne_zero, Ne, kroneckerSym_eq_zero_iff, not_not]
  simp

/-- **The character of an eta quotient is multiplicative in the exponent vector**:
`χ_{r + s} = χ_r · χ_s`, with weights adding. -/
theorem etaQuotientChar_add {N : ℕ} [NeZero N] {r s : ℕ → ℤ} {k l : ℤ}
    (hk : ∑ δ ∈ N.divisors, r δ = 2 * k) (h24 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * r δ)
    (h24' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * r δ)
    (hl : ∑ δ ∈ N.divisors, s δ = 2 * l) (h24s : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * s δ)
    (h24s' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * s δ)
    (hkl : ∑ δ ∈ N.divisors, (r + s) δ = 2 * (k + l))
    (h24rs : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * (r + s) δ)
    (h24rs' : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * (r + s) δ) :
    etaQuotientChar N (r + s) (k + l) hkl h24rs h24rs' =
      etaQuotientChar N r k hk h24 h24' * etaQuotientChar N s l hl h24s h24s' := by
  ext u
  set d : ℤ := ((u : ZMod N).val : ℤ)
  have hd : (d : ZMod N) = u := by simp [d]
  have hcop : IsCoprime d N :=
    Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime u)
  rw [MonoidHom.mul_apply, Units.val_mul, etaQuotientChar_apply hkl h24rs h24rs' u hd,
    etaQuotientChar_apply hk h24 h24' u hd, etaQuotientChar_apply hl h24s h24s' u hd,
    zpow_add₀ (kroneckerSym_neg_one_ne_zero d)]
  have hprod : ∏ δ ∈ N.divisors, (kroneckerSym δ d : ℂ) ^ (r + s) δ =
      (∏ δ ∈ N.divisors, (kroneckerSym δ d : ℂ) ^ r δ) *
        ∏ δ ∈ N.divisors, (kroneckerSym δ d : ℂ) ^ s δ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ hδ ↦ ?_
    rw [Pi.add_apply, zpow_add₀ (kroneckerSym_ne_zero_of_dvd (Nat.dvd_of_mem_divisors hδ) hcop)]
  rw [hprod]
  ring

end TauTrack.S69.EtaCharMul
