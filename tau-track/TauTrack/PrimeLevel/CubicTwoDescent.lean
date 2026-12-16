/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S51.ParityAtTwo
import TauTrack.S51.ShaTwo
import TauTrack.S52.ParityObstruction
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Generic cubic 2-descent helpers for prime-conductor curves

Packages the recurring 2-adic descent machinery used across all trivial-torsion prime-conductor
curves (`307a/b/c/d`, `431a`, `443a`, `503a/b`, `557a`, `659a`):

1. **Mod-`2^k` local obstruction engines** (`no_point_of_mod4`, `no_one_of_mod4`,
   `no_point_of_mod8`, `no_one_of_mod8`, `no_point_of_mod16`, `no_one_of_mod16`):
   eliminates per-curve copy-paste of `exists_scaling` + `ZMod 2^k` case splits.
2. **Diagonal `ℚ₂`-root obstruction** (`no_diag_of_mod32`, `no_diag_2tors_of_mod32`) +
   **Hensel root wrapper** (`exists_padicInt_root_mod`): when `(2) = 𝔭₁ 𝔭₂ 𝔭₃` splits
   completely (`431a1`, `503a1`, `503b1`), evaluates `x - T = u · s²` at the 3 `ℚ₂`-roots
   to obtain a diagonal system checked over the 7 squares mod `32`.
3. **Multi-prime parity at 2** (`two_prime_parity_of_isSquare`, `three_prime_parity_of_isSquare`):
   uniformly covers `(2) = 𝔭₁ 𝔭₂` (`f = 1, 2`), `(2) = 𝔭₁ 𝔭₂²` (`f = 1, 1`), and
   `(2) = 𝔭₁ 𝔭₂ 𝔭₃` (`f = 1, 1, 1`).
4. **`odd_norm_of_primesAboveTwo`**: proves `Odd (Algebra.norm ℤ x)` outside any finite set of
   prime ideals containing all primes above `2`.
-/

open IsDedekindDomain NumberField Polynomial
open scoped NumberField

namespace TauTrack.PrimeLevel

/-! ## 1. Odd norm outside all primes above `2` -/

theorem odd_norm_of_notMem_primesAboveTwo_set {F : Type*} [Field F] [NumberField F]
    {S : Set (Ideal (𝓞 F))}
    (h2 : ∀ P : Ideal (𝓞 F), P.IsMaximal → (2 : 𝓞 F) ∈ P → P ∈ S)
    {x : 𝓞 F} (hx : ∀ P ∈ S, x ∉ P) :
    Odd (Algebra.norm ℤ x) := by
  have hx0 : x ≠ 0 := by
    intro h0
    obtain ⟨P, hP, h2P⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 F)}) (by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      obtain ⟨c, hc⟩ := htop
      have hn := congrArg (Algebra.norm ℤ) hc
      rw [map_mul, map_one, show (2 : 𝓞 F) = algebraMap ℤ (𝓞 F) 2 by simp,
        Algebra.norm_algebraMap] at hn
      have hfin : 0 < Module.finrank ℤ (𝓞 F) := by
        rw [NumberField.RingOfIntegers.rank]
        exact Module.finrank_pos
      have h2dvd : (2 : ℤ) ∣ (1 : ℤ) := by
        rw [hn]
        exact (dvd_pow_self (2 : ℤ) hfin.ne').mul_right _
      norm_num at h2dvd)
    exact hx P (h2 P hP (h2P (Ideal.mem_span_singleton_self 2))) (h0 ▸ P.zero_mem)
  have htop : Ideal.span {x} ⊔ Ideal.span {(2 : 𝓞 F)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have h2P : (2 : 𝓞 F) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self 2))
    have hxP : x ∈ P := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
    exact hx P (h2 P hP h2P) hxP
  have hunit : IsUnit (2 : 𝓞 F ⧸ Ideal.span {x}) := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
    obtain ⟨a, ha, b, hb, hab⟩ := htop
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have ha0 : Ideal.Quotient.mk (Ideal.span {x}) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ c) ?_
    calc (2 : 𝓞 F ⧸ Ideal.span {x}) * Ideal.Quotient.mk _ c =
          Ideal.Quotient.mk (Ideal.span {x}) (a + c * 2) := by
          rw [map_add, ha0, zero_add, map_mul, map_ofNat, mul_comm]
      _ = 1 := by rw [hab, map_one]
  have hfin : Finite (𝓞 F ⧸ Ideal.span {x}) := by
    rw [← Ideal.absNorm_ne_zero_iff, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx0
  have hodd := TauTrack.S51.odd_card_of_isUnit_two hunit
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton] at hodd
  exact Int.natAbs_odd.mp hodd

/-! ## 2. Multi-prime parity at `2` (2-prime and 3-prime splitting) -/

section MultiPrimeParity

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra ℚ L] [FiniteDimensional ℚ L]

private theorem exists_pow_factor_of_span (w : HeightOneSpectrum B) {θ : B}
    (hθ : w.asIdeal = Ideal.span {θ}) {x : B} (hx : x ≠ 0) :
    ∃ (k : ℕ) (a : B), x = θ ^ k * a ∧ a ∉ w.asIdeal ∧ a ≠ 0 := by
  have hθ0 : θ ≠ 0 := fun h0 ↦ w.ne_bot (by rw [hθ, h0, Ideal.span_singleton_eq_bot])
  have hv0 : w.intValuation x ≠ 0 := w.intValuation_ne_zero x hx
  obtain ⟨k, hk⟩ : ∃ k : ℕ, w.intValuation x = WithZero.exp (-(k : ℤ)) := by
    have hle : w.intValuation x ≤ 1 := w.intValuation_le_one x
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hv0
    have hmle : m ≤ 1 := WithZero.coe_le_coe.mp (by simpa [← hm] using hle)
    have hm0 : Multiplicative.toAdd m ≤ 0 := hmle
    refine ⟨(-Multiplicative.toAdd m).toNat, ?_⟩
    rw [← hm]
    have h1 : -((-Multiplicative.toAdd m).toNat : ℤ) = Multiplicative.toAdd m := by omega
    rw [h1]; rfl
  have hθk : w.asIdeal ^ k = Ideal.span {θ ^ k} := by
    rw [hθ, Ideal.span_singleton_pow]
  have hxmem : x ∈ w.asIdeal ^ k := by
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, hk]
  rw [hθk, Ideal.mem_span_singleton] at hxmem
  obtain ⟨a, hxa⟩ := hxmem
  have ha0 : a ≠ 0 := fun h0 ↦ hx (by rw [hxa, h0, mul_zero])
  have hθ_val : w.intValuation θ = WithZero.exp (-1 : ℤ) :=
    w.intValuation_singleton hθ0 hθ
  have ha_val : w.intValuation a = 1 := by
    have hmul : w.intValuation x = w.intValuation (θ ^ k) * w.intValuation a := by
      rw [hxa, map_mul]
    rw [hk, map_pow, hθ_val, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one] at hmul
    have hne : WithZero.exp (-(k : ℤ)) ≠ 0 := WithZero.exp_ne_zero
    exact mul_left_cancel₀ hne (by simpa using hmul.symm)
  have ha_not : a ∉ w.asIdeal := by
    intro hmem
    have hlt : w.intValuation a < 1 := (w.intValuation_lt_one_iff_mem a).mpr hmem
    rw [ha_val] at hlt
    exact lt_irrefl _ hlt
  exact ⟨k, a, hxa, ha_not, ha0⟩

omit [IsDedekindDomain B] in
private theorem norm_ne_zero_of_ne_zero {x : B} (hx : x ≠ 0) :
    Algebra.norm ℚ (algebraMap B L x) ≠ 0 := by
  have hxL : algebraMap B L x ≠ 0 :=
    (map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr hx
  exact Algebra.norm_ne_zero_iff.mpr hxL

omit [Algebra ℚ L] [FiniteDimensional ℚ L] in
private theorem valuation_eq_exp_of_pow_mul (w : HeightOneSpectrum B) {θ : B}
    (hθ : w.asIdeal = Ideal.span {θ}) {x a : B} {k : ℕ}
    (hx : x = θ ^ k * a) (ha : a ∉ w.asIdeal) :
    w.valuation L (algebraMap B L x) = WithZero.exp (-(k : ℤ)) := by
  have hθ0 : θ ≠ 0 := fun h0 ↦ w.ne_bot (by rw [hθ, h0, Ideal.span_singleton_eq_bot])
  rw [hx, map_mul, map_pow, map_mul, map_pow, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
    w.intValuation_singleton hθ0 hθ, (w.intValuation_eq_one_iff.mpr ha), mul_one,
    ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]

/-- **Two-prime parity at `2`**: if `w₁ = (θ₁)` has `v₂(N θ₁) = f₁`, `w₂ = (θ₂)` has
`v₂(N θ₂) = f₂`, `θ₁ ∉ w₂`, `θ₂ ∉ w₁`, and every element outside `w₁ ∪ w₂` has 2-adic unit norm,
then for any `u ∈ Lˣ` with `IsSquare (N u)`, `2 ∣ f₁ * v_{w₁}(u) + f₂ * v_{w₂}(u)`. -/
theorem two_prime_parity_of_isSquare (w₁ w₂ : HeightOneSpectrum B) {θ₁ θ₂ : B} {f₁ f₂ : ℕ}
    (hθ₁ : w₁.asIdeal = Ideal.span {θ₁}) (hθ₂ : w₂.asIdeal = Ideal.span {θ₂})
    (h12 : θ₁ ∉ w₂.asIdeal) (h21 : θ₂ ∉ w₁.asIdeal)
    (hN₁ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₁)) = f₁)
    (hN₂ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₂)) = f₂)
    (hunit : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal →
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    (u : Lˣ) (hu : IsSquare (Algebra.norm ℚ (u : L))) :
    (2 : ℤ) ∣ (f₁ : ℤ) * Multiplicative.toAdd (w₁.valuationOfNeZero u) +
      (f₂ : ℤ) * Multiplicative.toAdd (w₂.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hθ₁0 : θ₁ ≠ 0 := fun h0 ↦ w₁.ne_bot (by rw [hθ₁, h0, Ideal.span_singleton_eq_bot])
  have hθ₂0 : θ₂ ≠ 0 := fun h0 ↦ w₂.ne_bot (by rw [hθ₂, h0, Ideal.span_singleton_eq_bot])
  have hdecomp : ∀ x : B, x ≠ 0 → ∃ k₁ k₂ : ℕ,
      w₁.valuation L (algebraMap B L x) = WithZero.exp (-(k₁ : ℤ)) ∧
      w₂.valuation L (algebraMap B L x) = WithZero.exp (-(k₂ : ℤ)) ∧
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L x)) = (f₁ * k₁ + f₂ * k₂ : ℕ) := by
    intro x hx
    obtain ⟨k₁, y, hxy, hy1, hy0⟩ := exists_pow_factor_of_span w₁ hθ₁ hx
    obtain ⟨k₂, a, hya, ha2, ha0⟩ := exists_pow_factor_of_span w₂ hθ₂ hy0
    have ha1 : a ∉ w₁.asIdeal := fun hmem ↦ hy1 (hya ▸ w₁.asIdeal.mul_mem_left _ hmem)
    have hθ₁k_not : θ₁ ^ k₁ ∉ w₂.asIdeal := fun h ↦ h12 (w₂.isPrime.mem_of_pow_mem k₁ h)
    have hθ₂k_not : θ₂ ^ k₂ ∉ w₁.asIdeal := fun h ↦ h21 (w₁.isPrime.mem_of_pow_mem k₂ h)
    have h1 := valuation_eq_exp_of_pow_mul (L := L) w₁ hθ₁ hxy hy1
    have h2 := valuation_eq_exp_of_pow_mul (L := L) w₂ hθ₂
      (show x = θ₂ ^ k₂ * (θ₁ ^ k₁ * a) by rw [hxy, hya]; ring)
      (fun h ↦ (w₂.isPrime.mem_or_mem h).elim hθ₁k_not ha2)
    have hN : padicValRat 2 (Algebra.norm ℚ (algebraMap B L x)) = (f₁ * k₁ + f₂ * k₂ : ℕ) := by
      rw [hxy, hya, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow,
        padicValRat.mul (pow_ne_zero k₁ (norm_ne_zero_of_ne_zero hθ₁0))
          (mul_ne_zero (pow_ne_zero k₂ (norm_ne_zero_of_ne_zero hθ₂0)) (norm_ne_zero_of_ne_zero ha0)),
        padicValRat.mul (pow_ne_zero k₂ (norm_ne_zero_of_ne_zero hθ₂0)) (norm_ne_zero_of_ne_zero ha0),
        padicValRat.pow (Algebra.norm ℚ (algebraMap B L θ₁)),
        padicValRat.pow (Algebra.norm ℚ (algebraMap B L θ₂)),
        hN₁, hN₂, hunit a ha1 ha2]
      push_cast; ring
    exact ⟨k₁, k₂, h1, h2, hN⟩
  obtain ⟨num, den, hden, hu_eq⟩ := IsFractionRing.div_surjective (A := B) (u : L)
  have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
  have hnum0 : num ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hu_eq, h0, map_zero, zero_div])
  obtain ⟨a₁, a₂, hv1n, hv2n, hNn⟩ := hdecomp num hnum0
  obtain ⟨b₁, b₂, hv1d, hv2d, hNd⟩ := hdecomp den hden0
  have hv1 : Multiplicative.toAdd (w₁.valuationOfNeZero u) = (b₁ : ℤ) - a₁ := by
    have h : w₁.valuation L (u : L) = WithZero.exp ((b₁ : ℤ) - a₁) := by
      rw [← hu_eq, map_div₀, hv1n, hv1d, ← WithZero.exp_sub]; congr 1; omega
    have hm : ((w₁.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd (w₁.valuationOfNeZero u)) := rfl
    rw [← w₁.valuationOfNeZero_eq u, hm, WithZero.exp_inj] at h
    exact h
  have hv2 : Multiplicative.toAdd (w₂.valuationOfNeZero u) = (b₂ : ℤ) - a₂ := by
    have h : w₂.valuation L (u : L) = WithZero.exp ((b₂ : ℤ) - a₂) := by
      rw [← hu_eq, map_div₀, hv2n, hv2d, ← WithZero.exp_sub]; congr 1; omega
    have hm : ((w₂.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd (w₂.valuationOfNeZero u)) := rfl
    rw [← w₂.valuationOfNeZero_eq u, hm, WithZero.exp_inj] at h
    exact h
  have hNu : padicValRat 2 (Algebra.norm ℚ (u : L)) =
      ((f₁ * a₁ + f₂ * a₂ : ℕ) : ℤ) - (f₁ * b₁ + f₂ * b₂ : ℕ) := by
    have hdenL : algebraMap B L den ≠ 0 :=
      (map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr hden0
    have hmul : Algebra.norm ℚ (u : L) * Algebra.norm ℚ (algebraMap B L den) =
        Algebra.norm ℚ (algebraMap B L num) := by
      rw [← map_mul, ← hu_eq, div_mul_cancel₀ _ hdenL]
    have hvp := congrArg (padicValRat 2) hmul
    rw [padicValRat.mul (Algebra.norm_ne_zero_iff.mpr u.ne_zero)
      (norm_ne_zero_of_ne_zero hden0), hNn, hNd] at hvp
    linarith
  obtain ⟨r, hr⟩ := hu
  have hr0 : r ≠ 0 := fun h0 ↦ Algebra.norm_ne_zero_iff.mpr u.ne_zero (by rw [hr, h0, mul_zero])
  have hsq : padicValRat 2 (Algebra.norm ℚ (u : L)) = 2 * padicValRat 2 r := by
    rw [hr, padicValRat.mul hr0 hr0]; ring
  rw [hv1, hv2]
  refine ⟨-padicValRat 2 r, ?_⟩
  push_cast at hNu
  linarith

/-- **Three-prime parity at `2`**: if `w₁ = (θ₁), w₂ = (θ₂), w₃ = (θ₃)` are three distinct primes
above `2` each of norm `2` (`v₂(N θ_i) = 1`), and elements outside `w₁ ∪ w₂ ∪ w₃` have 2-adic
unit norm, then for any `u ∈ Lˣ` with `IsSquare (N u)`, `2 ∣ v_{w₁}(u) + v_{w₂}(u) + v_{w₃}(u)`. -/
theorem three_prime_parity_of_isSquare (w₁ w₂ w₃ : HeightOneSpectrum B) {θ₁ θ₂ θ₃ : B}
    (hθ₁ : w₁.asIdeal = Ideal.span {θ₁}) (hθ₂ : w₂.asIdeal = Ideal.span {θ₂})
    (hθ₃ : w₃.asIdeal = Ideal.span {θ₃})
    (h12 : θ₁ ∉ w₂.asIdeal) (h13 : θ₁ ∉ w₃.asIdeal) (h23 : θ₂ ∉ w₃.asIdeal)
    (hN₁ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₁)) = 1)
    (hN₂ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₂)) = 1)
    (hN₃ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₃)) = 1)
    (hunit : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal → a ∉ w₃.asIdeal →
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    (u : Lˣ) (hu : IsSquare (Algebra.norm ℚ (u : L))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w₁.valuationOfNeZero u) +
      Multiplicative.toAdd (w₂.valuationOfNeZero u) +
      Multiplicative.toAdd (w₃.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hθ₁0 : θ₁ ≠ 0 := fun h0 ↦ w₁.ne_bot (by rw [hθ₁, h0, Ideal.span_singleton_eq_bot])
  have hθ₂0 : θ₂ ≠ 0 := fun h0 ↦ w₂.ne_bot (by rw [hθ₂, h0, Ideal.span_singleton_eq_bot])
  have hθ₃0 : θ₃ ≠ 0 := fun h0 ↦ w₃.ne_bot (by rw [hθ₃, h0, Ideal.span_singleton_eq_bot])
  have hdecomp : ∀ x : B, x ≠ 0 → ∃ k₁ k₂ k₃ : ℕ,
      w₁.valuation L (algebraMap B L x) = WithZero.exp (-(k₁ : ℤ)) ∧
      w₂.valuation L (algebraMap B L x) = WithZero.exp (-(k₂ : ℤ)) ∧
      w₃.valuation L (algebraMap B L x) = WithZero.exp (-(k₃ : ℤ)) ∧
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L x)) = (k₁ + k₂ + k₃ : ℕ) := by
    intro x hx
    obtain ⟨k₁, y, hxy, hy1, hy0⟩ := exists_pow_factor_of_span w₁ hθ₁ hx
    obtain ⟨k₂, z, hyz, hz2, hz0⟩ := exists_pow_factor_of_span w₂ hθ₂ hy0
    obtain ⟨k₃, a, hza, ha3, ha0⟩ := exists_pow_factor_of_span w₃ hθ₃ hz0
    have hz1 : z ∉ w₁.asIdeal := fun hmem ↦ hy1 (hyz ▸ w₁.asIdeal.mul_mem_left _ hmem)
    have ha1 : a ∉ w₁.asIdeal := fun hmem ↦ hz1 (hza ▸ w₁.asIdeal.mul_mem_left _ hmem)
    have ha2 : a ∉ w₂.asIdeal := fun hmem ↦ hz2 (hza ▸ w₂.asIdeal.mul_mem_left _ hmem)
    have h1 := valuation_eq_exp_of_pow_mul (L := L) w₁ hθ₁ hxy hy1
    have h2 := valuation_eq_exp_of_pow_mul (L := L) w₂ hθ₂
      (show x = θ₂ ^ k₂ * (θ₁ ^ k₁ * z) by rw [hxy, hyz]; ring)
      (fun h ↦ (w₂.isPrime.mem_or_mem h).elim (fun hp ↦ h12 (w₂.isPrime.mem_of_pow_mem k₁ hp)) hz2)
    have h3 := valuation_eq_exp_of_pow_mul (L := L) w₃ hθ₃
      (show x = θ₃ ^ k₃ * (θ₁ ^ k₁ * (θ₂ ^ k₂ * a)) by rw [hxy, hyz, hza]; ring)
      (fun h ↦ (w₃.isPrime.mem_or_mem h).elim (fun hp ↦ h13 (w₃.isPrime.mem_of_pow_mem k₁ hp))
        (fun h' ↦ (w₃.isPrime.mem_or_mem h').elim (fun hp ↦ h23 (w₃.isPrime.mem_of_pow_mem k₂ hp)) ha3))
    have hN : padicValRat 2 (Algebra.norm ℚ (algebraMap B L x)) = (k₁ + k₂ + k₃ : ℕ) := by
      have hx' : x = θ₁ ^ k₁ * (θ₂ ^ k₂ * (θ₃ ^ k₃ * a)) := by rw [hxy, hyz, hza]
      rw [hx', map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        padicValRat.mul (pow_ne_zero k₁ (norm_ne_zero_of_ne_zero hθ₁0))
          (mul_ne_zero (pow_ne_zero k₂ (norm_ne_zero_of_ne_zero hθ₂0))
            (mul_ne_zero (pow_ne_zero k₃ (norm_ne_zero_of_ne_zero hθ₃0)) (norm_ne_zero_of_ne_zero ha0))),
        padicValRat.mul (pow_ne_zero k₂ (norm_ne_zero_of_ne_zero hθ₂0))
          (mul_ne_zero (pow_ne_zero k₃ (norm_ne_zero_of_ne_zero hθ₃0)) (norm_ne_zero_of_ne_zero ha0)),
        padicValRat.mul (pow_ne_zero k₃ (norm_ne_zero_of_ne_zero hθ₃0)) (norm_ne_zero_of_ne_zero ha0),
        padicValRat.pow (Algebra.norm ℚ (algebraMap B L θ₁)),
        padicValRat.pow (Algebra.norm ℚ (algebraMap B L θ₂)),
        padicValRat.pow (Algebra.norm ℚ (algebraMap B L θ₃)),
        hN₁, hN₂, hN₃, hunit a ha1 ha2 ha3]
      push_cast; ring
    exact ⟨k₁, k₂, k₃, h1, h2, h3, hN⟩
  obtain ⟨num, den, hden, hu_eq⟩ := IsFractionRing.div_surjective (A := B) (u : L)
  have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
  have hnum0 : num ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hu_eq, h0, map_zero, zero_div])
  obtain ⟨a₁, a₂, a₃, hv1n, hv2n, hv3n, hNn⟩ := hdecomp num hnum0
  obtain ⟨b₁, b₂, b₃, hv1d, hv2d, hv3d, hNd⟩ := hdecomp den hden0
  have mkV : ∀ (w : HeightOneSpectrum B) (a b : ℕ),
      w.valuation L (algebraMap B L num) = WithZero.exp (-(a : ℤ)) →
      w.valuation L (algebraMap B L den) = WithZero.exp (-(b : ℤ)) →
      Multiplicative.toAdd (w.valuationOfNeZero u) = (b : ℤ) - a := fun w a b hn hd ↦ by
    have h : w.valuation L (u : L) = WithZero.exp ((b : ℤ) - a) := by
      rw [← hu_eq, map_div₀, hn, hd, ← WithZero.exp_sub]; congr 1; omega
    have hm : ((w.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u)) := rfl
    rw [← w.valuationOfNeZero_eq u, hm, WithZero.exp_inj] at h
    exact h
  have hv1 := mkV w₁ a₁ b₁ hv1n hv1d
  have hv2 := mkV w₂ a₂ b₂ hv2n hv2d
  have hv3 := mkV w₃ a₃ b₃ hv3n hv3d
  have hNu : padicValRat 2 (Algebra.norm ℚ (u : L)) =
      ((a₁ + a₂ + a₃ : ℕ) : ℤ) - (b₁ + b₂ + b₃ : ℕ) := by
    have hdenL : algebraMap B L den ≠ 0 :=
      (map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr hden0
    have hmul : Algebra.norm ℚ (u : L) * Algebra.norm ℚ (algebraMap B L den) =
        Algebra.norm ℚ (algebraMap B L num) := by
      rw [← map_mul, ← hu_eq, div_mul_cancel₀ _ hdenL]
    have hvp := congrArg (padicValRat 2) hmul
    rw [padicValRat.mul (Algebra.norm_ne_zero_iff.mpr u.ne_zero)
      (norm_ne_zero_of_ne_zero hden0), hNn, hNd] at hvp
    linarith
  obtain ⟨r, hr⟩ := hu
  have hr0 : r ≠ 0 := fun h0 ↦ Algebra.norm_ne_zero_iff.mpr u.ne_zero (by rw [hr, h0, mul_zero])
  have hsq : padicValRat 2 (Algebra.norm ℚ (u : L)) = 2 * padicValRat 2 r := by
    rw [hr, padicValRat.mul hr0 hr0]; ring
  rw [hv1, hv2, hv3]
  refine ⟨-padicValRat 2 r, ?_⟩
  push_cast at hNu
  linarith

end MultiPrimeParity

/-! ## 3. Generic mod-`2^k` local obstruction engines (`ZMod 4`, `ZMod 8`, `ZMod 16`, `ZMod 32`) -/

section ModTwoPow

/-- Unified point-obstruction engine over any valuation subring reducing modulo `M` (`M = 4, 8, 16`).
`oddSqs` / `evenSqs` partition `{d² : d ∈ ZMod M}` into odd and even squares. -/
theorem no_point_of_mod_pow {L : Type*} [Field L] {M : ℕ} (O : ValuationSubring L)
    (ρ : O →+* ZMod M) (mHalf : ZMod M) (hm1 : mHalf * 1 ≠ 0)
    (oddSqs evenSqs : Finset (ZMod M))
    (hsq : ∀ d : ZMod M, d ^ 2 ∈ oddSqs ∨ (mHalf * d = 0 ∧ d ^ 2 ∈ evenSqs))
    (f1 f2 : L → L → L → L) (g1 g2 : ZMod M → ZMod M → ZMod M → ZMod M)
    (h1_hom : ∀ (a b c r : O), f1 (a : L) (b : L) (c : L) = (r : L) → g1 (ρ a) (ρ b) (ρ c) = ρ r)
    (h2_hom : ∀ (a b c r : O), f2 (a : L) (b : L) (c : L) = (r : L) → g2 (ρ a) (ρ b) (ρ c) = ρ r)
    (h1_scale : ∀ (U V W t : L), f1 (U * t) (V * t) (W * t) = t ^ 2 * f1 U V W)
    (h2_scale : ∀ (U V W t : L), f2 (U * t) (V * t) (W * t) = t ^ 2 * f2 U V W)
    (r1 r2 : O) (c1 c2 : ZMod M) (hr1 : ρ r1 = c1) (hr2 : ρ r2 = c2)
    (hodd : ∀ a b c : ZMod M, ∀ s ∈ oddSqs, g1 a b c = c1 * s → g2 a b c = c2 * s → False)
    (heven : ∀ a b c : ZMod M, ∀ s ∈ evenSqs, g1 a b c = c1 * s → g2 a b c = c2 * s →
      mHalf * a = 0 ∧ mHalf * b = 0 ∧ mHalf * c = 0)
    (U V W D : L) (hD : D ≠ 0)
    (e1 : f1 U V W = (r1 : L) * D ^ 2) (e2 : f2 U V W = (r2 : L) * D ^ 2) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have E1 : g1 (ρ a) (ρ b) (ρ c) = c1 * (ρ d) ^ 2 := by
    have h := h1_hom a b c (r1 * d ^ 2) (by
      show f1 (U * t) (V * t) (W * t) = (r1 : L) * (D * t) ^ 2
      rw [h1_scale, e1]; ring)
    simpa [map_mul, map_pow, hr1] using h
  have E2 : g2 (ρ a) (ρ b) (ρ c) = c2 * (ρ d) ^ 2 := by
    have h := h2_hom a b c (r2 * d ^ 2) (by
      show f2 (U * t) (V * t) (W * t) = (r2 : L) * (D * t) ^ 2
      rw [h2_scale, e2]; ring)
    simpa [map_mul, map_pow, hr2] using h
  rcases hsq (ρ d) with hdo | ⟨hd_even, hde⟩
  · exact hodd _ _ _ _ hdo E1 E2
  · obtain ⟨Ha, Hb, Hc⟩ := heven _ _ _ _ hde E1 E2
    rcases hone with h | h | h | h
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact hd_even)

/-- Unified `1 = u · s²` obstruction engine over any valuation subring reducing modulo `M`. -/
theorem no_one_of_mod_pow {L : Type*} [Field L] {M : ℕ} (O : ValuationSubring L)
    (ρ : O →+* ZMod M) (mHalf : ZMod M) (hm1 : mHalf * 1 ≠ 0)
    (oddSqs evenSqs : Finset (ZMod M))
    (hsq : ∀ d : ZMod M, d ^ 2 ∈ oddSqs ∨ (mHalf * d = 0 ∧ d ^ 2 ∈ evenSqs))
    (f0 f1 f2 : L → L → L → L) (g0 g1 g2 : ZMod M → ZMod M → ZMod M → ZMod M)
    (h0_hom : ∀ (a b c r : O), f0 (a : L) (b : L) (c : L) = (r : L) → g0 (ρ a) (ρ b) (ρ c) = ρ r)
    (h1_hom : ∀ (a b c r : O), f1 (a : L) (b : L) (c : L) = (r : L) → g1 (ρ a) (ρ b) (ρ c) = ρ r)
    (h2_hom : ∀ (a b c r : O), f2 (a : L) (b : L) (c : L) = (r : L) → g2 (ρ a) (ρ b) (ρ c) = ρ r)
    (h0_scale : ∀ (U V W t : L), f0 (U * t) (V * t) (W * t) = t ^ 2 * f0 U V W)
    (h1_scale : ∀ (U V W t : L), f1 (U * t) (V * t) (W * t) = t ^ 2 * f1 U V W)
    (h2_scale : ∀ (U V W t : L), f2 (U * t) (V * t) (W * t) = t ^ 2 * f2 U V W)
    (hodd : ∀ a b c : ZMod M, ∀ s ∈ oddSqs, g0 a b c = s → g1 a b c = 0 → g2 a b c = 0 → False)
    (heven : ∀ a b c : ZMod M, ∀ s ∈ evenSqs, g0 a b c = s → g1 a b c = 0 → g2 a b c = 0 →
      mHalf * a = 0 ∧ mHalf * b = 0 ∧ mHalf * c = 0)
    (U V W D : L) (hD : D ≠ 0)
    (e0 : f0 U V W = D ^ 2) (e1 : f1 U V W = 0) (e2 : f2 U V W = 0) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have E0 : g0 (ρ a) (ρ b) (ρ c) = (ρ d) ^ 2 := by
    have h := h0_hom a b c (d ^ 2) (by
      show f0 (U * t) (V * t) (W * t) = (D * t) ^ 2
      rw [h0_scale, e0]; ring)
    simpa [map_pow] using h
  have E1 : g1 (ρ a) (ρ b) (ρ c) = 0 := by
    have h := h1_hom a b c 0 (by show f1 (U * t) (V * t) (W * t) = 0; rw [h1_scale, e1, mul_zero])
    simpa [map_zero] using h
  have E2 : g2 (ρ a) (ρ b) (ρ c) = 0 := by
    have h := h2_hom a b c 0 (by show f2 (U * t) (V * t) (W * t) = 0; rw [h2_scale, e2, mul_zero])
    simpa [map_zero] using h
  rcases hsq (ρ d) with hdo | ⟨hd_even, hde⟩
  · exact hodd _ _ _ _ hdo E0 E1 E2
  · obtain ⟨Ha, Hb, Hc⟩ := heven _ _ _ _ hde E0 E1 E2
    rcases hone with h | h | h | h
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact hd_even)

/-- **Diagonal `ℚ₂`-root obstruction modulo `M`** (`M = 8, 16, 32`): kills
`u₀ · s₁² - u₁ · s₂² = d₁₂ · D²`, `u₀ · s₁² - u₂ · s₃² = d₁₃ · D²` in `O(7⁴)` steps over the
square sets `oddSqs` / `evenSqs` of `ZMod M`! -/
theorem no_diag_of_mod_pow {L : Type*} [Field L] {M : ℕ} (O : ValuationSubring L)
    (ρ : O →+* ZMod M) (mHalf : ZMod M) (hm1 : mHalf * 1 ≠ 0)
    (oddSqs evenSqs : Finset (ZMod M))
    (hsq : ∀ d : ZMod M, d ^ 2 ∈ oddSqs ∨ (mHalf * d = 0 ∧ d ^ 2 ∈ evenSqs))
    (u₀ u₁ u₂ d₁₂ d₁₃ : O) (c₀ c₁ c₂ e₁₂ e₁₃ : ZMod M)
    (hu₀ : ρ u₀ = c₀) (hu₁ : ρ u₁ = c₁) (hu₂ : ρ u₂ = c₂)
    (hd₁₂ : ρ d₁₂ = e₁₂) (hd₁₃ : ρ d₁₃ = e₁₃)
    (hodd : ∀ sa ∈ oddSqs ∪ evenSqs, ∀ sb ∈ oddSqs ∪ evenSqs, ∀ sc ∈ oddSqs ∪ evenSqs,
      ∀ sd ∈ oddSqs, c₀ * sa - c₁ * sb = e₁₂ * sd → c₀ * sa - c₂ * sc = e₁₃ * sd → False)
    (heven : ∀ sa ∈ oddSqs ∪ evenSqs, ∀ sb ∈ oddSqs ∪ evenSqs, ∀ sc ∈ oddSqs ∪ evenSqs,
      ∀ sd ∈ evenSqs, c₀ * sa - c₁ * sb = e₁₂ * sd → c₀ * sa - c₂ * sc = e₁₃ * sd →
        sa ∈ evenSqs ∧ sb ∈ evenSqs ∧ sc ∈ evenSqs)
    (hdisj : Disjoint oddSqs evenSqs)
    (s₁ s₂ s₃ D : L) (hD : D ≠ 0)
    (heq1 : (u₀ : L) * s₁ ^ 2 - (u₁ : L) * s₂ ^ 2 = (d₁₂ : L) * D ^ 2)
    (heq2 : (u₀ : L) * s₁ ^ 2 - (u₂ : L) * s₃ ^ 2 = (d₁₃ : L) * D ^ 2) : False := by
  obtain ⟨t, h1, h2, h3, hd, hone⟩ := TauTrack.S52.exists_scaling O s₁ s₂ s₃ D hD
  let a : O := ⟨s₁ * t, h1⟩
  let b : O := ⟨s₂ * t, h2⟩
  let c : O := ⟨s₃ * t, h3⟩
  let d : O := ⟨D * t, hd⟩
  have E1 : c₀ * (ρ a) ^ 2 - c₁ * (ρ b) ^ 2 = e₁₂ * (ρ d) ^ 2 := by
    have h : u₀ * a ^ 2 - u₁ * b ^ 2 = d₁₂ * d ^ 2 := by
      apply Subtype.ext; push_cast
      change (u₀ : L) * (s₁ * t) ^ 2 - (u₁ : L) * (s₂ * t) ^ 2 = (d₁₂ : L) * (D * t) ^ 2
      linear_combination t ^ 2 * heq1
    have hρ := congrArg ρ h
    simpa [map_sub, map_mul, map_pow, hu₀, hu₁, hd₁₂] using hρ
  have E2 : c₀ * (ρ a) ^ 2 - c₂ * (ρ c) ^ 2 = e₁₃ * (ρ d) ^ 2 := by
    have h : u₀ * a ^ 2 - u₂ * c ^ 2 = d₁₃ * d ^ 2 := by
      apply Subtype.ext; push_cast
      change (u₀ : L) * (s₁ * t) ^ 2 - (u₂ : L) * (s₃ * t) ^ 2 = (d₁₃ : L) * (D * t) ^ 2
      linear_combination t ^ 2 * heq2
    have hρ := congrArg ρ h
    simpa [map_sub, map_mul, map_pow, hu₀, hu₂, hd₁₃] using hρ
  have hmem : ∀ z : ZMod M, z ^ 2 ∈ oddSqs ∪ evenSqs := fun z ↦
    (hsq z).elim (fun h ↦ Finset.mem_union_left _ h) (fun h ↦ Finset.mem_union_right _ h.2)
  rcases hsq (ρ d) with hdo | ⟨hd_even, hde⟩
  · exact hodd _ (hmem _) _ (hmem _) _ (hmem _) _ hdo E1 E2
  · obtain ⟨ha_ev, hb_ev, hc_ev⟩ := heven _ (hmem _) _ (hmem _) _ (hmem _) _ hde E1 E2
    have even_of_sq : ∀ z : ZMod M, z ^ 2 ∈ evenSqs → mHalf * z = 0 := fun z hz ↦
      (hsq z).elim (fun ho ↦ absurd hz (Finset.disjoint_left.mp hdisj ho)) (fun h ↦ h.1)
    rcases hone with h | h | h | h
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact even_of_sq _ ha_ev)
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact even_of_sq _ hb_ev)
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact even_of_sq _ hc_ev)
    · exact hm1 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact hd_even)

/-- Standard square-class partitions for `ZMod 4`, `ZMod 8`, `ZMod 16`, `ZMod 32`. -/
theorem sq_cases_zmod4 : ∀ d : ZMod 4, d ^ 2 ∈ ({1} : Finset (ZMod 4)) ∨
    ((2 : ZMod 4) * d = 0 ∧ d ^ 2 ∈ ({0} : Finset (ZMod 4))) := by decide

theorem sq_cases_zmod8 : ∀ d : ZMod 8, d ^ 2 ∈ ({1} : Finset (ZMod 8)) ∨
    ((4 : ZMod 8) * d = 0 ∧ d ^ 2 ∈ ({0, 4} : Finset (ZMod 8))) := by decide

theorem sq_cases_zmod16 : ∀ d : ZMod 16, d ^ 2 ∈ ({1, 9} : Finset (ZMod 16)) ∨
    ((8 : ZMod 16) * d = 0 ∧ d ^ 2 ∈ ({0, 4} : Finset (ZMod 16))) := by decide

theorem sq_cases_zmod32 : ∀ d : ZMod 32, d ^ 2 ∈ ({1, 9, 17, 25} : Finset (ZMod 32)) ∨
    ((16 : ZMod 32) * d = 0 ∧ d ^ 2 ∈ ({0, 4, 16} : Finset (ZMod 32))) := by decide

end ModTwoPow

/-! ## 4. Hensel root lifting in `ℤ_[2]` with exact residue mod `2^k` -/

private theorem taylor_deg2 (F : ℤ[X]) (a : ℤ) :
    ∃ G : ℤ[X], F = C (F.eval a) + C (F.derivative.eval a) * (X - C a) + (X - C a) ^ 2 * G := by
  induction F using Polynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    simp
  | add p q ihp ihq =>
    obtain ⟨Gp, hp⟩ := ihp
    obtain ⟨Gq, hq⟩ := ihq
    refine ⟨Gp + Gq, ?_⟩
    simp only [eval_add, map_add]
    linear_combination hp + hq
  | monomial n c ih =>
    obtain ⟨Gp, hp⟩ := ih
    let p : ℤ[X] := C c * X ^ n
    have hmul : C c * X ^ (n + 1) = p * X := by
      dsimp [p]; rw [pow_succ]; ring
    rw [hmul]
    refine ⟨C (p.derivative.eval a) + Gp * X, ?_⟩
    have hp' : p = C (p.eval a) + C (p.derivative.eval a) * (X - C a) + (X - C a) ^ 2 * Gp := hp
    have hd : (p * X).derivative.eval a = p.eval a + p.derivative.eval a * a := by
      rw [derivative_mul, derivative_X, mul_one, eval_add, eval_mul, eval_X, add_comm]
    have he : (p * X).eval a = p.eval a * a := by
      rw [eval_mul, eval_X]
    rw [he, hd, map_mul, map_add, map_mul]
    linear_combination X * hp'

/-- **Hensel root in `ℤ_[2]` with certified `mod 2^(e - v)` residue**: if `F ∈ ℤ[X]` satisfies
`2 * v < e`, `2 ^ e ∣ F.eval a`, and `¬ 2 ^ (v + 1) ∣ F.derivative.eval a`, then there exists
a root `z : ℤ_[2]` of `F` with `PadicInt.toZModPow (e - v) z = (a : ZMod (2 ^ (e - v)))`. -/
theorem exists_padicInt_root_mod2 (F : ℤ[X]) (a : ℤ) {e v : ℕ}
    (hev : 2 * v < e)
    (hFa : (2 : ℤ) ^ e ∣ F.eval a)
    (hF'a : ¬ (2 : ℤ) ^ (v + 1) ∣ F.derivative.eval a) :
    ∃ z : ℤ_[2], aeval z F = 0 ∧
      PadicInt.toZModPow (e - v) z = (a : ZMod (2 ^ (e - v))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have haeval_int : ∀ (P : ℤ[X]), P.aeval (a : ℤ_[2]) = ((P.eval a : ℤ) : ℤ_[2]) := fun P ↦ by
    simp [aeval_def]
  have h1 : ‖F.aeval (a : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(e : ℤ)) := by
    rw [haeval_int F]
    obtain ⟨c, hc⟩ := hFa
    rw [hc, Int.cast_mul, Int.cast_pow, norm_mul, norm_pow,
      show ((2 : ℤ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
    have hc1 : ‖(c : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
    have hpow : (((2 : ℕ) : ℝ)⁻¹) ^ e = (2 : ℝ) ^ (-(e : ℤ)) := by
      push_cast; rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hpow]
    nlinarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(e : ℤ))]
  have h2 : (2 : ℝ) ^ (-(v : ℤ)) ≤ ‖F.derivative.aeval (a : ℤ_[2])‖ := by
    rw [haeval_int F.derivative]
    by_contra hlt
    push Not at hlt
    have hle : ‖((F.derivative.eval a : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-((v + 1 : ℕ) : ℤ)) := by
      have h' := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one
        ((F.derivative.eval a : ℤ) : ℤ_[2]) (-(v : ℤ))).mp (by simpa using hlt)
      simpa [show (-(v : ℤ) - 1) = -((v + 1 : ℕ) : ℤ) by omega] using h'
    have hmem : ((F.derivative.eval a : ℤ) : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (v + 1)} :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ (v + 1)).mp (by simpa using hle)
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_intCast] at hmem
    have hdvd : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ F.derivative.eval a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (F.derivative.eval a) (2 ^ (v + 1))).mp hmem
    exact hF'a (by simpa using hdvd)
  have hnorm : ‖F.aeval (a : ℤ_[2])‖ < ‖F.derivative.aeval (a : ℤ_[2])‖ ^ 2 := by
    have hlt : (2 : ℝ) ^ (-(e : ℤ)) < ((2 : ℝ) ^ (-(v : ℤ))) ^ 2 := by
      rw [← zpow_natCast ((2 : ℝ) ^ (-(v : ℤ))) 2, ← zpow_mul]
      exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have hsq : ((2 : ℝ) ^ (-(v : ℤ))) ^ 2 ≤ ‖F.derivative.aeval (a : ℤ_[2])‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    linarith
  obtain ⟨z, hz0, hzd, -, -⟩ := hensels_lemma (p := 2) (F := F) (a := (a : ℤ_[2])) hnorm
  have hsub : ‖z - (a : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-((e - v : ℕ) : ℤ)) := by
    obtain ⟨G, hG⟩ := taylor_deg2 F a
    have heval := congrArg (aeval z) hG
    rw [hz0] at heval
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, eq_intCast, map_intCast] at heval
    have hprod : (z - (a : ℤ_[2])) * (((F.derivative.eval a : ℤ) : ℤ_[2]) +
        (z - (a : ℤ_[2])) * aeval z G) = -((F.eval a : ℤ) : ℤ_[2]) := by
      linear_combination -heval
    have hG1 : ‖aeval z G‖ ≤ 1 := PadicInt.norm_le_one _
    have hterm_lt : ‖(z - (a : ℤ_[2])) * aeval z G‖ < ‖((F.derivative.eval a : ℤ) : ℤ_[2])‖ := by
      rw [norm_mul, ← haeval_int F.derivative]
      calc ‖z - (a : ℤ_[2])‖ * ‖aeval z G‖
          ≤ ‖z - (a : ℤ_[2])‖ * 1 := mul_le_mul_of_nonneg_left hG1 (norm_nonneg _)
        _ = ‖z - (a : ℤ_[2])‖ := mul_one _
        _ < ‖F.derivative.aeval (a : ℤ_[2])‖ := hzd
    have hsum_eq : ‖((F.derivative.eval a : ℤ) : ℤ_[2]) + (z - (a : ℤ_[2])) * aeval z G‖ =
        ‖((F.derivative.eval a : ℤ) : ℤ_[2])‖ :=
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hterm_lt.ne' |>.trans (max_eq_left hterm_lt.le)
    have hnorm_prod := congrArg norm hprod
    rw [norm_mul, norm_neg, hsum_eq, ← haeval_int F.derivative, ← haeval_int F] at hnorm_prod
    have hv_pos : (0 : ℝ) < (2 : ℝ) ^ (-(v : ℤ)) := by positivity
    have hmul_le : ‖z - (a : ℤ_[2])‖ * (2 : ℝ) ^ (-(v : ℤ)) ≤ (2 : ℝ) ^ (-(e : ℤ)) := by
      calc ‖z - (a : ℤ_[2])‖ * (2 : ℝ) ^ (-(v : ℤ))
          ≤ ‖z - (a : ℤ_[2])‖ * ‖F.derivative.aeval (a : ℤ_[2])‖ :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖F.aeval (a : ℤ_[2])‖ := hnorm_prod
        _ ≤ (2 : ℝ) ^ (-(e : ℤ)) := h1
    have hpow_eq : (2 : ℝ) ^ (-(e : ℤ)) = (2 : ℝ) ^ (-((e - v : ℕ) : ℤ)) * (2 : ℝ) ^ (-(v : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [hpow_eq] at hmul_le
    exact le_of_mul_le_mul_right hmul_le hv_pos
  refine ⟨z, hz0, ?_⟩
  rw [← sub_eq_zero, ← map_intCast (PadicInt.toZModPow (e - v)) a, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact hsub

end TauTrack.PrimeLevel
