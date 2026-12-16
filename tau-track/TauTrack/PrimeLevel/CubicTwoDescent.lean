/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S51.ParityAtTwo
import TauTrack.S51.ShaTwo
import TauTrack.S52.ParityObstruction
import TauCeti.NumberTheory.NumberField.Index.Basic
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

/-! ## 5. Ideal-norm, index, unique-ramified-prime, and `ℚ₂`-square helpers -/

theorem eq_of_le_of_absNorm_eq {F : Type*} [Field F] [NumberField F] {I J : Ideal (𝓞 F)}
    (hle : I ≤ J) (hI : I ≠ ⊥) (hN : I.absNorm = J.absNorm) : I = J := by
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hle
  have hmul : I.absNorm = J.absNorm * K.absNorm := by rw [hK, map_mul]
  have hI0 : I.absNorm ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hJ0 : J.absNorm ≠ 0 := fun h0 ↦ hI0 (by rw [hmul, h0, zero_mul])
  have hK1 : K.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hJ0) (by
    rw [mul_one, ← hmul, hN])
  rw [hK, Ideal.absNorm_eq_one_iff.mp hK1, Ideal.mul_top]

theorem isMaximal_of_absNorm_prime {F : Type*} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    {p : ℕ} (hp : p.Prime) (hI : I.absNorm = p) : I.IsMaximal := by
  have hIbot : I ≠ ⊥ := fun h0 ↦ hp.ne_zero (by rw [← hI, h0, Ideal.absNorm_bot])
  have hItop : I ≠ ⊤ := fun h1 ↦ hp.ne_one (by rw [← hI, h1, Ideal.absNorm_top])
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ hItop (Submodule.eq_top_iff'.mpr fun x ↦ by
      simpa using I.mul_mem_left x h1), fun J x hIJ hxI hxJ ↦ ?_⟩
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hIJ
  have hmul : p = J.absNorm * K.absNorm := by rw [← hI, hK, map_mul]
  rcases hp.eq_one_or_self_of_dvd J.absNorm ⟨K.absNorm, hmul⟩ with hJ1 | hJp
  · have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJ1
    rw [hJtop]; trivial
  · exfalso
    have heq : I = J := eq_of_le_of_absNorm_eq hIJ hIbot (by rw [hI, hJp])
    exact hxI (heq ▸ hxJ)

theorem exists_zmod_sub_mem_of_absNorm_prime {F : Type*} [Field F] [NumberField F]
    {I : Ideal (𝓞 F)} (θ : 𝓞 F) {p : ℕ} (hp : p.Prime) (hI : I.absNorm = p) :
    ∃ (e : (𝓞 F ⧸ I) ≃+* ZMod p) (z : ZMod p),
      e (Ideal.Quotient.mk I θ) = z ∧ ((z.val : ℤ) : 𝓞 F) - θ ∈ I := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (𝓞 F ⧸ I) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hI]
  have : Finite (𝓞 F ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  have hp0 : (p : 𝓞 F ⧸ I) = 0 := by
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (1 : 𝓞 F ⧸ I)
    have hns : (Nat.card (𝓞 F ⧸ I)) • (1 : 𝓞 F ⧸ I) = 0 := by
      rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]
    rw [hcard, nsmul_eq_mul, mul_one] at hns
    exact hns
  have hnt : Nontrivial (𝓞 F ⧸ I) := by
    have h1 : 1 < Nat.card (𝓞 F ⧸ I) := by rw [hcard]; exact hp.one_lt
    exact Finite.one_lt_card_iff_nontrivial.mp h1
  have hchar : CharP (𝓞 F ⧸ I) p := by
    refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun hd ↦ by obtain ⟨k, rfl⟩ := hd; simp [hp0]⟩⟩
    by_contra hndvd
    have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hbez := Nat.gcd_eq_gcd_ab n p
    rw [hcop.gcd_eq_one] at hbez
    have h1 : (1 : 𝓞 F ⧸ I) = 0 := by
      have hcast := congrArg (Int.cast (R := 𝓞 F ⧸ I)) hbez
      push_cast at hcast
      rw [hn, hp0, zero_mul, zero_mul, add_zero] at hcast
      exact hcast
    exact one_ne_zero h1
  let f : ZMod p →+* 𝓞 F ⧸ I := ZMod.castHom (dvd_refl p) (𝓞 F ⧸ I)
  have hbij : Function.Bijective f := by
    have hinj : Function.Injective f := RingHom.injective f
    let : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite (𝓞 F ⧸ I)
    have hcard_eq : Fintype.card (ZMod p) = Fintype.card (𝓞 F ⧸ I) := by
      rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
  let e : (𝓞 F ⧸ I) ≃+* ZMod p := (RingEquiv.ofBijective f hbij).symm
  refine ⟨e, e (Ideal.Quotient.mk I θ), rfl, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_intCast, Int.cast_natCast, sub_eq_zero]
  apply e.injective
  have hval : e ((e (Ideal.Quotient.mk I θ)).val : 𝓞 F ⧸ I) = e (Ideal.Quotient.mk I θ) := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  exact hval

theorem absNorm_ne_sq_of_no_prime_absNorm {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) (hdeg : Module.finrank ℚ F = 3)
    (hno : ∀ Q : Ideal (𝓞 F), Q.IsPrime → Q.absNorm = p → False)
    {P : Ideal (𝓞 F)} (hP : P.IsPrime) (hPN : P.absNorm = p ^ 2) : False := by
  have hp2 : ((p ^ 2 : ℕ) : 𝓞 F) ∈ P := by
    rw [← hPN]
    exact Ideal.absNorm_mem P
  have hp_mem : (p : 𝓞 F) ∈ P := hP.mem_of_pow_mem 2 (by simpa using hp2)
  have hle : Ideal.span {(p : 𝓞 F)} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hp_mem
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hle
  have hspanN : (Ideal.span {(p : 𝓞 F)}).absNorm = p ^ 3 := by
    rw [Ideal.absNorm_span_singleton, show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) p by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hdeg]
    simp [Int.natAbs_pow]
  have hmul : p ^ 3 = p ^ 2 * Q.absNorm := by rw [← hspanN, hQ, map_mul, hPN]
  have hQN : Q.absNorm = p := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by
    rw [← hmul]; ring)
  exact hno Q (isMaximal_of_absNorm_prime hp hQN).isPrime hQN

theorem two_dvd_index_of_two_mul_eq_quad {K : Type*} [Field K] [NumberField K] {θ ω : 𝓞 K}
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hdeg : Module.finrank ℚ K = 3)
    {a b : ℤ} (h2ω : (2 : 𝓞 K) * ω = (a : 𝓞 K) + (b : 𝓞 K) * θ + θ ^ 2) :
    2 ∣ TauCeti.NumberField.IntegralPrimitiveElement.index (⟨θ, hgen⟩ : TauCeti.NumberField.IntegralPrimitiveElement K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let t : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨θ, hgen⟩
  have h2mem : ((2 : ℕ) : 𝓞 K) * ω ∈ t.adjoin := by
    rw [Nat.cast_ofNat, h2ω]
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.intCast_mem _ a)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ b) (Algebra.subset_adjoin rfl)))
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) 2)
  have hnot : ω ∉ t.adjoin := by
    intro hmem
    have hdeg_min : (minpoly ℤ θ).natDegree = 3 := by
      have h := t.natDegree_minpoly
      rw [hdeg] at h; exact h
    let pb := Algebra.adjoin.powerBasis' θ.isIntegral
    have hdim : pb.dim = 3 := by
      rw [Algebra.adjoin.powerBasis'_dim, hdeg_min]
    have hG_mem : ω ∈ Algebra.adjoin ℤ {θ} := hmem
    let v : Algebra.adjoin ℤ {θ} := ⟨ω, hG_mem⟩
    have hrep := pb.basis.sum_repr v
    have h0 : (pb.basis ⟨0, by omega⟩ : 𝓞 K) = 1 := by
      rw [pb.basis_eq_pow]; simp
    have h1 : (pb.basis ⟨1, by omega⟩ : 𝓞 K) = θ := by
      rw [pb.basis_eq_pow]; simp [pb]
    have h2 : (pb.basis ⟨2, by omega⟩ : 𝓞 K) = θ ^ 2 := by
      rw [pb.basis_eq_pow]; simp [pb]
    let c0 : ℤ := pb.basis.repr v ⟨0, by omega⟩
    let c1 : ℤ := pb.basis.repr v ⟨1, by omega⟩
    let c2 : ℤ := pb.basis.repr v ⟨2, by omega⟩
    have hω_eq : ω = (c0 : 𝓞 K) + (c1 : 𝓞 K) * θ + (c2 : 𝓞 K) * θ ^ 2 := by
      have hsum : ∑ i : Fin pb.dim, pb.basis.repr v i • pb.basis i =
          c0 • pb.basis ⟨0, by omega⟩ + c1 • pb.basis ⟨1, by omega⟩ + c2 • pb.basis ⟨2, by omega⟩ := by
        have hfin : (Finset.univ : Finset (Fin pb.dim)) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
          ext ⟨i, hi⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.mk.injEq]
          omega
        rw [hfin, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        abel
      have hval := congrArg (fun x : Algebra.adjoin ℤ {θ} ↦ (x : 𝓞 K)) (hsum.symm.trans hrep)
      simp only [Subalgebra.coe_add, zsmul_eq_mul, Subalgebra.coe_mul, h0, h1, h2, mul_one] at hval
      push_cast at hval
      exact hval.symm
    have hrel : ((2 * c0 - a : ℤ) : 𝓞 K) + ((2 * c1 - b : ℤ) : 𝓞 K) * θ +
        ((2 * c2 - 1 : ℤ) : 𝓞 K) * θ ^ 2 = 0 := by
      have hsub : (2 : 𝓞 K) * ω - (2 : 𝓞 K) * ω = 0 := sub_self _
      nth_rw 1 [hω_eq] at hsub
      rw [h2ω] at hsub
      push_cast
      linear_combination hsub
    let P : ℤ[X] := C (2 * c0 - a) + C (2 * c1 - b) * X + C (2 * c2 - 1) * X ^ 2
    have hP0 : aeval θ P = 0 := by
      simpa only [P, map_add, map_mul, map_pow, aeval_X, map_intCast, eq_intCast] using hrel
    have hP_ne : P ≠ 0 := by
      intro h0'
      have hc := congrArg (fun q : ℤ[X] ↦ q.coeff 2) h0'
      simp only [P, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow, coeff_zero] at hc
      norm_num at hc
      omega
    have hP_deg : P.natDegree < (minpoly ℤ θ).natDegree := by
      rw [hdeg_min]
      have hd : P.natDegree ≤ 2 := by
        dsimp only [P]
        compute_degree!
      omega
    have hdvd : minpoly ℤ θ ∣ P := minpoly.isIntegrallyClosed_dvd θ.isIntegral hP0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP_ne
    omega
  exact t.dvd_index_of_natCast_mul_mem_adjoin hnot h2mem

theorem unique_prime_above_two_pow_three_eq_span_two {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) {β γ : 𝓞 K}
    (hβ : β ^ 3 = 2 * γ) (hγ : Odd (Algebra.norm ℤ γ)) :
    (∀ P : Ideal (𝓞 K), P.IsPrime → (2 : 𝓞 K) ∈ P →
      P ^ 3 = Ideal.span {(2 : 𝓞 K)} ∧ P.absNorm = 2) ∧
    (∀ P Q : Ideal (𝓞 K), P.IsPrime → Q.IsPrime →
      (2 : 𝓞 K) ∈ P → (2 : 𝓞 K) ∈ Q → P = Q) := by
  have h2N : (Ideal.span {(2 : 𝓞 K)}).absNorm = 8 := by
    rw [Ideal.absNorm_span_singleton, show (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hdeg]
    norm_num
  have h2ne : (Ideal.span {(2 : 𝓞 K)} : Ideal (𝓞 K)) ≠ ⊥ := by
    intro h0; rw [h0, Ideal.absNorm_bot] at h2N; norm_num at h2N
  have hpart1 : ∀ P : Ideal (𝓞 K), P.IsPrime → (2 : 𝓞 K) ∈ P →
      P ^ 3 = Ideal.span {(2 : 𝓞 K)} ∧ P.absNorm = 2 := by
    intro P hP h2P
    have hPne : P ≠ ⊥ := fun h0 ↦ by
      rw [h0, Ideal.mem_bot] at h2P
      have h0' : (Ideal.span {(2 : 𝓞 K)} : Ideal (𝓞 K)) = ⊥ := by
        rw [h2P, Ideal.span_singleton_eq_bot]
      exact h2ne h0'
    have h2le : Ideal.span {(2 : 𝓞 K)} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr h2P
    have hPN_dvd8 : P.absNorm ∣ 8 := by
      rw [← h2N]; exact Ideal.absNorm_dvd_absNorm_of_le h2le
    have hPN_gt1 : 1 < P.absNorm := by
      have hne1 : P.absNorm ≠ 1 := fun h1 ↦ hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
      have hne0 : P.absNorm ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      omega
    have h2dvd_PN : 2 ∣ P.absNorm := by
      have : P.absNorm = 2 ∨ P.absNorm = 4 ∨ P.absNorm = 8 := by
        have hle8 : P.absNorm ≤ 8 := Nat.le_of_dvd (by norm_num) hPN_dvd8
        interval_cases h : P.absNorm <;> simp_all
      rcases this with h | h | h <;> omega
    have hγ_not : γ ∉ P := by
      intro hγP
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hγP)
      rw [Ideal.absNorm_span_singleton] at hdvd
      have h2γ : 2 ∣ (Algebra.norm ℤ γ).natAbs := dvd_trans h2dvd_PN hdvd
      have hodd : Odd (Algebra.norm ℤ γ).natAbs := Int.natAbs_odd.mpr hγ
      obtain ⟨k, hk⟩ := hodd
      omega
    have hβP : β ∈ P := hP.mem_of_pow_mem 3 (hβ ▸ Ideal.mul_mem_right γ P h2P)
    let w : HeightOneSpectrum (𝓞 K) := ⟨P, hP, hPne⟩
    have hγv : w.intValuation γ = 1 := w.intValuation_eq_one_iff.mpr hγ_not
    have hβv : w.intValuation β ≤ WithZero.exp (-1 : ℤ) :=
      (w.intValuation_le_pow_iff_mem β 1).mpr (by simpa [w] using hβP)
    have h2v : w.intValuation (2 : 𝓞 K) ≤ WithZero.exp (-3 : ℤ) := by
      have hmul : w.intValuation (2 : 𝓞 K) = w.intValuation β ^ 3 := by
        have h := congrArg w.intValuation hβ
        rw [map_pow, map_mul, hγv, mul_one] at h
        exact h.symm
      rw [hmul]
      calc w.intValuation β ^ 3 ≤ (WithZero.exp (-1 : ℤ)) ^ 3 := pow_le_pow_left' hβv 3
        _ = WithZero.exp (-3 : ℤ) := by rw [← WithZero.exp_nsmul]; rfl
    have h2mem3 : (2 : 𝓞 K) ∈ P ^ 3 := (w.intValuation_le_pow_iff_mem (2 : 𝓞 K) 3).mp h2v
    have hle3 : Ideal.span {(2 : 𝓞 K)} ≤ P ^ 3 := (Ideal.span_singleton_le_iff_mem _).mpr h2mem3
    have hPN3_dvd : P.absNorm ^ 3 ∣ 8 := by
      rw [← h2N, ← map_pow]
      exact Ideal.absNorm_dvd_absNorm_of_le hle3
    have hPN2 : P.absNorm = 2 := by
      have hle8 : P.absNorm ^ 3 ≤ 8 := Nat.le_of_dvd (by norm_num) hPN3_dvd
      have hlt3 : P.absNorm < 3 := by
        by_contra hge
        have h3 : 3 ≤ P.absNorm := Nat.le_of_not_lt hge
        have h27 : 3 ^ 3 ≤ P.absNorm ^ 3 := Nat.pow_le_pow_left h3 3
        omega
      omega
    have heq : Ideal.span {(2 : 𝓞 K)} = P ^ 3 :=
      eq_of_le_of_absNorm_eq hle3 h2ne (by rw [h2N, map_pow, hPN2]; norm_num)
    exact ⟨heq.symm, hPN2⟩
  refine ⟨hpart1, fun P Q hP hQ h2P h2Q ↦ ?_⟩
  have hP3 := (hpart1 P hP h2P).1
  have hle : P ^ 3 ≤ Q := by rw [hP3]; exact (Ideal.span_singleton_le_iff_mem Q).mpr h2Q
  have hPQ : P ≤ Q := hQ.le_of_pow_le hle
  have hPne : P ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mem_bot] at h2P
    exact h2ne (by rw [h2P, Ideal.span_singleton_eq_bot])
  exact (hP.isMaximal hPne).eq_of_le hQ.ne_top hPQ

theorem two_dvd_valuation_of_unique_prime_above_two
    {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
    [IsFractionRing B L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (w : HeightOneSpectrum B)
    (hpow : w.asIdeal ^ 3 = Ideal.span {(2 : B)})
    (hN2 : padicValRat 2 (Algebra.norm ℚ (algebraMap B L 2)) = 3)
    (hunit : ∀ a : B, a ∉ w.asIdeal → padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    (u : Lˣ) (hu : IsSquare (Algebra.norm ℚ (u : L))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow3_ne : w.asIdeal ^ 3 ≠ ⊥ := by
    intro hb
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    exact pow_ne_zero 3 hx0 (Ideal.mem_bot.mp (hb ▸ Ideal.pow_mem_pow hx 3))
  have h2ne0 : (2 : B) ≠ 0 := by
    intro h0
    exact hpow3_ne (by rw [hpow, h0, Ideal.span_singleton_eq_bot])
  have h2val : w.intValuation (2 : B) = WithZero.exp (-3 : ℤ) := by
    have hle : w.intValuation (2 : B) ≤ WithZero.exp (-3 : ℤ) :=
      (w.intValuation_le_pow_iff_mem 2 3).mpr (hpow ▸ Ideal.mem_span_singleton_self 2)
    have hnot : ¬ (2 : B) ∈ w.asIdeal ^ 4 := by
      intro hmem
      have hle4 : Ideal.span {(2 : B)} ≤ w.asIdeal ^ 4 := (Ideal.span_singleton_le_iff_mem _).mpr hmem
      rw [← hpow] at hle4
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle4
      have hmul : w.asIdeal ^ 3 * ⊤ = w.asIdeal ^ 3 * (w.asIdeal * J) := by
        rw [Ideal.mul_top, ← mul_assoc, ← pow_succ, hJ]
      have htop : ⊤ = w.asIdeal * J := mul_left_cancel₀ hpow3_ne hmul
      exact w.isPrime.ne_top (top_le_iff.mp (htop.le.trans Ideal.mul_le_left))
    have hgt : WithZero.exp (-4 : ℤ) < w.intValuation (2 : B) := by
      by_contra hle4
      exact hnot ((w.intValuation_le_pow_iff_mem 2 4).mp (not_lt.mp hle4))
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (w.intValuation_ne_zero 2 h2ne0)
    rw [← hm] at hle hgt ⊢
    have h1 : Multiplicative.toAdd m ≤ -3 := WithZero.coe_le_coe.mp hle
    have h2 : -4 < Multiplicative.toAdd m := WithZero.coe_lt_coe.mp hgt
    have hm3 : Multiplicative.toAdd m = -3 := by omega
    rw [← hm3]; rfl
  have hdecomp : ∀ x : B, x ≠ 0 → ∃ k : ℕ,
      w.valuation L (algebraMap B L x) = WithZero.exp (-(k : ℤ)) ∧
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L x)) = (k : ℤ) := by
    intro x hx
    have hv0 : w.intValuation x ≠ 0 := w.intValuation_ne_zero x hx
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w.intValuation x = WithZero.exp (-(k : ℤ)) := by
      have hle : w.intValuation x ≤ 1 := w.intValuation_le_one x
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hv0
      have hmle' : m ≤ 1 := WithZero.coe_le_coe.mp (by simpa [← hm] using hle)
      have hmle : Multiplicative.toAdd m ≤ 0 := hmle'
      refine ⟨(-Multiplicative.toAdd m).toNat, ?_⟩
      rw [← hm]
      have h1 : -((-Multiplicative.toAdd m).toNat : ℤ) = Multiplicative.toAdd m := by omega
      rw [h1]; rfl
    have hx3_val : w.intValuation (x ^ 3) = WithZero.exp (-((3 * k : ℕ) : ℤ)) := by
      rw [map_pow, hk, ← WithZero.exp_nsmul]; congr 1; simp [mul_comm]
    have hx3_mem : x ^ 3 ∈ Ideal.span {(2 : B) ^ k} := by
      rw [← Ideal.span_singleton_pow, ← hpow, ← pow_mul]
      exact (w.intValuation_le_pow_iff_mem (x ^ 3) (3 * k)).mp (by rw [hx3_val])
    obtain ⟨a, ha_eq⟩ := Ideal.mem_span_singleton.mp hx3_mem
    have ha0 : a ≠ 0 := fun h0 ↦ pow_ne_zero 3 hx (by rw [ha_eq, h0, mul_zero])
    have ha_val : w.intValuation a = 1 := by
      have hm : w.intValuation (x ^ 3) = w.intValuation ((2 : B) ^ k) * w.intValuation a := by
        rw [ha_eq, map_mul]
      rw [hx3_val, map_pow, h2val, ← WithZero.exp_nsmul] at hm
      have hexp : (k • (-3 : ℤ)) = -((3 * k : ℕ) : ℤ) := by simp; ring
      rw [hexp] at hm
      exact mul_left_cancel₀ (WithZero.exp_ne_zero (a := -((3 * k : ℕ) : ℤ))) (by simpa using hm.symm)
    have ha_not : a ∉ w.asIdeal := w.intValuation_eq_one_iff.mp ha_val
    have hNx : padicValRat 2 (Algebra.norm ℚ (algebraMap B L x)) = (k : ℤ) := by
      have hmul := congrArg (fun y : B ↦ padicValRat 2 (Algebra.norm ℚ (algebraMap B L y))) ha_eq
      rw [map_pow, map_pow, map_mul, map_mul, map_pow, map_pow,
        padicValRat.pow (Algebra.norm ℚ (algebraMap B L x)),
        padicValRat.mul (pow_ne_zero k (norm_ne_zero_of_ne_zero h2ne0)) (norm_ne_zero_of_ne_zero ha0),
        padicValRat.pow (Algebra.norm ℚ (algebraMap B L 2)),
        hN2, hunit a ha_not, add_zero] at hmul
      omega
    exact ⟨k, by rw [w.valuation_of_algebraMap, hk], hNx⟩
  obtain ⟨num, den, hden, hu_eq⟩ := IsFractionRing.div_surjective (A := B) (u : L)
  have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
  have hnum0 : num ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hu_eq, h0, map_zero, zero_div])
  obtain ⟨kn, hvn, hNn⟩ := hdecomp num hnum0
  obtain ⟨kd, hvd, hNd⟩ := hdecomp den hden0
  have hv : Multiplicative.toAdd (w.valuationOfNeZero u) = (kd : ℤ) - kn := by
    have h : w.valuation L (u : L) = WithZero.exp ((kd : ℤ) - kn) := by
      rw [← hu_eq, map_div₀, hvn, hvd, ← WithZero.exp_sub]; congr 1; omega
    have hm : ((w.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u)) := rfl
    rw [← w.valuationOfNeZero_eq u, hm, WithZero.exp_inj] at h
    exact h
  have hNu : padicValRat 2 (Algebra.norm ℚ (u : L)) = (kn : ℤ) - kd := by
    have hdenL : algebraMap B L den ≠ 0 :=
      (map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr hden0
    have hmul : Algebra.norm ℚ (u : L) * Algebra.norm ℚ (algebraMap B L den) =
        Algebra.norm ℚ (algebraMap B L num) := by
      rw [← map_mul, ← hu_eq, div_mul_cancel₀ _ hdenL]
    have hvp := congrArg (padicValRat 2) hmul
    rw [padicValRat.mul (Algebra.norm_ne_zero_iff.mpr u.ne_zero)
      (norm_ne_zero_of_ne_zero hden0), hNn, hNd] at hvp
    omega
  obtain ⟨r, hr⟩ := hu
  have hr0 : r ≠ 0 := fun h0 ↦ Algebra.norm_ne_zero_iff.mpr u.ne_zero (by rw [hr, h0, mul_zero])
  have hsq : padicValRat 2 (Algebra.norm ℚ (u : L)) = 2 * padicValRat 2 r := by
    rw [hr, padicValRat.mul hr0 hr0]; ring
  rw [hv]
  refine ⟨-padicValRat 2 r, ?_⟩
  omega

/-- **`ℚ₂`-nonsquare test from `toZModPow`**: if `u ∈ ℤ_[2]` satisfies `u ≡ 2^k · a (mod 2^(k+3))`
with `a` odd and either `k` odd or `a % 8 ≠ 1`, then `(u : ℚ_[2])` is not a square in `ℚ_[2]`. -/
theorem not_isSquare_padic_of_mod_eight {u : ℤ_[2]} {k : ℕ} {a : ℤ}
    (hu : PadicInt.toZModPow (k + 3) u = ((2 ^ k * a : ℤ) : ZMod (2 ^ (k + 3))))
    (ha : ¬ (2 : ℤ) ∣ a)
    (hbad : Odd k ∨ a % 8 ≠ 1) :
    ¬ IsSquare (u : ℚ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨x, hx⟩
  have hx_le : ‖x‖ ≤ 1 := by
    have hsq : ‖x‖ ^ 2 ≤ 1 := by
      rw [sq, ← norm_mul, ← hx]
      exact PadicInt.norm_le_one u
    nlinarith [norm_nonneg x]
  let xi : ℤ_[2] := ⟨x, hx_le⟩
  have hxi : u = xi * xi := by
    apply Subtype.ext; exact hx
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu
    have hdvd : ((2 ^ (k + 3) : ℕ) : ℤ) ∣ 2 ^ k * a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu.symm
    have hpow : ((2 ^ (k + 3) : ℕ) : ℤ) = 2 ^ k * 8 := by push_cast; ring
    rw [hpow] at hdvd
    have h8a : (8 : ℤ) ∣ a := (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))).mp hdvd
    exact ha (dvd_trans (by norm_num : (2 : ℤ) ∣ 8) h8a)
  have hxi_ne : xi ≠ 0 := fun h0 ↦ hu_ne (by rw [hxi, h0, mul_zero])
  set m : ℕ := xi.valuation
  have hxi_eq : xi = (2 : ℤ_[2]) ^ m * (PadicInt.unitCoeff hxi_ne : ℤ_[2]) := by
    have h := PadicInt.unitCoeff_spec hxi_ne
    simpa [m, mul_comm] using h
  set v : ℤ_[2] := (PadicInt.unitCoeff hxi_ne : ℤ_[2])
  have hv_norm : ‖v‖ = 1 := PadicInt.norm_units (PadicInt.unitCoeff hxi_ne)
  have hu_eq : u = (2 : ℤ_[2]) ^ (2 * m) * (v * v) := by
    rw [hxi, hxi_eq]; ring
  have hu_norm : ‖u‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
    have hmem_k : u ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ k} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
      have hproj := congrArg (ZMod.castHom (pow_dvd_pow 2 (by omega : k ≤ k + 3)) (ZMod (2 ^ k))) hu
      have hcomp := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := 2) k (k + 3) (by omega)) u
      rw [RingHom.comp_apply] at hcomp
      rw [hcomp, map_intCast] at hproj
      rw [hproj]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨a, by push_cast; rfl⟩
    have hnot_k1 : u ∉ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (k + 1)} := by
      intro hmem
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker] at hmem
      have hproj := congrArg (ZMod.castHom (pow_dvd_pow 2 (by omega : k + 1 ≤ k + 3)) (ZMod (2 ^ (k + 1)))) hu
      have hcomp := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := 2) (k + 1) (k + 3) (by omega)) u
      rw [RingHom.comp_apply] at hcomp
      rw [hcomp, hmem, map_intCast] at hproj
      have hdvd : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ 2 ^ k * a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hproj.symm
      have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 ^ k * 2 := by push_cast; ring
      rw [hpow] at hdvd
      exact ha ((mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))).mp hdvd)
    have hle := (PadicInt.norm_le_pow_iff_mem_span_pow u k).mpr hmem_k
    have hgt : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖u‖ :=
      not_le.mp fun h ↦ hnot_k1 ((PadicInt.norm_le_pow_iff_mem_span_pow u (k + 1)).mp h)
    have hval := PadicInt.norm_eq_zpow_neg_valuation hu_ne
    rw [hval] at hle hgt ⊢
    have h1 : -((u.valuation : ℤ)) ≤ -(k : ℤ) :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hle
    have h2 : -((k + 1 : ℕ) : ℤ) < -(u.valuation : ℤ) :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hgt
    congr 1; omega
  have hu_norm2 : ‖u‖ = (2 : ℝ) ^ (-((2 * m : ℕ) : ℤ)) := by
    rw [hu_eq, norm_mul, norm_mul, norm_pow, hv_norm, mul_one, mul_one,
      show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]
    rw [zpow_neg, zpow_natCast, inv_pow]; norm_num
  have hk_eq : k = 2 * m := by
    have heq : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-((2 * m : ℕ) : ℤ)) := hu_norm.symm.trans hu_norm2
    have := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp heq
    omega
  rcases hbad with hodd | hmod8
  · rw [hk_eq] at hodd
    exact Nat.not_even_iff_odd.mpr hodd ⟨m, by omega⟩
  · subst hk_eq
    have hsub : (2 : ℤ_[2]) ^ (2 * m) * (v * v - (a : ℤ_[2])) ∈
        Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (2 * m + 3)} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, mul_sub, ← hu_eq, map_sub, hu,
        map_mul, map_pow, map_ofNat, map_intCast]
      push_cast; rw [sub_self]
    rw [Ideal.mem_span_singleton] at hsub
    obtain ⟨q, hq⟩ := hsub
    have hpow_split : ((2 : ℕ) : ℤ_[2]) ^ (2 * m + 3) = (2 : ℤ_[2]) ^ (2 * m) * ((2 : ℕ) : ℤ_[2]) ^ 3 := by
      rw [pow_add]; rfl
    rw [hpow_split, mul_assoc] at hq
    have hvv : v * v - (a : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 * q :=
      mul_left_cancel₀ (pow_ne_zero (2 * m) (by norm_num : (2 : ℤ_[2]) ≠ 0)) hq
    have hmod : PadicInt.toZModPow 3 (v * v - (a : ℤ_[2])) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact ⟨q, hvv⟩
    rw [map_sub, map_mul, map_intCast, sub_eq_zero] at hmod
    have hsq8 : (PadicInt.toZModPow 3 v) ^ 2 = (a : ZMod 8) := by
      simpa [sq] using hmod
    have hodd8 : (a : ZMod 8) = 1 ∨ (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 5 ∨ (a : ZMod 8) = 7 := by
      have hr : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
        have h2a : a % 2 ≠ 0 := fun h0 ↦ ha (Int.dvd_of_emod_eq_zero h0)
        omega
      have hcast : ∀ r : ℤ, a % 8 = r → (a : ZMod 8) = (r : ZMod 8) := fun r hr ↦ by
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨a / 8, by omega⟩
      rcases hr with h | h | h | h
      · exact Or.inl (by rw [hcast 1 h]; rfl)
      · exact Or.inr (Or.inl (by rw [hcast 3 h]; rfl))
      · exact Or.inr (Or.inr (Or.inl (by rw [hcast 5 h]; rfl)))
      · exact Or.inr (Or.inr (Or.inr (by rw [hcast 7 h]; rfl)))
    have ha1 : (a : ZMod 8) = 1 := by
      have hdec : ∀ (x y : ZMod 8), x ^ 2 = y → (y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7) → y = 1 := by decide
      exact hdec _ _ hsq8 hodd8
    have hdvd8 : (8 : ℤ) ∣ a - 1 := by
      have h0 : ((a - 1 : ℤ) : ZMod 8) = 0 := by push_cast; rw [ha1, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 8).mp h0
    exact hmod8 (by omega)

end TauTrack.PrimeLevel
