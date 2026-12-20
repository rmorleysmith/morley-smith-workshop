/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
public import TauTrack.HeegnerBridge.Rationality

/-!
# The localized integer ring `AwayInt M = ℤ[1/M]` for level-free congruence proofs

This module defines `AwayInt (M : ℤ)` as a dedicated wrapper around the subring `ℤ[1/M] ⊆ ℚ`
(avoiding `Algebra` typeclass diamonds on `Subring ℚ`), together with:

* `AwayInt.exists_int_div_pow`: every element is `a / M^k` in `ℚ` (`M ≠ 0`);
* `AwayInt.toRingHomOfIsUnit`, `AwayInt.toZMod`, `AwayInt.ker_toZMod`: universal property for rings
  in which `M` is a unit, reduction mod a prime `ℓ ∤ M`, and exact divisibility by `ℓ` in the kernel;
* `AwayInt.exists_pow_mul_isIntegral_int`: clearing denominators in an integral relation over
  `AwayInt M` produces an element `M^e * z` integral over `ℤ`;
* `AwayInt.valuation_le_one_of_isIntegral`: any element of a valued field of residue characteristic
  `ℓ ∤ M` that is integral over `AwayInt M` lies in the valuation ring;
* `LaurentSeries.isUnit_of_isUnit_leadingCoeff`: a nonzero Laurent series whose leading coefficient
  is a unit is a unit in `LaurentSeries R`;
* `IsGamma0Fn` closure lemmas for `0`, `-`, `-`, and scalar multiplication.
-/

@[expose] public section

open Polynomial UpperHalfPlane CongruenceSubgroup ValuativeRel IsLocalRing
open TauCeti TauCeti.ModularForm
open scoped LaurentSeries ValuativeRel

noncomputable section

namespace TauTrack.HeegnerBridge.Congruence

/-! ## The ring `AwayInt M` -/

/-- The subring `ℤ[1/M] ⊆ ℚ`. -/
def awaySubring (M : ℤ) : Subring ℚ :=
  Subring.closure {(M : ℚ)⁻¹}

/-- Wrapper type for `ℤ[1/M] ⊆ ℚ` with clean `Algebra` instances into `ℚ` and `ℂ`. -/
def AwayInt (M : ℤ) : Type :=
  awaySubring M

namespace AwayInt

variable {M : ℤ}

/-- Underlying rational number of an element of `AwayInt M`. -/
def val (x : AwayInt M) : ℚ :=
  Subtype.val x

@[ext]
theorem ext {x y : AwayInt M} (h : x.val = y.val) : x = y :=
  Subtype.ext h

instance : CommRing (AwayInt M) :=
  inferInstanceAs (CommRing (awaySubring M))

instance : IsDomain (AwayInt M) :=
  inferInstanceAs (IsDomain (awaySubring M))

instance : CharZero (AwayInt M) :=
  inferInstanceAs (CharZero (awaySubring M))

/-- Canonical embedding `AwayInt M →+* ℚ`. -/
def toRatHom (M : ℤ) : AwayInt M →+* ℚ :=
  (awaySubring M).subtype

@[simp]
theorem toRatHom_apply (x : AwayInt M) : toRatHom M x = x.val := rfl

theorem toRatHom_injective : Function.Injective (toRatHom M) :=
  Subtype.val_injective

instance : Algebra (AwayInt M) ℚ :=
  (toRatHom M).toAlgebra

instance : Algebra (AwayInt M) ℂ :=
  ((algebraMap ℚ ℂ).comp (toRatHom M)).toAlgebra

instance : IsScalarTower (AwayInt M) ℚ ℂ :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance : IsScalarTower ℤ (AwayInt M) ℚ :=
  IsScalarTower.of_algebraMap_eq fun n ↦ by
    change (n : ℚ) = toRatHom M (n : AwayInt M)
    rw [map_intCast]

instance : IsScalarTower ℤ (AwayInt M) ℂ :=
  IsScalarTower.of_algebraMap_eq fun n ↦ by
    change (n : ℂ) = algebraMap ℚ ℂ (toRatHom M (n : AwayInt M))
    rw [map_intCast, map_intCast]

theorem algebraMap_rat_apply (x : AwayInt M) : algebraMap (AwayInt M) ℚ x = x.val := rfl

theorem algebraMap_complex_apply (x : AwayInt M) :
    algebraMap (AwayInt M) ℂ x = (x.val : ℂ) := rfl

theorem algebraMap_complex_injective : Function.Injective (algebraMap (AwayInt M) ℂ) :=
  (Rat.cast_injective (α := ℂ)).comp toRatHom_injective

@[simp]
theorem val_zero : (0 : AwayInt M).val = 0 := rfl

@[simp]
theorem val_one : (1 : AwayInt M).val = 1 := rfl

@[simp]
theorem val_add (x y : AwayInt M) : (x + y).val = x.val + y.val := rfl

@[simp]
theorem val_sub (x y : AwayInt M) : (x - y).val = x.val - y.val := rfl

@[simp]
theorem val_neg (x : AwayInt M) : (-x).val = -x.val := rfl

@[simp]
theorem val_mul (x y : AwayInt M) : (x * y).val = x.val * y.val := rfl

@[simp]
theorem val_pow (x : AwayInt M) (n : ℕ) : (x ^ n).val = x.val ^ n :=
  map_pow (toRatHom M) x n

@[simp]
theorem val_intCast (n : ℤ) : (n : AwayInt M).val = (n : ℚ) :=
  map_intCast (toRatHom M) n

@[simp]
theorem val_natCast (n : ℕ) : (n : AwayInt M).val = (n : ℚ) :=
  map_natCast (toRatHom M) n

/-- The element `M⁻¹ ∈ AwayInt M`. -/
def invM (M : ℤ) : AwayInt M :=
  ⟨(M : ℚ)⁻¹, Subring.subset_closure (Set.mem_singleton _)⟩

@[simp]
theorem val_invM : (invM M).val = (M : ℚ)⁻¹ := rfl

/-- When `M ≠ 0`, `M` is a unit in `AwayInt M`. -/
theorem isUnit_intCast (hM : M ≠ 0) : IsUnit (M : AwayInt M) := by
  refine isUnit_iff_exists_inv.mpr ⟨invM M, ?_⟩
  apply ext
  rw [val_mul, val_intCast, val_invM, val_one]
  exact mul_inv_cancel₀ (Int.cast_ne_zero.mpr hM)

/-- Every `a / M^k` lies in `awaySubring M`. -/
theorem int_div_pow_mem (a : ℤ) (k : ℕ) : (a : ℚ) / (M : ℚ) ^ k ∈ awaySubring M := by
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_mem (intCast_mem _ a) (pow_mem (Subring.subset_closure (Set.mem_singleton _)) k)

/-- Constructor for `a / M^k ∈ AwayInt M`. -/
def ofIntDivPow (M a : ℤ) (k : ℕ) : AwayInt M :=
  ⟨(a : ℚ) / (M : ℚ) ^ k, int_div_pow_mem a k⟩

@[simp]
theorem val_ofIntDivPow (a : ℤ) (k : ℕ) : (ofIntDivPow M a k).val = (a : ℚ) / (M : ℚ) ^ k := rfl

/-- Every element of `AwayInt M` (`M ≠ 0`) has the form `a / M^k` in `ℚ`. -/
theorem exists_int_div_pow (hM : M ≠ 0) (x : AwayInt M) :
    ∃ (a : ℤ) (k : ℕ), x.val = (a : ℚ) / (M : ℚ) ^ k := by
  have hMq : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM
  refine Subring.closure_induction (p := fun q _ ↦ ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (M : ℚ) ^ k)
    ?_ ?_ ?_ ?_ ?_ ?_ x.property
  · intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    exact ⟨1, 1, by simp⟩
  · exact ⟨0, 0, by simp⟩
  · exact ⟨1, 0, by simp⟩
  · rintro _ _ _ _ ⟨a₁, k₁, rfl⟩ ⟨a₂, k₂, rfl⟩
    refine ⟨a₁ * M ^ k₂ + a₂ * M ^ k₁, k₁ + k₂, ?_⟩
    push_cast
    rw [pow_add]
    field_simp [hMq]
  · rintro _ _ ⟨a, k, rfl⟩
    exact ⟨-a, k, by push_cast; ring⟩
  · rintro _ _ _ _ ⟨a₁, k₁, rfl⟩ ⟨a₂, k₂, rfl⟩
    refine ⟨a₁ * a₂, k₁ + k₂, ?_⟩
    push_cast
    rw [pow_add]
    field_simp [hMq]

/-- Universal property of `AwayInt M`: a ring homomorphism into any commutative ring `S` where `M`
is a unit. -/
def toRingHomOfIsUnit {S : Type*} [CommRing S] (hM : M ≠ 0) (hu : IsUnit (M : S)) :
    AwayInt M →+* S := by
  have hMq : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM
  let uinv : S := (hu.unit⁻¹ : Sˣ)
  have hu_mul : (M : S) * uinv = 1 := hu.unit.mul_inv
  have hwd : ∀ (a₁ a₂ : ℤ) (k₁ k₂ : ℕ),
      (a₁ : ℚ) / (M : ℚ) ^ k₁ = (a₂ : ℚ) / (M : ℚ) ^ k₂ →
      (a₁ : S) * uinv ^ k₁ = (a₂ : S) * uinv ^ k₂ := by
    intro a₁ a₂ k₁ k₂ hq
    have hZ : a₁ * M ^ k₂ = a₂ * M ^ k₁ := by
      have hQ : ((a₁ * M ^ k₂ : ℤ) : ℚ) = ((a₂ * M ^ k₁ : ℤ) : ℚ) := by
        push_cast
        have hk1 : (M : ℚ) ^ k₁ ≠ 0 := pow_ne_zero k₁ hMq
        have hk2 : (M : ℚ) ^ k₂ ≠ 0 := pow_ne_zero k₂ hMq
        exact (div_eq_div_iff hk1 hk2).mp hq
      exact_mod_cast hQ
    have hS : (a₁ : S) * (M : S) ^ k₂ = (a₂ : S) * (M : S) ^ k₁ := by
      have := congrArg (Int.cast (R := S)) hZ
      simpa using this
    calc (a₁ : S) * uinv ^ k₁
        = (a₁ : S) * uinv ^ k₁ * ((M : S) * uinv) ^ k₂ := by rw [hu_mul, one_pow, mul_one]
      _ = ((a₁ : S) * (M : S) ^ k₂) * (uinv ^ k₁ * uinv ^ k₂) := by rw [mul_pow]; ring
      _ = ((a₂ : S) * (M : S) ^ k₁) * (uinv ^ k₁ * uinv ^ k₂) := by rw [hS]
      _ = (a₂ : S) * uinv ^ k₂ * ((M : S) * uinv) ^ k₁ := by rw [mul_pow]; ring
      _ = (a₂ : S) * uinv ^ k₂ := by rw [hu_mul, one_pow, mul_one]
  let f : AwayInt M → S := fun x ↦
    let h := exists_int_div_pow hM x
    (h.choose : S) * uinv ^ h.choose_spec.choose
  have hf_eq : ∀ (x : AwayInt M) (a : ℤ) (k : ℕ),
      x.val = (a : ℚ) / (M : ℚ) ^ k → f x = (a : S) * uinv ^ k := fun x a k hx ↦ by
    dsimp only [f]
    exact hwd _ a _ k ((exists_int_div_pow hM x).choose_spec.choose_spec.symm.trans hx)
  refine
    { toFun := f
      map_one' := by
        rw [hf_eq 1 1 0 (by simp)]
        simp
      map_zero' := by
        rw [hf_eq 0 0 0 (by simp)]
        simp
      map_mul' := fun x y ↦ by
        obtain ⟨a₁, k₁, hx⟩ := exists_int_div_pow hM x
        obtain ⟨a₂, k₂, hy⟩ := exists_int_div_pow hM y
        have hxy : (x * y).val = ((a₁ * a₂ : ℤ) : ℚ) / (M : ℚ) ^ (k₁ + k₂) := by
          rw [val_mul, hx, hy, pow_add]; push_cast; field_simp [hMq]
        rw [hf_eq _ _ _ hxy, hf_eq _ _ _ hx, hf_eq _ _ _ hy, Int.cast_mul, pow_add]
        ring
      map_add' := fun x y ↦ by
        obtain ⟨a₁, k₁, hx⟩ := exists_int_div_pow hM x
        obtain ⟨a₂, k₂, hy⟩ := exists_int_div_pow hM y
        have hxy : (x + y).val = ((a₁ * M ^ k₂ + a₂ * M ^ k₁ : ℤ) : ℚ) / (M : ℚ) ^ (k₁ + k₂) := by
          rw [val_add, hx, hy, pow_add]; push_cast; field_simp [hMq]
        rw [hf_eq _ _ _ hxy, hf_eq _ _ _ hx, hf_eq _ _ _ hy, Int.cast_add, Int.cast_mul,
          Int.cast_mul, Int.cast_pow, Int.cast_pow, pow_add, add_mul]
        congr 1
        · calc (a₁ : S) * (M : S) ^ k₂ * (uinv ^ k₁ * uinv ^ k₂)
              = (a₁ : S) * uinv ^ k₁ * ((M : S) * uinv) ^ k₂ := by rw [mul_pow]; ring
            _ = (a₁ : S) * uinv ^ k₁ := by rw [hu_mul, one_pow, mul_one]
        · calc (a₂ : S) * (M : S) ^ k₁ * (uinv ^ k₁ * uinv ^ k₂)
              = (a₂ : S) * uinv ^ k₂ * ((M : S) * uinv) ^ k₁ := by rw [mul_pow]; ring
            _ = (a₂ : S) * uinv ^ k₂ := by rw [hu_mul, one_pow, mul_one] }

theorem toRingHomOfIsUnit_apply_of_eq {S : Type*} [CommRing S] (hM : M ≠ 0) (hu : IsUnit (M : S))
    {x : AwayInt M} {a : ℤ} {k : ℕ} (hx : x.val = (a : ℚ) / (M : ℚ) ^ k) :
    toRingHomOfIsUnit hM hu x = (a : S) * ((hu.unit⁻¹ : Sˣ) : S) ^ k := by
  have h1 : (M : AwayInt M) ^ k * x = (a : AwayInt M) := by
    apply ext
    rw [val_mul, val_pow, val_intCast, val_intCast, hx]
    exact mul_div_cancel₀ _ (pow_ne_zero k (Int.cast_ne_zero.mpr hM))
  have h2 := congrArg (toRingHomOfIsUnit hM hu) h1
  rw [map_mul, map_pow, map_intCast, map_intCast] at h2
  have hu_mul : (M : S) * ((hu.unit⁻¹ : Sˣ) : S) = 1 := hu.mul_val_inv
  calc toRingHomOfIsUnit hM hu x
      = ((M : S) * ((hu.unit⁻¹ : Sˣ) : S)) ^ k * toRingHomOfIsUnit hM hu x := by
          rw [hu_mul, one_pow, one_mul]
    _ = ((M : S) ^ k * toRingHomOfIsUnit hM hu x) * ((hu.unit⁻¹ : Sˣ) : S) ^ k := by
          rw [mul_pow]; ring
    _ = (a : S) * ((hu.unit⁻¹ : Sˣ) : S) ^ k := by rw [h2]

/-- Reduction homomorphism `AwayInt M →+* ZMod ℓ` for a prime `ℓ ∤ M`. -/
def toZMod {ℓ : ℕ} (hM : M ≠ 0) (hℓ : ℓ.Prime) (hℓM : ¬ ((ℓ : ℤ) ∣ M)) :
    AwayInt M →+* ZMod ℓ :=
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  toRingHomOfIsUnit hM (isUnit_iff_ne_zero.mpr fun h0 ↦
    hℓM ((ZMod.intCast_zmod_eq_zero_iff_dvd M ℓ).mp h0))

/-- **Exact kernel of `toZMod`**: if `x ∈ AwayInt M` reduces to `0` mod `ℓ` (`ℓ ∤ M`), then `ℓ ∣ x`
in `AwayInt M`. -/
theorem ker_toZMod {ℓ : ℕ} (hM : M ≠ 0) (hℓ : ℓ.Prime) (hℓM : ¬ ((ℓ : ℤ) ∣ M))
    {x : AwayInt M} (hx : toZMod hM hℓ hℓM x = 0) :
    ∃ y : AwayInt M, x = (ℓ : AwayInt M) * y := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨a, k, hak⟩ := exists_int_div_pow hM x
  have hu : IsUnit (M : ZMod ℓ) := isUnit_iff_ne_zero.mpr fun h0 ↦
    hℓM ((ZMod.intCast_zmod_eq_zero_iff_dvd M ℓ).mp h0)
  rw [toZMod, toRingHomOfIsUnit_apply_of_eq hM hu hak] at hx
  have hu_pow_ne : (((hu.unit⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)) ^ k ≠ 0 :=
    pow_ne_zero k hu.unit⁻¹.ne_zero
  have ha0 : (a : ZMod ℓ) = 0 := (mul_eq_zero.mp hx).resolve_right hu_pow_ne
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a ℓ).mp ha0
  refine ⟨ofIntDivPow M b k, ?_⟩
  apply ext
  rw [hak, hb, val_mul, val_natCast, val_ofIntDivPow]
  push_cast
  ring

/-- Inclusion `AwayInt M₁ →+* AwayInt (M₁ * M₂)` when `M₁, M₂ ≠ 0`. -/
def mulLeftHom {M₁ M₂ : ℤ} (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) :
    AwayInt M₁ →+* AwayInt (M₁ * M₂) :=
  toRingHomOfIsUnit hM₁ (by
    refine isUnit_iff_exists_inv.mpr ⟨(M₂ : AwayInt (M₁ * M₂)) * invM (M₁ * M₂), ?_⟩
    apply ext
    rw [val_mul, val_mul, val_intCast, val_intCast, val_invM, val_one]
    have h1 : (M₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM₁
    have h2 : (M₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM₂
    push_cast
    field_simp [h1, h2])

theorem mulLeftHom_val {M₁ M₂ : ℤ} (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) (x : AwayInt M₁) :
    (mulLeftHom hM₁ hM₂ x).val = x.val := by
  obtain ⟨a, k, hx⟩ := exists_int_div_pow hM₁ x
  have h1 : (M₁ : AwayInt M₁) ^ k * x = (a : AwayInt M₁) := by
    apply ext
    rw [val_mul, val_pow, val_intCast, val_intCast, hx]
    exact mul_div_cancel₀ _ (pow_ne_zero k (Int.cast_ne_zero.mpr hM₁))
  have h2 := congrArg (fun z : AwayInt M₁ ↦ (mulLeftHom hM₁ hM₂ z).val) h1
  simp only [map_mul, map_pow, map_intCast, val_mul, val_pow, val_intCast] at h2
  rw [hx]
  exact eq_div_of_mul_eq (pow_ne_zero k (Int.cast_ne_zero.mpr hM₁)) (by linarith)

/-- Inclusion `AwayInt M₂ →+* AwayInt (M₁ * M₂)` when `M₁, M₂ ≠ 0`. -/
def mulRightHom {M₁ M₂ : ℤ} (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) :
    AwayInt M₂ →+* AwayInt (M₁ * M₂) :=
  toRingHomOfIsUnit hM₂ (by
    refine isUnit_iff_exists_inv.mpr ⟨(M₁ : AwayInt (M₁ * M₂)) * invM (M₁ * M₂), ?_⟩
    apply ext
    rw [val_mul, val_mul, val_intCast, val_intCast, val_invM, val_one]
    have h1 : (M₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM₁
    have h2 : (M₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM₂
    push_cast
    field_simp [h1, h2])

theorem mulRightHom_val {M₁ M₂ : ℤ} (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) (x : AwayInt M₂) :
    (mulRightHom hM₁ hM₂ x).val = x.val := by
  obtain ⟨a, k, hx⟩ := exists_int_div_pow hM₂ x
  have h1 : (M₂ : AwayInt M₂) ^ k * x = (a : AwayInt M₂) := by
    apply ext
    rw [val_mul, val_pow, val_intCast, val_intCast, hx]
    exact mul_div_cancel₀ _ (pow_ne_zero k (Int.cast_ne_zero.mpr hM₂))
  have h2 := congrArg (fun z : AwayInt M₂ ↦ (mulRightHom hM₁ hM₂ z).val) h1
  simp only [map_mul, map_pow, map_intCast, val_mul, val_pow, val_intCast] at h2
  rw [hx]
  exact eq_div_of_mul_eq (pow_ne_zero k (Int.cast_ne_zero.mpr hM₂)) (by linarith)

/-- Common denominator for finitely many elements of `AwayInt M`. -/
theorem exists_common_pow_mul_int (hM : M ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → AwayInt M) :
    ∃ (k : ℕ), ∀ i ∈ s, ∃ a : ℤ, (M : ℚ) ^ k * (f i).val = (a : ℚ) := by
  classical
  have hMq : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM
  choose a_fn k_fn h_fn using fun i ↦ exists_int_div_pow hM (f i)
  refine ⟨s.sup k_fn, fun i hi ↦ ?_⟩
  have hle : k_fn i ≤ s.sup k_fn := Finset.le_sup hi
  refine ⟨a_fn i * M ^ (s.sup k_fn - k_fn i), ?_⟩
  have hsub : k_fn i + (s.sup k_fn - k_fn i) = s.sup k_fn := Nat.add_sub_of_le hle
  calc (M : ℚ) ^ s.sup k_fn * (f i).val
      = (M : ℚ) ^ (k_fn i + (s.sup k_fn - k_fn i)) * ((a_fn i : ℚ) / (M : ℚ) ^ k_fn i) := by
          rw [hsub, h_fn i]
    _ = (M : ℚ) ^ (s.sup k_fn - k_fn i) * ((M : ℚ) ^ k_fn i * ((a_fn i : ℚ) / (M : ℚ) ^ k_fn i)) := by
          rw [pow_add]; ring
    _ = (M : ℚ) ^ (s.sup k_fn - k_fn i) * (a_fn i : ℚ) := by
          rw [mul_div_cancel₀ _ (pow_ne_zero _ hMq)]
    _ = ((a_fn i * M ^ (s.sup k_fn - k_fn i) : ℤ) : ℚ) := by
          push_cast; ring

/-- Clearing denominators in a monic polynomial over `AwayInt M`: if `z ∈ L` is a root of a monic
polynomial over `AwayInt M`, then `M^e * z` is integral over `ℤ` for some `e : ℕ`. -/
theorem exists_pow_mul_isIntegral_int {L : Type*} [Field L] [Algebra ℚ L]
    (hM : M ≠ 0) {P : (AwayInt M)[X]} (hP : P.Monic) {z : L}
    (hz : P.eval₂ ((algebraMap ℚ L).comp (toRatHom M)) z = 0) :
    ∃ e : ℕ, IsIntegral ℤ ((M : L) ^ e * z) := by
  set d := P.natDegree
  obtain ⟨k, hk⟩ := exists_common_pow_mul_int hM (Finset.range d) (fun i ↦ P.coeff i)
  choose a_fn ha_fn using fun i : Fin d ↦ hk i.1 (Finset.mem_range.mpr i.2)
  let Q : ℤ[X] := X ^ d + ∑ i : Fin d, C (a_fn i * M ^ (k * (d - 1 - i.1))) * X ^ i.1
  have hQ_monic : Q.Monic := by
    have hdeg_lt :
        (∑ i : Fin d, C (a_fn i * M ^ (k * (d - 1 - i.1))) * X ^ i.1).degree < (d : WithBot ℕ) :=
      (Polynomial.degree_sum_le _ _).trans_lt <|
        (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ ↦
          (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
    exact Polynomial.monic_X_pow_add hdeg_lt
  refine ⟨k, Q, hQ_monic, ?_⟩
  change Polynomial.eval₂RingHom (algebraMap ℤ L) ((M : L) ^ k * z) Q = 0
  simp only [Q, map_add, map_pow, map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hMq : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM
  have hP_split :
      z ^ d + ∑ i : Fin d, (algebraMap ℚ L (P.coeff i.1).val) * z ^ i.1 = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one,
      one_mul, add_comm, ← Fin.sum_univ_eq_sum_range] at hz
    simpa [d] using hz
  have hterm : ∀ i : Fin d,
      (C (a_fn i * M ^ (k * (d - 1 - i.1))) * X ^ i.1).eval₂ (algebraMap ℤ L)
        ((M : L) ^ k * z) =
      (M : L) ^ (k * d) * (algebraMap ℚ L (P.coeff i.1).val * z ^ i.1) := fun i ↦ by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow, ← pow_mul]
    have haL : ((a_fn i : ℤ) : L) = (M : L) ^ k * algebraMap ℚ L (P.coeff i.1).val := by
      have := congrArg (algebraMap ℚ L) (ha_fn i)
      simpa [map_mul, map_pow] using this.symm
    have hexp : k * (d - 1 - i.1) + k * i.1 + k = k * d := by
      have hi : i.1 + 1 ≤ d := i.2
      have : (d - 1 - i.1) + i.1 + 1 = d := by omega
      calc k * (d - 1 - i.1) + k * i.1 + k
          = k * ((d - 1 - i.1) + i.1 + 1) := by ring
        _ = k * d := by rw [this]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, haL]
    calc ((M : L) ^ k * (algebraMap ℚ L) (P.coeff ↑i).val * (M : L) ^ (k * (d - 1 - ↑i))) *
          ((M : L) ^ (k * ↑i) * z ^ ↑i)
        = (M : L) ^ (k * (d - 1 - ↑i) + k * ↑i + k) *
            ((algebraMap ℚ L) (P.coeff ↑i).val * z ^ ↑i) := by rw [pow_add, pow_add]; ring
      _ = (M : L) ^ (k * d) * ((algebraMap ℚ L) (P.coeff ↑i).val * z ^ ↑i) := by rw [hexp]
  simp_rw [hterm]
  rw [mul_pow, ← pow_mul, ← Finset.mul_sum, ← mul_add, hP_split, mul_zero]

/-- **Valuation bound from integrality over `AwayInt M`**: in any valued field `F` of residue
characteristic `ℓ ∤ M`, every root of a monic polynomial over `AwayInt M` lies in `𝒪[F]`. -/
theorem valuation_le_one_of_isIntegral {F : Type*} [Field F] [CharZero F] [ValuativeRel F]
    {ℓ : ℕ} [CharP 𝓀[F] ℓ] (hM : M ≠ 0) (hℓM : ¬ ((ℓ : ℤ) ∣ M))
    {P : (AwayInt M)[X]} (hP : P.Monic) {z : F}
    (hz : P.eval₂ ((algebraMap ℚ F).comp (toRatHom M)) z = 0) :
    ValuativeRel.valuation F z ≤ 1 := by
  -- `M` is a unit in `𝒪[F]` since its residue in `𝓀[F]` is nonzero.
  have hM_unit : IsUnit (M : 𝒪[F]) := by
    by_contra hnu
    have hmem : (M : 𝒪[F]) ∈ maximalIdeal 𝒪[F] := (mem_maximalIdeal _).mpr hnu
    have hres0 : residue 𝒪[F] (M : 𝒪[F]) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [map_intCast] at hres0
    exact hℓM ((CharP.intCast_eq_zero_iff 𝓀[F] ℓ M).mp hres0)
  let φ : AwayInt M →+* 𝒪[F] := toRingHomOfIsUnit hM hM_unit
  have hφ_le : ∀ x : AwayInt M, ValuativeRel.valuation F (algebraMap ℚ F x.val) ≤ 1 := fun x ↦ by
    obtain ⟨a, k, hx⟩ := exists_int_div_pow hM x
    have h1 : (M : AwayInt M) ^ k * x = (a : AwayInt M) := by
      apply ext
      rw [val_mul, val_pow, val_intCast, val_intCast, hx]
      exact mul_div_cancel₀ _ (pow_ne_zero k (Int.cast_ne_zero.mpr hM))
    have h2 : (M : F) ^ k * ((φ x : 𝒪[F]) : F) = (a : F) := by
      have := congrArg (fun t : AwayInt M ↦ ((φ t : 𝒪[F]) : F)) h1
      simpa only [map_mul, map_pow, map_intCast, Subring.coe_mul, Subring.coe_pow,
        Subring.coe_intCast] using this
    have hMF : (M : F) ≠ 0 := Int.cast_ne_zero.mpr hM
    have h3 : ((φ x : 𝒪[F]) : F) = algebraMap ℚ F x.val := by
      apply mul_left_cancel₀ (pow_ne_zero k hMF)
      rw [h2, hx, map_div₀, map_intCast, map_pow, map_intCast,
        mul_div_cancel₀ _ (pow_ne_zero k hMF)]
    rw [← h3]
    exact (φ x).prop
  -- Direct ultrametric contradiction if `v z > 1`.
  set v := ValuativeRel.valuation F
  by_contra hgt
  push Not at hgt
  set d := P.natDegree
  have hP_split :
      z ^ d + ∑ i ∈ Finset.range d, algebraMap ℚ F (P.coeff i).val * z ^ i = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one,
      one_mul, add_comm] at hz
    simpa [d] using hz
  have hsum_lt : v (∑ i ∈ Finset.range d, algebraMap ℚ F (P.coeff i).val * z ^ i) < v (z ^ d) := by
    refine Valuation.map_sum_lt v (by rw [map_pow]; exact (pow_pos (zero_lt_one.trans hgt) d).ne')
      fun i hi ↦ ?_
    have hid : i < d := Finset.mem_range.mp hi
    rw [map_mul, map_pow, map_pow]
    calc v (algebraMap ℚ F (P.coeff i).val) * v z ^ i
        ≤ 1 * v z ^ i := mul_le_mul_of_nonneg_right (hφ_le (P.coeff i)) zero_le
      _ = v z ^ i := one_mul _
      _ < v z ^ d := pow_lt_pow_right₀ hgt hid
  have hzd_eq : v (z ^ d) = v (∑ i ∈ Finset.range d, algebraMap ℚ F (P.coeff i).val * z ^ i) := by
    have hneg : z ^ d = -(∑ i ∈ Finset.range d, algebraMap ℚ F (P.coeff i).val * z ^ i) :=
      eq_neg_of_add_eq_zero_left hP_split
    rw [hneg, Valuation.map_neg]
  exact hsum_lt.ne hzd_eq.symm

end AwayInt

/-! ## Laurent series units and `IsGamma0Fn` ring helpers -/

/-- A Laurent series whose leading coefficient is a unit is a unit in `LaurentSeries R`. -/
theorem laurentSeries_isUnit_of_isUnit_leadingCoeff {R : Type*} [CommRing R]
    {L : LaurentSeries R} (hu : IsUnit L.leadingCoeff) : IsUnit L := by
  have hP_const : PowerSeries.constantCoeff L.powerSeriesPart = L.leadingCoeff := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero, HahnSeries.leadingCoeff_eq]
  have hP_unit : IsUnit L.powerSeriesPart :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hP_const ▸ hu)
  have hsing_unit : IsUnit (HahnSeries.single L.order (1 : R) : LaurentSeries R) := by
    refine isUnit_iff_exists_inv.mpr ⟨HahnSeries.single (-L.order) 1, ?_⟩
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, ← HahnSeries.C_apply,
      HahnSeries.C_one]
  rw [← LaurentSeries.single_order_mul_powerSeriesPart L]
  exact hsing_unit.mul (hP_unit.map (HahnSeries.ofPowerSeries ℤ R))

section IsGamma0FnHelpers

variable {N : ℕ} [NeZero N] {R : Type*} [CommRing R] [Algebra R ℂ] {F G : ℍ → ℂ}

theorem isGamma0Fn_zero : IsGamma0Fn N R (0 : ℍ → ℂ) := by
  have h := IsGamma0Fn.const (N := N) (0 : R)
  rw [map_zero] at h
  exact h

theorem isGamma0Fn_neg (hF : IsGamma0Fn N R F) : IsGamma0Fn N R (-F) := by
  have h := (IsGamma0Fn.const (N := N) (-1 : R)).mul hF
  convert h using 1
  funext τ
  simp

theorem isGamma0Fn_sub (hF : IsGamma0Fn N R F) (hG : IsGamma0Fn N R G) :
    IsGamma0Fn N R (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add (isGamma0Fn_neg hG)

theorem isGamma0Fn_smul (c : R) (hF : IsGamma0Fn N R F) :
    IsGamma0Fn N R (fun τ ↦ algebraMap R ℂ c * F τ) :=
  (IsGamma0Fn.const (N := N) c).mul hF

/-- If `F ∈ IsGamma0Fn N R`, its `1`-periodic `q`-expansion is the image of a unique series in
`LaurentSeries R` (when `R → ℂ` is injective). -/
theorem IsGamma0Fn.exists_laurent (hF : IsGamma0Fn N R F) :
    ∃ L : LaurentSeries R,
      HahnSeries.mapRingHom (algebraMap R ℂ) L = TauCeti.UpperHalfPlane.laurentQExpansion 1 F :=
  hF.coeff

end IsGamma0FnHelpers

end TauTrack.HeegnerBridge.Congruence
