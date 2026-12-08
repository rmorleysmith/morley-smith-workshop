import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The class group acting on optimal embeddings (S73 route B, steps B3–B4)

Let `B` be a ring, `𝒪 ⊂ B` an order (a `ℤ`-subalgebra), `R` a domain with fraction field `K`.
A ring map `φ : K → B` is an **optimal embedding** of `R` into `𝒪` when `φ⁻¹(𝒪) = R`
(`IsOptimal`). For a fractional ideal `𝔞` of `R`, `φ(𝔞) ⊂ B` is a `ℤ`-lattice (`imI`), and
`𝒪φ(𝔞)` is a left `𝒪`-ideal.

* **Lemma L** (`mem_om_mul_imU`): for invertible `𝔞`, `𝒪φ(𝔞) ∩ φ(K) = φ(𝔞)`.
* **Class number one** (`ClassNumberOne`): every nonzero left `𝒪`-ideal with bounded
  denominators is `𝒪α` for a unit `α`.
* **The action** (`Acts`): `[𝔞]φ = αφα⁻¹` where `𝒪φ(𝔞) = 𝒪α`. It is optimal again
  (`isOptimal_conj`), independent of `α` up to `𝒪ˣ` (`Acts.unique`), compatible with
  `𝒪ˣ`-conjugation (`Acts.conj_left`), trivial on principal ideals (`Acts.spanUnit_mul`) and
  multiplicative (`Acts.mul`).
* **Freeness** (`Acts.principal_of_conj`): if `[𝔞]φ` is `𝒪ˣ`-conjugate to `φ` and the centraliser
  of `φ(K)` is `φ(K)`, then `𝔞` is principal.
* `picMulAction`: the resulting action (for `Fact (ClassNumberOne 𝒪)`) on
  `Emb(R, 𝒪)/𝒪ˣ` (`EmbClass`).

This is the classical theory of Eichler (1955); see Voight, *Quaternion Algebras*, ch. 30. The
proofs here are elementary: no localisation, only the ideal arithmetic of `R` and the fact that
`𝒪` is principal.
-/

open scoped nonZeroDivisors
open Submodule

set_option linter.unusedSectionVars false

namespace TauTrack.S73.OptimalEmbeddingsPic

section Order

variable {B : Type*} [Ring B]

/-- An order as a `ℤ`-submodule. -/
abbrev om (𝒪 : Subalgebra ℤ B) : Submodule ℤ B := Subalgebra.toSubmodule 𝒪

theorem one_mem_om (𝒪 : Subalgebra ℤ B) : (1 : B) ∈ om 𝒪 := 𝒪.one_mem

theorem om_mul_om (𝒪 : Subalgebra ℤ B) : om 𝒪 * om 𝒪 = om 𝒪 := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro a ha b hb
    exact 𝒪.mul_mem ha hb
  · intro a ha
    simpa using Submodule.mul_mem_mul ha (one_mem_om 𝒪)

theorem om_mul_om_mul (𝒪 : Subalgebra ℤ B) (M : Submodule ℤ B) :
    om 𝒪 * (om 𝒪 * M) = om 𝒪 * M := by
  rw [← mul_assoc, om_mul_om]

theorem mem_om_mul_span {𝒪 : Subalgebra ℤ B} {x a : B} :
    x ∈ om 𝒪 * span ℤ {a} ↔ ∃ o ∈ 𝒪, o * a = x :=
  Submodule.mem_mul_span_singleton

theorem self_mem_om_mul_span (𝒪 : Subalgebra ℤ B) (a : B) : a ∈ om 𝒪 * span ℤ {a} :=
  mem_om_mul_span.mpr ⟨1, 𝒪.one_mem, one_mul a⟩

theorem mul_span_mul_span (M : Submodule ℤ B) (a b : B) :
    M * span ℤ {a} * span ℤ {b} = M * span ℤ {a * b} := by
  rw [mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton]

/-- **Class number one**: every nonzero left `𝒪`-ideal `I` with `I·c ⊆ 𝒪` for some unit `c` is
`𝒪α` for a unit `α`. -/
def ClassNumberOne (𝒪 : Subalgebra ℤ B) : Prop :=
  ∀ I : Submodule ℤ B, om 𝒪 * I ≤ I → I ≠ ⊥ → ∀ c : Bˣ, (∀ x ∈ I, x * (c : B) ∈ 𝒪) →
    ∃ α : Bˣ, I = om 𝒪 * span ℤ {(α : B)}

/-- Two generators of one principal left ideal differ by a unit of `𝒪`. -/
theorem units_of_span_eq {𝒪 : Subalgebra ℤ B} {α β : Bˣ}
    (h : om 𝒪 * span ℤ {(α : B)} = om 𝒪 * span ℤ {(β : B)}) :
    β * α⁻¹ ∈ 𝒪.toSubmonoid.units := by
  have hb := self_mem_om_mul_span 𝒪 (β : B)
  have ha := self_mem_om_mul_span 𝒪 (α : B)
  rw [← h] at hb
  rw [h] at ha
  obtain ⟨o, ho, hob⟩ := mem_om_mul_span.mp hb
  obtain ⟨o', ho', hoa⟩ := mem_om_mul_span.mp ha
  rw [Submonoid.mem_units_iff]
  constructor
  · show ((β * α⁻¹ : Bˣ) : B) ∈ 𝒪
    rw [Units.val_mul, ← hob, mul_assoc, Units.mul_inv, mul_one]
    exact ho
  · show (((β * α⁻¹)⁻¹ : Bˣ) : B) ∈ 𝒪
    rw [mul_inv_rev, inv_inv, Units.val_mul, ← hoa, mul_assoc, Units.mul_inv, mul_one]
    exact ho'

/-- A unit of `𝒪` is absorbed: `𝒪u = 𝒪`. -/
theorem om_mul_span_unit {𝒪 : Subalgebra ℤ B} {u : Bˣ} (hu : u ∈ 𝒪.toSubmonoid.units)
    (M : Submodule ℤ B) : om 𝒪 * span ℤ {(u : B)} * M = om 𝒪 * M := by
  rw [Submonoid.mem_units_iff] at hu
  congr 1
  ext x
  rw [mem_om_mul_span]
  constructor
  · rintro ⟨o, ho, rfl⟩
    exact 𝒪.mul_mem ho hu.1
  · intro hx
    refine ⟨x * ↑u⁻¹, 𝒪.mul_mem hx hu.2, ?_⟩
    rw [mul_assoc, Units.inv_mul, mul_one]

end Order

section Conj

variable {K B : Type*} [Ring K] [Ring B]

/-- Conjugation of a ring map by a unit: `(u·φ·u⁻¹)(x) = u φ(x) u⁻¹`. -/
def conj (u : Bˣ) (φ : K →+* B) : K →+* B where
  toFun x := u * φ x * ↑u⁻¹
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]

@[simp] theorem conj_apply (u : Bˣ) (φ : K →+* B) (x : K) : conj u φ x = u * φ x * ↑u⁻¹ := rfl

theorem conj_mul (u v : Bˣ) (φ : K →+* B) : conj (u * v) φ = conj u (conj v φ) := by
  ext x
  simp [mul_assoc]

@[simp] theorem conj_one (φ : K →+* B) : conj 1 φ = φ := by
  ext x
  simp

theorem conj_mul_self (u : Bˣ) (φ : K →+* B) (x : K) : conj u φ x * u = u * φ x := by
  simp [mul_assoc]

end Conj

section Ideals

variable {R K B : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring B]

/-- The image `φ(𝔞)` of a fractional ideal, as a `ℤ`-lattice in `B`. -/
def imI (φ : K →+* B) (I : FractionalIdeal R⁰ K) : Submodule ℤ B :=
  ((I : Submodule R K).restrictScalars ℤ).map φ.toIntAlgHom.toLinearMap

theorem mem_imI {φ : K →+* B} {I : FractionalIdeal R⁰ K} {b : B} :
    b ∈ imI φ I ↔ ∃ x ∈ I, φ x = b := by
  simp [imI]

theorem apply_mem_imI (φ : K →+* B) {I : FractionalIdeal R⁰ K} {x : K} (hx : x ∈ I) :
    φ x ∈ imI φ I :=
  mem_imI.mpr ⟨x, hx, rfl⟩

theorem imI_mul (φ : K →+* B) (I J : FractionalIdeal R⁰ K) :
    imI φ (I * J) = imI φ I * imI φ J := by
  rw [imI, FractionalIdeal.coeToSubmodule_mul, Submodule.restrictScalars_mul]
  exact Submodule.map_mul _ _ _

theorem imI_spanSingleton_mul (φ : K →+* B) (y : K) (I : FractionalIdeal R⁰ K) :
    imI φ (FractionalIdeal.spanSingleton R⁰ y * I) = imI φ I * span ℤ {φ y} := by
  ext b
  rw [mem_imI, Submodule.mem_mul_span_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x', hx', rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx
    refine ⟨φ x', apply_mem_imI φ hx', ?_⟩
    rw [← map_mul, mul_comm]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x', hx', rfl⟩ := mem_imI.mp hz
    refine ⟨y * x', FractionalIdeal.mem_singleton_mul.mpr ⟨x', hx', rfl⟩, ?_⟩
    rw [mul_comm, map_mul]

/-- `u·φ(𝔞) = (uφu⁻¹)(𝔞)·u`. -/
theorem span_mul_imI (u : Bˣ) (φ : K →+* B) (I : FractionalIdeal R⁰ K) :
    span ℤ {(u : B)} * imI φ I = imI (conj u φ) I * span ℤ {(u : B)} := by
  ext b
  rw [Submodule.mem_span_singleton_mul, Submodule.mem_mul_span_singleton]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_imI.mp hz
    exact ⟨conj u φ x, apply_mem_imI _ hx, conj_mul_self u φ x⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_imI.mp hz
    exact ⟨φ x, apply_mem_imI _ hx, (conj_mul_self u φ x).symm⟩

variable (R) in
/-- **Optimal embedding**: `φ⁻¹(𝒪) = R`. -/
def IsOptimal (𝒪 : Subalgebra ℤ B) (φ : K →+* B) : Prop :=
  ∀ x : K, φ x ∈ 𝒪 ↔ x ∈ (1 : FractionalIdeal R⁰ K)

variable {𝒪 : Subalgebra ℤ B} {φ : K →+* B}

theorem imI_one_le (hφ : IsOptimal R 𝒪 φ) : imI φ (1 : FractionalIdeal R⁰ K) ≤ om 𝒪 := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_imI.mp hb
  exact (hφ x).mpr hx

theorem om_mul_imI_one (hφ : IsOptimal R 𝒪 φ) :
    om 𝒪 * imI φ (1 : FractionalIdeal R⁰ K) = om 𝒪 := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro a ha b hb
    exact 𝒪.mul_mem ha (imI_one_le hφ hb)
  · intro a ha
    have h1 : (1 : B) ∈ imI φ (1 : FractionalIdeal R⁰ K) :=
      mem_imI.mpr ⟨1, (FractionalIdeal.mem_one_iff R⁰).mpr ⟨1, map_one _⟩, map_one φ⟩
    simpa using Submodule.mul_mem_mul ha h1

/-- `y ∈ 𝔞⁻¹` for all `y` with `x·y ∈ R` forces `x ∈ 𝔞`, for invertible `𝔞`. -/
theorem mem_of_mul_mem_one (I : (FractionalIdeal R⁰ K)ˣ) {x : K}
    (h : ∀ z ∈ ((I⁻¹ : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K),
      x * z ∈ (1 : FractionalIdeal R⁰ K)) : x ∈ (I : FractionalIdeal R⁰ K) := by
  have hle : FractionalIdeal.spanSingleton R⁰ x * ↑I⁻¹ ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro a ha z hz
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton R⁰).mp ha
    rw [smul_mul_assoc]
    exact FractionalIdeal.mem_coeToSubmodule.mp
      (Submodule.smul_mem _ r (FractionalIdeal.mem_coeToSubmodule.mpr (h z hz)))
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  calc FractionalIdeal.spanSingleton R⁰ x
      = FractionalIdeal.spanSingleton R⁰ x * ↑I⁻¹ * ↑I := by
        rw [mul_assoc, Units.inv_mul, mul_one]
    _ ≤ 1 * ↑I := by gcongr
    _ = ↑I := one_mul _

/-- `𝔞·x ⊆ 𝔞` forces `x ∈ R`, for invertible `𝔞`. -/
theorem mem_one_of_mul_mem (I : (FractionalIdeal R⁰ K)ˣ) {x : K}
    (h : ∀ y ∈ (I : FractionalIdeal R⁰ K), y * x ∈ (I : FractionalIdeal R⁰ K)) :
    x ∈ (1 : FractionalIdeal R⁰ K) := by
  have hle : FractionalIdeal.spanSingleton R⁰ x * ↑I ≤ ↑I := by
    rw [FractionalIdeal.mul_le]
    intro a ha y hy
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton R⁰).mp ha
    rw [smul_mul_assoc, mul_comm]
    exact FractionalIdeal.mem_coeToSubmodule.mp
      (Submodule.smul_mem _ r (FractionalIdeal.mem_coeToSubmodule.mpr (h y hy)))
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  calc FractionalIdeal.spanSingleton R⁰ x
      = FractionalIdeal.spanSingleton R⁰ x * ↑I * ↑I⁻¹ := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ ≤ ↑I * ↑I⁻¹ := by gcongr
    _ = 1 := Units.mul_inv I

/-- `φ(𝔞)` for an invertible fractional ideal `𝔞`. -/
def imU (φ : K →+* B) (I : (FractionalIdeal R⁰ K)ˣ) : Submodule ℤ B :=
  imI φ (I : FractionalIdeal R⁰ K)

theorem mem_imU {I : (FractionalIdeal R⁰ K)ˣ} {b : B} :
    b ∈ imU φ I ↔ ∃ x ∈ (I : FractionalIdeal R⁰ K), φ x = b :=
  mem_imI

theorem apply_mem_imU {I : (FractionalIdeal R⁰ K)ˣ} {x : K}
    (hx : x ∈ (I : FractionalIdeal R⁰ K)) : φ x ∈ imU φ I :=
  apply_mem_imI φ hx

theorem imU_mul (φ : K →+* B) (I J : (FractionalIdeal R⁰ K)ˣ) :
    imU φ (I * J) = imU φ I * imU φ J := by
  rw [imU, Units.val_mul, imI_mul]
  rfl

theorem om_mul_imU_one (hφ : IsOptimal R 𝒪 φ) :
    om 𝒪 * imU φ (1 : (FractionalIdeal R⁰ K)ˣ) = om 𝒪 :=
  om_mul_imI_one hφ

theorem span_mul_imU (u : Bˣ) (φ : K →+* B) (I : (FractionalIdeal R⁰ K)ˣ) :
    span ℤ {(u : B)} * imU φ I = imU (conj u φ) I * span ℤ {(u : B)} :=
  span_mul_imI u φ _

/-- **Lemma L**: `𝒪φ(𝔞) ∩ φ(K) = φ(𝔞)` for `φ` optimal and `𝔞` invertible. -/
theorem mem_om_mul_imU (hφ : IsOptimal R 𝒪 φ) (I : (FractionalIdeal R⁰ K)ˣ) (x : K) :
    φ x ∈ om 𝒪 * imU φ I ↔ x ∈ (I : FractionalIdeal R⁰ K) := by
  constructor
  · intro hx
    apply mem_of_mul_mem_one I
    intro z hz
    rw [← hφ, map_mul]
    have h := Submodule.mul_mem_mul hx (apply_mem_imU (φ := φ) hz)
    rwa [mul_assoc, ← imU_mul, mul_inv_cancel, om_mul_imU_one hφ] at h
  · intro hx
    simpa using Submodule.mul_mem_mul (one_mem_om 𝒪) (apply_mem_imU (φ := φ) hx)

/-- Lemma L, as an equality of fractional ideals. -/
theorem eq_of_om_mul_imU_eq (hφ : IsOptimal R 𝒪 φ) (I J : (FractionalIdeal R⁰ K)ˣ)
    (h : om 𝒪 * imU φ I = om 𝒪 * imU φ J) : I = J := by
  ext1
  ext x
  rw [← mem_om_mul_imU hφ I, ← mem_om_mul_imU hφ J, h]

/-- The principal fractional ideal `xR` of `x ≠ 0`, as a unit. -/
noncomputable def spanUnit (x : K) (hx : x ≠ 0) : (FractionalIdeal R⁰ K)ˣ where
  val := FractionalIdeal.spanSingleton R⁰ x
  inv := FractionalIdeal.spanSingleton R⁰ x⁻¹
  val_inv := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  inv_val := by rw [← map_mul, inv_mul_cancel₀ hx, map_one]

@[simp] theorem coe_spanUnit (x : K) (hx : x ≠ 0) :
    ((spanUnit x hx : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ x := rfl

theorem imU_spanUnit_mul (φ : K →+* B) (y : K) (hy : y ≠ 0) (I : (FractionalIdeal R⁰ K)ˣ) :
    imU φ (spanUnit y hy * I) = imU φ I * span ℤ {φ y} := by
  rw [imU, Units.val_mul, coe_spanUnit, imI_spanSingleton_mul]
  rfl

/-- `𝒪φ(yR) = 𝒪φ(y)`. -/
theorem om_mul_imU_spanUnit (hφ : IsOptimal R 𝒪 φ) (y : K) (hy : y ≠ 0) :
    om 𝒪 * imU φ (spanUnit (R := R) y hy) = om 𝒪 * span ℤ {φ y} := by
  rw [← mul_one (spanUnit (R := R) y hy), imU_spanUnit_mul, ← mul_assoc, om_mul_imU_one hφ]

/-- The unit of `B` given by `φ(x)`, `x ≠ 0`. -/
def unitOf (φ : K →+* B) (x : K) (hx : x ≠ 0) : Bˣ :=
  Units.map φ.toMonoidHom (Units.mk0 x hx)

@[simp] theorem coe_unitOf (φ : K →+* B) (x : K) (hx : x ≠ 0) :
    (unitOf φ x hx : B) = φ x := rfl

theorem conj_unitOf (φ : K →+* B) (x : K) (hx : x ≠ 0) : conj (unitOf φ x hx) φ = φ := by
  ext y
  have hinv : (((unitOf φ x hx)⁻¹ : Bˣ) : B) = φ x⁻¹ := by
    rw [unitOf, ← map_inv, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
    rfl
  rw [conj_apply, coe_unitOf, hinv, ← map_mul, ← map_mul, mul_comm x y, mul_assoc,
    mul_inv_cancel₀ hx, mul_one]

/-- **Principal generator**: with class number one, `𝒪φ(𝔞) = 𝒪α` for a unit `α`. -/
theorem exists_gen [Nontrivial B] (h1 : ClassNumberOne 𝒪) (hφ : IsOptimal R 𝒪 φ)
    (I : (FractionalIdeal R⁰ K)ˣ) : ∃ α : Bˣ, om 𝒪 * imU φ I = om 𝒪 * span ℤ {(α : B)} := by
  obtain ⟨a, ha, hint⟩ := (I : FractionalIdeal R⁰ K).isFractional
  have ha0 : algebraMap R K a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha
  refine h1 _ (by rw [om_mul_om_mul]) ?_ (unitOf φ _ ha0) ?_
  · intro hbot
    have hI : ((I : FractionalIdeal R⁰ K) : Submodule R K) ≠ ⊥ :=
      FractionalIdeal.coeToSubmodule_ne_bot.mpr I.ne_zero
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have h := (mem_om_mul_imU hφ I x).mpr hx
    rw [hbot, Submodule.mem_bot] at h
    exact hx0 (φ.injective (h.trans (map_zero φ).symm))
  · intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro o ho b hb
      obtain ⟨z, hz, rfl⟩ := mem_imU.mp hb
      obtain ⟨r, hr⟩ := hint z hz
      rw [coe_unitOf, mul_assoc, ← map_mul, mul_comm, ← Algebra.smul_def, ← hr]
      exact 𝒪.mul_mem ho ((hφ _).mpr ((FractionalIdeal.mem_one_iff R⁰).mpr ⟨r, rfl⟩))
    · intro x y hx hy
      rw [add_mul]
      exact 𝒪.add_mem hx hy

/-- **The action** `[𝔞]φ = ψ`: `ψ = αφα⁻¹` for a generator `α` of `𝒪φ(𝔞)`. -/
def Acts (𝒪 : Subalgebra ℤ B) (I : (FractionalIdeal R⁰ K)ˣ) (φ ψ : K →+* B) : Prop :=
  ∃ α : Bˣ, om 𝒪 * imU φ I = om 𝒪 * span ℤ {(α : B)} ∧ ψ = conj α φ

/-- **`[𝔞]φ` is optimal.** -/
theorem isOptimal_conj (hφ : IsOptimal R 𝒪 φ) (I : (FractionalIdeal R⁰ K)ˣ) {α : Bˣ}
    (hα : om 𝒪 * imU φ I = om 𝒪 * span ℤ {(α : B)}) : IsOptimal R 𝒪 (conj α φ) := by
  intro x
  constructor
  · intro hx
    apply mem_one_of_mul_mem I
    intro y hy
    rw [← mem_om_mul_imU hφ I, map_mul]
    have hy' := (mem_om_mul_imU hφ I y).mpr hy
    rw [hα, mem_om_mul_span] at hy' ⊢
    obtain ⟨o, ho, hoy⟩ := hy'
    refine ⟨o * conj α φ x, 𝒪.mul_mem ho hx, ?_⟩
    rw [← hoy, mul_assoc, conj_mul_self, mul_assoc]
  · intro hx
    have hx1 : φ x ∈ imU φ (1 : (FractionalIdeal R⁰ K)ˣ) := apply_mem_imU hx
    have h2 := Submodule.mul_mem_mul (self_mem_om_mul_span 𝒪 (α : B)) hx1
    rw [← hα, mul_assoc, ← imU_mul, mul_one, hα, mem_om_mul_span] at h2
    obtain ⟨o, ho, hox⟩ := h2
    rw [conj_apply, ← hox, mul_assoc, Units.mul_inv, mul_one]
    exact ho

/-- `[𝔞]φ` exists (class number one) and is optimal. -/
theorem Acts.exists [Nontrivial B] (h1 : ClassNumberOne 𝒪) (hφ : IsOptimal R 𝒪 φ)
    (I : (FractionalIdeal R⁰ K)ˣ) : ∃ ψ, Acts 𝒪 I φ ψ ∧ IsOptimal R 𝒪 ψ := by
  obtain ⟨α, hα⟩ := exists_gen h1 hφ I
  exact ⟨conj α φ, ⟨α, hα, rfl⟩, isOptimal_conj hφ I hα⟩

/-- **Well defined up to `𝒪ˣ`**: two values of `[𝔞]φ` are `𝒪ˣ`-conjugate. -/
theorem Acts.unique {I : (FractionalIdeal R⁰ K)ˣ} {ψ ψ' : K →+* B} (h : Acts 𝒪 I φ ψ)
    (h' : Acts 𝒪 I φ ψ') : ∃ u ∈ 𝒪.toSubmonoid.units, ψ' = conj u ψ := by
  obtain ⟨α, hα, rfl⟩ := h
  obtain ⟨β, hβ, rfl⟩ := h'
  refine ⟨β * α⁻¹, units_of_span_eq (hα.symm.trans hβ), ?_⟩
  rw [← conj_mul, inv_mul_cancel_right]

/-- **Compatible with `𝒪ˣ`**: `[𝔞](uφu⁻¹) = [𝔞]φ` for `u ∈ 𝒪ˣ`. -/
theorem Acts.conj_left {I : (FractionalIdeal R⁰ K)ˣ} {ψ : K →+* B} (h : Acts 𝒪 I φ ψ)
    {u : Bˣ} (hu : u ∈ 𝒪.toSubmonoid.units) : Acts 𝒪 I (conj u φ) ψ := by
  obtain ⟨α, hα, rfl⟩ := h
  refine ⟨α * u⁻¹, ?_, ?_⟩
  · have key : om 𝒪 * imU φ I * span ℤ {((u⁻¹ : Bˣ) : B)} = om 𝒪 * imU (conj u φ) I := by
      rw [← om_mul_span_unit hu (imU φ I), mul_assoc (om 𝒪) (span ℤ {(u : B)}), span_mul_imU,
        ← mul_assoc, mul_span_mul_span, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        ← Submodule.one_eq_span, mul_one]
    rw [← key, hα, mul_span_mul_span, Units.val_mul]
  · rw [← conj_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- **Principal ideals act trivially**: `[y𝔞]φ = [𝔞]φ`. -/
theorem Acts.spanUnit_mul {I : (FractionalIdeal R⁰ K)ˣ} {ψ : K →+* B} (h : Acts 𝒪 I φ ψ)
    (y : K) (hy : y ≠ 0) : Acts 𝒪 (spanUnit y hy * I) φ ψ := by
  obtain ⟨α, hα, rfl⟩ := h
  refine ⟨α * unitOf φ y hy, ?_, ?_⟩
  · rw [imU_spanUnit_mul, ← mul_assoc, hα, mul_span_mul_span, Units.val_mul, coe_unitOf]
  · rw [conj_mul, conj_unitOf]

/-- **Multiplicativity**: `[𝔟]([𝔞]φ) = [𝔞𝔟]φ`. -/
theorem Acts.mul {I J : (FractionalIdeal R⁰ K)ˣ} {ψ χ : K →+* B} (h : Acts 𝒪 I φ ψ)
    (h' : Acts 𝒪 J ψ χ) : Acts 𝒪 (I * J) φ χ := by
  obtain ⟨α, hα, rfl⟩ := h
  obtain ⟨β, hβ, rfl⟩ := h'
  refine ⟨β * α, ?_, (conj_mul β α φ).symm⟩
  calc om 𝒪 * imU φ (I * J) = om 𝒪 * imU φ I * imU φ J := by
        rw [imU_mul, mul_assoc]
    _ = om 𝒪 * (span ℤ {(α : B)} * imU φ J) := by rw [hα, mul_assoc]
    _ = om 𝒪 * imU (conj α φ) J * span ℤ {(α : B)} := by rw [span_mul_imU, mul_assoc]
    _ = om 𝒪 * span ℤ {((β * α : Bˣ) : B)} := by rw [hβ, mul_span_mul_span, Units.val_mul]

/-- `[R]φ = φ`. -/
theorem Acts.one_self (hφ : IsOptimal R 𝒪 φ) : Acts 𝒪 (1 : (FractionalIdeal R⁰ K)ˣ) φ φ := by
  refine ⟨1, ?_, (conj_one φ).symm⟩
  rw [om_mul_imU_one hφ, Units.val_one, ← Submodule.one_eq_span, mul_one]

/-- **Freeness**: if `[𝔞]φ` is `𝒪ˣ`-conjugate to `φ` and the centraliser of `φ(K)` is `φ(K)`,
then `𝔞` is principal. -/
theorem Acts.principal_of_conj [Nontrivial B] (hφ : IsOptimal R 𝒪 φ)
    (hcent : ∀ b : B, (∀ x : K, b * φ x = φ x * b) → ∃ y : K, φ y = b)
    {I : (FractionalIdeal R⁰ K)ˣ} {u : Bˣ} (hu : u ∈ 𝒪.toSubmonoid.units)
    (h : Acts 𝒪 I φ (conj u φ)) :
    ∃ (y : K) (hy : y ≠ 0), I = spanUnit y hy := by
  obtain ⟨α, hα, he⟩ := h
  obtain ⟨y, hy⟩ := hcent ((u⁻¹ * α : Bˣ) : B) (by
    intro x
    have hx := congrArg (fun f : K →+* B => f x) he
    simp only [conj_apply] at hx
    have hx' : (u : B) * φ x * ↑u⁻¹ * α = α * φ x := by
      rw [hx, mul_assoc, Units.inv_mul, mul_one]
    calc ((u⁻¹ * α : Bˣ) : B) * φ x = ↑u⁻¹ * (α * φ x) := by rw [Units.val_mul, mul_assoc]
      _ = ↑u⁻¹ * ((u : B) * φ x * ↑u⁻¹ * α) := by rw [hx']
      _ = φ x * ((u⁻¹ * α : Bˣ) : B) := by
        rw [Units.val_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul,
          mul_assoc])
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact (u⁻¹ * α).ne_zero hy.symm
  refine ⟨y, hy0, eq_of_om_mul_imU_eq hφ _ _ ?_⟩
  rw [hα, om_mul_imU_spanUnit hφ, hy]
  have : (α : B) = (u : B) * ((u⁻¹ * α : Bˣ) : B) := by
    rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  rw [this, ← mul_span_mul_span, om_mul_span_unit hu]

end Ideals

section Action

variable {R K B : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring B] {𝒪 : Subalgebra ℤ B}

variable (R K 𝒪) in
/-- The optimal embeddings of `R` into `𝒪`. -/
def Emb : Type _ := {φ : K →+* B // IsOptimal R 𝒪 φ}

/-- `φ ≈ ψ` when `ψ = uφu⁻¹` for a unit `u` of `𝒪`. -/
instance embSetoid : Setoid (Emb R K 𝒪) where
  r φ ψ := ∃ u ∈ 𝒪.toSubmonoid.units, ψ.1 = conj u φ.1
  iseqv := {
    refl := fun φ => ⟨1, one_mem _, (conj_one _).symm⟩
    symm := by
      rintro φ ψ ⟨u, hu, h⟩
      exact ⟨u⁻¹, inv_mem hu, by rw [h, ← conj_mul, inv_mul_cancel, conj_one]⟩
    trans := by
      rintro φ ψ χ ⟨u, hu, h⟩ ⟨v, hv, h'⟩
      exact ⟨v * u, mul_mem hv hu, by rw [h', h, conj_mul]⟩ }

theorem emb_equiv_iff {φ ψ : Emb R K 𝒪} :
    φ ≈ ψ ↔ ∃ u ∈ 𝒪.toSubmonoid.units, ψ.1 = conj u φ.1 := Iff.rfl

variable (R K 𝒪) in
/-- `Emb(R, 𝒪)/𝒪ˣ`. -/
abbrev EmbClass : Type _ := Quotient (embSetoid (R := R) (K := K) (𝒪 := 𝒪))

variable [Nontrivial B] [hcn : Fact (ClassNumberOne 𝒪)]

/-- A chosen value of `[𝔞]φ`. -/
noncomputable def act (I : (FractionalIdeal R⁰ K)ˣ) (φ : Emb R K 𝒪) : Emb R K 𝒪 :=
  ⟨conj (exists_gen hcn.out φ.2 I).choose φ.1,
    isOptimal_conj φ.2 I (exists_gen hcn.out φ.2 I).choose_spec⟩

theorem acts_act (I : (FractionalIdeal R⁰ K)ˣ) (φ : Emb R K 𝒪) : Acts 𝒪 I φ.1 (act I φ).1 :=
  ⟨_, (exists_gen hcn.out φ.2 I).choose_spec, rfl⟩

theorem act_equiv_of_acts {I : (FractionalIdeal R⁰ K)ˣ} {φ ψ : Emb R K 𝒪}
    (h : Acts 𝒪 I φ.1 ψ.1) : act I φ ≈ ψ :=
  Acts.unique (acts_act I φ) h

theorem act_congr (I : (FractionalIdeal R⁰ K)ˣ) {φ φ' : Emb R K 𝒪} (h : φ ≈ φ') :
    act I φ ≈ act I φ' := by
  obtain ⟨u, hu, hφ'⟩ := h
  have h1 : Acts 𝒪 I φ'.1 (act I φ).1 := by
    rw [hφ']
    exact (acts_act I φ).conj_left hu
  exact Setoid.symm (act_equiv_of_acts h1)

/-- **The action of the invertible fractional ideals on `Emb(R, 𝒪)/𝒪ˣ`** (class number one). -/
noncomputable instance picMulAction : MulAction (FractionalIdeal R⁰ K)ˣ (EmbClass R K 𝒪) where
  smul I := Quotient.map (act I) (fun _ _ h => act_congr I h)
  one_smul := by
    refine Quotient.ind fun φ => ?_
    exact Quotient.sound (act_equiv_of_acts (Acts.one_self φ.2))
  mul_smul I J := by
    refine Quotient.ind fun φ => ?_
    apply Quotient.sound
    have h := (acts_act J φ).mul (acts_act I (act J φ))
    rw [mul_comm] at h
    exact act_equiv_of_acts h

theorem smul_mk (I : (FractionalIdeal R⁰ K)ˣ) (φ : Emb R K 𝒪) :
    I • (⟦φ⟧ : EmbClass R K 𝒪) = ⟦act I φ⟧ := rfl

theorem smul_mk_eq_of_acts {I : (FractionalIdeal R⁰ K)ˣ} {φ ψ : Emb R K 𝒪}
    (h : Acts 𝒪 I φ.1 ψ.1) : I • (⟦φ⟧ : EmbClass R K 𝒪) = ⟦ψ⟧ :=
  Quotient.sound (act_equiv_of_acts h)

/-- **Principal ideals act trivially** on classes. -/
theorem spanUnit_smul (y : K) (hy : y ≠ 0) (c : EmbClass R K 𝒪) :
    (spanUnit y hy : (FractionalIdeal R⁰ K)ˣ) • c = c := by
  induction c using Quotient.ind with
  | _ φ =>
    have h := (Acts.one_self φ.2).spanUnit_mul y hy
    rw [mul_one] at h
    exact smul_mk_eq_of_acts h

/-- **Freeness on classes**: `[𝔞]` fixes the class of `φ` only if `𝔞` is principal, when the
centraliser of `φ(K)` is `φ(K)`. -/
theorem smul_mk_eq_self_iff (φ : Emb R K 𝒪)
    (hcent : ∀ b : B, (∀ x : K, b * φ.1 x = φ.1 x * b) → ∃ y : K, φ.1 y = b)
    (I : (FractionalIdeal R⁰ K)ˣ) :
    I • (⟦φ⟧ : EmbClass R K 𝒪) = ⟦φ⟧ ↔ ∃ (y : K) (hy : y ≠ 0), I = spanUnit y hy := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := Quotient.exact h
    have h' : Acts 𝒪 I φ.1 (conj u⁻¹ φ.1) := by
      have : (act I φ).1 = conj u⁻¹ φ.1 := by rw [he, ← conj_mul, inv_mul_cancel, conj_one]
      rw [← this]
      exact acts_act I φ
    exact Acts.principal_of_conj φ.2 hcent (inv_mem hu) h'
  · rintro ⟨y, hy, rfl⟩
    exact spanUnit_smul y hy _

end Action

end TauTrack.S73.OptimalEmbeddingsPic
