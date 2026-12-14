import TauTrack.GrossZagier.TunnellClassesHurwitzPairs
import TauTrack.S73.OptimalEmbeddingsCount

/-!
# Tunnell's classes: the class of a pair of embeddings

For `a, c ∈ E(N)` let `[a : c] = classOf a c ∈ Cl(K)` be the class of `𝔦` with `[𝔦]φ_c = φ_a`.

* `classOf_self`, `classOf_trans`: `[c : c] = 1`, `[a : c] = [e : c]·[a : e]`;
* `classOf_neg`: `[−a : −c] = [a : c]⁻¹` (`φ_{−a} = φ_a ∘ σ`, `σ` the conjugation of `K`, and
  `𝔦̄ ∼ 𝔦⁻¹`);
* `classOf_eq_classOf_iff`: `[a : c] = [a₀ : c]` iff `φ_a = uφ_{a₀}u⁻¹` for a unit `u` of `𝒪`;
* `card_fiber_classOf`: for fixed `c`, every class is `[a : c]` for exactly `12` vectors `a`
  (the `𝒪ˣ`-orbit of `φ_{a₀}`, of size `24/#{±1}`);
* `sum_classOf`: `Σ_{a ∈ E(N)} f([a : c]) = 12·Σ_X f(X)`.
-/

open Quaternion NumberField Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.QuaternionOrders TauTrack.S73.OptimalEmbeddingsPic TauTrack.S73.HurwitzOrbits
open TauTrack.S73.HurwitzOrbitsQuadratic TauCeti.QuadraticOrder
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
open TauTrack.GrossZagier.QuadFieldConj (conjK conjOK conjIdeal conjIdeal_ne_bot mem_conjIdeal_iff
  conjOK_invol classGroup_mk0_conjIdeal)

section Field

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

variable {N : ℕ}

theorem actsI_conj_units {𝔦 : (Ideal (𝓞 𝕂))⁰} {β α : 𝕂 →+* B2} (h : ActsI 𝔦 β α) {u : B2ˣ}
    (hu : u ∈ hurwitz.toSubmonoid.units) : ActsI 𝔦 β (conj u α) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨u * g, ?_, by rw [TauTrack.S73.OptimalEmbeddingsPic.conj_mul]⟩
  rw [hg, Units.val_mul, ← mul_span_mul_span, om_mul_span_unit hu]

theorem actsI_mul {𝔦 𝔧 : (Ideal (𝓞 𝕂))⁰} {β α γ : 𝕂 →+* B2} (h : ActsI 𝔦 β α)
    (h' : ActsI 𝔧 α γ) : ActsI (𝔦 * 𝔧) β γ := by
  unfold ActsI at *
  rw [map_mul]
  exact h.mul h'

theorem classOf_spec (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N) :
    ∃ 𝔦 : (Ideal (𝓞 𝕂))⁰, ActsI 𝔦 (phiV hD hc) (phiV hD ha) ∧
      classOf hN4 hD hfund a c = ClassGroup.mk0 𝔦 := by
  refine ⟨_, (exists_actsI hN4 hD hfund ha hc).choose_spec, ?_⟩
  rw [classOf, dite_cond_eq_true (eq_true ⟨ha, hc⟩)]

theorem classOf_eq (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N)
    {𝔦 : (Ideal (𝓞 𝕂))⁰} (h : ActsI 𝔦 (phiV hD hc) (phiV hD ha)) :
    classOf hN4 hD hfund a c = ClassGroup.mk0 𝔦 := by
  have hD0 : D < 0 := by omega
  obtain ⟨𝔧, h𝔧, he⟩ := classOf_spec hN4 hD hfund ha hc
  rw [he]
  exact actsI_class_eq hD0 (isOptimal_phiV hD hfund hc) (isOptimal_phiV hD hfund ha) h𝔧 h

theorem classOf_self (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) :
    classOf hN4 hD hfund c c = 1 := by
  have h : ActsI (1 : (Ideal (𝓞 𝕂))⁰) (phiV hD hc) (phiV hD hc) := by
    unfold ActsI
    rw [map_one]
    exact Acts.one_self (isOptimal_phiV hD hfund hc)
  rw [classOf_eq hN4 hD hfund hc hc h, map_one]

/-- **`[a : c] = [e : c]·[a : e]`.** -/
theorem classOf_trans (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a c e : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N)
    (he : e ∈ vec3 N) :
    classOf hN4 hD hfund a c = classOf hN4 hD hfund e c * classOf hN4 hD hfund a e := by
  obtain ⟨𝔦, h𝔦, e𝔦⟩ := classOf_spec hN4 hD hfund he hc
  obtain ⟨𝔧, h𝔧, e𝔧⟩ := classOf_spec hN4 hD hfund ha he
  rw [classOf_eq hN4 hD hfund ha hc (actsI_mul h𝔦 h𝔧), map_mul, e𝔦, e𝔧]

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem phiV_neg (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) (x : 𝕂) :
    phiV hD (neg_mem_vec3 hc) x = phiV hD hc (conjK D x) := by
  rw [phiV_apply, phiV_apply]
  ext <;> simp [pureQ, conjK]

/-- The conjugate of a nonzero ideal. -/
noncomputable def conjNZ (𝔦 : (Ideal (𝓞 𝕂))⁰) : (Ideal (𝓞 𝕂))⁰ :=
  ⟨conjIdeal 𝔦.1, mem_nonZeroDivisors_iff_ne_zero.mpr
    (conjIdeal_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp 𝔦.2))⟩

theorem coe_conjOK (r : 𝓞 𝕂) : ((conjOK r : 𝓞 𝕂) : 𝕂) = conjK D (r : 𝕂) := rfl

theorem imU_neg_conj (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N)
    (𝔦 : (Ideal (𝓞 𝕂))⁰) :
    imU (phiV hD (neg_mem_vec3 hc)) (FractionalIdeal.mk0 𝕂 (conjNZ 𝔦)) =
      imU (phiV hD hc) (FractionalIdeal.mk0 𝕂 𝔦) := by
  ext b
  simp only [mem_imU, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨x, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨_, ⟨conjOK r, (mem_conjIdeal_iff _ r).mp hr, rfl⟩, ?_⟩
    rw [phiV_neg]
    rfl
  · rintro ⟨x, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨_, ⟨conjOK r, (mem_conjIdeal_iff _ _).mpr (by rwa [conjOK_invol]), rfl⟩, ?_⟩
    rw [phiV_neg]
    show phiV hD hc (conjK D (conjK D (r : 𝕂))) = _
    rw [QuadFieldConj.conjK_invol]

/-- **`[−a : −c] = [a : c]⁻¹`.** -/
theorem classOf_neg (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N) :
    classOf hN4 hD hfund (-a) (-c) = (classOf hN4 hD hfund a c)⁻¹ := by
  have hD0 : D < 0 := by omega
  obtain ⟨𝔦, ⟨g, hg, hgα⟩, e𝔦⟩ := classOf_spec hN4 hD hfund ha hc
  have h : ActsI (conjNZ 𝔦) (phiV hD (neg_mem_vec3 hc)) (phiV hD (neg_mem_vec3 ha)) := by
    refine ⟨g, by rw [imU_neg_conj hD hc, hg], ?_⟩
    refine RingHom.ext fun x ↦ ?_
    rw [phiV_neg hD ha, hgα, conj_apply, conj_apply, phiV_neg hD hc]
  rw [classOf_eq hN4 hD hfund (neg_mem_vec3 ha) (neg_mem_vec3 hc) h, e𝔦]
  exact classGroup_mk0_conjIdeal hD0 𝔦

theorem phiV_eq_conj_iff (hD : D = -(4 * N : ℤ)) {a a₀ : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N)
    (ha₀ : a₀ ∈ vec3 N) (u : B2ˣ) :
    phiV hD ha = conj u (phiV hD ha₀) ↔
      pureQ a.1 a.2.1 a.2.2 = u * pureQ a₀.1 a₀.2.1 a₀.2.2 * ↑u⁻¹ := by
  constructor
  · intro h
    have h1 := congrArg (fun f : 𝕂 →+* B2 ↦ f ⟨0, 1 / 2⟩) h
    simpa only [conj_apply, phiV_half] using h1
  · intro h
    refine ringHom_ext_half ?_
    rw [conj_apply, phiV_half, phiV_half, h]

/-- **`[a : c] = [a₀ : c]` iff `φ_a` and `φ_{a₀}` are conjugate under `𝒪ˣ`.** -/
theorem classOf_eq_classOf_iff (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a a₀ c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N)
    (ha₀ : a₀ ∈ vec3 N) (hc : c ∈ vec3 N) :
    classOf hN4 hD hfund a c = classOf hN4 hD hfund a₀ c ↔
      ∃ u ∈ hurwitz.toSubmonoid.units, phiV hD ha = conj u (phiV hD ha₀) := by
  obtain ⟨𝔦₀, h₀, e₀⟩ := classOf_spec hN4 hD hfund ha₀ hc
  constructor
  · intro h
    obtain ⟨𝔦, h𝔦, e𝔦⟩ := classOf_spec hN4 hD hfund ha hc
    rw [e𝔦, e₀] at h
    obtain ⟨x, hx, hxe⟩ := (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring 𝕂).mp h.symm
    have hmk : FractionalIdeal.mk0 𝕂 𝔦 = spanUnit x hx * FractionalIdeal.mk0 𝕂 𝔦₀ := by
      ext1
      rw [Units.val_mul, coe_spanUnit, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, hxe]
    have h₀' : Acts hurwitz (FractionalIdeal.mk0 𝕂 𝔦) (phiV hD hc) (phiV hD ha₀) := by
      rw [hmk]
      exact Acts.spanUnit_mul h₀ x hx
    exact Acts.unique h₀' h𝔦
  · rintro ⟨u, hu, hφ⟩
    have h' := actsI_conj_units h₀ hu
    rw [← hφ] at h'
    rw [classOf_eq hN4 hD hfund ha hc h', e₀]

end Field

end TauTrack.GrossZagier.TunnellClasses
