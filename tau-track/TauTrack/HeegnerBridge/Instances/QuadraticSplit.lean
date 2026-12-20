/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Index11.FieldsNeg19Neg43
public import TauTrack.HeegnerBridge.NonDegenerate

/-!
# Split primes and non-degeneracy for imaginary quadratic fields `ℚ[ω]`, `ω² = ω − m`

For a positive integer `m` with `d = 4m − 1` squarefree (so `K = QuadraticAlgebra ℚ (-m) 1` has
ring of integers `ℤ[ω]` and discriminant `-d`) and a prime `N` dividing `r² − r + m` with
`N ∤ 2r − 1`, this module constructs:

* `splitHeegnerPrime`: the `HeegnerPrime K N` with `𝔫 = (N, ω − r)` and `𝔫' = (N, ω + r − 1)`,
  satisfying `𝔫 * 𝔫' = (N)` and `𝔫 ≠ 𝔫'`;
* `cls_ne_cls'_one_of_no_norm_sol`: non-degeneracy `H.cls 1 ≠ H.cls' 1` at conductor `1` whenever
  the norm equation `w² + (4m − 1) v² = 4 N²` has no integer solution with `v ≥ 1`;
* Concrete instances for Round 2:
  - `Kneg31 = ℚ(√−31)` (`m = 8`, `D = −31`, `N = 19`, `r = 6`, `heegnerPrime19Neg31`),
  - `Kneg47 = ℚ(√−47)` (`m = 12`, `D = −47`, `N = 17`, `r = 8`, `heegnerPrime17Neg47`),
  together with `finrank`, `IsGalois`, `IsTotallyComplex`, `discr`, `hmul`, `hne`, and `hnd1`.
-/

@[expose] public section

open NumberField QuadraticAlgebra
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Index11 TauTrack.HeegnerBridge

noncomputable section

namespace TauTrack.HeegnerBridge.Instances

/-! ## Generic split-prime Heegner data on `QuadraticAlgebra ℚ (-m) 1` -/

section Generic

/-- `ω` as an element of `𝓞 (QuadraticAlgebra ℚ (-m) 1)`. -/
def omegaInt (m : ℤ) [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)] :
    𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1) :=
  ⟨QuadraticAlgebra.omega, by
    have h := isIntegral_mk_int (a := (-m : ℚ)) (m := m) rfl 0 1
    rwa [show (⟨((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)⟩ : QuadraticAlgebra ℚ (-m : ℚ) 1) =
        QuadraticAlgebra.omega by ext <;> simp] at h⟩

theorem omegaInt_sq (m : ℤ) [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)] :
    omegaInt m ^ 2 = omegaInt m - (m : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) := by
  apply RingOfIntegers.ext
  change (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-m : ℚ) 1) ^ 2 =
    QuadraticAlgebra.omega - (m : QuadraticAlgebra ℚ (-m : ℚ) 1)
  rw [sq, omega_mul_omega_eq_mk]
  ext <;> simp

/-- Coordinates of any algebraic integer in `QuadraticAlgebra ℚ (-m) 1` when `4m − 1` is squarefree. -/
theorem exists_int_coords_ringOfIntegers {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    (hsf : Squarefree (4 * m - 1)) (z : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) :
    ∃ u v : ℤ, z = (u : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) +
      (v : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) * omegaInt m := by
  obtain ⟨u, v, huv⟩ := exists_int_coords_of_isIntegral (a := (-m : ℚ)) (m := m) rfl hsf z.2
  refine ⟨u, v, RingOfIntegers.ext ?_⟩
  have hω : algebraMap (𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1))
      (QuadraticAlgebra ℚ (-m : ℚ) 1) (omegaInt m) = ω := rfl
  simp only [map_add, map_mul, map_intCast, hω]
  refine huv.trans ?_
  ext <;> simp

theorem int_coords_unique {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    {u₁ v₁ u₂ v₂ : ℤ}
    (h : (u₁ : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) +
          (v₁ : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) * omegaInt m =
        (u₂ : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) +
          (v₂ : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) * omegaInt m) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hK := congrArg (algebraMap (𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1))
    (QuadraticAlgebra ℚ (-m : ℚ) 1)) h
  simp only [map_add, map_mul, map_intCast] at hK
  have hre := congrArg QuadraticAlgebra.re hK
  have him := congrArg QuadraticAlgebra.im hK
  have hω : algebraMap (𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1))
      (QuadraticAlgebra ℚ (-m : ℚ) 1) (omegaInt m) = ω := rfl
  simp only [hω, re_add, re_mul, re_intCast, im_add, im_mul,
    im_intCast, re_omega, im_omega, mul_zero, add_zero, zero_add, mul_one] at hre him
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

/-- Evaluation ring hom `𝓞 (QuadraticAlgebra ℚ (-m) 1) →+* ZMod N` sending `ω ↦ r` when
`N ∣ r² − r + m`. -/
def evalModHom {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    (hsf : Squarefree (4 * m - 1)) {N : ℕ} {r : ℤ}
    (hr : (N : ℤ) ∣ r ^ 2 - r + m) :
    𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1) →+* ZMod N := by
  let f : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1) → ZMod N := fun z ↦
    let h := exists_int_coords_ringOfIntegers hsf z
    (h.choose : ZMod N) + (h.choose_spec.choose : ZMod N) * (r : ZMod N)
  have hf_eq : ∀ u v : ℤ,
      f ((u : 𝓞 _) + (v : 𝓞 _) * omegaInt m) = (u : ZMod N) + (v : ZMod N) * (r : ZMod N) := by
    intro u v
    dsimp only [f]
    have hspec := (exists_int_coords_ringOfIntegers hsf ((u : 𝓞 _) + (v : 𝓞 _) * omegaInt m)).choose_spec.choose_spec
    obtain ⟨hu, hv⟩ := int_coords_unique hspec
    rw [← hv, ← hu]
  have hr_mod : (r : ZMod N) * (r : ZMod N) = (r : ZMod N) - (m : ZMod N) := by
    have h0 : ((r ^ 2 - r + m : ℤ) : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
    push_cast at h0
    linear_combination h0
  refine
    { toFun := f
      map_one' := by
        have h1 : (1 : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) = (1 : ℤ) + (0 : ℤ) * omegaInt m := by
          simp
        rw [h1, hf_eq]; simp
      map_zero' := by
        have h0 : (0 : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) = (0 : ℤ) + (0 : ℤ) * omegaInt m := by
          simp
        rw [h0, hf_eq]; simp
      map_add' := fun x y ↦ by
        obtain ⟨u₁, v₁, rfl⟩ := exists_int_coords_ringOfIntegers hsf x
        obtain ⟨u₂, v₂, rfl⟩ := exists_int_coords_ringOfIntegers hsf y
        have hadd : ((u₁ : 𝓞 _) + (v₁ : 𝓞 _) * omegaInt m) + ((u₂ : 𝓞 _) + (v₂ : 𝓞 _) * omegaInt m) =
            ((u₁ + u₂ : ℤ) : 𝓞 _) + ((v₁ + v₂ : ℤ) : 𝓞 _) * omegaInt m := by
          push_cast; ring
        rw [hadd, hf_eq, hf_eq, hf_eq]
        push_cast; ring
      map_mul' := fun x y ↦ by
        obtain ⟨u₁, v₁, rfl⟩ := exists_int_coords_ringOfIntegers hsf x
        obtain ⟨u₂, v₂, rfl⟩ := exists_int_coords_ringOfIntegers hsf y
        set O := 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)
        have hmul : ((u₁ : O) + (v₁ : O) * omegaInt m) * ((u₂ : O) + (v₂ : O) * omegaInt m) =
            ((u₁ * u₂ - m * v₁ * v₂ : ℤ) : O) +
              ((u₁ * v₂ + v₁ * u₂ + v₁ * v₂ : ℤ) : O) * omegaInt m := by
          have hsq := omegaInt_sq m
          push_cast
          linear_combination (v₁ : O) * (v₂ : O) * hsq
        rw [hmul, hf_eq, hf_eq, hf_eq]
        push_cast
        linear_combination -(v₁ : ZMod N) * (v₂ : ZMod N) * hr_mod }

theorem evalModHom_apply {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    (hsf : Squarefree (4 * m - 1)) {N : ℕ} {r : ℤ} (hr : (N : ℤ) ∣ r ^ 2 - r + m) (u v : ℤ) :
    evalModHom hsf hr ((u : 𝓞 _) + (v : 𝓞 _) * omegaInt m) =
      (u : ZMod N) + (v : ZMod N) * (r : ZMod N) := by
  change (let h := exists_int_coords_ringOfIntegers hsf ((u : 𝓞 _) + (v : 𝓞 _) * omegaInt m);
    (h.choose : ZMod N) + (h.choose_spec.choose : ZMod N) * (r : ZMod N)) = _
  dsimp only
  have hspec := (exists_int_coords_ringOfIntegers hsf ((u : 𝓞 _) + (v : 𝓞 _) * omegaInt m)).choose_spec.choose_spec
  obtain ⟨hu, hv⟩ := int_coords_unique hspec
  rw [← hv, ← hu]

/-- The first split ideal `𝔫 = (N, ω − r)` in `𝓞 (QuadraticAlgebra ℚ (-m) 1)`. -/
def splitIdeal {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)] (N : ℕ) (r : ℤ) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) :=
  Ideal.span {(N : 𝓞 _), omegaInt m - (r : 𝓞 _)}

/-- The conjugate split ideal `𝔫' = (N, ω + r − 1)` in `𝓞 (QuadraticAlgebra ℚ (-m) 1)`. -/
def splitIdeal' {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)] (N : ℕ) (r : ℤ) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) :=
  Ideal.span {(N : 𝓞 _), omegaInt m + ((r - 1 : ℤ) : 𝓞 _)}

theorem splitIdeal_mul_splitIdeal' {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    {N : ℕ} (hN : N.Prime) {r : ℤ} (hr : (N : ℤ) ∣ r ^ 2 - r + m)
    (hndvd : ¬ (N : ℤ) ∣ 2 * r - 1) :
    splitIdeal (m := m) N r * splitIdeal' (m := m) N r = Ideal.span {(N : 𝓞 _)} := by
  set O := 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)
  have hprod : (omegaInt m - (r : O)) * (omegaInt m + ((r - 1 : ℤ) : O)) =
      -((r ^ 2 - r + m : ℤ) : O) := by
    have hsq := omegaInt_sq m
    push_cast
    linear_combination hsq
  apply le_antisymm
  · rw [splitIdeal, splitIdeal', Ideal.span_mul_span]
    rw [Ideal.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · dsimp only
      rw [hprod]
      obtain ⟨k, hk⟩ := hr
      have hkO : -((r ^ 2 - r + m : ℤ) : O) = (-k : O) * (N : O) := by
        rw [hk]; push_cast; ring
      rw [hkO]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem]
    have hcop : IsCoprime (N : ℤ) (2 * r - 1) :=
      (Nat.prime_iff_prime_int.mp hN).coprime_iff_not_dvd.mpr hndvd
    obtain ⟨a, b, hab⟩ := hcop
    have hNN : (N : O) * (N : O) ∈ splitIdeal (m := m) N r * splitIdeal' (m := m) N r :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hN1 : (N : O) * (omegaInt m + ((r - 1 : ℤ) : O)) ∈
        splitIdeal (m := m) N r * splitIdeal' (m := m) N r :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hN2 : (omegaInt m - (r : O)) * (N : O) ∈
        splitIdeal (m := m) N r * splitIdeal' (m := m) N r :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hdiff : (N : O) * ((2 * r - 1 : ℤ) : O) ∈
        splitIdeal (m := m) N r * splitIdeal' (m := m) N r := by
      have heq : (N : O) * ((2 * r - 1 : ℤ) : O) =
          (N : O) * (omegaInt m + ((r - 1 : ℤ) : O)) - (omegaInt m - (r : O)) * (N : O) := by
        push_cast; ring
      rw [heq]
      exact Ideal.sub_mem _ hN1 hN2
    have hN_eq : (N : O) = (a : O) * ((N : O) * (N : O)) +
        (b : O) * ((N : O) * ((2 * r - 1 : ℤ) : O)) := by
      have h1 : ((a * N + b * (2 * r - 1) : ℤ) : O) = (1 : O) := by rw [hab]; simp
      push_cast at h1 ⊢
      linear_combination (N : O) * h1.symm
    rw [hN_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hNN) (Ideal.mul_mem_left _ _ hdiff)

theorem splitIdeal_ne_top {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    (hsf : Squarefree (4 * m - 1)) {N : ℕ} (hN : N.Prime) {r : ℤ}
    (hr : (N : ℤ) ∣ r ^ 2 - r + m) :
    splitIdeal (m := m) N r ≠ ⊤ := by
  have : Fact (1 < N) := ⟨hN.one_lt⟩
  let φ := evalModHom (m := m) hsf hr
  have hle : splitIdeal (m := m) N r ≤ RingHom.ker φ := by
    rw [splitIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · change φ (N : 𝓞 _) = 0
      rw [map_natCast, ZMod.natCast_self]
    · change φ (omegaInt m - (r : 𝓞 _)) = 0
      have h1 : omegaInt m - (r : 𝓞 _) = ((-r : ℤ) : 𝓞 _) + ((1 : ℤ) : 𝓞 _) * omegaInt m := by
        push_cast; ring
      rw [h1, evalModHom_apply]
      simp
  intro htop
  have h1 : (1 : 𝓞 _) ∈ RingHom.ker φ := hle (htop.symm ▸ Submodule.mem_top)
  change φ 1 = 0 at h1
  rw [map_one] at h1
  exact one_ne_zero h1

theorem splitIdeal'_ne_top {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    (hsf : Squarefree (4 * m - 1)) {N : ℕ} (hN : N.Prime) {r : ℤ}
    (hr : (N : ℤ) ∣ r ^ 2 - r + m) :
    splitIdeal' (m := m) N r ≠ ⊤ := by
  have hr' : (N : ℤ) ∣ (1 - r) ^ 2 - (1 - r) + m := by
    have : (1 - r) ^ 2 - (1 - r) + m = r ^ 2 - r + m := by ring
    rwa [this]
  have : Fact (1 < N) := ⟨hN.one_lt⟩
  let φ := evalModHom (m := m) hsf hr'
  have hle : splitIdeal' (m := m) N r ≤ RingHom.ker φ := by
    rw [splitIdeal', Ideal.span_le]
    rintro x (rfl | rfl)
    · change φ (N : 𝓞 _) = 0
      rw [map_natCast, ZMod.natCast_self]
    · change φ (omegaInt m + ((r - 1 : ℤ) : 𝓞 _)) = 0
      have h1 : omegaInt m + ((r - 1 : ℤ) : 𝓞 _) =
          ((r - 1 : ℤ) : 𝓞 _) + ((1 : ℤ) : 𝓞 _) * omegaInt m := by
        push_cast; ring
      rw [h1, evalModHom_apply]
      push_cast; ring
  intro htop
  have h1 : (1 : 𝓞 _) ∈ RingHom.ker φ := hle (htop.symm ▸ Submodule.mem_top)
  change φ 1 = 0 at h1
  rw [map_one] at h1
  exact one_ne_zero h1

theorem splitIdeal_ne_splitIdeal' {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    (hsf : Squarefree (4 * m - 1)) {N : ℕ} (_hN : N.Prime) {r : ℤ}
    (hr : (N : ℤ) ∣ r ^ 2 - r + m) (hndvd : ¬ (N : ℤ) ∣ 2 * r - 1) :
    splitIdeal (m := m) N r ≠ splitIdeal' (m := m) N r := by
  let φ := evalModHom (m := m) hsf hr
  have hle : splitIdeal (m := m) N r ≤ RingHom.ker φ := by
    rw [splitIdeal, Ideal.span_le]
    rintro x (rfl | rfl)
    · change φ (N : 𝓞 _) = 0
      rw [map_natCast, ZMod.natCast_self]
    · change φ (omegaInt m - (r : 𝓞 _)) = 0
      have h1 : omegaInt m - (r : 𝓞 _) = ((-r : ℤ) : 𝓞 _) + ((1 : ℤ) : 𝓞 _) * omegaInt m := by
        push_cast; ring
      rw [h1, evalModHom_apply]
      simp
  intro heq
  have hmem : omegaInt m + ((r - 1 : ℤ) : 𝓞 _) ∈ splitIdeal (m := m) N r :=
    heq.symm ▸ Ideal.subset_span (by simp)
  have h0 : φ (omegaInt m + ((r - 1 : ℤ) : 𝓞 _)) = 0 := hle hmem
  have h1 : omegaInt m + ((r - 1 : ℤ) : 𝓞 _) =
      ((r - 1 : ℤ) : 𝓞 _) + ((1 : ℤ) : 𝓞 _) * omegaInt m := by
    push_cast; ring
  rw [h1, evalModHom_apply] at h0
  have h2 : ((2 * r - 1 : ℤ) : ZMod N) = 0 := by push_cast at h0 ⊢; linear_combination h0
  exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2)

theorem absNorm_splitIdeal_and_splitIdeal' {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    (hsf : Squarefree (4 * m - 1)) {N : ℕ} (hN : N.Prime) {r : ℤ}
    (hr : (N : ℤ) ∣ r ^ 2 - r + m) (hndvd : ¬ (N : ℤ) ∣ 2 * r - 1) :
    Ideal.absNorm (splitIdeal (m := m) N r) = N ∧ Ideal.absNorm (splitIdeal' (m := m) N r) = N := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (-m : ℚ) 1) = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two ℚ _
  have hprod_norm : Ideal.absNorm (splitIdeal (m := m) N r) *
      Ideal.absNorm (splitIdeal' (m := m) N r) = N ^ 2 := by
    rw [← map_mul, splitIdeal_mul_splitIdeal' hN hr hndvd, Ideal.absNorm_span_singleton]
    have hcast : (N : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) =
        algebraMap ℤ (𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) (N : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis _),
      ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hK]
    simp [Int.natAbs_pow]
  have h1_ne : Ideal.absNorm (splitIdeal (m := m) N r) ≠ 1 := fun h1 ↦
    splitIdeal_ne_top hsf hN hr (Ideal.absNorm_eq_one_iff.mp h1)
  have h2_ne : Ideal.absNorm (splitIdeal' (m := m) N r) ≠ 1 := fun h1 ↦
    splitIdeal'_ne_top hsf hN hr (Ideal.absNorm_eq_one_iff.mp h1)
  have hdvd : Ideal.absNorm (splitIdeal (m := m) N r) ∣ N ^ 2 := ⟨_, hprod_norm.symm⟩
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hN).mp hdvd
  have hk1 : k = 1 := by
    interval_cases k
    · simp at hk_eq; exact absurd hk_eq (splitIdeal_ne_top hsf hN hr)
    · rfl
    · rw [hk_eq] at hprod_norm
      have : Ideal.absNorm (splitIdeal' (m := m) N r) = 1 := by
        have hpos : 0 < N ^ 2 := pow_pos hN.pos 2
        nlinarith
      exact absurd this h2_ne
  have ha1 : Ideal.absNorm (splitIdeal (m := m) N r) = N := by simpa [hk1] using hk_eq
  have ha2 : Ideal.absNorm (splitIdeal' (m := m) N r) = N := by
    rw [ha1, sq] at hprod_norm
    exact Nat.eq_of_mul_eq_mul_left hN.pos hprod_norm
  exact ⟨ha1, ha2⟩

/-- The `HeegnerPrime` for a split prime `N` in `K = QuadraticAlgebra ℚ (-m) 1`. -/
def splitHeegnerPrime {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)]
    (hsf : Squarefree (4 * m - 1)) {N : ℕ} (hN : N.Prime) {r : ℤ}
    (hr : (N : ℤ) ∣ r ^ 2 - r + m) (hndvd : ¬ (N : ℤ) ∣ 2 * r - 1) :
    HeegnerPrime (QuadraticAlgebra ℚ (-m : ℚ) 1) N :=
  ⟨splitIdeal (m := m) N r, splitIdeal' (m := m) N r,
    (absNorm_splitIdeal_and_splitIdeal' hsf hN hr hndvd).1,
    (absNorm_splitIdeal_and_splitIdeal' hsf hN hr hndvd).2⟩

theorem norm_int_coords {m : ℤ} [Fact (∀ r : ℚ, r ^ 2 ≠ (-m : ℚ) + 1 * r)] (u v : ℤ) :
    Algebra.norm ℤ ((u : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) +
        (v : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) * omegaInt m) =
      u ^ 2 + u * v + m * v ^ 2 := by
  have hQ : ((Algebra.norm ℤ ((u : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) +
      (v : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) * omegaInt m) : ℤ) : ℚ) =
      ((u ^ 2 + u * v + m * v ^ 2 : ℤ) : ℚ) := by
    rw [Algebra.coe_norm_int]
    set z : QuadraticAlgebra ℚ (-m : ℚ) 1 := ⟨(u : ℚ), (v : ℚ)⟩
    have hz : (((u : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) +
        (v : 𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) * omegaInt m :
          𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1)) : QuadraticAlgebra ℚ (-m : ℚ) 1) = z := by
      have hω : algebraMap (𝓞 (QuadraticAlgebra ℚ (-m : ℚ) 1))
          (QuadraticAlgebra ℚ (-m : ℚ) 1) (omegaInt m) = ω := rfl
      simp only [map_add, map_mul, map_intCast, hω]
      ext <;> simp [z]
    rw [hz, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
    simp only [z]
    push_cast
    ring
  exact_mod_cast hQ

/-- **Non-degeneracy at conductor 1 (`hnd1`)** from a finite norm-equation check:
if `w² + (4m − 1) v² = 4 N²` has no natural-number solution with `1 ≤ v`, then the classes of
`H.𝔫` and `H.𝔫'` in `Pic(O₁)` are distinct. -/
theorem cls_ne_cls'_one_of_no_norm_sol {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {N : ℕ} [Fact N.Prime]
    (H : HeegnerPrime K N)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
    (hne : H.𝔫 ≠ H.𝔫')
    (hN1 : ¬ N ∣ 1)
    {m : ℤ} (hm : 0 < 4 * m - 1) (ωK : 𝓞 K)
    (hcoords : ∀ α : 𝓞 K, ∃ u v : ℤ,
      α = (u : 𝓞 K) + (v : 𝓞 K) * ωK ∧ Algebra.norm ℤ α = u ^ 2 + u * v + m * v ^ 2)
    (hno : ∀ w v : ℕ, 1 ≤ v → w ^ 2 + (4 * m - 1).toNat * v ^ 2 ≠ 4 * N ^ 2) :
    H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1 := by
  have hN : N.Prime := Fact.out
  intro hcc
  have h1 := H.cls_mul_cls' hK 1 hmul hN1
  rw [← hcc, HeegnerPrime.cls, ← map_mul, (intAddMulOrder K 1).picClass_eq_one_iff] at h1
  obtain ⟨α, _, hspan⟩ := h1
  change H.𝔫 * H.𝔫 = Ideal.span {α} at hspan
  have hnorm : (Algebra.norm ℤ α).natAbs = N * N := by
    rw [← Ideal.absNorm_span_singleton, ← hspan, map_mul, H.absNorm_𝔫]
  obtain ⟨u, v, rfl, hval⟩ := hcoords α
  rw [hval] at hnorm
  have hpos_norm : 0 ≤ u ^ 2 + u * v + m * v ^ 2 := by
    have : 4 * (u ^ 2 + u * v + m * v ^ 2) = (2 * u + v) ^ 2 + (4 * m - 1) * v ^ 2 := by ring
    nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
  have hnormZ : u ^ 2 + u * v + m * v ^ 2 = (N : ℤ) ^ 2 := by
    have := Int.natAbs_of_nonneg hpos_norm
    have h2 : ((u ^ 2 + u * v + m * v ^ 2).natAbs : ℤ) = (N : ℤ) ^ 2 := by
      rw [hnorm]; push_cast; ring
    linarith
  by_cases hv : v = 0
  · subst hv
    have hu2 : u ^ 2 = (N : ℤ) ^ 2 := by linarith
    have huN : u.natAbs = N := by
      have h1 : ((u.natAbs * u.natAbs : ℕ) : ℤ) = ((N * N : ℕ) : ℤ) := by
        push_cast
        have hsq : |u| ^ 2 = (N : ℤ) ^ 2 := by rw [sq_abs]; exact hu2
        linarith [sq |u|, sq (N : ℤ)]
      exact Nat.mul_self_inj.mp (by exact_mod_cast h1)
    have hspanN : Ideal.span {(u : 𝓞 K) + (0 : ℤ) * ωK} = Ideal.span {(N : 𝓞 K)} := by
      simp only [Int.cast_zero, zero_mul, add_zero]
      rcases Int.natAbs_eq u with h | h
      · rw [h, huN]; simp
      · rw [h, huN]; simp [Ideal.span_singleton_neg]
    rw [hspanN, ← hmul] at hspan
    have h𝔫0 : H.𝔫 ≠ 0 := fun h ↦ by
      have := H.absNorm_𝔫
      rw [h, Submodule.zero_eq_bot, Ideal.absNorm_bot] at this
      exact hN.ne_zero this.symm
    exact hne (mul_left_cancel₀ h𝔫0 hspan)
  · have h4 : (2 * u + v) ^ 2 + (4 * m - 1) * v ^ 2 = 4 * (N : ℤ) ^ 2 := by linarith
    have hnat : (2 * u + v).natAbs ^ 2 + (4 * m - 1).toNat * v.natAbs ^ 2 = 4 * N ^ 2 := by
      have hcast : (((2 * u + v).natAbs ^ 2 + (4 * m - 1).toNat * v.natAbs ^ 2 : ℕ) : ℤ) =
          (4 * (N : ℤ) ^ 2) := by
        push_cast
        rw [sq_abs, sq_abs, Int.toNat_of_nonneg hm.le]
        exact h4
      exact_mod_cast hcast
    exact hno (2 * u + v).natAbs v.natAbs (Int.natAbs_pos.mpr hv) hnat

end Generic

/-! ## Concrete field `Kneg31 = ℚ(√−31)` for level `19` (`19a1`) -/

/-- The imaginary quadratic field `ℚ(√−31)` as `QuadraticAlgebra ℚ (-8) 1` (`ω² = ω − 8`). -/
abbrev Kneg31 : Type := QuadraticAlgebra ℚ (-8) 1

instance fact_neg31 : Fact (∀ r : ℚ, r ^ 2 ≠ (-8 : ℚ) + 1 * r) :=
  fact_of_one_add_four_mul_neg (by norm_num)

theorem finrank_Kneg31 : Module.finrank ℚ Kneg31 = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ Kneg31

instance isGalois_Kneg31 : IsGalois ℚ Kneg31 :=
  isGalois_quadraticAlgebra_one (d := -31) (by norm_num) (by norm_num)

instance isTotallyComplex_Kneg31 : NumberField.IsTotallyComplex Kneg31 :=
  isTotallyComplex_quadraticAlgebra_one (d := -31) (by norm_num) (by norm_num)

theorem discr_Kneg31 : NumberField.discr Kneg31 = -31 :=
  discr_quadraticAlgebra_one (d := -31) (by norm_num) (by norm_num)
    (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree (by norm_num)

theorem discr_Kneg31_ne : NumberField.discr Kneg31 ≠ -4 ∧ NumberField.discr Kneg31 ≠ -3 := by
  rw [discr_Kneg31]; decide

theorem squarefree_31 : Squarefree (4 * (8 : ℤ) - 1) :=
  (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree

/-- The Heegner prime above `19` in `Kneg31 = ℚ(√−31)`: `𝔫 = (19, ω − 6)`, `𝔫' = (19, ω + 5)`. -/
def heegnerPrime19Neg31 : HeegnerPrime Kneg31 19 :=
  splitHeegnerPrime (m := 8) squarefree_31 (by norm_num : Nat.Prime 19)
    (r := 6) (by decide) (by decide)

theorem heegnerPrime19Neg31_mul :
    heegnerPrime19Neg31.𝔫 * heegnerPrime19Neg31.𝔫' = Ideal.span {(19 : 𝓞 Kneg31)} :=
  splitIdeal_mul_splitIdeal' (m := 8) (by norm_num : Nat.Prime 19) (r := 6) (by decide) (by decide)

theorem not_19_dvd_one : ¬ (19 : ℕ) ∣ 1 := by decide

private theorem no_norm_sol_31_19 : ∀ w v : ℕ, 1 ≤ v → w ^ 2 + 31 * v ^ 2 ≠ 4 * 19 ^ 2 := by
  intro w v hv h
  have hv_le : v ≤ 6 := by nlinarith
  have hw_le : w ≤ 38 := by nlinarith
  have hcheck : ∀ a ∈ Finset.range 39, ∀ b ∈ Finset.Icc 1 6, a ^ 2 + 31 * b ^ 2 ≠ 4 * 19 ^ 2 := by
    decide
  exact hcheck w (Finset.mem_range.mpr (by omega)) v (Finset.mem_Icc.mpr ⟨hv, hv_le⟩) h

theorem heegnerPrime19Neg31_cls_ne_one :
    letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    heegnerPrime19Neg31.cls finrank_Kneg31 1 not_19_dvd_one ≠
      heegnerPrime19Neg31.cls' finrank_Kneg31 1 not_19_dvd_one := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine cls_ne_cls'_one_of_no_norm_sol finrank_Kneg31 heegnerPrime19Neg31
    heegnerPrime19Neg31_mul
    (splitIdeal_ne_splitIdeal' (m := 8) squarefree_31 (by norm_num : Nat.Prime 19)
      (r := 6) (by decide) (by decide))
    not_19_dvd_one (m := 8) (by norm_num) (omegaInt 8) (fun α ↦ ?_) no_norm_sol_31_19
  obtain ⟨u, v, rfl⟩ := exists_int_coords_ringOfIntegers (m := 8) squarefree_31 α
  exact ⟨u, v, rfl, norm_int_coords (m := 8) u v⟩

/-! ## Concrete field `Kneg47 = ℚ(√−47)` for level `17` (`17a1`) -/

/-- The imaginary quadratic field `ℚ(√−47)` as `QuadraticAlgebra ℚ (-12) 1` (`ω² = ω − 12`). -/
abbrev Kneg47 : Type := QuadraticAlgebra ℚ (-12) 1

instance fact_neg47 : Fact (∀ r : ℚ, r ^ 2 ≠ (-12 : ℚ) + 1 * r) :=
  fact_of_one_add_four_mul_neg (by norm_num)

theorem finrank_Kneg47 : Module.finrank ℚ Kneg47 = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ Kneg47

instance isGalois_Kneg47 : IsGalois ℚ Kneg47 :=
  isGalois_quadraticAlgebra_one (d := -47) (by norm_num) (by norm_num)

instance isTotallyComplex_Kneg47 : NumberField.IsTotallyComplex Kneg47 :=
  isTotallyComplex_quadraticAlgebra_one (d := -47) (by norm_num) (by norm_num)

theorem discr_Kneg47 : NumberField.discr Kneg47 = -47 :=
  discr_quadraticAlgebra_one (d := -47) (by norm_num) (by norm_num)
    (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree (by norm_num)

theorem discr_Kneg47_ne : NumberField.discr Kneg47 ≠ -4 ∧ NumberField.discr Kneg47 ≠ -3 := by
  rw [discr_Kneg47]; decide

theorem squarefree_47 : Squarefree (4 * (12 : ℤ) - 1) :=
  (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree

/-- The Heegner prime above `17` in `Kneg47 = ℚ(√−47)`: `𝔫 = (17, ω − 8)`, `𝔫' = (17, ω + 7)`. -/
def heegnerPrime17Neg47 : HeegnerPrime Kneg47 17 :=
  splitHeegnerPrime (m := 12) squarefree_47 (by norm_num : Nat.Prime 17)
    (r := 8) (by decide) (by decide)

theorem heegnerPrime17Neg47_mul :
    heegnerPrime17Neg47.𝔫 * heegnerPrime17Neg47.𝔫' = Ideal.span {(17 : 𝓞 Kneg47)} :=
  splitIdeal_mul_splitIdeal' (m := 12) (by norm_num : Nat.Prime 17) (r := 8) (by decide) (by decide)

theorem not_17_dvd_one : ¬ (17 : ℕ) ∣ 1 := by decide

private theorem no_norm_sol_47_17 : ∀ w v : ℕ, 1 ≤ v → w ^ 2 + 47 * v ^ 2 ≠ 4 * 17 ^ 2 := by
  intro w v hv h
  have hv_le : v ≤ 4 := by nlinarith
  have hw_le : w ≤ 34 := by nlinarith
  have hcheck : ∀ a ∈ Finset.range 35, ∀ b ∈ Finset.Icc 1 4, a ^ 2 + 47 * b ^ 2 ≠ 4 * 17 ^ 2 := by
    decide
  exact hcheck w (Finset.mem_range.mpr (by omega)) v (Finset.mem_Icc.mpr ⟨hv, hv_le⟩) h

theorem heegnerPrime17Neg47_cls_ne_one :
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    heegnerPrime17Neg47.cls finrank_Kneg47 1 not_17_dvd_one ≠
      heegnerPrime17Neg47.cls' finrank_Kneg47 1 not_17_dvd_one := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine cls_ne_cls'_one_of_no_norm_sol finrank_Kneg47 heegnerPrime17Neg47
    heegnerPrime17Neg47_mul
    (splitIdeal_ne_splitIdeal' (m := 12) squarefree_47 (by norm_num : Nat.Prime 17)
      (r := 8) (by decide) (by decide))
    not_17_dvd_one (m := 12) (by norm_num) (omegaInt 12) (fun α ↦ ?_) no_norm_sol_47_17
  obtain ⟨u, v, rfl⟩ := exists_int_coords_ringOfIntegers (m := 12) squarefree_47 α
  exact ⟨u, v, rfl, norm_int_coords (m := 12) u v⟩

end TauTrack.HeegnerBridge.Instances
