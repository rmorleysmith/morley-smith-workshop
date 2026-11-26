module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import Mathlib.Tactic

/-!
# The Tamagawa product of 11a1 is its factor at 11

`E : y² + y = x³ − x² − 10x − 20` over `ℚ` (TauCeti's `curve11a2`). TauCeti's `tamagawaProduct` is the product of the
local Tamagawa numbers `c_v`, each computed over the completion `ℚ_v`.

* `exists_integer_adicCompletion`: an integer is integral in every completion `ℚ_v`.
* `tamagawaNumberAt_curve11a2_of_notMem`: **`c_v = 1` at every prime `v` not containing 11**: the equation is
  integral over `ℤ_v` and its discriminant `−11⁵` is a unit there, so the reduction is good.
* `primeEleven`, `eq_primeEleven_of_mem`: the prime `(11)` of `ℤ`, the only one containing 11.
* `tamagawaProduct_curve11a2`: **`∏_v c_v = c₁₁`**.

That `c₁₁ = 5` over `ℚ₁₁` is not proved here (TauCeti has the local index 5 of Tate's algorithm over any discrete
valuation ring in which 11 is a uniformiser). S48 stage 12(c) (`docs/S48-PROGRESS.md`).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.WorkedExamples
open scoped WithZero

namespace TauTrack.S48

/-- The algebra structure `ℚ → ℚ_v` of the completion, preferred here over the generic `ℚ`-algebra structure of a
field of characteristic zero: TauCeti's statements are written with it. -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion (v : HeightOneSpectrum ℤ) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

/-- An integer is integral in every completion `ℚ_v`. -/
theorem exists_integer_adicCompletion (v : HeightOneSpectrum ℤ) (n : ℤ) :
    ∃ y : 𝒪[v.adicCompletion ℚ],
      algebraMap 𝒪[v.adicCompletion ℚ] (v.adicCompletion ℚ) y =
        algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ) := by
  refine ⟨⟨algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ), ?_⟩, rfl⟩
  rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
  simp

/-- **`c_p = 1` for `p ≠ 11`**: 11a1 has good reduction at every prime `v` not containing 11. -/
theorem tamagawaNumberAt_curve11a2_of_notMem (v : HeightOneSpectrum ℤ) (hv : (11 : ℤ) ∉ v.asIdeal) :
    (curve11a2.baseChange ℚ).tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ] ((curve11a2.baseChange ℚ).baseChange (v.adicCompletion ℚ)) :=
    isIntegral_of_exists_lift _ (by simp)
      (by simpa using exists_integer_adicCompletion v (-1))
      (by simp)
      (by simpa using exists_integer_adicCompletion v (-10))
      (by simpa using exists_integer_adicCompletion v (-20))
  have hΔ' : v.valuation ℚ (curve11a2.baseChange ℚ).Δ = 1 := by
    have h1 : (curve11a2.baseChange ℚ).Δ = algebraMap ℤ ℚ (-11 ^ 5) := by
      rw [WeierstrassCurve.baseChange, map_Δ, Δ_curve11a2]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    have hp : v.asIdeal.IsPrime := v.isPrime
    rw [neg_mem_iff] at h
    exact hv (hp.mem_of_pow_mem 5 h)
  have hE : (integralModel 𝒪[v.adicCompletion ℚ]
      ((curve11a2.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic := by
    rw [isElliptic_iff]
    exact (isUnit_integer_adicCompletion_iff_valuation_eq_one ℤ v
      (by rw [integralModel_Δ_eq, WeierstrassCurve.baseChange, map_Δ])).mpr hΔ'
  have : ((curve11a2.baseChange ℚ).baseChange (v.adicCompletion ℚ)).HasGoodReduction
      𝒪[v.adicCompletion ℚ] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 ((isElliptic_iff _).1 hE)
  exact (curve11a2.baseChange ℚ).tamagawaNumberAt_eq_one_of_hasGoodReduction v

/-- **The prime `(11)` of `ℤ`.** -/
noncomputable def primeEleven : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 11)))

theorem primeEleven_asIdeal : primeEleven.asIdeal = Ideal.span {(11 : ℤ)} :=
  rfl

/-- `(11)` is the only prime of `ℤ` containing 11. -/
theorem eq_primeEleven_of_mem (v : HeightOneSpectrum ℤ) (hv : (11 : ℤ) ∈ v.asIdeal) :
    v = primeEleven := by
  apply HeightOneSpectrum.ext
  have hle : primeEleven.asIdeal ≤ v.asIdeal := by
    rw [primeEleven_asIdeal, Ideal.span_singleton_le_iff_mem]
    exact hv
  exact (primeEleven.isMaximal.eq_of_le v.isPrime.ne_top hle).symm

/-- **The Tamagawa product of 11a1 is its local factor at 11.** -/
theorem tamagawaProduct_curve11a2 :
    (curve11a2.baseChange ℚ).tamagawaProduct (R := ℤ) =
      (curve11a2.baseChange ℚ).tamagawaNumberAt primeEleven := by
  rw [tamagawaProduct_eq_prod _ {primeEleven} fun v hv =>
    tamagawaNumberAt_curve11a2_of_notMem v fun h =>
      hv (Finset.mem_singleton.2 (eq_primeEleven_of_mem v h)), Finset.prod_singleton]

end TauTrack.S48
