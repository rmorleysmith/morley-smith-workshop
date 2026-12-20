module

public import TauTrack.Szpiro.LocalCondition11
public import TauTrack.S56.Sha27ThreeSelmerKummer

/-!
# Good reduction of 11a1 and 11a3 away from 11

**Theorem.** Let `W` be an integral Weierstrass equation over `ℤ` with `Δ(W) = ±n`, and `v` a
height-one prime of `𝓞 ℚ` not containing `n`. Then the integral model of `W` over the integers of
`ℚ_v` is `W` itself and has unit discriminant (`isElliptic_integralModel_of_notMem`). For
`11a1` (`Δ = −11⁵`) and `11a3` (`Δ = −11`) this holds at every `v ≠ 11`
(`isElliptic_integralModel_E11Q`, `isElliptic_integralModel_E3`). At every `v ≠ 5` the degree 5 of
`φ` and of `φ̂` is a unit in the residue field (`degree_baseChange_phi11_ne_zero_residueField`).

These are the hypotheses under which TauCeti identifies the local condition of an isogeny Selmer
group with the unramified classes (`localKummerCondition_eq_unramifiedKerCohomology`, Silverman
X.4); the statements are those of S56 (`Sha27ThreeSelmerKummer.lean`, for 27a1) made generic in the
equation.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti
open scoped NumberField

namespace TauTrack.Szpiro.Reduction

open TauTrack.S52 TauTrack.BSDLadder.Velu11 TauTrack.Szpiro.Places TauTrack.Szpiro.LocalCondition
open TauCeti.WorkedExamples (curve11a2 curve11a3 Δ_curve11a2 Δ_curve11a3)

attribute [-instance] DivisionRing.toRatAlgebra

theorem baseChange_map_adicCompletion (W : WeierstrassCurve ℤ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (W.map (Int.castRingHom 𝒪[v.adicCompletion ℚ])).baseChange (v.adicCompletion ℚ) =
      (W.baseChange ℚ).baseChange (v.adicCompletion ℚ) := by
  have e1 : (algebraMap 𝒪[v.adicCompletion ℚ] (v.adicCompletion ℚ)).comp
      (Int.castRingHom 𝒪[v.adicCompletion ℚ]) = algebraMap ℤ (v.adicCompletion ℚ) :=
    RingHom.ext_int _ _
  have e2 : (algebraMap ℚ (v.adicCompletion ℚ)).comp (algebraMap ℤ ℚ) =
      algebraMap ℤ (v.adicCompletion ℚ) := RingHom.ext_int _ _
  simp only [WeierstrassCurve.baseChange, map_map, e1, e2]

/-- An integral equation over `ℤ` is integral over the integers of every completion of `ℚ`. -/
theorem isIntegral_adicCompletion (W : WeierstrassCurve ℤ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsIntegral 𝒪[v.adicCompletion ℚ] ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) :=
  ⟨W.map (Int.castRingHom 𝒪[v.adicCompletion ℚ]), (baseChange_map_adicCompletion W v).symm⟩

/-- **Good reduction where the discriminant is a unit**: if `Δ(W) = ±n` and `n ∉ v`, the integral
model of `W` over `𝒪[ℚ_v]` has unit discriminant. -/
theorem isElliptic_integralModel_of_notMem (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hΔ : W.Δ = -n) (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) :
    letI := isIntegral_adicCompletion W v
    (integralModel 𝒪[v.adicCompletion ℚ]
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic := by
  let _ := isIntegral_adicCompletion W v
  have hint : integralModel 𝒪[v.adicCompletion ℚ] ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ))
      = W.map (Int.castRingHom 𝒪[v.adicCompletion ℚ]) :=
    integralModel_eq_of_baseChange_eq (baseChange_map_adicCompletion W v)
  rw [hint, isElliptic_iff, map_Δ, hΔ, map_neg, map_natCast, IsUnit.neg_iff]
  exact (v.isUnit_natCast_integer_adicCompletion_iff (K := ℚ) n).2 hn

/-- **11a1 has good reduction at every `v ≠ 11`**: `Δ = −11⁵`. -/
theorem isElliptic_integralModel_E11Q {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ≠ placeEleven) :
    letI := isIntegral_adicCompletion curve11a2 v
    (integralModel 𝒪[v.adicCompletion ℚ]
      ((curve11a2.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic :=
  isElliptic_integralModel_of_notMem curve11a2 v (11 ^ 5) (by rw [Δ_curve11a2]; push_cast)
    (fun h ↦ natCast_notMem_of_ne_place primeEleven hv
      (v.isPrime.mem_of_pow_mem 5 (by exact_mod_cast h)))

/-- **11a3 has good reduction at every `v ≠ 11`**: `Δ = −11`. -/
theorem isElliptic_integralModel_E3 {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ≠ placeEleven) :
    letI := isIntegral_adicCompletion curve11a3 v
    (integralModel 𝒪[v.adicCompletion ℚ]
      ((curve11a3.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic :=
  isElliptic_integralModel_of_notMem curve11a3 v 11 (by rw [Δ_curve11a3]; push_cast)
    (natCast_notMem_of_ne_place primeEleven hv)

/-- At `v ≠ 5`, `deg φ = 5` is a unit in the residue field of `ℚ_v`. -/
theorem degree_baseChange_phi11_ne_zero_residueField {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ≠ placeFive) :
    ((phi11.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
  rw [degree_baseChange_phi11, Ne, ringChar.spec, v.ringChar_residueField_adicCompletion_dvd_iff]
  exact natCast_notMem_of_ne_place primeFive hv

/-- At `v ≠ 5`, `deg φ̂ = 5` is a unit in the residue field of `ℚ_v`. -/
theorem degree_baseChange_dual_phi11_ne_zero_residueField {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ≠ placeFive) :
    ((phi11.dual.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
  rw [degree_baseChange_dual_phi11, Ne, ringChar.spec,
    v.ringChar_residueField_adicCompletion_dvd_iff]
  exact natCast_notMem_of_ne_place primeFive hv

end TauTrack.Szpiro.Reduction
