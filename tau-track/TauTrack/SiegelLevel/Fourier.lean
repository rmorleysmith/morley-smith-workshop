import TauTrack.SiegelLevel.Cusp
import TauTrack.GrossZagier.AllGeneraUnification

/-!
# Fourier expansions of the Yoshida lifts as forms with level

The corpus has the Fourier expansions of the functions `yoshidaCusp11`, `yoshidaCusp32`,
`yoshidaCusp37b`, `yoshidaDiag37a` in every degree (`hasSum_yoshidaCusp11`, …) and, in degree
two, the identification of the coefficients with the Gram counts `yoshidaCoeff11`,
`yoshidaCoeff32`, `yoshidaCoeff37b`, `yoshidaCoeff37a` of `BochererBridge.lean`. Here these are
stated for the elements of `SiegelLevelForm (Fin 2) 2 N 1`:

`F(Z) = ∑_T a(T) exp(π i tr(T Z))`, `T` over the integral `2 × 2` matrices, `a(T)` the Gram
count combination.
-/

open Matrix Complex
open scoped Real

namespace TauTrack.SiegelLevel

open TauTrack.Siegel
open TauTrack.GrossZagier TauTrack.GrossZagier.YoshidaGenusTwo
open TauTrack.GrossZagier.BochererBridge TauTrack.GrossZagier.AllGeneraUnification
open TauTrack.GrossZagier.TunnellCongruentNumber (yoshidaCusp32Coeff_eq_yoshidaCoeff32)
open TauTrack.GrossZagier.OrbitalBocherer37 (yoshidaDiag37aCoeff_eq_yoshidaCoeff37a)

/-- **Fourier expansion of the Yoshida lift at level `11`** in degree two, with the Gram
counts `yoshidaCoeff11`. -/
theorem hasSum_yoshidaCusp11Form (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
        (yoshidaCoeff11 T : ℂ) * cexp (π * I * fpair T Z.1))
      (yoshidaCusp11Form (Fin 2) Z) := by
  have h := hasSum_yoshidaCusp11 Z.2.2
  simp_rw [yoshidaCusp11Coeff_eq_yoshidaCoeff11] at h
  rwa [← yoshidaCusp11Form_apply] at h

/-- **Fourier expansion of `yoshidaCusp37b`** in degree two, with the Gram counts
`yoshidaCoeff37b`. -/
theorem hasSum_yoshidaCusp37bForm (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
        (yoshidaCoeff37b T : ℂ) * cexp (π * I * fpair T Z.1))
      (yoshidaCusp37bForm (Fin 2) Z) := by
  have h := hasSum_yoshidaCusp37b Z.2.2
  simp_rw [yoshidaCusp37bCoeff_eq_yoshidaCoeff37b] at h
  rwa [← yoshidaCusp37bForm_apply] at h

/-- **Fourier expansion of `yoshidaDiag37a`** in degree two, with the Gram counts
`yoshidaCoeff37a`. -/
theorem hasSum_yoshidaDiag37aForm (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
        (yoshidaCoeff37a T : ℂ) * cexp (π * I * fpair T Z.1))
      (yoshidaDiag37aForm (Fin 2) Z) := by
  have h := hasSum_yoshidaDiag37a Z.2.2
  simp_rw [yoshidaDiag37aCoeff_eq_yoshidaCoeff37a] at h
  rwa [← yoshidaDiag37aForm_apply] at h

/-- **Fourier expansion of the Yoshida lift at level `32`** in degree two, with the Gram
counts `yoshidaCoeff32`. -/
theorem hasSum_yoshidaCusp32Form (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
        (yoshidaCoeff32 T : ℂ) * cexp (π * I * fpair T Z.1))
      (yoshidaCusp32Form (Fin 2) Z) := by
  have h := hasSum_yoshidaCusp32 Z.2.2
  simp_rw [yoshidaCusp32Coeff_eq_yoshidaCoeff32] at h
  rwa [← yoshidaCusp32Form_apply] at h

end TauTrack.SiegelLevel
