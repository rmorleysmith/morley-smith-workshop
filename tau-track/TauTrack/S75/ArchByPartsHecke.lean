module

public import TauTrack.S75.ArchByPartsDirichlet
import Mathlib.Tactic

/-!
# The archimedean term of an ideal class character, by parts (S75, route B′)

For an ideal class character `χ ≠ 1` of a number field `K` the Riesz remainder has the shape
`E(y) = κ y − r₁ G(2,2)(y) − r₂ G(1,1)(y) − (c + m(1 + log y))` (`heckeRieszMain`), with
`κ = L'/L(1, χ)`, `c` the finite part of `L'/L(·, χ)` at `0`, `m` the order of the zero at `0`,
`r₁`, `r₂` the numbers of real and complex places, and `G(a,d)` the gamma correction of the
poles `−(a + dn)`. The zeros of the completed `L(s, χ)` are symmetric under `ρ ↦ 1 − ρ̄`, so
route B′'s archimedean term is the conj-even pairing `rieszArchConj E u` of `L u`,
`L = D² − 1/4`. This file evaluates it in closed form by integrating by parts on the half-line.

It is the conj-even analogue of `hasSum_rieszArch_dedekindRieszMain`, and joins it to
`hasSum_rieszArchConj_archRieszMain`:

* the part `κ y − (c + m(1 + log y))` gives the boundary terms of
  `rieszArchConj_mul_sub_log`, with the term in `u'(0)` that a complex `κ` or `c` leaves;
* the gamma part is real on `y ≥ 1`, so for it the conj-even weight is the even one, and
  `hasSum_neg_rieszArch_rieszGammaCorrection` evaluates it termwise. Every real place
  contributes the tower `e^{−(2+2n+1/2)t}` and every complex place the tower
  `e^{−(1+n+1/2)t}`: the trivial zero `s = −(a + dn)` gives the eigenfunction `e^{(s−1/2)t}`
  of `L`, and its eigenvalue `s(s − 1)` equals its Riesz denominator `(a + dn)(a + dn + 1)`.

## Main results

* `conj_dedekindZetaRieszGammaCorrection`: the gamma part is real for `y ≥ 0`.
* `hasSum_rieszArchConj_heckeRieszMain`: with `v(t) = u(t) + u(−t)`,
  `rieszArchConj E u = ((κ + κ̄)/2 + (c + c̄)/2 − m) u(0) + (c − c̄ − κ + κ̄) u'(0) +
  m ∫_0^∞ e^{−t/2} v + Σ_n (r₁ [∫_0^∞ e^{−(2+2n+1/2)t} v − (1/(2 + 2n) + 1/(2 + 2n + 1)) u(0)] +
  r₂ [∫_0^∞ e^{−(1+n+1/2)t} v − (1/(1 + n) + 1/(1 + n + 1)) u(0)])`.

Classical: Weil (1952) for the archimedean term of the explicit formula as a distribution;
Hecke (1918, 1920) for the functional equation of `L(s, χ)` for an ideal class character, with
gamma factor `Γ_ℝ^{r₁} Γ_ℂ^{r₂}`, whose poles at `−2k` (real places) and `−k` (complex places),
`k ≥ 1`, are the trivial zeros away from `0`.
-/

@[expose] public section

namespace TauTrack.S75

open Complex MeasureTheory Set TauCeti TauCeti.LFunctions
open NumberField NumberField.InfinitePlace
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]

/-- The archimedean main term of the first Riesz formula for an ideal class character. -/
noncomputable def heckeRieszMain (κ c : ℂ) (m : ℝ) (y : ℝ) : ℂ :=
  κ * y - dedekindZetaRieszGammaCorrection K y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))

/-- The gamma part of the Riesz remainder of `ζ_K` is real for `y ≥ 0`. -/
theorem conj_dedekindZetaRieszGammaCorrection {y : ℝ} (hy : 0 ≤ y) :
    conj (dedekindZetaRieszGammaCorrection K y) = dedekindZetaRieszGammaCorrection K y := by
  rw [dedekindZetaRieszGammaCorrection_def, map_add, map_mul, map_mul, map_natCast, map_natCast,
    conj_rieszGammaCorrection 2 2 hy, conj_rieszGammaCorrection 1 1 hy]

/-- **The archimedean term of an ideal class character, in closed form.** With
`v(t) = u(t) + u(−t)` and `E = heckeRieszMain K κ c m`,
`rieszArchConj E u = ((κ + κ̄)/2 + (c + c̄)/2 − m) u(0) + (c − c̄ − κ + κ̄) u'(0) +
m ∫_0^∞ e^{−t/2} v + Σ_n (r₁ [∫_0^∞ e^{−(2+2n+1/2)t} v − (1/(2 + 2n) + 1/(2 + 2n + 1)) u(0)] +
r₂ [∫_0^∞ e^{−(1+n+1/2)t} v − (1/(1 + n) + 1/(1 + n + 1)) u(0)])`. The term in `u'(0)` comes
from the conj-even weight; the trivial zeros are eigenfunctions of `L`, as for `ζ_K`. -/
theorem hasSum_rieszArchConj_heckeRieszMain (κ c : ℂ) (m : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦
        (nrRealPlaces K : ℂ) * ((∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-((2 + 2 * n + 1 / 2) * t)) : ℂ) * (u t + u (-t))) -
          (1 / ((2 + 2 * n : ℝ) : ℂ) + 1 / ((2 + 2 * n + 1 : ℝ) : ℂ)) * u 0) +
        (nrComplexPlaces K : ℂ) * ((∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-((1 + 1 * n + 1 / 2) * t)) : ℂ) * (u t + u (-t))) -
          (1 / ((1 + 1 * n : ℝ) : ℂ) + 1 / ((1 + 1 * n + 1 : ℝ) : ℂ)) * u 0))
      (rieszArchConj (heckeRieszMain K κ c m) u -
        (((κ + conj κ) / 2 + (c + conj c) / 2 - m) * u 0 +
          (c - conj c - κ + conj κ) * deriv u 0 +
          (m : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)))) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  have hE : ContinuousOn (fun y : ℝ ↦ κ * y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))) (Ici 1) :=
    (continuousOn_const.mul continuous_ofReal.continuousOn).sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlog)))
  have cG₂ := continuousOn_rieszGammaCorrection (zero_lt_two (α := ℝ)) zero_lt_two
  have cG₁ := continuousOn_rieszGammaCorrection (zero_lt_one (α := ℝ)) zero_lt_one
  have hsplit : heckeRieszMain K κ c m =
      (fun y : ℝ ↦ κ * y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))) -
        dedekindZetaRieszGammaCorrection K := by
    funext y
    simp only [heckeRieszMain, Pi.sub_apply]
    ring
  have hG : dedekindZetaRieszGammaCorrection K =
      (nrRealPlaces K : ℂ) • rieszGammaCorrection 2 2 +
        (nrComplexPlaces K : ℂ) • rieszGammaCorrection 1 1 := by
    funext y
    simp only [dedekindZetaRieszGammaCorrection_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsplit, rieszArchConj_sub hE (continuousOn_dedekindZetaRieszGammaCorrection K) hu hus,
    rieszArchConj_mul_sub_log κ c m hu hus,
    rieszArchConj_eq_rieszArch_of_one_le
      (fun y hy ↦ conj_dedekindZetaRieszGammaCorrection K (zero_le_one.trans hy)),
    hG, rieszArch_add (cG₂.const_smul _) (cG₁.const_smul _) hu hus, rieszArch_smul,
    rieszArch_smul]
  have h₂ := hasSum_neg_rieszArch_rieszGammaCorrection (zero_lt_two (α := ℝ)) zero_lt_two hu hus
  have h₁ := hasSum_neg_rieszArch_rieszGammaCorrection (zero_lt_one (α := ℝ)) zero_lt_one hu hus
  convert (h₂.mul_left (nrRealPlaces K : ℂ)).add (h₁.mul_left (nrComplexPlaces K : ℂ)) using 1
  ring

end TauTrack.S75
