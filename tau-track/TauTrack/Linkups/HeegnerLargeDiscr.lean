import TauTrack.HeegnerBridge.Instances.HeegnerSystem19
import TauTrack.HeegnerBridge.Instances.HeegnerSystem17
import TauTrack.HeegnerBridge.NonDegenerate

/-!
# Heegner systems for `19a1` and `17a1` over every Heegner field with `|D| > 4N²`

`HeegnerBridge.Instances.ringClassHeegnerPoints19_of_field` and `…17_of_field` (STRUCTURES
1.276–1.279) build the Kolyvagin input `RingClassHeegnerPoints` over any imaginary quadratic `K`
in which `N` splits as `𝔫𝔫' = (N)`, with one named input: non-degeneracy, `[𝔫] ≠ [𝔫']` in
`Pic(O_K)`. `HeegnerBridge.cls_ne_cls'_of_lt` proves non-degeneracy whenever `𝔫 ≠ 𝔫'` and
`|D| > 4N²`, and then `D ≠ −3, −4` as well. So:

* `ringClassHeegnerPoints19_of_lt`: the Heegner system of `19a1` over every imaginary quadratic
  `K` with `19 = 𝔫𝔫'`, `𝔫 ≠ 𝔫'` and `|disc K| > 1444`;
* `ringClassHeegnerPoints17_of_lt`: the same for `17a1` with `|disc K| > 1156`.

Only the splitting of `N` remains as input; it is the Heegner hypothesis.
-/

open IsDedekindDomain NumberField
open TauCeti
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin
open scoped NumberField

noncomputable section

namespace TauTrack.Linkups.HeegnerLargeDiscr

local instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- A discriminant with `|D| > 4N²`, `N ≥ 1`, is neither `−4` nor `−3`. -/
theorem discr_ne_of_lt {K : Type} [Field K] [NumberField K] {N : ℕ} (hN : 1 ≤ N)
    (hlt : 4 * (N : ℤ) ^ 2 < |discr K|) : discr K ≠ -4 ∧ discr K ≠ -3 := by
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have h4 : (4 : ℤ) < |discr K| := by nlinarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [h] at h4 <;> norm_num at h4

/-- **The Heegner system of `19a1` over every Heegner field with `|D| > 4 · 19²`**:
non-degeneracy is `cls_ne_cls'_of_lt`. -/
def ringClassHeegnerPoints19_of_lt {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [NumberField.IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K 19)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(19 : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (hlt : 4 * ((19 : ℕ) : ℤ) ^ 2 < |discr K|) (p : ℕ) [Fact p.Prime]
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) :
    RingClassHeegnerPoints hK (discr_ne_of_lt (by norm_num) hlt) σ₀
      TauTrack.BSDLadder.Level19.E19Q p badPrimes19
      hasGoodReductionAt_E19Q_of_not_mem (-1)
      (heegnerYK hK (discr_ne_of_lt (by norm_num) hlt) bridge19 ψ H p
        badPrimes19 not_19_dvd_one
        (cls_ne_cls'_of_lt hK H 1 hmul hne not_19_dvd_one
          (by simpa using hlt))) :=
  ringClassHeegnerPoints19_of_field hK (discr_ne_of_lt (by norm_num) hlt) ψ H
    (cls_ne_cls'_of_lt hK H 1 hmul hne not_19_dvd_one
      (by simpa using hlt)) hmul p σ₀

/-- **The Heegner system of `17a1` over every Heegner field with `|D| > 4 · 17²`.** -/
def ringClassHeegnerPoints17_of_lt {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [NumberField.IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K 17)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(17 : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (hlt : 4 * ((17 : ℕ) : ℤ) ^ 2 < |discr K|) (p : ℕ) [Fact p.Prime]
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) :
    RingClassHeegnerPoints hK (discr_ne_of_lt (by norm_num) hlt) σ₀
      TauTrack.BSDLadder.Level17.E17Q p badPrimes17
      hasGoodReductionAt_E17Q_of_not_mem (-1)
      (heegnerYK hK (discr_ne_of_lt (by norm_num) hlt) bridge17 ψ H p
        badPrimes17 not_17_dvd_one
        (cls_ne_cls'_of_lt hK H 1 hmul hne not_17_dvd_one
          (by simpa using hlt))) :=
  ringClassHeegnerPoints17_of_field hK (discr_ne_of_lt (by norm_num) hlt) ψ H
    (cls_ne_cls'_of_lt hK H 1 hmul hne not_17_dvd_one
      (by simpa using hlt)) hmul p σ₀

end TauTrack.Linkups.HeegnerLargeDiscr
