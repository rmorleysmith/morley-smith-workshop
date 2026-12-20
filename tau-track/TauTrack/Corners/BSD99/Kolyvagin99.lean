module

public import TauTrack.Corners.BSD99.HeegnerPoint99
public import TauTrack.Corners.BSD99.RhoBar99
public import TauTrack.LocalTamagawa.Kolyvagin

/-!
# Kolyvagin's theorem for `E₉₉` over `ℚ(√−2)`: every input except the Heegner system

`LocalTamagawa.kolyvagin_over_rat_of_sign_neg_one_of_vanishing` takes, for an odd prime `p`,

1. the local condition `DescentClassesVanishAt E p w` at every finite place `w` of `K`;
2. `RhoBarSurjective E p`;
3. a system of Heegner points `RingClassHeegnerPoints … E p … (−1) y_K` over the ring class
   fields of Kolyvagin conductors;
4. (h5) `y_K ∉ pE(K)`.

For `E = E₉₉`, `K = ℚ(√−2)` and `p ∉ {2, 3, 5, 11}`, this file supplies 1, 2 and 4:
`descentClassesVanishAt_E99` (`LocalConditions99.lean`), `rhoBarSurjective_E99`
(`RhoBar99.lean`) and `heegnerPoint99_not_mem_nsmul` (`HeegnerPoint99.lean`), with
`y_K = (−1/2, 3/2 + 7√−2/4)`.

* `kolyvagin_E99_of_heegnerPoints`: **for every system `pts` of Heegner points for `E₉₉` at `p`
  with base point `y_K`, `rank E₉₉(ℚ) = 0` and `Ш(E₉₉/ℚ)[p] = 0`.**

No such system is constructed in the corpus; this theorem is not an unconditional statement about
`Ш(E₉₉)`. What a construction requires is recorded in `docs/CORNERS-BSD99-2.md` §2.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain NumberField
open TauTrack.Corners.Twists.Twist99 (curve99 E99)
open TauTrack.Kolyvagin (Kneg2 finrank_Kneg2 discr_Kneg2 RingClassHeegnerPoints HasGoodReductionAt)
open scoped NumberField

namespace TauTrack.Corners.BSD99

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2
  TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-- `ℚ(√−2)` is neither `ℚ(i)` nor `ℚ(√−3)`. -/
theorem discr_Kneg2_ne : NumberField.discr Kneg2 ≠ -4 ∧ NumberField.discr Kneg2 ≠ -3 := by
  rw [discr_Kneg2]; norm_num

/-- `3` and `11` split in `ℚ(√−2)`. -/
theorem jacobiSym_discr_Kneg2_three : jacobiSym (NumberField.discr Kneg2) 3 = 1 := by
  rw [discr_Kneg2]; norm_num

theorem jacobiSym_discr_Kneg2_eleven : jacobiSym (NumberField.discr Kneg2) 11 = 1 := by
  rw [discr_Kneg2]; norm_num

/-- `ω = √−2` in `Kneg2 = ℚ[ω]/(ω² + 2)`. -/
theorem omega_sq_Kneg2 : (QuadraticAlgebra.omega : Kneg2) ^ 2 = -2 :=
  TauTrack.Index11.omega_sq_neg2

/-- **Kolyvagin for `E₉₉` from a Heegner system**: for every prime `p ∉ {2, 3, 5, 11}` and every
system of Heegner points for `E₉₉` over the ring class fields of `ℚ(√−2)` with base point
`y_K = (−1/2, 3/2 + 7√−2/4)`, `rank E₉₉(ℚ) = 0` and `Ш(E₉₉/ℚ)[p] = 0`. -/
theorem kolyvagin_E99_of_heegnerPoints [DecidableEq Kneg2] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp11 : p ≠ 11)
    (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ) {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁ : B₁.Finite) {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt E99 v}
    (pts : RingClassHeegnerPoints finrank_Kneg2 discr_Kneg2_ne σ₀ E99 p B₁ hgood (-1)
      (heegnerPoint99 omega_sq_Kneg2)) :
    Module.finrank ℤ E99.toAffine.Point = 0 ∧ AddSubgroup.torsionBy E99.sha p = ⊥ :=
  LocalTamagawa.kolyvagin_over_rat_of_sign_neg_one_of_vanishing finrank_Kneg2 discr_Kneg2_ne σ₀
    E99 hp2
    (descentClassesVanishAt_E99 finrank_Kneg2 jacobiSym_discr_Kneg2_three
      jacobiSym_discr_Kneg2_eleven hp2 hp3 hp11)
    (rhoBarSurjective_E99 hp2 hp5) hB₁ pts
    (heegnerPoint99_not_mem_nsmul omega_sq_Kneg2 Fact.out hp2)

end TauTrack.Corners.BSD99
