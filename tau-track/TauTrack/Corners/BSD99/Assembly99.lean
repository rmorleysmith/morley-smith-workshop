/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.BSD99.LocalThree99
import TauTrack.Corners.BSD99.StrongBSD

/-!
# Strong BSD for `E₉₉`: what remains

`strongBSD_E99_iff_odd` reduces the strong Birch and Swinnerton-Dyer formula for `E₉₉` to
`Ш(E₉₉/ℚ)[p] = 0` for every odd prime `p`. Kolyvagin's theorem over `K = ℚ(√−2)` gives this for
every prime `p ∉ {2, 5}` from a system of Heegner points at `p`: the local condition now holds at
every place for every odd `p` (`descentClassesVanishAt_E99_of_odd`), `ρ̄_{E₉₉,p}` is surjective
for `p ∉ {2, 5}` (`rhoBarSurjective_E99`), and the base point is not divisible by `p`.

The Heegner system expected from the twist `E₉₉ = 11a3 ⊗ χ₋₃` and the dual `5`-isogeny
`11a1 → 11a3` has base point `±5 y_K` rather than `y_K`
(`docs/CORNERS-BSD99-3.md`). This file therefore allows the base point `k • y_K` for any `k ∣ 5`:
for `p ≠ 5` the point `k • y_K` is not divisible by `p` because `y_K` is not
(`zsmul_heegnerPoint99_ne_nsmul`).

* `kolyvagin_E99_of_heegnerPoints_zsmul`: from a Heegner system at `p ∉ {2, 5}` with base point
  `k • y_K`, `k ∣ 5`: `rank E₉₉(ℚ) = 0` and `Ш(E₉₉/ℚ)[p] = 0`.
* `strongBSD_E99_of_heegnerPoints`: **strong BSD for `E₉₉` follows from (a) a Heegner system at
  every prime `p ∉ {2, 5}` with base point `k • y_K`, `k ∣ 5`, and (b) `Ш(E₉₉/ℚ)[5] = 0`.**

Neither (a) nor (b) is proved in the corpus; this file proves the reduction only. The obstacles
are recorded in `docs/CORNERS-BSD99-3.md`.
-/

namespace TauTrack.Corners.BSD99

open WeierstrassCurve IsDedekindDomain NumberField
open TauTrack.Corners.Twists.Twist99 (curve99 E99)
open TauTrack.Kolyvagin (Kneg2 finrank_Kneg2 discr_Kneg2 RingClassHeegnerPoints HasGoodReductionAt)
open TauTrack.BSDBridge (FormalConjectures.StrongBSD)
open scoped NumberField

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2
  TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-- **`k • y_K` is not divisible by `p` when `k` is prime to `p`**, for every odd prime `p`. -/
theorem zsmul_heegnerPoint99_ne_nsmul {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K]
    {s : K} (hs : s ^ 2 = -2) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℤ}
    (hk : IsCoprime k (p : ℤ)) (Q : (E99K K).toAffine.Point) :
    p • Q ≠ k • heegnerPoint99 hs := by
  intro h
  obtain ⟨a, b, hab⟩ := hk
  refine heegnerPoint99_not_mem_nsmul hs hp hp2 (a • Q + b • heegnerPoint99 hs) ?_
  rw [← natCast_zsmul, smul_add, smul_smul, smul_smul, mul_comm (p : ℤ) a, ← smul_smul,
    natCast_zsmul, h, smul_smul, ← add_smul, mul_comm (p : ℤ) b, hab, one_smul]

/-- **Kolyvagin for `E₉₉` from a Heegner system with base point `k • y_K`, `k ∣ 5`**: for every
prime `p ∉ {2, 5}`, `rank E₉₉(ℚ) = 0` and `Ш(E₉₉/ℚ)[p] = 0`. -/
theorem kolyvagin_E99_of_heegnerPoints_zsmul [DecidableEq Kneg2] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ) {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁ : B₁.Finite) {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt E99 v}
    {k : ℤ} (hk : k ∣ 5)
    (pts : RingClassHeegnerPoints finrank_Kneg2 discr_Kneg2_ne σ₀ E99 p B₁ hgood (-1)
      (k • heegnerPoint99 omega_sq_Kneg2)) :
    Module.finrank ℤ E99.toAffine.Point = 0 ∧ AddSubgroup.torsionBy E99.sha p = ⊥ := by
  have hp : p.Prime := Fact.out
  have hcop5 : IsCoprime (5 : ℤ) (p : ℤ) := by
    have h5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
    refine h5.coprime_iff_not_dvd.2 fun h ↦ hp5 ?_
    have h' : (5 : ℕ) ∣ p := by exact_mod_cast h
    exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h').symm
  have hcop : IsCoprime k (p : ℤ) := hcop5.of_isCoprime_of_dvd_left hk
  exact LocalTamagawa.kolyvagin_over_rat_of_sign_neg_one_of_vanishing finrank_Kneg2
    discr_Kneg2_ne σ₀ E99 hp2
    (descentClassesVanishAt_E99_of_odd finrank_Kneg2 jacobiSym_discr_Kneg2_three
      jacobiSym_discr_Kneg2_eleven hp2)
    (rhoBarSurjective_E99 hp2 hp5) hB₁ pts
    (zsmul_heegnerPoint99_ne_nsmul omega_sq_Kneg2 hp hp2 hcop)

/-- **Strong BSD for `E₉₉` from Heegner systems and `Ш[5] = 0`.** If for every prime `p ∉ {2, 5}`
there is a system of Heegner points for `E₉₉` at `p` over the ring class fields of `ℚ(√−2)` with
base point `k • y_K` for a fixed `k ∣ 5`, and `Ш(E₉₉/ℚ)[5] = 0`, then the strong Birch and
Swinnerton-Dyer formula holds for `E₉₉`. Both inputs are hypotheses here. -/
theorem strongBSD_E99_of_heegnerPoints [DecidableEq Kneg2]
    (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ) {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁ : B₁.Finite) {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt E99 v}
    {k : ℤ} (hk : k ∣ 5)
    (pts : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 →
      RingClassHeegnerPoints finrank_Kneg2 discr_Kneg2_ne σ₀ E99 p B₁ hgood (-1)
        (k • heegnerPoint99 omega_sq_Kneg2))
    (h5 : AddSubgroup.torsionBy E99.sha 5 = ⊥) :
    FormalConjectures.StrongBSD E99.toAffine := by
  rw [strongBSD_E99_iff_odd]
  intro p hp hp2
  by_cases hp5 : p = 5
  · subst hp5
    exact h5
  have : Fact p.Prime := ⟨hp⟩
  exact (kolyvagin_E99_of_heegnerPoints_zsmul hp2 hp5 σ₀ hB₁ hk (pts p hp2 hp5)).2

end TauTrack.Corners.BSD99
