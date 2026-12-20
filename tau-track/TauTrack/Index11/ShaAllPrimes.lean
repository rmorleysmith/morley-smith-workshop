module

public import TauTrack.Index11.ShaInert
public import TauTrack.Kolyvagin.MainGood

/-!
# `Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 11`

`ShaInert.lean` proves `Ш(11a1/ℚ)[p] = 0` at the primes inert in `ℚ(√−7)` or in `ℚ(√−2)`; the
inertness was used for the local Selmer condition at the places above `p`. With
`kolyvagin_over_rat_of_sign_neg_one_of_good` (`Kolyvagin/MainGood.lean`) that condition holds at
every place of good reduction, whatever the splitting of `p`. Since 11a1 has good reduction
outside `11`, Kolyvagin's theorem over `K = ℚ(√−7)` applies to every prime `p ≠ 2, 5, 11`; the
primes `2` and `5` are covered by the `2`-descent and the `5`-isogeny descent.

## Main results

* `localCondition_curve11a2`: at every finite place `w` of a quadratic field `K` in which `11`
  splits, 11a1 has good reduction, or `w ∤ p` and `E(K_w)[p] = 0` (`p ≠ 2, 5, 11`).
* `kolyvagin_11a1_of_heegnerPoints_of_ne_eleven`, `kolyvagin_11a1_Kneg7_of_ne_eleven`:
  Kolyvagin's theorem for 11a1 at every prime `p ≠ 2, 5, 11`, with no splitting condition on `p`.
* `torsionBy_sha_curve11a2_eq_bot`: **`Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 11`.**
* `birchSwinnertonDyer_curve11a2_of_sha_eleven`: the Birch–Swinnerton-Dyer conjecture for 11a1
  follows from `Ш(11a1/ℚ)[11] = 0`.
* `torsionBy_sha_curve11a2_eleven_eq_bot_of_local`: `Ш(11a1/ℚ)[11] = 0` follows from the local
  condition `DescentClassesVanishAt` at the two places of `ℚ(√−7)` above `11`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.WorkedExamples

namespace TauTrack.Index11

open TauTrack.S48 TauTrack.S52 TauTrack.Kolyvagin TauTrack.BSDLadder
open TauTrack.BSDLadder.Level11BSDConsolidation TauTrack.Heegner.Level11HeegnerSystem
open TauTrack.BSDLadder.Velu11 TauTrack.Szpiro TauTrack.Szpiro.SelmerDual
open IsDedekindDomain NumberField ValuativeRel

open scoped AdicCompletionExtension NumberField

attribute [local instance] fact_neg7 fact_neg2
attribute [local instance] isGalois_Kneg7 isTotallyComplex_Kneg7

/-- **The local hypothesis (h3) for `11a1` at every finite place.** Over a quadratic field `K` in
which `11` splits and for a prime `p ≠ 2, 5, 11`: at every finite place `w` of `K`, either 11a1
has good reduction, or `w ∤ p` and `E(K_w)[p] = 0`. -/
theorem localCondition_curve11a2 {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2) (h11 : jacobiSym (NumberField.discr K) 11 = 1)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11)
    (w : HeightOneSpectrum (𝓞 K)) :
    (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] (((curve11a2⁄ℚ)⁄K)⁄(w.adicCompletion K))),
      (integralModel 𝒪[w.adicCompletion K]
        (((curve11a2⁄ℚ)⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
    ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧ ∀ [DecidableEq (w.adicCompletion K)]
      (Q : (((curve11a2⁄ℚ)⁄K)⁄(w.adicCompletion K)).toAffine.Point), p • Q = 0 → Q = 0) := by
  by_cases hp0 : (p : 𝓀[w.adicCompletion K]) = 0
  · left
    refine hasGoodReduction_over_K_of_not_dvd curve11a2 w ?_
    rw [Δ_curve11a2, primesEquiv_under_eq_of_residue_natCast_eq_zero hp0]
    intro hdvd
    have h1 : p ∣ 11 ^ 5 := by
      have := Int.natCast_dvd.mp hdvd
      simpa using this
    exact hp11 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow h1))
  · rcases localCondition_h3_curve11a2 hK h11 hp2 hp5 hp11 w hp0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hp0, h⟩

/-- **Kolyvagin's theorem for `11a1` with no splitting condition on `p`**: for any prime
`p ≠ 2, 5, 11` and any imaginary quadratic field `K` (`discr K ∉ {-4, -3}`) in which `11` splits,
given `RingClassHeegnerPoints` with `ε = -1` and non-divisibility of `y_K` by `p`, we have
`rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[p] = 0`. -/
theorem kolyvagin_11a1_of_heegnerPoints_of_ne_eleven {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (h11 : jacobiSym (NumberField.discr K) 11 = 1)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp11 : p ≠ 11)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt (curve11a2⁄ℚ) v}
    {yK : ((curve11a2⁄ℚ)⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ (curve11a2⁄ℚ) p B₁ hgood (-1) yK)
    (h5 : ∀ Q : ((curve11a2⁄ℚ)⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha p = ⊥ := by
  have : (curve11a2⁄ℚ).IsElliptic := TauTrack.LargeImage.isElliptic_curve11a2
  exact kolyvagin_over_rat_of_sign_neg_one_of_good hK hdiscr σ₀ (curve11a2⁄ℚ) hp2
    (TauTrack.LargeImage.torsionCoeff_surjective_11a1 hp2 hp5)
    (localCondition_curve11a2 hK h11 hp2 hp5 hp11) hB₁ pts h5

/-- **Kolyvagin's theorem for `11a1` over `ℚ(√−7)` at every prime `p ≠ 2, 5, 11`**:
`rank 11a1(ℚ) = 0` and `Ш(11a1/ℚ)[p] = 0`. -/
theorem kolyvagin_11a1_Kneg7_of_ne_eleven {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp11 : p ≠ 11) :
    Module.finrank ℤ (curve11a2⁄ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (curve11a2⁄ℚ).sha p = ⊥ :=
  let σ₀ : Kneg7 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  kolyvagin_11a1_of_heegnerPoints_of_ne_eleven finrank_Kneg7 (by rw [discr_Kneg7]; norm_num)
    (by rw [discr_Kneg7]; norm_num) σ₀ hp2 hp5 hp11 finite_badPrimes11
    (heegnerPoints_11a1_Kneg7 σ₀ p)
    (heegnerPoint_not_mem_nsmul omega_sq_neg7
      (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)))

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 11`.** -/
theorem torsionBy_sha_curve11a2_eq_bot {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  by_cases hp2 : p = 2
  · subst hp2
    exact sha_torsionBy_two_E11Q
  by_cases hp5 : p = 5
  · subst hp5
    exact torsionBy_sha_five_E11Q
  have : Fact p.Prime := ⟨hp⟩
  exact (kolyvagin_11a1_Kneg7_of_ne_eleven hp2 hp5 hp11).2

/-- **The Birch–Swinnerton-Dyer conjecture for 11a1 follows from `Ш(11a1/ℚ)[11] = 0`.** -/
theorem birchSwinnertonDyer_curve11a2_of_sha_eleven
    (h : AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha 11 = ⊥) :
    (curve11a2.baseChange ℚ).BirchSwinnertonDyer := by
  rw [birchSwinnertonDyer_curve11a2_iff]
  intro hfin
  refine natCard_eq_one_of_torsionBy_prime fun p hp ↦ ?_
  by_cases hp11 : p = 11
  · subst hp11
    exact h
  · exact torsionBy_sha_curve11a2_eq_bot hp hp11

/-- **`Ш(11a1/ℚ)[11] = 0` from the local condition at the places above `11`.** Hypotheses (h2),
(h3) and (h5) of Kolyvagin's theorem hold for 11a1 over `ℚ(√−7)` at `p = 11`; what remains is the
local condition `DescentClassesVanishAt` at the two places of `ℚ(√−7)` above `11`, where 11a1 has
split multiplicative reduction. -/
theorem torsionBy_sha_curve11a2_eleven_eq_bot_of_local
    (hloc : ∀ w : HeightOneSpectrum (𝓞 Kneg7), ((11 : ℕ) : 𝓀[w.adicCompletion Kneg7]) = 0 →
      DescentClassesVanishAt (curve11a2⁄ℚ) 11 w) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha 11 = ⊥ := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : (curve11a2⁄ℚ).IsElliptic := TauTrack.LargeImage.isElliptic_curve11a2
  let σ₀ : Kneg7 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  refine (kolyvagin_over_rat_of_sign_neg_one_of_local finrank_Kneg7
    (by rw [discr_Kneg7]; norm_num) σ₀ (curve11a2⁄ℚ) (p := 11) (by norm_num) hloc
    (TauTrack.LargeImage.torsionCoeff_surjective_11a1 (by norm_num) (by norm_num))
    (fun w hne => Or.inl ?_) finite_badPrimes11 (heegnerPoints_11a1_Kneg7 σ₀ 11)
    (heegnerPoint_not_mem_nsmul omega_sq_neg7 (by norm_num))).2
  refine hasGoodReduction_over_K_of_not_dvd curve11a2 w ?_
  rw [Δ_curve11a2]
  intro hdvd
  set q₀ := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ))
  have h1 : (q₀ : ℕ) ∣ 11 ^ 5 := by
    have := Int.natCast_dvd.mp hdvd
    simpa using this
  have h3 : (q₀ : ℕ) = 11 :=
    (Nat.prime_dvd_prime_iff_eq q₀.2 (by norm_num)).mp (q₀.2.dvd_of_dvd_pow h1)
  apply hne
  let _ := w.finitePadicExtension
  have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
  have hchar : CharP 𝓀[w.adicCompletion Kneg7] (q₀ : ℕ) :=
    charP_residueField (w.adicCompletion Kneg7) (q₀ : ℕ)
  rw [← h3]
  exact CharP.cast_eq_zero _ _

end TauTrack.Index11
