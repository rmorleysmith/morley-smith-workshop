/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.BSD99.UnramifiedNode99
public import TauTrack.Corners.BSD99.Kolyvagin99
public import TauTrack.Corners.BSD99.LocalConditions99

/-!
# Kolyvagin's local condition for `E₉₉` at the places above `11`, for every `p`

At a place `w` of a quadratic field `K` above a prime `ℓ` unramified in `K`, an elliptic curve
`W / ℤ` with `v_ℓ(Δ) = 1` has `v_w(Δ_min) = 1` and a singular reduction, so `E₀ = E` over every
unramified extension of `K_w` (`TauTrack.Corners.BSD99.nonsingularReduction_baseChange_eq_top_of_le_one`)
and the descent classes vanish at `w` for every `p`
(`TauTrack.Corners.BSD99.descentClassesVanishAt_of_le_one`). No bound on `p` enters, and the
tangent slopes at the node need not lie in the residue field.

For `E₉₉ : y² − 3y = x³ + 3x² − 9`, of discriminant `−3⁶ · 11`, the reduction at `11` is a nonsplit
node at `(9, 7)`: the tangent discriminant `a₁² + 4 (3 x₀ + a₂) = 120 ≡ 10` is not a square modulo
`11`. Together with the places above `3` (local torsion, for `p ≠ 3`) and the places of good
reduction, this gives the local condition at every place for every prime `p ≠ 3`
(`descentClassesVanishAt_E99_of_ne_three`), and Kolyvagin's theorem for `E₉₉` from a Heegner
system now also at `p = 11` (`kolyvagin_E99_of_heegnerPoints_of_ne_three`).

## Main results

* `TauTrack.Corners.BSD99.not_sq_dvd_span_natCast_of_not_dvd_discr`: a prime not dividing the
  discriminant is unramified at every place above it.
* `TauTrack.Corners.BSD99.descentClassesVanishAt_of_le_one`.
* `TauTrack.Corners.BSD99.descentClassesVanishAt_E99_of_eleven`.
* `TauTrack.Corners.BSD99.descentClassesVanishAt_E99_of_ne_three`.
* `TauTrack.Corners.BSD99.kolyvagin_E99_of_heegnerPoints_of_ne_three`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.BSD99

open WeierstrassCurve IsDedekindDomain NumberField ValuativeRel IsLocalRing TauCeti
  TauTrack.Kolyvagin
open TauTrack.Corners.Twists.Twist99 (curve99 E99 Δ_curve99)
open TauTrack.Szpiro.Places (place)
open scoped NumberField

/-- **A prime not dividing the discriminant is unramified**: at a place `w` of a number field `K`
above a prime `ℓ ∤ disc K`, the ideal `w²` does not divide `(ℓ)`. -/
theorem not_sq_dvd_span_natCast_of_not_dvd_discr {K : Type} [Field K] [NumberField K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hd : ¬ (ℓ : ℤ) ∣ NumberField.discr K)
    (w : HeightOneSpectrum (𝓞 K)) (hmem : (ℓ : 𝓞 K) ∈ w.asIdeal) :
    ¬ w.asIdeal ^ 2 ∣ Ideal.span {(ℓ : 𝓞 K)} := by
  intro hdvd
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hmemZ : ((ℓ : ℤ) : 𝓞 K) ∈ w.asIdeal := by exact_mod_cast hmem
  have hunr : Algebra.IsUnramifiedAt ℤ w.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hp).1 hd w.asIdeal w.isPrime hmemZ
  have he : w.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one w.asIdeal ℤ
  have hlies : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
    (Ideal.liesOver_span_iff w.isPrime.ne_top hp).mpr hmemZ
  have hmap : (Ideal.span {(ℓ : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(ℓ : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hne : (Ideal.span {(ℓ : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ w.asIdeal hne] at he
  have hirr : Irreducible w.asIdeal := (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible
  have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr hne
  rw [normalize_eq, he] at hem
  rw [← hmap] at hdvd
  have h2 := le_emultiplicity_of_pow_dvd hdvd
  rw [hem] at h2
  norm_num at h2

/-- **The local condition at an unramified place where `v(Δ) = 1`, for every `p`.** Let `K` be a
quadratic field, `ℓ` a prime not dividing `disc K`, and `W / ℤ` a Weierstrass curve with
`Δ = ℓ u`, `ℓ ∤ u`, and a singular point `(x₀, y₀)` modulo `ℓ`. Then descent classes over ring
class fields of conductor prime to `w` restrict to zero at every place `w` above `ℓ`, for every
`p`. -/
theorem descentClassesVanishAt_of_le_one {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (W : WeierstrassCurve ℤ) {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hdisc : ¬ (ℓ : ℤ) ∣ NumberField.discr K) {u : ℤ} (hΔ : W.Δ = ℓ * u) (hu : ¬ (ℓ : ℤ) ∣ u)
    (x₀ y₀ : ℤ)
    (heq : (ℓ : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (ℓ : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (ℓ : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (p : ℕ) (w : HeightOneSpectrum (𝓞 K)) (hw : (ℓ : 𝓀[w.adicCompletion K]) = 0) :
    DescentClassesVanishAt (W⁄ℚ) p w := by
  intro f _ hf P D
  have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ.out
  have hΔ0 : W.Δ ≠ 0 := by
    rw [hΔ]
    refine mul_ne_zero (by exact_mod_cast hℓ.out.ne_zero) ?_
    rintro rfl
    exact hu (dvd_zero _)
  have : (W⁄ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  let Kw := w.adicCompletion K
  let O := 𝒪[Kw]
  let W_O : WeierstrassCurve O := W.map (Int.castRingHom O)
  have hbase : W_O.baseChange Kw = ((W⁄ℚ)⁄K)⁄Kw := by
    simp only [W_O, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hΔO : W_O.Δ = ((W.Δ : ℤ) : O) := by
    rw [map_Δ, eq_intCast]
  -- `w²` does not divide `Δ`
  have hmemℓ : (ℓ : 𝓞 K) ∈ w.asIdeal := natCast_mem_asIdeal_of_residue_natCast_eq_zero hw
  have hnot : ¬ w.asIdeal ^ 2 ∣ Ideal.span {((W.Δ : ℤ) : 𝓞 K)} := by
    rw [hΔ, Int.cast_mul, Int.cast_natCast, ← Ideal.span_singleton_mul_span_singleton]
    intro hd
    have hcop : IsCoprime (w.asIdeal ^ 2) (Ideal.span {(u : 𝓞 K)}) := by
      apply IsCoprime.pow_left
      obtain ⟨a, b, hab⟩ := (hℓZ.coprime_iff_not_dvd.mpr hu)
      have h1 : ((a * ℓ + b * u : ℤ) : 𝓞 K) = 1 := by rw [hab, Int.cast_one]
      push_cast at h1
      rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, ← h1]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ hmemℓ)
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    exact not_sq_dvd_span_natCast_of_not_dvd_discr hℓ.out hdisc w hmemℓ
      (hcop.dvd_of_dvd_mul_right hd)
  have hnd : ¬ ϖ ^ 2 ∣ W_O.Δ := by
    intro hd
    have hmem : W_O.Δ ∈ maximalIdeal O ^ 2 :=
      Ideal.mem_of_dvd _ hd
        (Ideal.pow_mem_pow ((mem_maximalIdeal ϖ).2 hϖ.not_isUnit) 2)
    rw [w.mem_maximalIdeal_integer_pow_iff, hΔO] at hmem
    have hcast : (((W.Δ : ℤ) : O) : Kw) =
        algebraMap K Kw (algebraMap (𝓞 K) K ((W.Δ : ℤ) : 𝓞 K)) := by
      rw [map_intCast, map_intCast]
      exact Subring.coe_intCast _ _
    rw [hcast] at hmem
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hmem
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hmem
    rw [HeightOneSpectrum.valuation_of_algebraMap] at hmem
    exact hnot ((w.intValuation_le_pow_iff_dvd _ 2).1 hmem)
  have hmin₀ : IsMinimal O (W_O.baseChange Kw) :=
    isMinimal_baseChange_of_not_pow_twelve_dvd_Δ O W_O hϖ
      fun h ↦ hnd ((pow_dvd_pow ϖ (by norm_num)).trans h)
  have hmin : IsMinimal O (((W⁄ℚ)⁄K)⁄Kw) := by
    rw [← hbase]
    exact hmin₀
  have hval₀ : ((((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O : ENat) =
      IsDiscreteValuationRing.addVal O W_O.Δ :=
    (((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange O
      (W' := W_O) 1 (by rw [one_smul, hbase])
  have hval : (((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O ≤ 1 := by
    by_contra hgt
    apply hnd
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.1
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
      ← hval₀, nsmul_one]
    have h2 : 2 ≤ (((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O := by omega
    exact_mod_cast h2
  -- the singular point of the reduction
  have hℓ_res : ((ℓ : ℤ) : 𝓀[Kw]) = 0 := by exact_mod_cast hw
  have hC : (integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O) =
      W.map (Int.castRingHom 𝓀[Kw]) := by
    rw [integralModel_eq_of_baseChange_eq hbase]
    simp only [W_O, WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have cast_zero_of_dvd : ∀ z : ℤ, (ℓ : ℤ) ∣ z → (z : 𝓀[Kw]) = 0 := by
    rintro z ⟨v, rfl⟩
    rw [Int.cast_mul, hℓ_res, zero_mul]
  have hsing : ((integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O)).toAffine.IsSingular
      (x₀ : 𝓀[Kw]) (y₀ : 𝓀[Kw]) := by
    rw [hC, Affine.isSingular_iff', Affine.equation_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h0 := cast_zero_of_dvd _ heq
      push_cast at h0
      simpa [WeierstrassCurve.map, eq_intCast] using sub_eq_zero.mp h0
    · have h0 := cast_zero_of_dvd _ hdx
      push_cast at h0
      simp only [WeierstrassCurve.map, eq_intCast]
      linear_combination -h0
    · have h0 := cast_zero_of_dvd _ hdy
      push_cast at h0
      simpa [WeierstrassCurve.map, eq_intCast] using h0
  have h2 : (2 : Kw) ≠ 0 := by
    rw [← map_ofNat (algebraMap K Kw) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  exact TauTrack.Corners.BSD99.DescentDatum.pointRes_classQ_eq_zero_of_unramified_of_le_one
    (localization w) D h2 hsing hval
    fun g hg ↦ inertia_le_fixingSubgroup_ringClassFieldOf hK f hf (localization w) hg

/-- **Kolyvagin's local condition for `E₉₉` at the places above `11`, for every `p`**, over a
quadratic field in which `11` is unramified. The reduction is a nonsplit node at `(9, 7)` and
`Δ = 11 · (−729)`. -/
theorem descentClassesVanishAt_E99_of_eleven {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h11 : ¬ (11 : ℤ) ∣ NumberField.discr K) (p : ℕ)
    (w : HeightOneSpectrum (𝓞 K)) (hw : ((11 : ℕ) : 𝓀[w.adicCompletion K]) = 0) :
    DescentClassesVanishAt E99 p w :=
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  descentClassesVanishAt_of_le_one hK curve99 (ℓ := 11) (by exact_mod_cast h11) (u := -729)
    (by rw [Δ_curve99]; norm_num) (by norm_num) 9 7 (by norm_num) (by norm_num) (by norm_num) p w
    hw

/-- If the Jacobi symbol `(d / ℓ)` is `1` for a prime `ℓ`, then `ℓ ∤ d`. -/
theorem not_dvd_of_jacobiSym_eq_one {d : ℤ} {ℓ : ℕ} (hℓ : 1 < ℓ) (h : jacobiSym d ℓ = 1) :
    ¬ (ℓ : ℤ) ∣ d := by
  intro hdvd
  rw [jacobiSym.mod_left, Int.emod_eq_zero_of_dvd hdvd, jacobiSym.zero_left hℓ] at h
  exact zero_ne_one h

/-- **Kolyvagin's local condition for `E₉₉` at every finite place, for every prime `p ≠ 3`**, over
a quadratic Galois field `K` in which `3` and `11` split: local torsion at the places above `3`,
the nonsplit node at the places above `11`, good reduction elsewhere. -/
theorem descentClassesVanishAt_E99_of_ne_three {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (hK : Module.finrank ℚ K = 2) (h3 : jacobiSym (NumberField.discr K) 3 = 1)
    (h11 : jacobiSym (NumberField.discr K) 11 = 1)
    {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) (w : HeightOneSpectrum (𝓞 K)) :
    DescentClassesVanishAt E99 p w := by
  set q := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) with hq_def
  by_cases hq11 : q = primeElevenN
  · let _ := w.finitePadicExtension
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hchar : CharP 𝓀[w.adicCompletion K] (q : ℕ) :=
      charP_residueField (w.adicCompletion K) (q : ℕ)
    have hw : ((11 : ℕ) : 𝓀[w.adicCompletion K]) = 0 := by
      have h0 := CharP.cast_eq_zero 𝓀[w.adicCompletion K] (q : ℕ)
      rwa [hq11] at h0
    exact descentClassesVanishAt_E99_of_eleven hK
      (not_dvd_of_jacobiSym_eq_one (by norm_num) h11) p w hw
  refine LocalTamagawa.descentClassesVanishAt_of_good_or_torsion_or_vanishing hK E99 w ?_
  have hw_of (r : Nat.Primes) (hr : q = r) : w.under (𝓞 ℚ) = place r :=
    Rat.HeightOneSpectrum.primesEquiv.injective
      (hr.trans (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply r).symm)
  have hpw (hpq : p ≠ (q : ℕ)) : (p : 𝓀[w.adicCompletion K]) ≠ 0 := fun hp0 ↦
    hpq (primesEquiv_under_eq_of_residue_natCast_eq_zero hp0).symm
  by_cases hq3 : q = primeThreeN
  · right; left
    refine ⟨hpw (by rw [hq3]; exact hp3), fun Q hQ ↦ ?_⟩
    let _ : DecidableEq ((place primeThreeN).adicCompletion ℚ) := Classical.decEq _
    exact eq_zero_of_nsmul_eq_zero_of_ringEquiv curve99
      (adicCompletionEquiv_of_jacobiSym_eq_one hK primeThreeN (by decide) h3 w (hw_of _ hq3))
      (eq_zero_of_nsmul_eq_zero_E99_place3 hp3) Q hQ
  · left
    refine hasGoodReduction_over_K_of_not_dvd curve99 w ?_
    rw [Δ_curve99]
    intro hdvd
    have hqp : (q : ℕ).Prime := q.2
    have hdvd' : (q : ℕ) ∣ 8019 := by
      have h' := Int.natCast_dvd.mp hdvd
      norm_num at h'
      exact h'
    have h8019 : (8019 : ℕ) = 3 ^ 6 * 11 := by norm_num
    rw [h8019] at hdvd'
    rcases (Nat.Prime.dvd_mul hqp).mp hdvd' with h | h
    · exact hq3 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp
        (hqp.dvd_of_dvd_pow h)))
    · exact hq11 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hqp primeElevenN.2).mp h))

end TauTrack.Corners.BSD99

namespace TauTrack.Corners.BSD99

open WeierstrassCurve IsDedekindDomain NumberField
open TauTrack.Corners.Twists.Twist99 (curve99 E99)
open TauTrack.Kolyvagin (Kneg2 finrank_Kneg2 discr_Kneg2 RingClassHeegnerPoints HasGoodReductionAt)
open scoped NumberField

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2
  TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-- **Kolyvagin for `E₉₉` from a Heegner system, now including `p = 11`**: for every prime
`p ∉ {2, 3, 5}` and every system of Heegner points for `E₉₉` over the ring class fields of
`ℚ(√−2)` with base point `y_K = (−1/2, 3/2 + 7√−2/4)`, `rank E₉₉(ℚ) = 0` and
`Ш(E₉₉/ℚ)[p] = 0`. -/
theorem kolyvagin_E99_of_heegnerPoints_of_ne_three [DecidableEq Kneg2] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ) {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁ : B₁.Finite) {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt E99 v}
    (pts : RingClassHeegnerPoints finrank_Kneg2 discr_Kneg2_ne σ₀ E99 p B₁ hgood (-1)
      (heegnerPoint99 omega_sq_Kneg2)) :
    Module.finrank ℤ E99.toAffine.Point = 0 ∧ AddSubgroup.torsionBy E99.sha p = ⊥ :=
  LocalTamagawa.kolyvagin_over_rat_of_sign_neg_one_of_vanishing finrank_Kneg2 discr_Kneg2_ne σ₀
    E99 hp2
    (descentClassesVanishAt_E99_of_ne_three finrank_Kneg2 jacobiSym_discr_Kneg2_three
      jacobiSym_discr_Kneg2_eleven hp3)
    (rhoBarSurjective_E99 hp2 hp5) hB₁ pts
    (heegnerPoint99_not_mem_nsmul omega_sq_Kneg2 Fact.out hp2)

end TauTrack.Corners.BSD99
