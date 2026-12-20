module

public import TauTrack.Index11.ShaAllPrimes
public import TauTrack.Kolyvagin.UnramifiedSplitNode

/-!
# `Ш(11a1/ℚ)[11] = 0` and the Birch–Swinnerton-Dyer conjecture for 11a1

`torsionBy_sha_curve11a2_eleven_eq_bot_of_local` (`ShaAllPrimes.lean`) reduces `Ш(11a1/ℚ)[11] = 0`
to the local condition `DescentClassesVanishAt (curve11a2⁄ℚ) 11 w` at the places `w` of `ℚ(√−7)`
of residue characteristic `11`. This file proves that condition, over any quadratic field `K`.

At such a place the equation `y² + y = x³ − x² − 10x − 20` is integral with discriminant `−11⁵`,
of `w`-adic valuation at most `10` (the norm of `11⁵` is `11¹⁰`), hence minimal, with
`v(Δ_min) ≤ 10 < 11`. Its reduction has the singular point `(5, 5)` with tangent slopes `±5`, a
split node. Ring class fields of conductor prime to `w` are unramified at `w`, so
`DescentDatum.pointRes_classQ_eq_zero_of_unramified_splitNode` applies with `p = 11`.

## Main results

* `descentClassesVanishAt_curve11a2_eleven`: the local condition at the places above `11`.
* `torsionBy_sha_curve11a2_eleven_eq_bot`: **`Ш(11a1/ℚ)[11] = 0`.**
* `torsionBy_sha_curve11a2_eq_bot_of_prime`: `Ш(11a1/ℚ)[p] = 0` for every prime `p`.
* `birchSwinnertonDyer_curve11a2`: **the Birch–Swinnerton-Dyer conjecture for 11a1**, in the form
  `WeierstrassCurve.BirchSwinnertonDyer`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.WorkedExamples

namespace TauTrack.Index11

open TauTrack.S48 TauTrack.S52 TauTrack.Kolyvagin TauTrack.BSDLadder
open TauTrack.BSDLadder.Level11BSDConsolidation TauTrack.Heegner.Level11HeegnerSystem
open TauTrack.BSDLadder.Velu11 TauTrack.Szpiro TauTrack.Szpiro.SelmerDual
open IsDedekindDomain NumberField ValuativeRel IsLocalRing

open scoped AdicCompletionExtension NumberField

/-- In a quadratic field no prime `w` has `w ^ 11 ∣ (11 ^ 5)`: the norm of `11 ^ 5` is
`11 ^ 10`. -/
theorem not_pow_eleven_dvd_span_Δ_curve11a2 {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (w : HeightOneSpectrum (𝓞 K)) :
    ¬ w.asIdeal ^ 11 ∣ Ideal.span {((-11 ^ 5 : ℤ) : 𝓞 K)} := by
  intro hdvd
  have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  have hnorm : Algebra.norm ℤ ((-11 ^ 5 : ℤ) : 𝓞 K) = (-11 ^ 5) ^ 2 := by
    rw [← eq_intCast (algebraMap ℤ (𝓞 K)),
      Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis K),
      ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hK]
  rw [map_pow, Ideal.absNorm_span_singleton, hnorm] at h1
  have h10 : ((-11 ^ 5 : ℤ) ^ 2).natAbs = 11 ^ 10 := by norm_num
  rw [h10] at h1
  have ha1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).1
    ((dvd_pow_self _ (by norm_num : (11 : ℕ) ≠ 0)).trans h1)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact ha1 (by rw [hj, pow_zero])
  have h11 : (11 : ℕ) ^ 11 ∣ 11 ^ 10 := by
    refine (pow_dvd_pow_of_dvd ?_ 11).trans h1
    rw [hj]
    exact dvd_pow_self 11 hj0
  exact absurd ((Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h11) (by norm_num)

/-- **The local condition for `11a1` at the places above `11`.** Let `K` be a quadratic field
and `w` a place of `K` of residue characteristic `11`. For every conductor `f` prime to `w` and
every descent datum `D` modulo `11` over the ring class field `K[f]`, the class of the cocycle
`D.Q` restricts to zero in `H¹(K_w, E)`. -/
theorem descentClassesVanishAt_curve11a2_eleven {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (w : HeightOneSpectrum (𝓞 K))
    (hw : ((11 : ℕ) : 𝓀[w.adicCompletion K]) = 0) :
    DescentClassesVanishAt (curve11a2⁄ℚ) 11 w := by
  intro f _ hf P D
  have : (curve11a2⁄ℚ).IsElliptic := TauTrack.LargeImage.isElliptic_curve11a2
  let Kw := w.adicCompletion K
  let O := 𝒪[Kw]
  let W_O : WeierstrassCurve O := curve11a2.map (Int.castRingHom O)
  have hbase : W_O.baseChange Kw = ((curve11a2⁄ℚ)⁄K)⁄Kw := by
    simp only [W_O, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg curve11a2.map (RingHom.ext_int _ _)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hΔ : W_O.Δ = ((-11 ^ 5 : ℤ) : O) := by
    rw [map_Δ, Δ_curve11a2, eq_intCast]
  -- the discriminant has valuation at most `10`
  have hnd : ¬ ϖ ^ 11 ∣ W_O.Δ := by
    intro hd
    have hmem : W_O.Δ ∈ maximalIdeal O ^ 11 :=
      Ideal.mem_of_dvd _ hd (Ideal.pow_mem_pow ((mem_maximalIdeal ϖ).2 hϖ.not_isUnit) 11)
    rw [w.mem_maximalIdeal_integer_pow_iff, hΔ] at hmem
    have hcast : (((-11 ^ 5 : ℤ) : O) : Kw) =
        algebraMap K Kw (algebraMap (𝓞 K) K ((-11 ^ 5 : ℤ) : 𝓞 K)) := by
      rw [map_intCast, map_intCast]
      exact Subring.coe_intCast _ _
    rw [hcast] at hmem
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hmem
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hmem
    rw [HeightOneSpectrum.valuation_of_algebraMap] at hmem
    exact not_pow_eleven_dvd_span_Δ_curve11a2 hK w
      ((w.intValuation_le_pow_iff_dvd _ 11).1 hmem)
  have hmin₀ : IsMinimal O (W_O.baseChange Kw) :=
    isMinimal_baseChange_of_not_pow_twelve_dvd_Δ O W_O hϖ
      fun h => hnd ((pow_dvd_pow ϖ (by norm_num)).trans h)
  have hmin : IsMinimal O (((curve11a2⁄ℚ)⁄K)⁄Kw) := by
    rw [← hbase]
    exact hmin₀
  have hval₀ : ((((curve11a2⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O : ENat) =
      IsDiscreteValuationRing.addVal O W_O.Δ :=
    (((curve11a2⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange O
      (W' := W_O) 1 (by rw [one_smul, hbase])
  have hval : (((curve11a2⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O ≤ 10 := by
    by_contra hgt
    apply hnd
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.1
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
      ← hval₀, nsmul_one]
    exact_mod_cast not_le.1 hgt
  have hlt : max 4 ((((curve11a2⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O) < 11 :=
    max_lt (by norm_num) (by omega)
  -- the reduced curve and its node `(5, 5)` with tangent slopes `±5`
  have h11 : (11 : 𝓀[Kw]) = 0 := by exact_mod_cast hw
  have hC : (integralModel O (((curve11a2⁄ℚ)⁄K)⁄Kw)).map (residue O) =
      curve11a2.map (Int.castRingHom 𝓀[Kw]) := by
    rw [integralModel_eq_of_baseChange_eq hbase]
    simp only [W_O, WeierstrassCurve.map_map]
    exact congrArg curve11a2.map (RingHom.ext_int _ _)
  have ha₁ : (curve11a2.map (Int.castRingHom 𝓀[Kw])).a₁ = 0 := by simp [curve11a2]
  have ha₂ : (curve11a2.map (Int.castRingHom 𝓀[Kw])).a₂ = -1 := by simp [curve11a2]
  have ha₃ : (curve11a2.map (Int.castRingHom 𝓀[Kw])).a₃ = 1 := by simp [curve11a2]
  have ha₄ : (curve11a2.map (Int.castRingHom 𝓀[Kw])).a₄ = -10 := by simp [curve11a2]
  have ha₆ : (curve11a2.map (Int.castRingHom 𝓀[Kw])).a₆ = -20 := by simp [curve11a2]
  have hsing : ((integralModel O (((curve11a2⁄ℚ)⁄K)⁄Kw)).map (residue O)).toAffine.IsSingular
      5 5 := by
    rw [hC, isSingular_iff', equation_iff, ha₁, ha₂, ha₃, ha₄, ha₆]
    exact ⟨by ring, by linear_combination (-5 : 𝓀[Kw]) * h11, by linear_combination h11⟩
  have hα : (5 : 𝓀[Kw]) ^ 2 +
      ((integralModel O (((curve11a2⁄ℚ)⁄K)⁄Kw)).map (residue O)).a₁ * 5 -
      (3 * 5 + ((integralModel O (((curve11a2⁄ℚ)⁄K)⁄Kw)).map (residue O)).a₂) = 0 := by
    rw [hC, ha₁, ha₂]
    linear_combination h11
  have hn : 2 * (5 : 𝓀[Kw]) +
      ((integralModel O (((curve11a2⁄ℚ)⁄K)⁄Kw)).map (residue O)).a₁ ≠ 0 := by
    rw [hC, ha₁]
    intro h10
    have h1 : (1 : 𝓀[Kw]) = 0 := by linear_combination (10 : 𝓀[Kw]) * h10 - 9 * h11
    exact one_ne_zero h1
  have h2 : (2 : Kw) ≠ 0 := by
    rw [← map_ofNat (algebraMap K Kw) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  exact D.pointRes_classQ_eq_zero_of_unramified_splitNode (localization w) h2 hsing hα hn
    (by norm_num) hlt
    fun g hg => inertia_le_fixingSubgroup_ringClassFieldOf hK f hf (localization w) hg

attribute [local instance] fact_neg7 fact_neg2
attribute [local instance] isGalois_Kneg7 isTotallyComplex_Kneg7

/-- **`Ш(11a1/ℚ)[11] = 0`.** -/
theorem torsionBy_sha_curve11a2_eleven_eq_bot :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha 11 = ⊥ :=
  torsionBy_sha_curve11a2_eleven_eq_bot_of_local fun w hw =>
    descentClassesVanishAt_curve11a2_eleven finrank_Kneg7 w hw

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p`.** -/
theorem torsionBy_sha_curve11a2_eq_bot_of_prime {p : ℕ} (hp : p.Prime) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  by_cases hp11 : p = 11
  · subst hp11
    exact torsionBy_sha_curve11a2_eleven_eq_bot
  · exact torsionBy_sha_curve11a2_eq_bot hp hp11

/-- **The Birch–Swinnerton-Dyer conjecture for 11a1**, in the form
`WeierstrassCurve.BirchSwinnertonDyer`, with no hypothesis. -/
theorem birchSwinnertonDyer_curve11a2 : (curve11a2.baseChange ℚ).BirchSwinnertonDyer :=
  birchSwinnertonDyer_curve11a2_of_sha_eleven torsionBy_sha_curve11a2_eleven_eq_bot

end TauTrack.Index11
