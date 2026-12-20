/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.BSD99.LocalEleven99
public import TauTrack.Corners.BSD99.Invariants
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.GroupTheory.Abelianization.Transfer
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.LocalField.Unramified.Existence
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import all TauTrack.Corners.BSD99.HeegnerPoint99
import all TauTrack.Corners.BSD99.LocalConditions99
import all TauTrack.Corners.BSD99.LocalEleven99
import all TauTrack.Corners.Twists.Twist99
import all TauTrack.HeegnerBridge.Points
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import all TauTrack.S73.ThreeSquaresMod8
import all TauTrack.Szpiro.SelmerDual11

/-!
# Kolyvagin's local condition for `E₉₉` at the places above `3`, for every odd `p`

At a place `w` of a quadratic field `K` above a prime `ℓ` unramified in `K`, let `W / ℤ` be a
Weierstrass curve with `ℓ¹² ∤ Δ` on which, after a change of variables `C` over `ℤ`, Tate's
algorithm stops at `I₀*` at `ℓ`. Then `ℓ` is a uniformizer of every unramified extension `M` of
`K_w` (`irreducible_natCast_adicCompletion_of_not_dvd_discr`,
`TauCeti.IsUnramified.irreducible_algebraMap`), the stopping conditions transfer to `M`
(`WeierstrassCurve.isTateTerminal_map_iff`), and at `I₀*` a point with singular reduction has
`x = ℓ X` with `X` reducing to a root of the residue cubic; two such points with the same residue
of `X` add to a point of `E₀(M)`
(`WeierstrassCurve.Affine.add_mem_nonsingularReduction_iff_of_isTateTerminal_IStar_zero`). So
`2 P ∈ E₀(M)` for every `P ∈ E(M)` (`two_nsmul_mem_nonsingularReduction_of_isTateTerminal_IStar_zero`):
the group `E(M) / E₀(M)` is killed by `2`, whatever the residue degree of `M`. The reduction being
a cusp, the norm-zero points of `E₀(M)` are Frobenius coboundaries
(`TauTrack.Corners.BSD99.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isSingular`), and the
descent classes vanish at `w` for every odd `p`
(`descentClassesVanishAt_of_isTateTerminal_IStar_zero`), including `p = ℓ`.

For `E₉₉` at `3` the change of variables is `C3 = (1, 0, 0, 6)`, giving `y² + 9y = x³ + 3x² − 27`
with residue cubic `T³ + T² − 1` of discriminant `−23` (`isTateTerminal_C3`), and the reduction of
`y² − 3y = x³ + 3x² − 9` modulo `3` is the cusp `y² = x³` at `(0, 0)`. With the places above `11`
(`descentClassesVanishAt_E99_of_eleven`) and the places of good reduction, the local condition
holds at every place for every odd prime `p` (`descentClassesVanishAt_E99_of_odd`), and
Kolyvagin's theorem for `E₉₉` from a Heegner system covers every prime `p ∉ {2, 5}`
(`kolyvagin_E99_of_heegnerPoints_of_ne_five`).

## Main results

* `TauTrack.Corners.BSD99.irreducible_natCast_adicCompletion_of_not_dvd_discr`.
* `TauTrack.Corners.BSD99.two_nsmul_mem_nonsingularReduction_of_isTateTerminal_IStar_zero`.
* `TauTrack.Corners.BSD99.descentClassesVanishAt_of_isTateTerminal_IStar_zero`.
* `TauTrack.Corners.BSD99.descentClassesVanishAt_E99_of_three`.
* `TauTrack.Corners.BSD99.descentClassesVanishAt_E99_of_odd`.
* `TauTrack.Corners.BSD99.kolyvagin_E99_of_heegnerPoints_of_ne_five`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.BSD99

open WeierstrassCurve IsDedekindDomain NumberField ValuativeRel IsLocalRing TauCeti
  TauTrack.Kolyvagin
open TauTrack.Corners.Twists.Twist99 (curve99 E99 Δ_curve99)
open TauTrack.Szpiro.Places (place)
open scoped NumberField

/-- **A prime not dividing the discriminant is a uniformizer at every place above it.** -/
theorem irreducible_natCast_adicCompletion_of_not_dvd_discr {K : Type} [Field K] [NumberField K]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hdisc : ¬ (ℓ : ℤ) ∣ NumberField.discr K)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (ℓ : 𝓀[w.adicCompletion K]) = 0) :
    Irreducible (ℓ : 𝒪[w.adicCompletion K]) := by
  let Kw := w.adicCompletion K
  let O := 𝒪[Kw]
  have hmemℓ : (ℓ : 𝓞 K) ∈ w.asIdeal := natCast_mem_asIdeal_of_residue_natCast_eq_zero hw
  have hnot := not_sq_dvd_span_natCast_of_not_dvd_discr hℓ.out hdisc w hmemℓ
  have h0 : (ℓ : O) ≠ 0 := by
    intro h
    have h' : ((ℓ : O) : Kw) = 0 := by rw [h]; rfl
    have h'' : (ℓ : Kw) = 0 := by simpa using h'
    exact hℓ.out.ne_zero (by exact_mod_cast h'')
  have hin : (ℓ : O) ∈ maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact hw
  have hnot2 : (ℓ : O) ∉ maximalIdeal O ^ 2 := by
    intro hmem
    rw [w.mem_maximalIdeal_integer_pow_iff] at hmem
    have hcast : ((ℓ : O) : Kw) = algebraMap K Kw (algebraMap (𝓞 K) K (ℓ : 𝓞 K)) := by
      simp
    rw [hcast] at hmem
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hmem
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hmem
    rw [HeightOneSpectrum.valuation_of_algebraMap] at hmem
    exact hnot ((w.intValuation_le_pow_iff_dvd _ 2).1 hmem)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
  rcases n with _ | _ | n
  · exfalso
    rw [pow_zero, mul_one] at hu
    exact (IsLocalRing.mem_maximalIdeal _).1 hin (by rw [hu]; exact u.isUnit)
  · rw [hu, pow_one]
    exact (irreducible_units_mul u).2 hϖ
  · exfalso
    apply hnot2
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hu]
    exact Dvd.dvd.mul_left (pow_dvd_pow ϖ (by omega)) _

section TwoTorsionQuotient

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)

/-- **At `I₀*` the group `E(F) / E₀(F)` is killed by `2`.** If Tate's algorithm stops at `I₀*` on
the integral model, a point `P` with singular reduction has `x(P) = ϖ X` with `X` integral, and
`P + P` lies in `E₀(F)` because the two summands have the same residue of `X`. -/
theorem two_nsmul_mem_nonsingularReduction_of_isTateTerminal_IStar_zero
    {W : WeierstrassCurve F} [IsIntegral v.valuationSubring W] [DecidableEq F]
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    (P : W.toAffine.Point) :
    2 • P ∈ W.toAffine.nonsingularReduction v := by
  by_cases hP : P ∈ W.toAffine.nonsingularReduction v
  · exact AddSubgroup.nsmul_mem _ hP 2
  obtain ⟨-, ⟨A₂, h₂⟩, -, ⟨A₄, h₄⟩, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IStar_zero.1 h
  obtain ⟨X, hX, -⟩ := Affine.exists_xCoord_eq_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆ hP
  rw [two_nsmul]
  exact (Affine.add_mem_nonsingularReduction_iff_of_isTateTerminal_IStar_zero v hϖ h hP hP hX
    hX).2 rfl

end TwoTorsionQuotient

/-- **Over a local field in which `ℓ` is a uniformizer, `2 E(M) ⊆ E₀(M)` at `I₀*`.** Let `W / ℤ`
be a Weierstrass curve and `C` a change of variables over `ℤ` such that Tate's algorithm stops at
`I₀*` at `ℓ` on `C • W`. If `ℓ` is a uniformizer of the nonarchimedean local field `M`, then
`2 P` has nonsingular reduction for every point `P` of `W` over `M`. -/
theorem two_nsmul_mem_nonsingularReduction_of_isTateTerminal_IStar_zero_of_irreducible
    {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [DecidableEq M] (W : WeierstrassCurve ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hirr : Irreducible (ℓ : 𝒪[M])) (C : VariableChange ℤ)
    (hC : (C • W).IsTateTerminal (ℓ : ℤ) (.IStar 0))
    (E : WeierstrassCurve M) [IsIntegral (valuation M).valuationSubring E]
    (hE : E = W.baseChange M) (P : E.toAffine.Point) :
    2 • P ∈ E.toAffine.nonsingularReduction (valuation M) := by
  subst hE
  have : IsDiscreteValuationRing (valuation M).valuationSubring :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[M])
  have hirr' : Irreducible (ℓ : (valuation M).valuationSubring) := hirr
  have hϖ : maximalIdeal (valuation M).valuationSubring =
      Ideal.span {(ℓ : (valuation M).valuationSubring)} := hirr'.maximalIdeal_eq
  have hreg : IsRegular (ℓ : (valuation M).valuationSubring) := .of_ne_zero hirr'.ne_zero
  have hdvd := Nat.Prime.pow_dvd_intCast_iff hℓ hreg hirr'.not_isUnit
  let W₀ : WeierstrassCurve (valuation M).valuationSubring :=
    (C • W).map (Int.castRingHom (valuation M).valuationSubring)
  have hterm : W₀.IsTateTerminal (ℓ : (valuation M).valuationSubring) (.IStar 0) := by
    have h' := (isTateTerminal_map_iff (W := C • W) (ϖ := (ℓ : ℤ))
      (Int.castRingHom (valuation M).valuationSubring) (s := .IStar 0)
      (fun n x ↦ by simpa using hdvd n x)).2 hC
    simpa [W₀] using h'
  let CO : VariableChange (valuation M).valuationSubring :=
    C.map (Int.castRingHom (valuation M).valuationSubring)
  have e1 : (algebraMap (valuation M).valuationSubring M).comp
      (Int.castRingHom (valuation M).valuationSubring) = algebraMap ℤ M := RingHom.ext_int _ _
  have hsmul : CO.baseChange M • W.baseChange M = W₀.baseChange M := by
    simp only [W₀, CO, WeierstrassCurve.baseChange, VariableChange.baseChange,
      WeierstrassCurve.map_map, VariableChange.map_map, e1, map_variableChange]
  have : IsIntegral (valuation M).valuationSubring (CO.baseChange M • W.baseChange M) :=
    ⟨⟨W₀, hsmul⟩⟩
  have hint : integralModel (valuation M).valuationSubring (CO.baseChange M • W.baseChange M) =
      W₀ := integralModel_eq_of_baseChange_eq hsmul.symm
  have hterm' : (integralModel (valuation M).valuationSubring
      (CO.baseChange M • W.baseChange M)).IsTateTerminal (ℓ : (valuation M).valuationSubring)
      (.IStar 0) := by
    rw [hint]
    exact hterm
  set e := Affine.Point.addEquivVariableChange (W.baseChange M) (CO.baseChange M) with he
  have h2 := two_nsmul_mem_nonsingularReduction_of_isTateTerminal_IStar_zero (valuation M) hϖ
    hterm' (e.symm P)
  rw [Affine.nonsingularReduction_baseChange_smul (valuation M) CO, AddSubgroup.mem_comap,
    AddEquiv.coe_toAddMonoidHom, map_nsmul, AddEquiv.apply_symm_apply] at h2
  exact h2

/-- **The local condition at an unramified place of type `I₀*`, for every odd `p`.** Let `K` be a
quadratic field, `ℓ` a prime not dividing `disc K`, and `W / ℤ` a Weierstrass curve with `Δ ≠ 0`,
`ℓ¹² ∤ Δ`, a singular point `(x₀, y₀)` modulo `ℓ`, and a change of variables `C` over `ℤ` such
that Tate's algorithm stops at `I₀*` at `ℓ` on `C • W`. Then descent classes over ring class
fields of conductor prime to `w` restrict to zero at every place `w` above `ℓ`, for every `p`
prime to `2`. -/
theorem descentClassesVanishAt_of_isTateTerminal_IStar_zero {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (W : WeierstrassCurve ℤ) {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hdisc : ¬ (ℓ : ℤ) ∣ NumberField.discr K) (hΔ0 : W.Δ ≠ 0) (hΔ12 : ¬ (ℓ : ℤ) ^ 12 ∣ W.Δ)
    (C : VariableChange ℤ) (hC : (C • W).IsTateTerminal (ℓ : ℤ) (.IStar 0))
    (x₀ y₀ : ℤ)
    (heq : (ℓ : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (ℓ : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (ℓ : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    {p : ℕ} (hp : Nat.Coprime 2 p) (w : HeightOneSpectrum (𝓞 K))
    (hw : (ℓ : 𝓀[w.adicCompletion K]) = 0) :
    DescentClassesVanishAt (W⁄ℚ) p w := by
  intro f _ hf P D
  have : (W⁄ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  let Kw := w.adicCompletion K
  let O := 𝒪[Kw]
  let W_O : WeierstrassCurve O := W.map (Int.castRingHom O)
  have hbase : W_O.baseChange Kw = ((W⁄ℚ)⁄K)⁄Kw := by
    simp only [W_O, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have hirr : Irreducible (ℓ : O) := irreducible_natCast_adicCompletion_of_not_dvd_discr hdisc w hw
  have hreg : IsRegular (ℓ : O) := .of_ne_zero hirr.ne_zero
  have hdvdO := Nat.Prime.pow_dvd_intCast_iff hℓ.out hreg hirr.not_isUnit
  have hmin₀ : IsMinimal O (W_O.baseChange Kw) := by
    refine isMinimal_baseChange_of_not_pow_twelve_dvd_Δ O W_O hirr ?_
    rw [map_Δ, eq_intCast, hdvdO]
    exact hΔ12
  have hmin : IsMinimal O (((W⁄ℚ)⁄K)⁄Kw) := by
    rw [← hbase]
    exact hmin₀
  -- the singular point of the reduction
  have hℓ_res : ((ℓ : ℤ) : 𝓀[Kw]) = 0 := by exact_mod_cast hw
  have hC' : (integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O) =
      W.map (Int.castRingHom 𝓀[Kw]) := by
    rw [integralModel_eq_of_baseChange_eq hbase]
    simp only [W_O, WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have cast_zero_of_dvd : ∀ z : ℤ, (ℓ : ℤ) ∣ z → (z : 𝓀[Kw]) = 0 := by
    rintro z ⟨v, rfl⟩
    rw [Int.cast_mul, hℓ_res, zero_mul]
  have hsing : ((integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O)).toAffine.IsSingular
      (x₀ : 𝓀[Kw]) (y₀ : 𝓀[Kw]) := by
    rw [hC', Affine.isSingular_iff', Affine.equation_iff]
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
  classical
  refine TauTrack.Corners.BSD99.DescentDatum.pointRes_classQ_eq_zero_of_unramified_of_nsmul_mem
    (localization w) D h2 hsing (fun f' _ => ?_)
    fun g hg ↦ inertia_le_fixingSubgroup_ringClassFieldOf hK f hf (localization w) hg
  intro _ _ _ _ _
  refine ⟨2, hp, fun Q => ?_⟩
  have hirrM : Irreducible (ℓ : 𝒪[unramifiedExtension Kw (SeparableClosure Kw) f']) := by
    have := TauCeti.IsUnramified.irreducible_algebraMap
      (K := Kw) (L := unramifiedExtension Kw (SeparableClosure Kw) f') hirr
    rwa [map_natCast] at this
  refine two_nsmul_mem_nonsingularReduction_of_isTateTerminal_IStar_zero_of_irreducible W
    hℓ.out hirrM C hC _ ?_ Q
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg W.map (RingHom.ext_int _ _)

/-- **Kolyvagin's local condition for `E₉₉` at the places above `3`, for every odd `p`**, over a
quadratic field in which `3` is unramified: type `I₀*` after `C3 = (1, 0, 0, 6)`, and the cusp
`y² = x³` at `(0, 0)` modulo `3`. -/
theorem descentClassesVanishAt_E99_of_three {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h3 : ¬ (3 : ℤ) ∣ NumberField.discr K) {p : ℕ}
    (hp : Nat.Coprime 2 p) (w : HeightOneSpectrum (𝓞 K))
    (hw : ((3 : ℕ) : 𝓀[w.adicCompletion K]) = 0) :
    DescentClassesVanishAt E99 p w :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  descentClassesVanishAt_of_isTateTerminal_IStar_zero hK curve99 (ℓ := 3)
    (by exact_mod_cast h3) (by rw [Δ_curve99]; norm_num) (by rw [Δ_curve99]; norm_num) C3
    isTateTerminal_C3 0 0 (by norm_num) (by norm_num) (by norm_num) hp w hw

/-- **Kolyvagin's local condition for `E₉₉` at every finite place, for every odd prime `p`**, over
a quadratic Galois field `K` in which `3` and `11` split: type `I₀*` at the places above `3`, the
nonsplit node at the places above `11`, good reduction elsewhere. -/
theorem descentClassesVanishAt_E99_of_odd {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (hK : Module.finrank ℚ K = 2) (h3 : jacobiSym (NumberField.discr K) 3 = 1)
    (h11 : jacobiSym (NumberField.discr K) 11 = 1)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (w : HeightOneSpectrum (𝓞 K)) :
    DescentClassesVanishAt E99 p w := by
  by_cases hp3 : p = 3
  · subst hp3
    set q := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) with hq_def
    let _ := w.finitePadicExtension
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hchar : CharP 𝓀[w.adicCompletion K] (q : ℕ) :=
      charP_residueField (w.adicCompletion K) (q : ℕ)
    by_cases hq3 : q = primeThreeN
    · have hw : ((3 : ℕ) : 𝓀[w.adicCompletion K]) = 0 := by
        have h0 := CharP.cast_eq_zero 𝓀[w.adicCompletion K] (q : ℕ)
        rwa [hq3] at h0
      exact descentClassesVanishAt_E99_of_three hK
        (not_dvd_of_jacobiSym_eq_one (by norm_num) h3) (by norm_num) w hw
    · -- away from `3`, the local condition at `p = 3` is the one already proved for `p ≠ 3`
      -- at the places above `11` and of good reduction
      by_cases hq11 : q = primeElevenN
      · have hw : ((11 : ℕ) : 𝓀[w.adicCompletion K]) = 0 := by
          have h0 := CharP.cast_eq_zero 𝓀[w.adicCompletion K] (q : ℕ)
          rwa [hq11] at h0
        exact descentClassesVanishAt_E99_of_eleven hK
          (not_dvd_of_jacobiSym_eq_one (by norm_num) h11) 3 w hw
      · refine LocalTamagawa.descentClassesVanishAt_of_good_or_torsion_or_vanishing hK E99 w
          (Or.inl ?_)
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
  · exact descentClassesVanishAt_E99_of_ne_three hK h3 h11 hp3 w

end TauTrack.Corners.BSD99

namespace TauTrack.Corners.BSD99

open WeierstrassCurve IsDedekindDomain NumberField
open TauTrack.Corners.Twists.Twist99 (curve99 E99)
open TauTrack.Kolyvagin (Kneg2 finrank_Kneg2 discr_Kneg2 RingClassHeegnerPoints HasGoodReductionAt)
open scoped NumberField

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2
  TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-- **Kolyvagin for `E₉₉` from a Heegner system, for every prime `p ∉ {2, 5}`**: for every system
of Heegner points for `E₉₉` at `p` over the ring class fields of `ℚ(√−2)` with base point
`y_K = (−1/2, 3/2 + 7√−2/4)`, `rank E₉₉(ℚ) = 0` and `Ш(E₉₉/ℚ)[p] = 0`. -/
theorem kolyvagin_E99_of_heegnerPoints_of_ne_five [DecidableEq Kneg2] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ) {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁ : B₁.Finite) {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt E99 v}
    (pts : RingClassHeegnerPoints finrank_Kneg2 discr_Kneg2_ne σ₀ E99 p B₁ hgood (-1)
      (heegnerPoint99 omega_sq_Kneg2)) :
    Module.finrank ℤ E99.toAffine.Point = 0 ∧ AddSubgroup.torsionBy E99.sha p = ⊥ :=
  LocalTamagawa.kolyvagin_over_rat_of_sign_neg_one_of_vanishing finrank_Kneg2 discr_Kneg2_ne σ₀
    E99 hp2
    (descentClassesVanishAt_E99_of_odd finrank_Kneg2 jacobiSym_discr_Kneg2_three
      jacobiSym_discr_Kneg2_eleven hp2)
    (rhoBarSurjective_E99 hp2 hp5) hB₁ pts
    (heegnerPoint99_not_mem_nsmul omega_sq_Kneg2 Fact.out hp2)

end TauTrack.Corners.BSD99
