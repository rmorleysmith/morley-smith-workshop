/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Linkups.Isogeny11
public import TauTrack.GenusOneBSD.PrimeLevelInvariants
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.ProductFormula
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Real.Basic
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Ratio
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LocalIndex
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Symbol
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.Geometry.Symplectic.AlmostComplex
import all TauCeti.GroupTheory.Abelianization.Transfer
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.LSeries.Continuation
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.NumberField.Global.Places.Basic
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import all TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauTrack.BSDBridge.ShaBridge
import all TauTrack.BSDBridge.Statements
import all TauTrack.GenusOneBSD.PrimeLevelInvariants
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import all TauTrack.Szpiro.SelmerDual11
import all TauTrack.Szpiro.ShaThree11
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SplitReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Multiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.FormalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.Logic.Function.Basic

/-!
# General rank-0 BSD transfer along an isogeny

This module develops general, reusable machinery for transferring the Birch–Swinnerton-Dyer
conjecture (in both Tau Ceti's `BirchSwinnertonDyer` and `formal-conjectures`'s `StrongBSD`
formulations) along an isogeny `φ : E₁ → E₂` between rank-0 elliptic curves over `ℚ`:

## 1. Global minimality and Tamagawa invariants (`|Δ| = N^k`)
* `isGlobalMinimal_of_coprime_c4_Δ`: thin wrapper around `isGlobalMinimal_baseChange_of_isCoprime`.
* `tamagawaNumberAt_of_split_Ik_abs`, `tamagawaProduct_of_split_Ik_abs`: local Tamagawa number
  `c_N = k` and global Tamagawa product `∏_v c_v = k` for any integral model with `|W.Δ| = N^k`
  (covering both signs `W.Δ = ±N^k`) landing in split multiplicative reduction `I_k`.
* `tamagawaNumberAt_of_I1_abs`, `tamagawaProduct_of_I1_abs`: the `k = 1` specialization via
  `tateLocalIndex_I_one`, requiring no `HasTateTangentRoot` witness.

## 2. Odd-degree real Kummer ratio
* `range_pointMapHom_real_eq_top_of_odd_degree`: an odd-degree isogeny over `ℚ` is surjective on
  real points (via Tau Ceti's `Hom.pointMap_surjective_of_odd_degree`).
* `realKummerRatio_of_odd_degree`: for `Odd φ.degree`, `φ.realKummerRatio = (#ker φ_ℝ)⁻¹`.
* `realKummerRatio_of_odd_prime_rational_ker`: if `φ.degree = p` is odd and `#ker φ_ℚ = p`, then
  `#ker φ_ℝ = p` and `φ.realKummerRatio = (p : ℚ)⁻¹`.

## 3. Rank-0 BSD transfer along an isogeny (Target 1 & Stretch #2)
* `bsdQuotient_eq_of_isogeny_of_rank_zero`: equality of BSD quotients from `Ω₂ = |c| · Ω₁ · r_ℝ`,
  `rank = 0`, `Ш = ⊥`, and the rational transfer identity
  `|c| · r_ℝ · c(E₂) · #E₁(ℚ)_tors² = c(E₁) · #E₂(ℚ)_tors²`.
* `birchSwinnertonDyer_iff_of_isogeny_of_rank_zero`, `strongBSD_iff_of_isogeny_of_rank_zero`:
  symmetric equivalences of `BirchSwinnertonDyer` and `FormalConjectures.StrongBSD`.
* `sha_eq_bot_of_card_selmerGroup_le_index`: `#Sel_φ ≤ [E₂(K) : φ(E₁(K))]` and `Ш(E₂) = ⊥`
  imply `Ш(E₁) = ⊥` (the reverse inequality being automatic from `φ.card_selmerGroup τ`).
* `strongBSD_of_isogeny_of_selmer_le` / `strongBSD_of_isogeny_of_selmer_eq`: one-shot rank-0
  `StrongBSD` transfer to the source `E₁` of `φ : E₁ → E₂`.
* `strongBSD_target_of_isogeny_of_dual_selmer_le` / `_eq`: one-shot rank-0 `StrongBSD` transfer
  to the target `E₂` of `φ : E₁ → E₂` from a bound on `φ.dual.selmerGroup τ`, reusing `φ`'s own
  differential scaling `c` and `φ.realKummerRatio` directly.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain ValuativeRel
open TauCeti TauCeti.Isogeny
open TauTrack.GenusOneBSD TauTrack.Szpiro.Places TauTrack.Szpiro.Tamagawa
open scoped NumberField WithZero

namespace TauTrack.IsogenyBSD

/-! ### 1. Global minimality and Tamagawa invariants for `|Δ| = N^k` -/

section Minimality

/-- **An integral Weierstrass equation with `IsCoprime W.c₄ W.Δ` is globally minimal over `ℤ`.** -/
theorem isGlobalMinimal_of_coprime_c4_Δ (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    (hcop : IsCoprime W.c₄ W.Δ) : IsGlobalMinimal ℤ (W.baseChange ℚ) :=
  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) W hcop.symm

end Minimality

section TamagawaRatSpectrum

attribute [-instance] DivisionRing.toRatAlgebra

/-- **Local Tamagawa number `c_N = k` at `place ⟨N, hN⟩`** for any integral model with
`|W.Δ| = N^k` (`k > 0`, both signs `±N^k`) and an integral variable change landing in split
multiplicative reduction `I_k`. -/
theorem tamagawaNumberAt_of_split_Ik_abs (W : WeierstrassCurve ℤ) {N k : ℕ} (hN : N.Prime)
    (hk : 0 < k) (hΔ : |W.Δ| = (N : ℤ) ^ k) (C : VariableChange ℤ)
    (hterm : (C • W).IsTateTerminal (N : ℤ) (.I k))
    (hroot : (C • W).HasTateTangentRoot (N : ℤ)) :
    (W.baseChange ℚ).tamagawaNumberAt (place ⟨N, hN⟩) = k := by
  have hΔ0 : W.Δ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hΔ
    exact pow_ne_zero k (Nat.cast_ne_zero.mpr hN.ne_zero) hΔ.symm
  have : (W.baseChange ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [tamagawaNumberAt_eq_tateLocalIndex (place ⟨N, hN⟩) hN
    (irreducible_natCast_place ⟨N, hN⟩) W C hterm]
  exact tateLocalIndex_I_add_one_of_hasTateTangentRoot
    (hasTateTangentRoot_map_of_int (Int.castRingHom 𝒪[(place ⟨N, hN⟩).adicCompletion ℚ]) hroot) n

/-- **Local Tamagawa number `c_N = 1` at `place ⟨N, hN⟩`** for any integral model with
`|W.Δ| = N` (`W.Δ = ±N`) and an integral variable change landing in `I₁` (no tangent root witness
required). -/
theorem tamagawaNumberAt_of_I1_abs (W : WeierstrassCurve ℤ) {N : ℕ} (hN : N.Prime)
    (hΔ : |W.Δ| = (N : ℤ)) (C : VariableChange ℤ)
    (hterm : (C • W).IsTateTerminal (N : ℤ) (.I 1)) :
    (W.baseChange ℚ).tamagawaNumberAt (place ⟨N, hN⟩) = 1 := by
  have hΔ0 : W.Δ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hΔ
    exact (Nat.cast_ne_zero.mpr hN.ne_zero) hΔ.symm
  have : (W.baseChange ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  rw [tamagawaNumberAt_eq_tateLocalIndex (place ⟨N, hN⟩) hN
    (irreducible_natCast_place ⟨N, hN⟩) W C hterm]
  exact tateLocalIndex_I_one

end TamagawaRatSpectrum

attribute [instance] DivisionRing.toRatAlgebra

section TamagawaIntSpectrum

/-- Prefer the completion algebra structure `ℚ → ℚ_v` over `DivisionRing.toRatAlgebra`. -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletionInt
    (v : HeightOneSpectrum ℤ) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

local instance finiteQuotientInt (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

private theorem exists_integer_adicCompletion (v : HeightOneSpectrum ℤ) (n : ℤ) :
    ∃ y : 𝒪[v.adicCompletion ℚ],
      algebraMap 𝒪[v.adicCompletion ℚ] (v.adicCompletion ℚ) y =
        algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ) := by
  refine ⟨⟨algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ), ?_⟩, rfl⟩
  rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
  simp

private noncomputable def primeInt (N : ℕ) (hN : N.Prime) : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hN))

private theorem eq_primeInt_of_mem {N : ℕ} (hN : N.Prime) (v : HeightOneSpectrum ℤ)
    (hv : (N : ℤ) ∈ v.asIdeal) : v = primeInt N hN := by
  apply HeightOneSpectrum.ext
  have hle : (primeInt N hN).asIdeal ≤ v.asIdeal := by
    change Ideal.span {(N : ℤ)} ≤ v.asIdeal
    rwa [Ideal.span_singleton_le_iff_mem]
  exact ((primeInt N hN).isMaximal.eq_of_le v.isPrime.ne_top hle).symm

private theorem tamagawaNumberAt_int_of_notMem_abs (W : WeierstrassCurve ℤ) {N k : ℕ}
    (hΔ : |W.Δ| = (N : ℤ) ^ k) (v : HeightOneSpectrum ℤ) (hv : (N : ℤ) ∉ v.asIdeal) :
    (W.baseChange ℚ).tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ]
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := by
    refine isIntegral_of_exists_lift _ ?_ ?_ ?_ ?_ ?_ <;>
      simpa [WeierstrassCurve.baseChange, eq_intCast] using
        exists_integer_adicCompletion v _
  have hΔ' : v.valuation ℚ (W.baseChange ℚ).Δ = 1 := by
    have h1 : (W.baseChange ℚ).Δ = algebraMap ℤ ℚ W.Δ := by
      rw [show (W.baseChange ℚ).Δ = (W.map (algebraMap ℤ ℚ)).Δ from rfl, map_Δ]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    have habs : |W.Δ| ∈ v.asIdeal := by
      rcases abs_choice W.Δ with h' | h'
      · rwa [h']
      · rwa [h', neg_mem_iff]
    rw [hΔ] at habs
    exact hv (v.isPrime.mem_of_pow_mem k habs)
  have hE : (integralModel 𝒪[v.adicCompletion ℚ]
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic := by
    rw [isElliptic_iff]
    exact (isUnit_integer_adicCompletion_iff_valuation_eq_one ℤ v
      (by rw [integralModel_Δ_eq, show ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).Δ =
        ((W.baseChange ℚ).map (algebraMap ℚ (v.adicCompletion ℚ))).Δ from rfl, map_Δ])).mpr hΔ'
  have : ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).HasGoodReduction
      𝒪[v.adicCompletion ℚ] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 ((isElliptic_iff _).1 hE)
  exact (W.baseChange ℚ).tamagawaNumberAt_eq_one_of_hasGoodReduction v

private theorem irreducible_natCast_primeInt {N : ℕ} (hN : N.Prime) :
    Irreducible (N : 𝒪[(primeInt N hN).adicCompletion ℚ]) := by
  refine irreducible_natCast_of_valued (primeInt N hN) N ?_
  have hval : Valued.v (algebraMap ℚ ((primeInt N hN).adicCompletion ℚ) (N : ℚ)) =
      WithZero.exp (-1 : ℤ) := by
    refine ((primeInt N hN).valuedAdicCompletion_eq_valuation' (K := ℚ) (N : ℚ)).trans ?_
    have h : (N : ℚ) = algebraMap ℤ ℚ (N : ℤ) := by norm_cast
    rw [h, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_singleton (primeInt N hN)
        (Nat.cast_ne_zero.mpr hN.ne_zero) rfl]
  simpa [map_natCast] using hval

private theorem tamagawaProduct_eq_tateLocalIndex_abs (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic] {N k : ℕ} (hN : N.Prime) (hΔ : |W.Δ| = (N : ℤ) ^ k)
    (C : VariableChange ℤ) {s : ReductionSymbol} (hterm : (C • W).IsTateTerminal (N : ℤ) s) :
    (W.baseChange ℚ).tamagawaProduct (R := ℤ) =
      ((C • W).map (Int.castRingHom 𝒪[(primeInt N hN).adicCompletion ℚ])).tateLocalIndex
        (N : 𝒪[(primeInt N hN).adicCompletion ℚ]) s := by
  classical
  set vN := primeInt N hN
  rw [tamagawaProduct_eq_prod _ {vN} fun v hv ↦
    tamagawaNumberAt_int_of_notMem_abs W hΔ v fun h ↦
      hv (Finset.mem_singleton.2 (eq_primeInt_of_mem hN v h)), Finset.prod_singleton]
  let Kv := vN.adicCompletion ℚ
  let O := 𝒪[Kv]
  let W₀ : WeierstrassCurve O := (C • W).map (Int.castRingHom O)
  have hirr : Irreducible (N : O) := irreducible_natCast_primeInt hN
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(N : O)} := hirr.maximalIdeal_eq
  have hW : W₀.baseChange Kv = (C.map (algebraMap ℤ Kv)) • ((W.baseChange ℚ).baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, e1, e2,
      WeierstrassCurve.map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation Kv).valuationSubring :=
    inferInstanceAs (HenselianLocalRing O)
  have : Finite (IsLocalRing.ResidueField (valuation Kv).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[Kv])
  have : (W₀.baseChange Kv).IsElliptic := by rw [hW]; infer_instance
  have hdvd := hN.pow_dvd_intCast_iff (R := O) (.of_ne_zero hirr.ne_zero) hirr.not_isUnit
  have htermO : W₀.IsTateTerminal (N : O) s := by
    have h := (isTateTerminal_map_iff (W := C • W) (ϖ := (N : ℤ))
      (Int.castRingHom O) (s := s) (fun m x ↦ by simpa using hdvd m x)).2 hterm
    simpa [W₀] using h
  have hterm' : (integralModel O (W₀.baseChange Kv)).IsTateTerminal (N : O) s := by
    rwa [hint]
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation Kv) hϖ (s := s) hterm']
  change (integralModel O (W₀.baseChange Kv)).tateLocalIndex (N : O) s = W₀.tateLocalIndex (N : O) s
  rw [hint]

/-- **Global Tamagawa product `∏_v c_v = k`** for any integral Weierstrass model `W / ℤ` with
`|W.Δ| = N^k` (`N` prime, `k > 0`, covering both signs `W.Δ = ±N^k`) and an integral variable
change landing in split multiplicative reduction `I_k`. -/
theorem tamagawaProduct_of_split_Ik_abs (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    {N k : ℕ} (hN : N.Prime) (hk : 0 < k) (hΔ : |W.Δ| = (N : ℤ) ^ k) (C : VariableChange ℤ)
    (hterm : (C • W).IsTateTerminal (N : ℤ) (.I k))
    (hroot : (C • W).HasTateTangentRoot (N : ℤ)) :
    (W.baseChange ℚ).tamagawaProduct (R := ℤ) = k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [tamagawaProduct_eq_tateLocalIndex_abs W hN hΔ C hterm]
  exact tateLocalIndex_I_add_one_of_hasTateTangentRoot
    (hasTateTangentRoot_map_of_int
      (Int.castRingHom 𝒪[(primeInt N hN).adicCompletion ℚ]) hroot) n

/-- **Global Tamagawa product `∏_v c_v = 1`** for any integral Weierstrass model `W / ℤ` with
`|W.Δ| = N` (`W.Δ = ±N`, `N` prime) and an integral variable change landing in type `I₁` (no
`HasTateTangentRoot` witness required). -/
theorem tamagawaProduct_of_I1_abs (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    {N : ℕ} (hN : N.Prime) (hΔ : |W.Δ| = (N : ℤ)) (C : VariableChange ℤ)
    (hterm : (C • W).IsTateTerminal (N : ℤ) (.I 1)) :
    (W.baseChange ℚ).tamagawaProduct (R := ℤ) = 1 := by
  rw [tamagawaProduct_eq_tateLocalIndex_abs W hN (by simpa using hΔ : |W.Δ| = (N : ℤ) ^ 1) C hterm]
  exact tateLocalIndex_I_one

end TamagawaIntSpectrum

/-! ### 2. Odd-degree real Kummer ratio -/

section RealKummer

private theorem mapAlong_injective {R S : Type*} [CommRing R] [CommRing S] {W : WeierstrassCurve R}
    (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective
      (Affine.Point.mapAlong f hf : W.toAffine.Point → (W.map f).toAffine.Point) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · simp [Affine.Point.mapAlong] at hPQ
  · simp [Affine.Point.mapAlong] at hPQ
  · simp only [Affine.Point.mapAlong, Affine.Point.some.injEq] at hPQ
    obtain ⟨hx, hy⟩ := hPQ
    cases hf hx
    cases hf hy
    rfl

/-- **An odd-degree isogeny over `ℚ` is surjective on real points.** -/
theorem range_pointMapHom_real_eq_top_of_odd_degree [DecidableEq ℝ]
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hodd : Odd φ.degree) :
    (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.range = ⊤ := by
  have hdeg : Odd (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).degree := by
    simpa [Hom.degree_ofIsogeny, Isogeny.degree_map] using hodd
  have hsurj : Function.Surjective (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMap :=
    by convert Hom.pointMap_surjective_of_odd_degree (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))) hdeg
  rw [eq_top_iff]
  rintro P -
  obtain ⟨Q, rfl⟩ := hsurj P
  exact ⟨Q, Hom.pointMapHom_apply _ Q⟩

/-- **Real Kummer ratio of an odd-degree isogeny over `ℚ`**: since `φ` is surjective on real points,
`φ.realKummerRatio = (#ker φ_ℝ)⁻¹`. -/
theorem realKummerRatio_of_odd_degree [DecidableEq ℝ]
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) (hodd : Odd φ.degree) :
    φ.realKummerRatio =
      (Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker : ℚ)⁻¹ := by
  rw [realKummerRatio_def, kummerRatio_def,
    range_pointMapHom_real_eq_top_of_odd_degree φ hodd, AddSubgroup.index_top]
  simp

/-- The rational kernel of `φ` embeds into its real kernel, so `#ker(φ_ℚ) ≤ #ker(φ_ℝ)`. -/
theorem natCard_ker_le_natCard_ker_real [DecidableEq ℝ]
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) :
    Nat.card (Hom.ofIsogeny φ).pointMapHom.ker ≤
      Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker := by
  have : Finite (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker :=
    (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero _)
  let fR := algebraMap ℚ ℝ
  let ι : (Hom.ofIsogeny φ).pointMapHom.ker →
      (Hom.ofIsogeny (φ.map fR)).pointMapHom.ker := fun P ↦
    ⟨Affine.Point.mapAlong fR fR.injective P.1, by
      rw [Hom.mem_ker_pointMapHom_iff, ← Hom.ofIsogeny_map, Hom.pointMap_map,
        (Hom.mem_ker_pointMapHom_iff _ _).mp P.2, Affine.Point.mapAlong_zero]⟩
  have hι : Function.Injective ι := fun P Q hPQ ↦
    Subtype.ext (mapAlong_injective fR fR.injective (congrArg Subtype.val hPQ))
  exact Nat.card_le_card_of_injective ι hι

/-- The real kernel of `φ` has at most `deg φ` points. -/
theorem natCard_ker_real_le_degree [DecidableEq ℝ]
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) :
    Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker ≤ φ.degree := by
  have hdeg : ((φ.map (algebraMap ℚ ℝ)).degree : ℝ) ≠ 0 := by
    rw [Isogeny.degree_map]
    exact Nat.cast_ne_zero.mpr φ.degree_ne_zero
  simpa [Isogeny.degree_map] using
    TauTrack.Szpiro.LocalCondition.natCard_ker_le_degree (φ.map (algebraMap ℚ ℝ)) hdeg

/-- **Real Kummer ratio when an odd-degree isogeny has full rational kernel**: if `deg φ = p` is
odd and `#ker(φ_ℚ) = p`, then `#ker(φ_ℝ) = p` and `φ.realKummerRatio = (p : ℚ)⁻¹`. -/
theorem realKummerRatio_of_odd_prime_rational_ker
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) {p : ℕ} (hdeg : φ.degree = p) (hodd : Odd p)
    (hker : Nat.card (Hom.ofIsogeny φ).pointMapHom.ker = p) :
    φ.realKummerRatio = (p : ℚ)⁻¹ := by
  classical
  rw [realKummerRatio_of_odd_degree φ (hdeg ▸ hodd)]
  have h1 : p ≤ Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker :=
    hker ▸ natCard_ker_le_natCard_ker_real φ
  have h2 : Nat.card (Hom.ofIsogeny (φ.map (algebraMap ℚ ℝ))).pointMapHom.ker ≤ p :=
    hdeg ▸ natCard_ker_real_le_degree φ
  rw [le_antisymm h2 h1]

end RealKummer

/-! ### 3. General rank-0 BSD transfer along an isogeny -/

section BSDTransfer

/-- Isogenous elliptic curves over `ℚ` have the same Mordell–Weil rank. -/
theorem finrank_point_eq_of_isogeny {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) :
    Module.finrank ℤ E₁.toAffine.Point = Module.finrank ℤ E₂.toAffine.Point := by
  rw [← finrank_quotient_eq_of_le_torsion (M' := Submodule.torsion ℤ E₁.toAffine.Point) le_rfl,
    ← finrank_quotient_eq_of_le_torsion (M' := Submodule.torsion ℤ E₂.toAffine.Point) le_rfl]
  exact Hom.finrank_pointModTorsion_eq (f := Hom.ofIsogeny φ) (Hom.ofIsogeny_ne_zero φ)

/-- When a rational elliptic curve has Mordell–Weil rank 0, every rational point is torsion, so
`#E(ℚ) = #E(ℚ)_tors`. -/
theorem card_point_eq_card_torsion_of_finrank_eq_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hrank : Module.finrank ℤ E.toAffine.Point = 0) :
    Nat.card E.toAffine.Point = Nat.card (AddCommGroup.torsion E.toAffine.Point) := by
  have hfg : AddGroup.FG E.toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := E.toAffine)
  have : Module.Finite ℤ E.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  have htor : Module.IsTorsion ℤ E.toAffine.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp hrank
  have htop : AddCommGroup.torsion E.toAffine.Point = ⊤ := by
    rw [eq_top_iff]
    intro P _
    obtain ⟨⟨n, hn⟩, hnp⟩ := @htor P
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have hnat : n.natAbs • P = 0 := by
      rcases Int.natAbs_eq n with h | h
      · have h' : (n.natAbs : ℤ) • P = 0 := by rwa [← h]
        rwa [natCast_zsmul] at h'
      · have h' : (-(n.natAbs : ℤ)) • P = 0 := by rwa [← h]
        rw [neg_zsmul, natCast_zsmul, neg_eq_zero] at h'
        exact h'
    exact (AddCommGroup.mem_torsion _).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n.natAbs, Int.natAbs_pos.mpr hn0, hnat⟩)
  rw [← Nat.card_congr AddSubgroup.topEquiv.toEquiv, ← htop]

/-- A rank-0 rational elliptic curve has regulator `1`. -/
theorem regulator_eq_one_of_finrank_point_eq_zero {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (hrank : Module.finrank ℤ E.toAffine.Point = 0) : E.toAffine.regulator = 1 := by
  refine Affine.regulator_eq_one_of_finrank_eq_zero (W := E.toAffine) ?_
  have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ E.toAffine.Point)
  rw [hrank] at hle
  exact Nat.le_zero.1 hle

/-- `formal-conjectures`'s `tateShafarevich` is trivial whenever Tau Ceti's `E.sha` is trivial. -/
theorem tateShafarevich_eq_bot_of_sha_eq_bot (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : E.sha = ⊥) : BSDBridge.FormalConjectures.tateShafarevich E.toAffine = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have h0 : BSDBridge.tateShafarevichEquivSha E ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    set y := (BSDBridge.tateShafarevichEquivSha E ⟨x, hx⟩).val
    have hmem : y ∈ E.sha := (BSDBridge.tateShafarevichEquivSha E ⟨x, hx⟩).property
    rw [h, AddSubgroup.mem_bot] at hmem
    exact hmem
  exact congrArg Subtype.val ((BSDBridge.tateShafarevichEquivSha E).map_eq_zero_iff.mp h0)

/-- Entire analytic continuation of `L(E, s)` transfers across an isogeny. -/
theorem exists_isContinuationOn_univ_iff_of_isogeny {E₁ E₂ : WeierstrassCurve ℚ}
    [E₁.IsElliptic] [E₂.IsElliptic] (φ : Isogeny E₁.toAffine E₂.toAffine) :
    (∃ F, LSeries.IsContinuationOn ((↑) ∘ E₁.LFunction) F Set.univ) ↔
      (∃ F, LSeries.IsContinuationOn ((↑) ∘ E₂.LFunction) F Set.univ) := by
  rw [φ.LFunction_eq]

/-- Entire analytic continuation of `L(E₂, s)` transfers to `L(E₁, s)` along `φ : E₁ → E₂`. -/
theorem exists_isContinuationOn_univ_of_isogeny {E₁ E₂ : WeierstrassCurve ℚ}
    [E₁.IsElliptic] [E₂.IsElliptic] (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₂.LFunction) F Set.univ) :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₁.LFunction) F Set.univ :=
  (exists_isContinuationOn_univ_iff_of_isogeny φ).mpr hcont

/-- **`[E₂(K) : φ(E₁(K))] ≤ #Sel_φ(E₁/K)`** for any isogeny over a number field `K`. -/
theorem index_range_le_card_selmerGroup {K : Type*} [Field K] [NumberField K]
    [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine)
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    (Hom.ofIsogeny φ).pointMapHom.range.index ≤ Nat.card (φ.selmerGroup τ) := by
  have : Finite (φ.selmerGroup τ) := φ.finite_selmerGroup_place τ
  have hpos : 0 < Nat.card (φ.selmerGroup τ) := Nat.card_pos
  have hcard := φ.card_selmerGroup τ
  have hker_pos : 0 < Nat.card (φ.shafarevichTateGroupKer τ) := by
    by_contra h
    simp only [not_lt, Nat.le_zero] at h
    rw [h, mul_zero] at hcard
    omega
  rw [hcard]
  exact Nat.le_mul_of_pos_right _ hker_pos

/-- **`Ш(E₁) = 0` from `Ш(E₂) = 0` and `#Sel_φ(E₁/K) ≤ [E₂(K) : φ(E₁(K))]`**. -/
theorem sha_eq_bot_of_card_selmerGroup_le_index {K : Type*} [Field K] [NumberField K]
    [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine)
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    (hsel : Nat.card (φ.selmerGroup τ) ≤ (Hom.ofIsogeny φ).pointMapHom.range.index)
    (h₂ : W₂.sha = ⊥) : W₁.sha = ⊥ :=
  Linkups.Isogeny11.sha_eq_bot_of_card_selmerGroup_eq_index φ τ
    (le_antisymm hsel (index_range_le_card_selmerGroup φ τ)) h₂

/-- **Equality of BSD quotients along an isogeny of rank-0 globally minimal curves with `Ш = 0`**:
from `Ω₂ = |c| · Ω₁ · r_ℝ`, `Reg₁ = Reg₂ = 1`, `#Ш₁ = #Ш₂ = 1`, and the rational transfer identity
`|c| · r_ℝ · c(E₂) · #E₁(ℚ)_tors² = c(E₁) · #E₂(ℚ)_tors²`, we deduce `E₁.bsdQuotient = E₂.bsdQuotient`. -/
theorem bsdQuotient_eq_of_isogeny_of_rank_zero
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hmin₁ : IsGlobalMinimal ℤ E₁) (hmin₂ : IsGlobalMinimal ℤ E₂)
    (hrank₁ : Module.finrank ℤ E₁.toAffine.Point = 0)
    (hsha₁ : E₁.sha = ⊥) (hsha₂ : E₂.sha = ⊥)
    {c : ℚ}
    (hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      c • invariantDifferential E₁.toAffine)
    (htransfer : |(c : ℝ)| * (φ.realKummerRatio : ℝ) * (E₂.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₁.toAffine.Point) : ℝ) ^ 2 =
      (E₁.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₂.toAffine.Point) : ℝ) ^ 2) :
    ∀ [Finite E₁.sha] [Finite E₂.sha], E₁.bsdQuotient = E₂.bsdQuotient := by
  intro _ _
  have hΩ := abs_mul_minimalRealPeriod_mul_realKummerRatio_of_isGlobalMinimal φ hc hmin₁ hmin₂
  have hrank₂ : Module.finrank ℤ E₂.toAffine.Point = 0 :=
    (finrank_point_eq_of_isogeny φ).symm.trans hrank₁
  have hreg₁ : E₁.toAffine.regulator = 1 := regulator_eq_one_of_finrank_point_eq_zero hrank₁
  have hreg₂ : E₂.toAffine.regulator = 1 := regulator_eq_one_of_finrank_point_eq_zero hrank₂
  have hcard₁ : Nat.card E₁.sha = 1 := by rw [hsha₁]; exact AddSubgroup.card_bot
  have hcard₂ : Nat.card E₂.sha = 1 := by rw [hsha₂]; exact AddSubgroup.card_bot
  have := WeierstrassCurve.Affine.finite_torsion (W := E₁.toAffine)
  have := WeierstrassCurve.Affine.finite_torsion (W := E₂.toAffine)
  have ht₁ : (Nat.card (AddCommGroup.torsion E₁.toAffine.Point) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ht₂ : (Nat.card (AddCommGroup.torsion E₂.toAffine.Point) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [bsdQuotient_def, bsdQuotient_def, hreg₁, hreg₂, hcard₁, hcard₂]
  simp only [Nat.cast_one, mul_one]
  rw [← hΩ]
  field_simp
  linear_combination -E₁.minimalRealPeriod * htransfer

/-- **Symmetric rank-0 `BirchSwinnertonDyer` transfer along an isogeny.** -/
theorem birchSwinnertonDyer_iff_of_isogeny_of_rank_zero
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hmin₁ : IsGlobalMinimal ℤ E₁) (hmin₂ : IsGlobalMinimal ℤ E₂)
    (hrank₁ : Module.finrank ℤ E₁.toAffine.Point = 0)
    (hsha₁ : E₁.sha = ⊥) (hsha₂ : E₂.sha = ⊥)
    {c : ℚ}
    (hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      c • invariantDifferential E₁.toAffine)
    (htransfer : |(c : ℝ)| * (φ.realKummerRatio : ℝ) * (E₂.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₁.toAffine.Point) : ℝ) ^ 2 =
      (E₁.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₂.toAffine.Point) : ℝ) ^ 2) :
    E₁.BirchSwinnertonDyer ↔ E₂.BirchSwinnertonDyer :=
  birchSwinnertonDyer_iff_of_bsdQuotient_eq φ
    (bsdQuotient_eq_of_isogeny_of_rank_zero φ hmin₁ hmin₂ hrank₁ hsha₁ hsha₂ hc htransfer)

/-- **Symmetric rank-0 `StrongBSD` transfer along an isogeny** (in `formal-conjectures`'s
vocabulary). -/
theorem strongBSD_iff_of_isogeny_of_rank_zero
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hmin₁ : IsGlobalMinimal ℤ E₁) (hmin₂ : IsGlobalMinimal ℤ E₂)
    (hrank₁ : Module.finrank ℤ E₁.toAffine.Point = 0)
    (hsha₁ : E₁.sha = ⊥) (hsha₂ : E₂.sha = ⊥)
    {c : ℚ}
    (hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      c • invariantDifferential E₁.toAffine)
    (htransfer : |(c : ℝ)| * (φ.realKummerRatio : ℝ) * (E₂.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₁.toAffine.Point) : ℝ) ^ 2 =
      (E₁.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₂.toAffine.Point) : ℝ) ^ 2)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₂.LFunction) F Set.univ) :
    BSDBridge.FormalConjectures.StrongBSD E₁.toAffine ↔
      BSDBridge.FormalConjectures.StrongBSD E₂.toAffine :=
  Linkups.Isogeny11.strongBSD_iff_of_isogeny φ hcont
    (bsdQuotient_eq_of_isogeny_of_rank_zero φ hmin₁ hmin₂ hrank₁ hsha₁ hsha₂ hc htransfer)

/-- **One-shot rank-0 `StrongBSD` transfer to the source `E₁` of `φ : E₁ → E₂`**:
given global minimality, rank 0, `Ш(E₂) = ⊥`, `BirchSwinnertonDyer` and entire continuation for
`E₂`, a sharp Selmer bound `#Sel_φ(E₁) ≤ [E₂(ℚ) : φ(E₁(ℚ))]`, and the finite transfer identity,
conclude unconditionally `rank E₁ = 0`, `Ш(E₁) = ⊥`, `E₁.BirchSwinnertonDyer`, and
`FormalConjectures.StrongBSD E₁.toAffine`. -/
theorem strongBSD_of_isogeny_of_selmer_le
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hmin₁ : IsGlobalMinimal ℤ E₁) (hmin₂ : IsGlobalMinimal ℤ E₂)
    (hrank₂ : Module.finrank ℤ E₂.toAffine.Point = 0)
    (hsha₂ : E₂.sha = ⊥)
    (hBSD₂ : E₂.BirchSwinnertonDyer)
    (hcont₂ : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₂.LFunction) F Set.univ)
    (τ : ∀ v : GlobalNumberFields.Place ℚ,
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (hsel : Nat.card (φ.selmerGroup τ) ≤ (Hom.ofIsogeny φ).pointMapHom.range.index)
    {c : ℚ}
    (hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      c • invariantDifferential E₁.toAffine)
    (htransfer : |(c : ℝ)| * (φ.realKummerRatio : ℝ) * (E₂.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₁.toAffine.Point) : ℝ) ^ 2 =
      (E₁.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₂.toAffine.Point) : ℝ) ^ 2) :
    Module.finrank ℤ E₁.toAffine.Point = 0 ∧
      E₁.sha = ⊥ ∧
      E₁.BirchSwinnertonDyer ∧
      BSDBridge.FormalConjectures.StrongBSD E₁.toAffine := by
  have hrank₁ : Module.finrank ℤ E₁.toAffine.Point = 0 :=
    (finrank_point_eq_of_isogeny φ).trans hrank₂
  have hsha₁ : E₁.sha = ⊥ := sha_eq_bot_of_card_selmerGroup_le_index φ τ hsel hsha₂
  have hBSD₁ : E₁.BirchSwinnertonDyer :=
    (birchSwinnertonDyer_iff_of_isogeny_of_rank_zero φ hmin₁ hmin₂ hrank₁ hsha₁ hsha₂ hc
      htransfer).mpr hBSD₂
  have : Finite E₁.sha := by rw [hsha₁]; infer_instance
  have hStrong₁ : BSDBridge.FormalConjectures.StrongBSD E₁.toAffine :=
    BSDBridge.strongBSD_of_birchSwinnertonDyer E₁ hBSD₁
      (exists_isContinuationOn_univ_of_isogeny φ hcont₂)
  exact ⟨hrank₁, hsha₁, hBSD₁, hStrong₁⟩

/-- Equality-hypothesis variant of `strongBSD_of_isogeny_of_selmer_le`. -/
theorem strongBSD_of_isogeny_of_selmer_eq
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hmin₁ : IsGlobalMinimal ℤ E₁) (hmin₂ : IsGlobalMinimal ℤ E₂)
    (hrank₂ : Module.finrank ℤ E₂.toAffine.Point = 0)
    (hsha₂ : E₂.sha = ⊥)
    (hBSD₂ : E₂.BirchSwinnertonDyer)
    (hcont₂ : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₂.LFunction) F Set.univ)
    (τ : ∀ v : GlobalNumberFields.Place ℚ,
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (hsel : Nat.card (φ.selmerGroup τ) = (Hom.ofIsogeny φ).pointMapHom.range.index)
    {c : ℚ}
    (hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      c • invariantDifferential E₁.toAffine)
    (htransfer : |(c : ℝ)| * (φ.realKummerRatio : ℝ) * (E₂.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₁.toAffine.Point) : ℝ) ^ 2 =
      (E₁.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₂.toAffine.Point) : ℝ) ^ 2) :
    Module.finrank ℤ E₁.toAffine.Point = 0 ∧
      E₁.sha = ⊥ ∧
      E₁.BirchSwinnertonDyer ∧
      BSDBridge.FormalConjectures.StrongBSD E₁.toAffine :=
  strongBSD_of_isogeny_of_selmer_le φ hmin₁ hmin₂ hrank₂ hsha₂ hBSD₂ hcont₂ τ hsel.le hc htransfer

/-- **One-shot rank-0 `StrongBSD` transfer to the target `E₂` of `φ : E₁ → E₂`**:
when `φ` goes FROM the known curve `E₁` TO the target curve `E₂`, a sharp bound on the dual
Selmer group `#Sel_φ̂(E₂) ≤ [E₁(ℚ) : φ̂(E₂(ℚ))]` yields `rank E₂ = 0`, `Ш(E₂) = ⊥`,
`E₂.BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD E₂.toAffine`, using `φ`'s own
differential scaling `c` and `φ.realKummerRatio` directly. -/
theorem strongBSD_target_of_isogeny_of_dual_selmer_le
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hmin₁ : IsGlobalMinimal ℤ E₁) (hmin₂ : IsGlobalMinimal ℤ E₂)
    (hrank₁ : Module.finrank ℤ E₁.toAffine.Point = 0)
    (hsha₁ : E₁.sha = ⊥)
    (hBSD₁ : E₁.BirchSwinnertonDyer)
    (hcont₁ : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₁.LFunction) F Set.univ)
    (τ : ∀ v : GlobalNumberFields.Place ℚ,
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (hsel : Nat.card (φ.dual.selmerGroup τ) ≤ (Hom.ofIsogeny φ.dual).pointMapHom.range.index)
    {c : ℚ}
    (hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      c • invariantDifferential E₁.toAffine)
    (htransfer : |(c : ℝ)| * (φ.realKummerRatio : ℝ) * (E₂.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₁.toAffine.Point) : ℝ) ^ 2 =
      (E₁.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₂.toAffine.Point) : ℝ) ^ 2) :
    Module.finrank ℤ E₂.toAffine.Point = 0 ∧
      E₂.sha = ⊥ ∧
      E₂.BirchSwinnertonDyer ∧
      BSDBridge.FormalConjectures.StrongBSD E₂.toAffine := by
  have hrank₂ : Module.finrank ℤ E₂.toAffine.Point = 0 :=
    (finrank_point_eq_of_isogeny φ).symm.trans hrank₁
  have hsha₂ : E₂.sha = ⊥ := sha_eq_bot_of_card_selmerGroup_le_index φ.dual τ hsel hsha₁
  have hBSD₂ : E₂.BirchSwinnertonDyer :=
    (birchSwinnertonDyer_iff_of_isogeny_of_rank_zero φ hmin₁ hmin₂ hrank₁ hsha₁ hsha₂ hc
      htransfer).mp hBSD₁
  have : Finite E₂.sha := by rw [hsha₂]; infer_instance
  have hcont₂ : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₂.LFunction) F Set.univ :=
    (exists_isContinuationOn_univ_iff_of_isogeny φ).mp hcont₁
  have hStrong₂ : BSDBridge.FormalConjectures.StrongBSD E₂.toAffine :=
    BSDBridge.strongBSD_of_birchSwinnertonDyer E₂ hBSD₂ hcont₂
  exact ⟨hrank₂, hsha₂, hBSD₂, hStrong₂⟩

/-- Equality-hypothesis variant of `strongBSD_target_of_isogeny_of_dual_selmer_le`. -/
theorem strongBSD_target_of_isogeny_of_dual_selmer_eq
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (hmin₁ : IsGlobalMinimal ℤ E₁) (hmin₂ : IsGlobalMinimal ℤ E₂)
    (hrank₁ : Module.finrank ℤ E₁.toAffine.Point = 0)
    (hsha₁ : E₁.sha = ⊥)
    (hBSD₁ : E₁.BirchSwinnertonDyer)
    (hcont₁ : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E₁.LFunction) F Set.univ)
    (τ : ∀ v : GlobalNumberFields.Place ℚ,
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (hsel : Nat.card (φ.dual.selmerGroup τ) = (Hom.ofIsogeny φ.dual).pointMapHom.range.index)
    {c : ℚ}
    (hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      c • invariantDifferential E₁.toAffine)
    (htransfer : |(c : ℝ)| * (φ.realKummerRatio : ℝ) * (E₂.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₁.toAffine.Point) : ℝ) ^ 2 =
      (E₁.tamagawaProduct (R := ℤ) : ℝ) *
        (Nat.card (AddCommGroup.torsion E₂.toAffine.Point) : ℝ) ^ 2) :
    Module.finrank ℤ E₂.toAffine.Point = 0 ∧
      E₂.sha = ⊥ ∧
      E₂.BirchSwinnertonDyer ∧
      BSDBridge.FormalConjectures.StrongBSD E₂.toAffine :=
  strongBSD_target_of_isogeny_of_dual_selmer_le φ hmin₁ hmin₂ hrank₁ hsha₁ hBSD₁ hcont₁ τ hsel.le
    hc htransfer

end BSDTransfer

end TauTrack.IsogenyBSD
