/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.LargeImage.TorsionCoeffBridge
public import TauTrack.Kolyvagin.MainGood
public import TauTrack.Kolyvagin.UnramifiedSplitNode
public import TauTrack.HeegnerBridge.Instances.Bridge17
public import TauTrack.GenusOneBSD.Selmer19a3
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product

/-!
# General prime-level invariants and instantiations for `19a1`, `17a1`, `19a3`, and `11a1`

This module proves uniform prime-level theorems for semistable elliptic curves `W / ℤ` of
prime-power discriminant `Δ = −N^k` and instantiates them for Cremona's curves `19a1`, `17a1`,
`19a3`, and (where cheap) `11a1`:

## A. Large Galois image (`ρ̄_{E,p}` surjective)
* `galRep_surjective_of_prime_power_disc`, `rhoBarSurjective_of_prime_power_disc`:
  for `W / ℤ` with `Δ = −N^k` (`N ≠ 2` prime), `IsCoprime W.c₄ W.Δ`, and any odd prime `p`
  with `p ∤ k` and `a₂(W) ≢ 3 (mod p)`, both `LargeImage.galRep (W⁄ℚ) p` and
  `Kolyvagin.RhoBarSurjective (W⁄ℚ) p` hold.
* Instantiations: `galRep_surjective_19a1`, `rhoBarSurjective_19a1` (`p ≠ 2, 3`),
  `galRep_surjective_17a1`, `rhoBarSurjective_17a1` (`p ≠ 2`).

## B. Tamagawa numbers and rational torsion orders
* `tamagawaNumberAt_of_split_Ik`, `tamagawaProduct_of_split_Ik`:
  for `W / ℤ` with `Δ = −N^k` (`k > 0`) and an integral variable change landing in
  `IsTateTerminal N (.I k)` with `HasTateTangentRoot`, we have `c_N = k` and `∏_v c_v = k`.
* Instantiations: `tamagawaNumberAt_19_E19Q = 3`, `tamagawaProduct_E19Q = 3`,
  `tamagawaNumberAt_19_curve19a3 = 1`, `tamagawaNumberAt_17_E17Q = 4`,
  `tamagawaProduct_E17Q = 4`.
* `card_torsion_dvd_card_zmod`: general reduction bound `#E(ℚ)_tors ∣ #E(𝔽_q)` for odd good `q`.
* Instantiations: `card_torsion_E19Q = 3`, `card_torsion_E17Q = 4`.

## C. Kolyvagin local hypothesis `(h3)` over any quadratic Galois field `K` where `N` splits
* `localCondition_of_split_Ik`: exact `(h3)` predicate of
  `Kolyvagin.kolyvagin_over_rat_of_sign_neg_one_of_good` for any prime `p ≠ N` coprime to `k` and
  `N − 1`.
* `localCondition_ne_N_of_prime_power_disc`: exact `(h3)` predicate of
  `Kolyvagin.kolyvagin_over_rat_of_sign_neg_one_of_local` at `p = N`.
* Instantiations: `localCondition_E19Q`, `localCondition_E19Q_at_19`,
  `localCondition_E17Q`, `localCondition_E17Q_at_17`.

## D. Local descent vanishing `DescentClassesVanishAt` at `p = N` via split node
* `descentClassesVanishAt_of_splitNode`: over any quadratic number field `K`, for `W / ℤ` with
  `Δ = −N^k`, `4 < N`, `2k < 12`, `2k < N`, and an integer split-node witness `(x₀, y₀, α)`,
  `Kolyvagin.DescentClassesVanishAt (W⁄ℚ) N w` holds at every place `w ∣ N`.
* Instantiations: `descentClassesVanishAt_E19Q`, `descentClassesVanishAt_E17Q`, and
  `descentClassesVanishAt_curve11a2_via_splitNode`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain ValuativeRel IsLocalRing
open TauCeti TauCeti.WorkedExamples
open TauTrack.BSDLadder TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin
open TauTrack.Szpiro.Places TauTrack.Szpiro.Tamagawa
open scoped NumberField WithZero

namespace TauTrack.GenusOneBSD

/-! ### Part A: General large Galois image for prime-power discriminant -/

section LargeImage

/-- `v_N(−N^k) = k` for any prime `N`. -/
theorem padicValInt_neg_prime_pow {N : ℕ} [Fact N.Prime] (k : ℕ) :
    padicValInt N (-(N : ℤ) ^ k) = k := by
  rw [padicValInt, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.multiplicity_prime_pow k

/-- **General surjectivity of `ρ̄_{E,p}` for semistable curves with `Δ = −N^k`** (`N ≠ 2` prime):
if `IsCoprime W.c₄ W.Δ`, `p` is an odd prime with `p ∤ k`, and `a₂(W) ≢ 3 (mod p)`, then
`LargeImage.galRep (W⁄ℚ) p` is surjective. -/
theorem galRep_surjective_of_prime_power_disc (W : WeierstrassCurve ℤ) {N k : ℕ}
    [hN : Fact N.Prime] (hN2 : N ≠ 2) (hΔ : W.Δ = -(N : ℤ) ^ k) (hcop : IsCoprime W.c₄ W.Δ)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpk : ¬ p ∣ k)
    (htr : ((W⁄(ZMod 2)).frobeniusTrace : ZMod p) ≠ 3) :
    Function.Surjective (LargeImage.galRep (W⁄ℚ) p) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.out.ne_zero
  have hk0 : k ≠ 0 := fun h ↦ hpk (h ▸ dvd_zero p)
  have hΔ0 : W.Δ ≠ 0 := by
    rw [hΔ]
    exact neg_ne_zero.mpr (pow_ne_zero k hN0)
  have hΔ2 : ¬ ((2 : ℕ) : ℤ) ∣ W.Δ := by
    rw [hΔ, dvd_neg, ← Nat.cast_pow, Int.natCast_dvd_natCast]
    intro hdvd
    exact hN2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hN.out).mp
      (Nat.prime_two.dvd_of_dvd_pow hdvd)).symm
  have hΔN : ((N : ℕ) : ℤ) ∣ W.Δ := by
    rw [hΔ, dvd_neg]
    exact dvd_pow_self (N : ℤ) hk0
  have hv : ¬ p ∣ padicValInt N W.Δ := by
    rw [hΔ, padicValInt_neg_prime_pow]
    exact hpk
  have htr' : ((W⁄(ZMod 2)).frobeniusTrace : ZMod p) ≠ 1 + ((2 : ℕ) : ZMod p) := by
    rwa [show (1 : ZMod p) + ((2 : ℕ) : ZMod p) = 3 by norm_num]
  exact LargeImage.galRep_surjective (ℓ := 2) (r := N) W hp2 hΔ0 hcop (Ne.symm hp2) hΔ2 htr'
    hΔN hv

/-- **General `Kolyvagin.RhoBarSurjective (W⁄ℚ) p`** under the hypotheses of
`galRep_surjective_of_prime_power_disc`. -/
theorem rhoBarSurjective_of_prime_power_disc (W : WeierstrassCurve ℤ) {N k : ℕ}
    [hN : Fact N.Prime] (hN2 : N ≠ 2) (hΔ : W.Δ = -(N : ℤ) ^ k) (hcop : IsCoprime W.c₄ W.Δ)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpk : ¬ p ∣ k)
    (htr : ((W⁄(ZMod 2)).frobeniusTrace : ZMod p) ≠ 3) :
    Kolyvagin.RhoBarSurjective (W⁄ℚ) p := by
  have hΔ0 : W.Δ ≠ 0 := by
    rw [hΔ]
    exact neg_ne_zero.mpr (pow_ne_zero k (Nat.cast_ne_zero.mpr hN.out.ne_zero))
  have : (W⁄ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  exact LargeImage.torsionCoeff_surjective (W⁄ℚ) p
    (galRep_surjective_of_prime_power_disc W hN2 hΔ hcop hp2 hpk htr)

/-! #### Instantiations for `19a1` and `17a1` -/

theorem c₄_curve19a1 : Level19.curve19a1.c₄ = 448 := by
  simp [c₄, b₂, b₄]

theorem isCoprime_c₄_Δ_curve19a1 : IsCoprime Level19.curve19a1.c₄ Level19.curve19a1.Δ := by
  rw [c₄_curve19a1, Level19.Δ_curve19a1, Int.isCoprime_iff_gcd_eq_one]
  norm_num

theorem c₄_curve17a1 : Level17.curve17a1.c₄ = 33 := by
  simp [c₄, b₂, b₄]

theorem isCoprime_c₄_Δ_curve17a1 : IsCoprime Level17.curve17a1.c₄ Level17.curve17a1.Δ := by
  rw [c₄_curve17a1, Level17.Δ_curve17a1, Int.isCoprime_iff_gcd_eq_one]
  norm_num

/-- **`ρ̄_{19a1,p}` is onto `GL(E[p])`** for every prime `p ≠ 2, 3`. -/
theorem galRep_surjective_19a1 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Function.Surjective (LargeImage.galRep Level19.E19Q p) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hΔ : Level19.curve19a1.Δ = -(19 : ℤ) ^ 3 := by rw [Level19.Δ_curve19a1]; norm_num
  have hp3' : ¬ p ∣ 3 := fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h)
  have htr2 : ((Level19.curve19a1⁄(ZMod 2)).frobeniusTrace : ZMod p) ≠ 3 := by
    change (((Level19.curve19a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℤ) : ZMod p) ≠ 3
    rw [Level19.frobeniusTrace_curve19a1_two, Int.cast_zero]
    intro h
    exact hp3' ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h.symm))
  exact galRep_surjective_of_prime_power_disc Level19.curve19a1 (N := 19) (k := 3)
    (by norm_num) hΔ isCoprime_c₄_Δ_curve19a1 hp2 hp3' htr2

/-- **`Kolyvagin.RhoBarSurjective E19Q p`** for every prime `p ≠ 2, 3`. -/
theorem rhoBarSurjective_19a1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Kolyvagin.RhoBarSurjective Level19.E19Q p :=
  LargeImage.torsionCoeff_surjective Level19.E19Q p (galRep_surjective_19a1 hp2 hp3)

/-- **`ρ̄_{17a1,p}` is onto `GL(E[p])`** for every odd prime `p`. -/
theorem galRep_surjective_17a1 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Surjective (LargeImage.galRep Level17.E17Q p) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hΔ : Level17.curve17a1.Δ = -(17 : ℤ) ^ 4 := by rw [Level17.Δ_curve17a1]; norm_num
  have hp4 : ¬ p ∣ 4 := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      (hp.out.dvd_of_dvd_pow (n := 2) (by simpa using h)))
  have htr2 : ((Level17.curve17a1⁄(ZMod 2)).frobeniusTrace : ZMod p) ≠ 3 := by
    change (((Level17.curve17a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℤ) : ZMod p) ≠ 3
    rw [Level17.frobeniusTrace_curve17a1_two, Int.cast_neg, Int.cast_one]
    intro h
    have h4 : ((4 : ℕ) : ZMod p) = 0 := by
      have : (-1 : ZMod p) + 1 = 3 + 1 := congrArg (· + 1) h
      simpa [show (3 : ZMod p) + 1 = ((4 : ℕ) : ZMod p) by norm_num] using this.symm
    exact hp4 ((ZMod.natCast_eq_zero_iff 4 p).mp h4)
  exact galRep_surjective_of_prime_power_disc Level17.curve17a1 (N := 17) (k := 4)
    (by norm_num) hΔ isCoprime_c₄_Δ_curve17a1 hp2 hp4 htr2

/-- **`Kolyvagin.RhoBarSurjective E17Q p`** for every odd prime `p`. -/
theorem rhoBarSurjective_17a1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Kolyvagin.RhoBarSurjective Level17.E17Q p :=
  LargeImage.torsionCoeff_surjective Level17.E17Q p (galRep_surjective_17a1 hp2)

end LargeImage

/-! ### Part B: General Tamagawa numbers and rational torsion orders -/

section Tamagawa

/-- Mapping an integer curve with a Tate tangent root modulo `N` preserves `HasTateTangentRoot`. -/
theorem hasTateTangentRoot_map_of_int {R : Type*} [CommRing R] (f : ℤ →+* R)
    {W : WeierstrassCurve ℤ} {N : ℕ} (hroot : W.HasTateTangentRoot (N : ℤ)) :
    (W.map f).HasTateTangentRoot (N : R) := by
  rw [hasTateTangentRoot_def] at hroot ⊢
  obtain ⟨t, u, htu⟩ := hroot
  refine ⟨f t, f u, ?_⟩
  have h := congrArg f htu
  simpa [WeierstrassCurve.map] using h

section RatSpectrum

attribute [-instance] DivisionRing.toRatAlgebra

/-- **Local Tamagawa number `c_N = k` at `Szpiro.Places.place ⟨N, hN⟩`** for any integral model
with `Δ = −N^k` (`k > 0`) and an integral variable change landing in split multiplicative
reduction `I_k`. -/
theorem tamagawaNumberAt_of_split_Ik (W : WeierstrassCurve ℤ) {N k : ℕ} (hN : N.Prime)
    (hk : 0 < k) (hΔ : W.Δ = -(N : ℤ) ^ k) (C : VariableChange ℤ)
    (hterm : (C • W).IsTateTerminal (N : ℤ) (.I k))
    (hroot : (C • W).HasTateTangentRoot (N : ℤ)) :
    (W.baseChange ℚ).tamagawaNumberAt (place ⟨N, hN⟩) = k := by
  have hΔ0 : W.Δ ≠ 0 := by
    rw [hΔ]
    exact neg_ne_zero.mpr (pow_ne_zero k (Nat.cast_ne_zero.mpr hN.ne_zero))
  have : (W.baseChange ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [tamagawaNumberAt_eq_tateLocalIndex (place ⟨N, hN⟩) hN
    (irreducible_natCast_place ⟨N, hN⟩) W C hterm]
  exact tateLocalIndex_I_add_one_of_hasTateTangentRoot
    (hasTateTangentRoot_map_of_int (Int.castRingHom 𝒪[(place ⟨N, hN⟩).adicCompletion ℚ]) hroot) n

end RatSpectrum

attribute [instance] DivisionRing.toRatAlgebra

section IntSpectrum

/-- Prefer the completion algebra structure `ℚ → ℚ_v` over `DivisionRing.toRatAlgebra`. -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletionInt
    (v : HeightOneSpectrum ℤ) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

local instance finiteQuotientInt' (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

private theorem exists_integer_adicCompletion' (v : HeightOneSpectrum ℤ) (n : ℤ) :
    ∃ y : 𝒪[v.adicCompletion ℚ],
      algebraMap 𝒪[v.adicCompletion ℚ] (v.adicCompletion ℚ) y =
        algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ) := by
  refine ⟨⟨algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ), ?_⟩, rfl⟩
  rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
  simp

/-- The height-one prime `(N)` of `ℤ` for a prime `N : ℕ`. -/
private noncomputable def primeInt (N : ℕ) (hN : N.Prime) : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hN))

private theorem eq_primeInt_of_mem {N : ℕ} (hN : N.Prime) (v : HeightOneSpectrum ℤ)
    (hv : (N : ℤ) ∈ v.asIdeal) : v = primeInt N hN := by
  apply HeightOneSpectrum.ext
  have hle : (primeInt N hN).asIdeal ≤ v.asIdeal := by
    change Ideal.span {(N : ℤ)} ≤ v.asIdeal
    rwa [Ideal.span_singleton_le_iff_mem]
  exact ((primeInt N hN).isMaximal.eq_of_le v.isPrime.ne_top hle).symm

private theorem tamagawaNumberAt_int_of_notMem (W : WeierstrassCurve ℤ) {N k : ℕ}
    (hΔ : W.Δ = -(N : ℤ) ^ k) (v : HeightOneSpectrum ℤ) (hv : (N : ℤ) ∉ v.asIdeal) :
    (W.baseChange ℚ).tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ] ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := by
    refine isIntegral_of_exists_lift _ ?_ ?_ ?_ ?_ ?_ <;>
      simpa [WeierstrassCurve.baseChange, eq_intCast] using
        exists_integer_adicCompletion' v _
  have hΔ' : v.valuation ℚ (W.baseChange ℚ).Δ = 1 := by
    have h1 : (W.baseChange ℚ).Δ = algebraMap ℤ ℚ (-(N : ℤ) ^ k) := by
      rw [show (W.baseChange ℚ).Δ = (W.map (algebraMap ℤ ℚ)).Δ from rfl, map_Δ, hΔ]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    rw [neg_mem_iff] at h
    exact hv (v.isPrime.mem_of_pow_mem k h)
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

/-- **Global Tamagawa product `∏_v c_v = k`** for any integral Weierstrass model `W / ℤ` with
`Δ = −N^k` (`N` prime, `k > 0`) and an integral variable change landing in split multiplicative
reduction `I_k`. -/
theorem tamagawaProduct_of_split_Ik (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    {N k : ℕ} (hN : N.Prime) (hk : 0 < k) (hΔ : W.Δ = -(N : ℤ) ^ k) (C : VariableChange ℤ)
    (hterm : (C • W).IsTateTerminal (N : ℤ) (.I k))
    (hroot : (C • W).HasTateTangentRoot (N : ℤ)) :
    (W.baseChange ℚ).tamagawaProduct (R := ℤ) = k := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  set vN := primeInt N hN
  rw [tamagawaProduct_eq_prod _ {vN} fun v hv ↦
    tamagawaNumberAt_int_of_notMem W hΔ v fun h ↦
      hv (Finset.mem_singleton.2 (eq_primeInt_of_mem hN v h)), Finset.prod_singleton]
  let Kv := vN.adicCompletion ℚ
  let O := 𝒪[Kv]
  let W₀ : WeierstrassCurve O := (C • W).map (Int.castRingHom O)
  have hirr : Irreducible (N : O) := irreducible_natCast_primeInt hN
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(N : O)} := hirr.maximalIdeal_eq
  have hW : W₀.baseChange Kv = (C.map (algebraMap ℤ Kv)) • ((W.baseChange ℚ).baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, WeierstrassCurve.baseChange, map_map, e1, e2, map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation Kv).valuationSubring :=
    inferInstanceAs (HenselianLocalRing O)
  have : Finite (IsLocalRing.ResidueField (valuation Kv).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[Kv])
  have : (W₀.baseChange Kv).IsElliptic := by rw [hW]; infer_instance
  have hdvd := hN.pow_dvd_intCast_iff (R := O) (.of_ne_zero hirr.ne_zero) hirr.not_isUnit
  have htermO : W₀.IsTateTerminal (N : O) (.I (n + 1)) := by
    have h := (isTateTerminal_map_iff (W := C • W) (ϖ := (N : ℤ))
      (Int.castRingHom O) (s := .I (n + 1)) (fun m x ↦ by simpa using hdvd m x)).2 hterm
    simpa [W₀] using h
  have hterm' : (integralModel O (W₀.baseChange Kv)).IsTateTerminal (N : O) (.I (n + 1)) := by
    rwa [hint]
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation Kv) hϖ
    (s := .I (n + 1)) hterm']
  change (integralModel O (W₀.baseChange Kv)).tateLocalIndex (N : O) (.I (n + 1)) = n + 1
  rw [hint]
  exact tateLocalIndex_I_add_one_of_hasTateTangentRoot
    (hasTateTangentRoot_map_of_int (Int.castRingHom O) hroot) n

end IntSpectrum

/-! #### Tamagawa instantiations for `19a1`, `19a3`, and `17a1` -/

private theorem isTateTerminal_19a1 :
    ((⟨1, 5, 0, 9⟩ : VariableChange ℤ) • Level19.curve19a1).IsTateTerminal (19 : ℤ) (.I 3) := by
  simp only [isTateTerminal_I_add_one, variableChange_def, Level19.curve19a1, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem hasTateTangentRoot_19a1 :
    ((⟨1, 5, 0, 9⟩ : VariableChange ℤ) • Level19.curve19a1).HasTateTangentRoot (19 : ℤ) := by
  rw [hasTateTangentRoot_def]
  refine ⟨4, ?_⟩
  simp only [variableChange_def, Level19.curve19a1]
  norm_num

/-- **`c₁₉(19a1) = 3`**: split multiplicative reduction of type `I₃`. -/
theorem tamagawaNumberAt_19_E19Q :
    Level19.E19Q.tamagawaNumberAt (place ⟨19, by norm_num⟩) = 3 :=
  tamagawaNumberAt_of_split_Ik Level19.curve19a1 (N := 19) (k := 3) (by norm_num) (by norm_num)
    (by rw [Level19.Δ_curve19a1]; norm_num) ⟨1, 5, 0, 9⟩ isTateTerminal_19a1
    hasTateTangentRoot_19a1

/-- **`∏_v c_v(19a1) = 3`**. -/
theorem tamagawaProduct_E19Q : Level19.E19Q.tamagawaProduct (R := ℤ) = 3 :=
  tamagawaProduct_of_split_Ik Level19.curve19a1 (N := 19) (k := 3) (by norm_num) (by norm_num)
    (by rw [Level19.Δ_curve19a1]; norm_num) ⟨1, 5, 0, 9⟩ isTateTerminal_19a1
    hasTateTangentRoot_19a1

private theorem isTateTerminal_19a3 :
    ((⟨1, 8, 0, 9⟩ : VariableChange ℤ) • curve19a3).IsTateTerminal (19 : ℤ) (.I 1) := by
  simp only [isTateTerminal_I_add_one, variableChange_def, curve19a3, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem hasTateTangentRoot_19a3 :
    ((⟨1, 8, 0, 9⟩ : VariableChange ℤ) • curve19a3).HasTateTangentRoot (19 : ℤ) := by
  rw [hasTateTangentRoot_def]
  refine ⟨5, ?_⟩
  simp only [variableChange_def, curve19a3]
  norm_num

/-- **`c₁₉(19a3) = 1`**: split multiplicative reduction of type `I₁`. -/
theorem tamagawaNumberAt_19_curve19a3 :
    (curve19a3⁄ℚ).tamagawaNumberAt (place ⟨19, by norm_num⟩) = 1 :=
  tamagawaNumberAt_of_split_Ik curve19a3 (N := 19) (k := 1) (by norm_num) (by norm_num)
    (by rw [Δ_curve19a3]; norm_num) ⟨1, 8, 0, 9⟩ isTateTerminal_19a3 hasTateTangentRoot_19a3

private theorem isTateTerminal_17a1 :
    ((⟨1, 7, 0, 13⟩ : VariableChange ℤ) • Level17.curve17a1).IsTateTerminal (17 : ℤ) (.I 4) := by
  simp only [isTateTerminal_I_add_one, variableChange_def, Level17.curve17a1, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem hasTateTangentRoot_17a1 :
    ((⟨1, 7, 0, 13⟩ : VariableChange ℤ) • Level17.curve17a1).HasTateTangentRoot (17 : ℤ) := by
  rw [hasTateTangentRoot_def]
  refine ⟨12, ?_⟩
  simp only [variableChange_def, Level17.curve17a1]
  norm_num

/-- **`c₁₇(17a1) = 4`**: split multiplicative reduction of type `I₄`. -/
theorem tamagawaNumberAt_17_E17Q :
    Level17.E17Q.tamagawaNumberAt (place ⟨17, by norm_num⟩) = 4 :=
  tamagawaNumberAt_of_split_Ik Level17.curve17a1 (N := 17) (k := 4) (by norm_num) (by norm_num)
    (by rw [Level17.Δ_curve17a1]; norm_num) ⟨1, 7, 0, 13⟩ isTateTerminal_17a1
    hasTateTangentRoot_17a1

/-- **`∏_v c_v(17a1) = 4`**. -/
theorem tamagawaProduct_E17Q : Level17.E17Q.tamagawaProduct (R := ℤ) = 4 :=
  tamagawaProduct_of_split_Ik Level17.curve17a1 (N := 17) (k := 4) (by norm_num) (by norm_num)
    (by rw [Level17.Δ_curve17a1]; norm_num) ⟨1, 7, 0, 13⟩ isTateTerminal_17a1
    hasTateTangentRoot_17a1

end Tamagawa

/-! #### Rational torsion orders for `19a1` and `17a1` -/

section TorsionOrders

/-- For every odd prime `q` (`3 ≤ q`) and every prime `p`, `p ∉ (q)^{p−1}` in `ℤ`. -/
theorem natCast_notMem_span_odd_prime_pow {q : ℕ} (hq3 : 3 ≤ q) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∉ Ideal.span {(q : ℤ)} ^ (p - 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro h
  have h1 : (q : ℤ) ^ (p - 1) ≤ p := Int.le_of_dvd (by exact_mod_cast hp.pos) h
  have h2 : p < q ^ (p - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
    have hk : k ≠ 0 := by
      rintro rfl
      exact Nat.not_prime_one hp
    have h3 : k < 2 ^ k := Nat.lt_two_pow_self
    have h4 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) hk
    have h5 : 3 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq3 k
    simp only [Nat.add_sub_cancel]
    omega
  have h2' : (p : ℤ) < (q : ℤ) ^ (p - 1) := by exact_mod_cast h2
  omega

/-- **General reduction bound on rational torsion**: if `W / ℤ` has good reduction at an odd prime
`q`, then `#(W⁄ℚ)(ℚ)_tors ∣ #(W⁄𝔽_q)(𝔽_q)`. -/
theorem card_torsion_dvd_card_zmod (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic] {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hΔ : ¬ (q : ℤ) ∣ W.Δ) :
    Nat.card (AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point) ∣
      Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point := by
  classical
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let v : HeightOneSpectrum ℤ :=
    HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hq))
  have hv : v.asIdeal = Ideal.span {(q : ℤ)} := rfl
  have := W.isElliptic_integralModel_baseChange (K := ℚ) v (by
    rw [hv, Ideal.mem_span_singleton]; exact hΔ)
  have hdvd := Point.card_torsion_dvd_card_reduction (W := (W.baseChange ℚ).toAffine) v
    (fun p hp ↦ by rw [hv]; exact natCast_notMem_span_odd_prime_pow hq3 p hp)
  have : Fact q.Prime := ⟨hq⟩
  rwa [W.card_point_reduction_baseChange v q hv] at hdvd

private theorem card_point_curve19a1_zmod_five :
    Nat.card (Level19.curve19a1.map (Int.castRingHom (ZMod 5))).toAffine.Point = 3 := by
  have hcount : Nat.card (Level19.curve19a1.map (Int.castRingHom (ZMod 5))).toAffine.Point =
      Fintype.card {xy : ZMod 5 × ZMod 5 //
        xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 9 * xy.1 - 15} + 1 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : (Level19.curve19a1.map (Int.castRingHom (ZMod 5))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 5 × ZMod 5 ↦
        Level19.curve19a1_equation_iff 5 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

/-- The rational point `T₁₉ = (5, −10)` on `19a1` has exact additive order `3`. -/
theorem addOrderOf_T19 : addOrderOf T19 = 3 := by
  have hy_ne : (((-10 : ℤ) : ℚ) ≠ Level19.E19Q.toAffine.negY ((5 : ℤ) : ℚ) ((-10 : ℤ) : ℚ)) := by
    simp [Level19.E19Q, Level19.curve19a1, WeierstrassCurve.baseChange,
      WeierstrassCurve.Affine.negY]
    norm_num
  have h2 : T19 + T19 = -T19 := by
    rw [T19, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne,
      WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp [Level19.E19Q, Level19.curve19a1, WeierstrassCurve.baseChange,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  have h3 : 3 • T19 = 0 := by
    rw [show (3 : ℕ) • T19 = (T19 + T19) + T19 by simp [succ_nsmul, add_assoc], h2, neg_add_cancel]
  have hne : T19 ≠ 0 := Affine.Point.some_ne_zero _
  have hdvd : addOrderOf T19 ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h3
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3'
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hne
  · exact h3'

/-- **`#19a1(ℚ)_tors = 3`**. -/
theorem card_torsion_E19Q :
    Nat.card (AddCommGroup.torsion Level19.E19Q.toAffine.Point) = 3 := by
  have hdvd : Nat.card (AddCommGroup.torsion Level19.E19Q.toAffine.Point) ∣ 3 := by
    rw [← card_point_curve19a1_zmod_five]
    exact card_torsion_dvd_card_zmod Level19.curve19a1 (q := 5) (by norm_num) (by norm_num)
      (by rw [Level19.Δ_curve19a1]; norm_num)
  have hmem : T19 ∈ AddCommGroup.torsion Level19.E19Q.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr isOfFinAddOrder_T19
  have h3dvd : 3 ∣ Nat.card (AddCommGroup.torsion Level19.E19Q.toAffine.Point) := by
    have h := addOrderOf_dvd_natCard
      (⟨T19, hmem⟩ : AddCommGroup.torsion Level19.E19Q.toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe, addOrderOf_T19] at h
  exact Nat.dvd_antisymm hdvd h3dvd

private theorem card_point_curve17a1_zmod_three :
    Nat.card (Level17.curve17a1.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  have hcount : Nat.card (Level17.curve17a1.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 //
        xy.2 ^ 2 + xy.1 * xy.2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - xy.1 - 14} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : (Level17.curve17a1.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]; decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        Level17.curve17a1_equation_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

/-- The rational point `T₁₇ = (7, −21)` on `17a1` has exact additive order `4`. -/
theorem addOrderOf_T17 : addOrderOf T17 = 4 := by
  have hns2 : Level17.E17Q.toAffine.Nonsingular (11 / 4 : ℚ) (-15 / 8 : ℚ) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp only [Level17.E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.toAffine]
    norm_num
  let P2 : Level17.E17Q.toAffine.Point := .some (11 / 4 : ℚ) (-15 / 8 : ℚ) hns2
  have hy_ne : (((-21 : ℤ) : ℚ) ≠ Level17.E17Q.toAffine.negY ((7 : ℤ) : ℚ) ((-21 : ℤ) : ℚ)) := by
    simp [Level17.E17Q, Level17.curve17a1, WeierstrassCurve.baseChange,
      WeierstrassCurve.Affine.negY]
    norm_num
  have h2 : T17 + T17 = P2 := by
    rw [T17, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp [Level17.E17Q, Level17.curve17a1, WeierstrassCurve.baseChange,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  have h2neg : -P2 = P2 := by
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    simp [Level17.E17Q, Level17.curve17a1, WeierstrassCurve.baseChange,
      WeierstrassCurve.Affine.negY]
    norm_num
  have h4 : 4 • T17 = 0 := by
    have h4' : (4 : ℕ) • T17 = (T17 + T17) + (T17 + T17) := by
      simp [succ_nsmul, add_assoc]
    rw [h4', h2]
    nth_rewrite 2 [← h2neg]
    exact add_neg_cancel P2
  have h2ne : 2 • T17 ≠ 0 := by
    rw [two_nsmul, h2]
    exact Affine.Point.some_ne_zero _
  have hdvd : addOrderOf T17 ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4
  have hndvd2 : ¬ addOrderOf T17 ∣ 2 := fun h ↦ h2ne (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have hle : addOrderOf T17 ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < addOrderOf T17 := addOrderOf_pos_iff.mpr isOfFinAddOrder_T17
  interval_cases h : addOrderOf T17 <;> simp_all

/-- **`#17a1(ℚ)_tors = 4`**. -/
theorem card_torsion_E17Q :
    Nat.card (AddCommGroup.torsion Level17.E17Q.toAffine.Point) = 4 := by
  have hdvd : Nat.card (AddCommGroup.torsion Level17.E17Q.toAffine.Point) ∣ 4 := by
    rw [← card_point_curve17a1_zmod_three]
    exact card_torsion_dvd_card_zmod Level17.curve17a1 (q := 3) Nat.prime_three (by norm_num)
      (by rw [Level17.Δ_curve17a1]; norm_num)
  have hmem : T17 ∈ AddCommGroup.torsion Level17.E17Q.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr isOfFinAddOrder_T17
  have h4dvd : 4 ∣ Nat.card (AddCommGroup.torsion Level17.E17Q.toAffine.Point) := by
    have h := addOrderOf_dvd_natCard
      (⟨T17, hmem⟩ : AddCommGroup.torsion Level17.E17Q.toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe, addOrderOf_T17] at h
  exact Nat.dvd_antisymm hdvd h4dvd

end TorsionOrders

/-! ### Part C: Kolyvagin local hypothesis `(h3)` over any quadratic Galois field -/

section LocalCondition

open scoped AdicCompletionExtension

section LocalTorsionRat

attribute [-instance] DivisionRing.toRatAlgebra

/-- Helper: `E(ℚ_N)[p] = 0` at a split multiplicative prime `N` with `Δ = −N^k` (`k < 12`),
`c_N = k`, `#E_ns(𝔽_N) = N − 1`, and `p ≠ N` coprime to `k` and `N − 1`. -/
theorem eq_zero_of_nsmul_eq_zero_at_split_Ik (W : WeierstrassCurve ℤ) {N k : ℕ}
    [hN : Fact N.Prime] (hΔ : W.Δ = -(N : ℤ) ^ k) (hk12 : k < 12)
    (htam : (W⁄ℚ).tamagawaNumberAt (place ⟨N, hN.out⟩) = k)
    (hcard : Nat.card (W.baseChange (ZMod N)).toAffine.Point = N - 1)
    {p : ℕ} [hp : Fact p.Prime] (hpN : p ≠ N) (hpk : p.Coprime k) (hpNm1 : p.Coprime (N - 1))
    [DecidableEq ((place ⟨N, hN.out⟩).adicCompletion ℚ)]
    (P : (W.map (Int.castRingHom ((place ⟨N, hN.out⟩).adicCompletion ℚ))).toAffine.Point)
    (hP : p • P = 0) : P = 0 := by
  have hΔ0 : W.Δ ≠ 0 := by
    rw [hΔ]
    exact neg_ne_zero.mpr (pow_ne_zero k (Nat.cast_ne_zero.mpr hN.out.ne_zero))
  have : (W⁄ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  let qN : Nat.Primes := ⟨N, hN.out⟩
  have hΔ12 : ¬ ((qN : ℕ) : ℤ) ^ 12 ∣ W.Δ := by
    rw [hΔ, dvd_neg, ← Nat.cast_pow, ← Nat.cast_pow, Int.natCast_dvd_natCast]
    intro hdvd
    have := (Nat.pow_dvd_pow_iff_le_right hN.out.one_lt).mp hdvd
    omega
  have hndvd : ¬ (qN : ℕ) ∣ p := fun h ↦
    hpN ((Nat.prime_dvd_prime_iff_eq hN.out hp.out).mp h).symm
  have hcop_tam : p.Coprime ((W⁄ℚ).tamagawaNumberAt (place qN)) := by
    rw [htam]; exact hpk
  have hcop_card : p.Coprime (Nat.card (W.baseChange (ZMod qN)).toAffine.Point) := by
    simpa [qN, hcard] using hpNm1
  have hbase : (W.baseChange ℚ).baseChange ((place qN).adicCompletion ℚ) =
      W.map (Int.castRingHom ((place qN).adicCompletion ℚ)) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  let e : ((W.baseChange ℚ).baseChange ((place qN).adicCompletion ℚ)).toAffine.Point ≃+
      (W.map (Int.castRingHom ((place qN).adicCompletion ℚ))).toAffine.Point :=
    AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hbase
  apply e.symm.injective
  rw [map_zero]
  exact LocalTorsion.eq_zero_of_nsmul_eq_zero_of_coprime qN W hΔ12 hndvd hcop_tam
    (eq_zero_of_nsmul_eq_zero_of_coprime_card _ hcop_card)
    (e.symm P) (by rw [← map_nsmul, hP, map_zero])

end LocalTorsionRat

attribute [instance] DivisionRing.toRatAlgebra

/-- **General Kolyvagin local hypothesis `(h3)` at `p ≠ N`** over any quadratic Galois number
field `K` in which `N` splits (`jacobiSym (discr K) N = 1`). Matches the exact `(h3)` predicate
of `Kolyvagin.kolyvagin_over_rat_of_sign_neg_one_of_good`. -/
theorem localCondition_of_split_Ik {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2) {N k : ℕ} [hN : Fact N.Prime] (hN2 : N ≠ 2)
    (hN_split : jacobiSym (NumberField.discr K) N = 1) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ = -(N : ℤ) ^ k) (hk12 : k < 12)
    (htam : (W⁄ℚ).tamagawaNumberAt (place ⟨N, hN.out⟩) = k)
    (hcard : Nat.card (W.baseChange (ZMod N)).toAffine.Point = N - 1)
    {p : ℕ} [hp : Fact p.Prime] (hpN : p ≠ N) (hpk : p.Coprime k) (hpNm1 : p.Coprime (N - 1))
    (w : HeightOneSpectrum (𝓞 K)) :
    (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] (((W⁄ℚ)⁄K)⁄(w.adicCompletion K))),
      (integralModel 𝒪[w.adicCompletion K] (((W⁄ℚ)⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
    ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧ ∀ [DecidableEq (w.adicCompletion K)]
      (Q : (((W⁄ℚ)⁄K)⁄(w.adicCompletion K)).toAffine.Point), p • Q = 0 → Q = 0) := by
  let qN : Nat.Primes := ⟨N, hN.out⟩
  by_cases hq : Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) = qN
  · right
    constructor
    · intro hp0
      have h1 := primesEquiv_under_eq_of_residue_natCast_eq_zero hp0
      have h2 : (Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) : ℕ) = N :=
        congrArg Subtype.val hq
      exact hpN (h1.symm.trans h2)
    · intro _ Q hQ
      have hw : w.under (𝓞 ℚ) = place qN :=
        Rat.HeightOneSpectrum.primesEquiv.injective
          (hq.trans (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply qN).symm)
      let _ : DecidableEq ((place qN).adicCompletion ℚ) := Classical.decEq _
      exact eq_zero_of_nsmul_eq_zero_of_ringEquiv W
        (adicCompletionEquiv_of_jacobiSym_eq_one hK qN hN2 hN_split w hw)
        (eq_zero_of_nsmul_eq_zero_at_split_Ik W hΔ hk12 htam hcard hpN hpk hpNm1) Q hQ
  · left
    refine hasGoodReduction_over_K_of_not_dvd W w ?_
    rw [hΔ, dvd_neg, ← Nat.cast_pow, Int.natCast_dvd_natCast]
    intro hdvd
    have hqp : (Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) : ℕ).Prime :=
      (Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ))).2
    have hEq : (Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) : ℕ) = N :=
      (Nat.prime_dvd_prime_iff_eq hqp hN.out).mp (hqp.dvd_of_dvd_pow hdvd)
    exact hq (Subtype.ext hEq)

/-- **General Kolyvagin local hypothesis `(h3)` at `p = N`** for any curve with `Δ = −N^k`: every
place `w` of residue characteristic `≠ N` has good reduction. Matches the exact `(h3)` predicate
of `Kolyvagin.kolyvagin_over_rat_of_sign_neg_one_of_local`. -/
theorem localCondition_ne_N_of_prime_power_disc {K : Type} [Field K] [NumberField K]
    {N k : ℕ} [hN : Fact N.Prime] (W : WeierstrassCurve ℤ) (hΔ : W.Δ = -(N : ℤ) ^ k)
    (w : HeightOneSpectrum (𝓞 K)) (hne : (N : 𝓀[w.adicCompletion K]) ≠ 0) :
    (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] (((W⁄ℚ)⁄K)⁄(w.adicCompletion K))),
      (integralModel 𝒪[w.adicCompletion K] (((W⁄ℚ)⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
    (∀ [DecidableEq (w.adicCompletion K)]
      (Q : (((W⁄ℚ)⁄K)⁄(w.adicCompletion K)).toAffine.Point), N • Q = 0 → Q = 0) := by
  left
  refine hasGoodReduction_over_K_of_not_dvd W w ?_
  rw [hΔ, dvd_neg, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  intro hdvd
  set q₀ := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ))
  have hEq : (q₀ : ℕ) = N :=
    (Nat.prime_dvd_prime_iff_eq q₀.2 hN.out).mp (q₀.2.dvd_of_dvd_pow hdvd)
  apply hne
  let _ := w.finitePadicExtension
  have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
  have hchar : CharP 𝓀[w.adicCompletion K] (q₀ : ℕ) :=
    charP_residueField (w.adicCompletion K) (q₀ : ℕ)
  rw [← hEq]
  exact CharP.cast_eq_zero _ _

/-! #### Instantiations of `(h3)` for `19a1` and `17a1` -/

/-- **`#E_ns(𝔽₁₉) = 18`** for `19a1` (split multiplicative reduction). -/
theorem card_point_curve19a1_zmod_19 :
    Nat.card (Level19.curve19a1.baseChange (ZMod 19)).toAffine.Point = 18 := by
  rw [@card_point_zmod_nonsingular 19 ⟨by norm_num⟩ (Level19.curve19a1.baseChange (ZMod 19))]
  decide +kernel

/-- **`#E_ns(𝔽₁₇) = 16`** for `17a1` (split multiplicative reduction). -/
theorem card_point_curve17a1_zmod_17 :
    Nat.card (Level17.curve17a1.baseChange (ZMod 17)).toAffine.Point = 16 := by
  rw [@card_point_zmod_nonsingular 17 ⟨by norm_num⟩ (Level17.curve17a1.baseChange (ZMod 17))]
  decide +kernel

/-- **Local hypothesis `(h3)` for `19a1`** over any quadratic Galois field `K` in which `19` splits,
for every prime `p ≠ 2, 3, 19`. -/
theorem localCondition_E19Q {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2) (h19 : jacobiSym (NumberField.discr K) 19 = 1)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp19 : p ≠ 19)
    (w : HeightOneSpectrum (𝓞 K)) :
    (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((Level19.E19Q⁄K)⁄(w.adicCompletion K))),
      (integralModel 𝒪[w.adicCompletion K] ((Level19.E19Q⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
    ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧ ∀ [DecidableEq (w.adicCompletion K)]
      (Q : ((Level19.E19Q⁄K)⁄(w.adicCompletion K)).toAffine.Point), p • Q = 0 → Q = 0) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hcop3 : p.Coprime 3 :=
    (Nat.coprime_primes hp.out Nat.prime_three).mpr hp3
  have hcop18 : p.Coprime (19 - 1) := by
    rw [show (19 - 1 : ℕ) = 2 * 3 ^ 2 by norm_num]
    exact ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2).mul_right (hcop3.pow_right 2)
  exact localCondition_of_split_Ik hK (N := 19) (k := 3) (by norm_num) h19 Level19.curve19a1
    (by rw [Level19.Δ_curve19a1]; norm_num) (by norm_num) tamagawaNumberAt_19_E19Q
    card_point_curve19a1_zmod_19 hp19 hcop3 hcop18 w

/-- **Local hypothesis `(h3)` for `19a1` at `p = 19`** over any quadratic field `K`. -/
theorem localCondition_E19Q_at_19 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (hne : ((19 : ℕ) : 𝓀[w.adicCompletion K]) ≠ 0) :
    (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((Level19.E19Q⁄K)⁄(w.adicCompletion K))),
      (integralModel 𝒪[w.adicCompletion K] ((Level19.E19Q⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
    (∀ [DecidableEq (w.adicCompletion K)]
      (Q : ((Level19.E19Q⁄K)⁄(w.adicCompletion K)).toAffine.Point), 19 • Q = 0 → Q = 0) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact localCondition_ne_N_of_prime_power_disc (N := 19) (k := 3) Level19.curve19a1
    (by rw [Level19.Δ_curve19a1]; norm_num) w hne

/-- **Local hypothesis `(h3)` for `17a1`** over any quadratic Galois field `K` in which `17` splits,
for every odd prime `p ≠ 17`. -/
theorem localCondition_E17Q {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2) (h17 : jacobiSym (NumberField.discr K) 17 = 1)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp17 : p ≠ 17)
    (w : HeightOneSpectrum (𝓞 K)) :
    (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((Level17.E17Q⁄K)⁄(w.adicCompletion K))),
      (integralModel 𝒪[w.adicCompletion K] ((Level17.E17Q⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
    ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧ ∀ [DecidableEq (w.adicCompletion K)]
      (Q : ((Level17.E17Q⁄K)⁄(w.adicCompletion K)).toAffine.Point), p • Q = 0 → Q = 0) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hcop2 : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
  have hcop4 : p.Coprime 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact hcop2.pow_right 2
  have hcop16 : p.Coprime (17 - 1) := by
    rw [show (17 - 1 : ℕ) = 2 ^ 4 by norm_num]
    exact hcop2.pow_right 4
  exact localCondition_of_split_Ik hK (N := 17) (k := 4) (by norm_num) h17 Level17.curve17a1
    (by rw [Level17.Δ_curve17a1]; norm_num) (by norm_num) tamagawaNumberAt_17_E17Q
    card_point_curve17a1_zmod_17 hp17 hcop4 hcop16 w

/-- **Local hypothesis `(h3)` for `17a1` at `p = 17`** over any quadratic field `K`. -/
theorem localCondition_E17Q_at_17 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (hne : ((17 : ℕ) : 𝓀[w.adicCompletion K]) ≠ 0) :
    (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((Level17.E17Q⁄K)⁄(w.adicCompletion K))),
      (integralModel 𝒪[w.adicCompletion K] ((Level17.E17Q⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
    (∀ [DecidableEq (w.adicCompletion K)]
      (Q : ((Level17.E17Q⁄K)⁄(w.adicCompletion K)).toAffine.Point), 17 • Q = 0 → Q = 0) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact localCondition_ne_N_of_prime_power_disc (N := 17) (k := 4) Level17.curve17a1
    (by rw [Level17.Δ_curve17a1]; norm_num) w hne

end LocalCondition

/-! ### Part D: `DescentClassesVanishAt` at `p = N` via split node -/

section SplitNodeVanishing

open scoped AdicCompletionExtension

/-- In a quadratic number field `K`, no prime `w` satisfies `w^(2k+1) ∣ (−N^k)` (the norm of
`−N^k` is `N^(2k)`). -/
theorem not_pow_dvd_span_neg_prime_pow {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {N k : ℕ} (hN : N.Prime) (w : HeightOneSpectrum (𝓞 K)) :
    ¬ w.asIdeal ^ (2 * k + 1) ∣ Ideal.span {((-(N : ℤ) ^ k : ℤ) : 𝓞 K)} := by
  intro hdvd
  have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  have hnorm : Algebra.norm ℤ ((-(N : ℤ) ^ k : ℤ) : 𝓞 K) = (-(N : ℤ) ^ k) ^ 2 := by
    rw [← eq_intCast (algebraMap ℤ (𝓞 K)),
      Algebra.norm_algebraMap_of_basis (NumberField.RingOfIntegers.basis K),
      ← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hK]
  rw [map_pow, Ideal.absNorm_span_singleton, hnorm] at h1
  have habs : ((-(N : ℤ) ^ k) ^ 2).natAbs = N ^ (2 * k) := by
    rw [neg_sq, ← pow_mul, mul_comm k 2, Int.natAbs_pow, Int.natAbs_natCast]
  rw [habs] at h1
  have ha1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hN).1
    ((dvd_pow_self _ (Nat.succ_ne_zero (2 * k))).trans h1)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact ha1 (by rw [hj, pow_zero])
  have hpow : N ^ (2 * k + 1) ∣ N ^ (2 * k) := by
    refine (pow_dvd_pow_of_dvd ?_ (2 * k + 1)).trans h1
    rw [hj]
    exact dvd_pow_self N hj0
  have hle := (Nat.pow_dvd_pow_iff_le_right hN.one_lt).mp hpow
  omega

/-- **General `DescentClassesVanishAt` at `p = N` via split node**: over any quadratic number field
`K`, if `W / ℤ` has `Δ = −N^k` (`N > 4` prime, `2k < 12`, `2k < N`) and admits an integer
split-node witness `(x₀, y₀, α)` modulo `N`, then `DescentClassesVanishAt (W⁄ℚ) N w` holds at
every place `w` of residue characteristic `N`. -/
theorem descentClassesVanishAt_of_splitNode {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (W : WeierstrassCurve ℤ) {N k : ℕ} (hN : N.Prime)
    (hN4 : 4 < N) (hΔ : W.Δ = -(N : ℤ) ^ k) (hk12 : 2 * k < 12) (hkN : 2 * k < N)
    (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    (hn_ndvd : ¬ (N : ℤ) ∣ 2 * α + W.a₁)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (N : 𝓀[w.adicCompletion K]) = 0) :
    Kolyvagin.DescentClassesVanishAt (W⁄ℚ) N w := by
  intro f _ hf P D
  have hΔ0 : W.Δ ≠ 0 := by
    rw [hΔ]
    exact neg_ne_zero.mpr (pow_ne_zero k (Nat.cast_ne_zero.mpr hN.ne_zero))
  have : (W⁄ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  let Kw := w.adicCompletion K
  let O := 𝒪[Kw]
  let W_O : WeierstrassCurve O := W.map (Int.castRingHom O)
  have hbase : W_O.baseChange Kw = ((W⁄ℚ)⁄K)⁄Kw := by
    simp only [W_O, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hΔO : W_O.Δ = ((-(N : ℤ) ^ k : ℤ) : O) := by
    rw [map_Δ, hΔ, eq_intCast]
  have hnd : ¬ ϖ ^ (2 * k + 1) ∣ W_O.Δ := by
    intro hd
    have hmem : W_O.Δ ∈ maximalIdeal O ^ (2 * k + 1) :=
      Ideal.mem_of_dvd _ hd
        (Ideal.pow_mem_pow ((mem_maximalIdeal ϖ).2 hϖ.not_isUnit) (2 * k + 1))
    rw [w.mem_maximalIdeal_integer_pow_iff, hΔO] at hmem
    have hcast : (((-(N : ℤ) ^ k : ℤ) : O) : Kw) =
        algebraMap K Kw (algebraMap (𝓞 K) K ((-(N : ℤ) ^ k : ℤ) : 𝓞 K)) := by
      rw [map_intCast, map_intCast]
      exact Subring.coe_intCast _ _
    rw [hcast] at hmem
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hmem
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hmem
    rw [HeightOneSpectrum.valuation_of_algebraMap] at hmem
    exact not_pow_dvd_span_neg_prime_pow hK hN w
      ((w.intValuation_le_pow_iff_dvd _ (2 * k + 1)).1 hmem)
  have hmin₀ : IsMinimal O (W_O.baseChange Kw) :=
    isMinimal_baseChange_of_not_pow_twelve_dvd_Δ O W_O hϖ
      fun h ↦ hnd ((pow_dvd_pow ϖ (by omega)).trans h)
  have hmin : IsMinimal O (((W⁄ℚ)⁄K)⁄Kw) := by
    rw [← hbase]
    exact hmin₀
  have hval₀ : ((((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O : ENat) =
      IsDiscreteValuationRing.addVal O W_O.Δ :=
    (((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange O
      (W' := W_O) 1 (by rw [one_smul, hbase])
  have hval : (((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O ≤ 2 * k := by
    by_contra hgt
    apply hnd
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.1
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
      ← hval₀, nsmul_one]
    exact_mod_cast not_le.1 hgt
  have hlt : max 4 ((((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O) < N :=
    max_lt hN4 (lt_of_le_of_lt hval hkN)
  have hN_res : ((N : ℤ) : 𝓀[Kw]) = 0 := by exact_mod_cast hw
  have hC : (integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O) =
      W.map (Int.castRingHom 𝓀[Kw]) := by
    rw [integralModel_eq_of_baseChange_eq hbase]
    simp only [W_O, WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have cast_zero_of_dvd : ∀ z : ℤ, (N : ℤ) ∣ z → (z : 𝓀[Kw]) = 0 := by
    rintro z ⟨u, rfl⟩
    rw [Int.cast_mul, hN_res, zero_mul]
  have hsing : ((integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O)).toAffine.IsSingular
      (x₀ : 𝓀[Kw]) (y₀ : 𝓀[Kw]) := by
    rw [hC, isSingular_iff', equation_iff]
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
  have hα : (α : 𝓀[Kw]) ^ 2 +
      ((integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O)).a₁ * (α : 𝓀[Kw]) -
      (3 * (x₀ : 𝓀[Kw]) + ((integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O)).a₂) = 0 := by
    rw [hC]
    have h0 := cast_zero_of_dvd _ hα_dvd
    push_cast at h0
    simpa [WeierstrassCurve.map, eq_intCast] using h0
  have hn : 2 * (α : 𝓀[Kw]) +
      ((integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O)).a₁ ≠ 0 := by
    rw [hC]
    intro h0
    have hprimeZ : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN
    have hcop : IsCoprime (2 * α + W.a₁) (N : ℤ) :=
      (hprimeZ.coprime_iff_not_dvd.mpr hn_ndvd).symm
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : ((u * (2 * α + W.a₁) + v * (N : ℤ) : ℤ) : 𝓀[Kw]) = 1 := by
      rw [huv, Int.cast_one]
    push_cast at h1
    simp only [WeierstrassCurve.map, eq_intCast] at h0
    rw [h0, hw, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have h2 : (2 : Kw) ≠ 0 := by
    rw [← map_ofNat (algebraMap K Kw) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  exact D.pointRes_classQ_eq_zero_of_unramified_splitNode (localization w) h2 hsing hα hn hN hlt
    fun g hg ↦ inertia_le_fixingSubgroup_ringClassFieldOf hK f hf (localization w) hg

/-! #### Split-node local vanishing instantiations for `19a1`, `17a1`, and `11a1` -/

/-- **Local descent vanishing for `19a1` at `p = 19`** over any quadratic number field `K`
(split-node witness `(x₀, y₀, α) = (5, 9, 4)`). -/
theorem descentClassesVanishAt_E19Q {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (w : HeightOneSpectrum (𝓞 K))
    (hw : ((19 : ℕ) : 𝓀[w.adicCompletion K]) = 0) :
    Kolyvagin.DescentClassesVanishAt Level19.E19Q 19 w :=
  descentClassesVanishAt_of_splitNode hK Level19.curve19a1 (N := 19) (k := 3) (by norm_num)
    (by norm_num) (by rw [Level19.Δ_curve19a1]; norm_num) (by norm_num) (by norm_num) 5 9 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hw

/-- **Local descent vanishing for `17a1` at `p = 17`** over any quadratic number field `K`
(split-node witness `(x₀, y₀, α) = (7, 13, 12)`). -/
theorem descentClassesVanishAt_E17Q {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (w : HeightOneSpectrum (𝓞 K))
    (hw : ((17 : ℕ) : 𝓀[w.adicCompletion K]) = 0) :
    Kolyvagin.DescentClassesVanishAt Level17.E17Q 17 w :=
  descentClassesVanishAt_of_splitNode hK Level17.curve17a1 (N := 17) (k := 4) (by norm_num)
    (by norm_num) (by rw [Level17.Δ_curve17a1]; norm_num) (by norm_num) (by norm_num) 7 13 12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hw

/-- **Local descent vanishing for `11a1` at `p = 11`** recovered from the general split-node
theorem (split-node witness `(x₀, y₀, α) = (5, 5, 5)`). -/
theorem descentClassesVanishAt_curve11a2_via_splitNode {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (w : HeightOneSpectrum (𝓞 K))
    (hw : ((11 : ℕ) : 𝓀[w.adicCompletion K]) = 0) :
    Kolyvagin.DescentClassesVanishAt (curve11a2⁄ℚ) 11 w :=
  descentClassesVanishAt_of_splitNode hK curve11a2 (N := 11) (k := 5) (by norm_num)
    (by norm_num) (by rw [Δ_curve11a2]; norm_num) (by norm_num) (by norm_num) 5 5 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hw

end SplitNodeVanishing

end TauTrack.GenusOneBSD
