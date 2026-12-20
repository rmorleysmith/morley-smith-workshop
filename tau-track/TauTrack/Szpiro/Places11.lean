module

public import TauTrack.S56.Sha27ThreeAdic
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel

/-!
# The places 5 and 11 of `ℚ`

TauCeti's global Selmer groups index the finite places of `ℚ` by `HeightOneSpectrum (𝓞 ℚ)`. For a
prime `p` let `place p` be the height-one prime `(p)` of `𝓞 ℚ`
(`Rat.HeightOneSpectrum.primesEquiv`). At `place p`:

* `p` is a uniformiser of the integers of `ℚ_p` (`irreducible_natCast_place`), and the residue
  field has `p` elements (`natCard_quotient_natCast_place`);
* a natural number lies in the prime exactly when `p` divides it (`natCast_mem_place_iff`), and a
  prime `q ≠ p` is a unit there;
* an integral Weierstrass equation whose discriminant is not divisible by `p¹²` is minimal
  (`isMinimal_place_of_not_dvd`).

The descent for the `5`-isogeny `11a3 → 11a1` uses `placeFive` and `placeEleven`.

The generic statements are those of S56 (`Sha27ThreeAdic.lean`, for the prime 3) with the prime made
a parameter; the uniformiser lemma follows TauCeti's `valuation_natGenerator`.
-/

@[expose] public section

open IsDedekindDomain NumberField ValuativeRel WeierstrassCurve
open scoped NumberField

namespace TauTrack.Szpiro.Places

open Rat.HeightOneSpectrum

section Generic

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (v : HeightOneSpectrum R) (p : ℕ) (hv : Valued.v (p : v.adicCompletion ℚ) = WithZero.exp (-1 : ℤ))
include hv

/-- **`p` is a uniformiser of the integers of `ℚ_v`** when `v(p) = exp (−1)`. -/
theorem irreducible_natCast_of_valued : Irreducible (p : 𝒪[v.adicCompletion ℚ]) := by
  have hcoe : (((p : 𝒪[v.adicCompletion ℚ]) : v.adicCompletion ℚ)) = p := by norm_cast
  have h1 : (p : 𝒪[v.adicCompletion ℚ]) ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion ℚ] := by
    have := (v.mem_maximalIdeal_integer_pow_iff (K := ℚ)
      (x := (p : 𝒪[v.adicCompletion ℚ])) (n := 1)).2 (by rw [hcoe, hv]; simp)
    simpa using this
  have h2 : (p : 𝒪[v.adicCompletion ℚ]) ∉ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion ℚ] ^ 2 := by
    rw [v.mem_maximalIdeal_integer_pow_iff (K := ℚ), hcoe, hv, WithZero.exp_le_exp]
    norm_num
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[v.adicCompletion ℚ]
  have hm := hϖ.maximalIdeal_eq
  rw [hm, Ideal.mem_span_singleton'] at h1
  obtain ⟨y, hy⟩ := h1
  have hyu : IsUnit y := by
    by_contra hy'
    have hy2 : y ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion ℚ] := hy'
    rw [hm, Ideal.mem_span_singleton'] at hy2
    obtain ⟨z, hz⟩ := hy2
    apply h2
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨z, by rw [← hy, ← hz]; ring⟩
  rw [← hy]
  exact (irreducible_isUnit_mul hyu).2 hϖ

/-- **`#(𝒪_v ⧸ p) = #(R ⧸ v)`** when `p` is a uniformiser. -/
theorem natCard_quotient_natCast_of_valued :
    Nat.card (v.adicCompletionIntegers ℚ ⧸ Ideal.span {(p : v.adicCompletionIntegers ℚ)}) =
      Nat.card (R ⧸ v.asIdeal) := by
  set e := v.integerEquivAdicCompletionIntegers (K := ℚ)
  have hmap : Ideal.span {(p : v.adicCompletionIntegers ℚ)} =
      (Ideal.span {(p : 𝒪[v.adicCompletion ℚ])}).map e := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← Nat.card_congr (Ideal.quotientEquiv _ _ e hmap).toEquiv,
    ← (irreducible_natCast_of_valued v p hv).maximalIdeal_eq]
  change Nat.card 𝓀[v.adicCompletion ℚ] = _
  rw [← Nat.card_congr (v.residueFieldEquivAdicCompletion (K := ℚ)).toEquiv]

end Generic

/-! ### The place `p` of `𝓞 ℚ` -/

section Place

variable (p : Nat.Primes)

/-- **The place of `ℚ` at the prime `p`**, as a height-one prime of `𝓞 ℚ`. -/
noncomputable def place : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm p

theorem natGenerator_place : natGenerator (place p) = p :=
  natGenerator_primesEquiv_symm p

theorem place_asIdeal : (place p).asIdeal = Ideal.span {((p : ℕ) : 𝓞 ℚ)} :=
  asIdeal_primesEquiv_symm p

/-- A natural number lies in the prime `(p)` of `𝓞 ℚ` exactly when `p` divides it. -/
theorem natCast_mem_place_iff {n : ℕ} : (n : 𝓞 ℚ) ∈ (place p).asIdeal ↔ (p : ℕ) ∣ n := by
  rw [natCast_mem_iff_absNorm_asIdeal_dvd, absNorm_asIdeal, natGenerator_place]

theorem valuation_natCast_place : (place p).valuation ℚ (p : ℕ) = WithZero.exp (-1) := by
  have h := valuation_natGenerator (place p)
  rwa [natGenerator_place] at h

omit p in
/-- `Valued.v n = v(n)` for a natural number `n` in a completion of `ℚ`. -/
theorem valued_natCast (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    Valued.v (n : v.adicCompletion ℚ) = v.valuation ℚ n := by
  rw [← v.valuedAdicCompletion_eq_valuation']
  congr 1
  induction n with
  | zero => simp only [Nat.cast_zero, HeightOneSpectrum.adicCompletion.coe_zero]
  | succ n ih =>
    simp only [Nat.cast_succ, HeightOneSpectrum.adicCompletion.coe_add, ih,
      HeightOneSpectrum.adicCompletion.coe_one]

/-- `v(p) = exp (−1)` on the completion of `ℚ` at `place p`. -/
theorem valued_natCast_place :
    Valued.v ((p : ℕ) : (place p).adicCompletion ℚ) = WithZero.exp (-1) := by
  rw [valued_natCast, valuation_natCast_place]

theorem irreducible_natCast_place : Irreducible ((p : ℕ) : 𝒪[(place p).adicCompletion ℚ]) :=
  irreducible_natCast_of_valued (place p) p (valued_natCast_place p)

/-- The residue field of `𝓞 ℚ` at `(p)` has `p` elements. -/
theorem natCard_quotient_place : Nat.card (𝓞 ℚ ⧸ (place p).asIdeal) = p := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, absNorm_asIdeal, natGenerator_place]

/-- `#(𝒪_p ⧸ p) = p`. -/
theorem natCard_quotient_natCast_place :
    Nat.card ((place p).adicCompletionIntegers ℚ ⧸
      Ideal.span {((p : ℕ) : (place p).adicCompletionIntegers ℚ)}) = p := by
  rw [natCard_quotient_natCast_of_valued _ _ (valued_natCast_place p), natCard_quotient_place]

/-- A height-one prime of `𝓞 ℚ` other than `place p` does not contain `p`. -/
theorem natCast_notMem_of_ne_place {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ≠ place p) :
    ((p : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := by
  intro h
  apply hv
  apply HeightOneSpectrum.ext
  have hle : (place p).asIdeal ≤ v.asIdeal := by
    rw [place_asIdeal, Ideal.span_singleton_le_iff_mem]
    exact h
  exact ((place p).isMaximal.eq_of_le v.isPrime.ne_top hle).symm

/-- An integral equation, read over `𝓞 ℚ`, is minimal at `place p` when `p¹²` does not divide its
discriminant. -/
theorem isMinimal_place_of_not_dvd (W : WeierstrassCurve ℤ) (hΔ : ¬ ((p : ℕ) : ℤ) ^ 12 ∣ W.Δ) :
    IsMinimal (Localization.AtPrime (place p).asIdeal) (W.baseChange ℚ) := by
  have hW : (W.map (algebraMap ℤ (𝓞 ℚ))).baseChange ℚ = W.baseChange ℚ := by
    simp only [WeierstrassCurve.baseChange, map_map]
    congr 1
  rw [← hW]
  refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
  rw [place_asIdeal, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    map_Δ]
  intro h
  apply hΔ
  have := map_dvd Rat.ringOfIntegersEquiv h
  rwa [map_pow, map_natCast, algebraMap_int_eq, eq_intCast, map_intCast, Int.cast_id] at this

end Place

/-! ### The places 5 and 11 -/

/-- The prime 5. -/
def primeFive : Nat.Primes := ⟨5, by norm_num⟩

/-- The prime 11. -/
def primeEleven : Nat.Primes := ⟨11, by norm_num⟩

/-- **The place 5 of `ℚ`.** -/
noncomputable abbrev placeFive : HeightOneSpectrum (𝓞 ℚ) := place primeFive

/-- **The place 11 of `ℚ`.** -/
noncomputable abbrev placeEleven : HeightOneSpectrum (𝓞 ℚ) := place primeEleven

theorem placeFive_ne_placeEleven : placeFive ≠ placeEleven := fun h ↦ by
  have := congrArg natGenerator h
  rw [natGenerator_place, natGenerator_place] at this
  exact absurd this (by simp [primeFive, primeEleven])

theorem irreducible_five_placeFive : Irreducible (5 : 𝒪[placeFive.adicCompletion ℚ]) := by
  have h := irreducible_natCast_place primeFive
  rwa [show ((primeFive : ℕ) : 𝒪[placeFive.adicCompletion ℚ]) = 5 by norm_cast] at h

theorem irreducible_eleven_placeEleven : Irreducible (11 : 𝒪[placeEleven.adicCompletion ℚ]) := by
  have h := irreducible_natCast_place primeEleven
  rwa [show ((primeEleven : ℕ) : 𝒪[placeEleven.adicCompletion ℚ]) = 11 by norm_cast] at h

theorem valued_eleven_placeEleven :
    Valued.v (11 : placeEleven.adicCompletion ℚ) = WithZero.exp (-1) := by
  have h := valued_natCast_place primeEleven
  rwa [show ((primeEleven : ℕ) : placeEleven.adicCompletion ℚ) = 11 by norm_cast] at h

theorem five_mem_placeFive_iff {n : ℕ} : (n : 𝓞 ℚ) ∈ placeFive.asIdeal ↔ 5 ∣ n :=
  natCast_mem_place_iff primeFive

theorem eleven_mem_placeEleven_iff {n : ℕ} : (n : 𝓞 ℚ) ∈ placeEleven.asIdeal ↔ 11 ∣ n :=
  natCast_mem_place_iff primeEleven

/-- `5` is a unit at the place 11. -/
theorem five_notMem_placeEleven : (5 : 𝓞 ℚ) ∉ placeEleven.asIdeal := by
  rw [show (5 : 𝓞 ℚ) = ((5 : ℕ) : 𝓞 ℚ) by norm_cast, eleven_mem_placeEleven_iff]
  norm_num

/-- `Valued.v 5 = 1` at the place 11. -/
theorem valued_five_placeEleven : Valued.v (5 : placeEleven.adicCompletion ℚ) = 1 := by
  have h := valuation_natGenerator_of_ne (v := placeFive) (w := placeEleven)
    placeFive_ne_placeEleven.symm
  rw [natGenerator_place] at h
  have h5 := valued_natCast placeEleven 5
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h5
  rw [h5]
  exact h

end TauTrack.Szpiro.Places
