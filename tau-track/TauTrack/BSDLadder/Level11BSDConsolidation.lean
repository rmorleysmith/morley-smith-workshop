module

public import TauTrack.Szpiro.SelmerBound11
public import TauTrack.Heegner.Level11HeegnerSystem
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.HeegnerBridge.Instances.GenusOneBridge

/-!
# Level-11 Birch–Swinnerton-Dyer Consolidation (`11a1` / `curve11a2`)

This module unites the level-11 modularity, Manin-constant, and `2`- & `5`-isogeny descent package
(`EichlerShimura11`, `ManinLattice11`, `Velu11`, `SelmerBound11`) with the unconditional ring-class
Heegner–Kolyvagin package (`Level11HeegnerSystem`), adds two new unconditional Kolyvagin prime
certificates (`p = 23` and `p = 37` over `ℚ(√−2)`), and exports self-contained headline theorems
directly on `(TauCeti.WorkedExamples.curve11a2.baseChange ℚ)`:

1. **Modularity, entire continuation, central value, rank clause, BSD quotient, & BSD equivalence**:
   * `modularity_curve11a2`: `(curve11a2.baseChange ℚ).LFunction n = newform11 n`.
   * `exists_isContinuationOn_univ_curve11a2`: `L(11a1, s)` continues analytically to all of `ℂ`.
   * `eqOn_Lf11_of_isContinuationOn`: every continuation of `L(11a1, s)` agrees with `S48.Lf`.
   * `L_curve11a2_one_eq_period_div_five`: every continuation satisfies `F(1) = Ω(11a1) / 5`.
   * `analyticOrderAt_eq_finrank_curve11a2`: **the BSD rank clause for `11a1`, unconditionally**.
   * `bsdQuotient_curve11a2`: `(curve11a2.baseChange ℚ).bsdQuotient = Ω(11a1) · #Ш / 5`.
   * `birchSwinnertonDyer_curve11a2_iff`:
     `BirchSwinnertonDyer ↔ (Finite Ш → Nat.card Ш = 1)`.

2. **Two new unconditional Kolyvagin `Ш`-vanishing certificates over `ℚ(√−2)` (`D = −8`)**:
   * `heegnerPointNeg8_ne_nsmul_add_of`, `heegnerPointNeg8_not_mem_nsmul_of`: generic `D = −8`
     non-divisibility reduction to `E^{(−8)}(ℚ)`.
   * `sha_11a1_twentythree_eq_bot`: **`Ш(11a1/ℚ)[23] = 0`** (`ℓ = 23`, `#E^{(−8)}(𝔽₂₃) = 23 · 1`).
   * `sha_11a1_thirtyseven_eq_bot`: **`Ш(11a1/ℚ)[37] = 0`** (`ℓ = 61`, `#E^{(−8)}(𝔽₆₁) = 37 · 2`).

3. **Master 9-prime unconditional `Ш[p] = 0` & consolidated BSD theorem**:
   * `provedShaPrimes11`: `{2, 3, 5, 7, 13, 17, 19, 23, 37}`.
   * `torsionBy_sha_curve11a2_eq_bot_of_mem`: **`Ш(11a1/ℚ)[p] = 0`** for all
     `p ∈ {2, 3, 5, 7, 13, 17, 19, 23, 37}`, unconditionally.
   * `birchSwinnertonDyer_curve11a2_of_sha_away`: full `BirchSwinnertonDyer` for `11a1` from
     `Ш[p] = 0` at primes `p ∉ {2, 3, 5, 7, 13, 17, 19, 23, 37}` alone (no `Finite Ш` input).

**Update (14 Dec 2026).** `Ш(11a1/ℚ)[p] = 0` is proved for every prime `p`, and `Ш(11a1/ℚ) = 0`:
`Index11/ShaAllPrimes.lean`, `Index11/ShaEleven.lean` (`birchSwinnertonDyer_curve11a2`, no hypothesis) and
`Index11/ShaTrivial.lean` (`sha_curve11a2_eq_bot`, `leadingCoeff_curve11a2_eq_period_div_five`). The
statements below that list particular primes or keep a hypothesis on the remaining ones are earlier stages of
that result.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.WorkedExamples

namespace TauTrack.BSDLadder.Level11BSDConsolidation

open TauTrack.S48 TauTrack.S52 TauTrack.Index11 TauTrack.Kolyvagin
open TauTrack.BSDLadder.Velu11 TauTrack.Szpiro TauTrack.Szpiro.EichlerShimura
open TauTrack.Szpiro.SelmerDual TauTrack.Heegner.Level11HeegnerSystem

/-! ### 1. Modularity, Central Value, Rank Clause, BSD Quotient, & Exact BSD Equivalence -/

/-- **Unconditional modularity of `11a1`**: the Dirichlet coefficients of
`L(curve11a2.baseChange ℚ, s)` match those of the weight-2 level-11 newform `η(z)²η(11z)²`. -/
theorem modularity_curve11a2 (n : ℕ) :
    (curve11a2.baseChange ℚ).LFunction n = newform11 n :=
  modularity_E11Q n

/-- **Entire analytic continuation of `L(11a1, s)`**: the Dirichlet series of
`curve11a2.baseChange ℚ` extends analytically to all of `ℂ`. -/
theorem exists_isContinuationOn_univ_curve11a2 :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (curve11a2.baseChange ℚ).LFunction) F Set.univ :=
  exists_isContinuationOn_univ_E11Q

/-- **Uniqueness of continuation**: every analytic continuation `F` of `L(11a1, s)` on `U` agrees
with `S48.Lf` on `U`. -/
theorem eqOn_Lf11_of_isContinuationOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (curve11a2.baseChange ℚ).LFunction) F U) :
    Set.EqOn F S48.Lf U :=
  eqOn_Lf_of_traces (fun p _ h11 ↦ frobeniusTrace_curve11a2_eq_newform11 p h11) hF

/-- **Unconditional central `L`-value formula for `11a1`**: every continuation `F` of `L(11a1, s)`
to a domain containing `1` satisfies `F(1) = Ω(11a1) / 5` (Manin constant `1`, ratio `1 / 5`). -/
theorem L_curve11a2_one_eq_period_div_five {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (curve11a2.baseChange ℚ).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = (((curve11a2.baseChange ℚ).minimalRealPeriod / 5 : ℝ) : ℂ) := by
  rw [eqOn_Lf11_of_isContinuationOn hF h₁]
  push_cast
  rw [show ((curve11a2.baseChange ℚ).minimalRealPeriod : ℂ) = 5 * S48.Lf 1 from
    minimalRealPeriod_E11Q_eq_five_mul_Lf_one]
  ring

/-- **The BSD rank clause for `11a1`, unconditionally**: every analytic continuation `F` of
`L(11a1, s)` to a connected open neighborhood of `1` satisfies
`ord_{s=1} F = rank 11a1(ℚ) = 0`. -/
theorem analyticOrderAt_eq_finrank_curve11a2 ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ (curve11a2.baseChange ℚ).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ (curve11a2.baseChange ℚ).toAffine.Point :=
  analyticOrderAt_eq_finrank_E11Q hF h₁

set_option linter.concreteInstances false in
/-- **The BSD quotient of `11a1` is `Ω(11a1) · #Ш / 5`**: rank `0` gives regulator `1`, the
Tamagawa product is `c₁₁ = 5`, and `#11a1(ℚ)_tors = 5`, so `5 / 5² = 1 / 5`. -/
theorem bsdQuotient_curve11a2 [Finite (curve11a2.baseChange ℚ).sha] :
    (curve11a2.baseChange ℚ).bsdQuotient =
      (curve11a2.baseChange ℚ).minimalRealPeriod *
        Nat.card (curve11a2.baseChange ℚ).sha / 5 := by
  have hreg : (curve11a2.baseChange ℚ).toAffine.regulator = 1 := by
    refine Affine.regulator_eq_one_of_finrank_eq_zero
      (W := (curve11a2.baseChange ℚ).toAffine) ?_
    have hle := Submodule.finrank_quotient_le
      (Submodule.torsion ℤ (curve11a2.baseChange ℚ).toAffine.Point)
    rw [finrank_point_curve11a2] at hle
    exact Nat.le_zero.1 hle
  rw [bsdQuotient_def, hreg, tamagawaProduct_curve11a2_eq_five, card_torsion_curve11a2]
  push_cast
  ring

/-- **Exact BSD equivalence for `11a1`**: since modularity, rank `0`, Manin constant `1`,
`∏ c_p = 5`, and `#E(ℚ)_tors = 5` are all proved unconditionally, TauCeti's full
`BirchSwinnertonDyer` predicate for `11a1` is equivalent to `Finite Ш → #Ш = 1`. -/
theorem birchSwinnertonDyer_curve11a2_iff :
    (curve11a2.baseChange ℚ).BirchSwinnertonDyer ↔
      (Finite (curve11a2.baseChange ℚ).sha → Nat.card (curve11a2.baseChange ℚ).sha = 1) := by
  constructor
  · intro h hfin
    obtain ⟨F, hF⟩ := exists_isContinuationOn_univ_curve11a2
    have h1 := h.apply_one_eq_bsdQuotient hF (Set.mem_univ 1) finrank_point_curve11a2
    rw [L_curve11a2_one_eq_period_div_five hF (Set.mem_univ 1), bsdQuotient_curve11a2] at h1
    have h2 : (curve11a2.baseChange ℚ).minimalRealPeriod / 5 =
        (curve11a2.baseChange ℚ).minimalRealPeriod *
          Nat.card (curve11a2.baseChange ℚ).sha / 5 := by
      exact_mod_cast h1
    have h3 : (curve11a2.baseChange ℚ).minimalRealPeriod * 1 =
        (curve11a2.baseChange ℚ).minimalRealPeriod *
          (Nat.card (curve11a2.baseChange ℚ).sha : ℝ) := by
      linarith
    exact_mod_cast (mul_left_cancel₀
      (curve11a2.baseChange ℚ).minimalRealPeriod_pos.ne' h3).symm
  · intro h
    refine ⟨analyticOrderAt_eq_finrank_curve11a2, ?_⟩
    intro hfin F U hF h₁
    exact (birchSwinnertonDyer_E11Q_of_card_sha (h hfin)).leadingCoeff_eq_bsdQuotient hF h₁

/-! ### 2. Unconditional Kolyvagin `Ш` Certificates at `p = 23` and `p = 37` over `ℚ(√−2)` -/

section Neg8Certificates

private theorem fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

private theorem fact_prime_37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩

private theorem fact_prime_61 : Fact (Nat.Prime 61) := ⟨by norm_num⟩

attribute [local instance] fact_prime_23 fact_prime_37 fact_prime_61
attribute [local instance] TauTrack.Index11.fact_neg2

/-- **Generic `D = −8` non-divisibility modulo torsion**: as soon as `(−28, 968) ∉ p · E^{(−8)}(ℚ)`,
the `D = −8` Heegner point `(−3 + s, 3 + 3s)` (`s² = −2`) does not lie in `p · E(K) + E(K)_tors`. -/
theorem heegnerPointNeg8_ne_nsmul_add_of {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {s : K} (hs : s ^ 2 = -2) {p : ℕ}
    (hp : ∀ R : ((twistModel (-8)).baseChange ℚ).toAffine.Point, p • R ≠ twistPointNeg8)
    (Q T : (curveK K).toAffine.Point) (hT : IsOfFinAddOrder T) :
    p • Q + T ≠ heegnerPointNeg8 hs := by
  intro h
  have ht := sq_two_mul hs
  have hD : ¬IsSquare ((-8 : ℤ) : ℚ) := fun hsq ↦ by
    have := hsq.nonneg
    norm_num at this
  obtain ⟨σ, hσ, hσt⟩ := exists_algEquiv_apply_eq_neg hD ht
  have hσs : σ s = -s := by
    have h2 := hσt
    simp only [map_mul, map_ofNat] at h2
    linear_combination h2 / 2
  obtain ⟨R', hR'⟩ := exists_minus (by norm_num) ht hσ hσt Q
  obtain ⟨T', hT'⟩ := exists_minus (by norm_num) ht hσ hσt T
  have key := twistEquiv_heegnerPointNeg8_sub hs σ hσs
  rw [← h] at key
  have hbc : bcK K _ (p • R' + T') = bcK K _ twistPointNeg8 := by
    rw [map_add, map_nsmul, hR', hT', ← key, ← map_nsmul, ← map_add]
    congr 1
    rw [map_add, map_nsmul, nsmul_sub]
    abel
  have hR := bcK_injective (K := K) _ hbc
  have hT'0 : T' = 0 := by
    have hmem : T' ∈ AddCommGroup.torsion ((twistModel (-8)).baseChange ℚ).toAffine.Point := by
      rw [AddCommGroup.mem_torsion]
      obtain ⟨n, hn, hnT⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, bcK_injective (K := K) _ ?_⟩
      rw [map_nsmul, hT', ← map_nsmul, nsmul_sub, ← map_nsmul, hnT]
      simp
    rw [torsion_twistModel_neg8_eq_bot] at hmem
    exact AddSubgroup.mem_bot.mp hmem
  rw [hT'0, add_zero] at hR
  exact hp R' hR

/-- **Generic `D = −8` non-divisibility (h5)**: if `(−28, 968) ∉ p · E^{(−8)}(ℚ)`, then
`heegnerPointNeg8 hs ∉ p · E(K)`. -/
theorem heegnerPointNeg8_not_mem_nsmul_of {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {s : K} (hs : s ^ 2 = -2) {p : ℕ}
    (hp : ∀ R : ((twistModel (-8)).baseChange ℚ).toAffine.Point, p • R ≠ twistPointNeg8)
    (Q : (curveK K).toAffine.Point) :
    p • Q ≠ heegnerPointNeg8 hs := by
  simpa using heegnerPointNeg8_ne_nsmul_add_of hs hp Q 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by simp⟩)

theorem isElliptic_twistModel_neg8_zmod_23 :
    ((twistModel (-8)).map (Int.castRingHom (ZMod 23))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#E^{(−8)}(𝔽₂₃) = 23 = 23 · 1`. -/
theorem card_twistModel_neg8_zmod_23 :
    Nat.card ((twistModel (-8)).map (Int.castRingHom (ZMod 23))).toAffine.Point = 23 := by
  have := isElliptic_twistModel_neg8_zmod_23
  rw [card_point_zmod]; decide +kernel

theorem nonsingular_twistPoint_neg8_zmod_23 :
    ((twistModel (-8)).map (Int.castRingHom (ZMod 23))).toAffine.Nonsingular
      ((-28 : ℤ) : ZMod 23) ((968 : ℤ) : ZMod 23) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- `(−28, 968) ∉ 23 · E^{(−8)}(ℚ)`: `#E^{(−8)}(𝔽₂₃) = 23 · 1` and `(−28, 968) ≡ (18, 2) ≠ O`. -/
theorem twentythree_nsmul_ne_twistPointNeg8
    (R : ((twistModel (-8)).baseChange ℚ).toAffine.Point) :
    23 • R ≠ twistPointNeg8 :=
  nsmul_ne_some_of_card (twistModel (-8)) 23 (by rw [Δ_twistModel]; norm_num)
    nonsingular_twistPoint_neg8' nonsingular_twistPoint_neg8_zmod_23 (p := 23) (m := 1)
    (by rw [card_twistModel_neg8_zmod_23]) (by rw [one_nsmul]; exact Point.some_ne_zero _) R

/-- **Completely unconditional**: `Ш(11a1/ℚ)[23] = 0`, via the ring-class Heegner–Kolyvagin system
over `ℚ(√−2)` (`jacobiSym (-8) 23 = -1`). -/
theorem sha_11a1_twentythree_eq_bot :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha 23 = ⊥ :=
  (kolyvagin_11a1_Kneg2_unconditional (p := 23) (by norm_num) (by norm_num) (by norm_num)
    (by rw [discr_Kneg2]; norm_num)
    (heegnerPointNeg8_not_mem_nsmul_of omega_sq_neg2 twentythree_nsmul_ne_twistPointNeg8)).2

theorem isElliptic_twistModel_neg8_zmod_61 :
    ((twistModel (-8)).map (Int.castRingHom (ZMod 61))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#E^{(−8)}(𝔽₆₁) = 74 = 37 · 2`. -/
theorem card_twistModel_neg8_zmod_61 :
    Nat.card ((twistModel (-8)).map (Int.castRingHom (ZMod 61))).toAffine.Point = 74 := by
  have := isElliptic_twistModel_neg8_zmod_61
  rw [card_point_zmod]; decide +kernel

theorem nonsingular_twistPoint_neg8_zmod_61 :
    ((twistModel (-8)).map (Int.castRingHom (ZMod 61))).toAffine.Nonsingular
      ((-28 : ℤ) : ZMod 61) ((968 : ℤ) : ZMod 61) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

theorem two_nsmul_twistPoint_neg8_zmod_61_ne_zero :
    2 • (Point.some _ _ nonsingular_twistPoint_neg8_zmod_61) ≠ 0 := by
  decide +kernel

/-- `(−28, 968) ∉ 37 · E^{(−8)}(ℚ)`: `#E^{(−8)}(𝔽₆₁) = 37 · 2` and `2 · (−28, 968) ≢ O mod 61`. -/
theorem thirtyseven_nsmul_ne_twistPointNeg8
    (R : ((twistModel (-8)).baseChange ℚ).toAffine.Point) :
    37 • R ≠ twistPointNeg8 :=
  nsmul_ne_some_of_card (twistModel (-8)) 61 (by rw [Δ_twistModel]; norm_num)
    nonsingular_twistPoint_neg8' nonsingular_twistPoint_neg8_zmod_61 (p := 37) (m := 2)
    (by rw [card_twistModel_neg8_zmod_61]) two_nsmul_twistPoint_neg8_zmod_61_ne_zero R

/-- **Completely unconditional**: `Ш(11a1/ℚ)[37] = 0`, via the ring-class Heegner–Kolyvagin system
over `ℚ(√−2)` (`jacobiSym (-8) 37 = -1`). -/
theorem sha_11a1_thirtyseven_eq_bot :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha 37 = ⊥ :=
  (kolyvagin_11a1_Kneg2_unconditional (p := 37) (by norm_num) (by norm_num) (by norm_num)
    (by rw [discr_Kneg2]; norm_num)
    (heegnerPointNeg8_not_mem_nsmul_of omega_sq_neg2 thirtyseven_nsmul_ne_twistPointNeg8)).2

end Neg8Certificates

/-! ### 3. Master 9-Prime Unconditional `Ш` Vanishing & Consolidated BSD Theorem -/

/-- The 9 primes `p` for which `Ш(11a1/ℚ)[p] = 0` is proved completely unconditionally:
`2` (`2`-descent + Vélu `5`-isogeny), `5` (Greenberg–Wiles `5`-isogeny Selmer duality),
`3, 13, 17, 19` (Heegner–Kolyvagin over `ℚ(√−7)`), and `7, 23, 37` (Heegner–Kolyvagin over
`ℚ(√−2)`). -/
def provedShaPrimes11 : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 23, 37}

/-- **Unconditional `Ш(11a1/ℚ)[p] = 0` across all 9 primes in `provedShaPrimes11`**. -/
theorem torsionBy_sha_curve11a2_eq_bot_of_mem {p : ℕ} (hp : p ∈ provedShaPrimes11) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  simp only [provedShaPrimes11, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sha_torsionBy_two_E11Q
  · exact sha_11a1_three_eq_bot.2
  · exact torsionBy_sha_five_E11Q
  · exact sha_11a1_seven_eq_bot.2
  · exact sha_11a1_thirteen_eq_bot.2
  · exact sha_11a1_seventeen_eq_bot.2
  · exact sha_11a1_nineteen_eq_bot.2
  · exact sha_11a1_twentythree_eq_bot
  · exact sha_11a1_thirtyseven_eq_bot

/-- **Consolidated BSD theorem for `11a1`**: TauCeti's full `BirchSwinnertonDyer` conjecture holds
for `curve11a2.baseChange ℚ` assuming only `Ш(11a1/ℚ)[p] = 0` for primes
`p ∉ {2, 3, 5, 7, 13, 17, 19, 23, 37}` (with no finiteness hypothesis on `Ш`). -/
theorem birchSwinnertonDyer_curve11a2_of_sha_away
    (hsha : ∀ p : ℕ, p.Prime → p ∉ provedShaPrimes11 →
      AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥) :
    (curve11a2.baseChange ℚ).BirchSwinnertonDyer := by
  rw [birchSwinnertonDyer_curve11a2_iff]
  intro hfin
  refine natCard_eq_one_of_torsionBy_prime fun p hp ↦ ?_
  by_cases hmem : p ∈ provedShaPrimes11
  · exact torsionBy_sha_curve11a2_eq_bot_of_mem hmem
  · exact hsha p hp hmem

end TauTrack.BSDLadder.Level11BSDConsolidation
