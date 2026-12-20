module

public import TauTrack.Szpiro.Places11
public import TauTrack.Szpiro.Differential11
public import TauTrack.S56.Sha27ThreeTamagawaPlace

/-!
# Tamagawa numbers and local Kummer ratios of `φ : 11a3 → 11a1` at 5 and 11

**Theorem.** Let `E₃ = 11a3 : y² + y = x³ − x²` (`Δ = −11`) and `E₁ = 11a1 :
y² + y = x³ − x² − 10x − 20` (`Δ = −11⁵`), and `φ : E₃ → E₁` Vélu's 5-isogeny. Then

* `c₁₁(E₁) = 5`: split multiplicative reduction of type `I₅` (`tamagawaNumberAt_E11Q_placeEleven`);
* `c₁₁(E₃) = 1`: type `I₁` (`tamagawaNumberAt_E3_placeEleven`);
* `c₅(E₁) = c₅(E₃) = 1`: good reduction;
* both equations are minimal at 5 and at 11 (`Δ` is not divisible by `11¹²`);
* the local Kummer ratios `[E₁(ℚ_v) : φE₃(ℚ_v)] / #E₃(ℚ_v)[φ] = |α_φ|_v⁻¹·c_v(E₁)/c_v(E₃)` are
  **5 at `v = 11`** and **1 at `v = 5`** (`finiteKummerRatio_phi11_placeEleven`,
  `finiteKummerRatio_phi11_placeFive`), with `α_φ = 1` (`Differential.pullbackDifferential_phi11`).

## The argument

Tate's algorithm (TauCeti) stops on an integral equation obtained by a change of variables over
`ℤ`; its local index is the Tamagawa number (`tamagawaNumber_eq_tateLocalIndex`). For `E₁` at 11
the change `(1, 5, 0, 5)` and the root `5` of the tangent quadratic `T² − 14` modulo 11 are
TauCeti's (`tateLocalIndex_curve11a2_11`); for `E₃` at 11 the change `(1, 8, 0, 5)` moves the node
`(8, 5)` of `y² + y = x³ − x²` modulo 11 to the origin, giving `y² + 11y = x³ + 23x² + 176x + 418`,
of type `I₁`. The Kummer ratio is TauCeti's form of Cassels' formula
(`finiteKummerRatio_eq_of_isMinimal`).

## Classical links

* `c₁₁(11a1) = 5` is the order of the cuspidal group `ℤ/5` of `J₀(11)` read in the component
  group of the Néron model at 11 (Mazur, *Modular curves and the Eisenstein ideal*, 1977):
  `E₁(ℚ)_tors ≅ Φ₁₁(E₁) ≅ ℤ/5`.
* The ratios are the local factors of Cassels' formula
  `#Sel_φ(E₃)/#Sel_φ̂(E₁) = (#E₃(ℚ)[φ]/#E₁(ℚ)[φ̂]) · ∏_v [E₁(ℚ_v) : φE₃(ℚ_v)]/#E₃(ℚ_v)[φ]`
  (Cassels 1965). Here the factors are `5` at 11, `1` at every other prime, and `1/5` at the real
  place (both real loci are connected and `E₃(ℝ)[φ]` has five points), while
  `#E₃(ℚ)[φ]/#E₁(ℚ)[φ̂] = 5/1`; the formula gives `#Sel_φ/#Sel_φ̂ = 5`, as found in
  `SelmerBound11` (`#Sel_φ = 5`, `Sel_φ̂ = 0`).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.WorkedExamples
open scoped NumberField

namespace TauTrack.Szpiro.Tamagawa

open TauTrack.S52 TauTrack.BSDLadder.Velu11 TauTrack.Szpiro.Places

attribute [-instance] DivisionRing.toRatAlgebra

/-! ### Tate's algorithm at a place of `𝓞 ℚ` -/

section Generic

variable (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime)
  (h : Irreducible (p : 𝒪[v.adicCompletion ℚ]))
include hp h

/-- A stopping condition of Tate's algorithm over `ℤ` at `p` holds over `𝒪[ℚ_v]` when `p` is a
uniformiser there. -/
theorem isTateTerminal_map_of_irreducible {W : WeierstrassCurve ℤ} {s : ReductionSymbol}
    (hW : W.IsTateTerminal (p : ℤ) s) :
    (W.map (Int.castRingHom 𝒪[v.adicCompletion ℚ])).IsTateTerminal
      (p : 𝒪[v.adicCompletion ℚ]) s := by
  have hdvd := hp.pow_dvd_intCast_iff (R := 𝒪[v.adicCompletion ℚ]) (.of_ne_zero h.ne_zero)
    h.not_isUnit
  have := (isTateTerminal_map_iff (W := W) (ϖ := (p : ℤ))
    (Int.castRingHom 𝒪[v.adicCompletion ℚ]) (s := s) (fun n x => by simpa using hdvd n x)).2 hW
  simpa using this

/-- **The Tamagawa number at `v` is Tate's local index** of an integral equation on which the
algorithm stops after a change of variables over `ℤ`. -/
theorem tamagawaNumberAt_eq_tateLocalIndex (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    (C₀ : VariableChange ℤ) {s : ReductionSymbol} (hW : (C₀ • W).IsTateTerminal (p : ℤ) s) :
    (W.baseChange ℚ).tamagawaNumberAt v =
      ((C₀ • W).map (Int.castRingHom 𝒪[v.adicCompletion ℚ])).tateLocalIndex
        (p : 𝒪[v.adicCompletion ℚ]) s := by
  classical
  let Kv := v.adicCompletion ℚ
  let O := 𝒪[v.adicCompletion ℚ]
  let W₀ : WeierstrassCurve O := (C₀ • W).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(p : O)} := h.maximalIdeal_eq
  have hW' : W₀.baseChange Kv = (C₀.map (algebraMap ℤ Kv)) • ((W.baseChange ℚ).baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, WeierstrassCurve.baseChange, map_map, e1, e2, map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW']
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (v.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[v.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField (valuation (v.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[v.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW']
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal (p : O) s := by
    rw [hint]
    exact isTateTerminal_map_of_irreducible v hp h hW
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation (v.adicCompletion ℚ)) hϖ
    (s := s) hterm]
  have h4 : (integralModel O (W₀.baseChange Kv)).tateLocalIndex (p : O) s =
      W₀.tateLocalIndex (p : O) s := by
    rw [hint]
  exact h4

end Generic

/-! ### The Tamagawa numbers -/

theorem irreducible_natCast_eleven :
    Irreducible ((11 : ℕ) : 𝒪[placeEleven.adicCompletion ℚ]) := by
  have h := irreducible_eleven_placeEleven
  rwa [← Nat.cast_ofNat] at h

theorem irreducible_natCast_five : Irreducible ((5 : ℕ) : 𝒪[placeFive.adicCompletion ℚ]) := by
  have h := irreducible_five_placeFive
  rwa [← Nat.cast_ofNat] at h

/-- **`c₁₁(11a1) = 5`**: split multiplicative reduction of type `I₅`. -/
theorem tamagawaNumberAt_E11Q_placeEleven :
    (curve11a2.baseChange ℚ).tamagawaNumberAt placeEleven = 5 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex placeEleven (by norm_num) irreducible_natCast_eleven
    curve11a2 ⟨1, 5, 0, 5⟩ (s := .I 5) (by simp [variableChange_def, Δ, b₂, b₄, b₆, b₈]),
    Nat.cast_ofNat]
  exact tateLocalIndex_curve11a2_11

/-- **`c₁₁(11a3) = 1`**: type `I₁`; the change `(1, 8, 0, 5)` moves the node to the origin. -/
theorem tamagawaNumberAt_E3_placeEleven :
    (curve11a3.baseChange ℚ).tamagawaNumberAt placeEleven = 1 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex placeEleven (by norm_num) irreducible_natCast_eleven
    curve11a3 ⟨1, 8, 0, 5⟩ (s := .I 1) (by
      simp only [isTateTerminal_I_add_one, variableChange_def, Δ, b₂, b₄, b₆, b₈]
      norm_num)]
  exact tateLocalIndex_I_one

/-- **`c₅(11a1) = 1`**: good reduction at 5. -/
theorem tamagawaNumberAt_E11Q_placeFive :
    (curve11a2.baseChange ℚ).tamagawaNumberAt placeFive = 1 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex placeFive (by norm_num) irreducible_natCast_five
    curve11a2 1 (s := .I 0) (by rw [one_smul, isTateTerminal_I_zero, Δ_curve11a2]; norm_num)]
  exact tateLocalIndex_I_zero

/-- **`c₅(11a3) = 1`**: good reduction at 5. -/
theorem tamagawaNumberAt_E3_placeFive :
    (curve11a3.baseChange ℚ).tamagawaNumberAt placeFive = 1 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex placeFive (by norm_num) irreducible_natCast_five
    curve11a3 1 (s := .I 0) (by rw [one_smul, isTateTerminal_I_zero, Δ_curve11a3]; norm_num)]
  exact tateLocalIndex_I_zero

/-! ### Minimality -/

instance isMinimal_E11Q_placeEleven :
    IsMinimal (Localization.AtPrime placeEleven.asIdeal) (curve11a2.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeEleven curve11a2 (by
    rw [Δ_curve11a2]; change ¬ (11 : ℤ) ^ 12 ∣ -11 ^ 5; decide)

instance isMinimal_E3_placeEleven :
    IsMinimal (Localization.AtPrime placeEleven.asIdeal) (curve11a3.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeEleven curve11a3 (by
    rw [Δ_curve11a3]; change ¬ (11 : ℤ) ^ 12 ∣ -11; decide)

instance isMinimal_E11Q_placeFive :
    IsMinimal (Localization.AtPrime placeFive.asIdeal) (curve11a2.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeFive curve11a2 (by
    rw [Δ_curve11a2]; change ¬ (5 : ℤ) ^ 12 ∣ -11 ^ 5; decide)

instance isMinimal_E3_placeFive :
    IsMinimal (Localization.AtPrime placeFive.asIdeal) (curve11a3.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeFive curve11a3 (by
    rw [Δ_curve11a3]; change ¬ (5 : ℤ) ^ 12 ∣ -11; decide)

/-! ### The local Kummer ratios -/

theorem degree_phi11_ne_zero : (phi11.degree : 𝓞 ℚ) ≠ 0 := by
  rw [degree_phi11]
  intro h
  have := congrArg Rat.ringOfIntegersEquiv h
  rw [map_natCast, map_zero] at this
  norm_num at this

theorem two_ne_zero_adicCompletion (v : HeightOneSpectrum (𝓞 ℚ)) :
    (2 : v.adicCompletion ℚ) ≠ 0 := by
  rw [← map_ofNat (algebraMap ℚ (v.adicCompletion ℚ)) 2]
  exact (map_ne_zero_iff _ (algebraMap ℚ (v.adicCompletion ℚ)).injective).mpr two_ne_zero

theorem pullbackDifferential_phi11_eq_one_smul :
    phi11.pullbackDifferential
        (Affine.invariantDifferential (curve11a2.baseChange ℚ).toAffine) =
      (1 : ℚ) • Affine.invariantDifferential (curve11a3.baseChange ℚ).toAffine := by
  rw [one_smul]
  exact Differential.pullbackDifferential_phi11

/-- **The local Kummer ratio of `φ` at 11 is 5**: `|1|⁻¹ · c₁₁(E₁)/c₁₁(E₃) = 5/1`. -/
theorem finiteKummerRatio_phi11_placeEleven : phi11.finiteKummerRatio placeEleven = 5 := by
  rw [Isogeny.finiteKummerRatio_eq_of_isMinimal phi11 pullbackDifferential_phi11_eq_one_smul
    placeEleven (two_ne_zero_adicCompletion _) degree_phi11_ne_zero,
    tamagawaNumberAt_E11Q_placeEleven, tamagawaNumberAt_E3_placeEleven]
  simp

/-- **The local Kummer ratio of `φ` at 5 is 1**: `|1|⁻¹ · c₅(E₁)/c₅(E₃) = 1`. -/
theorem finiteKummerRatio_phi11_placeFive : phi11.finiteKummerRatio placeFive = 1 := by
  rw [Isogeny.finiteKummerRatio_eq_of_isMinimal phi11 pullbackDifferential_phi11_eq_one_smul
    placeFive (two_ne_zero_adicCompletion _) degree_phi11_ne_zero,
    tamagawaNumberAt_E11Q_placeFive, tamagawaNumberAt_E3_placeFive]
  simp

end TauTrack.Szpiro.Tamagawa
