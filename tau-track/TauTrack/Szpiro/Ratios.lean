module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Szpiro
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.WorkedExamples
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import TauCeti.RingTheory.Radical.Ideal
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm
public import TauTrack.S48.BSD11
public import TauTrack.S51.Rank389
public import TauTrack.S51.Rank5077
public import TauTrack.S56.Period27

/-!
# Szpiro ratios of the corpus curves

Szpiro's conjecture (Szpiro, Astérisque 183 (1990); Oesterlé, Bourbaki 694 (1988)) bounds the
minimal discriminant of an elliptic curve over `ℚ` by its conductor, `|Δ_min| ≪_ε N^{6 + ε}`. Its
measure on a single curve is the **Szpiro ratio** `σ = log |Δ_min| / log N`. TauCeti states both
against the algorithmic conductor `N = ∏ p^{f_p}`, `f_p = v_p(Δ_min) − m_p + 1` read off Tate's
algorithm (`WeierstrassCurve.algorithmicSzpiroRatio`, `TauCeti.AlgorithmicSzpiroConjecture`).
This file evaluates `σ` on the five curves of the corpus.

| curve | equation | `Δ_min` | `N` | `σ` |
|---|---|---|---|---|
| 11a1 | `y² + y = x³ − x² − 10x − 20` | `−11⁵` | `11` | `5` |
| 27a3 | `y² + y = x³` | `−3³` | `3³` | `1` |
| 37a1 | `y² + y = x³ − x` | `37` | `37` | `1` |
| 389a1 | `y² + y = x³ + x² − 2x` | `389` | `389` | `1` |
| 5077a1 | `y² + y = x³ − 7x + 6` | `5077` | `5077` | `1` |

## The semistable case: `σ` is the quality of the discriminant

For a semistable curve with a global minimal equation over `ℤ`, TauCeti's
`isSemistable_iff_algorithmicConductor_eq_radical` gives `N = rad(Δ_min)`. So
(`algorithmicSzpiroRatio_eq_log_div_log_radical`)

  `σ(E) = log |Δ_min| / log rad(Δ_min)`,

the abc quality of the single integer `Δ_min`. For four of the five curves `Δ_min` is `±pᵏ` with
`p ∤ c₄`, and `σ = k` (`algorithmicSzpiroRatio_eq_of_natAbs_Δ_eq_pow`): this is the link through
which the four semistable rows reach Szpiro's ratio. `c₄` and `Δ` are coprime in each case, which
gives both global minimality and semistability (TauCeti's `isGlobalMinimal_baseChange_of_isCoprime`,
`isSemistable_baseChange_of_isCoprime`).

## The additive case 27a3

`y² + y = x³` has additive reduction at `3`. TauCeti's certificate
`isMinimal_and_exists_isTateTerminal_curve27a4_3` runs Tate's algorithm there and stops at Kodaira
type `II`, whose component count is `m = 1`; with `v₃(Δ_min) = 3` this gives `f₃ = 3`
(`algorithmicOggExponent_E27Q`), so `N = 27 = |Δ_min|` and `σ = 1`. Global minimality is S56's
`isGlobalMinimal_E27Q`.

## Szpiro's inequality on these curves

All five ratios are at most `5`, so `|Δ_min| ≤ N⁵ ≤ N⁶`: the five curves satisfy Szpiro's inequality
with constant `1` and `ε = 0` (`absNorm_minimalDiscriminantIdeal_le_pow_five`).

## Main results

* `absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal`: `|Δ_min| = |Δ|` for a global minimal
  equation over `ℤ`.
* `absNorm_algorithmicConductor_of_isSemistable`: `N = rad |Δ|` for a semistable curve with a global
  minimal equation over `ℤ`.
* `algorithmicSzpiroRatio_eq_log_div_log_radical`: `σ = log |Δ| / log rad |Δ|` in that case.
* `algorithmicSzpiroRatio_eq_of_natAbs_Δ_eq_pow`: `σ = k` when `|Δ| = pᵏ` and `Δ`, `c₄` are coprime.
* `algorithmicSzpiroRatio_E11Q`: `σ(11a1) = 5`; `algorithmicSzpiroRatio_E37Q`,
  `algorithmicSzpiroRatio_E389Q`, `algorithmicSzpiroRatio_E5077Q`, `algorithmicSzpiroRatio_E27Q`:
  `σ = 1` for 37a1, 389a1, 5077a1 and 27a3.
* `absNorm_algorithmicConductor_E11Q` and companions: `N = 11, 27, 37, 389, 5077`, the levels of
  the newforms attached to these curves in Cremona's tables.

## References

* L. Szpiro, *Discriminant et conducteur des courbes elliptiques*, Astérisque 183 (1990), 7–18.
* J. Oesterlé, *Nouvelles approches du « théorème » de Fermat*, Séminaire Bourbaki 694 (1988).
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, IV.9–IV.11.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, the tables.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open UniqueFactorizationMonoid TauCeti TauCeti.WorkedExamples

namespace TauTrack.Szpiro

/-! ### Global minimal equations over `ℤ` -/

section General

variable {W₀ : WeierstrassCurve ℤ} [(W₀.baseChange ℚ).IsElliptic]

theorem algebraMap_Δ (W₀ : WeierstrassCurve ℤ) :
    algebraMap ℤ ℚ W₀.Δ = (W₀.baseChange ℚ).Δ := by
  rw [WeierstrassCurve.baseChange, map_Δ]

/-- **The minimal discriminant of a global minimal equation over `ℤ` is its discriminant**:
`|Δ_min| = |Δ|`. -/
theorem absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal
    (h : IsGlobalMinimal ℤ (W₀.baseChange ℚ)) :
    Ideal.absNorm (minimalDiscriminantIdeal ℤ (W₀.baseChange ℚ)) = W₀.Δ.natAbs := by
  rw [minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal h (algebraMap_Δ W₀),
    Int.absNorm_span_singleton]

/-- **The conductor of a semistable curve is the radical of its minimal discriminant**:
`N = rad |Δ|` for a semistable curve with a global minimal equation over `ℤ`
(TauCeti's `isSemistable_iff_algorithmicConductor_eq_radical`). -/
theorem absNorm_algorithmicConductor_of_isSemistable
    (h : IsGlobalMinimal ℤ (W₀.baseChange ℚ)) (hs : IsSemistable ℤ (W₀.baseChange ℚ)) :
    Ideal.absNorm (algorithmicConductor ℤ (W₀.baseChange ℚ)) = radical W₀.Δ.natAbs := by
  rw [(isSemistable_iff_algorithmicConductor_eq_radical _).1 hs,
    minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal h (algebraMap_Δ W₀),
    radical_span_singleton, Int.absNorm_span_singleton, ← Int.radical_natAbs_eq_radical,
    Int.natAbs_natCast]

/-- **The Szpiro ratio of a semistable curve is the quality of its discriminant**:
`σ = log |Δ| / log rad |Δ|`. -/
theorem algorithmicSzpiroRatio_eq_log_div_log_radical
    (h : IsGlobalMinimal ℤ (W₀.baseChange ℚ)) (hs : IsSemistable ℤ (W₀.baseChange ℚ))
    (hN : 1 < Ideal.absNorm (algorithmicConductor ℤ (W₀.baseChange ℚ))) :
    (W₀.baseChange ℚ).algorithmicSzpiroRatio hN =
      Real.log W₀.Δ.natAbs / Real.log ((radical W₀.Δ.natAbs : ℕ) : ℝ) := by
  rw [algorithmicSzpiroRatio_def, absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal h,
    absNorm_algorithmicConductor_of_isSemistable h hs]

/-- When `Δ` and `c₄` are coprime the curve is semistable with a global minimal equation, and its
conductor is `rad |Δ|`. -/
theorem absNorm_algorithmicConductor_of_isCoprime (hc : IsCoprime W₀.Δ W₀.c₄) :
    Ideal.absNorm (algorithmicConductor ℤ (W₀.baseChange ℚ)) = radical W₀.Δ.natAbs :=
  absNorm_algorithmicConductor_of_isSemistable (isGlobalMinimal_baseChange_of_isCoprime W₀ hc)
    (isSemistable_baseChange_of_isCoprime W₀ hc)

theorem radical_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : radical (p ^ k) = p := by
  rw [radical_pow_of_prime (Nat.prime_iff.mp hp) hk, normalize_eq]

/-- When `|Δ| = pᵏ`, `k ≥ 1`, and `Δ`, `c₄` are coprime, the conductor is `p`. -/
theorem absNorm_algorithmicConductor_eq_of_natAbs_Δ_eq_pow (hc : IsCoprime W₀.Δ W₀.c₄)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hΔ : W₀.Δ.natAbs = p ^ k) :
    Ideal.absNorm (algorithmicConductor ℤ (W₀.baseChange ℚ)) = p := by
  rw [absNorm_algorithmicConductor_of_isCoprime hc, hΔ, radical_prime_pow hp hk]

/-- **The Szpiro ratio of a curve with `|Δ| = pᵏ` and `(Δ, c₄) = 1` is `k`.** -/
theorem algorithmicSzpiroRatio_eq_of_natAbs_Δ_eq_pow (hc : IsCoprime W₀.Δ W₀.c₄)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hΔ : W₀.Δ.natAbs = p ^ k)
    (hN : 1 < Ideal.absNorm (algorithmicConductor ℤ (W₀.baseChange ℚ))) :
    (W₀.baseChange ℚ).algorithmicSzpiroRatio hN = k := by
  rw [algorithmicSzpiroRatio_eq_log_div_log_radical
    (isGlobalMinimal_baseChange_of_isCoprime W₀ hc) (isSemistable_baseChange_of_isCoprime W₀ hc),
    hΔ, radical_prime_pow hp hk, Nat.cast_pow, Real.log_pow]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have := Real.log_pos hp1
  field_simp

theorem one_lt_absNorm_of_eq {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ} (hp : p.Prime)
    (h : Ideal.absNorm (algorithmicConductor ℤ E) = p) :
    1 < Ideal.absNorm (algorithmicConductor ℤ E) :=
  h ▸ hp.one_lt

end General

/-! ### 11a1 -/

section Eleven

open TauTrack.S48

theorem isCoprime_curve11a2 : IsCoprime curve11a2.Δ curve11a2.c₄ := by
  rw [Δ_curve11a2, c₄_curve11a2, Int.isCoprime_iff_gcd_eq_one]
  norm_num

theorem natAbs_Δ_curve11a2 : curve11a2.Δ.natAbs = 11 ^ 5 := by
  rw [Δ_curve11a2]
  norm_num

/-- **The conductor of 11a1 is 11.** -/
theorem absNorm_algorithmicConductor_E11Q :
    Ideal.absNorm (algorithmicConductor ℤ E11Q) = 11 :=
  absNorm_algorithmicConductor_eq_of_natAbs_Δ_eq_pow isCoprime_curve11a2 (by norm_num)
    (by norm_num) natAbs_Δ_curve11a2

/-- `|Δ_min(11a1)| = 11⁵`. -/
theorem absNorm_minimalDiscriminantIdeal_E11Q :
    Ideal.absNorm (minimalDiscriminantIdeal ℤ E11Q) = 11 ^ 5 := by
  rw [absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal
    (isGlobalMinimal_baseChange_of_isCoprime _ isCoprime_curve11a2), natAbs_Δ_curve11a2]

theorem one_lt_absNorm_algorithmicConductor_E11Q :
    1 < Ideal.absNorm (algorithmicConductor ℤ E11Q) :=
  one_lt_absNorm_of_eq (by norm_num) absNorm_algorithmicConductor_E11Q

/-- **The Szpiro ratio of 11a1 is 5**: `|Δ_min| = 11⁵`, `N = 11`. -/
theorem algorithmicSzpiroRatio_E11Q :
    E11Q.algorithmicSzpiroRatio one_lt_absNorm_algorithmicConductor_E11Q = 5 := by
  have := algorithmicSzpiroRatio_eq_of_natAbs_Δ_eq_pow isCoprime_curve11a2 (p := 11) (k := 5)
    (by norm_num) (by norm_num) natAbs_Δ_curve11a2 one_lt_absNorm_algorithmicConductor_E11Q
  exact_mod_cast this

end Eleven

/-! ### 37a1 -/

section ThirtySeven

/-- 37a1 over `ℚ`, `y² + y = x³ − x`. -/
noncomputable abbrev E37Q : WeierstrassCurve ℚ := curve37a1.baseChange ℚ

theorem isCoprime_curve37a1 : IsCoprime curve37a1.Δ curve37a1.c₄ := by
  rw [Δ_curve37a1, c₄_curve37a1, Int.isCoprime_iff_gcd_eq_one]
  norm_num

theorem natAbs_Δ_curve37a1 : curve37a1.Δ.natAbs = 37 ^ 1 := by
  rw [Δ_curve37a1]
  norm_num

/-- **The conductor of 37a1 is 37.** -/
theorem absNorm_algorithmicConductor_E37Q :
    Ideal.absNorm (algorithmicConductor ℤ E37Q) = 37 :=
  absNorm_algorithmicConductor_eq_of_natAbs_Δ_eq_pow isCoprime_curve37a1 (by norm_num)
    (by norm_num) natAbs_Δ_curve37a1

theorem one_lt_absNorm_algorithmicConductor_E37Q :
    1 < Ideal.absNorm (algorithmicConductor ℤ E37Q) :=
  one_lt_absNorm_of_eq (by norm_num) absNorm_algorithmicConductor_E37Q

/-- **The Szpiro ratio of 37a1 is 1.** -/
theorem algorithmicSzpiroRatio_E37Q :
    E37Q.algorithmicSzpiroRatio one_lt_absNorm_algorithmicConductor_E37Q = 1 := by
  have := algorithmicSzpiroRatio_eq_of_natAbs_Δ_eq_pow isCoprime_curve37a1 (p := 37) (k := 1)
    (by norm_num) (by norm_num) natAbs_Δ_curve37a1 one_lt_absNorm_algorithmicConductor_E37Q
  exact_mod_cast this

end ThirtySeven

/-! ### 389a1 -/

section ThreeEightyNine

open TauTrack.S51

/-- 389a1 over `ℚ`, `y² + y = x³ + x² − 2x`. -/
noncomputable abbrev E389Q : WeierstrassCurve ℚ := curve389a1.baseChange ℚ

theorem Δ_curve389a1 : curve389a1.Δ = 389 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem c₄_curve389a1 : curve389a1.c₄ = 112 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem isCoprime_curve389a1 : IsCoprime curve389a1.Δ curve389a1.c₄ := by
  rw [Δ_curve389a1, c₄_curve389a1, Int.isCoprime_iff_gcd_eq_one]
  norm_num

theorem natAbs_Δ_curve389a1 : curve389a1.Δ.natAbs = 389 ^ 1 := by
  rw [Δ_curve389a1]
  norm_num

/-- **The conductor of 389a1 is 389.** -/
theorem absNorm_algorithmicConductor_E389Q :
    Ideal.absNorm (algorithmicConductor ℤ E389Q) = 389 :=
  absNorm_algorithmicConductor_eq_of_natAbs_Δ_eq_pow isCoprime_curve389a1 (by norm_num)
    (by norm_num) natAbs_Δ_curve389a1

theorem one_lt_absNorm_algorithmicConductor_E389Q :
    1 < Ideal.absNorm (algorithmicConductor ℤ E389Q) :=
  one_lt_absNorm_of_eq (by norm_num) absNorm_algorithmicConductor_E389Q

/-- **The Szpiro ratio of 389a1 is 1.** -/
theorem algorithmicSzpiroRatio_E389Q :
    E389Q.algorithmicSzpiroRatio one_lt_absNorm_algorithmicConductor_E389Q = 1 := by
  have := algorithmicSzpiroRatio_eq_of_natAbs_Δ_eq_pow isCoprime_curve389a1 (p := 389) (k := 1)
    (by norm_num) (by norm_num) natAbs_Δ_curve389a1 one_lt_absNorm_algorithmicConductor_E389Q
  exact_mod_cast this

end ThreeEightyNine

/-! ### 5077a1 -/

section FiftySeventySeven

open TauTrack.S51

/-- 5077a1 over `ℚ`, `y² + y = x³ − 7x + 6`. -/
noncomputable abbrev E5077Q : WeierstrassCurve ℚ := curve5077a1.baseChange ℚ

theorem Δ_curve5077a1' : curve5077a1.Δ = 5077 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem c₄_curve5077a1 : curve5077a1.c₄ = 336 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem isCoprime_curve5077a1 : IsCoprime curve5077a1.Δ curve5077a1.c₄ := by
  rw [Δ_curve5077a1', c₄_curve5077a1, Int.isCoprime_iff_gcd_eq_one]
  norm_num

theorem natAbs_Δ_curve5077a1 : curve5077a1.Δ.natAbs = 5077 ^ 1 := by
  rw [Δ_curve5077a1']
  norm_num

/-- **The conductor of 5077a1 is 5077.** -/
theorem absNorm_algorithmicConductor_E5077Q :
    Ideal.absNorm (algorithmicConductor ℤ E5077Q) = 5077 :=
  absNorm_algorithmicConductor_eq_of_natAbs_Δ_eq_pow isCoprime_curve5077a1 (by norm_num)
    (by norm_num) natAbs_Δ_curve5077a1

theorem one_lt_absNorm_algorithmicConductor_E5077Q :
    1 < Ideal.absNorm (algorithmicConductor ℤ E5077Q) :=
  one_lt_absNorm_of_eq (by norm_num) absNorm_algorithmicConductor_E5077Q

/-- **The Szpiro ratio of 5077a1 is 1.** -/
theorem algorithmicSzpiroRatio_E5077Q :
    E5077Q.algorithmicSzpiroRatio one_lt_absNorm_algorithmicConductor_E5077Q = 1 := by
  have := algorithmicSzpiroRatio_eq_of_natAbs_Δ_eq_pow isCoprime_curve5077a1 (p := 5077) (k := 1)
    (by norm_num) (by norm_num) natAbs_Δ_curve5077a1 one_lt_absNorm_algorithmicConductor_E5077Q
  exact_mod_cast this

end FiftySeventySeven

/-! ### 27a3: additive reduction at `3` -/

section TwentySeven

open TauTrack.S56 IsDiscreteValuationRing

/-- The height-one prime `(p)` of `ℤ`. -/
theorem exists_asIdeal_eq_span {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p : ℤ)} :=
  ⟨.ofPrime (Ideal.prime_span_singleton_iff.2 (Nat.prime_iff_prime_int.1 hp)),
    HeightOneSpectrum.ofPrime_asIdeal _⟩

/-- **Tate's algorithm on 27a3 at `3`**: TauCeti's certificate stops at Kodaira type `II`
(component count `m = 1`), and `v₃(Δ_min) = 3`, so the algorithmic Ogg exponent is
`f₃ = 3 − 1 + 1 = 3`. -/
theorem algorithmicOggExponent_E27Q {v : HeightOneSpectrum ℤ} (hv : (3 : ℤ) ∈ v.asIdeal) :
    E27Q.algorithmicOggExponent (Localization.AtPrime v.asIdeal) = 3 := by
  set R := Localization.AtPrime v.asIdeal
  have hϖ : Irreducible (3 : R) := by
    exact_mod_cast irreducible_natCast_localizationAtPrime v (p := 3) (by norm_num) hv
  obtain ⟨hmin, C, hC⟩ := isMinimal_and_exists_isTateTerminal_curve27a4_3 ℚ hϖ
  have hφ : (algebraMap R ℚ).comp (Int.castRingHom R) = algebraMap ℤ ℚ := RingHom.ext_int _ _
  have hsym : E27Q.reductionSymbol R = .II :=
    reductionSymbol_eq_of_isTateTerminal _ (smul_baseChange_eq_baseChange_smul_map hφ C curve27a4)
      hϖ hC
  have hval : E27Q.localMinimalDiscriminantValuation R = 3 := by
    have hbc : (1 : VariableChange ℚ) • E27Q =
        (curve27a4.map (Int.castRingHom R)).baseChange ℚ := by
      rw [one_smul, WeierstrassCurve.baseChange, map_map, hφ]
      rfl
    have key := E27Q.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange R
      (W' := curve27a4.map (Int.castRingHom R)) 1 hbc
    have h27 : (curve27a4.map (Int.castRingHom R)).Δ = -(3 : R) ^ 3 := by
      rw [map_Δ, Δ_curve27a4, eq_intCast]
      push_cast
      ring
    rw [h27, (addVal R).map_neg, hϖ.addVal_pow] at key
    exact_mod_cast key
  have := natCast_algorithmicOggExponent (R := R) E27Q
  rw [hsym, hval, ReductionSymbol.algorithmicOggExponent_II] at this
  exact_mod_cast this

/-- `|Δ_min(27a3)| = 27`. -/
theorem absNorm_minimalDiscriminantIdeal_E27Q :
    Ideal.absNorm (minimalDiscriminantIdeal ℤ E27Q) = 27 := by
  rw [absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal isGlobalMinimal_E27Q, Δ_curve27a3]
  rfl

/-- **The conductor of 27a3 is 27**: `3³ ∣ N` because `f₃ = 3`, and `N ∣ Δ_min = −27`. -/
theorem absNorm_algorithmicConductor_E27Q :
    Ideal.absNorm (algorithmicConductor ℤ E27Q) = 27 := by
  obtain ⟨v, hv⟩ := exists_asIdeal_eq_span (p := 3) (by norm_num)
  have h3 : (3 : ℤ) ∈ v.asIdeal := by
    rw [hv]
    exact Ideal.mem_span_singleton_self _
  have hpow : 3 ^ 3 ∣ Ideal.absNorm (algorithmicConductor ℤ E27Q) :=
    (pow_dvd_absNorm_algorithmicConductor_iff hv 3).2 (algorithmicOggExponent_E27Q h3).ge
  have hdvd : Ideal.absNorm (algorithmicConductor ℤ E27Q) ∣ 27 := by
    rw [← absNorm_minimalDiscriminantIdeal_E27Q]
    exact Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.le_of_dvd (algorithmicConductor_dvd_minimalDiscriminantIdeal E27Q))
  exact Nat.dvd_antisymm hdvd hpow

theorem one_lt_absNorm_algorithmicConductor_E27Q :
    1 < Ideal.absNorm (algorithmicConductor ℤ E27Q) := by
  rw [absNorm_algorithmicConductor_E27Q]
  norm_num

/-- **The Szpiro ratio of 27a3 is 1**: additive reduction at `3` with `N = |Δ_min| = 27`. -/
theorem algorithmicSzpiroRatio_E27Q :
    E27Q.algorithmicSzpiroRatio one_lt_absNorm_algorithmicConductor_E27Q = 1 := by
  rw [algorithmicSzpiroRatio_def, absNorm_minimalDiscriminantIdeal_E27Q,
    absNorm_algorithmicConductor_E27Q]
  exact div_self (Real.log_pos (by norm_num)).ne'

end TwentySeven

/-! ### Szpiro's inequality on the five curves -/

/-- **The five corpus curves satisfy `|Δ_min| ≤ N⁵`**, inside Szpiro's bound `N^{6 + ε}` with
constant `1`. Equality holds for 11a1, the curve of largest ratio. -/
theorem absNorm_minimalDiscriminantIdeal_le_pow_five :
    Ideal.absNorm (minimalDiscriminantIdeal ℤ S48.E11Q) ≤
        Ideal.absNorm (algorithmicConductor ℤ S48.E11Q) ^ 5 ∧
      Ideal.absNorm (minimalDiscriminantIdeal ℤ S56.E27Q) ≤
        Ideal.absNorm (algorithmicConductor ℤ S56.E27Q) ^ 5 ∧
      Ideal.absNorm (minimalDiscriminantIdeal ℤ E37Q) ≤
        Ideal.absNorm (algorithmicConductor ℤ E37Q) ^ 5 ∧
      Ideal.absNorm (minimalDiscriminantIdeal ℤ E389Q) ≤
        Ideal.absNorm (algorithmicConductor ℤ E389Q) ^ 5 ∧
      Ideal.absNorm (minimalDiscriminantIdeal ℤ E5077Q) ≤
        Ideal.absNorm (algorithmicConductor ℤ E5077Q) ^ 5 := by
  rw [absNorm_minimalDiscriminantIdeal_E11Q, absNorm_algorithmicConductor_E11Q,
    absNorm_minimalDiscriminantIdeal_E27Q, absNorm_algorithmicConductor_E27Q,
    absNorm_algorithmicConductor_E37Q, absNorm_algorithmicConductor_E389Q,
    absNorm_algorithmicConductor_E5077Q,
    absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal
      (isGlobalMinimal_baseChange_of_isCoprime _ isCoprime_curve37a1),
    absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal
      (isGlobalMinimal_baseChange_of_isCoprime _ isCoprime_curve389a1),
    absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal
      (isGlobalMinimal_baseChange_of_isCoprime _ isCoprime_curve5077a1),
    natAbs_Δ_curve37a1, natAbs_Δ_curve389a1, natAbs_Δ_curve5077a1]
  norm_num

end TauTrack.Szpiro
