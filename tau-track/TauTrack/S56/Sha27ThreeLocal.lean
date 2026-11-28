import TauTrack.S56.Period27
import TauTrack.S56.Sha27ThreeTamagawa
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Tamagawa

/-!
# The local Kummer ratio of `φ : 27a3 → 27a1` at 3

S56, Ш[3] batch (`docs/RALPH-SHA3.md`, stage C2). For the 3-isogeny `φ = phi27 : E → E'`
(`E : y² + y = x³`, `E' : y² + y = x³ - 7`, `Sha27ThreeVelu.lean`) both equations are globally
minimal, `φ^*ω' = ω`, and the Tamagawa numbers at 3 are `c₃(E) = 1` (`BSD27Local.lean`) and
`c₃(E') = 3` (`Sha27ThreeTamagawa.lean`). TauCeti's Kummer-ratio formula on minimal equations
(`TauCeti.Isogeny.finiteKummerRatio_eq_of_isGlobalMinimal`, Cassels' Lemma 3.3) then gives the local
Kummer ratio

`[E'(ℚ₃) : φ E(ℚ₃)] / #E(ℚ₃)[φ] = |1|₃⁻¹ · c₃(E') / c₃(E) = 3`.

## Main results

* `isGlobalMinimal_E27Q'`: `y² + y = x³ - 7` is globally minimal (`Δ = -3⁹`).
* `finiteKummerRatio_phi27_primeThree`: the local Kummer ratio of `φ` at 3 is 3.
-/

open WeierstrassCurve IsDedekindDomain TauCeti

namespace TauTrack.S56.Sha27Three

open TauTrack.S52 TauTrack.S56

theorem Δ_curve27a1 : curve27a1.Δ = -19683 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- `y² + y = x³ - 7` is a global minimal equation: its discriminant is `-3⁹`. -/
theorem isGlobalMinimal_E27Q' : IsGlobalMinimal ℤ E27Q' := by
  refine IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  by_cases h3 : (3 : ℤ) ∈ v.asIdeal
  · have hv : v.asIdeal = Ideal.span {3} :=
      (((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three).isMaximal (by simp)).eq_of_le
        v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h3) |>.symm
    refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
    rw [hv, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      Δ_curve27a1]
    norm_num
  · refine isMinimal_baseChange_of_Δ_notMem_or_c₄_notMem _ (Or.inl ?_)
    rw [Δ_curve27a1]
    intro h
    have h9 : (3 : ℤ) ^ 9 ∈ v.asIdeal := by
      have := neg_mem h
      norm_num at this ⊢
      exact this
    exact h3 (v.isPrime.mem_of_pow_mem 9 h9)

/-- **The local Kummer ratio of `φ` at 3 is 3**: `[E'(ℚ₃) : φ E(ℚ₃)] / #E(ℚ₃)[φ] = 3`. -/
theorem finiteKummerRatio_phi27_primeThree : phi27.finiteKummerRatio primeThree = 3 := by
  have hc : phi27.pullbackDifferential (Affine.invariantDifferential E27Q'.toAffine) =
      (1 : ℚ) • Affine.invariantDifferential E27Q.toAffine := by
    rw [one_smul]; exact pullbackDifferential_phi27
  rw [Isogeny.finiteKummerRatio_eq_of_isGlobalMinimal phi27 hc isGlobalMinimal_E27Q
    isGlobalMinimal_E27Q' primeThree, tamagawaNumberAt_curve27a1_primeThree,
    tamagawaNumberAt_curve27_primeThree]
  simp
