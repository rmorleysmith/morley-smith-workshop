import TauTrack.S75.LevelTwoExplicit
import TauTrack.S75.ArchCompareDirichlet
import TauTrack.S75.TwistFricke

/-!
# S75 R2 stage 3: the Shimura ray as a quotient of explicit formulas

S76 proved that the ray of the weight-`11/2` coefficients `b(n)` of `P₄` (the cube) is a
quotient of Dirichlet series: for `t` free of odd squares and `Re s > 11`,
`Σ_m b(tm²)m^{−s} = b(t) L(f₂, s) / L(s − 4, χ_t)`, with `χ_t = (−t/·)` on odd `m`
(`ShimuraRayJoint.LSeries_ray_P4Z_eq`). This file reads that quotient through Weil's explicit
formula.

* **The primitive denominator** (`LSeries_rayChi_eq`, `LSeries_ray_eq_quotient`). For squarefree
  `t ≡ 3 (mod 4)`, `−t` is a fundamental discriminant and `χ_t` is the primitive `χ_{−t}` with its
  Euler factor at `2` removed: `L(s, χ_t) = (1 − χ_{−t}(2)2^{−s}) L(s, χ_{−t})`. So
  `Σ_m b(tm²)m^{−s} = b(t) L(f₂, s) / ((1 − χ_{−t}(2)2^{4−s}) L(s − 4, χ_{−t}))`, with Mathlib's
  `L(f₂, s)`.
* **The quotient's explicit formula** (`rayQuotientExplicitFormula`, `rayExplicitFormula_chi`). In
  the variable of `F(s) = Λ₂(s + 9/2)` the denominator is `L(s + 1/2, χ)`, whose completion is
  `ξ_χ(s + 1/2)`. Its zeros, the zeros `ρ'` of `ξ_χ` moved to `ρ' − 1/2`, are the poles of the
  quotient. Subtracting S75's Dirichlet explicit formula, applied to the Tate twist `u(x)e^{−x/2}`,
  from the explicit formula of `L(f₂, s)` (`levelTwoExplicitFormula`) gives
  `Σ_ρ û(ρ) − Σ_{ρ'} û(ρ' − 1/2)
    = A_{f₂}(u) − A_χ(u e^{−x/2}) − Σ_m m^{−1/2}(c(m)u(log m) + c'(m)u(−log m))`,
  where `c(m) = Λ_{f₂}(m)m^{−9/2} − χΛ(m)m^{−1/2}` and
  `c'(m) = Λ_{f₂}(m)m^{−9/2} − conj(χΛ(m))m^{1/2}`.
  The two sides of the prime sum are no longer conjugate. This is the trace of the two
  critical lines: `Re s = 1/2` for `L(f₂, s + 9/2)` and `Re s = 0` for `L(s + 1/2, χ)`. Under GRH
  for `χ` (a hypothesis, not used here) the poles of the ray lie on `Re s = 0`, half a unit left of
  its zeros.
* The Euler factor at `2` adds the log-periodic poles `2^{4−w} = χ_{−t}(2)` on `Re w = 4`, that is
  `Re s = −1/2`; for `t ≡ 3 (mod 8)` they sit at `w = 4 + πi(2k + 1)/log 2`. S73 §11 found the
  same mechanism for the rays of `r₃` (STRUCTURES 1.114).

Classical: Weil (1952) for the explicit formula; Shimura (1973) for the ray identity. No novelty is
claimed.
-/

open Complex
open scoped ComplexConjugate

namespace TauTrack.S75.ShimuraRayExplicit

open TauTrack.S75 TauTrack.S75.LevelTwoExplicit TauTrack.S75.LevelTwoVM TauCeti TauCeti.LFunctions
open TauTrack.S73.LevelTwo

/-! ## The Tate twist by `e^{−x/2}` -/

/-- **The prime side of `u(x)e^{−x/2}`**: `a(m)` gains `m^{−1/2}` and `b(m)` gains `m^{1/2}`. -/
theorem primeSide_mul_exp_neg_half (a b : ℕ → ℂ) (u : ℝ → ℂ) :
    primeSide a b (fun x ↦ u x * cexp (-(1 / 2 : ℂ) * x)) =
      primeSide (fun m ↦ a m * (m : ℂ) ^ (-(1 / 2 : ℂ))) (fun m ↦ b m * (m : ℂ) ^ (1 / 2 : ℂ))
        u := by
  unfold primeSide
  refine tsum_congr fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hlog : ((Real.log m : ℝ) : ℂ) = Complex.log m := by
      rw [Complex.ofReal_log (Nat.cast_nonneg m), Complex.ofReal_natCast]
    have he : cexp (-(1 / 2 : ℂ) * (Real.log m : ℝ)) = (m : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [hlog, cpow_def_of_ne_zero hm0, mul_comm]
    have he' : cexp (-(1 / 2 : ℂ) * ((-Real.log m : ℝ) : ℂ)) = (m : ℂ) ^ (1 / 2 : ℂ) := by
      rw [ofReal_neg, hlog, cpow_def_of_ne_zero hm0]
      congr 1
      ring
    simp only
    rw [he, he']
    ring

theorem primeSide_add' (a b a' b' : ℕ → ℂ) {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    primeSide a b u + primeSide a' b' u =
      primeSide (fun m ↦ a m + a' m) (fun m ↦ b m + b' m) u := by
  unfold primeSide
  rw [← (summable_primeSide a b hus).tsum_add (summable_primeSide a' b' hus)]
  refine tsum_congr fun m ↦ ?_
  ring

theorem primeSide_neg (a b : ℕ → ℂ) (u : ℝ → ℂ) :
    primeSide (fun m ↦ -a m) (fun m ↦ -b m) u = -primeSide a b u := by
  unfold primeSide
  rw [← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  ring

/-! ## The quotient `L(f₂, s + 9/2) / L(s + 1/2, χ)` -/

section Quotient

variable (χ : PrimitiveDirichletCharacter)

/-- The completed `ξ_χ` (Tau Ceti's entire completion of the Dirichlet card). -/
noncomputable abbrev xiChi : ℂ → ℂ := (dirichletData χ.character χ.isPrimitive).entireCompletion

/-- `χΛ(m)`. -/
noncomputable abbrev chiVM (m : ℕ) : ℂ := χ.character m * (ArithmeticFunction.vonMangoldt m : ℂ)

/-- **The pole side of the quotient**: the zeros `ρ` of `ξ_χ`, moved to `ρ − 1/2`, which are the
zeros of `L(s + 1/2, χ)` and so the poles of `L(f₂, s + 9/2) / L(s + 1/2, χ)`. -/
noncomputable def poleSide (u : ℝ → ℂ) : ℂ :=
  ∑' ρ : {ρ : ℂ // xiChi χ ρ = 0}, (analyticOrderNatAt (xiChi χ) ρ.1 : ℂ) *
    bilatFourier u (ρ.1 - 1 / 2)

/-- The quotient's prime coefficients: `Λ_{f₂}(m)m^{−9/2} − χΛ(m)m^{−1/2}`. -/
noncomputable def rayA (m : ℕ) : ℂ := a2 m - chiVM χ m * (m : ℂ) ^ (-(1 / 2 : ℂ))

/-- The reflected coefficients: `Λ_{f₂}(m)m^{−9/2} − conj(χΛ(m))m^{1/2}`. -/
noncomputable def rayB (m : ℕ) : ℂ := a2 m - conj (chiVM χ m) * (m : ℂ) ^ (1 / 2 : ℂ)

/-- **The explicit formula of the quotient `L(f₂, s + 9/2) / L(s + 1/2, χ)`**, for a primitive
`χ ≠ 1`: zeros minus poles equal the difference of the archimedean terms minus the quotient's
prime side,
`Σ_ρ û(ρ) − Σ_{ρ'} û(ρ' − 1/2) = A_{f₂}(u) − A_χ(u e^{−x/2})
  − Σ_m m^{−1/2}(c(m) u(log m) + c'(m) u(−log m))`,
with `c(m) = Λ_{f₂}(m)m^{−9/2} − χΛ(m)m^{−1/2}` and
`c'(m) = Λ_{f₂}(m)m^{−9/2} − conj(χΛ(m))m^{1/2}`.
The asymmetry `m^{∓1/2}` is the shift of the critical line: `L(s + 1/2, χ)` is centred at
`s = 0`, `L(f₂, s + 9/2)` at `s = 1/2`. -/
theorem rayQuotientExplicitFormula (hχ : χ ≠ 1) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    zeroSide F2 u - poleSide χ u =
      cuspArchSide (9 / 2) 2 u -
        dirichletArchSide χ.character (fun x ↦ u x * cexp (-(1 / 2 : ℂ) * x)) -
        primeSide (rayA χ) (rayB χ) u := by
  have h1 := levelTwoExplicitFormula u hu hus
  have h2 := dirichletExplicitFormula χ hχ _ (contDiff_mul_exp hu (-(1 / 2)))
    (hasCompactSupport_mul_exp hus (-(1 / 2)))
  rw [primeSide_mul_exp_neg_half] at h2
  have hpole : zeroSide (xiChi χ) (fun x ↦ u x * cexp (-(1 / 2 : ℂ) * x)) = poleSide χ u := by
    unfold zeroSide poleSide
    refine tsum_congr fun ρ ↦ ?_
    rw [bilatFourier_mul_exp, sub_eq_add_neg]
  have hprime := primeSide_add' a2 a2 (fun m ↦ -(chiVM χ m * (m : ℂ) ^ (-(1 / 2 : ℂ))))
    (fun m ↦ -(conj (chiVM χ m) * (m : ℂ) ^ (1 / 2 : ℂ))) hus
  rw [primeSide_neg] at hprime
  have hA : (fun m ↦ a2 m + -(chiVM χ m * (m : ℂ) ^ (-(1 / 2 : ℂ)))) = rayA χ := by
    funext m
    rw [rayA, sub_eq_add_neg]
  have hB : (fun m ↦ a2 m + -(conj (chiVM χ m) * (m : ℂ) ^ (1 / 2 : ℂ))) = rayB χ := by
    funext m
    rw [rayB, sub_eq_add_neg]
  rw [hA, hB] at hprime
  rw [← hpole]
  linear_combination h1 - h2 - hprime

end Quotient

/-! ## The ray of `P₄` and the character `χ_{−t}` -/

section Ray

open TauTrack.S75.TwistFricke TauCeti.Multiquadratic TauTrack.Braiding
open TauTrack.Braiding.ShimuraLift TauTrack.Braiding.ShimuraRay

/-- `χ_{−t}` as a bundled primitive character (`−t` a fundamental discriminant). -/
noncomputable def chiPrim {t : ℕ} (hD : Int.IsFundamentalDiscr (-(t : ℤ))) :
    PrimitiveDirichletCharacter :=
  ⟨⟨(-(t : ℤ)).natAbs, Int.natAbs_pos.mpr hD.ne_zero⟩, chiD hD,
    isPrimitive_fundamentalDiscriminantCharCast hD⟩

theorem chiPrim_ne_one {t : ℕ} (hD : Int.IsFundamentalDiscr (-(t : ℤ))) : chiPrim hD ≠ 1 := by
  intro h
  have h1 : chiD hD = 1 := (PrimitiveDirichletCharacter.character_eq_one_iff _).mpr h
  rw [chiD, fundamentalDiscriminantCharCast_eq_one_iff] at h1
  omega

/-- **S76's ray character is `χ_{−t}` without its Euler factor at `2`**:
`L(s, χ_t) = (1 − χ_{−t}(2)2^{−s}) L(s, χ_{−t})` for `Re s > 1`. -/
theorem LSeries_rayChi_eq {t : ℕ} (hD : Int.IsFundamentalDiscr (-(t : ℤ))) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun m ↦ ((rayChi t m : ℤ) : ℂ)) s =
      (1 - chiD hD 2 * 2 ^ (-s)) * LSeries (fun m ↦ chiD hD m) s := by
  have := hD.neZero_natAbs
  set g : ℕ → ℂ := fun m ↦ chiD hD m with hg
  set f : ℕ → ℂ := fun m ↦ ((rayChi t m : ℤ) : ℂ) with hf
  have hsum : LSeriesSummable g s := (chiD hD).LSeriesSummable_of_one_lt_re hs
  have hfg : ∀ m, f m = if Odd m then g m else 0 := by
    intro m
    split_ifs with hm
    · exact (chiD_natCast_eq_rayChi hD hm).symm
    · simp [hf, rayChi_apply, hm]
  have hfsum : LSeriesSummable f s := by
    refine Summable.of_norm_bounded hsum.norm fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hfg]
    split_ifs
    · exact le_rfl
    · rw [zero_div, norm_zero]
      positivity
  have he : ∀ k, LSeries.term g s (2 * k) = chiD hD 2 * 2 ^ (-s) * LSeries.term g s k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hk' : 2 * k ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero hk', LSeries.term_of_ne_zero hk]
    have h2 : (2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    have hks : (k : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hk))
    simp only [hg]
    rw [Nat.cast_mul, map_mul, show ((2 * k : ℕ) : ℂ) = (2 : ℕ) * (k : ℕ) by push_cast; ring,
      natCast_mul_cpow, cpow_neg]
    push_cast
    field_simp
  have hfe : ∀ k, LSeries.term f s (2 * k) = 0 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hev : ¬ Odd (2 * k) := by simp [Nat.not_odd_iff_even]
    rw [LSeries.term_of_ne_zero (by omega), hfg]
    simp [hev]
  have hfo : ∀ k, LSeries.term f s (2 * k + 1) = LSeries.term g s (2 * k + 1) := by
    intro k
    rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (by omega), hfg]
    simp [odd_two_mul_add_one k]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by simpa using h
  have hinj' : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by simpa using h
  have hG := tsum_even_add_odd (hsum.comp_injective hinj) (hsum.comp_injective hinj')
  have hF := tsum_even_add_odd (hfsum.comp_injective hinj) (hfsum.comp_injective hinj')
  simp only [he, tsum_mul_left] at hG
  simp only [hfe, hfo, tsum_zero, zero_add] at hF
  unfold LSeries
  linear_combination hG - hF

theorem aLift_eq_heckeEuler :
    S73.LevelTwo.aLift = heckeEuler (lamW 16 S73.RotationAverage.lam) (cW 4) := rfl

/-- **The ray of `P₄` as a quotient with a primitive denominator.** For squarefree `t ≡ 3 (mod 4)`
and `Re s > 11`,
`Σ_m b(tm²)m^{−s} = b(t) L(f₂, s) / ((1 − χ_{−t}(2)2^{4−s}) L(s − 4, χ_{−t}))`,
from S76's `LSeries_ray_P4Z_eq` and `LSeries_rayChi_eq`. -/
theorem LSeries_ray_eq_quotient {t : ℕ} (ht : t % 4 = 3) (hsq : Squarefree t) {s : ℂ}
    (hs : 11 < s.re) :
    LSeries (fun m ↦ ((ray (cubeSum P4Z) t m : ℤ) : ℂ)) s =
      cubeSum P4Z t * ModularForm.L hk10 f2₁ s /
        ((1 - chiD (isFundamentalDiscr_neg ht hsq) 2 * 2 ^ (4 - s)) *
          LSeries (fun m ↦ chiD (isFundamentalDiscr_neg ht hsq) m) (s - 4)) := by
  have hodd : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t := fun p hp _ h ↦
    hp.ne_one (Nat.isUnit_iff.mp (hsq p (by rw [← sq]; exact h)))
  have hL : (fun n ↦ ((heckeEuler (lamW 16 S73.RotationAverage.lam) (cW 4) n : ℤ) : ℂ)) = aC := by
    funext n
    show _ = ((aR n : ℝ) : ℂ)
    rw [aR_apply, ← aLift_eq_heckeEuler]
    push_cast
    rfl
  rw [ShimuraRayJoint.LSeries_ray_P4Z_eq hodd hs,
    LSeries_rayChi_eq (isFundamentalDiscr_neg ht hsq) (by simp only [sub_re]; norm_num; linarith),
    L_f2_eq_LSeries (by linarith), neg_sub, hL]

/-- **The explicit formula of the ray quotient at `χ_{−t}`**: `rayQuotientExplicitFormula` for the
primitive character of the fundamental discriminant `−t`. -/
theorem rayExplicitFormula_chi {t : ℕ} (hD : Int.IsFundamentalDiscr (-(t : ℤ))) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide F2 u - poleSide (chiPrim hD) u =
      cuspArchSide (9 / 2) 2 u -
        dirichletArchSide (chiPrim hD).character (fun x ↦ u x * cexp (-(1 / 2 : ℂ) * x)) -
        primeSide (rayA (chiPrim hD)) (rayB (chiPrim hD)) u :=
  rayQuotientExplicitFormula (chiPrim hD) (chiPrim_ne_one hD) hu hus

end Ray

end TauTrack.S75.ShimuraRayExplicit
