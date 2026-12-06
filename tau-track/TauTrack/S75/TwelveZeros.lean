module

public import TauTrack.S75.KurodaPrimeSide
public import TauTrack.S75.ArchCompareDirichlet
public import TauTrack.S75.ArchRay
public import TauTrack.Zeros.CatalanDerivative
public import TauTrack.Zeros.OddDerivative
import Mathlib.Tactic

/-!
# The zeros of `ζ_{ℚ(ζ₁₂)}` are those of `ζ`, `L(χ₋₄)`, `L(χ₋₃)` and `L(χ₁₂)` (S75, link B2)

`ζ_{ℚ(ζ₁₂)} = ζ L(χ₋₄) L(χ₋₃) L(χ₁₂)` (`dedekindZeta_twelve`). In Weil's explicit formula each side
of the identity adds:
* the prime sides, by `normCoeff_vonMangoldt_twelve` (`S75/KurodaPrimeSide.lean`);
* the polar terms: `û(0) + û(1)` for `ζ_K` and for `ζ`, nothing for the three `L(χ)`;
* the archimedean terms. `Γ_ℂ(s)² = Γ_ℝ(s)²Γ_ℝ(s + 1)²` and `|d_K| = 144 = 1·4·3·12`, with
  `χ₋₄`, `χ₋₃` odd and `χ₁₂` even. In the kernels this is the digamma duplication formula
  (`gammaArchKernel_one_zero`, from Mathlib's `Complex.digamma_two_mul`), so one complex place is
  one even and one odd real place (`rayArchSide_complex`).

So the zero sides add (`zeroSide_twelve`): **as Weil distributions, the zeros of `ξ_{ℚ(ζ₁₂)}` are
the zeros of `ξ`, `ξ(χ₋₄)`, `ξ(χ₋₃)` and `ξ(χ₁₂)`, with multiplicity.** The proof uses the four
explicit formulas and nothing about the zeros themselves.

`chiTwelve_isPrimitive`, `chiTwelve_even`: `χ₁₂ = χ₋₄χ₋₃` is primitive of conductor `12` and even.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
  DirichletCharacter TauCeti.PrimitiveDirichletCharacter ArithmeticFunction
open scoped ComplexConjugate

/-! ### One complex place is one even and one odd real place -/

/-- **The duplication formula in the kernels**: `G_ℂ = G_ℝ(·) + G_ℝ(· + 1) + 2 log 2`, from
`ψ(2z) = ½(ψ(z) + ψ(z + ½)) + log 2`. -/
theorem gammaArchKernel_one_zero (r : ℝ) :
    gammaArchKernel 1 0 r =
      gammaArchKernel (1 / 2) 0 r + gammaArchKernel (1 / 2) (1 / 2) r + 2 * (Real.log 2 : ℂ) := by
  set z : ℂ := 1 / 4 + Complex.I * (r : ℂ) / 2 with hz
  have hpole : ∀ m : ℕ, 2 * z ≠ -(m : ℂ) := by
    intro m h
    have h' := congrArg Complex.re h
    simp only [hz, mul_add, add_re, mul_re, re_ofNat, im_ofNat, div_re, mul_im, I_re, I_im,
      ofReal_re, ofReal_im, neg_re, natCast_re] at h'
    norm_num at h'
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hd := Complex.digamma_two_mul hpole
  have e1 : ((1 : ℝ) : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + ((0 : ℝ) : ℂ) = 2 * z := by
    rw [hz]; push_cast; ring
  have e2 : ((1 / 2 : ℝ) : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + ((0 : ℝ) : ℂ) = z := by
    rw [hz]; push_cast; ring
  have e3 : ((1 / 2 : ℝ) : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + ((1 / 2 : ℝ) : ℂ) = z + 1 / 2 := by
    rw [hz]; push_cast; ring
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  unfold gammaArchKernel
  rw [e1, e2, e3, hd, hlog]
  simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal]
  push_cast
  ring

/-- **One complex place is one even and one odd real place**, kernel by kernel. -/
theorem rayArchKernel_complex (e o c₂ : ℕ) (A r : ℝ) :
    rayArchKernel e o (c₂ + 1) A r = rayArchKernel (e + 1) (o + 1) c₂ A r := by
  simp only [rayArchKernel]
  rw [gammaArchKernel_one_zero r, Real.log_mul two_ne_zero Real.pi_ne_zero]
  push_cast
  ring

theorem rayArchSide_complex (e o c₂ : ℕ) (A : ℝ) (u : ℝ → ℂ) :
    rayArchSide e o (c₂ + 1) A u = rayArchSide (e + 1) (o + 1) c₂ A u := by
  simp only [rayArchSide, rayArchKernel_complex]

/-- **Archimedean terms add.** -/
theorem rayArchSide_add (e o c₂ e' o' c₂' : ℕ) (A A' : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    rayArchSide e o c₂ A u + rayArchSide e' o' c₂' A' u =
      rayArchSide (e + e') (o + o') (c₂ + c₂') (A + A') u := by
  rw [rayArchSide_eq_split _ _ _ _ hu hus, rayArchSide_eq_split _ _ _ _ hu hus,
    rayArchSide_eq_split _ _ _ _ hu hus]
  push_cast
  ring

/-- `ζ`'s archimedean term is the case `e = 1`, `o = c₂ = 0`, `A = 0`. -/
theorem rayArchSide_zeta (u : ℝ → ℂ) : rayArchSide 1 0 0 0 u = zetaArchSide u := by
  have h : rayArchKernel 1 0 0 0 = zetaArchKernel := by
    funext r
    have e : ((1 / 2 : ℝ) : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + ((0 : ℝ) : ℂ) =
        1 / 4 + Complex.I * (r : ℂ) / 2 := by
      push_cast; ring
    simp only [rayArchKernel, zetaArchKernel, gammaArchKernel, e]
    push_cast
    ring
  rw [rayArchSide, zetaArchSide, h]
  rfl

/-! ### `χ₁₂` -/

theorem chiTwelve_five : chiTwelve (5 : ZMod 12) = -1 := by
  have h := chiTwelve_of_coprime (p := 5) (by norm_num)
  push_cast at h
  rw [h, show (5 : ZMod 4) = 1 by decide, show (5 : ZMod 3) = ((2 : ℕ) : ZMod 3) by decide]
  simp only [chiFour, chiThree, MulChar.ringHomComp_apply, map_one]
  rw [show quadraticChar (ZMod 3) ((2 : ℕ) : ZMod 3) = -1 by decide]
  simp

theorem chiTwelve_seven : chiTwelve (7 : ZMod 12) = -1 := by
  have h := chiTwelve_of_coprime (p := 7) (by norm_num)
  push_cast at h
  rw [h, show (7 : ZMod 4) = -1 by decide, show (7 : ZMod 3) = 1 by decide, map_one, mul_one]
  have h4 := chiFour_odd
  rw [DirichletCharacter.Odd] at h4
  exact h4

/-- **`χ₁₂` is even.** -/
theorem chiTwelve_even : chiTwelve.Even := by
  rw [DirichletCharacter.Even]
  have h := chiTwelve_of_coprime (p := 11) (by norm_num)
  push_cast at h
  rw [show (-1 : ZMod 12) = 11 by decide, h, show (11 : ZMod 4) = -1 by decide,
    show (11 : ZMod 3) = -1 by decide]
  have h4 := chiFour_odd
  have h3 := chiThree_odd
  rw [DirichletCharacter.Odd] at h4 h3
  rw [h4, h3]
  norm_num

/-- **`χ₁₂` is primitive**: it does not factor through `4` (`χ₁₂(5) = −1`, `5 ≡ 1 (mod 4)`) nor
through `6` (`χ₁₂(7) = −1`, `7 ≡ 1 (mod 6)`). -/
theorem chiTwelve_isPrimitive : chiTwelve.IsPrimitive := by
  rw [isPrimitive_def]
  have hdvd := conductor_dvd_level chiTwelve
  by_contra hcon
  have hcases : conductor chiTwelve ∣ 4 ∨ conductor chiTwelve ∣ 6 := by
    have hle : conductor chiTwelve ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    generalize conductor chiTwelve = c at *
    interval_cases c <;> simp_all
  rcases hcases with h4 | h6
  · have hf : FactorsThrough chiTwelve 4 :=
      FactorsThrough.mono chiTwelve (factorsThrough_conductor chiTwelve) h4 (by norm_num)
    rw [factorsThrough_iff_ker_unitsMap (by norm_num : 4 ∣ 12)] at hf
    have hu : IsUnit (5 : ZMod 12) := by decide
    have hmem : hu.unit ∈ (ZMod.unitsMap (by norm_num : 4 ∣ 12)).ker := by
      rw [MonoidHom.mem_ker]
      ext
      rw [ZMod.unitsMap_val, IsUnit.unit_spec]
      decide
    have h1 := hf hmem
    rw [MonoidHom.mem_ker] at h1
    have h5 : chiTwelve ((hu.unit : (ZMod 12)ˣ) : ZMod 12) = 1 := by
      rw [← MulChar.coe_toUnitHom, h1]
      rfl
    rw [IsUnit.unit_spec, chiTwelve_five] at h5
    norm_num at h5
  · have hf : FactorsThrough chiTwelve 6 :=
      FactorsThrough.mono chiTwelve (factorsThrough_conductor chiTwelve) h6 (by norm_num)
    rw [factorsThrough_iff_ker_unitsMap (by norm_num : 6 ∣ 12)] at hf
    have hu : IsUnit (7 : ZMod 12) := by decide
    have hmem : hu.unit ∈ (ZMod.unitsMap (by norm_num : 6 ∣ 12)).ker := by
      rw [MonoidHom.mem_ker]
      ext
      rw [ZMod.unitsMap_val, IsUnit.unit_spec]
      decide
    have h1 := hf hmem
    rw [MonoidHom.mem_ker] at h1
    have h7 : chiTwelve ((hu.unit : (ZMod 12)ˣ) : ZMod 12) = 1 := by
      rw [← MulChar.coe_toUnitHom, h1]
      rfl
    rw [IsUnit.unit_spec, chiTwelve_seven] at h7
    norm_num at h7

/-! ### The archimedean terms of `ℚ(ζ₁₂)` -/

section Twelve

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {12} ℚ K]

/-- `d_{ℚ(ζ₁₂)} = 144` for every `K` with `IsCyclotomicExtension {12} ℚ K`. S69's `discr_Kz`
(`S69/CycloTwelve.lean`) is the case `K = CyclotomicField 12 ℚ`; that file is not a module, so it is
not imported here. -/
theorem discr_twelve : discr K = 144 := by
  rw [IsCyclotomicExtension.Rat.discr 12 K, show Nat.totient 12 = 4 by decide]
  rw [show Nat.primeFactors 12 = {2, 3} by decide +kernel]
  norm_num

/-- **`Γ_ℂ(s)²|144|^{s/2}` is `ζ`'s, `χ₋₄`'s, `χ₋₃`'s and `χ₁₂`'s gamma factors together**, in the
archimedean terms. -/
theorem dedekindArchSide_twelve {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    dedekindArchSide K u = zetaArchSide u + dirichletArchSide chiFour u +
      dirichletArchSide chiThree u + dirichletArchSide chiTwelve u := by
  have hr : nrRealPlaces K = 0 := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 12) K
    (by norm_num)
  have hc : nrComplexPlaces K = 2 := by
    rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 12,
      show Nat.totient 12 = 4 by decide]
  have hK := rayArchSide_dedekind K u
  rw [hr, hc, discr_twelve K] at hK
  have hK2 : rayArchSide 0 0 2 (Real.log 144) u = rayArchSide 2 2 0 (Real.log 144) u :=
    (rayArchSide_complex 0 0 1 _ u).trans (rayArchSide_complex 1 1 0 _ u)
  have h4 := rayArchSide_dirichlet_odd chiFour_odd u
  have h3 := rayArchSide_dirichlet_odd chiThree_odd u
  have h12 := rayArchSide_dirichlet_even chiTwelve_even u
  have a1 := rayArchSide_add 1 0 0 0 1 0 0 (Real.log 4) hu hus
  have a2 := rayArchSide_add 1 1 0 0 1 0 (Real.log 4) (Real.log 3) hu hus
  have a3 := rayArchSide_add 1 2 0 1 0 0 (Real.log 4 + Real.log 3) (Real.log 12) hu hus
  have hlog : Real.log 4 + Real.log 3 + Real.log 12 = Real.log 144 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hlog] at a3
  simp only [Nat.cast_ofNat, zero_add, add_zero, Nat.reduceAdd] at a1 a2 a3 h4 h3 h12 hK
  rw [← hK, show ((144 : ℤ) : ℝ) = 144 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 144), hK2,
    ← a3, ← a2, ← a1, rayArchSide_zeta, h4, h3, h12]

/-! ### The zero sides add -/

theorem ne_one_of_apply_eq_neg_one {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ZMod N}
    (ha : IsUnit a) (h : χ a = -1) : χ ≠ 1 := fun h1 ↦ by
  rw [h1, MulChar.one_apply ha] at h
  norm_num at h

theorem primeSide_add (a b a' b' : ℕ → ℂ) {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    primeSide a b u + primeSide a' b' u =
      primeSide (fun m ↦ a m + a' m) (fun m ↦ b m + b' m) u := by
  unfold primeSide
  rw [← (summable_primeSide a b hus).tsum_add (summable_primeSide a' b' hus)]
  refine tsum_congr fun m ↦ ?_
  ring

/-- **The zeros of `ξ_{ℚ(ζ₁₂)}` are those of `ξ`, `ξ(χ₋₄)`, `ξ(χ₋₃)` and `ξ(χ₁₂)`**, as Weil
distributions: for every `u ∈ C²_c` the zero side of `ζ_{ℚ(ζ₁₂)}` is the sum of the four zero sides.
From the four explicit formulas: the polar terms, archimedean terms and prime sides add. -/
theorem zeroSide_twelve {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide (dedekindXi K) u = zeroSide zetaEntireCompletion u +
      zeroSide (dirichletData chiFour chiFour_isPrimitive).entireCompletion u +
      zeroSide (dirichletData chiThree chiThree_isPrimitive).entireCompletion u +
      zeroSide (dirichletData chiTwelve chiTwelve_isPrimitive).entireCompletion u := by
  have h4ne : chiFour ≠ 1 := ne_one_of_apply_eq_neg_one isUnit_one.neg chiFour_odd
  have h3ne : chiThree ≠ 1 := ne_one_of_apply_eq_neg_one isUnit_one.neg chiThree_odd
  have h12ne : chiTwelve ≠ 1 := ne_one_of_apply_eq_neg_one (by decide) chiTwelve_five
  have hK := dedekindExplicitFormula_twelve K u hu hus
  have hz := zetaExplicitFormula u hu hus
  have h4 : zeroSide (dirichletData chiFour chiFour_isPrimitive).entireCompletion u =
      0 + dirichletArchSide chiFour u - primeSide (fun n ↦ chiFour n * (Λ n : ℂ))
        (fun n ↦ conj (chiFour n * (Λ n : ℂ))) u :=
    dirichletExplicitFormula ⟨4, chiFour, chiFour_isPrimitive⟩
      (fun h ↦ h4ne ((character_eq_one_iff _).mpr h)) u hu hus
  have h3 : zeroSide (dirichletData chiThree chiThree_isPrimitive).entireCompletion u =
      0 + dirichletArchSide chiThree u - primeSide (fun n ↦ chiThree n * (Λ n : ℂ))
        (fun n ↦ conj (chiThree n * (Λ n : ℂ))) u :=
    dirichletExplicitFormula ⟨3, chiThree, chiThree_isPrimitive⟩
      (fun h ↦ h3ne ((character_eq_one_iff _).mpr h)) u hu hus
  have h12 : zeroSide (dirichletData chiTwelve chiTwelve_isPrimitive).entireCompletion u =
      0 + dirichletArchSide chiTwelve u - primeSide (fun n ↦ chiTwelve n * (Λ n : ℂ))
        (fun n ↦ conj (chiTwelve n * (Λ n : ℂ))) u :=
    dirichletExplicitFormula ⟨12, chiTwelve, chiTwelve_isPrimitive⟩
      (fun h ↦ h12ne ((character_eq_one_iff _).mpr h)) u hu hus
  have hp : primeSide (fun m ↦ (Λ m : ℂ)) (fun m ↦ conj (Λ m : ℂ)) u +
      primeSide (fun n ↦ chiFour n * (Λ n : ℂ)) (fun n ↦ conj (chiFour n * (Λ n : ℂ))) u +
      primeSide (fun n ↦ chiThree n * (Λ n : ℂ)) (fun n ↦ conj (chiThree n * (Λ n : ℂ))) u +
      primeSide (fun n ↦ chiTwelve n * (Λ n : ℂ)) (fun n ↦ conj (chiTwelve n * (Λ n : ℂ))) u =
      primeSide (fun m ↦ (Λ m : ℂ) * (1 + chiFour m + chiThree m + chiTwelve m))
        (fun m ↦ (Λ m : ℂ) * (1 + chiFour m + chiThree m + chiTwelve m)) u := by
    rw [primeSide_add _ _ _ _ hus, primeSide_add _ _ _ _ hus, primeSide_add _ _ _ _ hus]
    congr 1 <;> funext m
    · ring
    · simp only [map_mul, conj_ofReal, conj_chiFour_apply, conj_chiThree_apply,
        conj_chiTwelve_apply]
      ring
  rw [hK, hz, h4, h3, h12, dedekindArchSide_twelve K hu hus]
  linear_combination hp

end Twelve

end TauTrack.S75
