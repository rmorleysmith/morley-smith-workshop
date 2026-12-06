module

public import TauTrack.S75.ArchCompareHecke
public import TauTrack.S75.ArchCompareDirichlet
import Mathlib.Tactic

/-!
# The archimedean term for any gamma factor `Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}` (S75)

A primitive ray class character `χ` of a number field `K`, of conductor `𝔣·∞_S`, has the completion
`(|d_K| N𝔣)^{s/2} Γ_ℝ(s)^{r₁ − |S|} Γ_ℝ(s + 1)^{|S|} Γ_ℂ(s)^{r₂} L(s, χ)`. This file does the
archimedean part of Weil's explicit formula for every gamma factor of that shape at once, with
`e` factors `Γ_ℝ(s)`, `o` factors `Γ_ℝ(s + 1)`, `c₂` factors `Γ_ℂ(s)` and a log-conductor `A`.

* PaperLib's kernel `rayArchKernel e o c₂ A`:
  `A − (e + o) log π − 2c₂ log 2π + e ψ-term(Γ(s/2)) + o ψ-term(Γ(s/2 + 1/2)) + c₂ ψ-term(Γ(s))`.
* Route B′'s Riesz main term `rayRieszMain e o c₂ κ c m`:
  `κy − e G(2,2) − o G(1,2) − c₂ G(1,1) − (c + m(1 + log y))`, where `G(a,d)` is the gamma
  correction of the poles `−(a + dn)`.
* `hasSum_rieszArchConj_rayRieszMain`: route B′'s conj-even term by parts, three towers of
  eigenfunctions of `L = D² − 1/4`.
* `rayArchSide_eq_neg_rieszArchConj_rayRieszMain`: **the two forms agree** when
  `c = −κ̄ + n(γ + log 2π) − A`, `n = e + o + 2c₂`, and the zero at `0` has order `m = e + c₂`.
  - The towers `Γ_ℝ(s)` and `Γ_ℂ(s)` shift by one index, like `ζ_K`. The shifts leave
    `(e + c₂)∫_0^∞ e^{−t/2} v`, which the zero at `0` absorbs.
  - The odd tower `Γ_ℝ(s + 1)` does not shift (rates `2n + 3/2`), like an odd Dirichlet character.
  - The constants close by `−log 2` at each real place, odd or even, and `−1` at each complex place.

`ζ_K` (`e = r₁`, `o = 0`, `c₂ = r₂`), the class group characters of §7.9 (the same), and the
Dirichlet characters (`e = 1, o = 0` or `e = 0, o = 1`, `c₂ = 0`) are instances
(`rayArchSide_dedekind`, `heckeRieszMain_eq_rayRieszMain`, `rayArchSide_dirichlet_even`,
`rayArchSide_dirichlet_odd`).

Classical: Hecke (1918, 1920) for the gamma factor of a Hecke character; Weil (1952) for the
explicit formula; Gauss (1812) for the series of `ψ`.
-/

@[expose] public section

namespace TauTrack.S75

open Complex MeasureTheory Set NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
open scoped ComplexConjugate

/-- The gamma correction of `Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`: the poles `−(2 + 2n)`,
`−(1 + 2n)` and `−(1 + n)` with multiplicities `e`, `o` and `c₂`. -/
noncomputable def rayGammaCorrection (e o c₂ : ℕ) (y : ℝ) : ℂ :=
  (e : ℂ) * rieszGammaCorrection 2 2 y + (o : ℂ) * rieszGammaCorrection 1 2 y +
    (c₂ : ℂ) * rieszGammaCorrection 1 1 y

/-- The archimedean main term of the first Riesz formula for the gamma factor
`Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`, with `κ = L′/L(1)`, `c` the constant at `0` and `m` the order
of the zero at `0`. -/
noncomputable def rayRieszMain (e o c₂ : ℕ) (κ c : ℂ) (m : ℝ) (y : ℝ) : ℂ :=
  κ * y - rayGammaCorrection e o c₂ y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))

/-- **PaperLib's archimedean kernel for `Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`** with log-conductor
`A`: `2 log Q = A − (e + o) log π − 2c₂ log 2π`, plus one digamma term per gamma factor. -/
noncomputable def rayArchKernel (e o c₂ : ℕ) (A : ℝ) (r : ℝ) : ℂ :=
  ((A - (e + o) * Real.log Real.pi - 2 * c₂ * Real.log (2 * Real.pi) : ℝ) : ℂ) +
    e * gammaArchKernel (1 / 2) 0 r + o * gammaArchKernel (1 / 2) (1 / 2) r +
      c₂ * gammaArchKernel 1 0 r

/-- The archimedean term: `(1/2π) ∫ û(1/2 + ir) K(r) dr`. -/
noncomputable def rayArchSide (e o c₂ : ℕ) (A : ℝ) (u : ℝ → ℂ) : ℂ :=
  1 / (2 * (Real.pi : ℂ)) * ∫ r : ℝ, critFourier u r * rayArchKernel e o c₂ A r

/-! ### The instances -/

variable (K : Type*) [Field K] [NumberField K] in
/-- `ζ_K`'s archimedean term is the case `e = r₁`, `o = 0`, `c₂ = r₂`, `A = log |d_K|`. -/
theorem rayArchSide_dedekind (u : ℝ → ℂ) :
    rayArchSide (nrRealPlaces K) 0 (nrComplexPlaces K) (Real.log |(discr K : ℝ)|) u =
      dedekindArchSide K u := by
  have h : rayArchKernel (nrRealPlaces K) 0 (nrComplexPlaces K) (Real.log |(discr K : ℝ)|) =
      dedekindArchKernel K := by
    funext r
    simp only [rayArchKernel, dedekindArchKernel, Nat.cast_zero, add_zero, zero_mul]
  rw [rayArchSide, dedekindArchSide, h]

variable (K : Type*) [Field K] [NumberField K] in
/-- The Riesz main term of a class group character (§7.9) is the case `e = r₁`, `o = 0`,
`c₂ = r₂`. -/
theorem heckeRieszMain_eq_rayRieszMain (κ c : ℂ) (m : ℝ) :
    heckeRieszMain K κ c m = rayRieszMain (nrRealPlaces K) 0 (nrComplexPlaces K) κ c m := by
  funext y
  simp only [heckeRieszMain, rayRieszMain, rayGammaCorrection,
    dedekindZetaRieszGammaCorrection_def, Nat.cast_zero, zero_mul, add_zero]

/-- An even Dirichlet character is the case `e = 1`, `o = 0`, `c₂ = 0`, `A = log N`. -/
theorem rayArchSide_dirichlet_even {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Even) (u : ℝ → ℂ) : rayArchSide 1 0 0 (Real.log N) u = dirichletArchSide χ u := by
  have ha : dirichletParity χ = 0 := by
    rw [dirichletParity, χ.gammaPoleOffset_of_even hχ]; norm_num
  have h : rayArchKernel 1 0 0 (Real.log N) = dirichletArchKernel χ := by
    funext r
    simp only [rayArchKernel, dirichletArchKernel, ha, zero_div]
    push_cast
    ring
  rw [rayArchSide, dirichletArchSide, h]

/-- An odd Dirichlet character is the case `e = 0`, `o = 1`, `c₂ = 0`, `A = log N`. -/
theorem rayArchSide_dirichlet_odd {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) (u : ℝ → ℂ) : rayArchSide 0 1 0 (Real.log N) u = dirichletArchSide χ u := by
  have ha : dirichletParity χ = 1 := by
    rw [dirichletParity, χ.gammaPoleOffset_of_odd hχ]; norm_num
  have h : rayArchKernel 0 1 0 (Real.log N) = dirichletArchKernel χ := by
    funext r
    simp only [rayArchKernel, dirichletArchKernel, ha]
    push_cast
    ring
  rw [rayArchSide, dirichletArchSide, h]

/-! ### Route B′'s side by parts -/

/-- The gamma correction is real on `y ≥ 0`. -/
theorem conj_rayGammaCorrection (e o c₂ : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    conj (rayGammaCorrection e o c₂ y) = rayGammaCorrection e o c₂ y := by
  simp only [rayGammaCorrection, map_add, map_mul, map_natCast, conj_rieszGammaCorrection 2 2 hy,
    conj_rieszGammaCorrection 1 2 hy, conj_rieszGammaCorrection 1 1 hy]

theorem continuousOn_rayGammaCorrection (e o c₂ : ℕ) :
    ContinuousOn (rayGammaCorrection e o c₂) (Ici 1) :=
  ((continuousOn_const.mul (continuousOn_rieszGammaCorrection two_pos two_pos)).add
    (continuousOn_const.mul (continuousOn_rieszGammaCorrection one_pos two_pos))).add
      (continuousOn_const.mul (continuousOn_rieszGammaCorrection one_pos one_pos))

/-- **Route B′'s archimedean term for `Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`, by parts.** With
`v(t) = u(t) + u(−t)` and `I(b) = ∫_0^∞ e^{−bt} v`, `rieszArchConj E u` is
`((κ + κ̄)/2 + (c + c̄)/2 − m) u(0) + (c − c̄ − κ + κ̄) u'(0) + m I(1/2)` plus the series of the
three towers `I(a + dn + 1/2) − (1/(a + dn) + 1/(a + dn + 1)) u(0)`, at `(a, d) = (2, 2)`,
`(1, 2)` and `(1, 1)` with multiplicities `e`, `o` and `c₂`. -/
theorem hasSum_rieszArchConj_rayRieszMain (e o c₂ : ℕ) (κ c : ℂ) (m : ℝ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    HasSum (fun n : ℕ ↦
        (e : ℂ) * ((∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-((2 + 2 * n + 1 / 2) * t)) : ℂ) * (u t + u (-t))) -
          (1 / ((2 + 2 * n : ℝ) : ℂ) + 1 / ((2 + 2 * n + 1 : ℝ) : ℂ)) * u 0) +
        (o : ℂ) * ((∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-((1 + 2 * n + 1 / 2) * t)) : ℂ) * (u t + u (-t))) -
          (1 / ((1 + 2 * n : ℝ) : ℂ) + 1 / ((1 + 2 * n + 1 : ℝ) : ℂ)) * u 0) +
        (c₂ : ℂ) * ((∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-((1 + 1 * n + 1 / 2) * t)) : ℂ) * (u t + u (-t))) -
          (1 / ((1 + 1 * n : ℝ) : ℂ) + 1 / ((1 + 1 * n + 1 : ℝ) : ℂ)) * u 0))
      (rieszArchConj (rayRieszMain e o c₂ κ c m) u -
        (((κ + conj κ) / 2 + (c + conj c) / 2 - m) * u 0 +
          (c - conj c - κ + conj κ) * deriv u 0 +
          (m : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t / 2)) : ℂ) * (u t + u (-t)))) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  have hE : ContinuousOn (fun y : ℝ ↦ κ * y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))) (Ici 1) :=
    (continuousOn_const.mul continuous_ofReal.continuousOn).sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlog)))
  have cG₂ := continuousOn_rieszGammaCorrection (zero_lt_two (α := ℝ)) zero_lt_two
  have cG₃ := continuousOn_rieszGammaCorrection (zero_lt_one (α := ℝ)) zero_lt_two
  have cG₁ := continuousOn_rieszGammaCorrection (zero_lt_one (α := ℝ)) zero_lt_one
  have hsplit : rayRieszMain e o c₂ κ c m =
      (fun y : ℝ ↦ κ * y - (c + (m : ℂ) * (1 + (Real.log y : ℂ)))) -
        rayGammaCorrection e o c₂ := by
    funext y
    simp only [rayRieszMain, Pi.sub_apply]
    ring
  have hG : rayGammaCorrection e o c₂ =
      (e : ℂ) • rieszGammaCorrection 2 2 + (o : ℂ) • rieszGammaCorrection 1 2 +
        (c₂ : ℂ) • rieszGammaCorrection 1 1 := by
    funext y
    simp only [rayGammaCorrection, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsplit, rieszArchConj_sub hE (continuousOn_rayGammaCorrection e o c₂) hu hus,
    rieszArchConj_mul_sub_log κ c m hu hus,
    rieszArchConj_eq_rieszArch_of_one_le
      (fun y hy ↦ conj_rayGammaCorrection e o c₂ (zero_le_one.trans hy)),
    hG, rieszArch_add ((cG₂.const_smul _).add (cG₃.const_smul _)) (cG₁.const_smul _) hu hus,
    rieszArch_add (cG₂.const_smul _) (cG₃.const_smul _) hu hus, rieszArch_smul, rieszArch_smul,
    rieszArch_smul]
  have h₂ := hasSum_neg_rieszArch_rieszGammaCorrection (zero_lt_two (α := ℝ)) zero_lt_two hu hus
  have h₃ := hasSum_neg_rieszArch_rieszGammaCorrection (zero_lt_one (α := ℝ)) zero_lt_two hu hus
  have h₁ := hasSum_neg_rieszArch_rieszGammaCorrection (zero_lt_one (α := ℝ)) zero_lt_one hu hus
  convert ((h₂.mul_left (e : ℂ)).add (h₃.mul_left (o : ℂ))).add (h₁.mul_left (c₂ : ℂ)) using 1
  ring

/-! ### The finite part at `0` -/

/-- **The finite part at `0` for `Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`, from the functional
equation.** Let `ℓ₀`, `ℓ₁` be the logarithmic derivatives of a completion
`e^{As/2} Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂} L(s)` at `0` and `1`, with `ℓ₀ = −ℓ̄₁`. At `1` the odd
factors are taken at `2`. At `0` the even real factors are taken at `2` and the complex ones at
`1`, after their poles cancel the zero of `L`, and the odd ones at `1`. If `ℓ₁` has `L`-part `κ` and
`ℓ₀` has finite part `c`, then `c = −κ̄ + n(γ + log 2π) − A`, `n = e + o + 2c₂`. -/
theorem rayFinitePart_eq_of_logDeriv_zero_eq_neg_conj (e o c₂ : ℕ) (A : ℝ) (κ c ℓ₀ ℓ₁ : ℂ)
    (h01 : ℓ₀ = -conj ℓ₁)
    (h1 : ℓ₁ = (A : ℂ) / 2 + e * logDeriv Gammaℝ 1 + o * logDeriv Gammaℝ 2 +
      c₂ * logDeriv Gammaℂ 1 + κ)
    (h0 : ℓ₀ = (A : ℂ) / 2 + e * logDeriv Gammaℝ 2 + o * logDeriv Gammaℝ 1 +
      c₂ * logDeriv Gammaℂ 1 + c) :
    c = -conj κ + (((e + o + 2 * c₂ : ℕ) : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) - A : ℝ) := by
  rw [logDeriv_Gammaℝ_one_eq, logDeriv_Gammaℝ_two_eq, logDeriv_Gammaℂ_one_eq] at h1 h0
  rw [h1] at h01
  simp only [map_add, map_mul, map_sub, map_neg, map_div₀, Complex.conj_ofReal, map_natCast,
    map_ofNat] at h01
  have hlog : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  rw [hlog]
  rw [hlog] at h01 h0
  push_cast at h01 h0 ⊢
  linear_combination h01 - h0

/-! ### The match -/

/-- PaperLib's archimedean term split into the constant and the three towers. -/
theorem rayArchSide_eq_split (e o c₂ : ℕ) (A : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    rayArchSide e o c₂ A u =
      ((A - (e + o) * Real.log Real.pi - 2 * c₂ * Real.log (2 * Real.pi) : ℝ) : ℂ) * u 0 +
      (e : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) 0 r) +
      (o : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) (1 / 2) r) +
      (c₂ : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel 1 0 r) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg := integrable_critFourier hu hus
  have hgR := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    hu hus
  have hgO := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hu hus
  have hgC := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1) le_rfl
    hu hus
  have hfun : (fun r ↦ critFourier u r * rayArchKernel e o c₂ A r) = fun r ↦
      ((A - (e + o) * Real.log Real.pi - 2 * c₂ * Real.log (2 * Real.pi) : ℝ) : ℂ) *
        critFourier u r +
      (((e : ℂ) * (critFourier u r * gammaArchKernel (1 / 2) 0 r) +
        (o : ℂ) * (critFourier u r * gammaArchKernel (1 / 2) (1 / 2) r)) +
        (c₂ : ℂ) * (critFourier u r * gammaArchKernel 1 0 r)) := by
    ext r
    rw [rayArchKernel]
    ring
  rw [rayArchSide, hfun, integral_add, integral_add, integral_add, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_critFourier hu hus]
  · field_simp
    ring
  all_goals first
    | exact hg.const_mul _
    | exact hgR.const_mul _
    | exact hgO.const_mul _
    | exact hgC.const_mul _
    | exact (hgR.const_mul _).add (hgO.const_mul _)
    | exact ((hgR.const_mul _).add (hgO.const_mul _)).add (hgC.const_mul _)

/-- **The two archimedean forms agree for `Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`.** If
`c = −κ̄ + n(γ + log 2π) − A`, `n = e + o + 2c₂`, then PaperLib's term with log-conductor `A` is
minus route B′'s conj-even pairing of the Riesz main term with a zero of order `e + c₂` at `0`. -/
theorem rayArchSide_eq_neg_rieszArchConj_rayRieszMain (e o c₂ : ℕ) (A : ℝ) (κ c : ℂ)
    (hc : c = -conj κ + (((e + o + 2 * c₂ : ℕ) : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) - A : ℝ))
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    rayArchSide e o c₂ A u = -rieszArchConj (rayRieszMain e o c₂ κ c ((e + c₂ : ℕ) : ℝ)) u := by
  have hR := hasSum_gammaArchSide_half hu hus
  have hO := hasSum_gammaArchSide (lam := 1 / 2) (mu := 1 / 2) (by norm_num) (by norm_num) hu hus
  have hC := hasSum_gammaArchSide_one hu hus
  have hB := hasSum_rieszArchConj_rayRieszMain e o c₂ κ c ((e + c₂ : ℕ) : ℝ) hu hus
  -- shift the even real and the complex towers by one index; the odd tower needs no shift
  have hR' := (hasSum_nat_add_iff' 1).mpr hR
  have hC' := (hasSum_nat_add_iff' 1).mpr hC
  have hshR : ∀ n : ℕ, 2 * ((n + 1 : ℕ) : ℝ) + 1 / 2 = 2 + 2 * n + 1 / 2 := fun n ↦ by
    push_cast; ring
  have hshC : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) + 1 / 2 = 1 + 1 * n + 1 / 2 := fun n ↦ by
    push_cast; ring
  have hshO : ∀ n : ℕ, ((n : ℝ) + 1 / 2) / (1 / 2) + 1 / 2 = 1 + 2 * n + 1 / 2 := fun n ↦ by
    ring
  simp only [hshR, hshC, Finset.sum_range_one] at hR' hC'
  simp only [hshO] at hO
  have hsum := (((hR'.mul_left (e : ℂ)).add (hO.mul_left (o : ℂ))).add
    (hC'.mul_left (c₂ : ℂ))).add hB
  have hT := (((Complex.hasSum_ofReal.mpr hasSum_neg_log_two).mul_left ((e : ℂ) * u 0)).add
    ((Complex.hasSum_ofReal.mpr hasSum_one_div_add_one_sub_neg_log_two).mul_left
      ((o : ℂ) * u 0))).add
    ((Complex.hasSum_ofReal.mpr hasSum_one_div_add_two_sub_one_div_add_one).mul_left
      ((c₂ : ℂ) * u 0))
  have huniq := hsum.unique (by
    convert hT using 1
    ext n
    push_cast
    ring)
  have hcc : conj c = -κ + (((e + o + 2 * c₂ : ℕ) : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) - A : ℝ) := by
    rw [hc, map_add, map_neg, Complex.conj_conj, Complex.conj_ofReal]
  have hlog : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  obtain ⟨hI0, hJ0⟩ := integral_exp_neg_half_eq (fun t ↦ u t + u (-t))
  rw [hI0, hJ0] at huniq
  rw [rayArchSide_eq_split e o c₂ A hu hus]
  rw [hlog] at hc hcc
  rw [hlog]
  push_cast at hc hcc huniq ⊢
  linear_combination huniq + (u 0 / 2 + deriv u 0) * hc + (u 0 / 2 - deriv u 0) * hcc

end TauTrack.S75
