module

public import TauTrack.Dedekind.Twelve
public import TauTrack.S75.ArchCompareDedekind
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
public import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Tactic

/-!
# Prime sides of Dedekind explicit formulas as sums of Dirichlet ones (S75, link B2)

Weil's explicit formula is additive in `−L′/L`. When `ζ_K` is a product of Dirichlet
`L`-functions, the prime side of `ζ_K`'s formula (account §7.7) is therefore the sum of the
Dirichlet prime sides (§7.8): `Σ_{N𝔞 = n} Λ(𝔞) = Λ(n) Σ_χ χ(n)`. This file proves it for the three
fields of the corpus where the factorisation is in Lean:

* `normCoeff_vonMangoldt_gauss`: `ℚ(i)`, `ζ_{ℚ(i)} = ζ L(χ₋₄)` (`dedekindZeta_gaussian`);
* `normCoeff_vonMangoldt_eisenstein`: `ℚ(ρ)`, `ζ_{ℚ(ρ)} = ζ L(χ₋₃)` (`dedekindZeta_eisenstein`);
* `normCoeff_vonMangoldt_twelve`: `ℚ(ζ₁₂)`, `ζ_{ℚ(ζ₁₂)} = ζ L(χ₋₄) L(χ₋₃) L(χ₁₂)`
  (`dedekindZeta_twelve`);
* `dedekindExplicitFormula_twelve`: §7.7's formula for `ζ_{ℚ(ζ₁₂)}` with prime coefficients
  `Λ(m)(1 + χ₋₄(m) + χ₋₃(m) + χ₁₂(m))`;
* `kuroda_primeSide`: **Kuroda's relation `ζ_K ζ² = ζ_{K₁} ζ_{K₂} ζ_{K₃}` at the prime sides**,
  `Λ_{ℚ(ζ₁₂)} + 2Λ = Λ_{ℚ(i)} + Λ_{ℚ(ρ)} + Λ(1 + χ₁₂)`, the last term being the prime side of
  `ζ_{ℚ(√3)} = ζ L(χ₁₂)`. It is the additive shadow of the group-ring relation
  `2 + Σ_g g = Σ_j (1 + σⱼ)` in `ℤ[V₄]` behind S71's `sq_mul_restrQ_eq` (`S71/SquareSplit.lean`).

The tool is `normCoeff_vonMangoldt_eq`: the coefficients of `−ζ_K′/ζ_K` are determined by its
Dirichlet series on `Re s > 1` (Mathlib's `LSeries.eq_of_LSeries_eventually_eq`).
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter NumberField TauCeti TauCeti.LFunctions ArithmeticFunction
open scoped LSeries.notation Topology ComplexConjugate

/-! ### Logarithmic derivatives -/

/-- `−L′/L(χ, s) = Σ χ(n)Λ(n)n^{−s}` on `Re s > 1`. -/
theorem neg_logDeriv_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -logDeriv χ.LFunction s = LSeries ((fun n : ℕ ↦ χ n) * fun n : ℕ ↦ (Λ n : ℂ)) s := by
  rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs,
    χ.LSeries_twist_vonMangoldt_eq hs, neg_div]

/-- `−ζ′/ζ(s) = Σ Λ(n)n^{−s}` on `Re s > 1`. -/
theorem neg_logDeriv_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = LSeries (fun n : ℕ ↦ (Λ n : ℂ)) s := by
  rw [logDeriv_apply, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div]

theorem logDeriv_eq_of_eventuallyEq {f g : ℂ → ℂ} {s : ℂ} (h : f =ᶠ[𝓝 s] g) :
    logDeriv f s = logDeriv g s := by
  rw [logDeriv_apply, logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

/-- **`−(fg)′/(fg)` is the sum of the two Dirichlet series.** -/
theorem neg_logDeriv_mul_eq_LSeries {f g : ℂ → ℂ} {a b : ℕ → ℂ} {s : ℂ} (hf0 : f s ≠ 0)
    (hg0 : g s ≠ 0) (hfd : DifferentiableAt ℂ f s) (hgd : DifferentiableAt ℂ g s)
    (ha : -logDeriv f s = LSeries a s) (hb : -logDeriv g s = LSeries b s)
    (hsa : LSeriesSummable a s) (hsb : LSeriesSummable b s) :
    -logDeriv (f * g) s = LSeries (a + b) s := by
  rw [logDeriv_mul s hf0 hg0 hfd hgd, neg_add, ha, hb, LSeries_add hsa hsb]

theorem riemannZeta_facts {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s ≠ 0 ∧ DifferentiableAt ℂ riemannZeta s ∧
      -logDeriv riemannZeta s = LSeries (fun n : ℕ ↦ (Λ n : ℂ)) s ∧
      LSeriesSummable (fun n : ℕ ↦ (Λ n : ℂ)) s := by
  have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; norm_num at hs
  exact ⟨riemannZeta_ne_zero_of_one_lt_re hs, differentiableAt_riemannZeta hs1,
    neg_logDeriv_riemannZeta hs, LSeriesSummable_vonMangoldt hs⟩

theorem LFunction_facts {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    χ.LFunction s ≠ 0 ∧ DifferentiableAt ℂ χ.LFunction s ∧
      -logDeriv χ.LFunction s = LSeries ((fun n : ℕ ↦ χ n) * fun n : ℕ ↦ (Λ n : ℂ)) s ∧
      LSeriesSummable ((fun n : ℕ ↦ χ n) * fun n : ℕ ↦ (Λ n : ℂ)) s := by
  have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; norm_num at hs
  exact ⟨χ.LFunction_ne_zero_of_one_le_re (.inr hs1) hs.le,
    χ.differentiableAt_LFunction s (.inl hs1), neg_logDeriv_LFunction χ hs,
    χ.LSeriesSummable_twist_vonMangoldt hs⟩

theorem eventuallyEq_of_re {F G : ℂ → ℂ} (h : ∀ z : ℂ, 1 < z.re → F z = G z) {s : ℂ}
    (hs : 1 < s.re) : F =ᶠ[𝓝 s] G := by
  filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
    hs] with z hz
  exact h z hz

/-! ### Coefficients of `−ζ_K′/ζ_K` -/

section Field

variable (K : Type*) [Field K] [NumberField K]

/-- `−ζ_K′/ζ_K(s) = Σ_n (Σ_{N𝔞 = n} Λ(𝔞)) n^{−s}` on `Re s > 1` (TauCeti). -/
theorem neg_logDeriv_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (dedekindZeta K) s =
      LSeries (normCoeff K IdealArithmeticFunction.vonMangoldt) s := by
  rw [logDeriv_apply, (regroupByNorm K (hasSum_idealTerm_vonMangoldt (K := K) hs)).LSeries_eq,
    neg_div]

/-- **The coefficients of `−ζ_K′/ζ_K` are determined by its Dirichlet series on `Re s > 1`.** -/
theorem normCoeff_vonMangoldt_eq {a : ℕ → ℂ} (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (h : ∀ s : ℂ, 1 < s.re → -logDeriv (dedekindZeta K) s = LSeries a s) {n : ℕ}
    (hn : n ≠ 0) : normCoeff K IdealArithmeticFunction.vonMangoldt n = a n := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  refine LSeries.eq_of_LSeries_eventually_eq
    (f := normCoeff K IdealArithmeticFunction.vonMangoldt) (g := a) ?_ ?_ ?_ hn
  · exact (regroupByNorm K (hasSum_idealTerm_vonMangoldt (K := K) h2)).LSeriesSummable
      |>.abscissaOfAbsConv_le |>.trans_lt (EReal.coe_lt_top _)
  · exact (hsum 2 h2).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  · filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    have hx' : 1 < (x : ℂ).re := by simpa using hx
    rw [← neg_logDeriv_dedekindZeta K hx', h x hx']

end Field

/-! ### `ℚ(i)`, `ℚ(ρ)` and `ℚ(ζ₁₂)` -/

section Gauss

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- **`Σ_{N𝔞 = n} Λ(𝔞) = Λ(n)(1 + χ₋₄(n))` over `ℤ[i]`.** -/
theorem normCoeff_vonMangoldt_gauss {n : ℕ} (hn : n ≠ 0) :
    normCoeff K IdealArithmeticFunction.vonMangoldt n = (Λ n : ℂ) + chiFour n * Λ n := by
  refine normCoeff_vonMangoldt_eq K
    (a := (fun n : ℕ ↦ (Λ n : ℂ)) + (fun n : ℕ ↦ chiFour n) * fun n : ℕ ↦ (Λ n : ℂ))
    (fun s hs ↦ LSeriesSummable.add (riemannZeta_facts hs).2.2.2
      (LFunction_facts chiFour hs).2.2.2)
    (fun s hs ↦ ?_) hn
  obtain ⟨h0, hd, hl, hsum⟩ := riemannZeta_facts hs
  obtain ⟨h0', hd', hl', hsum'⟩ := LFunction_facts chiFour hs
  rw [logDeriv_eq_of_eventuallyEq (eventuallyEq_of_re (G := riemannZeta * chiFour.LFunction)
    (fun z hz ↦ dedekindZeta_gaussian K hz) hs)]
  exact neg_logDeriv_mul_eq_LSeries h0 h0' hd hd' hl hl' hsum hsum'

end Gauss

section Eisenstein

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- **`Σ_{N𝔞 = n} Λ(𝔞) = Λ(n)(1 + χ₋₃(n))` over `ℤ[ρ]`.** -/
theorem normCoeff_vonMangoldt_eisenstein {n : ℕ} (hn : n ≠ 0) :
    normCoeff K IdealArithmeticFunction.vonMangoldt n = (Λ n : ℂ) + chiThree n * Λ n := by
  refine normCoeff_vonMangoldt_eq K
    (a := (fun n : ℕ ↦ (Λ n : ℂ)) + (fun n : ℕ ↦ chiThree n) * fun n : ℕ ↦ (Λ n : ℂ))
    (fun s hs ↦ LSeriesSummable.add (riemannZeta_facts hs).2.2.2
      (LFunction_facts chiThree hs).2.2.2)
    (fun s hs ↦ ?_) hn
  obtain ⟨h0, hd, hl, hsum⟩ := riemannZeta_facts hs
  obtain ⟨h0', hd', hl', hsum'⟩ := LFunction_facts chiThree hs
  rw [logDeriv_eq_of_eventuallyEq (eventuallyEq_of_re (G := riemannZeta * chiThree.LFunction)
    (fun z hz ↦ dedekindZeta_eisenstein K hz) hs)]
  exact neg_logDeriv_mul_eq_LSeries h0 h0' hd hd' hl hl' hsum hsum'

end Eisenstein

section Twelve

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {12} ℚ K]

/-- **`Σ_{N𝔞 = n} Λ(𝔞) = Λ(n)(1 + χ₋₄(n) + χ₋₃(n) + χ₁₂(n))` over `ℤ[ζ₁₂]`.** -/
theorem normCoeff_vonMangoldt_twelve {n : ℕ} (hn : n ≠ 0) :
    normCoeff K IdealArithmeticFunction.vonMangoldt n =
      (Λ n : ℂ) + chiFour n * Λ n + chiThree n * Λ n + chiTwelve n * Λ n := by
  refine normCoeff_vonMangoldt_eq K
    (a := (fun n : ℕ ↦ (Λ n : ℂ)) + (fun n : ℕ ↦ chiFour n) * (fun n : ℕ ↦ (Λ n : ℂ)) +
      (fun n : ℕ ↦ chiThree n) * (fun n : ℕ ↦ (Λ n : ℂ)) +
      (fun n : ℕ ↦ chiTwelve n) * fun n : ℕ ↦ (Λ n : ℂ))
    (fun s hs ↦ LSeriesSummable.add (LSeriesSummable.add (LSeriesSummable.add
      (riemannZeta_facts hs).2.2.2 (LFunction_facts chiFour hs).2.2.2)
      (LFunction_facts chiThree hs).2.2.2) (LFunction_facts chiTwelve hs).2.2.2)
    (fun s hs ↦ ?_) hn
  obtain ⟨h0, hd, hl, hsum⟩ := riemannZeta_facts hs
  obtain ⟨h4, hd4, hl4, hs4⟩ := LFunction_facts chiFour hs
  obtain ⟨h3, hd3, hl3, hs3⟩ := LFunction_facts chiThree hs
  obtain ⟨h12, hd12, hl12, hs12⟩ := LFunction_facts chiTwelve hs
  rw [logDeriv_eq_of_eventuallyEq (eventuallyEq_of_re
    (G := riemannZeta * chiFour.LFunction * chiThree.LFunction * chiTwelve.LFunction)
    (fun z hz ↦ dedekindZeta_twelve K hz) hs)]
  have e1 := neg_logDeriv_mul_eq_LSeries h0 h4 hd hd4 hl hl4 hsum hs4
  have e2 := neg_logDeriv_mul_eq_LSeries (f := riemannZeta * chiFour.LFunction)
    (g := chiThree.LFunction) (mul_ne_zero h0 h4) h3 (hd.mul hd4) hd3 e1 hl3
    (LSeriesSummable.add hsum hs4) hs3
  exact neg_logDeriv_mul_eq_LSeries
    (f := riemannZeta * chiFour.LFunction * chiThree.LFunction) (g := chiTwelve.LFunction)
    (mul_ne_zero (mul_ne_zero h0 h4) h3) h12
    ((hd.mul hd4).mul hd3) hd12 e2 hl12 (LSeriesSummable.add (LSeriesSummable.add hsum hs4) hs3)
    hs12

theorem conj_changeLevel {N M : ℕ} {χ : DirichletCharacter ℂ N} (h : N ∣ M)
    (hχ : ∀ x, conj (χ x) = χ x) (a : ZMod M) :
    conj (DirichletCharacter.changeLevel h χ a) = DirichletCharacter.changeLevel h χ a := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ h u, hχ]
  · rw [MulChar.map_nonunit _ ha, _root_.map_zero]

theorem conj_chiFour_apply (x : ZMod 4) : conj (chiFour x) = chiFour x := by
  simp [chiFour]

theorem conj_chiThree_apply (x : ZMod 3) : conj (chiThree x) = chiThree x := by
  simp [chiThree]

theorem conj_chiTwelve_apply (x : ZMod 12) : conj (chiTwelve x) = chiTwelve x := by
  rw [chiTwelve, MulChar.mul_apply, map_mul, conj_changeLevel _ conj_chiFour_apply,
    conj_changeLevel _ conj_chiThree_apply]

/-- **Weil's explicit formula for `ζ_{ℚ(ζ₁₂)}` with Dirichlet prime coefficients**: §7.7's formula
with `Σ_{N𝔞 = m} Λ(𝔞) = Λ(m)(1 + χ₋₄(m) + χ₋₃(m) + χ₁₂(m))`, the four characters being real. -/
theorem dedekindExplicitFormula_twelve :
    ExplicitFormulaFor (dedekindXi K) zetaPoleSide (dedekindArchSide K)
      (fun m ↦ (Λ m : ℂ) * (1 + chiFour m + chiThree m + chiTwelve m))
      (fun m ↦ (Λ m : ℂ) * (1 + chiFour m + chiThree m + chiTwelve m)) := by
  intro u hu hus
  rw [dedekindExplicitFormula K u hu hus]
  congr 1
  unfold primeSide
  refine tsum_congr fun m ↦ ?_
  dsimp only
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hc : conj (normCoeff K IdealArithmeticFunction.vonMangoldt m) =
        (Λ m : ℂ) * (1 + chiFour m + chiThree m + chiTwelve m) := by
      rw [normCoeff_vonMangoldt_twelve K hm,
        show (Λ m : ℂ) + chiFour m * Λ m + chiThree m * Λ m + chiTwelve m * Λ m =
          (Λ m : ℂ) * (1 + (chiFour m + chiThree m + chiTwelve m)) by ring,
        map_mul, map_add, map_add, map_add, map_one, conj_chiFour_apply, conj_chiThree_apply,
        conj_chiTwelve_apply, conj_ofReal]
      ring
    rw [hc, normCoeff_vonMangoldt_twelve K hm]
    ring

end Twelve

/-! ### Kuroda's relation at the prime sides -/

/-- **Kuroda's relation `ζ_{ℚ(ζ₁₂)} ζ² = ζ_{ℚ(i)} ζ_{ℚ(ρ)} ζ_{ℚ(√3)}` at the prime sides**:
`Λ_{ℚ(ζ₁₂)}(n) + 2Λ(n) = Λ_{ℚ(i)}(n) + Λ_{ℚ(ρ)}(n) + Λ(n)(1 + χ₁₂(n))`, the last term the prime side
of `ζ_{ℚ(√3)} = ζ L(χ₁₂)`. -/
theorem kuroda_primeSide (K K₁ K₂ : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {12} ℚ K] [Field K₁] [NumberField K₁] [IsCyclotomicExtension {4} ℚ K₁]
    [Field K₂] [NumberField K₂] [IsCyclotomicExtension {3} ℚ K₂] {n : ℕ} (hn : n ≠ 0) :
    normCoeff K IdealArithmeticFunction.vonMangoldt n + 2 * Λ n =
      normCoeff K₁ IdealArithmeticFunction.vonMangoldt n +
        normCoeff K₂ IdealArithmeticFunction.vonMangoldt n + ((Λ n : ℂ) + chiTwelve n * Λ n) := by
  rw [normCoeff_vonMangoldt_twelve K hn, normCoeff_vonMangoldt_gauss K₁ hn,
    normCoeff_vonMangoldt_eisenstein K₂ hn]
  ring

end TauTrack.S75
