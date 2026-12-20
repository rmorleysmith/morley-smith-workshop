module

public import TauTrack.HodgeRho.PsiCrossLocal
public import TauTrack.HodgeRho.WeightedCount
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
import all Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.Geometry.Manifold.ExtChartAt
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Data
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.Order.Northcott.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauCeti.Topology.MetricSpace.Lipschitz.Parametrizable
import all TauTrack.HodgeRho.CrossEdge
import all TauTrack.HodgeRho.CrossTerm
import all TauTrack.HodgeRho.PsiCross
import all TauTrack.HodgeRho.PsiCrossLocal
import all TauTrack.S41.PoleCount
import all TauTrack.S54.Gauss32
import all TauTrack.S62.WeilFrobenius
import all TauTrack.Siegel.Hodge

/-!
# Cancellation for `Ψ₀` and `Ψ₀²` from a lattice model of `Σ_{N𝔞 ≤ x} Ψ(𝔞)`

`PsiCrossLocal.lean` reduced the cross term's `CrossHeckeInput` to two cancellation bounds,
`HasCancellation Ψ₀` and `HasCancellation Ψ₀²`, i.e. `Σ_{N𝔞 ≤ x} Ψ₀(𝔞) = O(x^{3/4})` over the
ideals of `ℤ[ζ₁₂]`. Here the bound is reduced to a statement about lattice points.

* **Abel summation with a real norm twist** (`norm_idealSummatory_mul_rpow_neg_le`): over the
  ideals of any number field, `‖Σ_{N𝔞 ≤ t} w(𝔞)‖ ≤ C t^β` on `[1, x]` gives
  `‖Σ_{N𝔞 ≤ x} w(𝔞) N𝔞^{−α}‖ ≤ C (1 + α/(β − α)) x^{β−α}` for `0 ≤ α < β`.
* **Lattice models** (`LatticeModel`, `LatticeModel.exists_norm_idealSummatory_le`): if the
  ideal sums of `w` are a finite combination `Σ_j a_j Σ_{v ∈ x^{1/n} D ∩ (ξ_j + L)} P(v)` of
  weighted lattice-point counts, with `P` homogeneous of degree `d`, Lipschitz on `D`, and of
  mean zero over `D`, then `‖Σ_{N𝔞 ≤ x} w(𝔞)‖ ≤ C x^{(n − 1 + d)/n}` (`WeightedCount.lean`).
  `LatticeModel.zero` is a witness that the structure's fields are consistent.
* **The cross character** (`hasCancellation_psiZero`, `hasCancellation_psiZero_sq`): a lattice
  model of `Ψ` of degree `4` gives `HasCancellation Ψ₀` (`n = d = 4`: `x^{7/4}`, twist `N^{−1}`);
  one of `Ψ²` of degree `8` gives `HasCancellation Ψ₀²` (`x^{11/4}`, twist `N^{−2}`).
* `crossHeckeInput_of_latticeModels`, `hasPoleOfOrder_LH2Mixed_of_latticeModels`: the cross
  term's `CrossHeckeInput`, and the double pole of `L(H²(E_i × E_ρ), s)` at `s = 2`, from the
  two lattice models.

The model for `Ψ` is Hecke's: `ℤ[ζ₁₂]` has class number one, so `𝔞 = (α)` with `α` in
Mathlib's fundamental cone for the units (twelve generators per ideal); `Ψ(α) = χ(α mod 12) ·
τ(α)² |τσ₅(α)|²` with `τ : ζ₁₂ ↦ e^{2πi/12}`, so `L = 12 𝒪`, the cosets are the classes mod `12`,
`P(z₁, z₂) = z₁² |z₂|²` and `D` is the fundamental cone cut at norm `1`; `∫_D P = 0` because `D`
is invariant under `z₁ ↦ i z₁`, which changes the sign of `P`. For `Ψ²`, `P² = z₁⁴|z₂|⁴` and the
rotation is `z₁ ↦ e^{πi/4} z₁`.

Classical sources: Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung
der Primzahlen* I, II (Math. Z. 1918, 1920); Landau (1918); Lang, *Algebraic Number Theory*,
Ch. VI §3 and Ch. XIV.
-/

@[expose] public section

open NumberField MeasureTheory Bornology Module
open scoped Pointwise nonZeroDivisors

namespace TauTrack.HodgeRho.PsiCross

open TauCeti

section Abel

variable (K : Type*) [Field K] [NumberField K]

/-- **Abel summation with a real norm twist.** A bound `C t ^ β` on the ideal partial sums of
`w` gives the bound `C (1 + α / (β - α)) x ^ (β - α)` for those of `w(𝔞) N𝔞 ^ (-α)`. -/
theorem norm_idealSummatory_mul_rpow_neg_le (w : (Ideal (𝓞 K))⁰ → ℂ) {C α β x : ℝ}
    (hx : 1 ≤ x) (hα : 0 ≤ α) (hαβ : α < β) (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Set.Icc 1 x, ‖idealSummatory K w t‖ ≤ C * t ^ β) :
    ‖idealSummatory K
        (fun I ↦ w I * (((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-α) : ℝ) : ℂ)) x‖ ≤
      C * (1 + α / (β - α)) * x ^ (β - α) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hβα : 0 < β - α := by linarith
  set g : ℝ → ℂ := fun t ↦ ((t ^ (-α) : ℝ) : ℂ) with hg
  have hgd : ∀ t : ℝ, 0 < t → HasDerivAt g ((-α * t ^ (-α - 1) : ℝ) : ℂ) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')).ofReal_comp
  have hderiv : ∀ t ∈ Set.Icc 1 x, deriv g t = ((-α * t ^ (-α - 1) : ℝ) : ℂ) := fun t ht ↦
    (hgd t (zero_lt_one.trans_le ht.1)).deriv
  have hcont : ContinuousOn (fun t : ℝ ↦ -α * t ^ (-α - 1)) (Set.Icc 1 x) := fun t ht ↦
    ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).const_mul
      _).continuousWithinAt
  have hint : IntegrableOn (deriv g) (Set.Icc 1 x) := by
    refine IntegrableOn.congr_fun ?_ (fun t ht ↦ (hderiv t ht).symm) measurableSet_Icc
    exact (Complex.continuous_ofReal.comp_continuousOn hcont).integrableOn_Icc
  have key : idealSummatory K
      (fun I ↦ w I * (((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-α) : ℝ) : ℂ)) x =
      g x * idealSummatory K w x - ∫ t in Set.Ioc 1 x, deriv g t * idealSummatory K w t :=
    idealSummatory_mul_eq_sub_integral_mul K w x
      (fun t ht ↦ (hgd t (zero_lt_one.trans_le ht.1)).differentiableAt) hint
  rw [key]
  -- the boundary term
  have hb : ‖g x * idealSummatory K w x‖ ≤ C * x ^ (β - α) := by
    rw [norm_mul, hg, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    calc x ^ (-α) * ‖idealSummatory K w x‖ ≤ x ^ (-α) * (C * x ^ β) :=
          mul_le_mul_of_nonneg_left (hC x ⟨hx, le_rfl⟩) (Real.rpow_nonneg hx0.le _)
      _ = C * x ^ (β - α) := by
          rw [sub_eq_add_neg, Real.rpow_add hx0]
          ring
  -- the integral term
  have hi : ‖∫ t in Set.Ioc 1 x, deriv g t * idealSummatory K w t‖ ≤
      α * C * ((x ^ (β - α) - 1) / (β - α)) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ α * C * t ^ (β - α - 1)) (Set.Ioc 1 x) := by
      refine (ContinuousOn.integrableOn_Icc fun t ht ↦ ?_).mono_set Set.Ioc_subset_Icc_self
      exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).const_mul
        _).continuousWithinAt
    calc ‖∫ t in Set.Ioc 1 x, deriv g t * idealSummatory K w t‖
        ≤ ∫ t in Set.Ioc 1 x, α * C * t ^ (β - α - 1) := by
          refine norm_integral_le_of_norm_le hpow
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
          have ht0 : 0 < t := zero_lt_one.trans ht.1
          rw [hderiv t (Set.Ioc_subset_Icc_self ht), norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hα,
            abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
          calc α * t ^ (-α - 1) * ‖idealSummatory K w t‖ ≤ α * t ^ (-α - 1) * (C * t ^ β) :=
                mul_le_mul_of_nonneg_left (hC t (Set.Ioc_subset_Icc_self ht))
                  (mul_nonneg hα (Real.rpow_nonneg ht0.le _))
            _ = α * C * t ^ (β - α - 1) := by
                rw [show β - α - 1 = (-α - 1) + β by ring, Real.rpow_add ht0]
                ring
      _ = α * C * ((x ^ (β - α) - 1) / (β - α)) := by
          have hr : -1 < β - α - 1 := by linarith
          rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl hr), sub_add_cancel, Real.one_rpow]
  have h3 : 0 ≤ α * C / (β - α) := div_nonneg (mul_nonneg hα hC0) hβα.le
  calc ‖g x * idealSummatory K w x - ∫ t in Set.Ioc 1 x, deriv g t * idealSummatory K w t‖
      ≤ ‖g x * idealSummatory K w x‖ +
          ‖∫ t in Set.Ioc 1 x, deriv g t * idealSummatory K w t‖ := norm_sub_le _ _
    _ ≤ C * x ^ (β - α) + α * C * ((x ^ (β - α) - 1) / (β - α)) := add_le_add hb hi
    _ = C * (1 + α / (β - α)) * x ^ (β - α) - α * C / (β - α) := by
        field_simp
        ring
    _ ≤ C * (1 + α / (β - α)) * x ^ (β - α) := by linarith

end Abel

section Model

variable {K : Type*} [Field K] [NumberField K]

open NumberField.mixedEmbedding

-- the norm on the mixed space is defined with decidable equality on the infinite places
open scoped Classical

/-- **A lattice model** of the ideal partial sums of a weight `w`: for every `x ≥ 1`,
`Σ_{N𝔞 ≤ x} w(𝔞)` is a fixed finite combination `Σ_j a_j Σ_{v ∈ x^{1/n} D ∩ (ξ_j + L)} P(v)` of
weighted counts of lattice points of cosets of a lattice `L` in the mixed space, in the dilates
of a bounded measurable body `D` with Lipschitz-parametrizable frontier, for a continuous weight
`P`, homogeneous of degree `d`, Lipschitz on `D` and of mean zero over `D`. -/
structure LatticeModel (w : (Ideal (𝓞 K))⁰ → ℂ) (d : ℕ) where
  /-- the cosets -/
  ι : Type
  [fintype : Fintype ι]
  /-- the coset representatives -/
  ξ : ι → mixedSpace K
  /-- the coefficients -/
  a : ι → ℂ
  /-- the lattice -/
  L : Submodule ℤ (mixedSpace K)
  [discrete : DiscreteTopology L]
  [isZLattice : IsZLattice ℝ L]
  /-- the body -/
  D : Set (mixedSpace K)
  isBounded : IsBounded D
  measurableSet : MeasurableSet D
  lipschitz_frontier :
    TauCeti.IsLipschitzParametrizable (finrank ℝ (mixedSpace K) - 1) (frontier D)
  /-- the weight -/
  P : mixedSpace K → ℂ
  continuous : Continuous P
  lipschitzOn : ∃ Lp : NNReal, LipschitzOnWith Lp P D
  homogeneous : ∀ c : ℝ, 0 < c → ∀ y, P (c • y) = (c : ℂ) ^ d * P y
  integral_eq_zero : ∫ y in D, P y = 0
  summatory : ∀ x : ℝ, 1 ≤ x → idealSummatory K w x =
    ∑ j, a j * ∑ᶠ v ∈ (x ^ (1 / (finrank ℚ K : ℝ))) • D ∩ (ξ j +ᵥ (L : Set (mixedSpace K))), P v

/-- **A lattice model bounds the partial sums**: `‖Σ_{N𝔞 ≤ x} w(𝔞)‖ ≤ C x^{(n − 1 + d)/n}`. -/
theorem LatticeModel.exists_norm_idealSummatory_le {w : (Ideal (𝓞 K))⁰ → ℂ} {d : ℕ}
    (M : LatticeModel w d) :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ, 1 ≤ x →
      ‖idealSummatory K w x‖ ≤ C * x ^ (((finrank ℚ K : ℝ) - 1 + d) / finrank ℚ K) := by
  let _ := M.fintype
  let _ := M.discrete
  let _ := M.isZLattice
  obtain ⟨Lp, hLp⟩ := M.lipschitzOn
  obtain ⟨A, hA0, hA⟩ :=
    WeightedCount.exists_norm_finsum_smul_inter_vadd_le_of_integral_eq_zero (μ := volume)
      (L := M.L) M.isBounded M.measurableSet M.lipschitz_frontier M.continuous hLp
      M.homogeneous M.integral_eq_zero
  refine ⟨(∑ j, ‖M.a j‖) * A, mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hA0,
    fun x hx ↦ ?_⟩
  have hn : finrank ℝ (mixedSpace K) = finrank ℚ K := mixedEmbedding.finrank K
  have hn1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  set c := x ^ (1 / (finrank ℚ K : ℝ)) with hcdef
  have hc : 1 ≤ c := Real.one_le_rpow hx (by positivity)
  have hcpow : c ^ (finrank ℚ K - 1) * c ^ d =
      x ^ (((finrank ℚ K : ℝ) - 1 + d) / finrank ℚ K) := by
    rw [← pow_add, hcdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    have hn0 : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn1)
    push_cast [Nat.cast_sub hn1]
    field_simp
  rw [M.summatory x hx, ← hcpow]
  calc ‖∑ j, M.a j * ∑ᶠ v ∈ c • M.D ∩ (M.ξ j +ᵥ (M.L : Set (mixedSpace K))), M.P v‖
      ≤ ∑ j, ‖M.a j‖ * (A * (c ^ (finrank ℚ K - 1) * c ^ d)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h := hA (M.ξ j) c hc
        rw [hn] at h
        rw [← mul_assoc]
        exact h
    _ = (∑ j, ‖M.a j‖) * A * (c ^ (finrank ℚ K - 1) * c ^ d) := by
        rw [mul_assoc, Finset.sum_mul]

/-- **Witness**: the fields of `LatticeModel` are consistent; the zero weight has the empty model
(no cosets, empty body, zero weight) in every degree. -/
noncomputable def LatticeModel.zero (d : ℕ) : LatticeModel (K := K) 0 d where
  ι := Empty
  ξ := Empty.elim
  a := Empty.elim
  L := mixedEmbedding.integerLattice K
  D := ∅
  isBounded := isBounded_empty
  measurableSet := MeasurableSet.empty
  lipschitz_frontier := by
    rw [frontier_empty]
    exact ⟨0, 0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  P := 0
  continuous := continuous_const
  lipschitzOn := ⟨0, fun _ hx ↦ (hx : False).elim⟩
  homogeneous := fun _ _ _ ↦ by simp
  integral_eq_zero := by simp
  summatory := fun x _ ↦ by simp

end Model

section Cross

open TauTrack.S69.CycloTwelve

/-- `Ψ₀` is `Ψ` twisted by `N^{−1}`, written with a real power. -/
theorem toIdealArithmeticFunction_psiZero :
    psiZero.toIdealArithmeticFunction = fun I ↦ psiRaw.toIdealArithmeticFunction I *
      (((Ideal.absNorm (I : Ideal (𝓞 Kz)) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) := by
  funext I
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply, psiZero_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, psiRaw_apply, Real.rpow_neg_one]
  push_cast
  rfl

/-- `Ψ₀²` is `Ψ²` twisted by `N^{−2}`, written with a real power. -/
theorem toIdealArithmeticFunction_psiZero_sq :
    (psiZero ^ 2).toIdealArithmeticFunction = fun I ↦ (psiRaw ^ 2).toIdealArithmeticFunction I *
      (((Ideal.absNorm (I : Ideal (𝓞 Kz)) : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
  funext I
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply, UnitaryIdealWeight.val_pow,
    MultiplicativeIdealWeight.pow_apply _ two_ne_zero, psiZero_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    MultiplicativeIdealWeight.pow_apply _ two_ne_zero, psiRaw_apply,
    Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
  push_cast
  ring

theorem exponent_Kz : (1 : ℝ) - 1 / (finrank ℚ Kz : ℝ) = 3 / 4 := by
  rw [S69.CycloTwelve.finrank_Kz]
  norm_num

/-- **Cancellation for `Ψ₀`** from a lattice model of `Ψ` of degree `4`. -/
theorem hasCancellation_psiZero (M : LatticeModel psiRaw.toIdealArithmeticFunction 4) :
    HasCancellation psiZero := by
  obtain ⟨C, hC0, hC⟩ := M.exists_norm_idealSummatory_le
  have hC' : ∀ t : ℝ, 1 ≤ t →
      ‖idealSummatory Kz psiRaw.toIdealArithmeticFunction t‖ ≤ C * t ^ (7 / 4 : ℝ) := by
    intro t ht
    have h := hC t ht
    rw [S69.CycloTwelve.finrank_Kz] at h
    convert h using 3
    norm_num
  refine ⟨C * (1 + 1 / (7 / 4 - 1)), fun x hx ↦ ?_⟩
  rw [toIdealArithmeticFunction_psiZero, exponent_Kz]
  have h := norm_idealSummatory_mul_rpow_neg_le Kz psiRaw.toIdealArithmeticFunction hx
    zero_le_one (by norm_num : (1 : ℝ) < 7 / 4) hC0 fun t ht ↦ hC' t ht.1
  convert h using 2
  norm_num

/-- **Cancellation for `Ψ₀²`** from a lattice model of `Ψ²` of degree `8`. -/
theorem hasCancellation_psiZero_sq (M : LatticeModel (psiRaw ^ 2).toIdealArithmeticFunction 8) :
    HasCancellation (psiZero ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := M.exists_norm_idealSummatory_le
  have hC' : ∀ t : ℝ, 1 ≤ t →
      ‖idealSummatory Kz (psiRaw ^ 2).toIdealArithmeticFunction t‖ ≤ C * t ^ (11 / 4 : ℝ) := by
    intro t ht
    have h := hC t ht
    rw [S69.CycloTwelve.finrank_Kz] at h
    convert h using 3
    norm_num
  refine ⟨C * (1 + 2 / (11 / 4 - 2)), fun x hx ↦ ?_⟩
  rw [toIdealArithmeticFunction_psiZero_sq, exponent_Kz]
  have h := norm_idealSummatory_mul_rpow_neg_le Kz (psiRaw ^ 2).toIdealArithmeticFunction hx
    zero_le_two (by norm_num : (2 : ℝ) < 11 / 4) hC0 fun t ht ↦ hC' t ht.1
  convert h using 2
  norm_num

/-- **The cross term's Hecke input from the two lattice models.** -/
noncomputable def crossHeckeInput_of_latticeModels
    (M₁ : LatticeModel psiRaw.toIdealArithmeticFunction 4)
    (M₂ : LatticeModel (psiRaw ^ 2).toIdealArithmeticFunction 8) : CrossHeckeInput :=
  crossHeckeInput (hasCancellation_psiZero M₁) (hasCancellation_psiZero_sq M₂)

/-- **The double pole of `L(H²(E_i × E_ρ), s)` at `s = 2` from the two lattice models.** -/
theorem hasPoleOfOrder_LH2Mixed_of_latticeModels
    (M₁ : LatticeModel psiRaw.toIdealArithmeticFunction 4)
    (M₂ : LatticeModel (psiRaw ^ 2).toIdealArithmeticFunction 8) :
    S41.HasPoleOfOrder (LH2Mixed (crossHeckeInput_of_latticeModels M₁ M₂).continuesToTwo) 2 2 :=
  hasPoleOfOrder_LH2Mixed_of_cancellation _ _

end Cross

end TauTrack.HodgeRho.PsiCross
