module

public import TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount
public import TauCeti.NumberTheory.GeometryOfNumbers.BoundaryCount
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.Topology.Algebra.ConstMulAction
import all Mathlib.Algebra.Module.Submodule.Defs
import all Mathlib.Algebra.Module.ZLattice.Basic
import all Mathlib.Algebra.Module.ZLattice.Covolume
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Module.Basic
import all Mathlib.Basic.Finite.Defs
import all Mathlib.Basic.NNReal.Defs
import all Mathlib.Data.Set.Card
import all Mathlib.LinearAlgebra.FiniteDimensional.Defs
import all Mathlib.LinearAlgebra.FreeModule.Basic
import all Mathlib.LinearAlgebra.Span.Defs
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import all Mathlib.MeasureTheory.Group.Measure
import all Mathlib.MeasureTheory.MeasurableSpace.Defs
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Topology.Connected.Basic
import all Mathlib.Topology.Defs.Basic
import all Mathlib.Topology.EMetricSpace.Lipschitz
import all Mathlib.Topology.Order
import all TauCeti.Topology.MetricSpace.Lipschitz.Parametrizable
import Mathlib.Tactic.Basify.Attr
public import TauCeti.Topology.Frontier

/-!
# Weighted lattice-point counts: `Σ_{v ∈ cD ∩ (ξ + L)} P(v) = c^{n+d} ∫_D P / covol + O(c^{n+d−1})`

Tau Ceti counts the points of a lattice coset in a dilated body by cells
(`TauCeti.exists_abs_ncard_smul_inter_vadd_sub_le`). Here every lattice point carries a weight,
and the count becomes a Riemann sum.

* **The weighted cell squeeze** (`norm_finsum_mul_sub_integral_le`). Let the translates `w + F`
  of a bounded, measurable, preconnected `F ∋ 0` by the points `w` of a locally finite set `Λ` tile
  `E`, and let `g` be integrable on a bounded measurable `X` with `‖g‖ ≤ M` on `X` and
  `‖g v − g y‖ ≤ K` whenever `v, y ∈ X` and `y − v ∈ F`. Then
  `‖(Σ_{v ∈ X ∩ Λ} g v) · vol F − ∫_X g‖ ≤ (#(X ∩ Λ) · K + 2M · #((∂X − F) ∩ Λ)) · vol F`.
  A cell inside `X` contributes its oscillation, a cell across the frontier at most `2M`.
* **The dilated coset count** (`exists_norm_finsum_smul_inter_vadd_sub_le`). For a bounded
  measurable `D` with Lipschitz-parametrizable frontier and a continuous weight `P`, homogeneous
  of degree `d` and Lipschitz on `D`, uniformly in the coset `ξ + L` and `c ≥ 1`:
  `‖Σ_{v ∈ cD ∩ (ξ + L)} P(v) − c^{n+d} ∫_D P / covol L‖ ≤ A · c^{n−1} · c^d`.
* **Mean zero** (`exists_norm_finsum_smul_inter_vadd_le_of_integral_eq_zero`): when `∫_D P = 0`
  the weighted sum is `O(c^{n−1+d})`, one power below the trivial `c^{n+d}`.

This is the analytic engine of the cancellation `Σ_{N𝔞 ≤ x} Ψ(𝔞) = O(x^{7/4})` for a Hecke
character of `ℚ(ζ₁₂)` of infinity type `z₁²|z₂|²` (`PsiCrossCancel.lean`): with `n = 4`, `d = 4`
and `c = x^{1/4}` the bound is `x^{7/4}`.

Searched 8 Dec 2026 before building: octo queries "weighted sum over lattice points in a dilated
set compared with integral" and "lattice points in a region counting with error term Lipschitz
boundary" return only unweighted counts (Mathlib's `ZLattice.covolume.tendsto_card_*`); Tau
Ceti's `GeometryOfNumbers/` (`LatticePointCount`, `BoundaryCount`) counts without weights; no
weighted count in our corpus or in `morley-smith-formal` (`git grep` of origin/main for
`weighted lattice`, `cellsMeeting`).

Classical sources: Landau, *Einführung in die elementare und analytische Theorie der algebraischen
Zahlen und der Ideale* (1918); Hecke, *Eine neue Art von Zetafunktionen* (1918, 1920); Lang,
*Algebraic Number Theory*, Ch. VI §2.
-/

@[expose] public section

open MeasureTheory Bornology Set Module
open scoped Pointwise

namespace TauTrack.HodgeRho.WeightedCount

section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] {Λ F X : Set E}

/-- The cell of `w`: the translate `w + F`, in subtraction form. -/
def cell (F : Set E) (w : E) : Set E := {y | y - w ∈ F}

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem cell_eq_preimage (F : Set E) (w : E) : cell F w = (fun y ↦ y + -w) ⁻¹' F := by
  ext y
  simp [cell, sub_eq_add_neg]

omit [ProperSpace E] in
theorem measurableSet_cell (hFm : MeasurableSet F) (w : E) : MeasurableSet (cell F w) :=
  hFm.preimage (measurable_sub_const w)

omit [ProperSpace E] [IsLocallyFiniteMeasure μ] in
theorem measure_cell (F : Set E) (w : E) : μ (cell F w) = μ F := by
  rw [cell_eq_preimage, measure_preimage_add_right]

omit [ProperSpace E] [IsLocallyFiniteMeasure μ] in
theorem measureReal_cell (F : Set E) (w : E) : μ.real (cell F w) = μ.real F := by
  rw [measureReal_def, measure_cell, measureReal_def]

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- A cell meeting `X` and its complement meets `frontier X`. -/
theorem mem_frontier_add_neg_of_cell (hFpc : IsPreconnected F) {w : E} (hw : w ∈ Λ)
    (hmeet : (cell F w ∩ X).Nonempty) (hout : ¬ cell F w ⊆ X) : w ∈ (frontier X + -F) ∩ Λ := by
  obtain ⟨z, hzc, hzX⟩ := Set.not_subset.mp hout
  have hpc : IsPreconnected (cell F w) := by
    rw [cell_eq_preimage]
    exact (Homeomorph.addRight (-w)).isPreconnected_preimage.mpr hFpc
  obtain ⟨y, hyc, hyfr⟩ := hpc.inter_frontier_nonempty hmeet ⟨z, hzc, hzX⟩
  exact ⟨⟨y, hyfr, -(y - w), by simpa using (show y - w ∈ F from hyc), by simp⟩, hw⟩

/-- **The weighted cell squeeze.** If the cells `w + F`, `w ∈ Λ`, tile `E`, then for a weight `g`
integrable on a bounded measurable `X`, bounded by `M` there and of oscillation at most `K` across
a cell, the weighted lattice sum times `vol F` is the integral of `g` over `X` up to
`(#(X ∩ Λ) K + 2M #((∂X − F) ∩ Λ)) vol F`. -/
theorem norm_finsum_mul_sub_integral_le
    (hF₀ : (0 : E) ∈ F) (hFpc : IsPreconnected F) (hFb : IsBounded F) (hFm : MeasurableSet F)
    (hΛ : ∀ B : Set E, IsBounded B → (B ∩ Λ).Finite)
    (hFu : ∀ x : E, ∀ w₁ ∈ Λ, ∀ w₂ ∈ Λ, x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂)
    (hFe : ∀ x : E, ∃ w ∈ Λ, x - w ∈ F)
    (hXb : IsBounded X) (hXm : MeasurableSet X) {g : E → ℂ} (hg : IntegrableOn g X μ)
    {M K : ℝ} (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (hM : ∀ y ∈ X, ‖g y‖ ≤ M)
    (hK : ∀ v ∈ X, ∀ y ∈ X, y - v ∈ F → ‖g v - g y‖ ≤ K) :
    ‖(∑ᶠ v ∈ X ∩ Λ, g v) * μ.real F - ∫ y in X, g y ∂μ‖ ≤
      (((X ∩ Λ).ncard : ℝ) * K + 2 * M * ((frontier X + -F) ∩ Λ).ncard) * μ.real F := by
  classical
  set B : Set E := {w | w ∈ Λ ∧ (cell F w ∩ X).Nonempty} with hBdef
  set A : Set E := {w | w ∈ Λ ∧ cell F w ⊆ X} with hAdef
  have hself : ∀ w, w ∈ cell F w := fun w ↦ by simpa [cell] using hF₀
  have hBfin : B.Finite := (hΛ _ (isBounded_add hXb hFb.neg)).subset fun w hw ↦ by
    obtain ⟨y, hyc, hyX⟩ := hw.2
    exact ⟨⟨y, hyX, -(y - w), by simpa using (show y - w ∈ F from hyc), by simp⟩, hw.1⟩
  have hSfin : (X ∩ Λ).Finite := hΛ X hXb
  have hSB : X ∩ Λ ⊆ B := fun w hw ↦ ⟨hw.2, w, hself w, hw.1⟩
  have hbadfin : ((frontier X + -F) ∩ Λ).Finite :=
    hΛ _ (isBounded_add (hXb.closure.subset frontier_subset_closure) hFb.neg)
  have hκ : 0 ≤ μ.real F := measureReal_nonneg
  have hFfin : μ F < ⊤ := hFb.measure_lt_top
  have hcfin : ∀ w, μ (cell F w) < ⊤ := fun w ↦ by rw [measure_cell]; exact hFfin
  set Bs := hBfin.toFinset
  -- the integral splits over the cells meeting `X`
  have hXU : X = ⋃ w ∈ Bs, X ∩ cell F w := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop, Bs, Set.Finite.mem_toFinset]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    obtain ⟨w, hwΛ, hxw⟩ := hFe x
    exact ⟨w, ⟨hwΛ, x, hxw, hx⟩, hx, hxw⟩
  have hint : ∫ y in X, g y ∂μ = ∑ w ∈ Bs, ∫ y in X ∩ cell F w, g y ∂μ := by
    conv_lhs => rw [hXU]
    refine integral_biUnion_finset Bs (fun w _ ↦ hXm.inter (measurableSet_cell hFm w))
      (fun w₁ h₁ w₂ h₂ hne ↦ ?_) (fun w _ ↦ hg.mono_set Set.inter_subset_left)
    have h₁' := (hBfin.mem_toFinset.mp h₁).1
    have h₂' := (hBfin.mem_toFinset.mp h₂).1
    exact Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne (hFu y w₁ h₁' w₂ h₂' hy₁.2 hy₂.2)
  -- the lattice sum, spread over the same cells
  have hsum : (∑ᶠ v ∈ X ∩ Λ, g v) * μ.real F =
      ∑ w ∈ Bs, (if w ∈ X then g w * μ.real F else 0) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hSfin, Finset.sum_mul]
    refine Finset.sum_subset_zero_on_sdiff (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · exact hBfin.mem_toFinset.mpr (hSB (hSfin.mem_toFinset.mp hw))
    · rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hw
      have hX : w ∉ X := fun hX ↦ hw.2 ⟨hX, hw.1.1⟩
      simp only [hX, ↓reduceIte]
    · simp only [(hSfin.mem_toFinset.mp hw).1, ↓reduceIte]
  -- each cell: oscillation inside `X`, at most `2M` across the frontier
  have hterm : ∀ w ∈ Bs, ‖(if w ∈ X then g w * μ.real F else 0) -
      ∫ y in X ∩ cell F w, g y ∂μ‖ ≤ if w ∈ A then K * μ.real F else 2 * M * μ.real F := by
    intro w hw
    have hwB := hBfin.mem_toFinset.mp hw
    by_cases hA : w ∈ A
    · have hwX : w ∈ X := hA.2 (hself w)
      have hXc : X ∩ cell F w = cell F w := Set.inter_eq_right.mpr hA.2
      simp only [hA, hwX, ↓reduceIte]
      rw [hXc]
      have hgc : IntegrableOn g (cell F w) μ := hg.mono_set hA.2
      have hconst : g w * μ.real F = ∫ _ in cell F w, g w ∂μ := by
        rw [setIntegral_const, measureReal_cell, Complex.real_smul, mul_comm]
      rw [hconst, ← integral_sub (integrableOn_const (hcfin w).ne) hgc]
      calc ‖∫ y in cell F w, (g w - g y) ∂μ‖ ≤ K * μ.real (cell F w) :=
            norm_setIntegral_le_of_norm_le_const (hcfin w) fun y hy ↦
              hK w hwX y (hA.2 hy) hy
        _ = K * μ.real F := by rw [measureReal_cell]
    · simp only [hA, ↓reduceIte]
      have h1 : ‖(if w ∈ X then g w * μ.real F else 0)‖ ≤ M * μ.real F := by
        split_ifs with hwX
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
          exact mul_le_mul_of_nonneg_right (hM w hwX) hκ
        · simpa using mul_nonneg hM0 hκ
      have h2 : ‖∫ y in X ∩ cell F w, g y ∂μ‖ ≤ M * μ.real F := by
        calc ‖∫ y in X ∩ cell F w, g y ∂μ‖ ≤ M * μ.real (X ∩ cell F w) :=
              norm_setIntegral_le_of_norm_le_const
                ((measure_mono Set.inter_subset_right).trans_lt (hcfin w))
                fun y hy ↦ hM y hy.1
          _ ≤ M * μ.real F := by
              rw [← measureReal_cell (μ := μ) F w]
              exact mul_le_mul_of_nonneg_left
                (measureReal_mono Set.inter_subset_right (hcfin w).ne) hM0
      calc _ ≤ ‖(if w ∈ X then g w * μ.real F else 0)‖ + ‖∫ y in X ∩ cell F w, g y ∂μ‖ :=
            norm_sub_le _ _
        _ ≤ 2 * M * μ.real F := by linarith
  -- count the two kinds of cells
  have hcardA : ((Bs.filter (· ∈ A)).card : ℝ) ≤ (X ∩ Λ).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun w hw ↦ ?_) hSfin)
    have hw' := Finset.mem_filter.mp hw
    exact ⟨hw'.2.2 (hself w), hw'.2.1⟩
  have hcardB : ((Bs.filter (· ∉ A)).card : ℝ) ≤ ((frontier X + -F) ∩ Λ).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun w hw ↦ ?_) hbadfin)
    have hw' := Finset.mem_filter.mp hw
    have hwB := hBfin.mem_toFinset.mp hw'.1
    exact mem_frontier_add_neg_of_cell hFpc hwB.1 hwB.2 fun h ↦ hw'.2 ⟨hwB.1, h⟩
  rw [hsum, hint, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ w ∈ Bs, ‖(if w ∈ X then g w * μ.real F else 0) - ∫ y in X ∩ cell F w, g y ∂μ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ w ∈ Bs, (if w ∈ A then K * μ.real F else 2 * M * μ.real F) :=
        Finset.sum_le_sum hterm
    _ = (Bs.filter (· ∈ A)).card * (K * μ.real F) +
          (Bs.filter (· ∉ A)).card * (2 * M * μ.real F) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (X ∩ Λ).ncard * (K * μ.real F) +
          ((frontier X + -F) ∩ Λ).ncard * (2 * M * μ.real F) := by
        gcongr
    _ = _ := by ring

end Squeeze

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem pow_mul_inv_le {c : ℝ} (hc : 1 ≤ c) (n : ℕ) : c ^ n * c⁻¹ ≤ c ^ (n - 1) := by
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc).ne'
  rcases n with _ | n
  · simpa using inv_le_one_of_one_le₀ hc
  · rw [pow_succ, mul_inv_cancel_right₀ hc0, Nat.add_sub_cancel]

omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L] in
/-- The points of a coset `ξ +ᵥ L` in a bounded set are finitely many. -/
theorem finite_inter_vadd (ξ : E) {B : Set E} (hB : IsBounded B) :
    (B ∩ (ξ +ᵥ (L : Set E))).Finite := by
  refine ((L.toAddSubgroup.finite_inter (hB.vadd (-ξ))).image (ξ +ᵥ ·)).subset ?_
  rintro x ⟨hxB, l, hl, rfl⟩
  refine ⟨l, ⟨?_, hl⟩, rfl⟩
  exact ⟨ξ +ᵥ l, hxB, by simp [vadd_eq_add]⟩

/-- **Weighted lattice points of a coset in a dilated body.** For a bounded measurable `D` with
Lipschitz-parametrizable frontier and a continuous weight `P`, homogeneous of degree `d` and
Lipschitz on `D`, the weighted count of the points of any coset `ξ +ᵥ L` in `c • D` is
`c ^ (n + d) ∫_D P / covol L` up to `A c ^ (n - 1) c ^ d`, uniformly in `ξ` and `c ≥ 1`. -/
theorem exists_norm_finsum_smul_inter_vadd_sub_le {D : Set E} (hDb : IsBounded D)
    (hDm : MeasurableSet D)
    (hDfr : TauCeti.IsLipschitzParametrizable (finrank ℝ E - 1) (frontier D))
    {P : E → ℂ} {d : ℕ} (hPc : Continuous P) {Lp : NNReal} (hPl : LipschitzOnWith Lp P D)
    (hPh : ∀ c : ℝ, 0 < c → ∀ y, P (c • y) = (c : ℂ) ^ d * P y) :
    ∃ A ≥ (0 : ℝ), ∀ (ξ : E) (c : ℝ), 1 ≤ c →
      ‖(∑ᶠ v ∈ (c • D) ∩ (ξ +ᵥ (L : Set E)), P v) -
          (c : ℂ) ^ (finrank ℝ E + d) * (∫ y in D, P y ∂μ) / ZLattice.covolume L μ‖ ≤
        A * c ^ (finrank ℝ E - 1) * c ^ d := by
  classical
  set n := finrank ℝ E
  -- the fundamental domain of `L`, as in Tau Ceti's count
  let b := Module.Free.chooseBasis ℤ L
  set β := b.ofZLatticeBasis ℝ L with hβ
  set F := ZSpan.fundamentalDomain β with hF
  have hmem : ∀ w : E, w ∈ (L : Set E) ↔ w ∈ Submodule.span ℤ (Set.range β) := fun w ↦ by
    rw [hβ, b.ofZLatticeBasis_span ℝ]
    exact Iff.rfl
  have hF₀ : (0 : E) ∈ F := by simp [hF, ZSpan.mem_fundamentalDomain]
  have hFpc : IsPreconnected F := (ZSpan.convex_fundamentalDomain β).isPreconnected
  have hFb : IsBounded F := ZSpan.fundamentalDomain_isBounded β
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet β
  have hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F →
      w₁ = w₂ := fun _ w₁ h₁ w₂ h₂ k₁ k₂ ↦
    ZSpan.eq_of_sub_mem_fundamentalDomain β ((hmem w₁).mp h₁) ((hmem w₂).mp h₂) k₁ k₂
  have hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F := fun x ↦
    ⟨(ZSpan.floor β x : E), (hmem _).mpr (ZSpan.floor β x).property,
      ZSpan.fract_mem_fundamentalDomain β x⟩
  have hcov : ZLattice.covolume L μ = μ.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)
  have hκ : 0 < μ.real F := hcov ▸ ZLattice.covolume_pos L μ
  -- the constants: unweighted count, boundary count, size of `F`, size of `P` on `D`
  obtain ⟨A₁, hA₁0, hA₁⟩ :=
    TauCeti.exists_abs_ncard_smul_inter_vadd_sub_le (μ := μ) (L := L) hDb hDfr
  obtain ⟨A₂, hA₂0, hA₂⟩ := hDfr.exists_ncard_smul_add_inter_le L.toAddSubgroup
    (isBounded_add hFb hFb.neg)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hFb
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 hF₀)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (hDb.isCompact_closure.image_of_continuousOn hPc.continuousOn).isBounded
  set Mp := max M 0
  have hMD : ∀ y ∈ D, ‖P y‖ ≤ Mp := fun y hy ↦
    (hM _ ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _)
  have hMp : 0 ≤ Mp := le_max_right _ _
  have hvol0 : 0 ≤ μ.real D / ZLattice.covolume L μ :=
    div_nonneg measureReal_nonneg (ZLattice.covolume_pos L μ).le
  refine ⟨(μ.real D / ZLattice.covolume L μ + A₁) * Lp * R + 2 * Mp * A₂, by positivity,
    fun ξ c hc ↦ ?_⟩
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  set Λ : Set E := ξ +ᵥ (L : Set E)
  -- the coset is tiled by the cells of `F`
  have hΛ : ∀ B : Set E, IsBounded B → (B ∩ Λ).Finite := fun B hB ↦ finite_inter_vadd ξ hB
  have hmemΛ : ∀ w, w ∈ Λ ↔ w - ξ ∈ (L : Set E) := fun w ↦ by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  have hFuΛ : ∀ x : E, ∀ w₁ ∈ Λ, ∀ w₂ ∈ Λ, x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂ := by
    intro x w₁ h₁ w₂ h₂ k₁ k₂
    have := hFu (x - ξ) _ ((hmemΛ w₁).mp h₁) _ ((hmemΛ w₂).mp h₂)
      (by rwa [sub_sub_sub_cancel_right]) (by rwa [sub_sub_sub_cancel_right])
    simpa using this
  have hFeΛ : ∀ x : E, ∃ w ∈ Λ, x - w ∈ F := fun x ↦ by
    obtain ⟨l, hl, hxl⟩ := hFe (x - ξ)
    exact ⟨ξ + l, (hmemΛ _).mpr (by simpa using hl), by rw [← sub_sub]; exact hxl⟩
  -- the body `c • D` and the weight on it
  have hXb : IsBounded (c • D) := hDb.smul₀ c
  have hXm : MeasurableSet (c • D) := hDm.const_smul₀ c
  have hPi : IntegrableOn P (c • D) μ :=
    (hPc.continuousOn.integrableOn_compact hXb.isCompact_closure).mono_set subset_closure
  have hPM : ∀ y ∈ c • D, ‖P y‖ ≤ c ^ d * Mp := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hPh c hc0, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    exact mul_le_mul_of_nonneg_left (hMD z hz) (by positivity)
  have hPK : ∀ v ∈ c • D, ∀ y ∈ c • D, y - v ∈ F → ‖P v - P y‖ ≤ c ^ d * (Lp * R * c⁻¹) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hF'
    rw [hPh c hc0, hPh c hc0, ← mul_sub, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc0.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdist : ‖a - a'‖ ≤ R * c⁻¹ := by
      have h := hR _ hF'
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le, norm_sub_rev] at h
      rw [le_mul_inv_iff₀ hc0, mul_comm]
      exact h
    calc ‖P a - P a'‖ = dist (P a) (P a') := (dist_eq_norm _ _).symm
      _ ≤ Lp * dist a a' := hPl.dist_le_mul a ha a' ha'
      _ = Lp * ‖a - a'‖ := by rw [dist_eq_norm]
      _ ≤ Lp * (R * c⁻¹) := mul_le_mul_of_nonneg_left hdist Lp.2
      _ = Lp * R * c⁻¹ := by ring
  have hkey := norm_finsum_mul_sub_integral_le (μ := μ) hF₀ hFpc hFb hFm hΛ hFuΛ hFeΛ hXb hXm
    hPi (by positivity) (by positivity) hPM hPK
  -- the main term: `∫_{cD} P = c ^ (n + d) ∫_D P`
  have hmain : ∫ y in c • D, P y ∂μ = (c : ℂ) ^ (n + d) * ∫ y in D, P y ∂μ := by
    have h := Measure.setIntegral_comp_smul_of_pos μ P D hc0
    simp_rw [hPh c hc0] at h
    rw [integral_const_mul] at h
    have hn : (c ^ n : ℝ) ≠ 0 := pow_ne_zero _ hc0.ne'
    calc ∫ y in c • D, P y ∂μ = (c ^ n : ℝ) • ((c ^ n : ℝ)⁻¹ • ∫ y in c • D, P y ∂μ) := by
          rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      _ = (c ^ n : ℝ) • ((c : ℂ) ^ d * ∫ y in D, P y ∂μ) := by rw [← h]
      _ = (c : ℂ) ^ (n + d) * ∫ y in D, P y ∂μ := by
          rw [Complex.real_smul, pow_add]
          push_cast
          ring
  -- the count of points: `#(cD ∩ Λ) ≤ (vol D / covol + A₁) c ^ n`
  have hcount : (((c • D) ∩ Λ).ncard : ℝ) ≤
      μ.real D / ZLattice.covolume L μ * c ^ n + A₁ * c ^ (n - 1) := by
    have := hA₁ ξ c hc
    rw [abs_le] at this
    linarith [this.2]
  -- the boundary cells: translate the coset into `L` by a representative in `F`
  have hbad : (((frontier (c • D) + -F) ∩ Λ).ncard : ℝ) ≤ A₂ * c ^ (n - 1) := by
    obtain ⟨w, hwL, hvF⟩ := hFe (-ξ)
    set v : E := -ξ - w
    refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn (fun x ↦ v + x) ?_
      (fun x _ y _ h ↦ add_left_cancel h) ?_)) (hA₂ c hc)
    · rintro x ⟨⟨s, hs, f, hf, rfl⟩, hxΛ⟩
      refine ⟨⟨s, by rwa [TauCeti.frontier_smul₀ hc0.ne'] at hs, v + f, ⟨v, hvF, f, hf, rfl⟩,
        add_left_comm s v f⟩, ?_⟩
      have h1 := (hmemΛ _).mp hxΛ
      have h2 : v + (s + f) = (s + f - ξ) - w := by simp only [v]; abel
      rw [h2]
      exact L.sub_mem h1 hwL
    · exact L.toAddSubgroup.finite_inter (isBounded_add
        ((hDb.closure.subset frontier_subset_closure).smul₀ c) (isBounded_add hFb hFb.neg))
  -- assemble: divide the squeeze by `vol F = covol L`
  rw [hmain, ← hcov] at hkey
  rw [← hcov] at hκ
  have hdiv : (∑ᶠ v ∈ c • D ∩ Λ, P v) - (c : ℂ) ^ (n + d) * (∫ y in D, P y ∂μ) /
      (ZLattice.covolume L μ : ℂ) = ((∑ᶠ v ∈ c • D ∩ Λ, P v) * (ZLattice.covolume L μ : ℂ) -
        (c : ℂ) ^ (n + d) * ∫ y in D, P y ∂μ) / (ZLattice.covolume L μ : ℂ) := by
    have : (ZLattice.covolume L μ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    field_simp
  rw [hdiv, norm_div, Complex.norm_real, Real.norm_of_nonneg hκ.le, div_le_iff₀ hκ]
  refine hkey.trans (mul_le_mul_of_nonneg_right ?_ hκ.le)
  have e1 : c ^ n * c⁻¹ ≤ c ^ (n - 1) := pow_mul_inv_le hc n
  have e2 : c ^ (n - 1) * c⁻¹ ≤ c ^ (n - 1) :=
    mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hc)
  have hcn : 0 ≤ c ^ (n - 1) := by positivity
  have hcd : 0 ≤ c ^ d := by positivity
  calc (((c • D) ∩ Λ).ncard : ℝ) * (c ^ d * (Lp * R * c⁻¹)) +
        2 * (c ^ d * Mp) * ((frontier (c • D) + -F) ∩ Λ).ncard
      ≤ (μ.real D / ZLattice.covolume L μ * c ^ n + A₁ * c ^ (n - 1)) *
          (c ^ d * (Lp * R * c⁻¹)) + 2 * (c ^ d * Mp) * (A₂ * c ^ (n - 1)) := by
        gcongr
    _ = c ^ d * (Lp * R) * (μ.real D / ZLattice.covolume L μ * (c ^ n * c⁻¹) +
          A₁ * (c ^ (n - 1) * c⁻¹)) + 2 * Mp * A₂ * (c ^ (n - 1) * c ^ d) := by ring
    _ ≤ c ^ d * (Lp * R) * (μ.real D / ZLattice.covolume L μ * c ^ (n - 1) +
          A₁ * c ^ (n - 1)) + 2 * Mp * A₂ * (c ^ (n - 1) * c ^ d) := by
        gcongr
    _ = ((μ.real D / ZLattice.covolume L μ + A₁) * Lp * R + 2 * Mp * A₂) *
          c ^ (n - 1) * c ^ d := by ring

/-- **Mean zero.** When `∫_D P = 0` the weighted count of every coset in `c • D` is
`O(c ^ (n - 1) c ^ d)`, uniformly in the coset. -/
theorem exists_norm_finsum_smul_inter_vadd_le_of_integral_eq_zero {D : Set E}
    (hDb : IsBounded D) (hDm : MeasurableSet D)
    (hDfr : TauCeti.IsLipschitzParametrizable (finrank ℝ E - 1) (frontier D))
    {P : E → ℂ} {d : ℕ} (hPc : Continuous P) {Lp : NNReal} (hPl : LipschitzOnWith Lp P D)
    (hPh : ∀ c : ℝ, 0 < c → ∀ y, P (c • y) = (c : ℂ) ^ d * P y)
    (hP0 : ∫ y in D, P y ∂μ = 0) :
    ∃ A ≥ (0 : ℝ), ∀ (ξ : E) (c : ℝ), 1 ≤ c →
      ‖∑ᶠ v ∈ (c • D) ∩ (ξ +ᵥ (L : Set E)), P v‖ ≤ A * c ^ (finrank ℝ E - 1) * c ^ d := by
  obtain ⟨A, hA0, hA⟩ :=
    exists_norm_finsum_smul_inter_vadd_sub_le (μ := μ) (L := L) hDb hDm hDfr hPc hPl hPh
  exact ⟨A, hA0, fun ξ c hc ↦ by simpa [hP0] using hA ξ c hc⟩

end Lattice

end TauTrack.HodgeRho.WeightedCount
