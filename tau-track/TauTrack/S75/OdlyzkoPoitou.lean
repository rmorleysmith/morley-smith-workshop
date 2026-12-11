module

public import TauTrack.S75.BarnerRealSpace
public import TauTrack.S75.SechPositivity
public import TauCeti.NumberTheory.NumberField.Discriminant.Tower
public import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
import TauCeti.NumberTheory.NumberField.AlgEquiv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Odlyzko–Poitou discriminant lower bounds and finiteness of Hilbert class field towers (S81)

Applying the unconditional real-space Barner–Weil explicit formula for Dedekind zeta functions
(`TauTrack.S75.dedekind_odlyzko_master_ineq`) to the two smooth test families built in
`TauTrack/S75/SechPositivity.lean`:

* **Unconditional family** `odlyzkoKernel T x = odlyzkoBump T x / cosh(x / 2)`: by the `sech`
  Fourier transform and Fubini (`re_bilatFourier_odlyzkoKernel_nonneg`), `Re ĝ(ρ) ≥ 0` on the
  entire open critical strip `0 < Re ρ < 1` with **no Riemann Hypothesis assumed**. Letting
  `T → ∞` yields the **Odlyzko–Poitou (1975/1977) asymptotic discriminant lower bound**:
  for every `ε > 0`, there exists `C : ℝ` such that every number field `K` of signature
  `(r₁, r₂)` satisfies
  `r₁ (log(4π) + γ + 1 − ε) + 2 r₂ (log(4π) + γ − ε) − C ≤ log |d_K|`,
  i.e., root discriminant asymptotically at least
  `(4π e^{1 + γ})^{r₁/n} (4π e^γ)^{2r₂/n} ≈ 60.84^{r₁/n} · 22.38^{2r₂/n}`.
* **Conditional ERH family** `odlyzkoBump T x`: under `DedekindERH K`, `Re ĝ(ρ) ≥ 0` on
  `Re ρ = 1/2`. Letting `T → ∞` yields the **Odlyzko–Serre (1975/1977) ERH discriminant bound**:
  `r₁ (log(8π) + γ + π/2 − ε) + 2 r₂ (log(8π) + γ − ε) − C ≤ log |d_K|`,
  i.e., root discriminant asymptotically at least
  `(8π e^{γ + π/2})^{r₁/n} (8π e^γ)^{2r₂/n} ≈ 215.33^{r₁/n} · 44.76^{2r₂/n}`.
* **Degree bounds and finiteness of unramified / Hilbert class field towers**: since an extension
  `L / K` unramified at all finite primes has `differentIdeal (𝓞 K) (𝓞 L) = ⊤`, hence
  `rootDiscr L = rootDiscr K`, any number field `K` with `rootDiscr K < 4π e^γ` (in particular
  `rootDiscr K ≤ 20`, or totally real with `rootDiscr K < 4π e^{1 + γ}`, in particular `≤ 55`)
  admits a uniform degree bound on all everywhere-unramified extensions, so its Hilbert class
  field tower terminates in finitely many steps at a number field of class number `1`
  (`hilbertTower_terminates_of_rootDiscr_lt`,
  `hilbertTower_terminates_of_isTotallyReal_of_rootDiscr_lt`, and ERH sharpenings).

## References

* A. M. Odlyzko, *Some analytic estimates of class numbers and discriminants*,
  Invent. Math. 29 (1975), 275–286, doi:10.1007/BF01389854.
* A. M. Odlyzko, *Lower bounds for discriminants of number fields*,
  Acta Arith. 29 (1976), 275–297, doi:10.4064/aa-29-3-275-297.
* G. Poitou, *Minorations de discriminants (d'après A. M. Odlyzko)*,
  Séminaire Bourbaki 1975/76, Exp. 479, LNM 567 (1977), 136–153, doi:10.1007/BFb0089808.
-/

@[expose] public section

namespace TauTrack.S75

open Complex Filter MeasureTheory Module NumberField NumberField.InfinitePlace Real Set
  TauCeti TauCeti.LFunctions TauCeti.NumberField TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields IsDedekindDomain
open scoped Topology ContDiff

/-! ### Asymptotic Odlyzko constants -/

/-- Unconditional Odlyzko–Poitou logarithmic constant per real place:
`log(4π) + γ + 1 = log(4π e^{1 + γ}) ≈ 4.1082`. -/
noncomputable def odlyzkoRealLogConst : ℝ :=
  Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + 1

/-- Unconditional Odlyzko–Poitou logarithmic constant per half complex place (`2 r₂` weight):
`log(4π) + γ = log(4π e^γ) ≈ 3.1082`. -/
noncomputable def odlyzkoComplexLogConst : ℝ :=
  Real.log (4 * Real.pi) + Real.eulerMascheroniConstant

/-- Unconditional Odlyzko–Poitou root-discriminant constant for totally real fields:
`4π e^{1 + γ} ≈ 60.8395`. -/
noncomputable def odlyzkoRealConst : ℝ :=
  4 * Real.pi * Real.exp (Real.eulerMascheroniConstant + 1)

/-- Unconditional Odlyzko–Poitou signature-free root-discriminant constant:
`4π e^γ ≈ 22.3816`. -/
noncomputable def odlyzkoComplexConst : ℝ :=
  4 * Real.pi * Real.exp Real.eulerMascheroniConstant

/-- ERH Odlyzko–Serre logarithmic constant per real place:
`log(8π) + γ + π/2 = log(8π e^{γ + π/2}) ≈ 5.3722`. -/
noncomputable def odlyzkoERHRealLogConst : ℝ :=
  Real.log (8 * Real.pi) + Real.eulerMascheroniConstant + Real.pi / 2

/-- ERH Odlyzko–Serre logarithmic constant per half complex place (`2 r₂` weight):
`log(8π) + γ = log(8π e^γ) ≈ 3.8014`. -/
noncomputable def odlyzkoERHComplexLogConst : ℝ :=
  Real.log (8 * Real.pi) + Real.eulerMascheroniConstant

/-- ERH Odlyzko–Serre root-discriminant constant for totally real fields:
`8π e^{γ + π/2} ≈ 215.332`. -/
noncomputable def odlyzkoERHRealConst : ℝ :=
  8 * Real.pi * Real.exp (Real.eulerMascheroniConstant + Real.pi / 2)

/-- ERH Odlyzko–Serre signature-free root-discriminant constant:
`8π e^γ ≈ 44.7632`. -/
noncomputable def odlyzkoERHComplexConst : ℝ :=
  8 * Real.pi * Real.exp Real.eulerMascheroniConstant

theorem odlyzkoRealConst_pos : 0 < odlyzkoRealConst := by
  unfold odlyzkoRealConst; positivity

theorem odlyzkoComplexConst_pos : 0 < odlyzkoComplexConst := by
  unfold odlyzkoComplexConst; positivity

theorem odlyzkoERHRealConst_pos : 0 < odlyzkoERHRealConst := by
  unfold odlyzkoERHRealConst; positivity

theorem odlyzkoERHComplexConst_pos : 0 < odlyzkoERHComplexConst := by
  unfold odlyzkoERHComplexConst; positivity

theorem log_odlyzkoRealConst : Real.log odlyzkoRealConst = odlyzkoRealLogConst := by
  unfold odlyzkoRealConst odlyzkoRealLogConst
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  ring

theorem log_odlyzkoComplexConst : Real.log odlyzkoComplexConst = odlyzkoComplexLogConst := by
  unfold odlyzkoComplexConst odlyzkoComplexLogConst
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]

theorem log_odlyzkoERHRealConst : Real.log odlyzkoERHRealConst = odlyzkoERHRealLogConst := by
  unfold odlyzkoERHRealConst odlyzkoERHRealLogConst
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  ring

theorem log_odlyzkoERHComplexConst :
    Real.log odlyzkoERHComplexConst = odlyzkoERHComplexLogConst := by
  unfold odlyzkoERHComplexConst odlyzkoERHComplexLogConst
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]

theorem odlyzkoComplexLogConst_le_real : odlyzkoComplexLogConst ≤ odlyzkoRealLogConst := by
  unfold odlyzkoComplexLogConst odlyzkoRealLogConst; linarith

theorem odlyzkoERHComplexLogConst_le_real :
    odlyzkoERHComplexLogConst ≤ odlyzkoERHRealLogConst := by
  unfold odlyzkoERHComplexLogConst odlyzkoERHRealLogConst
  linarith [Real.pi_pos]

/-! ### Explicit numerical lower bounds on the Odlyzko constants -/

private theorem exp_half_gt : (164 / 100 : ℝ) < Real.exp (1 / 2) := by
  have h1 := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 5
  simp [Finset.sum_range_succ, Nat.factorial] at h1
  linarith

private theorem exp_three_halves_gt : (448 / 100 : ℝ) < Real.exp (3 / 2) := by
  have h1 := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  linarith

private theorem exp_two_gt : (738 / 100 : ℝ) < Real.exp 2 := by
  have h1 := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  linarith

/-- Unconditional signature-free Odlyzko constant exceeds `20` (actual value `≈ 22.38`). -/
theorem twenty_lt_odlyzkoComplexConst : (20 : ℝ) < odlyzkoComplexConst := by
  unfold odlyzkoComplexConst
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hexp : (164 / 100 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    exp_half_gt.trans (Real.exp_strictMono Real.one_half_lt_eulerMascheroniConstant)
  nlinarith

/-- Unconditional totally-real Odlyzko constant exceeds `56` (actual value `≈ 60.84`). -/
theorem fiftysix_lt_odlyzkoRealConst : (56 : ℝ) < odlyzkoRealConst := by
  unfold odlyzkoRealConst
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hexp : (448 / 100 : ℝ) < Real.exp (Real.eulerMascheroniConstant + 1) :=
    exp_three_halves_gt.trans
      (Real.exp_strictMono (by linarith [Real.one_half_lt_eulerMascheroniConstant]))
  nlinarith

/-- ERH signature-free Odlyzko–Serre constant exceeds `41` (actual value `≈ 44.76`). -/
theorem fortyone_lt_odlyzkoERHComplexConst : (41 : ℝ) < odlyzkoERHComplexConst := by
  unfold odlyzkoERHComplexConst
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hexp : (164 / 100 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    exp_half_gt.trans (Real.exp_strictMono Real.one_half_lt_eulerMascheroniConstant)
  nlinarith

/-- ERH totally-real Odlyzko–Serre constant exceeds `185` (actual value `≈ 215.33`). -/
theorem oneEightyFive_lt_odlyzkoERHRealConst : (185 : ℝ) < odlyzkoERHRealConst := by
  unfold odlyzkoERHRealConst
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have harg : (2 : ℝ) < Real.eulerMascheroniConstant + Real.pi / 2 := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexp : (738 / 100 : ℝ) < Real.exp (Real.eulerMascheroniConstant + Real.pi / 2) :=
    exp_two_gt.trans (Real.exp_strictMono harg)
  nlinarith

/-! ### Limits of the Barner archimedean functionals on the Odlyzko test families -/

theorem tendsto_barnerArchimedeanReal_odlyzkoKernel :
    Tendsto (fun T : ℝ ↦ barnerArchimedeanReal (odlyzkoKernel T)) atTop
      (𝓝 odlyzkoRealLogConst) := by
  have h0 : ∀ᶠ T : ℝ in atTop,
      barnerArchimedeanReal (odlyzkoKernel T) =
        (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) +
          ∫ t in Ioi (0 : ℝ),
            (Real.exp (t / 2) * (odlyzkoKernel T t + odlyzkoKernel T (-t)) -
              2 * odlyzkoKernel T 0) / (Real.exp t - Real.exp (-t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold barnerArchimedeanReal
    rw [odlyzkoKernel_zero hT, mul_one]
  refine (Tendsto.congr' (h0.mono fun _ h ↦ h.symm)) ?_
  simpa [odlyzkoRealLogConst, add_assoc] using
    tendsto_barnerReal_integral_odlyzkoKernel.const_add
      (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant)

theorem tendsto_barnerArchimedeanComplexReal_odlyzkoKernel :
    Tendsto (fun T : ℝ ↦ barnerArchimedeanComplexReal (odlyzkoKernel T)) atTop
      (𝓝 (2 * odlyzkoComplexLogConst)) := by
  have h0 : ∀ᶠ T : ℝ in atTop,
      barnerArchimedeanComplexReal (odlyzkoKernel T) =
        2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) +
          ∫ t in Ioi (0 : ℝ),
            (odlyzkoKernel T t + odlyzkoKernel T (-t) - 2 * odlyzkoKernel T 0) /
              (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold barnerArchimedeanComplexReal
    rw [odlyzkoKernel_zero hT, mul_one]
  have hlog8 : Real.log (8 * Real.pi) = Real.log 2 + Real.log (4 * Real.pi) := by
    rw [show (8 * Real.pi : ℝ) = 2 * (4 * Real.pi) by ring,
      Real.log_mul two_ne_zero (by positivity)]
  have hlim : 2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) + -(2 * Real.log 2) =
      2 * odlyzkoComplexLogConst := by
    unfold odlyzkoComplexLogConst
    rw [hlog8]
    ring
  refine (Tendsto.congr' (h0.mono fun _ h ↦ h.symm)) ?_
  rw [← hlim]
  exact tendsto_barnerComplex_integral_odlyzkoKernel.const_add _

theorem tendsto_barnerArchimedeanReal_odlyzkoBump :
    Tendsto (fun T : ℝ ↦ barnerArchimedeanReal (odlyzkoBump T)) atTop
      (𝓝 odlyzkoERHRealLogConst) := by
  have h0 : ∀ᶠ T : ℝ in atTop,
      barnerArchimedeanReal (odlyzkoBump T) =
        (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) +
          ∫ t in Ioi (0 : ℝ),
            (Real.exp (t / 2) * (odlyzkoBump T t + odlyzkoBump T (-t)) -
              2 * odlyzkoBump T 0) / (Real.exp t - Real.exp (-t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold barnerArchimedeanReal
    rw [odlyzkoBump_zero hT, mul_one]
  have hlog8 : Real.log (8 * Real.pi) = Real.log 2 + Real.log (4 * Real.pi) := by
    rw [show (8 * Real.pi : ℝ) = 2 * (4 * Real.pi) by ring,
      Real.log_mul two_ne_zero (by positivity)]
  have hlim : (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant) +
      (Real.log 2 + Real.pi / 2) = odlyzkoERHRealLogConst := by
    unfold odlyzkoERHRealLogConst
    rw [hlog8]
    ring
  refine (Tendsto.congr' (h0.mono fun _ h ↦ h.symm)) ?_
  rw [← hlim]
  exact tendsto_barnerReal_integral_odlyzkoBump.const_add _

theorem tendsto_barnerArchimedeanComplexReal_odlyzkoBump :
    Tendsto (fun T : ℝ ↦ barnerArchimedeanComplexReal (odlyzkoBump T)) atTop
      (𝓝 (2 * odlyzkoERHComplexLogConst)) := by
  have h0 : ∀ᶠ T : ℝ in atTop,
      barnerArchimedeanComplexReal (odlyzkoBump T) =
        2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant) +
          ∫ t in Ioi (0 : ℝ),
            (odlyzkoBump T t + odlyzkoBump T (-t) - 2 * odlyzkoBump T 0) /
              (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    unfold barnerArchimedeanComplexReal
    rw [odlyzkoBump_zero hT, mul_one]
  refine (Tendsto.congr' (h0.mono fun _ h ↦ h.symm)) ?_
  simpa [odlyzkoERHComplexLogConst] using
    tendsto_barnerComplex_integral_odlyzkoBump.const_add
      (2 * (Real.log (8 * Real.pi) + Real.eulerMascheroniConstant))

/-! ### Unconditional Odlyzko–Poitou discriminant lower bounds -/

/-- **Unconditional Odlyzko–Poitou (1975/1977) logarithmic discriminant lower bound**:
for every `ε > 0`, there exists a universal constant `C : ℝ` such that every number field `K`
satisfies
`r₁ (log(4π) + γ + 1 − ε) + 2 r₂ (log(4π) + γ − ε) − C ≤ log |d_K|`. -/
theorem odlyzko_poitou_log_discr {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [NumberField K],
      (nrRealPlaces K : ℝ) * (odlyzkoRealLogConst - ε) +
        2 * (nrComplexPlaces K : ℝ) * (odlyzkoComplexLogConst - ε) - C ≤
          Real.log |(discr K : ℝ)| := by
  have hR := (tendsto_barnerArchimedeanReal_odlyzkoKernel.eventually
    (Ioi_mem_nhds (sub_lt_self odlyzkoRealLogConst hε)))
  have hC := (tendsto_barnerArchimedeanComplexReal_odlyzkoKernel.eventually
    (Ioi_mem_nhds (show 2 * (odlyzkoComplexLogConst - ε) < 2 * odlyzkoComplexLogConst by
      linarith)))
  obtain ⟨T, hTpos, hTR, hTC⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hR.and hC)).exists
  refine ⟨(bilatFourier (fun x ↦ (odlyzkoKernel T x : ℂ)) 0 +
      bilatFourier (fun x ↦ (odlyzkoKernel T x : ℂ)) 1).re, fun K _ _ ↦ ?_⟩
  have hmaster := dedekind_odlyzko_master_ineq K
    ((contDiff_odlyzkoKernel hTpos).of_le (by simp))
    (hasCompactSupport_odlyzkoKernel hTpos)
    (odlyzkoKernel_nonneg hTpos)
    (odlyzkoKernel_zero hTpos)
    fun ρ hρ ↦ by
      have hstrip := re_mem_Ioo_of_dedekindXi_eq_zero K hρ
      exact re_bilatFourier_odlyzkoKernel_nonneg hTpos hstrip.1 hstrip.2
  have h1 : (nrRealPlaces K : ℝ) * (odlyzkoRealLogConst - ε) ≤
      (nrRealPlaces K : ℝ) * barnerArchimedeanReal (odlyzkoKernel T) :=
    mul_le_mul_of_nonneg_left hTR.le (Nat.cast_nonneg _)
  have h2 : 2 * (nrComplexPlaces K : ℝ) * (odlyzkoComplexLogConst - ε) ≤
      (nrComplexPlaces K : ℝ) * barnerArchimedeanComplexReal (odlyzkoKernel T) := by
    have := mul_le_mul_of_nonneg_left hTC.le (Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K))
    linarith
  linarith

private theorem log_rootDiscr_eq (K : Type*) [Field K] [NumberField K] :
    Real.log (rootDiscr K) = Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ) := by
  have hd_pos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  rw [rootDiscr_def, Int.cast_abs, Real.log_rpow hd_pos, div_eq_mul_inv, mul_comm]

/-- **Unconditional Odlyzko–Poitou root-discriminant lower bound (signature-dependent)**:
for every `ε > 0`, there exists `C : ℝ` such that every number field `K` of degree `n` satisfies
`exp(−C/n) · (4π e^{1 + γ} e^{−ε})^{r₁/n} · (4π e^γ e^{−ε})^{2r₂/n} ≤ rootDiscr K`. -/
theorem odlyzko_poitou_rootDiscr {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [NumberField K],
      Real.exp (-C / (finrank ℚ K : ℝ)) *
          (odlyzkoRealConst * Real.exp (-ε)) ^ ((nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ)) *
          (odlyzkoComplexConst * Real.exp (-ε)) ^
            ((2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ)) ≤
        rootDiscr K := by
  obtain ⟨C, hC⟩ := odlyzko_poitou_log_discr hε
  refine ⟨C, fun K _ _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hrd_pos : 0 < rootDiscr K := zero_lt_one.trans_le (one_le_rootDiscr K)
  have hR_pos : 0 < odlyzkoRealConst * Real.exp (-ε) :=
    mul_pos odlyzkoRealConst_pos (Real.exp_pos _)
  have hC_pos : 0 < odlyzkoComplexConst * Real.exp (-ε) :=
    mul_pos odlyzkoComplexConst_pos (Real.exp_pos _)
  have hlhs_pos : 0 < Real.exp (-C / (finrank ℚ K : ℝ)) *
      (odlyzkoRealConst * Real.exp (-ε)) ^ ((nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ)) *
      (odlyzkoComplexConst * Real.exp (-ε)) ^
        ((2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ)) :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR_pos _))
      (Real.rpow_pos_of_pos hC_pos _)
  rw [← Real.log_le_log_iff hlhs_pos hrd_pos, log_rootDiscr_eq,
    Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR_pos _)).ne'
      (Real.rpow_pos_of_pos hC_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hR_pos _).ne', Real.log_exp,
    Real.log_rpow hR_pos, Real.log_rpow hC_pos,
    Real.log_mul odlyzkoRealConst_pos.ne' (Real.exp_pos _).ne',
    Real.log_mul odlyzkoComplexConst_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, log_odlyzkoRealConst, log_odlyzkoComplexConst]
  have hbound := hC K
  rw [le_div_iff₀ hn_pos]
  have heq : (-C / (finrank ℚ K : ℝ) +
      (nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ) * (odlyzkoRealLogConst + -ε) +
      (2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ) * (odlyzkoComplexLogConst + -ε)) *
      (finrank ℚ K : ℝ) =
      (nrRealPlaces K : ℝ) * (odlyzkoRealLogConst - ε) +
        2 * (nrComplexPlaces K : ℝ) * (odlyzkoComplexLogConst - ε) - C := by
    field_simp
    ring
  linarith

/-- **Unconditional Odlyzko–Poitou degree bound (signature-free)**: for any threshold
`B < 4π e^γ ≈ 22.38`, there is a uniform upper bound `N` on the degree `[K : ℚ]` of every
number field `K` with `rootDiscr K ≤ B`. -/
theorem exists_finrank_le_of_rootDiscr_lt {B : ℝ} (hB : B < odlyzkoComplexConst) :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K], rootDiscr K ≤ B → finrank ℚ K ≤ N := by
  by_cases hBpos : B ≤ 0
  · refine ⟨0, fun K _ _ hle ↦ ?_⟩
    exfalso
    have h1 : (1 : ℝ) ≤ rootDiscr K := one_le_rootDiscr K
    linarith
  push Not at hBpos
  have hgap : 0 < odlyzkoComplexLogConst - Real.log B := by
    rw [← log_odlyzkoComplexConst, sub_pos]
    exact Real.log_lt_log hBpos hB
  set ε := (odlyzkoComplexLogConst - Real.log B) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := odlyzko_poitou_log_discr hε
  refine ⟨Nat.floor (max C 0 / ε), fun K _ _ hle ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hd_pos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hlogB : Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) * Real.log B := by
    have h1 : Real.log (rootDiscr K) ≤ Real.log B :=
      Real.log_le_log (zero_lt_one.trans_le (one_le_rootDiscr K)) hle
    rw [log_rootDiscr_eq, div_le_iff₀ hn_pos] at h1
    linarith
  have hsig : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) = (finrank ℚ K : ℝ) := by
    exact_mod_cast card_add_two_mul_card_eq_rank K
  have hlow := hC K
  have hmono : (finrank ℚ K : ℝ) * (odlyzkoComplexLogConst - ε) - C ≤
      (nrRealPlaces K : ℝ) * (odlyzkoRealLogConst - ε) +
        2 * (nrComplexPlaces K : ℝ) * (odlyzkoComplexLogConst - ε) - C := by
    rw [← hsig]
    have := mul_le_mul_of_nonneg_left odlyzkoComplexLogConst_le_real
      (Nat.cast_nonneg (α := ℝ) (nrRealPlaces K))
    linarith
  have hlin : (finrank ℚ K : ℝ) * ε ≤ C := by
    have : odlyzkoComplexLogConst - ε - Real.log B = ε := by dsimp [ε]; ring
    nlinarith
  have hfin : (finrank ℚ K : ℝ) ≤ max C 0 / ε := by
    rw [le_div_iff₀ hε]
    exact hlin.trans (le_max_left C 0)
  exact Nat.le_floor hfin

/-- **Unconditional Odlyzko–Poitou degree bound (totally real)**: for any threshold
`B < 4π e^{1 + γ} ≈ 60.84`, there is a uniform upper bound `N` on `[K : ℚ]` over all totally real
number fields `K` with `rootDiscr K ≤ B`. -/
theorem exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt {B : ℝ} (hB : B < odlyzkoRealConst) :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K] [IsTotallyReal K],
      rootDiscr K ≤ B → finrank ℚ K ≤ N := by
  by_cases hBpos : B ≤ 0
  · refine ⟨0, fun K _ _ _ hle ↦ ?_⟩
    exfalso
    linarith [one_le_rootDiscr K]
  push Not at hBpos
  have hgap : 0 < odlyzkoRealLogConst - Real.log B := by
    rw [← log_odlyzkoRealConst, sub_pos]
    exact Real.log_lt_log hBpos hB
  set ε := (odlyzkoRealLogConst - Real.log B) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := odlyzko_poitou_log_discr hε
  refine ⟨Nat.floor (max C 0 / ε), fun K _ _ _ hle ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hd_pos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hlogB : Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) * Real.log B := by
    have h1 : Real.log (rootDiscr K) ≤ Real.log B :=
      Real.log_le_log (zero_lt_one.trans_le (one_le_rootDiscr K)) hle
    rw [log_rootDiscr_eq, div_le_iff₀ hn_pos] at h1
    linarith
  have hr2 : nrComplexPlaces K = 0 := IsTotallyReal.nrComplexPlaces_eq_zero K
  have hr1 : (nrRealPlaces K : ℝ) = (finrank ℚ K : ℝ) := by
    have := card_add_two_mul_card_eq_rank K
    rw [hr2] at this
    exact_mod_cast (by omega : nrRealPlaces K = finrank ℚ K)
  have hlow := hC K
  rw [hr2, hr1] at hlow
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hlow
  have hlin : (finrank ℚ K : ℝ) * ε ≤ C := by
    have : odlyzkoRealLogConst - ε - Real.log B = ε := by dsimp [ε]; ring
    nlinarith
  have hfin : (finrank ℚ K : ℝ) ≤ max C 0 / ε := by
    rw [le_div_iff₀ hε]
    exact hlin.trans (le_max_left C 0)
  exact Nat.le_floor hfin

/-! ### Conditional Odlyzko–Serre discriminant lower bounds under ERH -/

/-- **Conditional Odlyzko–Serre (1975/1977) ERH logarithmic discriminant lower bound**:
for every `ε > 0`, there exists a universal constant `C : ℝ` such that every number field `K`
satisfying `DedekindERH K` satisfies
`r₁ (log(8π) + γ + π/2 − ε) + 2 r₂ (log(8π) + γ − ε) − C ≤ log |d_K|`. -/
theorem odlyzko_serre_log_discr_of_erh {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [NumberField K], DedekindERH K →
      (nrRealPlaces K : ℝ) * (odlyzkoERHRealLogConst - ε) +
        2 * (nrComplexPlaces K : ℝ) * (odlyzkoERHComplexLogConst - ε) - C ≤
          Real.log |(discr K : ℝ)| := by
  have hR := (tendsto_barnerArchimedeanReal_odlyzkoBump.eventually
    (Ioi_mem_nhds (sub_lt_self odlyzkoERHRealLogConst hε)))
  have hC := (tendsto_barnerArchimedeanComplexReal_odlyzkoBump.eventually
    (Ioi_mem_nhds (show 2 * (odlyzkoERHComplexLogConst - ε) < 2 * odlyzkoERHComplexLogConst by
      linarith)))
  obtain ⟨T, hTpos, hTR, hTC⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hR.and hC)).exists
  refine ⟨(bilatFourier (fun x ↦ (odlyzkoBump T x : ℂ)) 0 +
      bilatFourier (fun x ↦ (odlyzkoBump T x : ℂ)) 1).re, fun K _ _ hERH ↦ ?_⟩
  have hmaster := dedekind_odlyzko_master_ineq K
    ((contDiff_odlyzkoBump hTpos).of_le (by simp))
    (hasCompactSupport_odlyzkoBump hTpos)
    (odlyzkoBump_nonneg hTpos)
    (odlyzkoBump_zero hTpos)
    fun ρ hρ ↦ by
      have hre : ρ.re = 1 / 2 := re_eq_half_of_dedekindXi_eq_zero K hERH hρ
      exact re_bilatFourier_realWeilConv_nonneg_of_re_eq_half
        (contDiff_odlyzkoSeed T).continuous (hasCompactSupport_odlyzkoSeed hTpos) hre
  have h1 : (nrRealPlaces K : ℝ) * (odlyzkoERHRealLogConst - ε) ≤
      (nrRealPlaces K : ℝ) * barnerArchimedeanReal (odlyzkoBump T) :=
    mul_le_mul_of_nonneg_left hTR.le (Nat.cast_nonneg _)
  have h2 : 2 * (nrComplexPlaces K : ℝ) * (odlyzkoERHComplexLogConst - ε) ≤
      (nrComplexPlaces K : ℝ) * barnerArchimedeanComplexReal (odlyzkoBump T) := by
    have := mul_le_mul_of_nonneg_left hTC.le (Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K))
    linarith
  linarith

/-- **Conditional Odlyzko–Serre ERH root-discriminant lower bound**:
for every `ε > 0`, there exists `C : ℝ` such that every number field `K` satisfying `DedekindERH K`
has `exp(−C/n) · (8π e^{γ + π/2} e^{−ε})^{r₁/n} · (8π e^γ e^{−ε})^{2r₂/n} ≤ rootDiscr K`. -/
theorem odlyzko_serre_rootDiscr_of_erh {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [NumberField K], DedekindERH K →
      Real.exp (-C / (finrank ℚ K : ℝ)) *
          (odlyzkoERHRealConst * Real.exp (-ε)) ^ ((nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ)) *
          (odlyzkoERHComplexConst * Real.exp (-ε)) ^
            ((2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ)) ≤
        rootDiscr K := by
  obtain ⟨C, hC⟩ := odlyzko_serre_log_discr_of_erh hε
  refine ⟨C, fun K _ _ hERH ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hrd_pos : 0 < rootDiscr K := zero_lt_one.trans_le (one_le_rootDiscr K)
  have hR_pos : 0 < odlyzkoERHRealConst * Real.exp (-ε) :=
    mul_pos odlyzkoERHRealConst_pos (Real.exp_pos _)
  have hC_pos : 0 < odlyzkoERHComplexConst * Real.exp (-ε) :=
    mul_pos odlyzkoERHComplexConst_pos (Real.exp_pos _)
  have hlhs_pos : 0 < Real.exp (-C / (finrank ℚ K : ℝ)) *
      (odlyzkoERHRealConst * Real.exp (-ε)) ^ ((nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ)) *
      (odlyzkoERHComplexConst * Real.exp (-ε)) ^
        ((2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ)) :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR_pos _))
      (Real.rpow_pos_of_pos hC_pos _)
  rw [← Real.log_le_log_iff hlhs_pos hrd_pos, log_rootDiscr_eq,
    Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR_pos _)).ne'
      (Real.rpow_pos_of_pos hC_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hR_pos _).ne', Real.log_exp,
    Real.log_rpow hR_pos, Real.log_rpow hC_pos,
    Real.log_mul odlyzkoERHRealConst_pos.ne' (Real.exp_pos _).ne',
    Real.log_mul odlyzkoERHComplexConst_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, log_odlyzkoERHRealConst, log_odlyzkoERHComplexConst]
  have hbound := hC K hERH
  rw [le_div_iff₀ hn_pos]
  have heq : (-C / (finrank ℚ K : ℝ) +
      (nrRealPlaces K : ℝ) / (finrank ℚ K : ℝ) * (odlyzkoERHRealLogConst + -ε) +
      (2 * nrComplexPlaces K : ℝ) / (finrank ℚ K : ℝ) * (odlyzkoERHComplexLogConst + -ε)) *
      (finrank ℚ K : ℝ) =
      (nrRealPlaces K : ℝ) * (odlyzkoERHRealLogConst - ε) +
        2 * (nrComplexPlaces K : ℝ) * (odlyzkoERHComplexLogConst - ε) - C := by
    field_simp
    ring
  linarith

/-- **ERH Odlyzko–Serre degree bound (signature-free)**: for `B < 8π e^γ ≈ 44.76`, there is a
uniform degree bound `N` over all number fields `K` satisfying `DedekindERH K` and
`rootDiscr K ≤ B`. -/
theorem exists_finrank_le_of_rootDiscr_lt_of_erh {B : ℝ} (hB : B < odlyzkoERHComplexConst) :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K],
      DedekindERH K → rootDiscr K ≤ B → finrank ℚ K ≤ N := by
  by_cases hBpos : B ≤ 0
  · refine ⟨0, fun K _ _ _ hle ↦ ?_⟩
    exfalso; linarith [one_le_rootDiscr K]
  push Not at hBpos
  have hgap : 0 < odlyzkoERHComplexLogConst - Real.log B := by
    rw [← log_odlyzkoERHComplexConst, sub_pos]
    exact Real.log_lt_log hBpos hB
  set ε := (odlyzkoERHComplexLogConst - Real.log B) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := odlyzko_serre_log_discr_of_erh hε
  refine ⟨Nat.floor (max C 0 / ε), fun K _ _ hERH hle ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hd_pos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hlogB : Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) * Real.log B := by
    have h1 : Real.log (rootDiscr K) ≤ Real.log B :=
      Real.log_le_log (zero_lt_one.trans_le (one_le_rootDiscr K)) hle
    rw [log_rootDiscr_eq, div_le_iff₀ hn_pos] at h1
    linarith
  have hsig : (nrRealPlaces K : ℝ) + 2 * (nrComplexPlaces K : ℝ) = (finrank ℚ K : ℝ) := by
    exact_mod_cast card_add_two_mul_card_eq_rank K
  have hlow := hC K hERH
  have hmono : (finrank ℚ K : ℝ) * (odlyzkoERHComplexLogConst - ε) - C ≤
      (nrRealPlaces K : ℝ) * (odlyzkoERHRealLogConst - ε) +
        2 * (nrComplexPlaces K : ℝ) * (odlyzkoERHComplexLogConst - ε) - C := by
    rw [← hsig]
    have := mul_le_mul_of_nonneg_left odlyzkoERHComplexLogConst_le_real
      (Nat.cast_nonneg (α := ℝ) (nrRealPlaces K))
    linarith
  have hlin : (finrank ℚ K : ℝ) * ε ≤ C := by
    have : odlyzkoERHComplexLogConst - ε - Real.log B = ε := by dsimp [ε]; ring
    nlinarith
  have hfin : (finrank ℚ K : ℝ) ≤ max C 0 / ε := by
    rw [le_div_iff₀ hε]
    exact hlin.trans (le_max_left C 0)
  exact Nat.le_floor hfin

/-- **ERH Odlyzko–Serre degree bound (totally real)**: for `B < 8π e^{γ + π/2} ≈ 215.33`, there is
a uniform degree bound `N` over all totally real `K` satisfying `DedekindERH K` and
`rootDiscr K ≤ B`. -/
theorem exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt_of_erh {B : ℝ}
    (hB : B < odlyzkoERHRealConst) :
    ∃ N : ℕ, ∀ (K : Type*) [Field K] [NumberField K] [IsTotallyReal K],
      DedekindERH K → rootDiscr K ≤ B → finrank ℚ K ≤ N := by
  by_cases hBpos : B ≤ 0
  · refine ⟨0, fun K _ _ _ _ hle ↦ ?_⟩
    exfalso; linarith [one_le_rootDiscr K]
  push Not at hBpos
  have hgap : 0 < odlyzkoERHRealLogConst - Real.log B := by
    rw [← log_odlyzkoERHRealConst, sub_pos]
    exact Real.log_lt_log hBpos hB
  set ε := (odlyzkoERHRealLogConst - Real.log B) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := odlyzko_serre_log_discr_of_erh hε
  refine ⟨Nat.floor (max C 0 / ε), fun K _ _ _ hERH hle ↦ ?_⟩
  have hn_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hd_pos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hlogB : Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) * Real.log B := by
    have h1 : Real.log (rootDiscr K) ≤ Real.log B :=
      Real.log_le_log (zero_lt_one.trans_le (one_le_rootDiscr K)) hle
    rw [log_rootDiscr_eq, div_le_iff₀ hn_pos] at h1
    linarith
  have hr2 : nrComplexPlaces K = 0 := IsTotallyReal.nrComplexPlaces_eq_zero K
  have hr1 : (nrRealPlaces K : ℝ) = (finrank ℚ K : ℝ) := by
    have := card_add_two_mul_card_eq_rank K
    rw [hr2] at this
    exact_mod_cast (by omega : nrRealPlaces K = finrank ℚ K)
  have hlow := hC K hERH
  rw [hr2, hr1] at hlow
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hlow
  have hlin : (finrank ℚ K : ℝ) * ε ≤ C := by
    have : odlyzkoERHRealLogConst - ε - Real.log B = ε := by dsimp [ε]; ring
    nlinarith
  have hfin : (finrank ℚ K : ℝ) ≤ max C 0 / ε := by
    rw [le_div_iff₀ hε]
    exact hlin.trans (le_max_left C 0)
  exact Nat.le_floor hfin

/-! ### Unramified extensions and finiteness of Hilbert class field towers -/

/-- If every finite prime of `L` is unramified over `K`, then `differentIdeal (𝓞 K) (𝓞 L) = ⊤`. -/
theorem differentIdeal_eq_top_of_isUnramifiedAt (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (hur : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal (differentIdeal (𝓞 K) (𝓞 L)) hne
  have hPprime : P.IsPrime := hPmax.isPrime
  have hPbot : P ≠ ⊥ := by
    intro hbot
    rw [hbot] at hle
    exact differentIdeal_ne_bot (le_bot_iff.mp hle)
  have hdvd : P ∣ differentIdeal (𝓞 K) (𝓞 L) := Ideal.dvd_iff_le.mpr hle
  have hnotdvd : ¬ P ∣ differentIdeal (𝓞 K) (𝓞 L) :=
    (not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L) (P := P)).mpr (hur ⟨P, hPprime, hPbot⟩)
  exact hnotdvd hdvd

/-- In an extension `L / K` unramified at all finite primes, `rootDiscr L = rootDiscr K`. -/
theorem rootDiscr_eq_of_isUnramifiedAt (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (hur : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    rootDiscr L = rootDiscr K := by
  rw [rootDiscr_eq_mul_rpow_absNorm_differentIdeal K L,
    differentIdeal_eq_top_of_isUnramifiedAt K L hur, Ideal.absNorm_top]
  simp

/-- **Unconditional degree bound on all finite unramified extensions**: if `rootDiscr K < 4π e^γ`,
then every number field `L / K` unramified at all finite primes has `[L : ℚ] ≤ N` for a constant
`N` depending only on `K`. -/
theorem exists_finrank_le_of_unramified_of_rootDiscr_lt (K : Type*) [Field K] [NumberField K]
    (hK : rootDiscr K < odlyzkoComplexConst) :
    ∃ N : ℕ, ∀ (L : Type*) [Field L] [NumberField L] [Algebra K L],
      (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) →
      finrank ℚ L ≤ N := by
  obtain ⟨N, hN⟩ := exists_finrank_le_of_rootDiscr_lt hK
  refine ⟨N, fun L _ _ _ hur ↦ hN L ?_⟩
  rw [rootDiscr_eq_of_isUnramifiedAt K L hur]

/-- **Unconditional degree bound on everywhere-unramified extensions of a totally real field**:
if `K` is totally real and `rootDiscr K < 4π e^{1 + γ}`, then every everywhere-unramified
extension `L / K` has `[L : ℚ] ≤ N` for a constant `N` depending only on `K`. -/
theorem exists_finrank_le_of_unramified_of_isTotallyReal_of_rootDiscr_lt
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : rootDiscr K < odlyzkoRealConst) :
    ∃ N : ℕ, ∀ (L : Type*) [Field L] [NumberField L] [Algebra K L],
      (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) →
      IsUnramifiedAtInfinitePlaces K L →
      finrank ℚ L ≤ N := by
  obtain ⟨N, hN⟩ := exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt hK
  refine ⟨N, fun L _ _ _ hur hinf ↦ ?_⟩
  have : IsTotallyReal L := IsTotallyReal.of_isUnramifiedAtInfinitePlaces (k := K)
  exact hN L (by rw [rootDiscr_eq_of_isUnramifiedAt K L hur])

section HilbertClassFieldTower

variable (K : Type) [Field K] [NumberField K]

/-- Recursive construction of the Hilbert class field tower `K = H₀ ⊆ H₁ ⊆ H₂ ⊆ ⋯` inside
`SeparableClosure K`, carrying the `NumberField` instance at each step. -/
noncomputable def hilbertTowerStep :
    ℕ → {E : IntermediateField K (SeparableClosure K) // NumberField E}
  | 0 => ⟨⊥, NumberField.of_ringEquiv K (⊥ : IntermediateField K (SeparableClosure K))
      (IntermediateField.botEquiv K (SeparableClosure K)).symm.toRingEquiv⟩
  | n + 1 =>
      let ⟨E, hE⟩ := hilbertTowerStep n
      ⟨@hilbertClassFieldOver K _ E _ hE _ _ _,
        @numberField_rayClassFieldOver K _ E _ hE _ _ _ _⟩

/-- The `n`-th layer `H_n` of the Hilbert class field tower of `K` inside `SeparableClosure K`. -/
noncomputable abbrev hilbertTower (n : ℕ) : IntermediateField K (SeparableClosure K) :=
  (hilbertTowerStep K n).1

/-- Each layer of the Hilbert class field tower is a number field. -/
instance numberField_hilbertTower (n : ℕ) : NumberField (hilbertTower K n) :=
  (hilbertTowerStep K n).2

theorem hilbertTower_zero : hilbertTower K 0 = ⊥ := rfl

theorem hilbertTower_succ (n : ℕ) :
    hilbertTower K (n + 1) = hilbertClassFieldOver K (hilbertTower K n) := rfl

theorem hilbertTower_le_succ (n : ℕ) : hilbertTower K n ≤ hilbertTower K (n + 1) := by
  rw [hilbertTower_succ]
  exact le_rayClassFieldOver (hilbertTower K n) (Modulus.one (hilbertTower K n))

theorem hilbertTower_mono : Monotone (hilbertTower K) :=
  monotone_nat_of_le_succ (hilbertTower_le_succ K)

private theorem finrank_hilbertClassFieldOver_rat
    (E : IntermediateField K (SeparableClosure K)) [NumberField E] :
    finrank ℚ (hilbertClassFieldOver K E) = finrank ℚ E * classNumber E := by
  let _ : Algebra E (hilbertClassFieldOver K E) := algebraRayClassFieldOver K (Modulus.one E)
  have _ : IsScalarTower K E (hilbertClassFieldOver K E) :=
    isScalarTower_left_rayClassFieldOver K (Modulus.one E)
  have _ : IsScalarTower E (hilbertClassFieldOver K E) (SeparableClosure K) :=
    isScalarTower_right_rayClassFieldOver K (Modulus.one E)
  have _ : IsScalarTower ℚ E (hilbertClassFieldOver K E) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by
      rw [IsScalarTower.algebraMap_apply ℚ K (hilbertClassFieldOver K E),
        IsScalarTower.algebraMap_apply ℚ K E,
        ← IsScalarTower.algebraMap_apply K E (hilbertClassFieldOver K E)]
  have _ : FiniteDimensional E (hilbertClassFieldOver K E) :=
    Module.Finite.of_restrictScalars_finite ℚ E (hilbertClassFieldOver K E)
  have _ : Module.Free E (hilbertClassFieldOver K E) := Module.Free.of_divisionRing E _
  rw [← Module.finrank_mul_finrank ℚ E (hilbertClassFieldOver K E),
    finrank_hilbertClassFieldOver K E]

theorem finrank_hilbertTower_succ (n : ℕ) :
    finrank ℚ (hilbertTower K (n + 1)) =
      finrank ℚ (hilbertTower K n) * classNumber (hilbertTower K n) :=
  finrank_hilbertClassFieldOver_rat K (hilbertTower K n)

theorem isUnramifiedAt_hilbertTower (n : ℕ) :
    ∀ w : HeightOneSpectrum (𝓞 (hilbertTower K n)), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  induction n with
  | zero =>
    intro w
    let e : K ≃ₐ[K] hilbertTower K 0 := (IntermediateField.botEquiv K (SeparableClosure K)).symm
    have hcomp : (e.toRingEquiv : K →+* hilbertTower K 0).comp (RingEquiv.refl K).toRingHom =
        (algebraMap K (hilbertTower K 0)).comp (RingEquiv.refl K).toRingHom :=
      RingHom.ext fun x ↦ e.commutes x
    have hself : ∀ v : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 K) v.asIdeal :=
      fun _ ↦ inferInstance
    exact (RingEquiv.forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff
      (RingEquiv.refl K) e.toRingEquiv hcomp).mp hself w
  | succ n ih =>
    let L := hilbertTower K n
    change ∀ w : HeightOneSpectrum (𝓞 (hilbertClassFieldOver K L)),
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal
    intro w
    let _ : Algebra L (hilbertClassFieldOver K L) := algebraRayClassFieldOver K (Modulus.one L)
    have _ : IsScalarTower K L (hilbertClassFieldOver K L) :=
      isScalarTower_left_rayClassFieldOver K (Modulus.one L)
    have _ : IsScalarTower L (hilbertClassFieldOver K L) (SeparableClosure K) :=
      isScalarTower_right_rayClassFieldOver K (Modulus.one L)
    exact isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt K L (ih (w.under (𝓞 L)))

theorem isUnramifiedAtInfinitePlaces_hilbertTower (n : ℕ) :
    IsUnramifiedAtInfinitePlaces K (hilbertTower K n) := by
  induction n with
  | zero =>
    let e : K ≃ₐ[K] hilbertTower K 0 := (IntermediateField.botEquiv K (SeparableClosure K)).symm
    have hcomp : (e.toRingEquiv : K →+* hilbertTower K 0).comp (RingEquiv.refl K).toRingHom =
        (algebraMap K (hilbertTower K 0)).comp (RingEquiv.refl K).toRingHom :=
      RingHom.ext fun x ↦ e.commutes x
    exact IsUnramifiedAtInfinitePlaces.of_equiv_equiv (RingEquiv.refl K) e.toRingEquiv hcomp
  | succ n ih =>
    have := ih
    exact isUnramifiedAtInfinitePlaces_hilbertClassFieldOver K (hilbertTower K n)

theorem rootDiscr_hilbertTower (n : ℕ) : rootDiscr (hilbertTower K n) = rootDiscr K :=
  rootDiscr_eq_of_isUnramifiedAt K (hilbertTower K n) (isUnramifiedAt_hilbertTower K n)

private theorem hilbertTower_terminates_of_bdd
    {N : ℕ} (hbdd : ∀ n : ℕ, finrank ℚ (hilbertTower K n) ≤ N) :
    ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → hilbertTower K n = hilbertTower K n₀) ∧
      classNumber (hilbertTower K n₀) = 1 := by
  have hmono : Monotone (fun n ↦ finrank ℚ (hilbertTower K n)) :=
    monotone_nat_of_le_succ fun n ↦ by
      rw [finrank_hilbertTower_succ]
      exact Nat.le_mul_of_pos_right _ (classNumber_pos _)
  have hfin : (Set.range (fun n ↦ finrank ℚ (hilbertTower K n))).Finite :=
    (Set.finite_Iic N).subset (by rintro _ ⟨n, rfl⟩; exact hbdd n)
  obtain ⟨m, ⟨n₀, hn₀⟩, hmax⟩ := hfin.exists_maximal ⟨_, ⟨0, rfl⟩⟩
  dsimp only at hn₀
  have hdeg_eq : ∀ n, n₀ ≤ n → finrank ℚ (hilbertTower K n) = finrank ℚ (hilbertTower K n₀) := by
    intro n hn
    have hle : finrank ℚ (hilbertTower K n₀) ≤ finrank ℚ (hilbertTower K n) := hmono hn
    have hge : finrank ℚ (hilbertTower K n) ≤ finrank ℚ (hilbertTower K n₀) := by
      rw [hn₀]
      exact hmax ⟨n, rfl⟩ (hn₀ ▸ hle)
    omega
  have hclass1 : ∀ n, n₀ ≤ n → classNumber (hilbertTower K n) = 1 := by
    intro n hn
    have h1 := finrank_hilbertTower_succ K n
    rw [hdeg_eq (n + 1) (by omega), hdeg_eq n hn] at h1
    have hpos : 0 < finrank ℚ (hilbertTower K n₀) := finrank_pos
    nlinarith
  have heq_step : ∀ n, n₀ ≤ n → hilbertTower K (n + 1) = hilbertTower K n := by
    intro n hn
    apply le_antisymm _ (hilbertTower_le_succ K n)
    intro x hx
    have hsub : (hilbertTower K n).toSubmodule ≤ (hilbertTower K (n + 1)).toSubmodule :=
      hilbertTower_le_succ K n
    have _ : FiniteDimensional K (hilbertTower K (n + 1)) :=
      Module.Finite.of_restrictScalars_finite ℚ K (hilbertTower K (n + 1))
    have hfeq : finrank K (hilbertTower K n) = finrank K (hilbertTower K (n + 1)) := by
      have h1 := Module.finrank_mul_finrank ℚ K (hilbertTower K n)
      have h2 := Module.finrank_mul_finrank ℚ K (hilbertTower K (n + 1))
      have h3 := hdeg_eq (n + 1) (by omega)
      have h4 := hdeg_eq n hn
      have hpos : 0 < finrank ℚ K := finrank_pos
      nlinarith
    have htop := Submodule.eq_of_le_of_finrank_eq hsub hfeq
    exact (SetLike.ext_iff.mp htop x).mpr hx
  refine ⟨n₀, fun n hn ↦ ?_, hclass1 n₀ le_rfl⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [heq_step k hk, ih]

/-- **Finiteness of the Hilbert class field tower (unconditional, signature-free)**:
any number field `K` with `rootDiscr K < 4π e^γ ≈ 22.38` has a finite Hilbert class field tower
terminating at a number field of class number `1`. -/
theorem hilbertTower_terminates_of_rootDiscr_lt (hK : rootDiscr K < odlyzkoComplexConst) :
    ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → hilbertTower K n = hilbertTower K n₀) ∧
      classNumber (hilbertTower K n₀) = 1 := by
  obtain ⟨N, hN⟩ := exists_finrank_le_of_rootDiscr_lt hK
  exact hilbertTower_terminates_of_bdd K (N := N) fun n ↦
    hN (hilbertTower K n) (by rw [rootDiscr_hilbertTower])

/-- **Finiteness of the Hilbert class field tower (unconditional, totally real)**:
any totally real number field `K` with `rootDiscr K < 4π e^{1 + γ} ≈ 60.84` has a finite Hilbert
class field tower terminating at a number field of class number `1`. -/
theorem hilbertTower_terminates_of_isTotallyReal_of_rootDiscr_lt [IsTotallyReal K]
    (hK : rootDiscr K < odlyzkoRealConst) :
    ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → hilbertTower K n = hilbertTower K n₀) ∧
      classNumber (hilbertTower K n₀) = 1 := by
  obtain ⟨N, hN⟩ := exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt hK
  refine hilbertTower_terminates_of_bdd K (N := N) fun n ↦ ?_
  have : IsUnramifiedAtInfinitePlaces K (hilbertTower K n) :=
    isUnramifiedAtInfinitePlaces_hilbertTower K n
  have : IsTotallyReal (hilbertTower K n) :=
    IsTotallyReal.of_isUnramifiedAtInfinitePlaces (k := K)
  exact hN (hilbertTower K n) (by rw [rootDiscr_hilbertTower])

/-- **Finiteness of the Hilbert class field tower under ERH (signature-free)**:
if `rootDiscr K < 8π e^γ ≈ 44.76` and every layer of the Hilbert class field tower satisfies
`DedekindERH`, then the tower terminates at a number field of class number `1`. -/
theorem hilbertTower_terminates_of_rootDiscr_lt_of_erh (hK : rootDiscr K < odlyzkoERHComplexConst)
    (hERH : ∀ n : ℕ, DedekindERH (hilbertTower K n)) :
    ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → hilbertTower K n = hilbertTower K n₀) ∧
      classNumber (hilbertTower K n₀) = 1 := by
  obtain ⟨N, hN⟩ := exists_finrank_le_of_rootDiscr_lt_of_erh hK
  exact hilbertTower_terminates_of_bdd K (N := N) fun n ↦
    hN (hilbertTower K n) (hERH n) (by rw [rootDiscr_hilbertTower])

/-- **Finiteness of the Hilbert class field tower under ERH (totally real)**:
if `K` is totally real with `rootDiscr K < 8π e^{γ + π/2} ≈ 215.33` and every layer satisfies
`DedekindERH`, then the tower terminates at a number field of class number `1`. -/
theorem hilbertTower_terminates_of_isTotallyReal_of_rootDiscr_lt_of_erh [IsTotallyReal K]
    (hK : rootDiscr K < odlyzkoERHRealConst) (hERH : ∀ n : ℕ, DedekindERH (hilbertTower K n)) :
    ∃ n₀ : ℕ, (∀ n : ℕ, n₀ ≤ n → hilbertTower K n = hilbertTower K n₀) ∧
      classNumber (hilbertTower K n₀) = 1 := by
  obtain ⟨N, hN⟩ := exists_finrank_le_of_isTotallyReal_of_rootDiscr_lt_of_erh hK
  refine hilbertTower_terminates_of_bdd K (N := N) fun n ↦ ?_
  have : IsUnramifiedAtInfinitePlaces K (hilbertTower K n) :=
    isUnramifiedAtInfinitePlaces_hilbertTower K n
  have : IsTotallyReal (hilbertTower K n) :=
    IsTotallyReal.of_isUnramifiedAtInfinitePlaces (k := K)
  exact hN (hilbertTower K n) (hERH n) (by rw [rootDiscr_hilbertTower])

end HilbertClassFieldTower

end TauTrack.S75
