module

public import TauTrack.Braiding.HeatIndex
public import TauTrack.Braiding.JacobiFourOne

/-!
# The heat operator and `E_{6,1}` (S76)

The index-one case of `HeatIndex`. For an index-one expansion `f(τ, z) = Σ d(4n − r²) qⁿ ζʳ` with
the `S`-law of weight `k` (`JacobiFourOne.jacobiOneCoeffs k`), the modified heat operator
`L_k = 8πi∂_τ − ∂_z² + βE₂`, `β = 2π²(2k − 1)/3`, acts on discriminant functions by
`d(N) ↦ −4π²N·d(N) + β Σᵢ cE2(i)·d(N − 4i)` and raises the weight by two. Applied to `E_{4,1}`
(the `E₈` root line) it gives `E_{6,1}`.

* `heatCoef`, `jmul`, `mulCoef_jc`, **`modHeat_jc`**: `HeatIndex.modHeat k 1` on coefficients
  `c(n, r) = d(4n − r²)` is `modHeatCoef k` on `d`.
* **`modHeatCoef_mem`**: `L_k` maps `J_{k,1}` to `J_{k+2,1}`, for every weight `k ∈ ℤ`
  (from `HeatIndex.modHeat_mem`; the discriminant support is preserved).
* **`eSixOne`**: `E_{6,1} = (3/(14π²))·L₄E_{4,1}`, with constant term `1` (`eSixOne_zero`) and
  coefficients `e₆(N) = −(6/7)N·e₄(N) + Σᵢ cE2(i)e₄(N − 4i)` (`eSixOne_apply`):
  `e₆ = 1, −88, −330, −4224, −7524, …` at `N = 0, 3, 4, 7, 8, …`, which is `−132·H(5, N)`
  (`scripts/numerics/e6_heat_operator_cohen.py`, exact, `N ≤ 16`).
* **`jacobiSixOne_eq`**: `J_{6,1} = ℂ·E_{6,1}`.
* **`finrank_jacobiOneCoeffs_even`**: `dim J_{k,1} = dim M_k + dim S_{k+2}` for **every** even
  `k ≥ 4`; `JacobiFourOne` had to exclude `k = 6`.

Classical: Eichler–Zagier, *The theory of Jacobi forms* (1985), §3 (the heat operator `L_m`, the
modified operator with `E₂`, Theorem 3.5) and §2 (`E_{k,1}` coefficients `H(k − 1, N)/ζ(3 − 2k)`,
Cohen) `[memory]`. No novelty is claimed.
-/

@[expose] public section

open Complex
open scoped Real

namespace TauTrack.Braiding.HeatOperator

open Siegel

/-! ## The modified heat operator on coefficient functions -/

section Coefficients

variable {f : ℂ → ℂ → ℂ} {d : ℤ → ℂ}

/-- The heat operator on discriminant functions: `L = 8πi∂_τ − ∂_z²` multiplies
`c(n, r) = d(4n − r²)` by `−4π²(4n − r²)`. -/
noncomputable def heatCoef (d : ℤ → ℂ) (N : ℤ) : ℂ := -(4 * π ^ 2 * N) * d N

/-- Multiplication by `Σ aᵢqⁱ` on discriminant functions: `N ↦ Σᵢ aᵢ d(N − 4i)`. -/
noncomputable def jmul (a : ℕ → ℂ) (d : ℤ → ℂ) (N : ℤ) : ℂ :=
  ∑ i ∈ Finset.range (N.toNat + 1), a i * d (N - 4 * i)

/-- `JacobiMul.mulCoef` (the product of `Σ aᵢqⁱ` with `Σ c(n, r)qⁿζʳ`) on discriminant
functions. -/
theorem mulCoef_jc (hneg : ∀ N < 0, d N = 0) (a : ℕ → ℂ) (n r : ℤ) :
    JacobiMul.mulCoef a (fun n r ↦ jc d n r) n r = jc (jmul a d) n r := by
  unfold JacobiMul.mulCoef jc jmul
  have hg : ∀ i ∈ Finset.range (n.toNat + 1),
      a i * d (4 * (n - i) - r ^ 2) = a i * d (4 * n - r ^ 2 - 4 * i) := fun i _ ↦ by
    congr 2; ring
  rw [Finset.sum_congr rfl hg]
  have hr := sq_nonneg r
  set g : ℕ → ℂ := fun i ↦ a i * d (4 * n - r ^ 2 - 4 * i)
  have e1 := Finset.sum_subset (f := g)
    (Finset.range_subset_range.mpr
      (show n.toNat + 1 ≤ n.toNat + (4 * n - r ^ 2).toNat + 1 by omega)) fun i _ hni ↦ by
        rw [Finset.mem_range, not_lt] at hni
        simp only [g]
        rw [hneg _ (by omega), mul_zero]
  have e2 := Finset.sum_subset (f := g)
    (Finset.range_subset_range.mpr
      (show (4 * n - r ^ 2).toNat + 1 ≤ n.toNat + (4 * n - r ^ 2).toNat + 1 by omega))
      fun i _ hni ↦ by
        rw [Finset.mem_range, not_lt] at hni
        simp only [g]
        rw [hneg _ (by omega), mul_zero]
  exact e1.trans e2.symm

theorem jmul_neg (hneg : ∀ N < 0, d N = 0) (a : ℕ → ℂ) {N : ℤ} (hN : N < 0) :
    jmul a d N = 0 := by
  unfold jmul
  rw [show N.toNat = 0 by omega]
  simp [hneg N hN]

theorem discSupported_jmul (h4 : DiscSupported d) (a : ℕ → ℂ) : DiscSupported (jmul a d) := by
  intro N hN
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [h4 _ (by omega), mul_zero]

theorem jmul_zero (a : ℕ → ℂ) (d : ℤ → ℂ) : jmul a d 0 = a 0 * d 0 := by
  simp [jmul]

/-- The modified heat operator `L_k = 8πi∂_τ − ∂_z² + βE₂` on discriminant functions,
`β = HeatIndex.heatBeta k 1 = 2π²(2k − 1)/3`. -/
noncomputable def modHeatCoef (k : ℤ) (d : ℤ → ℂ) : ℤ → ℂ :=
  heatCoef d + HeatIndex.heatBeta k 1 • jmul S56.cE2 d

theorem modHeatCoef_zero (k : ℤ) (d : ℤ → ℂ) :
    modHeatCoef k d 0 = HeatIndex.heatBeta k 1 * d 0 := by
  simp [modHeatCoef, heatCoef, jmul_zero, S56.cE2]

/-- **`HeatIndex.modHeat k 1` on discriminant functions** is `modHeatCoef k`. -/
theorem modHeat_jc (hneg : ∀ N < 0, d N = 0) (k : ℤ) (n r : ℤ) :
    HeatIndex.modHeat k 1 (fun n r ↦ jc d n r) n r = jc (modHeatCoef k d) n r := by
  simp only [HeatIndex.modHeat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulCoef_jc hneg]
  simp only [HeatIndex.heatC, jc, modHeatCoef, heatCoef, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

end Coefficients

/-- **`L_k` maps `J_{k,1}` to `J_{k+2,1}`** (`HeatIndex.modHeat_mem` at index one): the
`E₂`-correction cancels the anomaly `4πi(2k − 1)/τ` of the heat operator. -/
theorem modHeatCoef_mem {k : ℤ} {d : ℤ → ℂ} (hd : d ∈ JacobiFourOne.jacobiOneCoeffs k) :
    modHeatCoef k d ∈ JacobiFourOne.jacobiOneCoeffs (k + 2) := by
  obtain ⟨hneg, h4, f, hexp, hS⟩ := hd
  have hc : (fun n r ↦ jc d n r) ∈ HeatIndex.sLawCoeffs k 1 :=
    ⟨fun n r hn ↦ hneg _ (by nlinarith [sq_nonneg r]), f, hexp,
      fun τ hτ z ↦ by rw [mul_one]; exact hS τ hτ z⟩
  obtain ⟨-, g, hg, hgS⟩ := HeatIndex.modHeat_mem hc
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_, g, fun τ hτ z ↦ ?_, fun τ hτ z ↦ ?_⟩
  · simp [modHeatCoef, heatCoef, hneg N hN, jmul_neg hneg _ hN]
  · simp [modHeatCoef, heatCoef, h4 N hN, discSupported_jmul h4 _ N hN]
  · convert hg τ hτ z using 2 with nr
    rw [modHeat_jc hneg]
  · have := hgS τ hτ z
    rw [mul_one] at this
    exact this

/-! ## `E_{6,1}` and `dim J_{k,1}` for every even `k ≥ 4` -/

section SixOne

open LatticeJacobi JacobiFourOne

/-- The discriminant function of `E_{4,1}` (the `E₈` root line; `JacobiFourOne`). -/
noncomputable def eFourOne : ℤ → ℂ :=
  indexOneC fun n r ↦ (lineCoef e8 exists_root_e8.choose n r : ℂ)

theorem eFourOne_mem : eFourOne ∈ jacobiOneCoeffs 4 := by
  obtain ⟨hα, h2⟩ := exists_root_e8.choose_spec
  exact indexOneC_mem_jacobiOneCoeffs (e8LineJacobi hα (m := 1) (by rw [h2]; norm_num))
    fun τ hτ z ↦ hasSum_e8Line hα hτ z

theorem eFourOne_zero : eFourOne 0 = 1 := by
  rw [eFourOne, JacobiMul.indexOneC_zero, lineCoef_e8_zero_zero exists_root_e8.choose_spec.1]
  simp

/-- **`E_{6,1} = (3/(14π²))·(L + (14π²/3)E₂)E_{4,1}`**, on discriminant functions. -/
noncomputable def eSixOne : ℤ → ℂ := (3 / (14 * π ^ 2) : ℂ) • modHeatCoef 4 eFourOne

theorem eSixOne_mem : eSixOne ∈ jacobiOneCoeffs 6 := by
  have h := modHeatCoef_mem eFourOne_mem
  rw [show (4 : ℤ) + 2 = 6 by norm_num] at h
  exact (jacobiOneCoeffs 6).smul_mem _ h

theorem eSixOne_zero : eSixOne 0 = 1 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [eSixOne, Pi.smul_apply, modHeatCoef_zero, eFourOne_zero, HeatIndex.heatBeta, smul_eq_mul]
  field_simp
  norm_num

/-- **The coefficients of `E_{6,1}`**: `e₆(N) = −(6/7)·N·e₄(N) + Σᵢ cE2(i)·e₄(N − 4i)`, with
`E₂ = Σ cE2(i)qⁱ = 1 − 24Σσ(i)qⁱ`. -/
theorem eSixOne_apply (N : ℤ) :
    eSixOne N = -(6 / 7 * N) * eFourOne N + jmul S56.cE2 eFourOne N := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [eSixOne, modHeatCoef, heatCoef, HeatIndex.heatBeta, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  field_simp
  ring

/-- **`J_{6,1} = ℂ·E_{6,1}`**: `dim M₆ + dim S₈ = 1`. -/
theorem jacobiSixOne_eq {d : ℤ → ℂ} (hd : d ∈ jacobiOneCoeffs 6) : d = d 0 • eSixOne := by
  have hc := sub_smul_mem_jacobiCuspCoeffs hd eSixOne_mem eSixOne_zero
  have : FiniteDimensional ℂ (jacobiCuspCoeffs 6) :=
    inferInstanceAs (FiniteDimensional ℂ (jacobiCuspCoeffs ((6 : ℕ) : ℤ)))
  have h0 : Module.finrank ℂ (jacobiCuspCoeffs 6) = 0 := finrank_jacobiCuspCoeffs (k := 6) ⟨3, rfl⟩
  rw [Submodule.finrank_eq_zero] at h0
  rw [h0, Submodule.mem_bot] at hc
  exact (sub_eq_zero.mp hc)

/-- **`dim J_{k,1} = dim M_k + dim S_{k+2}`** for every even `k ≥ 4` (Eichler–Zagier, Theorem
3.5 `[memory]`); `JacobiFourOne.finrank_jacobiOneCoeffs` had `k ≠ 6`, and `E_{6,1}` fills it. -/
theorem finrank_jacobiOneCoeffs_even {k : ℕ} (hk : Even k) (h4 : 4 ≤ k) :
    Module.finrank ℂ (jacobiOneCoeffs k) = levelOneDimM k + levelOneDimS (k + 2) := by
  by_cases h6 : k = 6
  · subst h6
    have hm : eSixOne ∈ jacobiOneCoeffs ((6 : ℕ) : ℤ) := eSixOne_mem
    rw [LinearEquiv.finrank_eq (splitEquiv hm eSixOne_zero), Module.finrank_prod,
      Module.finrank_self, finrank_jacobiCuspCoeffs hk]
    rfl
  · exact finrank_jacobiOneCoeffs hk h4 h6

end SixOne

end TauTrack.Braiding.HeatOperator
