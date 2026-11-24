module

public import TauCeti.NumberTheory.LFunctions.Theta.Epstein
public import TauCeti.NumberTheory.LFunctions.Theta.Inversion
public import TauCeti.NumberTheory.LFunctions.Theta.Decay
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
# The Epstein zeta function of a lattice: continuation, functional equation and residue

Let `K` be a number field of degree `n` and `L` a full lattice in its mixed space
`ℝ^{r₁} × ℂ^{r₂} ≅ ℝⁿ`, with the Euclidean form `‖x‖² = mixedInner K x x` (each complex place
counted once). Every Euclidean lattice of rank `n` is isometric to such an `L` (take `K` totally
real of degree `n`). The Epstein zeta function is `Z_L(s) = ∑_{x ∈ L, x ≠ 0} ‖x‖^{−2s}`
(TauCeti's `epsteinZeta`), convergent for `Re s > n/2`.

* `epsteinFEPair L`: the radial theta series `θ_L(t) = ∑_{x ∈ L} e^{−π t ‖x‖²}` and that of the
  dual lattice, as an instance of Mathlib's `WeakFEPair`: weight `n/2`, root number
  `covol(L)⁻¹`, constant terms `1`. The functional equation `θ_L(1/t) = covol(L)⁻¹ t^{n/2}
  θ_{L^∨}(t)` is TauCeti's `latticeTheta_inv` (Poisson summation) on the diagonal.
* `completedEpstein_eq`: **`Λ_L(s) = π^{−s} Γ(s) Z_L(s)`** for `Re s > n/2`.
* `completedEpstein_sub`: **`Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`**.
* `tendsto_completedEpstein_residue`: the residue of `Λ_L` at `s = n/2` is `covol(L)⁻¹`.
* `epsteinCont L`: **the continuation of `Z_L` to `ℂ`**, holomorphic away from `s = n/2`
  (`differentiableAt_epsteinCont`), equal to the series for `Re s > n/2` (`epsteinCont_eq`).
* `tendsto_epsteinCont_residue`: **the residue of `Z_L` at `s = n/2` is
  `π^{n/2} / (Γ(n/2) covol(L))`**. In rank two this is `π / covol(L)`: the number of lattice
  points with `‖x‖² ≤ X` is `πX/covol(L) + o(X)`, and the residue is that area constant.

The rank-two case with `L = ℤ z + ℤ` and `‖c z + d‖² = |c z + d|²/y` is the real-analytic
Eisenstein series of `Zeros/EisensteinFE.lean`; this file is the same argument (Riemann's second
proof) for every rank, on TauCeti's theta inversion.
-/

@[expose] public section

open Complex Filter Asymptotics Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions
open scoped Real Topology Classical

namespace TauTrack.S41

variable {K : Type*} [Field K] [NumberField K]

/-- The radial theta series `θ_L(t) = ∑_{x ∈ L} e^{−π t ‖x‖²}`: TauCeti's `latticeTheta` with
the same parameter `t` at every infinite place. -/
noncomputable def radialTheta (L : Submodule ℤ (mixedSpace K)) (t : ℝ) : ℂ :=
  latticeTheta L (fun _ ↦ t)

/-- The weight `n/2`, `n = [K : ℚ]`. -/
noncomputable def halfRank (K : Type*) [Field K] [NumberField K] : ℝ :=
  (Module.finrank ℚ K : ℝ) / 2

theorem halfRank_pos : 0 < halfRank K :=
  div_pos (Nat.cast_pos.mpr Module.finrank_pos) two_pos

theorem archNorm_const (t : ℝ) :
    archNorm (fun _ : InfinitePlace K ↦ t) = t ^ Module.finrank ℚ K := by
  rw [archNorm_apply, Finset.prod_pow_eq_pow_sum, sum_mult_eq]

theorem finrank_lattice (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    Module.finrank ℤ L = Module.finrank ℚ K := by
  rw [ZLattice.rank ℝ L, mixedEmbedding.finrank]

theorem continuousOn_radialTheta (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] :
    ContinuousOn (radialTheta L) (Ioi 0) := fun t ht ↦
  ((continuousAt_latticeTheta L (y₀ := fun _ ↦ t) (fun _ ↦ ht)).comp
    (continuous_pi fun _ ↦ continuous_id).continuousAt).continuousWithinAt

/-- `θ_L(t) − 1` decays faster than every power of `t`. -/
theorem isBigO_radialTheta_sub_one (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (r : ℝ) : (fun t ↦ radialTheta L t - 1) =O[atTop] (· ^ r) := by
  obtain ⟨c, hc, C, -, h⟩ := exists_norm_latticeTheta_sub_one_le L
  have h1 : (fun t ↦ radialTheta L t - 1) =O[atTop] fun t ↦ Real.exp (-c * t) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h t ht _ fun _ ↦ le_rfl
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO

/-- **Theta inversion on the diagonal**: `θ_L(1/x) = covol(L)⁻¹ x^{n/2} θ_{L^∨}(x)`. -/
theorem radialTheta_inv (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    {x : ℝ} (hx : 0 < x) :
    radialTheta L (1 / x) =
      ((ZLattice.covolume L : ℂ)⁻¹ * ((x ^ halfRank K : ℝ) : ℂ)) •
        radialTheta (mixedDual K L) x := by
  have h := latticeTheta_inv L (fun _ ↦ 1 / x) (fun _ ↦ one_div_pos.mpr hx)
  have hinv : (fun _ : InfinitePlace K ↦ 1 / x)⁻¹ = fun _ ↦ x := by
    funext w
    simp
  have hsq : (√(archNorm (fun _ : InfinitePlace K ↦ 1 / x)))⁻¹ = x ^ halfRank K := by
    rw [archNorm_const, one_div, inv_pow, Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.le, halfRank]
    congr 1
    ring
  rw [radialTheta, radialTheta, h, hinv, hsq, smul_eq_mul]

/-- The radial theta series of `L` and of its dual as a `WeakFEPair`: weight `n/2`, root number
`covol(L)⁻¹`, constant terms `1`. -/
noncomputable def epsteinFEPair (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] : WeakFEPair ℂ where
  f := radialTheta L
  g := radialTheta (mixedDual K L)
  k := halfRank K
  ε := (ZLattice.covolume L : ℂ)⁻¹
  f₀ := 1
  g₀ := 1
  hf_int := (continuousOn_radialTheta L).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_radialTheta _).locallyIntegrableOn measurableSet_Ioi
  hk := halfRank_pos
  hε := inv_ne_zero (ofReal_ne_zero.mpr (ZLattice.covolume_pos L).ne')
  h_feq := fun _ hx ↦ radialTheta_inv L hx
  hf_top := isBigO_radialTheta_sub_one L
  hg_top := isBigO_radialTheta_sub_one _

variable (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The pair of the dual lattice is the symmetric pair (biduality and `covol(L^∨) = covol(L)⁻¹`). -/
theorem epsteinFEPair_symm : (epsteinFEPair L).symm = epsteinFEPair (mixedDual K L) := by
  unfold WeakFEPair.symm epsteinFEPair
  congr 1
  · rw [mixedDual_mixedDual]
  · rw [covolume_mixedDual, ofReal_inv]

/-- **The completed Epstein zeta function** `Λ_L(s)`, equal to `π^{−s} Γ(s) Z_L(s)` for
`Re s > n/2` and defined for every `s`. -/
noncomputable def completedEpstein (s : ℂ) : ℂ := (epsteinFEPair L).Λ s

/-- The entire function `Λ_L(s) + 1/s + covol(L)⁻¹/(n/2 − s)`. -/
noncomputable def completedEpstein₀ (s : ℂ) : ℂ := (epsteinFEPair L).Λ₀ s

/-- **`Λ_L(s) = π^{−s} Γ(s) Z_L(s)` for `Re s > n/2`.** -/
theorem completedEpstein_eq {s : ℂ} (hs : halfRank K < s.re) :
    completedEpstein L s = (π : ℂ) ^ (-s) * Gamma s * epsteinZeta L s := by
  have h := ((epsteinFEPair L).hasMellin (s := s) hs).2
  have hs' : (Module.finrank ℤ L : ℝ) / 2 < s.re := by rwa [finrank_lattice]
  rw [← radialMellin_eq_epsteinZeta L hs']
  exact h.symm

/-- **The functional equation `Λ_L(n/2 − s) = covol(L)⁻¹ Λ_{L^∨}(s)`.** -/
theorem completedEpstein_sub (s : ℂ) :
    completedEpstein L (halfRank K - s) =
      (ZLattice.covolume L : ℂ)⁻¹ * completedEpstein (mixedDual K L) s := by
  have h := (epsteinFEPair L).functional_equation s
  rw [epsteinFEPair_symm] at h
  exact h

theorem differentiable_completedEpstein₀ : Differentiable ℂ (completedEpstein₀ L) :=
  (epsteinFEPair L).differentiable_Λ₀

theorem completedEpstein_eq_sub (s : ℂ) :
    completedEpstein L s = completedEpstein₀ L s - 1 / s -
      (ZLattice.covolume L : ℂ)⁻¹ / (halfRank K - s) := by
  change (epsteinFEPair L).Λ₀ s - (1 / s) • (1 : ℂ) -
    ((ZLattice.covolume L : ℂ)⁻¹ / ((halfRank K : ℂ) - s)) • (1 : ℂ) = _
  simp [completedEpstein₀]

/-- The residue of `Λ_L` at `s = n/2` is `covol(L)⁻¹`. -/
theorem tendsto_completedEpstein_residue :
    Tendsto (fun s : ℂ ↦ (s - halfRank K) * completedEpstein L s) (𝓝[≠] (halfRank K : ℂ))
      (𝓝 (ZLattice.covolume L : ℂ)⁻¹) := by
  have h := (epsteinFEPair L).Λ_residue_k
  have hk : (epsteinFEPair L).k = halfRank K := rfl
  have hε : (epsteinFEPair L).ε = (ZLattice.covolume L : ℂ)⁻¹ := rfl
  have hg : (epsteinFEPair L).g₀ = 1 := rfl
  rw [hk, hε, hg, smul_eq_mul, mul_one] at h
  exact h

/-! ## The continuation of `Z_L` -/

/-- **The continuation of the Epstein zeta function** to `ℂ`:
`π^s (Λ₀(s)/Γ(s) − 1/Γ(s + 1) − covol(L)⁻¹/((n/2 − s) Γ(s)))`, which is `π^s Λ_L(s)/Γ(s)` away
from the poles of `Γ` (`1/Γ` is entire). -/
noncomputable def epsteinCont (s : ℂ) : ℂ :=
  (π : ℂ) ^ s * (completedEpstein₀ L s * (Gamma s)⁻¹ - (Gamma (s + 1))⁻¹ -
    (ZLattice.covolume L : ℂ)⁻¹ * (halfRank K - s)⁻¹ * (Gamma s)⁻¹)

theorem epsteinCont_eq_completed {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    epsteinCont L s = (π : ℂ) ^ s * completedEpstein L s * (Gamma s)⁻¹ := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  rw [epsteinCont, completedEpstein_eq_sub, Gamma_add_one s hs0, mul_inv]
  ring

/-- **The continuation is the Epstein series for `Re s > n/2`.** -/
theorem epsteinCont_eq {s : ℂ} (hs : halfRank K < s.re) :
    epsteinCont L s = epsteinZeta L s := by
  have hre : 0 < s.re := halfRank_pos.trans hs
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hre
  have hpole : ∀ m : ℕ, s ≠ -m := fun m h ↦ by
    have := congrArg re h
    simp only [neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hπ : (π : ℂ) ^ s * (π : ℂ) ^ (-s) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), add_neg_cancel, cpow_zero]
  rw [epsteinCont_eq_completed L hpole, completedEpstein_eq L hs,
    show (π : ℂ) ^ s * ((π : ℂ) ^ (-s) * Gamma s * epsteinZeta L s) * (Gamma s)⁻¹ =
      ((π : ℂ) ^ s * (π : ℂ) ^ (-s)) * (Gamma s * (Gamma s)⁻¹) * epsteinZeta L s by ring,
    hπ, mul_inv_cancel₀ hΓ, one_mul, one_mul]

/-- **`Z_L` is holomorphic away from `s = n/2`.** -/
theorem differentiableAt_epsteinCont {s : ℂ} (hs : s ≠ halfRank K) :
    DifferentiableAt ℂ (epsteinCont L) s := by
  have hπ : DifferentiableAt ℂ (fun s : ℂ ↦ (π : ℂ) ^ s) s :=
    (differentiableAt_id).const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hΓ : Differentiable ℂ fun s : ℂ ↦ (Gamma s)⁻¹ := differentiable_one_div_Gamma
  have hk : DifferentiableAt ℂ (fun s : ℂ ↦ ((halfRank K : ℂ) - s)⁻¹) s :=
    ((differentiableAt_const _).sub differentiableAt_id).inv (sub_ne_zero.mpr (Ne.symm hs))
  unfold epsteinCont
  refine hπ.mul (((((differentiable_completedEpstein₀ L) s).mul (hΓ s)).sub ?_).sub
    (((differentiableAt_const _).mul hk).mul (hΓ s)))
  exact (hΓ.comp (differentiable_id.add_const 1)) s

/-- **The residue of `Z_L` at `s = n/2` is `π^{n/2} / (Γ(n/2) covol(L))`.** -/
theorem tendsto_epsteinCont_residue :
    Tendsto (fun s : ℂ ↦ (s - halfRank K) * epsteinCont L s) (𝓝[≠] (halfRank K : ℂ))
      (𝓝 ((π : ℂ) ^ (halfRank K : ℂ) * (ZLattice.covolume L : ℂ)⁻¹ *
        (Gamma (halfRank K))⁻¹)) := by
  let h : ℂ → ℂ := fun s ↦ (π : ℂ) ^ s * ((s - halfRank K) *
    (completedEpstein₀ L s * (Gamma s)⁻¹ - (Gamma (s + 1))⁻¹) +
      (ZLattice.covolume L : ℂ)⁻¹ * (Gamma s)⁻¹)
  have hΓ : Continuous fun s : ℂ ↦ (Gamma s)⁻¹ := differentiable_one_div_Gamma.continuous
  have hcont : Continuous h := by
    refine (continuous_id.const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).mul
      (((continuous_id.sub continuous_const).mul
        (((differentiable_completedEpstein₀ L).continuous.mul hΓ).sub
          (hΓ.comp (continuous_id.add continuous_const)))).add (continuous_const.mul hΓ))
  have hval : h (halfRank K) = (π : ℂ) ^ (halfRank K : ℂ) * (ZLattice.covolume L : ℂ)⁻¹ *
      (Gamma (halfRank K))⁻¹ := by
    simp only [h, sub_self, zero_mul, zero_add]
    ring
  rw [← hval]
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsk : (halfRank K : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have e : (s - halfRank K) * ((halfRank K : ℂ) - s)⁻¹ = -1 := by
    rw [show s - (halfRank K : ℂ) = -((halfRank K : ℂ) - s) by ring, neg_mul,
      mul_inv_cancel₀ hsk]
  simp only [h, epsteinCont]
  linear_combination ((π : ℂ) ^ s * (ZLattice.covolume L : ℂ)⁻¹ * (Gamma s)⁻¹) * e

end TauTrack.S41
