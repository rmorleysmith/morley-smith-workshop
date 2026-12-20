module

public import TauTrack.HodgeRho.CrossSummable
public import TauCeti.NumberTheory.LFunctions.UnitaryCancelling
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation

/-!
# The edge `Re s = 2` of the cross term: Hecke cancellation as the named input

`CrossSummable.lean` settled the cross term `L(H¹(E_i) ⊗ H¹(E_ρ), s) = Σ c(n) n^{−s}` on the open
half-plane `Re s > 2`: absolute convergence and no zeros. What `CrossTerm.lean` still names,
`ContinuesToTwo crossFunC`, is the edge: a continuation to a neighbourhood of `s = 2` and
`L(2) ≠ 0`. Here the input is shrunk to a partial-sum bound, and both edge statements are proved
from it with Tau Ceti's cancellation package.

## What the cross term is

By Mackey's formula `Ind ψ_i ⊗ Ind ψ_ρ = Ind_{K}^{ℚ} (ψ_i ∘ N_{K/ℚ(i)} · ψ_ρ ∘ N_{K/ℚ(ρ)})`, with
`K = ℚ(ζ₁₂) = ℚ(i)ℚ(ρ)`, the cross term is a single Hecke `L`-function `L(Ψ, s)` over `K`, of
degree `4 = [K : ℚ]`. It does not factor further: the induced representation is irreducible
because `Ψ` is moved by every nontrivial element of `Gal(K/ℚ)`. Its infinity type is
`σ₁²σ₅σ₇`, so `|Ψ(𝔞)| = N𝔞`, and the unitary character `Ψ₀ = Ψ/N` has `L(Ψ₀, s − 1) = L(Ψ, s)`.

**It is not S69's `L(P)`.** S69's character `ψ = χ_f σ₁²σ₇³σ₁₁` (`S69/HeckeSplit.lean`) has weight
`3`, and its unitary part has infinity type `u₁u₇³` (`uⱼ = σⱼ/|σⱼ|`), while `Ψ₀` has `u₁²`. No
shift `s ↦ s − ½` and no Galois conjugation matches them, so `L_RS` of S69 is a different degree-4
function (`f₁ ⊗ f₂` with `f₁` of weight `2`, level `144`, and `f₂ = η(2z)³η(6z)³` of weight `3`).
S69's functional equation does not transfer; its ideal layer (`PsiIdeal`, `PsiPrimes`,
`PsiLSeries`, the norm maps of `HeckeSplit`) is the template for building `Ψ₀`.

## Library check (8 Dec 2026)

* Mathlib: `DirichletCharacter.LFunction_ne_zero_of_one_le_re` (Dirichlet characters only);
  `NumberField.HeckeCharacter.LFunction` is a definition, with no continuation or zero-free region.
* Tau Ceti (pin of `tau-track`): `LFunctions/Grossencharacter/*` defines `lFunctionC` as
  `meromorphicContinuation` and proves only analyticity on the half-plane of absolute convergence
  (`analyticOnNhd_lFunctionC`); Hecke's theta series and Mellin kernels are there, the continuation
  is not. `HasCancellation` (`ArithmeticDirichletSeries/Cancellation.lean`) is a named hypothesis,
  proved for nontrivial ray class characters (`hasCancellation_toUnitaryIdealWeight`), not for
  characters of infinite order. Under it, `continuedLFunctionOfWeight` is holomorphic on
  `Re s > 1 − 1/[K : ℚ]` and, with `UnitaryCancelling`, zero-free on `Re s ≥ 1` by the 3-4-1
  inequality.
* Our corpus (`S75/Hecke*`, `S69`) and `morley-smith-formal` (origin/main): Hecke `L`-functions of
  ray class characters and S69's `L(P)`; nothing for `Ψ`.

## The input and the reduction

* `HeckeCancelling K c`: **the named input**. A unitary ideal weight `w` on a number field `K`
  whose norm-regrouped series is `c` after the shift by one (`n · Σ_{N𝔞 = n} w(𝔞) = c(n)`),
  with `HasCancellation w` and `HasCancellation w²`: the partial sums `Σ_{N𝔞 ≤ x} w(𝔞)` and
  `Σ_{N𝔞 ≤ x} w(𝔞)²` are `O(x^{1 − 1/[K : ℚ]})`. For `c = crossFunC`, `K = ℚ(ζ₁₂)` and `w = Ψ₀`
  this is true: the coefficient identity is Mackey's formula above, and Landau's bound
  `O(x^{(d − 1)/(d + 1)}) = O(x^{3/5})` for a nontrivial Hecke character of a degree-`4` field
  (Landau 1918, Hecke) is stronger than the required `O(x^{3/4})`. Not formalised.
* `HeckeCancelling.unitaryCancelling`: in degree `> 1` the two bounds give Tau Ceti's
  `UnitaryCancelling w` (cancellation is invariant under imaginary norm twists,
  `hasCancellation_normTwist_iff`).
* `HeckeCancelling.eq_LSeries`, `HeckeCancelling.differentiableAt`: **the continuation**
  `L(s) = continuedLFunctionOfWeight w (s − 1)` equals `Σ c(n)n^{−s}` on `Re s > 2` and is
  holomorphic on `Re s > 2 − 1/[K : ℚ]`.
* `HeckeCancelling.ne_zero`: **`L(s) ≠ 0` on the whole closed half-plane `Re s ≥ 2`**: the 3-4-1
  inequality, with the square handled by the second bound.
* `HeckeCancelling.toContinuesToTwo`: **the input of `CrossTerm.lean` follows**, so every result
  stated there under `ContinuesToTwo crossFunC` (the double pole of `L(H²(E_i × E_ρ), s)` at
  `s = 2`, over `ℚ` and over `ℚ(ζ₁₂)`) holds under `HeckeCancelling K crossFunC`.
* `CrossHeckeInput := HeckeCancelling ℚ(ζ₁₂) crossFunC`, with `CrossHeckeInput.continuesToTwo`,
  `CrossHeckeInput.ne_zero` and `hasPoleOfOrder_LH2Mixed_cross` (the double pole at `s = 2` over
  `ℚ` and over `ℚ(ζ₁₂)`): the cross term's results under the shrunk input.
* `heckeCancelling_rayClass`: **witness for the shape**: every ray class character `η` with
  `η ≠ 1` and `η² ≠ 1` gives `HeckeCancelling K (n ↦ n · Σ_{N𝔞 = n} η(𝔞))` (Tau Ceti's
  cancellation for nontrivial ray class characters).

## What is missing for `c = crossFunC`

1. **The weight `Ψ₀` on the ideals of `ℤ[ζ₁₂]`** with `n · Σ_{N𝔞 = n} Ψ₀(𝔞) = c(n)`. This is
   algebra: `Ψ(π) = ψ_i(N₁π) ψ_ρ(N₂π)` on generators prime to `6` (class number one,
   `S69.CycloTwelve.isPrincipalIdealRing`), unit invariance, and at each `p ≥ 5` the local
   identity `∏_{𝔓 ∣ p} (1 − Ψ(𝔓)X^f) = det(1 − X·Frob_p)` from the CM description of
   `a_p(32a)` and `a_p(27a)` (S69's `PsiPrimes.localIdentity` is the model).
2. **The two cancellation bounds** for `Ψ₀` and `Ψ₀²`: lattice-point sums with a harmonic
   weight over a fundamental domain for the unit `2 + √3`. This is the analytic heart that
   remains.
-/

@[expose] public section

open TauCeti TauCeti.LFunctions NumberField

namespace TauTrack.HodgeRho

/-- **The shift by one**: `Σ n f(n) n^{−s} = Σ f(n) n^{−(s − 1)}`. -/
theorem LSeries_natCast_mul (f : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n ↦ (n : ℂ) * f n) s = LSeries f (s - 1) := by
  unfold LSeries
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_sub _ _ hn',
      Complex.cpow_one]
    have : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn')
    field_simp

/-- **The named input**: a unitary ideal weight `w` on `K` whose norm-regrouped series, shifted
by one, is `c`, with partial-sum cancellation for `w` and for `w²`. For the cross term it is
`K = ℚ(ζ₁₂)`, `w = Ψ₀` (Mackey; Landau's bound). -/
structure HeckeCancelling (K : Type*) [Field K] [NumberField K] (c : ℕ → ℂ) where
  /-- The unitary weight. -/
  w : UnitaryIdealWeight K
  coeff : ∀ n : ℕ, (n : ℂ) * normCoeff K w.toIdealArithmeticFunction n = c n
  cancellation : HasCancellation w
  cancellation_sq : HasCancellation (w ^ 2)

namespace HeckeCancelling

variable {K : Type*} [Field K] [NumberField K] {c : ℕ → ℂ}

/-- The continuation `s ↦ L(w, s − 1)`. -/
noncomputable def L (H : HeckeCancelling K c) (s : ℂ) : ℂ :=
  continuedLFunctionOfWeight H.w (s - 1)

/-- **It is the Dirichlet series of `c` on `Re s > 2`.** -/
theorem eq_LSeries (H : HeckeCancelling K c) {s : ℂ} (hs : 2 < s.re) : H.L s = LSeries c s := by
  rw [L, continuedLFunctionOfWeight_eq_LSeries _ (by simp; linarith), ← LSeries_natCast_mul]
  exact congrArg (LSeries · s) (funext H.coeff)

/-- **It is holomorphic on `Re s > 2 − 1/[K : ℚ]`**, in particular across the edge. -/
theorem differentiableAt (H : HeckeCancelling K c) {s : ℂ}
    (hs : 2 - 1 / (Module.finrank ℚ K : ℝ) < s.re) : DifferentiableAt ℂ H.L s := by
  have hd := differentiableOn_continuedLFunctionOfWeight H.cancellation
  have hopen : IsOpen {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : s - 1 ∈ {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} := by
    simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.one_re]
    linarith
  exact (hd.differentiableAt (hopen.mem_nhds hmem)).comp s
    ((differentiableAt_id).sub (differentiableAt_const 1))

/-- **In degree `> 1` the two bounds give Tau Ceti's `UnitaryCancelling`.** -/
theorem unitaryCancelling (H : HeckeCancelling K c) (hK : 1 < Module.finrank ℚ K) :
    UnitaryCancelling H.w :=
  UnitaryCancelling.of_cancellation_normTwist
    (fun t ↦ by
      rw [imaginaryNormTwist_def]
      exact (hasCancellation_normTwist_iff _ _ hK).mpr H.cancellation)
    (fun t ↦ Or.inr (by
      rw [imaginaryNormTwist_pow, imaginaryNormTwist_def]
      exact (hasCancellation_normTwist_iff _ _ hK).mpr H.cancellation_sq))

/-- **No zero on `Re s ≥ 2`**: the 3-4-1 inequality (Tau Ceti), the square handled by the second
bound. -/
theorem ne_zero (H : HeckeCancelling K c) (hK : 1 < Module.finrank ℚ K) {s : ℂ}
    (hs : 2 ≤ s.re) : H.L s ≠ 0 :=
  (H.unitaryCancelling hK).continuedLFunctionOfWeight_ne_zero (by simp; linarith)
    fun _ h ↦ not_hasCancellation_of_isNormTwistOnGood h H.cancellation_sq

/-- **The input of `CrossTerm.lean` follows from Hecke cancellation.** -/
noncomputable def toContinuesToTwo (H : HeckeCancelling K c) (hK : 1 < Module.finrank ℚ K) :
    ContinuesToTwo c where
  L := H.L
  eq_LSeries _ hs := H.eq_LSeries hs
  continuousAt := (H.differentiableAt (by
    have : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := by
      have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      positivity
    simp only [Complex.re_ofNat]
    linarith)).continuousAt
  ne_zero := H.ne_zero hK (by simp)

end HeckeCancelling

/-- **The double pole of `L(H²(E_i × E_ρ), s)` at `s = 2` under Hecke cancellation**: the
statement of `hasPoleOfOrder_LH2Mixed` with the shrunk input. -/
theorem hasPoleOfOrder_LH2Mixed_of_heckeCancelling {K : Type*} [Field K] [NumberField K]
    (H : HeckeCancelling K crossFunC) (hK : 1 < Module.finrank ℚ K) :
    S41.HasPoleOfOrder (LH2Mixed (H.toContinuesToTwo hK)) 2 2 :=
  hasPoleOfOrder_LH2Mixed _

/-- **Witness for the shape**: a ray class character `η` with `η ≠ 1` and `η² ≠ 1`. -/
noncomputable def heckeCancelling_rayClass {K : Type*} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (η : GlobalNumberFields.RayClassCharacter 𝔪) (h1 : η ≠ 1)
    (h2 : η ^ 2 ≠ 1) :
    HeckeCancelling K fun n ↦
      (n : ℂ) * normCoeff K η.toUnitaryIdealWeight.toIdealArithmeticFunction n where
  w := η.toUnitaryIdealWeight
  coeff _ := rfl
  cancellation := GlobalNumberFields.RayClassCharacter.hasCancellation_toUnitaryIdealWeight h1
  cancellation_sq := by
    rw [pow_two, ← GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_mul]
    exact GlobalNumberFields.RayClassCharacter.hasCancellation_toUnitaryIdealWeight
      (by rwa [pow_two] at h2)

/-! ### The cross term over `ℚ(ζ₁₂)` -/

/-- **The named input for the cross term**: Hecke cancellation for `Ψ₀` on `K = ℚ(ζ₁₂)`, the
weight with `n · Σ_{N𝔞 = n} Ψ₀(𝔞) = c(n)`. -/
abbrev CrossHeckeInput : Type := HeckeCancelling S69.CycloTwelve.Kz crossFunC

theorem one_lt_finrank_Kz : 1 < Module.finrank ℚ S69.CycloTwelve.Kz := by
  rw [S69.CycloTwelve.finrank_Kz]
  norm_num

/-- **`ContinuesToTwo crossFunC` from the cross input.** -/
noncomputable def CrossHeckeInput.continuesToTwo (H : CrossHeckeInput) : ContinuesToTwo crossFunC :=
  H.toContinuesToTwo one_lt_finrank_Kz

/-- **Under the cross input, `L(H¹(E_i) ⊗ H¹(E_ρ), s)` has no zero on `Re s ≥ 2`**, and with
`LSeries_crossFunC_ne_zero` none on `Re s > 2` unconditionally. -/
theorem CrossHeckeInput.ne_zero (H : CrossHeckeInput) {s : ℂ} (hs : 2 ≤ s.re) : H.L s ≠ 0 :=
  HeckeCancelling.ne_zero H one_lt_finrank_Kz hs

/-- **The double pole of `L(H²(E_i × E_ρ), s)` at `s = 2`, over `ℚ` and over `ℚ(ζ₁₂)`**, under the
cross input. -/
theorem hasPoleOfOrder_LH2Mixed_cross (H : CrossHeckeInput) :
    S41.HasPoleOfOrder (LH2Mixed H.continuesToTwo) 2 2 ∧
      S41.HasPoleOfOrder (fun s ↦ (riemannZeta (s - 1) * chiFour.LFunction (s - 1) *
        chiThree.LFunction (s - 1) * chiTwelve.LFunction (s - 1)) ^ 2 *
          H.continuesToTwo.L s ^ 4) 2 2 :=
  ⟨hasPoleOfOrder_LH2Mixed _, (hasPoleOfOrder_LH2MixedTwelve _ S69.CycloTwelve.Kz).1⟩

end TauTrack.HodgeRho
