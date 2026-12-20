module

public import TauTrack.Manin.Level11Periods
public import TauTrack.Szpiro.Ratios
public import TauCeti.Algebra.Module.ZLattice.Complex
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice

/-!
# The modular degree of 11a1 and the symmetric square at the edge

Zagier's degree formula (Zagier, *Modular parametrizations of elliptic curves*, Canad. Math.
Bull. 28 (1985)): for an optimal curve `E` of conductor `N` with newform `f` and Manin constant
`1`, the degree of the modular parametrization `φ : X₀(N) → E` is

  `deg φ · Area(ℂ/Λ_E) = 4π² ⟨f, f⟩`,

where `Λ_E` is the period lattice of the Néron differential and `⟨f, f⟩ = ∫_{Γ₀(N)\ℍ} |f|² dx dy`.
With the Rankin–Selberg evaluation `L(Sym² f, 2) = 8π³⟨f, f⟩/N` this reads
`L(Sym² f, 2) = 2π · deg φ · Area(E)/N`. The degree conjecture `deg φ ≪_ε N^{2 + ε}` is equivalent
to Szpiro's conjecture up to the Manin constant (Frey, 1987); this file models the identity at the
first level, `N = 11`, where `X₀(11)` is the curve 11a1 itself and `deg φ = 1`.

## What the corpus already proves

* `Manin/Level11Bilinear.lean`: the Riemann bilinear relation `⟨f, f⟩ = 5κ Re w = Im(conj(w) 5I₀)`
  for `f = η(z)²η(11z)²` and its period group `Λ_f = ℤ·5I₀ + ℤ·w`.
* `RankinSelberg/SymSquare11.lean`: `L(Sym² f, s) → 8π³⟨f, f⟩/11` as `s → 2⁺`.

## This file

* `covolume_periodLatticeℤ`: **`covol(Λ_f) = ⟨f, f⟩`**, the bilinear relation read as the Lebesgue
  covolume of the lattice (TauCeti's `ZLattice.covolume_eq_abs_im`).
* `tendsto_LSeries_symSq11_covolume`: `L(Sym² f, s) → 8π³ covol(Λ_f)/11`, unconditionally.
* `ModularParametrization11`: the period lattice of the invariant differential `dx/(2y + 1)` of
  `y² + y = x³ − x² − 10x − 20` is `2πi · Λ_f`. **Proved** in `Szpiro/X0ElevenParametrization.lean`
  (`TauTrack.Szpiro.modularParametrization11`), from Fricke's functions `X, Y` on `Γ₀(11)`
  (`Szpiro/X0ElevenCurve.lean`) and the elliptic logarithm (`Szpiro/CurveLift.lean`).
* `covolume_periodLattice_E11C`: from `ModularParametrization11`, **`Area(11a1) = 4π²⟨f, f⟩`**,
  Zagier's formula with `deg φ = 1` (`zagier_degree_E11C`).
* `tendsto_LSeries_symSq11_area`: from `ModularParametrization11`,
  **`L(Sym² f, s) → 2π Area(11a1)/11`**, and `tendsto_LSeries_symSq11_area_conductor`: the same with
  `11` replaced by the conductor read off Tate's algorithm (`Ratios.lean`).

The unconditional forms are `covolume_periodLattice_E11C_eq`, `zagier_degree_E11C_eq_one`,
`tendsto_LSeries_symSq11_area_E11C` and `tendsto_LSeries_symSq11_area_conductor_E11C` in
`Szpiro/X0ElevenParametrization.lean`.

## `ModularParametrization11`

11a1 is `X₀(11)` (Fricke), its Manin constant is `1`, so the pull-back of `dx/(2y + 1)` is
`2πi f(z) dz` and the period lattice of `E` is `2πi` times the group of periods
`∫_{τ}^{γτ} f(z) dz`, `γ ∈ Γ₀(11)`, which is `Λ_f` (`periodLatticeℤ_toAddSubgroup`). The statement
does not mention `⟨f, f⟩` or any `L`-value. Numerical witness:
`scripts/numerics/szpiro_level11_lattice.py` computes the periods of the Weierstrass equation by
elliptic integrals and those of `f` from its `q`-expansion, and checks that the change of basis
between `(ω₁, ω₂)` and `(2πi·5I₀, 2πi·w)` is an integer matrix of determinant `±1` to within
`10⁻²⁵` in every entry.

## References

* D. Zagier, *Modular parametrizations of elliptic curves*, Canad. Math. Bull. 28 (1985), 372–384.
* G. Frey, *Links between stable elliptic curves and certain Diophantine equations*, Ann. Univ.
  Sarav. 1 (1986); and *Links between solutions of `A − B = C` and elliptic curves*, LNM 1380
  (1989).
* B. Edixhoven, *On the Manin constants of modular elliptic curves*, Arithmetic Algebraic Geometry
  (Texel, 1989), Progr. Math. 89 (1991).
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., §2.14 and the tables.
-/

@[expose] public section

open Complex Filter Topology TauCeti TauTrack.Manin
open scoped Real ComplexConjugate Pointwise

namespace TauTrack.Szpiro

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ### The covolume of `Λ_f` -/

/-- The `ℤ`-basis `(5I₀, w)` of `Λ_f`. -/
noncomputable def periodBasisℤ : Module.Basis (Fin 2) ℤ periodLatticeℤ :=
  Module.Basis.span (periodBasis.linearIndependent.restrict_scalars' ℤ)

theorem periodBasisℤ_apply (i : Fin 2) : (periodBasisℤ i : ℂ) = periodBasis i :=
  congrArg Subtype.val (Module.Basis.span_apply _ i)

/-- **The Riemann bilinear relation as a covolume**: `covol(ℂ/Λ_f) = ⟨f, f⟩_{Γ₀(11)}`. -/
theorem covolume_periodLatticeℤ :
    ZLattice.covolume periodLatticeℤ =
      (CuspForm.peterssonInnerCosets eta11Form eta11Form).re := by
  rw [ZLattice.covolume_eq_abs_im periodLatticeℤ periodBasisℤ, periodBasisℤ_apply,
    periodBasisℤ_apply, coe_periodBasis, peterssonInnerCosets_eta11Form, ofReal_re]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, cuspIntegral_zero_infty_eq,
    map_mul, conj_ofReal, conj_I, mul_im, mul_re, ofReal_re, ofReal_im, neg_re, neg_im, I_re,
    I_im, map_ofNat, re_ofNat, im_ofNat]
  have hκ := κ_pos
  have hw := re_x_three_pos
  rw [abs_of_neg (by nlinarith)]
  ring

/-- **`L(Sym² f, 2) = 8π³ covol(ℂ/Λ_f)/11`**, unconditionally. -/
theorem tendsto_LSeries_symSq11_covolume :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ RankinSelberg.symSq11 n) s) (𝓝[>] 2)
      (𝓝 (((8 * π ^ 3 / 11) * ZLattice.covolume periodLatticeℤ : ℝ) : ℂ)) := by
  rw [covolume_periodLatticeℤ]
  exact RankinSelberg.tendsto_LSeries_symSq11

/-! ### `X₀(11) ≅ 11a1` with Manin constant `1` -/

/-- 11a1 over `ℂ`, `y² + y = x³ − x² − 10x − 20`. -/
noncomputable abbrev E11C : WeierstrassCurve ℂ := S48.E11Q.baseChange ℂ

/-- **The modular parametrization of 11a1.** The period lattice of the invariant differential
`dx/(2y + 1)` of `y² + y = x³ − x² − 10x − 20` (TauCeti's `WeierstrassCurve.periodLattice`) is
`2πi · Λ_f`, where `Λ_f = ℤ·5I₀ + ℤ·w` is the group of periods of `f(z) dz`,
`f = η(z)²η(11z)²`, over `Γ₀(11)`: `X₀(11)` is 11a1, the parametrization has degree `1` and
Manin constant `1`, so the Néron differential pulls back to `2πi f(z) dz` (Zagier 1985,
Edixhoven 1991, Cremona's tables). Proved as `TauTrack.Szpiro.modularParametrization11`
(`Szpiro/X0ElevenParametrization.lean`). Witness: `scripts/numerics/szpiro_level11_lattice.py`. -/
def ModularParametrization11 : Prop :=
  E11C.periodLattice = (2 * π * I : ℂ) • periodLatticeℤ

theorem norm_two_pi_I_sq : ‖(2 * π * I : ℂ)‖ ^ 2 = 4 * π ^ 2 := by
  rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  ring

instance : NeZero (2 * π * I : ℂ) :=
  ⟨mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero⟩

/-- **Zagier's formula at level 11**: under `ModularParametrization11`,
`Area(ℂ/Λ_{11a1}) = 4π²⟨f, f⟩`, the case `deg φ = 1` of `deg φ · Area(E) = 4π²⟨f, f⟩`. -/
theorem covolume_periodLattice_E11C (h : ModularParametrization11) :
    ZLattice.covolume E11C.periodLattice =
      4 * π ^ 2 * (CuspForm.peterssonInnerCosets eta11Form eta11Form).re := by
  rw [h, ZLattice.covolume_complex_smul, covolume_periodLatticeℤ, norm_two_pi_I_sq]

/-- `⟨f, f⟩_{Γ₀(11)} > 0`. -/
theorem peterssonInnerCosets_eta11Form_re_pos :
    0 < (CuspForm.peterssonInnerCosets eta11Form eta11Form).re := by
  rw [peterssonInnerCosets_eta11Form, ofReal_re]
  have := κ_pos
  have := re_x_three_pos
  positivity

/-- **The modular degree of 11a1 is 1**, read through Zagier's formula
`deg φ = 4π²⟨f, f⟩ / Area(E)`. -/
theorem zagier_degree_E11C (h : ModularParametrization11) :
    4 * π ^ 2 * (CuspForm.peterssonInnerCosets eta11Form eta11Form).re /
      ZLattice.covolume E11C.periodLattice = 1 := by
  rw [covolume_periodLattice_E11C h]
  have := peterssonInnerCosets_eta11Form_re_pos
  exact div_self (by positivity)

/-- **The symmetric square at the edge through the area of 11a1**: under
`ModularParametrization11`, `L(Sym² f, s) → 2π Area(11a1)/11` as `s → 2⁺`. This is Zagier's
`L(Sym² f, 2) = 2π deg φ Area(E)/N` at `N = 11`, `deg φ = 1`. -/
theorem tendsto_LSeries_symSq11_area (h : ModularParametrization11) :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ RankinSelberg.symSq11 n) s) (𝓝[>] 2)
      (𝓝 (((2 * π / 11) * ZLattice.covolume E11C.periodLattice : ℝ) : ℂ)) := by
  convert RankinSelberg.tendsto_LSeries_symSq11 using 3
  rw [covolume_periodLattice_E11C h]
  ring

/-- The same, with the level `11` read as the conductor of 11a1 computed by Tate's algorithm:
`L(Sym² f, s) → 2π Area(E)/N`, `N = |algorithmicConductor ℤ E11Q|`. -/
theorem tendsto_LSeries_symSq11_area_conductor (h : ModularParametrization11) :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ RankinSelberg.symSq11 n) s) (𝓝[>] 2)
      (𝓝 (((2 * π / Ideal.absNorm (WeierstrassCurve.algorithmicConductor ℤ S48.E11Q)) *
        ZLattice.covolume E11C.periodLattice : ℝ) : ℂ)) := by
  rw [absNorm_algorithmicConductor_E11Q]
  exact_mod_cast tendsto_LSeries_symSq11_area h

end TauTrack.Szpiro
