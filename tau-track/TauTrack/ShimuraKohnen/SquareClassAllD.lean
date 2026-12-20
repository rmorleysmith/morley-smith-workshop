module

public import TauTrack.CauchyDirichlet.Witt
public import TauTrack.CauchyDirichlet.EigenSeries
public import TauTrack.GrossZagier.RankinSelbergOne
public import TauTrack.GrossZagier.GrossProjections
public import TauTrack.RamanujanTau.Basic
public import TauTrack.ShimuraKohnen.KohnenZagierWeightK
public import TauTrack.ShimuraKohnen.KohnenZagierPosAllD

/-!
# Witt Rankin–Selberg Unification, Square-Class Ray Modules (`S57(g)`), and Kohnen–Zagier Corollary 1

This file unifies three threads of the `tau-track` Dirichlet–Shimura–Kohnen–Zagier programme:

1. **Witt Rankin–Selberg unification (`CauchyDirichlet/Witt.lean` ↔ `RankinSelbergOne.lean`)**:
   - At any prime `p ∤ |D|`, the local `L`-polynomial `(1 - X)(1 - χ_D(p) X)` of `Θ_K` is the
     Witt series `E([1] + [χ_D(p)])` (`thetaK_localPoly_eq_wittSeries`).
   - At any prime `p ∤ N` with Satake roots `α + β = a_p`, `α β = p`, the local `L`-polynomial
     `1 - a_p X + p X²` of a weight-2 Hecke sequence `a` (`IsWeightTwoHeckeSeq N a`) is
     `E([α] + [β])` (`weightTwo_localPoly_eq_wittSeries`).
   - **Witt Rankin–Selberg theorem** (`wittSeries_rankinSelberg_weightTwo_thetaK`):
     by `CauchyDirichlet.wittSeries_rankinSelberg` and `χ_D(p)² = 1`, the Witt product
     `([α] + [β]) · ([1] + [χ_D(p)])` in `BigWittVector ⊤ ℂ` has Witt series
     `(1 - a_p X + p X²)(1 - χ_D(p) a_p X + p X²)`.
   - Evaluating at `X = p^{-s}` recovers the unramified local Rankin–Selberg Euler factor
     `(1 - a_p p^{-s} + p^{1-2s})⁻¹ (1 - χ_D(p) a_p p^{-s} + p^{1-2s})⁻¹` of
     `RankinSelbergOne.rankinSelberg_eulerProduct_eq`, with specializations to `eta11Form`,
     `eta32FormGamma0`, and `cusp37b`.

2. **Closing `ROADMAP.md` `S57(g)` — Cauchy–Dirichlet square-class ray module & Witt virtual vector**:
   - Defines the Möbius-twisted inverse `chiDTwistInvAF D hD lam` (`d ↦ μ(d) χ_D(d) d^{λ−1}`) and
     proves two-sided Dirichlet inversion `chiDTwistAF * chiDTwistInvAF = 1` and
     `chiDTwistInvAF * chiDTwistAF = 1` in `ArithmeticFunction ℂ`.
   - Defines the **square-class ray multiplier** `kzRayFactor D hD lam aF := chiDTwistInvAF * aF`,
     proves multiplicativity, the local Bell/Witt series identity
     `(1 - a_F(p) X + p^{2λ−1} X²) · bell_p(kzRayFactor) = 1 - χ_D(p) p^{λ−1} X`, and the virtual
     Witt vector identity in `BigWittVector ⊤ ℂ` (`kzRayWittVec_add_teichmuller`,
     `wittSeries_kzRayWittVec_mul_bell`).
   - Extracts from `shkLiftPos` (`LiftPosAllD`) and `shkLiftAllD` (`LiftCuspAllD` /
     `KohnenZagierWeightK`) the unconditional all-conductor square-class ray identity
     `c(|D| m²) = c(|D|) · kzRayFactor D hD λ a_F m` across all six one-dimensional level-one
     cusp spaces (`S₁₂, S₁₆, S₁₈, S₂₀, S₂₂, S₂₆`), including the `D = 1` specializations
     `hSix.coeff (m²) = ∑_{d ∣ m} μ(d) d⁵ τ(m/d)`, `hEight.coeff (m²)`, and `hTenPos.coeff (m²)`.

3. **Kohnen–Zagier (1981, Corollary 1) for ALL non-fundamental discriminants `|D| m²` (`m ≥ 1`)**:
   - Combines the all-conductor square-class ray identities with `kohnenZagierDeltaAllD`,
     `kohnenZagierDeltaE4AllD`, `kohnenZagierDeltaE4SqAllD`, `kohnenZagierAllD`,
     `kohnenZagierTwelveAllD`, and `kohnenZagierFourteenAllD` to establish the general
     non-fundamental discriminant Kohnen–Zagier formula and exact non-fundamental vanishing
     criterion (`c(|D| m²) = 0 ↔ L(F ⊗ χ_D, λ) = 0 ∨ kzRayFactor D hD λ a_F m = 0`) across all six
     1D spaces.

Sources: Witt, *J. Reine Angew. Math.* 176 (1937); Shimura, *Ann. of Math.* 97 (1973);
Kohnen–Zagier, *Invent. Math.* 64 (1981), Theorem 1 and Corollary 1; Gross, *Heights and the
special values of L-series* (1987). No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory ArithmeticFunction PowerSeries ModularForm
  EisensteinSeries
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm BigOperators

namespace TauTrack.ShimuraKohnen.SquareClassAllD

open TauCeti TauCeti.BigWitt TauCeti.Multiquadratic
open TauTrack.CauchyDirichlet
open TauTrack.S69 (heckeSeq heckeSeq_add_two e₁ e₂ e₃ e₄ rsSeq rankin_local)
open TauTrack.S69.RankinEuler (hasSum_coeff_mul_mk hasSum_one_sub_C_mul_X_sq)
open TauTrack.S75.TwistFricke (chiD apply_mul_self_of_isQuadratic)
open TauTrack.GrossZagier.RankinSelbergOne (IsWeightTwoHeckeSeq rK rK_zero rK_one rK_mul
  etaND rankinSelberg_eulerProduct_eq)
open TauTrack.ShimuraKohnen.AdjointPosAllD (L_twistOne_chiD_one)
open TauTrack.GrossZagier.GrossProjections (isWeightTwoHeckeSeq_eta11Form
  isWeightTwoHeckeSeq_eta32FormGamma0 isWeightTwoHeckeSeq_cusp37b)
open TauTrack.GrossZagier.TunnellQuaternions (eta32FormGamma0)
open TauTrack.S52 (cusp37b)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauTrack.ShimuraKohnen
open TauTrack.ShimuraKohnen.PosPlusSpace
open TauTrack.ShimuraKohnen.TwistPosAllD

/-! ## Section 1: Witt Rankin–Selberg Unification (`CauchyDirichlet/Witt.lean` ↔ `RankinSelbergOne.lean`) -/

/-- For any fundamental discriminant `D`, `|D| ≠ 0`. -/
theorem neZero_natAbs_of_isFundamentalDiscr {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    NeZero D.natAbs :=
  ⟨Int.natAbs_ne_zero.mpr fun h0 ↦ by
    subst h0
    exact (hD.2.1 0 rfl).1 (dvd_zero 4)⟩

/-- At any prime `p ∤ |D|`, the quadratic Kronecker character satisfies `χ_D(p)² = 1`. -/
theorem chiD_prime_sq_eq_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) {p : ℕ}
    (hp : p.Prime) (hpD : ¬ p ∣ D.natAbs) :
    (chiD hD p) ^ 2 = 1 := by
  have hc : Nat.Coprime p D.natAbs := hp.coprime_iff_not_dvd.mpr hpD
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p D.natAbs).mpr hc
  rw [← hu, sq]
  exact apply_mul_self_of_isQuadratic (fundamentalDiscriminantCharCast_isQuadratic hD) u

/-- Existence of Satake parameters `α, β ∈ ℂ` for any `a_p, c_p ∈ ℂ`: `α + β = a_p`, `α * β = c_p`. -/
theorem exists_satake_roots (a_p c_p : ℂ) :
    ∃ α β : ℂ, α + β = a_p ∧ α * β = c_p := by
  set Δ : ℂ := a_p ^ 2 - 4 * c_p
  set w : ℂ := Δ ^ ((1 : ℂ) / 2)
  have hw2 : w ^ 2 = Δ := by
    by_cases hΔ : Δ = 0
    · simp [w, hΔ]
    · rw [sq, ← Complex.cpow_add _ _ hΔ, show (1 : ℂ) / 2 + 1 / 2 = 1 by ring, Complex.cpow_one]
  refine ⟨(a_p + w) / 2, (a_p - w) / 2, by ring, ?_⟩
  calc ((a_p + w) / 2) * ((a_p - w) / 2)
      = (a_p ^ 2 - w ^ 2) / 4 := by ring
    _ = (a_p ^ 2 - (a_p ^ 2 - 4 * c_p)) / 4 := by rw [hw2]
    _ = c_p := by ring

/-- **`Θ_K`'s local `L`-polynomial is a Witt series**:
`(1 - X)(1 - χ_D(p) X) = E([1] + [χ_D(p)])`. -/
theorem thetaK_localPoly_eq_wittSeries {D : ℤ} (hD : Int.IsFundamentalDiscr D) (p : ℕ) :
    ((1 : ℂ⟦X⟧) - X) * (1 - C (chiD hD p) * X) =
      wittSeries (teichmuller (1 : ℂ) + teichmuller (chiD hD p)).coeff := by
  rw [wittSeries_add, wittSeries_teichmuller, wittSeries_teichmuller, map_one, one_mul]

/-- **`f`'s unramified local `L`-polynomial is a Witt series**:
for any weight-2 Hecke sequence `a` (`IsWeightTwoHeckeSeq N a`) and prime `p ∤ N` with Satake roots
`α + β = a p`, `α * β = p`, `1 - a(p) X + p X² = E([α] + [β])`. -/
theorem weightTwo_localPoly_eq_wittSeries {N : ℕ} {a : ℕ → ℂ} (_ha : IsWeightTwoHeckeSeq N a)
    {p : ℕ} (_hpN : ¬ p ∣ N) {α β : ℂ} (hsum : α + β = a p) (hprod : α * β = (p : ℂ)) :
    (1 - C (a p) * X + C (p : ℂ) * X ^ 2 : ℂ⟦X⟧) =
      wittSeries (teichmuller α + teichmuller β).coeff := by
  rw [← hsum, ← hprod, ← TauTrack.heckePoly, heckePoly_eq_wittSeries]

/-- A weight-2 Hecke sequence packaged as an `ArithmeticFunction ℂ`. -/
def weightTwoAF {N : ℕ} {a : ℕ → ℂ} (ha : IsWeightTwoHeckeSeq N a) : ArithmeticFunction ℂ :=
  ⟨a, ha.zero⟩

theorem isMultiplicative_weightTwoAF {N : ℕ} {a : ℕ → ℂ} (ha : IsWeightTwoHeckeSeq N a) :
    (weightTwoAF ha).IsMultiplicative := by
  refine ⟨ha.one, fun {m n} hmn ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [weightTwoAF, ha.zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weightTwoAF, ha.zero]
  exact ha.mul hm hn hmn

/-- At an unramified prime `p ∤ N`, the Bell series of `a` is the inverse of the Witt series
`E([α] + [β])`. -/
theorem bell_weightTwoAF_mul_wittSeries {N : ℕ} {a : ℕ → ℂ} (ha : IsWeightTwoHeckeSeq N a)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {α β : ℂ}
    (hsum : α + β = a p) (hprod : α * β = (p : ℂ)) :
    TauTrack.bell p (weightTwoAF ha) * wittSeries (teichmuller α + teichmuller β).coeff = 1 := by
  rw [← weightTwo_localPoly_eq_wittSeries ha hpN hsum hprod, ← TauTrack.heckePoly]
  refine TauTrack.bell_mul_heckePoly_of_isMultiplicative (isMultiplicative_weightTwoAF ha)
    fun e ↦ ?_
  have hrec := ha.prime_pow_add_two p hp e
  simp only [hpN, ↓reduceIte] at hrec
  exact hrec

/-- `r_K` packaged as a multiplicative `ArithmeticFunction ℂ`. -/
noncomputable def rKAF {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) :
    ArithmeticFunction ℂ :=
  ⟨rK hD, rK_zero hD⟩

theorem isMultiplicative_rKAF {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) :
    (rKAF hD).IsMultiplicative :=
  ⟨rK_one hD, fun hmn ↦ rK_mul hD hmn⟩

/-- At every prime `p`, the Bell series of `r_K` is the inverse of the Witt series
`E([1] + [χ_D(p)])`. -/
theorem bell_rKAF_mul_wittSeries {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    TauTrack.bell p (rKAF hD) *
      wittSeries (teichmuller (1 : ℂ) + teichmuller (chiD hD p)).coeff = 1 := by
  rw [← one_mul (chiD hD p), ← heckePoly_eq_wittSeries, one_mul]
  refine TauTrack.bell_mul_heckePoly_eq_one_iff.mpr ⟨rK_one hD, ?_, fun e ↦ ?_⟩
  · change rK hD p = 1 + chiD hD p
    rw [rK, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.cast_one, map_one]
  · rw [one_mul]
    change rK hD (p ^ (e + 2)) =
      (1 + chiD hD p) * rK hD (p ^ (e + 1)) - chiD hD p * rK hD (p ^ e)
    simp only [rK, Nat.sum_divisors_prime_pow hp, Nat.cast_pow, map_pow]
    rw [Finset.sum_range_succ _ (e + 2), add_mul, one_mul, Finset.mul_sum, Finset.mul_sum]
    have hshift : ∑ x ∈ Finset.range (e + 2), chiD hD p * (chiD hD p) ^ x =
        (chiD hD p) ^ (e + 2) + ∑ x ∈ Finset.range (e + 1), chiD hD p * (chiD hD p) ^ x := by
      rw [Finset.sum_range_succ, add_comm, ← pow_succ']
    rw [hshift]
    ring

/-- **Witt Rankin–Selberg theorem (`CauchyDirichlet/Witt.lean` ↔ `RankinSelbergOne.lean`)**:
for any weight-2 sequence `a` (`IsWeightTwoHeckeSeq N a`), prime `p ∤ N` with Satake roots
`α + β = a p`, `α * β = p`, and fundamental discriminant `D` with `p ∤ |D|`, the Witt product of
`[α] + [β]` and `[1] + [χ_D(p)]` in `BigWittVector ⊤ ℂ` has Witt series equal to the product of the
untwisted and `χ_D`-twisted local Hecke polynomials:
`E(([α] + [β])([1] + [χ_D(p)])) = (1 - a(p) X + p X²)(1 - χ_D(p) a(p) X + p X²)`. -/
theorem wittSeries_rankinSelberg_weightTwo_thetaK {N : ℕ} {a : ℕ → ℂ}
    (_ha : IsWeightTwoHeckeSeq N a) {p : ℕ} (hp : p.Prime) (_hpN : ¬ p ∣ N)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = a p) (hprod : α * β = (p : ℂ)) :
    wittSeries (((teichmuller α + teichmuller β) *
        (teichmuller (1 : ℂ) + teichmuller (chiD hD p)))).coeff =
      (1 - C (a p) * X + C (p : ℂ) * X ^ 2) *
        (1 - C (chiD hD p * a p) * X + C (p : ℂ) * X ^ 2) := by
  have h1 : ((1 : ℂ⟦X⟧) - C (α * 1) * X) * (1 - C (β * 1) * X) =
      1 - C (a p) * X + C (p : ℂ) * X ^ 2 := by
    rw [← hsum, ← hprod]
    simp only [mul_one, map_add, map_mul]
    ring
  have h2 : ((1 : ℂ⟦X⟧) - C (α * chiD hD p) * X) * (1 - C (β * chiD hD p) * X) =
      1 - C (chiD hD p * a p) * X + C (p : ℂ) * X ^ 2 := by
    have hsq : C (chiD hD p) ^ 2 = (1 : ℂ⟦X⟧) := by
      rw [← map_pow, chiD_prime_sq_eq_one hD hp hpD, map_one]
    rw [← hsum, ← hprod]
    simp only [map_add, map_mul]
    calc ((1 : ℂ⟦X⟧) - C α * C (chiD hD p) * X) * (1 - C β * C (chiD hD p) * X)
        = 1 - C (chiD hD p) * (C α + C β) * X +
            C (chiD hD p) ^ 2 * (C α * C β) * X ^ 2 := by ring
      _ = 1 - C (chiD hD p) * (C α + C β) * X + 1 * (C α * C β) * X ^ 2 := by rw [hsq]
      _ = _ := by ring
  rw [wittSeries_rankinSelberg]
  calc (1 - C (α * 1) * X) * (1 - C (α * chiD hD p) * X) * (1 - C (β * 1) * X) *
        (1 - C (β * chiD hD p) * X)
      = ((1 - C (α * 1) * X) * (1 - C (β * 1) * X)) *
        ((1 - C (α * chiD hD p) * X) * (1 - C (β * chiD hD p) * X)) := by ring
    _ = _ := by rw [h1, h2]

/-- **Witt unification of `LocalRankin.rankin_local`**: in `ℂ⟦X⟧`, multiplying the Witt product
`E(([α] + [β])([γ] + [δ]))` by the Hadamard product series `∑ rsSeq(α+β, αβ, γ+δ, γδ)_r X^r`
produces the Verschiebung factor `1 - (αβγδ) X² = E(V₂ [αβγδ])`. -/
theorem wittSeries_rankinSelberg_mul_rsSeq (α β γ δ : ℂ) :
    wittSeries (((teichmuller α + teichmuller β) * (teichmuller γ + teichmuller δ))).coeff *
        PowerSeries.mk (rsSeq (α + β) (α * β) (γ + δ) (γ * δ)) =
      wittSeries (versch 2 (teichmuller ((α * β) * (γ * δ)))).coeff := by
  have hpoly :
      wittSeries (((teichmuller α + teichmuller β) * (teichmuller γ + teichmuller δ))).coeff =
        1 - C (e₁ (α + β) (γ + δ)) * X + C (e₂ (α + β) (α * β) (γ + δ) (γ * δ)) * X ^ 2 -
          C (e₃ (α + β) (α * β) (γ + δ) (γ * δ)) * X ^ 3 +
          C (e₄ (α * β) (γ * δ)) * X ^ 4 := by
    rw [wittSeries_rankinSelberg]
    simp only [e₁, e₂, e₃, e₄, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hpoly, rankin_local, wittSeries_versch_teichmuller two_ne_zero]

/-- Evaluation of a formal power series `F ∈ ℂ⟦X⟧` at `x ∈ ℂ` via `∑' n, coeff n F * x^n`
(exact finite evaluation whenever `F` is a polynomial). -/
noncomputable def evalPowerSeries (F : ℂ⟦X⟧) (x : ℂ) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n F * x ^ n

private theorem evalPowerSeries_quad_mul_quad (a₁ c₁ a₂ c₂ x : ℂ) :
    evalPowerSeries
        ((1 - C a₁ * X + C c₁ * X ^ 2) * (1 - C a₂ * X + C c₂ * X ^ 2)) x =
      (1 - a₁ * x + c₁ * x ^ 2) * (1 - a₂ * x + c₂ * x ^ 2) := by
  set P : ℂ⟦X⟧ := (1 - C a₁ * X + C c₁ * X ^ 2) * (1 - C a₂ * X + C c₂ * X ^ 2)
  have hexp : P = C 1 * X ^ 0 + C (-(a₁ + a₂)) * X ^ 1 + C (c₁ + a₁ * a₂ + c₂) * X ^ 2 +
      C (-(a₁ * c₂ + c₁ * a₂)) * X ^ 3 + C (c₁ * c₂) * X ^ 4 := by
    simp only [P, pow_zero, pow_one, map_one, map_neg, map_add, map_mul]
    ring
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n P =
      (if n = 0 then 1 else 0) + (if n = 1 then -(a₁ + a₂) else 0) +
        (if n = 2 then c₁ + a₁ * a₂ + c₂ else 0) +
        (if n = 3 then -(a₁ * c₂ + c₁ * a₂) else 0) +
        (if n = 4 then c₁ * c₂ else 0) := fun n ↦ by
    rw [hexp, map_add (PowerSeries.coeff n), map_add (PowerSeries.coeff n),
      map_add (PowerSeries.coeff n), map_add (PowerSeries.coeff n)]
    simp only [PowerSeries.coeff_C_mul_X_pow]
  have hsupp : ∀ n ∉ Finset.range 5, PowerSeries.coeff n P * x ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [hcoeff n]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    simp only [h0, h1, h2, h3, h4, ↓reduceIte, add_zero, zero_mul]
  rw [evalPowerSeries, tsum_eq_sum hsupp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcoeff]
  norm_num
  ring

private theorem prime_mul_cpow_neg_two_mul {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (1 - 2 * s) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hx2 : ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-2 * s) := by
    rw [show -2 * s = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
  rw [hx2]
  conv_lhs => arg 1; rw [← Complex.cpow_one (p : ℂ)]
  rw [← Complex.cpow_add _ _ hp0]
  congr 1
  ring

/-- **Evaluating the Witt Rankin–Selberg polynomial at `X = p^{-s}`**:
for `IsWeightTwoHeckeSeq N a`, prime `p ∤ N` with `α + β = a p`, `α * β = p`, and fundamental `D`
with `p ∤ |D|`, evaluating `E(([α] + [β])([1] + [χ_D(p)]))` at `X = p^{-s}` gives
`(1 - a(p) p^{-s} + p^{1-2s})(1 - χ_D(p) a(p) p^{-s} + p^{1-2s})`. -/
theorem evalPowerSeries_wittSeries_rankinSelberg {N : ℕ} {a : ℕ → ℂ}
    (ha : IsWeightTwoHeckeSeq N a) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = a p) (hprod : α * β = (p : ℂ)) (s : ℂ) :
    evalPowerSeries
        (wittSeries (((teichmuller α + teichmuller β) *
          (teichmuller (1 : ℂ) + teichmuller (chiD hD p)))).coeff)
        ((p : ℂ) ^ (-s)) =
      (1 - a p * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s)) *
        (1 - chiD hD p * a p * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s)) := by
  rw [wittSeries_rankinSelberg_weightTwo_thetaK ha hp hpN hD hpD hsum hprod,
    evalPowerSeries_quad_mul_quad, prime_mul_cpow_neg_two_mul hp s]

/-- **Inverse of the Witt Rankin–Selberg polynomial at `X = p^{-s}`**:
recovers `(1 - a(p) p^{-s} + p^{1-2s})⁻¹ * (1 - χ_D(p) a(p) p^{-s} + p^{1-2s})⁻¹`. -/
theorem inv_evalPowerSeries_wittSeries_rankinSelberg {N : ℕ} {a : ℕ → ℂ}
    (ha : IsWeightTwoHeckeSeq N a) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = a p) (hprod : α * β = (p : ℂ)) (s : ℂ) :
    (evalPowerSeries
        (wittSeries (((teichmuller α + teichmuller β) *
          (teichmuller (1 : ℂ) + teichmuller (chiD hD p)))).coeff)
        ((p : ℂ) ^ (-s)))⁻¹ =
      (1 - a p * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹ *
        (1 - chiD hD p * a p * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
  rw [evalPowerSeries_wittSeries_rankinSelberg ha hp hpN hD hpD hsum hprod s, mul_inv]

/-- **Exact match with the unramified local factor of `RankinSelbergOne.rankinSelberg_eulerProduct_eq`**:
at any prime `p ∤ N` and `p ∤ |D|`, the local Rankin–Selberg factor
`(1 - η_{N,D}(p) p^{-(2s-1)})⁻¹ · ∑_{e ≥ 0} r_K(p^e) a(p^e) p^{-es}` equals the inverse of the
Witt Rankin–Selberg series evaluated at `X = p^{-s}`, namely
`(1 - a(p) p^{-s} + p^{1-2s})⁻¹ * (1 - χ_D(p) a(p) p^{-s} + p^{1-2s})⁻¹`. -/
theorem rankinSelberg_unramified_localFactor_eq_witt {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) {a : ℕ → ℂ} (ha : IsWeightTwoHeckeSeq N a)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = a p) (hprod : α * β = (p : ℂ))
    {s : ℂ} (hs : 1 < s.re) (hsr : LSeriesSummable (fun n ↦ rK hD n * a n) s) :
    (1 - etaND N hD p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
        (∑' e : ℕ, LSeries.term (fun n ↦ rK hD n * a n) s (p ^ e)) =
      (evalPowerSeries
        (wittSeries (((teichmuller α + teichmuller β) *
          (teichmuller (1 : ℂ) + teichmuller (chiD hD p)))).coeff)
        ((p : ℂ) ^ (-s)))⁻¹ ∧
    (1 - etaND N hD p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
        (∑' e : ℕ, LSeries.term (fun n ↦ rK hD n * a n) s (p ^ e)) =
      (1 - a p * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹ *
        (1 - chiD hD p * a p * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
  have ha_pow : ∀ r : ℕ, a (p ^ r) = heckeSeq (a p) (p : ℂ) r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      match r with
      | 0 => simp [ha.one, heckeSeq]
      | 1 => simp [heckeSeq]
      | r + 2 =>
        have hrec := ha.prime_pow_add_two p hp r
        simp only [hpN, ↓reduceIte] at hrec
        rw [hrec, ih (r + 1) (by omega), ih r (by omega), heckeSeq_add_two]
  have hr_pow : ∀ r : ℕ, rK hD (p ^ r) = heckeSeq (1 + chiD hD p) (chiD hD p) r := by
    have hone_add : ∀ (c : ℂ) (r : ℕ),
        heckeSeq (1 + c) c r = ∑ i ∈ Finset.range (r + 1), c ^ i := by
      intro c r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        match r with
        | 0 => simp [heckeSeq]
        | 1 => simp [heckeSeq, Finset.sum_range_succ]
        | r + 2 =>
          rw [heckeSeq_add_two, ih (r + 1) (by omega), ih r (by omega),
            Finset.sum_range_succ _ (r + 2), add_mul, one_mul, Finset.mul_sum, Finset.mul_sum]
          have hshift : ∑ x ∈ Finset.range (r + 2), c * c ^ x =
              c ^ (r + 2) + ∑ x ∈ Finset.range (r + 1), c * c ^ x := by
            rw [Finset.sum_range_succ, add_comm, ← pow_succ']
          rw [hshift]
          ring
    intro r
    rw [rK, Nat.sum_divisors_prime_pow hp, hone_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_pow, map_pow]
  have hη : etaND N hD p = chiD hD p := by
    have hcN : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN
    have hcD : Nat.Coprime p D.natAbs := hp.coprime_iff_not_dvd.mpr hpD
    have hisCop : IsCoprime (p : ℤ) ((N * D.natAbs : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hcN.mul_right hcD)
    simpa [etaND] using DirichletCharacter.changeLevel_eq_cast_of_dvd' (chiD hD)
      (dvd_mul_left D.natAbs N) hisCop
  set x : ℂ := (p : ℂ) ^ (-s)
  have hterm : ∀ e : ℕ, LSeries.term (fun n ↦ rK hD n * a n) s (p ^ e) =
      rsSeq (a p) (p : ℂ) (1 + chiD hD p) (chiD hD p) e * x ^ e := fun e ↦ by
    rw [TauCeti.LSeries.term_pow p hp.ne_zero e, ha_pow e, hr_pow e, rsSeq]
    ring
  have hSp : Summable fun e : ℕ ↦
      rsSeq (a p) (p : ℂ) (1 + chiD hD p) (chiD hD p) e * x ^ e :=
    (hsr.comp_injective (Nat.pow_right_injective hp.two_le)).congr hterm
  let coeff : ℕ → ℂ := fun j ↦
    if j = 0 then 1
    else if j = 1 then -e₁ (a p) (1 + chiD hD p)
    else if j = 2 then e₂ (a p) (p : ℂ) (1 + chiD hD p) (chiD hD p)
    else if j = 3 then -e₃ (a p) (p : ℂ) (1 + chiD hD p) (chiD hD p)
    else e₄ (p : ℂ) (chiD hD p)
  have hpoly : (1 - C (e₁ (a p) (1 + chiD hD p)) * X +
      C (e₂ (a p) (p : ℂ) (1 + chiD hD p) (chiD hD p)) * X ^ 2 -
      C (e₃ (a p) (p : ℂ) (1 + chiD hD p) (chiD hD p)) * X ^ 3 +
      C (e₄ (p : ℂ) (chiD hD p)) * X ^ 4 : ℂ⟦X⟧) =
      ∑ j ∈ Finset.range 5, C (coeff j) * X ^ j := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff]
    norm_num
    ring
  have hval : (1 - a p * x + (p : ℂ) * x ^ 2) *
      (1 - chiD hD p * a p * x + (chiD hD p) ^ 2 * (p : ℂ) * x ^ 2) =
      ∑ j ∈ Finset.range 5, coeff j * x ^ j := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff, e₁, e₂, e₃, e₄]
    norm_num
    ring
  have h1 := hasSum_coeff_mul_mk coeff 5 (rsSeq (a p) (p : ℂ) (1 + chiD hD p) (chiD hD p)) x hSp
  rw [← hpoly, rankin_local] at h1
  have hsat : (1 - a p * x + (p : ℂ) * x ^ 2) *
      (1 - chiD hD p * a p * x + (p : ℂ) * x ^ 2) *
      (∑' e : ℕ, rsSeq (a p) (p : ℂ) (1 + chiD hD p) (chiD hD p) e * x ^ e) =
      1 - (p : ℂ) * chiD hD p * x ^ 2 := by
    have h2 := h1.unique (hasSum_one_sub_C_mul_X_sq ((p : ℂ) * chiD hD p) x)
    rw [← hval, chiD_prime_sq_eq_one hD hp hpD, one_mul] at h2
    exact h2
  have hpx2 : (p : ℂ) * x ^ 2 = (p : ℂ) ^ (1 - 2 * s) := prime_mul_cpow_neg_two_mul hp s
  have hexp_neg : -(2 * s - 1) = 1 - 2 * s := by ring
  rw [hpx2, show (p : ℂ) * chiD hD p * x ^ 2 = chiD hD p * ((p : ℂ) * x ^ 2) by ring, hpx2] at hsat
  have hne_η : 1 - chiD hD p * (p : ℂ) ^ (1 - 2 * s) ≠ 0 := by
    intro h0
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hnorm : ‖chiD hD p * (p : ℂ) ^ (1 - 2 * s)‖ < 1 := by
      rw [norm_mul,
        show ((p : ℕ) : ℂ) = (((p : ℕ) : ℝ) : ℂ) from (Complex.ofReal_natCast p).symm,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hexp : (1 - 2 * s).re < 0 := by simp; linarith
      have hr : (p : ℝ) ^ (1 - 2 * s).re < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hexp
      have hχ1 : ‖chiD hD p‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      calc ‖chiD hD p‖ * (p : ℝ) ^ (1 - 2 * s).re
          ≤ 1 * (p : ℝ) ^ (1 - 2 * s).re := by gcongr
        _ < 1 := by linarith
    have : chiD hD p * (p : ℂ) ^ (1 - 2 * s) = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hprod_ne : (1 - a p * x + (p : ℂ) ^ (1 - 2 * s)) *
      (1 - chiD hD p * a p * x + (p : ℂ) ^ (1 - 2 * s)) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hsat
    exact hne_η hsat.symm
  have hT0 : (∑' e : ℕ, rsSeq (a p) (p : ℂ) (1 + chiD hD p) (chiD hD p) e * x ^ e) ≠ 0 :=
    fun h0 ↦ by
      rw [h0, mul_zero] at hsat
      exact hne_η hsat.symm
  have hmain : (1 - etaND N hD p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
      (∑' e : ℕ, LSeries.term (fun n ↦ rK hD n * a n) s (p ^ e)) =
      (1 - a p * x + (p : ℂ) ^ (1 - 2 * s))⁻¹ *
        (1 - chiD hD p * a p * x + (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
    rw [hη, hexp_neg, tsum_congr hterm, ← hsat]
    field_simp
  refine ⟨?_, hmain⟩
  rw [inv_evalPowerSeries_wittSeries_rankinSelberg ha hp hpN hD hpD hsum hprod s]
  exact hmain

/-- Automatic `LSeriesSummable` of `r_K · a_f` on `Re s > 3` for any weight-2 cusp form
`f ∈ S₂(Γ₀(N))`. -/
theorem LSeriesSummable_rK_mul_cuspForm {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable (fun n ↦ rK hD n * (qExpansion 1 f).coeff n) s := by
  have hf_O : (fun n : ℕ ↦ (qExpansion 1 f).coeff n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    have h := TauTrack.S69.ShimuraInputs.coeff_isBigO
      (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f
    simpa [show ((2 : ℤ) : ℝ) / 2 = 1 by norm_num] using h
  have hr_O : (fun n : ℕ ↦ rK hD n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    rw [one_mul, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [rK_zero]
    rw [rK]
    calc ‖∑ d ∈ n.divisors, chiD hD d‖
        ≤ ∑ d ∈ n.divisors, ‖chiD hD d‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ ↦ DirichletCharacter.norm_le_one _ _
      _ = (n.divisors.card : ℝ) := by simp
      _ ≤ (n : ℝ) := by
          have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
              Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)⟩
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
          exact_mod_cast hcard
  have hprod_O : (fun n : ℕ ↦ rK hD n * (qExpansion 1 f).coeff n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ) := by
    refine (hr_O.mul hf_O).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_add hn']
    norm_num
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((LSeries.abscissaOfAbsConv_le_of_isBigO_rpow hprod_O).trans_lt
      (by exact_mod_cast (show (2 : ℝ) + 1 < s.re by linarith)))

/-- **Witt Rankin–Selberg specialization to `eta11Form` (`11a1`, `N = 11`)**:
for any prime `p ≠ 11` with Satake roots `α + β = a₁₁(p)`, `α * β = p`, fundamental `D` with
`p ∤ |D|`, and `Re s > 3`, both the Witt polynomial identity and the unramified local Euler factor
match hold unconditionally. -/
theorem wittSeries_rankinSelberg_eta11Form {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11)
    {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = (qExpansion 1 TauTrack.eta11Form).coeff p)
    (hprod : α * β = (p : ℂ)) {s : ℂ} (hs : 3 < s.re) :
    wittSeries (((teichmuller α + teichmuller β) *
        (teichmuller (1 : ℂ) + teichmuller (chiD hD p)))).coeff =
      (1 - C ((qExpansion 1 TauTrack.eta11Form).coeff p) * X + C (p : ℂ) * X ^ 2) *
        (1 - C (chiD hD p * (qExpansion 1 TauTrack.eta11Form).coeff p) * X +
          C (p : ℂ) * X ^ 2) ∧
    (1 - etaND 11 hD p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
        (∑' e : ℕ,
          LSeries.term (fun n ↦ rK hD n * (qExpansion 1 TauTrack.eta11Form).coeff n) s (p ^ e)) =
      (1 - (qExpansion 1 TauTrack.eta11Form).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ *
        (1 - chiD hD p * (qExpansion 1 TauTrack.eta11Form).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
  have hpN : ¬ p ∣ 11 := fun hd ↦
    hp11 (((Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd).resolve_left hp.ne_one)
  refine ⟨wittSeries_rankinSelberg_weightTwo_thetaK isWeightTwoHeckeSeq_eta11Form hp hpN hD hpD
    hsum hprod, ?_⟩
  exact (rankinSelberg_unramified_localFactor_eq_witt hD isWeightTwoHeckeSeq_eta11Form hp hpN hpD
    hsum hprod (by linarith) (LSeriesSummable_rK_mul_cuspForm hD TauTrack.eta11Form hs)).2

/-- **Witt Rankin–Selberg specialization to `eta32FormGamma0` (`32a1`, `N = 32`)**:
for any odd prime `p ≠ 2` (`p ∤ 32`) with Satake roots `α + β = a₃₂(p)`, `α * β = p`, fundamental
`D` with `p ∤ |D|`, and `Re s > 3`. -/
theorem wittSeries_rankinSelberg_eta32FormGamma0 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = (qExpansion 1 eta32FormGamma0).coeff p)
    (hprod : α * β = (p : ℂ)) {s : ℂ} (hs : 3 < s.re) :
    wittSeries (((teichmuller α + teichmuller β) *
        (teichmuller (1 : ℂ) + teichmuller (chiD hD p)))).coeff =
      (1 - C ((qExpansion 1 eta32FormGamma0).coeff p) * X + C (p : ℂ) * X ^ 2) *
        (1 - C (chiD hD p * (qExpansion 1 eta32FormGamma0).coeff p) * X +
          C (p : ℂ) * X ^ 2) ∧
    (1 - etaND 32 hD p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
        (∑' e : ℕ,
          LSeries.term (fun n ↦ rK hD n * (qExpansion 1 eta32FormGamma0).coeff n) s (p ^ e)) =
      (1 - (qExpansion 1 eta32FormGamma0).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ *
        (1 - chiD hD p * (qExpansion 1 eta32FormGamma0).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
  have hpN : ¬ p ∣ 32 := fun hd ↦ by
    have hd2 : p ∣ 2 ^ 5 := hd
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd2)).resolve_left hp.ne_one)
  refine ⟨wittSeries_rankinSelberg_weightTwo_thetaK isWeightTwoHeckeSeq_eta32FormGamma0 hp hpN hD
    hpD hsum hprod, ?_⟩
  exact (rankinSelberg_unramified_localFactor_eq_witt hD isWeightTwoHeckeSeq_eta32FormGamma0 hp
    hpN hpD hsum hprod (by linarith) (LSeriesSummable_rK_mul_cuspForm hD eta32FormGamma0 hs)).2

/-- **Witt Rankin–Selberg specialization to `cusp37b` (`37b1`, `N = 37`)**:
for any prime `p ≠ 37` with Satake roots `α + β = a₃₇b(p)`, `α * β = p`, fundamental `D` with
`p ∤ |D|`, and `Re s > 3`. -/
theorem wittSeries_rankinSelberg_cusp37b {p : ℕ} (hp : p.Prime) (hp37 : p ≠ 37)
    {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = (qExpansion 1 cusp37b).coeff p)
    (hprod : α * β = (p : ℂ)) {s : ℂ} (hs : 3 < s.re) :
    wittSeries (((teichmuller α + teichmuller β) *
        (teichmuller (1 : ℂ) + teichmuller (chiD hD p)))).coeff =
      (1 - C ((qExpansion 1 cusp37b).coeff p) * X + C (p : ℂ) * X ^ 2) *
        (1 - C (chiD hD p * (qExpansion 1 cusp37b).coeff p) * X +
          C (p : ℂ) * X ^ 2) ∧
    (1 - etaND 37 hD p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
        (∑' e : ℕ,
          LSeries.term (fun n ↦ rK hD n * (qExpansion 1 cusp37b).coeff n) s (p ^ e)) =
      (1 - (qExpansion 1 cusp37b).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ *
        (1 - chiD hD p * (qExpansion 1 cusp37b).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
  have hpN : ¬ p ∣ 37 := fun hd ↦
    hp37 (((Nat.dvd_prime (by decide : Nat.Prime 37)).mp hd).resolve_left hp.ne_one)
  refine ⟨wittSeries_rankinSelberg_weightTwo_thetaK isWeightTwoHeckeSeq_cusp37b hp hpN hD hpD
    hsum hprod, ?_⟩
  exact (rankinSelberg_unramified_localFactor_eq_witt hD isWeightTwoHeckeSeq_cusp37b hp hpN hpD
    hsum hprod (by linarith) (LSeriesSummable_rK_mul_cuspForm hD cusp37b hs)).2


/-! ## Section 2: Closing `S57(g)` — Cauchy–Dirichlet Square-Class Ray Module & Witt Virtual Vector -/

/-- The Möbius-twisted Dirichlet inverse `d ↦ μ(d) χ_D(d) d^{λ−1}` of `chiDTwistAF D hD lam`
in `ArithmeticFunction ℂ`. -/
noncomputable def chiDTwistInvAF (D : ℤ) (hD : Int.IsFundamentalDiscr D) (lam : ℕ) :
    ArithmeticFunction ℂ :=
  ⟨fun d ↦ (ArithmeticFunction.moebius d : ℂ) * chiD hD d * (d : ℂ) ^ (lam - 1), by simp⟩

@[simp]
theorem chiDTwistInvAF_apply (D : ℤ) (hD : Int.IsFundamentalDiscr D) (lam d : ℕ) :
    chiDTwistInvAF D hD lam d =
      (ArithmeticFunction.moebius d : ℂ) * chiD hD d * (d : ℂ) ^ (lam - 1) :=
  rfl

theorem chiDTwistAF_eq_chiD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ) {d : ℕ}
    (hd : d ≠ 0) :
    chiDTwistAF D hD lam d = chiD hD d * (d : ℂ) ^ (lam - 1) := by
  rw [chiDTwistAF_apply_of_ne_zero hD lam hd, chiD, fundamentalDiscriminantCharCast_apply]

theorem chiDTwistInvAF_eq_moebius_pmul (D : ℤ) (hD : Int.IsFundamentalDiscr D) (lam : ℕ) :
    chiDTwistInvAF D hD lam =
      ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ).pmul
        (chiDTwistAF D hD lam) := by
  ext d
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [pmul_apply, intCoe_apply, chiDTwistAF_eq_chiD hD lam hd, chiDTwistInvAF_apply, mul_assoc]

theorem isMultiplicative_chiDTwistInvAF {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ) :
    (chiDTwistInvAF D hD lam).IsMultiplicative := by
  rw [chiDTwistInvAF_eq_moebius_pmul]
  exact ArithmeticFunction.isMultiplicative_moebius.intCast.pmul
    (isMultiplicative_chiDTwistAF hD lam)

theorem chiDTwistAF_pow {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ) {p : ℕ}
    (hp : p ≠ 0) (k : ℕ) :
    chiDTwistAF D hD lam (p ^ k) = (chiDTwistAF D hD lam p) ^ k := by
  rw [chiDTwistAF_eq_chiD hD lam (pow_ne_zero k hp), chiDTwistAF_eq_chiD hD lam hp]
  simp only [Nat.cast_pow, map_pow]
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k]

/-- At any prime `p`, the Bell series of `chiDTwistAF D hD lam` is `(1 - χ_D(p) p^{λ−1} X)⁻¹`. -/
theorem bell_chiDTwistAF_mul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ) {p : ℕ}
    (hp : p.Prime) :
    TauTrack.bell p (chiDTwistAF D hD lam) *
      (1 - C (chiD hD p * (p : ℂ) ^ (lam - 1)) * X) = 1 := by
  have h1 : (1 - C (chiD hD p * (p : ℂ) ^ (lam - 1)) * X : ℂ⟦X⟧) =
      TauTrack.heckePoly (chiDTwistAF D hD lam p) 0 := by
    simp [TauTrack.heckePoly, chiDTwistAF_eq_chiD hD lam hp.ne_zero]
  rw [h1]
  refine TauTrack.bell_mul_heckePoly_eq_one_iff.mpr
    ⟨(isMultiplicative_chiDTwistAF hD lam).map_one, rfl, fun e ↦ ?_⟩
  rw [chiDTwistAF_pow hD lam hp.ne_zero (e + 2), chiDTwistAF_pow hD lam hp.ne_zero (e + 1)]
  ring

/-- At any prime `p`, the Bell series of `chiDTwistInvAF D hD lam` is the linear Teichmüller
factor `1 - χ_D(p) p^{λ−1} X = E([χ_D(p) p^{λ−1}])`. -/
theorem bell_chiDTwistInvAF {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ) {p : ℕ}
    (hp : p.Prime) :
    TauTrack.bell p (chiDTwistInvAF D hD lam) =
      1 - C (chiD hD p * (p : ℂ) ^ (lam - 1)) * X := by
  ext k
  rw [TauTrack.coeff_bell, chiDTwistInvAF_apply, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases k with _ | _ | k
  · simp
  · simp [ArithmeticFunction.moebius_apply_prime hp]
  · rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp

theorem bell_chiDTwistInvAF_eq_wittSeries {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ)
    {p : ℕ} (hp : p.Prime) :
    TauTrack.bell p (chiDTwistInvAF D hD lam) =
      wittSeries (teichmuller (chiD hD p * (p : ℂ) ^ (lam - 1))).coeff := by
  rw [bell_chiDTwistInvAF hD lam hp, wittSeries_teichmuller]

/-- **Right Dirichlet inverse**: `chiDTwistAF D hD lam * chiDTwistInvAF D hD lam = 1` in the
Dirichlet convolution ring `ArithmeticFunction ℂ`. -/
theorem chiDTwistAF_mul_chiDTwistInvAF {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ) :
    chiDTwistAF D hD lam * chiDTwistInvAF D hD lam = 1 := by
  refine TauTrack.eq_of_bell_eq
    ((isMultiplicative_chiDTwistAF hD lam).mul (isMultiplicative_chiDTwistInvAF hD lam))
    ArithmeticFunction.isMultiplicative_one fun p hp ↦ ?_
  rw [TauTrack.bell_mul hp, bell_chiDTwistInvAF hD lam hp, bell_chiDTwistAF_mul hD lam hp,
    TauTrack.bell_one hp.one_lt]

/-- **Left Dirichlet inverse**: `chiDTwistInvAF D hD lam * chiDTwistAF D hD lam = 1` in the
Dirichlet convolution ring `ArithmeticFunction ℂ`. -/
theorem chiDTwistInvAF_mul_chiDTwistAF {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ) :
    chiDTwistInvAF D hD lam * chiDTwistAF D hD lam = 1 := by
  refine TauTrack.eq_of_bell_eq
    ((isMultiplicative_chiDTwistInvAF hD lam).mul (isMultiplicative_chiDTwistAF hD lam))
    ArithmeticFunction.isMultiplicative_one fun p hp ↦ ?_
  rw [TauTrack.bell_mul hp, bell_chiDTwistInvAF hD lam hp, mul_comm,
    bell_chiDTwistAF_mul hD lam hp, TauTrack.bell_one hp.one_lt]

/-- **The Kohnen–Zagier square-class ray multiplier**:
`kzRayFactor D hD lam aF := chiDTwistInvAF D hD lam * aF` in `ArithmeticFunction ℂ`, i.e.,
`m ↦ ∑_{d ∣ m} μ(d) χ_D(d) d^{λ−1} a_F(m / d)`. -/
noncomputable def kzRayFactor (D : ℤ) (hD : Int.IsFundamentalDiscr D) (lam : ℕ)
    (aF : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  chiDTwistInvAF D hD lam * aF

/-- Explicit divisor-sum formula for `kzRayFactor`. -/
theorem kzRayFactor_apply {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ)
    (aF : ArithmeticFunction ℂ) (m : ℕ) :
    kzRayFactor D hD lam aF m =
      ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℂ) * chiD hD d * (d : ℂ) ^ (lam - 1) * aF (m / d) := by
  rw [kzRayFactor, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ chiDTwistInvAF D hD lam x * aF y)]
  rfl

/-- At `D = 1`, `χ₁ = 1` everywhere, so
`kzRayFactor 1 hD₁ lam aF m = ∑_{d ∣ m} μ(d) d^{λ−1} a_F(m / d)`. -/
theorem kzRayFactor_one_apply (lam : ℕ) (aF : ArithmeticFunction ℂ) (m : ℕ) :
    kzRayFactor 1 Int.isFundamentalDiscr_one lam aF m =
      ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (lam - 1) * aF (m / d) := by
  have : Subsingleton (ZMod (1 : ℤ).natAbs) := by
    change Subsingleton (ZMod 1)
    infer_instance
  rw [kzRayFactor_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h1 : (d : ZMod (1 : ℤ).natAbs) = 1 := Subsingleton.elim _ _
  rw [h1, map_one, mul_one]

/-- **Multiplicativity of the square-class ray multiplier**: if `aF` is multiplicative, then
`kzRayFactor D hD lam aF` is multiplicative. -/
theorem isMultiplicative_kzRayFactor {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ)
    {aF : ArithmeticFunction ℂ} (haF : aF.IsMultiplicative) :
    (kzRayFactor D hD lam aF).IsMultiplicative :=
  (isMultiplicative_chiDTwistInvAF hD lam).mul haF

@[simp]
theorem kzRayFactor_at_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ)
    {aF : ArithmeticFunction ℂ} (haF : aF.IsMultiplicative) :
    kzRayFactor D hD lam aF 1 = 1 :=
  (isMultiplicative_kzRayFactor hD lam haF).map_one

/-- Twisting `kzRayFactor` back by `chiDTwistAF` recovers `aF`. -/
theorem chiDTwistAF_mul_kzRayFactor {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ)
    (aF : ArithmeticFunction ℂ) :
    chiDTwistAF D hD lam * kzRayFactor D hD lam aF = aF := by
  rw [kzRayFactor, ← mul_assoc, chiDTwistAF_mul_chiDTwistInvAF, one_mul]

/-- **Local Bell/Witt series identity of `kzRayFactor`**:
for any multiplicative level-one weight-`2λ` Hecke sequence `aF` satisfying the prime-power
Hecke recursion at `p`,
`(1 - a_F(p) X + p^{2λ−1} X²) · bell_p(kzRayFactor D hD λ a_F) = 1 - χ_D(p) p^{λ−1} X`. -/
theorem heckePoly_mul_bell_kzRayFactor {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ)
    {aF : ArithmeticFunction ℂ} (haF : aF.IsMultiplicative) {p : ℕ} (hp : p.Prime)
    (hrec : ∀ e : ℕ, aF (p ^ (e + 2)) =
      aF p * aF (p ^ (e + 1)) - (p : ℂ) ^ (2 * lam - 1) * aF (p ^ e)) :
    (1 - C (aF p) * X + C ((p : ℂ) ^ (2 * lam - 1)) * X ^ 2) *
        TauTrack.bell p (kzRayFactor D hD lam aF) =
      1 - C (chiD hD p * (p : ℂ) ^ (lam - 1)) * X := by
  have hba : TauTrack.bell p aF * TauTrack.heckePoly (aF p) ((p : ℂ) ^ (2 * lam - 1)) = 1 :=
    TauTrack.bell_mul_heckePoly_of_isMultiplicative haF hrec
  rw [kzRayFactor, TauTrack.bell_mul hp, bell_chiDTwistInvAF hD lam hp, ← TauTrack.heckePoly]
  calc TauTrack.heckePoly (aF p) ((p : ℂ) ^ (2 * lam - 1)) *
        ((1 - C (chiD hD p * (p : ℂ) ^ (lam - 1)) * X) * TauTrack.bell p aF)
      = (1 - C (chiD hD p * (p : ℂ) ^ (lam - 1)) * X) *
          (TauTrack.bell p aF * TauTrack.heckePoly (aF p) ((p : ℂ) ^ (2 * lam - 1))) := by ring
    _ = 1 - C (chiD hD p * (p : ℂ) ^ (lam - 1)) * X := by rw [hba, mul_one]

/-- **The virtual Witt vector of the square-class ray (`ROADMAP.md` `S57(g)`)**:
`[α_p] + [β_p] - [χ_D(p) p^{λ−1}] ∈ BigWittVector ⊤ ℂ`. -/
noncomputable def kzRayWittVec (D : ℤ) (hD : Int.IsFundamentalDiscr D) (lam p : ℕ)
    (α β : ℂ) : BigWittVector ⊤ ℂ :=
  teichmuller α + teichmuller β - teichmuller (chiD hD p * (p : ℂ) ^ (lam - 1))

/-- Adding `[χ_D(p) p^{λ−1}]` to the virtual Witt vector of the ray recovers `[α_p] + [β_p]`. -/
theorem kzRayWittVec_add_teichmuller (D : ℤ) (hD : Int.IsFundamentalDiscr D) (lam p : ℕ)
    (α β : ℂ) :
    kzRayWittVec D hD lam p α β + teichmuller (chiD hD p * (p : ℂ) ^ (lam - 1)) =
      teichmuller α + teichmuller β :=
  sub_add_cancel _ _

/-- **Witt series of the virtual ray vector (`S57(g)`)**:
for Satake parameters `α + β = a_F(p)` and `α * β = p^{2λ−1}`, the Witt series
`E([α] + [β] - [χ_D(p) p^{λ−1}])` is the exact power-series inverse of the Bell series
`bell_p(kzRayFactor D hD λ a_F)`. -/
theorem wittSeries_kzRayWittVec_mul_bell {D : ℤ} (hD : Int.IsFundamentalDiscr D) (lam : ℕ)
    {aF : ArithmeticFunction ℂ} (haF : aF.IsMultiplicative) {p : ℕ} (hp : p.Prime)
    (hrec : ∀ e : ℕ, aF (p ^ (e + 2)) =
      aF p * aF (p ^ (e + 1)) - (p : ℂ) ^ (2 * lam - 1) * aF (p ^ e))
    {α β : ℂ} (hsum : α + β = aF p) (hprod : α * β = (p : ℂ) ^ (2 * lam - 1)) :
    wittSeries (kzRayWittVec D hD lam p α β).coeff *
      TauTrack.bell p (kzRayFactor D hD lam aF) = 1 := by
  set T : ℂ⟦X⟧ := 1 - C (chiD hD p * (p : ℂ) ^ (lam - 1)) * X
  have hw : wittSeries (kzRayWittVec D hD lam p α β).coeff * T =
      1 - C (aF p) * X + C ((p : ℂ) ^ (2 * lam - 1)) * X ^ 2 := by
    have hadd := wittSeries_add (kzRayWittVec D hD lam p α β)
      (teichmuller (chiD hD p * (p : ℂ) ^ (lam - 1)))
    rw [kzRayWittVec_add_teichmuller, ← heckePoly_eq_wittSeries, hsum, hprod,
      wittSeries_teichmuller] at hadd
    exact hadd.symm
  have hTinv : TauTrack.bell p (chiDTwistAF D hD lam) * T = 1 :=
    bell_chiDTwistAF_mul hD lam hp
  have hbell := heckePoly_mul_bell_kzRayFactor hD lam haF hp hrec
  rw [← hw] at hbell
  calc wittSeries (kzRayWittVec D hD lam p α β).coeff *
        TauTrack.bell p (kzRayFactor D hD lam aF)
      = (wittSeries (kzRayWittVec D hD lam p α β).coeff *
          TauTrack.bell p (kzRayFactor D hD lam aF)) *
          (TauTrack.bell p (chiDTwistAF D hD lam) * T) := by rw [hTinv, mul_one]
    _ = ((wittSeries (kzRayWittVec D hD lam p α β).coeff * T) *
          TauTrack.bell p (kzRayFactor D hD lam aF)) *
          TauTrack.bell p (chiDTwistAF D hD lam) := by ring
    _ = T * TauTrack.bell p (chiDTwistAF D hD lam) := by rw [hbell]
    _ = 1 := by rw [mul_comm, hTinv]

/-! ### The six 1D level-one eigenform `ArithmeticFunction ℂ`s -/

/-- The `q`-expansion Fourier coefficients of a level-one cusp form `F ∈ S_k(SL(2, ℤ))` packaged
as an `ArithmeticFunction ℂ`. -/
noncomputable def cuspFormAF {k : ℤ} (F : CuspForm 𝒮ℒ k) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ (qExpansion 1 F).coeff n,
    CuspFormClass.qExpansion_coeff_zero F one_pos one_mem_strictPeriods_SL⟩

@[simp]
theorem cuspFormAF_apply {k : ℤ} (F : CuspForm 𝒮ℒ k) (n : ℕ) :
    cuspFormAF F n = (qExpansion 1 F).coeff n :=
  rfl

/-- Any normalized generator `F` (`a₁(F) = 1`) of a one-dimensional level-one cusp space
`S_{2λ}(SL(2, ℤ))` is automatically a full Hecke eigenform: `cuspFormAF F` is multiplicative and
satisfies the weight-`2λ` Hecke recursion and Bell/Witt ray identity at every prime `p`. -/
theorem cuspFormAF_hecke_of_dim_one {lam : ℕ} (hlam : 1 ≤ lam)
    (F : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ))
    (hF1 : (qExpansion 1 F).coeff 1 = 1)
    (hdim : ∀ g : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ), g = (qExpansion 1 g).coeff 1 • F) :
    (cuspFormAF F).IsMultiplicative ∧
      (∀ (p : ℕ), p.Prime → ∀ e : ℕ, cuspFormAF F (p ^ (e + 2)) =
        cuspFormAF F p * cuspFormAF F (p ^ (e + 1)) -
          (p : ℂ) ^ (2 * lam - 1) * cuspFormAF F (p ^ e)) ∧
      (∀ (p : ℕ), p.Prime →
        TauTrack.bell p (cuspFormAF F) *
          TauTrack.heckePoly (cuspFormAF F p) ((p : ℂ) ^ (2 * lam - 1)) = 1) := by
  have heigen : ∀ n : ℕ, n ≠ 0 →
      heckeSeries ((2 * lam : ℕ) : ℤ) n (qExpansion 1 F) = cuspFormAF F n • qExpansion 1 F := by
    intro n hn
    have : NeZero n := ⟨hn⟩
    set g := TauCeti.heckeTCuspLevelOne ((2 * lam : ℕ) : ℤ) n F
    have hqg : ∀ m : ℕ, (qExpansion 1 g).coeff m =
        PowerSeries.coeff m (heckeSeries ((2 * lam : ℕ) : ℤ) n (qExpansion 1 F)) := fun m ↦ by
      rw [TauCeti.qExpansion_coeff_heckeTCuspLevelOne, coeff_heckeSeries]
    have hg1 : (qExpansion 1 g).coeff 1 = cuspFormAF F n := by
      rw [hqg 1, coeff_one_heckeSeries, cuspFormAF_apply]
    have hgeq : g = cuspFormAF F n • F := by
      rw [← hg1]
      exact hdim g
    ext m
    rw [← hqg m, hgeq, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  have h1ne : PowerSeries.coeff 1 (qExpansion 1 F) ≠ 0 := by rw [hF1]; exact one_ne_zero
  obtain ⟨_, hmult, hbell⟩ := heckeSeries_eigen ((2 * lam : ℕ) : ℤ) h1ne heigen
  have hzpow : ∀ p : ℕ, (p : ℂ) ^ (((2 * lam : ℕ) : ℤ) - 1) = (p : ℂ) ^ (2 * lam - 1) :=
    fun p ↦ by
      rw [show (((2 * lam : ℕ) : ℤ) - 1) = ((2 * lam - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hbell' : ∀ p : ℕ, p.Prime →
      TauTrack.bell p (cuspFormAF F) *
        TauTrack.heckePoly (cuspFormAF F p) ((p : ℂ) ^ (2 * lam - 1)) = 1 := fun p hp ↦ by
    rw [← hzpow p]
    exact hbell p hp
  refine ⟨hmult, fun p hp ↦ (TauTrack.bell_mul_heckePoly_eq_one_iff.mp (hbell' p hp)).2.2,
    hbell'⟩

/-- Fourier coefficients of `Δ ∈ S₁₂` (`λ = 6`, Ramanujan's `τ`) as an `ArithmeticFunction ℂ`. -/
noncomputable abbrev deltaAF : ArithmeticFunction ℂ := cuspFormAF deltaForm

/-- Fourier coefficients of `ΔE₄ ∈ S₁₆` (`λ = 8`) as an `ArithmeticFunction ℂ`. -/
noncomputable abbrev deltaE4AF : ArithmeticFunction ℂ := cuspFormAF deltaE4Form

/-- Fourier coefficients of `ΔE₄² ∈ S₂₀` (`λ = 10`) as an `ArithmeticFunction ℂ`. -/
noncomputable abbrev deltaE4SqAF : ArithmeticFunction ℂ := cuspFormAF deltaE4SqForm

/-- Fourier coefficients of `ΔE₆ ∈ S₁₈` (`λ = 9`) as an `ArithmeticFunction ℂ`. -/
noncomputable abbrev deltaE6AF : ArithmeticFunction ℂ := cuspFormAF deltaE6

/-- Fourier coefficients of `ΔE₄E₆ ∈ S₂₂` (`λ = 11`) as an `ArithmeticFunction ℂ`. -/
noncomputable abbrev deltaE10AF : ArithmeticFunction ℂ := cuspFormAF deltaE10

/-- Fourier coefficients of `ΔE₄²E₆ ∈ S₂₆` (`λ = 13`) as an `ArithmeticFunction ℂ`. -/
noncomputable abbrev deltaE14AF : ArithmeticFunction ℂ := cuspFormAF deltaE14

theorem deltaAF_eq_ramanujanTau (n : ℕ) :
    deltaAF n = (TauTrack.ramanujanTau n : ℂ) := by
  rw [cuspFormAF_apply, deltaForm, CuspForm.coe_discriminant, TauTrack.ramanujanTau_spec]

theorem deltaE6AF_eq_dE6 (n : ℕ) : deltaE6AF n = dE6 n := coeff_deltaE6 n

theorem deltaE10AF_eq_dE10 (n : ℕ) : deltaE10AF n = dE10 n := coeff_deltaE10 n

theorem deltaE14AF_eq_dE14 (n : ℕ) : deltaE14AF n = dE14 n := coeff_deltaE14 n

private theorem cuspForm_eq_smul_deltaE6 (g : CuspForm 𝒮ℒ ((2 * 9 : ℕ) : ℤ)) :
    g = (qExpansion 1 g).coeff 1 • deltaE6 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_discriminant_mul_E₆ (g : CuspForm 𝒮ℒ 18)
  have h1 : (qExpansion 1 g).coeff 1 = c := by
    rw [coeff_eq_of_eq_smul _ hc 1, dE6_one, mul_one]
  apply DFunLike.ext
  intro z
  rw [smul_apply, smul_eq_mul, h1, hc z]
  have hd : deltaE6 z = ModularForm.discriminant z * E₆ z := by
    rw [deltaE6, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, shkCusp_hTen_apply]
    field_simp
  rw [hd]

private theorem cuspForm_eq_smul_deltaE10 (g : CuspForm 𝒮ℒ ((2 * 11 : ℕ) : ℤ)) :
    g = (qExpansion 1 g).coeff 1 • deltaE10 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_discriminant_mul_E₁₀ (g : CuspForm 𝒮ℒ 22)
  have h1 : (qExpansion 1 g).coeff 1 = c := by
    rw [coeff_eq_of_eq_smul_E₁₀ _ hc 1, dE10_one, mul_one]
  apply DFunLike.ext
  intro z
  rw [smul_apply, smul_eq_mul, h1, hc z, deltaE10_apply]

private theorem cuspForm_eq_smul_deltaE14 (g : CuspForm 𝒮ℒ ((2 * 13 : ℕ) : ℤ)) :
    g = (qExpansion 1 g).coeff 1 • deltaE14 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_discriminant_mul_E₁₄ (g : CuspForm 𝒮ℒ 26)
  have h1 : (qExpansion 1 g).coeff 1 = c := by
    rw [coeff_eq_of_eq_smul_E₁₄ _ hc 1, dE14_one, mul_one]
  apply DFunLike.ext
  intro z
  rw [smul_apply, smul_eq_mul, h1, hc z, deltaE14_apply]

theorem isMultiplicative_deltaAF : deltaAF.IsMultiplicative :=
  (cuspFormAF_hecke_of_dim_one (lam := 6) (by norm_num) deltaForm
    coeff_deltaForm_one cuspForm_eq_smul_deltaForm).1

theorem isMultiplicative_deltaE4AF : deltaE4AF.IsMultiplicative :=
  (cuspFormAF_hecke_of_dim_one (lam := 8) (by norm_num) deltaE4Form
    coeff_deltaE4Form_one cuspForm_eq_smul_deltaE4Form).1

theorem isMultiplicative_deltaE4SqAF : deltaE4SqAF.IsMultiplicative :=
  (cuspFormAF_hecke_of_dim_one (lam := 10) (by norm_num) deltaE4SqForm
    coeff_deltaE4SqForm_one cuspForm_eq_smul_deltaE4SqForm).1

theorem isMultiplicative_deltaE6AF : deltaE6AF.IsMultiplicative :=
  (cuspFormAF_hecke_of_dim_one (lam := 9) (by norm_num) deltaE6
    (by rw [coeff_deltaE6, dE6_one]) cuspForm_eq_smul_deltaE6).1

theorem isMultiplicative_deltaE10AF : deltaE10AF.IsMultiplicative :=
  (cuspFormAF_hecke_of_dim_one (lam := 11) (by norm_num) deltaE10
    (by rw [coeff_deltaE10, dE10_one]) cuspForm_eq_smul_deltaE10).1

theorem isMultiplicative_deltaE14AF : deltaE14AF.IsMultiplicative :=
  (cuspFormAF_hecke_of_dim_one (lam := 13) (by norm_num) deltaE14
    (by rw [coeff_deltaE14, dE14_one]) cuspForm_eq_smul_deltaE14).1

theorem heckePoly_mul_bell_kzRayFactor_deltaAF {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    (1 - C (deltaAF p) * X + C ((p : ℂ) ^ 11) * X ^ 2) *
        TauTrack.bell p (kzRayFactor D hD 6 deltaAF) =
      1 - C (chiD hD p * (p : ℂ) ^ 5) * X :=
  heckePoly_mul_bell_kzRayFactor hD 6 isMultiplicative_deltaAF hp
    ((cuspFormAF_hecke_of_dim_one (lam := 6) (by norm_num) deltaForm
      coeff_deltaForm_one cuspForm_eq_smul_deltaForm).2.1 p hp)

theorem heckePoly_mul_bell_kzRayFactor_deltaE4AF {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    (1 - C (deltaE4AF p) * X + C ((p : ℂ) ^ 15) * X ^ 2) *
        TauTrack.bell p (kzRayFactor D hD 8 deltaE4AF) =
      1 - C (chiD hD p * (p : ℂ) ^ 7) * X :=
  heckePoly_mul_bell_kzRayFactor hD 8 isMultiplicative_deltaE4AF hp
    ((cuspFormAF_hecke_of_dim_one (lam := 8) (by norm_num) deltaE4Form
      coeff_deltaE4Form_one cuspForm_eq_smul_deltaE4Form).2.1 p hp)

theorem heckePoly_mul_bell_kzRayFactor_deltaE4SqAF {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    (1 - C (deltaE4SqAF p) * X + C ((p : ℂ) ^ 19) * X ^ 2) *
        TauTrack.bell p (kzRayFactor D hD 10 deltaE4SqAF) =
      1 - C (chiD hD p * (p : ℂ) ^ 9) * X :=
  heckePoly_mul_bell_kzRayFactor hD 10 isMultiplicative_deltaE4SqAF hp
    ((cuspFormAF_hecke_of_dim_one (lam := 10) (by norm_num) deltaE4SqForm
      coeff_deltaE4SqForm_one cuspForm_eq_smul_deltaE4SqForm).2.1 p hp)

theorem heckePoly_mul_bell_kzRayFactor_deltaE6AF {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    (1 - C (deltaE6AF p) * X + C ((p : ℂ) ^ 17) * X ^ 2) *
        TauTrack.bell p (kzRayFactor D hD 9 deltaE6AF) =
      1 - C (chiD hD p * (p : ℂ) ^ 8) * X :=
  heckePoly_mul_bell_kzRayFactor hD 9 isMultiplicative_deltaE6AF hp
    ((cuspFormAF_hecke_of_dim_one (lam := 9) (by norm_num) deltaE6
      (by rw [coeff_deltaE6, dE6_one]) cuspForm_eq_smul_deltaE6).2.1 p hp)

theorem heckePoly_mul_bell_kzRayFactor_deltaE10AF {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    (1 - C (deltaE10AF p) * X + C ((p : ℂ) ^ 21) * X ^ 2) *
        TauTrack.bell p (kzRayFactor D hD 11 deltaE10AF) =
      1 - C (chiD hD p * (p : ℂ) ^ 10) * X :=
  heckePoly_mul_bell_kzRayFactor hD 11 isMultiplicative_deltaE10AF hp
    ((cuspFormAF_hecke_of_dim_one (lam := 11) (by norm_num) deltaE10
      (by rw [coeff_deltaE10, dE10_one]) cuspForm_eq_smul_deltaE10).2.1 p hp)

theorem heckePoly_mul_bell_kzRayFactor_deltaE14AF {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    (1 - C (deltaE14AF p) * X + C ((p : ℂ) ^ 25) * X ^ 2) *
        TauTrack.bell p (kzRayFactor D hD 13 deltaE14AF) =
      1 - C (chiD hD p * (p : ℂ) ^ 12) * X :=
  heckePoly_mul_bell_kzRayFactor hD 13 isMultiplicative_deltaE14AF hp
    ((cuspFormAF_hecke_of_dim_one (lam := 13) (by norm_num) deltaE14
      (by rw [coeff_deltaE14, dE14_one]) cuspForm_eq_smul_deltaE14).2.1 p hp)

/-! ### Extraction of the all-conductor square-class ray identity from `shkLiftPos` and `shkLift` -/

/-- The square-class ray `m ↦ c(t m²)` of a `ℕ`-indexed Fourier sequence `c : ℕ → ℂ`. -/
def posRayAF (c : ℕ → ℂ) (t : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun m ↦ if m = 0 then 0 else c (t * m ^ 2), by simp⟩

theorem posRayAF_apply (c : ℕ → ℂ) (t : ℕ) {m : ℕ} (hm : m ≠ 0) :
    posRayAF c t m = c (t * m ^ 2) := by
  simp [posRayAF, hm]

private theorem mul_smul_af (c : ℂ) (f g : ArithmeticFunction ℂ) :
    f * (c • g) = c • (f * g) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- **Generic positive-discriminant square-class ray extraction (`D > 0`, incl. `D = 1`)**:
if `Φ_D(H) = C_λ^{(D)} c(D) · F` (automatic whenever `S_{2λ}(SL(2, ℤ)) = ℂ · F` with `a₁(F) = 1`),
Möbius–Dirichlet inversion via `chiDTwistInvAF_mul_chiDTwistAF` gives
`H.coeff (|D| m²) = H.coeff |D| * kzRayFactor D hD λ (cuspFormAF F) m` for every `m ≥ 1`. -/
theorem posPlusCuspForm_coeff_squareClass_of_dim_one {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) {lam : ℕ} (hlam : 2 ≤ lam) (he : Even lam)
    (H : PosPlusCuspForm lam) (F : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ))
    (hfdim : ∀ g : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ), g = (qExpansion 1 g).coeff 1 • F)
    {m : ℕ} (hm : 1 ≤ m) :
    H.coeff (D.natAbs * m ^ 2) = H.coeff D.natAbs * kzRayFactor D hD lam (cuspFormAF F) m := by
  set g := shkCuspPosAllD hD hDpos H hlam he
  have hg1 : (qExpansion 1 g).coeff 1 = liftCDPos D.natAbs lam * H.coeff D.natAbs := by
    have h := qExpansion_coeff_shkCuspPosAllD hD hDpos H hlam he 1
    rwa [Nat.cast_one, liftCoeffPos_one] at h
  have hgeq : g = (liftCDPos D.natAbs lam * H.coeff D.natAbs) • F := by
    rw [← hg1]
    exact hfdim g
  have hconv : chiDTwistAF D hD lam * posRayAF H.coeff D.natAbs =
      H.coeff D.natAbs • cuspFormAF F := by
    ext N
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    have hqN := congrArg (fun φ : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) ↦ (qExpansion 1 φ).coeff N) hgeq
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_shkCuspPosAllD hD hDpos H hlam he N] at hqN
    have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    simp only [liftCoeffPos, hNpos, ↓reduceIte, Int.toNat_natCast] at hqN
    have hsum_eq :
        (∑ x ∈ N.divisorsAntidiagonal,
          (fundamentalDiscriminantChar D hD (x.1 : ZMod D.natAbs) : ℂ) *
            (x.1 : ℂ) ^ (lam - 1) * H.coeff (D.natAbs * x.2 ^ 2)) =
        (chiDTwistAF D hD lam * posRayAF H.coeff D.natAbs) N := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hmul : x.1 * x.2 ≠ 0 := by
        rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
        exact hN
      have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul hmul
      have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul hmul
      rw [chiDTwistAF_apply_of_ne_zero hD lam hx1, posRayAF_apply H.coeff D.natAbs hx2]
    rw [hsum_eq, mul_assoc] at hqN
    have hCne : liftCDPos D.natAbs lam ≠ 0 :=
      liftCDPos_ne_zero (Int.natAbs_pos.mpr hDpos.ne') lam
    exact mul_left_cancel₀ hCne hqN
  have hinv := congrArg (fun φ ↦ (chiDTwistInvAF D hD lam * φ) m) hconv
  rw [← mul_assoc, chiDTwistInvAF_mul_chiDTwistAF, one_mul, mul_smul_af, smul_apply,
    smul_eq_mul, posRayAF_apply H.coeff D.natAbs (by omega)] at hinv
  exact hinv

/-- **Generic negative-discriminant square-class ray extraction (`D < 0`)**:
if `Φ_D(H) = C_λ^{(D)} c(|D|) · F`, Möbius–Dirichlet inversion via
`chiDTwistInvAF_mul_chiDTwistAF` gives
`H.coeff (|D| m²) = H.coeff |D| * kzRayFactor D hD λ (cuspFormAF F) m` for every `m ≥ 1`. -/
theorem plusCuspForm_coeff_squareClass_of_shkLift {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) {lam : ℕ} (hk : Even ((lam : ℤ) + 1))
    (H : PlusCuspForm ((lam : ℤ) + 1)) (F : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ))
    (hlift : ∀ z : ℍ, (kdD D hD hDneg).shkLift H z =
      liftCD D.natAbs lam * H.coeff D.natAbs * F z)
    {m : ℕ} (hm : 1 ≤ m) :
    H.coeff (D.natAbs * m ^ 2) = H.coeff D.natAbs * kzRayFactor D hD lam (cuspFormAF F) m := by
  have hgeq : shkCuspAllD hD hDneg H hk = (liftCD D.natAbs lam * H.coeff D.natAbs) • F := by
    apply DFunLike.ext
    intro z
    rw [shkCuspAllD_apply, hlift z, smul_apply, smul_eq_mul]
  have hconv : chiDTwistAF D hD lam * rayAF H.coeff (D.natAbs : ℤ) =
      H.coeff D.natAbs • cuspFormAF F := by
    ext N
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    have hqN := congrArg (fun φ : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) ↦ (qExpansion 1 φ).coeff N) hgeq
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_shkCuspAllD hD hDneg H hk N] at hqN
    have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    simp only [liftCoeffAllD, hNpos, ↓reduceIte, Int.toNat_natCast] at hqN
    rw [shimuraLift_allD_apply hD hDneg H hk hN] at hqN
    have hsum_eq :
        (∑ x ∈ N.divisorsAntidiagonal,
          (fundamentalDiscriminantChar D hD (x.1 : ZMod D.natAbs) : ℂ) *
            (x.1 : ℂ) ^ (lam - 1) * H.coeff ((D.natAbs : ℤ) * (x.2 : ℤ) ^ 2)) =
        (chiDTwistAF D hD lam * rayAF H.coeff (D.natAbs : ℤ)) N := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hmul : x.1 * x.2 ≠ 0 := by
        rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
        exact hN
      have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul hmul
      have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul hmul
      rw [chiDTwistAF_apply_of_ne_zero hD lam hx1, rayAF_apply hx2]
    rw [hsum_eq, mul_assoc] at hqN
    have hCne : liftCD D.natAbs lam ≠ 0 :=
      liftCD_ne_zero (natAbs_pos_of_neg hD hDneg) lam
    exact mul_left_cancel₀ hCne hqN
  have hinv := congrArg (fun φ ↦ (chiDTwistInvAF D hD lam * φ) m) hconv
  rw [← mul_assoc, chiDTwistInvAF_mul_chiDTwistAF, one_mul, mul_smul_af, smul_apply,
    smul_eq_mul, rayAF_apply (by omega : m ≠ 0)] at hinv
  exact hinv

/-! ### All-conductor square-class ray identities for all six 1D cusp spaces -/

/-- **All-conductor square-class ray identity for `hSix` (`S₁₂ = ℂ · Δ`, `λ = 6`)**:
for every positive fundamental discriminant `D > 0` (including `D = 1`) and every `m ≥ 1`,
`hSix.coeff (|D| m²) = hSix.coeff |D| * kzRayFactor D hD 6 deltaAF m`. -/
theorem hSix_coeff_squareClass {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {m : ℕ} (hm : 1 ≤ m) :
    hSix.coeff (D.natAbs * m ^ 2) = hSix.coeff D.natAbs * kzRayFactor D hD 6 deltaAF m :=
  posPlusCuspForm_coeff_squareClass_of_dim_one hD hDpos (by norm_num) ⟨3, rfl⟩ hSix deltaForm
    cuspForm_eq_smul_deltaForm hm

/-- **`D = 1` specialization for `hSix` (`Δ`, Ramanujan's `τ`)**:
for every `m ≥ 1`, **`hSix.coeff (m²) = ∑_{d ∣ m} μ(d) d⁵ τ(m / d)`**. -/
theorem hSix_coeff_sq {m : ℕ} (hm : 1 ≤ m) :
    hSix.coeff (m ^ 2) =
      ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ 5 *
          (TauTrack.ramanujanTau (m / d) : ℂ) := by
  have h := hSix_coeff_squareClass Int.isFundamentalDiscr_one zero_lt_one hm
  simp only [Int.natAbs_one, one_mul, hSix_coeff_one] at h
  rw [h, kzRayFactor_one_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [deltaAF_eq_ramanujanTau]

/-- **`D = 1` specialization for `hSix` in terms of `deltaAF`**. -/
theorem hSix_coeff_sq_deltaAF {m : ℕ} (hm : 1 ≤ m) :
    hSix.coeff (m ^ 2) =
      ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ 5 * deltaAF (m / d) := by
  rw [hSix_coeff_sq hm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [deltaAF_eq_ramanujanTau]

/-- **All-conductor square-class ray identity for `hEight` (`S₁₆ = ℂ · ΔE₄`, `λ = 8`)**:
for every positive fundamental discriminant `D > 0` (including `D = 1`) and every `m ≥ 1`,
`hEight.coeff (|D| m²) = hEight.coeff |D| * kzRayFactor D hD 8 deltaE4AF m`. -/
theorem hEight_coeff_squareClass {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {m : ℕ} (hm : 1 ≤ m) :
    hEight.coeff (D.natAbs * m ^ 2) = hEight.coeff D.natAbs * kzRayFactor D hD 8 deltaE4AF m :=
  posPlusCuspForm_coeff_squareClass_of_dim_one hD hDpos (by norm_num) ⟨4, rfl⟩ hEight deltaE4Form
    cuspForm_eq_smul_deltaE4Form hm

/-- **`D = 1` specialization for `hEight` (`ΔE₄`)**:
for every `m ≥ 1`, `hEight.coeff (m²) = ∑_{d ∣ m} μ(d) d⁷ a_{ΔE₄}(m / d)`. -/
theorem hEight_coeff_sq {m : ℕ} (hm : 1 ≤ m) :
    hEight.coeff (m ^ 2) =
      ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ 7 * deltaE4AF (m / d) := by
  have h := hEight_coeff_squareClass Int.isFundamentalDiscr_one zero_lt_one hm
  simp only [Int.natAbs_one, one_mul, hEight_coeff_one] at h
  rw [h, kzRayFactor_one_apply]

/-- **All-conductor square-class ray identity for `hTenPos` (`S₂₀ = ℂ · ΔE₄²`, `λ = 10`)**:
for every positive fundamental discriminant `D > 0` (including `D = 1`) and every `m ≥ 1`,
`hTenPos.coeff (|D| m²) = hTenPos.coeff |D| * kzRayFactor D hD 10 deltaE4SqAF m`. -/
theorem hTenPos_coeff_squareClass {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {m : ℕ} (hm : 1 ≤ m) :
    hTenPos.coeff (D.natAbs * m ^ 2) =
      hTenPos.coeff D.natAbs * kzRayFactor D hD 10 deltaE4SqAF m :=
  posPlusCuspForm_coeff_squareClass_of_dim_one hD hDpos (by norm_num) ⟨5, rfl⟩ hTenPos
    deltaE4SqForm cuspForm_eq_smul_deltaE4SqForm hm

/-- **`D = 1` specialization for `hTenPos` (`ΔE₄²`)**:
for every `m ≥ 1`, `hTenPos.coeff (m²) = ∑_{d ∣ m} μ(d) d⁹ a_{ΔE₄²}(m / d)`. -/
theorem hTenPos_coeff_sq {m : ℕ} (hm : 1 ≤ m) :
    hTenPos.coeff (m ^ 2) =
      ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ 9 * deltaE4SqAF (m / d) := by
  have h := hTenPos_coeff_squareClass Int.isFundamentalDiscr_one zero_lt_one hm
  simp only [Int.natAbs_one, one_mul, hTenPos_coeff_one] at h
  rw [h, kzRayFactor_one_apply]

/-- **All-conductor square-class ray identity for `hTen` (`S₁₈ = ℂ · ΔE₆`, `λ = 9`)**:
for every negative fundamental discriminant `D < 0` and every `m ≥ 1`,
`hTen.coeff (|D| m²) = hTen.coeff |D| * kzRayFactor D hD 9 deltaE6AF m`. -/
theorem hTen_coeff_squareClass {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {m : ℕ} (hm : 1 ≤ m) :
    hTen.coeff (D.natAbs * m ^ 2) = hTen.coeff D.natAbs * kzRayFactor D hD 9 deltaE6AF m := by
  refine plusCuspForm_coeff_squareClass_of_shkLift hD hDneg even_nine_add_one hTen deltaE6
    (fun z ↦ ?_) hm
  rw [shkLiftAllD_hTen_eq hD hDneg z, liftCD_nine]

/-- **All-conductor square-class ray identity for `hTwelve` (`S₂₂ = ℂ · ΔE₄E₆`, `λ = 11`)**:
for every negative fundamental discriminant `D < 0` and every `m ≥ 1`,
`hTwelve.coeff (|D| m²) = hTwelve.coeff |D| * kzRayFactor D hD 11 deltaE10AF m`. -/
theorem hTwelve_coeff_squareClass {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {m : ℕ} (hm : 1 ≤ m) :
    hTwelve.coeff (D.natAbs * m ^ 2) =
      hTwelve.coeff D.natAbs * kzRayFactor D hD 11 deltaE10AF m :=
  plusCuspForm_coeff_squareClass_of_shkLift hD hDneg even_eleven_add_one hTwelve deltaE10
    (shkLiftAllD_hTwelve_eq hD hDneg) hm

/-- **All-conductor square-class ray identity for `hFourteen` (`S₂₆ = ℂ · ΔE₄²E₆`, `λ = 13`)**:
for every negative fundamental discriminant `D < 0` and every `m ≥ 1`,
`hFourteen.coeff (|D| m²) = hFourteen.coeff |D| * kzRayFactor D hD 13 deltaE14AF m`. -/
theorem hFourteen_coeff_squareClass {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {m : ℕ} (hm : 1 ≤ m) :
    hFourteen.coeff (D.natAbs * m ^ 2) =
      hFourteen.coeff D.natAbs * kzRayFactor D hD 13 deltaE14AF m :=
  plusCuspForm_coeff_squareClass_of_shkLift hD hDneg even_thirteen_add_one hFourteen deltaE14
    (shkLiftAllD_hFourteen_eq hD hDneg) hm


/-! ## Section 3: Kohnen–Zagier (1981, Corollary 1) for ALL Non-Fundamental Discriminants `|D| m²` -/

/-! ### Generic 1D non-fundamental Kohnen–Zagier theorems (`D > 0` and `D < 0`) -/

/-- **Generic 1D Kohnen–Zagier (1981, Corollary 1) for all non-fundamental positive discriminants
`D m²`** (`D > 0` fundamental incl. `D = 1`, `m ≥ 1` arbitrary):
`c(D m²)² / ⟨H₀, H₀⟩_{Γ₀(4)} =
  (kzRayFactor D hD (2j) (cuspFormAF f₀) m)² · ((2j−1)!/π^{2j}) D^{2j−1/2} L(f₀ ⊗ χ_D, 2j) / ⟨f₀, f₀⟩`. -/
theorem kohnenZagierPosSquareClassAllD_of_dim_one {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) [NeZero D.natAbs]
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    H₀.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm H₀ : ℂ) =
      kzRayFactor D hD (2 * j) (cuspFormAF f₀) m ^ 2 *
        (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        (((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ) / (petOne f₀ : ℂ) := by
  have hray := posPlusCuspForm_coeff_squareClass_of_dim_one hD hDpos (by omega)
    ⟨j, two_mul j⟩ H₀ f₀ hfdim hm
  have hkz := kohnenZagierPosAllD_of_dim_one hj hD hDpos H₀ hHpet hHdim hHreal f₀ hfpet hfdim
    hfreal
  calc H₀.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm H₀ : ℂ)
      = kzRayFactor D hD (2 * j) (cuspFormAF f₀) m ^ 2 *
          (H₀.coeff D.natAbs ^ 2 / (plusPetPosNorm H₀ : ℂ)) := by
        rw [hray]
        ring
    _ = _ := by
        rw [hkz]
        ring

/-- **Generic non-fundamental vanishing criterion (`D > 0`, incl. `D = 1`, `m ≥ 1`)**:
`H₀.coeff (D m²) = 0 ↔ L(f₀ ⊗ χ_D, 2j) = 0 ∨ kzRayFactor D hD (2j) (cuspFormAF f₀) m = 0`. -/
theorem posPlusCuspForm_coeff_squareClass_eq_zero_iff_of_dim_one {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) [NeZero D.natAbs]
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    H₀.coeff (D.natAbs * m ^ 2) = 0 ↔
      ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ) = 0 ∨
        kzRayFactor D hD (2 * j) (cuspFormAF f₀) m = 0 := by
  have hray := posPlusCuspForm_coeff_squareClass_of_dim_one hD hDpos (by omega)
    ⟨j, two_mul j⟩ H₀ f₀ hfdim hm
  have hL := L_twistOne_chiD_pos_ne_zero_iff hj hD hDpos H₀ hHpet hHdim hHreal f₀ hfpet hfdim
    hfreal
  rw [hray, mul_eq_zero]
  exact or_congr (not_iff_not.mp hL.symm) Iff.rfl

/-- **Generic 1D weight-`2k` (`k ≥ 5`, `λ = 2k − 1`) Kohnen–Zagier (1981, Corollary 1) across ALL
non-fundamental negative discriminants `D m²`** (`D < 0` fundamental, `m ≥ 1` arbitrary):
`H.coeff (|D| m²)² / ⟨H, H⟩ =
  (kzRayFactor D hD (2k−1) (cuspFormAF f) m)² · ((2k−2)!/π^{2k−1}) |D|^{2k−3/2} L(f ⊗ χ_D, 2k−1) / ⟨f, f⟩`. -/
theorem kohnenZagierWeightKSquareClassAllD_of_finrank_eq_one {k : ℕ} (hk : 5 ≤ k)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (H : PlusCuspForm (((2 * k - 1 : ℕ) : ℤ) + 1)) (hH : H.coeff ≠ 0)
    (hHreal : ∀ N : ℤ, (H.coeff N).im = 0)
    (hdim : Module.finrank ℂ (jacobiCuspCoeffs ((2 * k : ℕ) : ℤ)) ≤ 1)
    (f : CuspForm 𝒮ℒ ((2 * (2 * k - 1) : ℕ) : ℤ)) (hf : f ≠ 0)
    (hLim : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * k - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * k - 1 : ℕ) : ℂ)).im = 0)
    (hlift : ∀ z : ℍ, (kdD D hD hDneg).shkLift H z =
      liftCD D.natAbs (2 * k - 1) * H.coeff D.natAbs * f z)
    {m : ℕ} (hm : 1 ≤ m) :
    H.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPet H : ℂ) =
      kzRayFactor D hD (2 * k - 1) (cuspFormAF f) m ^ 2 *
        (((2 * k - 2).factorial : ℂ) / (π : ℂ) ^ (2 * k - 1)) *
        (((D.natAbs : ℝ) ^ ((2 * k : ℝ) - 3 / 2) : ℝ) : ℂ) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * k - 1) : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((2 * k - 1 : ℕ) : ℂ) / (petOne f : ℂ) := by
  have heven : Even (((2 * k - 1 : ℕ) : ℤ) + 1) := ⟨k, by omega⟩
  have hray := plusCuspForm_coeff_squareClass_of_shkLift hD hDneg heven H f hlift hm
  have hkz := kohnenZagierWeightK_of_finrank_eq_one hk hD hDneg H hH hdim f hf hLim hlift
  rw [norm_sq_eq_sq_of_im_eq_zero (hHreal D.natAbs)] at hkz
  calc H.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPet H : ℂ)
      = kzRayFactor D hD (2 * k - 1) (cuspFormAF f) m ^ 2 *
          (H.coeff D.natAbs ^ 2 / (plusPet H : ℂ)) := by
        rw [hray]; ring
    _ = _ := by rw [hkz]; ring

/-- **Generic non-fundamental vanishing criterion (`D < 0`, `k ≥ 5`, `λ = 2k − 1`, `m ≥ 1`)**:
`H.coeff (|D| m²) = 0 ↔ L(f ⊗ χ_D, 2k − 1) = 0 ∨ kzRayFactor D hD (2k − 1) (cuspFormAF f) m = 0`. -/
theorem plusCuspForm_coeff_squareClass_eq_zero_iff_of_finrank_eq_one {k : ℕ} (hk : 5 ≤ k)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) [NeZero D.natAbs]
    (H : PlusCuspForm (((2 * k - 1 : ℕ) : ℤ) + 1)) (hH : H.coeff ≠ 0)
    (hdim : Module.finrank ℂ (jacobiCuspCoeffs ((2 * k : ℕ) : ℤ)) ≤ 1)
    (f : CuspForm 𝒮ℒ ((2 * (2 * k - 1) : ℕ) : ℤ)) (hf : f ≠ 0)
    (hLim : (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * k - 1) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * k - 1 : ℕ) : ℂ)).im = 0)
    (hlift : ∀ z : ℍ, (kdD D hD hDneg).shkLift H z =
      liftCD D.natAbs (2 * k - 1) * H.coeff D.natAbs * f z)
    {m : ℕ} (hm : 1 ≤ m) :
    H.coeff (D.natAbs * m ^ 2) = 0 ↔
      ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * k - 1) : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((2 * k - 1 : ℕ) : ℂ) = 0 ∨
        kzRayFactor D hD (2 * k - 1) (cuspFormAF f) m = 0 := by
  have heven : Even (((2 * k - 1 : ℕ) : ℤ) + 1) := ⟨k, by omega⟩
  have hray := plusCuspForm_coeff_squareClass_of_shkLift hD hDneg heven H f hlift hm
  have hL := L_twistOne_chiD_ne_zero_iff_of_finrank_eq_one hk hD hDneg H hH hdim f hf hLim hlift
  rw [hray, mul_eq_zero]
  exact or_congr (not_iff_not.mp hL.symm) Iff.rfl

/-! ### Weight 12 (`S₁₂ = ℂ · Δ`, `hSix`, `λ = 6`) -/

/-- **Kohnen–Zagier (1981, Corollary 1) for Ramanujan's `Δ` across ALL non-fundamental positive
discriminants `|D| m²`** (`D > 0` fundamental incl. `D = 1`, `m ≥ 1` arbitrary):
`c₆(|D| m²)² / ⟨h₆, h₆⟩_{Γ₀(4)} =
  (kzRayFactor D hD 6 deltaAF m)² · (5!/π⁶) |D|^{11/2} L(Δ ⊗ χ_D, 6) / ⟨Δ, Δ⟩`. -/
theorem kohnenZagierDeltaSquareClassAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hSix.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm hSix : ℂ) =
      kzRayFactor D hD 6 deltaAF m ^ 2 *
        ((Nat.factorial 5 : ℂ) / (π : ℂ) ^ 6) *
        (((D.natAbs : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 12) (twistOne (chiD hD) deltaForm) 6 /
        (petOne deltaForm : ℂ) := by
  have hray := hSix_coeff_squareClass hD hDpos hm
  have hkz := kohnenZagierDeltaAllD hD hDpos
  calc hSix.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm hSix : ℂ)
      = kzRayFactor D hD 6 deltaAF m ^ 2 *
          (hSix.coeff D.natAbs ^ 2 / (plusPetPosNorm hSix : ℂ)) := by
        rw [hray]; ring
    _ = _ := by rw [hkz]; ring

/-- **`D = 1` specialization for Ramanujan's `Δ`**:
`c₆(m²)² / ⟨h₆, h₆⟩_{Γ₀(4)} =
  (∑_{d ∣ m} μ(d) d⁵ τ(m/d))² · (5!/π⁶) L(Δ, 6) / ⟨Δ, Δ⟩`. -/
theorem kohnenZagierDeltaSquareClass_one {m : ℕ} (hm : 1 ≤ m) :
    hSix.coeff (m ^ 2) ^ 2 / (plusPetPosNorm hSix : ℂ) =
      kzRayFactor 1 Int.isFundamentalDiscr_one 6 deltaAF m ^ 2 *
        ((Nat.factorial 5 : ℂ) / (π : ℂ) ^ 6) *
        ModularForm.L (by norm_num : (0 : ℤ) < 12) deltaForm 6 /
        (petOne deltaForm : ℂ) := by
  have h := kohnenZagierDeltaSquareClassAllD Int.isFundamentalDiscr_one zero_lt_one hm
  rw [L_twistOne_chiD_one] at h
  simpa only [Int.natAbs_one, one_mul, Nat.cast_one, Real.one_rpow, Complex.ofReal_one,
    mul_one] using h

/-- **Exact non-fundamental vanishing criterion for `hSix` (`Δ`, `λ = 6`)**:
`c₆(|D| m²) = 0 ↔ L(Δ ⊗ χ_D, 6) = 0 ∨ kzRayFactor D hD 6 deltaAF m = 0`. -/
theorem hSix_coeff_squareClass_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hSix.coeff (D.natAbs * m ^ 2) = 0 ↔
      ModularForm.L (by norm_num : (0 : ℤ) < 12) (twistOne (chiD hD) deltaForm) 6 = 0 ∨
        kzRayFactor D hD 6 deltaAF m = 0 := by
  rw [hSix_coeff_squareClass hD hDpos hm, mul_eq_zero]
  exact or_congr (not_iff_not.mp (L_delta_chiD_six_ne_zero_iff hD hDpos).symm) Iff.rfl

/-! ### Weight 16 (`S₁₆ = ℂ · ΔE₄`, `hEight`, `λ = 8`) -/

/-- **Kohnen–Zagier (1981, Corollary 1) for `ΔE₄` across ALL non-fundamental positive
discriminants `|D| m²`** (`D > 0` fundamental incl. `D = 1`, `m ≥ 1` arbitrary):
`c₈(|D| m²)² / ⟨h₈, h₈⟩_{Γ₀(4)} =
  (kzRayFactor D hD 8 deltaE4AF m)² · (7!/π⁸) |D|^{15/2} L(ΔE₄ ⊗ χ_D, 8) / ⟨ΔE₄, ΔE₄⟩`. -/
theorem kohnenZagierDeltaE4SquareClassAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hEight.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm hEight : ℂ) =
      kzRayFactor D hD 8 deltaE4AF m ^ 2 *
        ((Nat.factorial 7 : ℂ) / (π : ℂ) ^ 8) *
        (((D.natAbs : ℝ) ^ ((15 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 16) (twistOne (chiD hD) deltaE4Form) 8 /
        (petOne deltaE4Form : ℂ) := by
  have hray := hEight_coeff_squareClass hD hDpos hm
  have hkz := kohnenZagierDeltaE4AllD hD hDpos
  calc hEight.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm hEight : ℂ)
      = kzRayFactor D hD 8 deltaE4AF m ^ 2 *
          (hEight.coeff D.natAbs ^ 2 / (plusPetPosNorm hEight : ℂ)) := by
        rw [hray]; ring
    _ = _ := by rw [hkz]; ring

/-- **`D = 1` specialization for `ΔE₄`**. -/
theorem kohnenZagierDeltaE4SquareClass_one {m : ℕ} (hm : 1 ≤ m) :
    hEight.coeff (m ^ 2) ^ 2 / (plusPetPosNorm hEight : ℂ) =
      kzRayFactor 1 Int.isFundamentalDiscr_one 8 deltaE4AF m ^ 2 *
        ((Nat.factorial 7 : ℂ) / (π : ℂ) ^ 8) *
        ModularForm.L (by norm_num : (0 : ℤ) < 16) deltaE4Form 8 /
        (petOne deltaE4Form : ℂ) := by
  have h := kohnenZagierDeltaE4SquareClassAllD Int.isFundamentalDiscr_one zero_lt_one hm
  rw [L_twistOne_chiD_one] at h
  simpa only [Int.natAbs_one, one_mul, Nat.cast_one, Real.one_rpow, Complex.ofReal_one,
    mul_one] using h

/-- **Exact non-fundamental vanishing criterion for `hEight` (`ΔE₄`, `λ = 8`)**:
`c₈(|D| m²) = 0 ↔ L(ΔE₄ ⊗ χ_D, 8) = 0 ∨ kzRayFactor D hD 8 deltaE4AF m = 0`. -/
theorem hEight_coeff_squareClass_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hEight.coeff (D.natAbs * m ^ 2) = 0 ↔
      ModularForm.L (by norm_num : (0 : ℤ) < 16) (twistOne (chiD hD) deltaE4Form) 8 = 0 ∨
        kzRayFactor D hD 8 deltaE4AF m = 0 := by
  rw [hEight_coeff_squareClass hD hDpos hm, mul_eq_zero]
  exact or_congr (not_iff_not.mp (L_deltaE4_chiD_eight_ne_zero_iff hD hDpos).symm) Iff.rfl

/-! ### Weight 20 (`S₂₀ = ℂ · ΔE₄²`, `hTenPos`, `λ = 10`) -/

/-- **Kohnen–Zagier (1981, Corollary 1) for `ΔE₄²` across ALL non-fundamental positive
discriminants `|D| m²`** (`D > 0` fundamental incl. `D = 1`, `m ≥ 1` arbitrary):
`c₁₀(|D| m²)² / ⟨h₁₀, h₁₀⟩_{Γ₀(4)} =
  (kzRayFactor D hD 10 deltaE4SqAF m)² · (9!/π¹⁰) |D|^{19/2} L(ΔE₄² ⊗ χ_D, 10) / ⟨ΔE₄², ΔE₄²⟩`. -/
theorem kohnenZagierDeltaE4SqSquareClassAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hTenPos.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm hTenPos : ℂ) =
      kzRayFactor D hD 10 deltaE4SqAF m ^ 2 *
        ((Nat.factorial 9 : ℂ) / (π : ℂ) ^ 10) *
        (((D.natAbs : ℝ) ^ ((19 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 20) (twistOne (chiD hD) deltaE4SqForm) 10 /
        (petOne deltaE4SqForm : ℂ) := by
  have hray := hTenPos_coeff_squareClass hD hDpos hm
  have hkz := kohnenZagierDeltaE4SqAllD hD hDpos
  calc hTenPos.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm hTenPos : ℂ)
      = kzRayFactor D hD 10 deltaE4SqAF m ^ 2 *
          (hTenPos.coeff D.natAbs ^ 2 / (plusPetPosNorm hTenPos : ℂ)) := by
        rw [hray]; ring
    _ = _ := by rw [hkz]; ring

/-- **`D = 1` specialization for `ΔE₄²`**. -/
theorem kohnenZagierDeltaE4SqSquareClass_one {m : ℕ} (hm : 1 ≤ m) :
    hTenPos.coeff (m ^ 2) ^ 2 / (plusPetPosNorm hTenPos : ℂ) =
      kzRayFactor 1 Int.isFundamentalDiscr_one 10 deltaE4SqAF m ^ 2 *
        ((Nat.factorial 9 : ℂ) / (π : ℂ) ^ 10) *
        ModularForm.L (by norm_num : (0 : ℤ) < 20) deltaE4SqForm 10 /
        (petOne deltaE4SqForm : ℂ) := by
  have h := kohnenZagierDeltaE4SqSquareClassAllD Int.isFundamentalDiscr_one zero_lt_one hm
  rw [L_twistOne_chiD_one] at h
  simpa only [Int.natAbs_one, one_mul, Nat.cast_one, Real.one_rpow, Complex.ofReal_one,
    mul_one] using h

/-- **Exact non-fundamental vanishing criterion for `hTenPos` (`ΔE₄²`, `λ = 10`)**:
`c₁₀(|D| m²) = 0 ↔ L(ΔE₄² ⊗ χ_D, 10) = 0 ∨ kzRayFactor D hD 10 deltaE4SqAF m = 0`. -/
theorem hTenPos_coeff_squareClass_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hTenPos.coeff (D.natAbs * m ^ 2) = 0 ↔
      ModularForm.L (by norm_num : (0 : ℤ) < 20) (twistOne (chiD hD) deltaE4SqForm) 10 = 0 ∨
        kzRayFactor D hD 10 deltaE4SqAF m = 0 := by
  rw [hTenPos_coeff_squareClass hD hDpos hm, mul_eq_zero]
  exact or_congr (not_iff_not.mp (L_deltaE4Sq_chiD_ten_ne_zero_iff hD hDpos).symm) Iff.rfl

/-! ### Weight 18 (`S₁₈ = ℂ · ΔE₆`, `hTen`, `λ = 9`) -/

/-- **Kohnen–Zagier (1981, Corollary 1) for `ΔE₆` across ALL non-fundamental negative
discriminants `D m²`** (`D < 0` fundamental, `m ≥ 1` arbitrary):
`c(|D| m²)² / ⟨h, h⟩ =
  (kzRayFactor D hD 9 deltaE6AF m)² · (8!/π⁹) |D|^{17/2} L(ΔE₆ ⊗ χ_D, 9) / ⟨ΔE₆, ΔE₆⟩`. -/
theorem kohnenZagierTenSquareClassAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hTen.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPet hTen : ℂ) =
      kzRayFactor D hD 9 deltaE6AF m ^ 2 *
        ((Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9) *
        (((D.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 /
        (petOne deltaE6 : ℂ) := by
  have hray := hTen_coeff_squareClass hD hDneg hm
  have hkz := kohnenZagierAllD hD hDneg
  calc hTen.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPet hTen : ℂ)
      = kzRayFactor D hD 9 deltaE6AF m ^ 2 *
          (hTen.coeff D.natAbs ^ 2 / (plusPet hTen : ℂ)) := by
        rw [hray]; ring
    _ = _ := by rw [hkz]; ring

/-- **Exact non-fundamental vanishing criterion for `hTen` (`ΔE₆`, `λ = 9`)**:
`c(|D| m²) = 0 ↔ L(ΔE₆ ⊗ χ_D, 9) = 0 ∨ kzRayFactor D hD 9 deltaE6AF m = 0`. -/
theorem hTen_coeff_squareClass_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hTen.coeff (D.natAbs * m ^ 2) = 0 ↔
      ModularForm.L eighteen_pos (twistOne (chiD hD) deltaE6) 9 = 0 ∨
        kzRayFactor D hD 9 deltaE6AF m = 0 := by
  rw [hTen_coeff_squareClass hD hDneg hm, mul_eq_zero]
  exact or_congr (not_iff_not.mp (L_deltaE6_chiD_nine_ne_zero_iff hD hDneg).symm) Iff.rfl

/-! ### Weight 22 (`S₂₂ = ℂ · ΔE₄E₆`, `hTwelve`, `λ = 11`) -/

/-- **Kohnen–Zagier (1981, Corollary 1) for `ΔE₄E₆` across ALL non-fundamental negative
discriminants `D m²`** (`D < 0` fundamental, `m ≥ 1` arbitrary):
`c₁₂(|D| m²)² / ⟨h₁₂, h₁₂⟩ =
  (kzRayFactor D hD 11 deltaE10AF m)² · (10!/π¹¹) |D|^{21/2} L(ΔE₄E₆ ⊗ χ_D, 11) / ⟨ΔE₄E₆, ΔE₄E₆⟩`. -/
theorem kohnenZagierTwelveSquareClassAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hTwelve.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetK (m := 6) hTwelve : ℂ) =
      kzRayFactor D hD 11 deltaE10AF m ^ 2 *
        ((Nat.factorial 10 : ℂ) / (π : ℂ) ^ 11) *
        (((D.natAbs : ℝ) ^ ((21 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L twentyTwo_pos (twistOne (chiD hD) deltaE10) 11 /
        (petOne deltaE10 : ℂ) := by
  have hray := hTwelve_coeff_squareClass hD hDneg hm
  have hkz := kohnenZagierTwelveAllD hD hDneg
  calc hTwelve.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetK (m := 6) hTwelve : ℂ)
      = kzRayFactor D hD 11 deltaE10AF m ^ 2 *
          (hTwelve.coeff D.natAbs ^ 2 / (plusPetK (m := 6) hTwelve : ℂ)) := by
        rw [hray]; ring
    _ = _ := by rw [hkz]; ring

/-- **Exact non-fundamental vanishing criterion for `hTwelve` (`ΔE₄E₆`, `λ = 11`)**:
`c₁₂(|D| m²) = 0 ↔ L(ΔE₄E₆ ⊗ χ_D, 11) = 0 ∨ kzRayFactor D hD 11 deltaE10AF m = 0`. -/
theorem hTwelve_coeff_squareClass_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hTwelve.coeff (D.natAbs * m ^ 2) = 0 ↔
      ModularForm.L twentyTwo_pos (twistOne (chiD hD) deltaE10) 11 = 0 ∨
        kzRayFactor D hD 11 deltaE10AF m = 0 := by
  rw [hTwelve_coeff_squareClass hD hDneg hm, mul_eq_zero]
  exact or_congr (not_iff_not.mp (L_deltaE10_chiD_eleven_ne_zero_iff hD hDneg).symm) Iff.rfl

/-! ### Weight 26 (`S₂₆ = ℂ · ΔE₄²E₆`, `hFourteen`, `λ = 13`) -/

/-- **Kohnen–Zagier (1981, Corollary 1) for `ΔE₄²E₆` across ALL non-fundamental negative
discriminants `D m²`** (`D < 0` fundamental, `m ≥ 1` arbitrary):
`c₁₄(|D| m²)² / ⟨h₁₄, h₁₄⟩ =
  (kzRayFactor D hD 13 deltaE14AF m)² · (12!/π¹³) |D|^{25/2} L(ΔE₄²E₆ ⊗ χ_D, 13) / ⟨ΔE₄²E₆, ΔE₄²E₆⟩`. -/
theorem kohnenZagierFourteenSquareClassAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hFourteen.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetK (m := 7) hFourteen : ℂ) =
      kzRayFactor D hD 13 deltaE14AF m ^ 2 *
        ((Nat.factorial 12 : ℂ) / (π : ℂ) ^ 13) *
        (((D.natAbs : ℝ) ^ ((25 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L twentySix_pos (twistOne (chiD hD) deltaE14) 13 /
        (petOne deltaE14 : ℂ) := by
  have hray := hFourteen_coeff_squareClass hD hDneg hm
  have hkz := kohnenZagierFourteenAllD hD hDneg
  calc hFourteen.coeff (D.natAbs * m ^ 2) ^ 2 / (plusPetK (m := 7) hFourteen : ℂ)
      = kzRayFactor D hD 13 deltaE14AF m ^ 2 *
          (hFourteen.coeff D.natAbs ^ 2 / (plusPetK (m := 7) hFourteen : ℂ)) := by
        rw [hray]; ring
    _ = _ := by rw [hkz]; ring

/-- **Exact non-fundamental vanishing criterion for `hFourteen` (`ΔE₄²E₆`, `λ = 13`)**:
`c₁₄(|D| m²) = 0 ↔ L(ΔE₄²E₆ ⊗ χ_D, 13) = 0 ∨ kzRayFactor D hD 13 deltaE14AF m = 0`. -/
theorem hFourteen_coeff_squareClass_eq_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) [NeZero D.natAbs] {m : ℕ} (hm : 1 ≤ m) :
    hFourteen.coeff (D.natAbs * m ^ 2) = 0 ↔
      ModularForm.L twentySix_pos (twistOne (chiD hD) deltaE14) 13 = 0 ∨
        kzRayFactor D hD 13 deltaE14AF m = 0 := by
  rw [hFourteen_coeff_squareClass hD hDneg hm, mul_eq_zero]
  exact or_congr (not_iff_not.mp (L_deltaE14_chiD_thirteen_ne_zero_iff hD hDneg).symm) Iff.rfl

end TauTrack.ShimuraKohnen.SquareClassAllD
