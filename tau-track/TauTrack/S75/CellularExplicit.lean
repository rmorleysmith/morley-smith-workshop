import TauTrack.S75.ExplicitFormula
import TauTrack.S75.WittVonMangoldt
import TauTrack.S75.LagrangianFq

/-!
# The explicit formula of a cellular scheme (S75, E3)

A cellular scheme `X` with cells of dimensions `e i`, `i ∈ s`, has the Witt family
`x_p = Σ_{i ∈ s} [p^{e i}]` and zeta function `ζ_X(s) = ∏_{i ∈ s} ζ(s − e i)`
(`Hub/ArithmeticZeta.lean`: `arithmeticZeta_projective`, `arithmeticZeta_lagrangian`). Its explicit
formula is the sum of the Tate twists of `ζ`'s (`zetaExplicitFormula_twist`): the twist is
multiplication of the test function by the character `e^{jx}`, so the formulas add. The prime
side collects into the generalised von Mangoldt function `Λ_x` of `S75/WittVonMangoldt.lean`:
`Λ_x(pᵏ) = log p · #X(𝔽_{pᵏ})`. Poincaré duality, `e(σ i) = d − e(i)` for an involution `σ` of the
cells, makes the mirrored prime term `m^{−d} Λ_x(m)`. This file derives the formula from the named
input E1 for `ζ` (`ZetaExplicitFormula`); nothing else is assumed.

## Main results

* `cellular_explicitFormula`: **E3 for a cellular family**, prime side `Λ_x`.
* `sum_vonMangoldt_div_pow_of_duality`: **Poincaré duality is the symmetry `u(x) ↔ u(−x)`**:
  the mirrored coefficient is `m^{−d} Λ_x(m)`.
* `cellular_explicitFormula_of_duality`: the formula with both prime terms in `Λ_x`.
* `projective_explicitFormula`, `wittVonMangoldt_projective_prime_pow`: `ℙⁿ`, with
  `Λ(pᵏ) = log p · #ℙⁿ(𝔽_{pᵏ})`.
* `lagrangian_explicitFormula`, `wittVonMangoldt_lagrangian_prime_pow`: `LG(N, 2N)`, with
  `Λ(pᵏ) = log p · #LG(N, 2N)(𝔽_{pᵏ})` (counted in `S75/LagrangianFq.lean`), `d = Σ_{k<N}(k + 1)`.

Classical: Weil (1952) for the explicit formula of a zeta function of a variety; the cellular
case is a sum of shifted copies of Riemann's. The reading of Poincaré duality as the reflection
`u(x) ↔ u(−x)` of the prime side is the functional equation `ζ_X(d − s) ~ ζ_X(s)` seen through
the test function.
-/

namespace TauTrack.S75

open Complex TauCeti.LFunctions TauTrack.Hub TauTrack.CauchyDirichlet
open scoped ComplexConjugate LinearAlgebra.Projectivization

/-- The Witt family of a cellular scheme with cells of dimensions `e i`, `i ∈ s`:
`x_p = Σ_{i ∈ s} [p^{e i}]`. -/
noncomputable def cellularWitt {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    Nat.Primes → TauCeti.BigWittVector ⊤ ℝ :=
  fun p ↦ ∑ i ∈ s, teichmuller ((p : ℝ) ^ e i)

theorem wittVonMangoldt_cellularWitt {ι : Type*} (s : Finset ι) (e : ι → ℕ) (m : ℕ) :
    (wittVonMangoldt (cellularWitt s e) m : ℂ) =
      ∑ i ∈ s, (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ e i := by
  unfold cellularWitt
  rw [wittVonMangoldt_cellular, ← Finset.mul_sum]
  push_cast
  rfl

/-- **E3 for cellular families**: summing the Tate-twisted formulas of `ζ(s − e i)` over the
cells. The prime side carries `Λ_x(m)`, which at `m = pᵏ` is `log p · #X(𝔽_{pᵏ})`. -/
theorem cellular_explicitFormula (hE1 : ZetaExplicitFormula) {ι : Type*} (s : Finset ι)
    (e : ι → ℕ) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    ∑ i ∈ s, ∑' ρ : {ρ : ℂ // zetaEntireCompletion ρ = 0},
        (analyticOrderNatAt zetaEntireCompletion ρ.1 : ℂ) * bilatFourier u (ρ.1 + e i) =
      ∑ i ∈ s, (bilatFourier u (e i) + bilatFourier u (e i + 1) +
          zetaArchSide (fun x ↦ u x * cexp ((e i : ℂ) * x))) -
        primeSide (fun m ↦ (wittVonMangoldt (cellularWitt s e) m : ℂ))
          (fun m ↦ ∑ i ∈ s, (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ e i) u := by
  rw [Finset.sum_congr rfl fun i _ ↦ zetaExplicitFormula_twist hE1 (e i) hu hus,
    Finset.sum_sub_distrib,
    sum_primeSide s (fun i m ↦ (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ e i)
      (fun i m ↦ conj (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ e i) hus]
  congr 2
  funext m
  rw [wittVonMangoldt_cellularWitt]

/-- **Poincaré duality is the symmetry `u(x) ↔ u(−x)` of the prime side.** If an involution `σ`
of the cells has `e(σ i) + e(i) = d`, the mirrored coefficient `Σ_i Λ(m) m^{−e i}` is
`m^{−d} Λ_x(m)`. -/
theorem sum_vonMangoldt_div_pow_of_duality {ι : Type*} (s : Finset ι) (e : ι → ℕ) (d : ℕ)
    (σ : ι → ι) (hσ : ∀ i ∈ s, σ i ∈ s) (hσσ : ∀ i ∈ s, σ (σ i) = i)
    (he : ∀ i ∈ s, e (σ i) + e i = d) (m : ℕ) :
    ∑ i ∈ s, (ArithmeticFunction.vonMangoldt m : ℂ) / (m : ℂ) ^ e i =
      (wittVonMangoldt (cellularWitt s e) m : ℂ) / (m : ℂ) ^ d := by
  rw [wittVonMangoldt_cellularWitt, Finset.sum_div]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine Finset.sum_nbij' σ σ hσ hσ hσσ hσσ fun i hi ↦ ?_
  rw [← he i hi, pow_add]
  field_simp

/-- **E3 with Poincaré duality**: both prime terms in `Λ_x`, the mirrored one weighted `m^{−d}`. -/
theorem cellular_explicitFormula_of_duality (hE1 : ZetaExplicitFormula) {ι : Type*}
    (s : Finset ι) (e : ι → ℕ) (d : ℕ) (σ : ι → ι) (hσ : ∀ i ∈ s, σ i ∈ s)
    (hσσ : ∀ i ∈ s, σ (σ i) = i) (he : ∀ i ∈ s, e (σ i) + e i = d) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    ∑ i ∈ s, ∑' ρ : {ρ : ℂ // zetaEntireCompletion ρ = 0},
        (analyticOrderNatAt zetaEntireCompletion ρ.1 : ℂ) * bilatFourier u (ρ.1 + e i) =
      ∑ i ∈ s, (bilatFourier u (e i) + bilatFourier u (e i + 1) +
          zetaArchSide (fun x ↦ u x * cexp ((e i : ℂ) * x))) -
        primeSide (fun m ↦ (wittVonMangoldt (cellularWitt s e) m : ℂ))
          (fun m ↦ (wittVonMangoldt (cellularWitt s e) m : ℂ) / (m : ℂ) ^ d) u := by
  rw [cellular_explicitFormula hE1 s e hu hus]
  simp_rw [sum_vonMangoldt_div_pow_of_duality s e d σ hσ hσσ he]

/-! ### Projective space -/

/-- **`Λ_{ℙⁿ}(pᵏ) = log p · #ℙⁿ(𝔽_{pᵏ})`.** -/
theorem wittVonMangoldt_projective_prime_pow (n : ℕ) {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (hk : k ≠ 0) :
    wittVonMangoldt (cellularWitt (Finset.range (n + 1)) id) (p ^ k) =
      Real.log p * Nat.card (ℙ (GaloisField p k) (Fin (n + 1) → GaloisField p k)) := by
  rw [wittVonMangoldt_apply_prime_pow _ hp.out hk]
  congr 1
  exact (ghost_projective n (p : ℝ) hk).trans (by
    rw [card_projective_galoisField n p hk]
    push_cast
    rfl)

/-- **The explicit formula of `ℙⁿ`**: `ζ_{ℙⁿ} = ∏_{j ≤ n} ζ(s − j)`; the cells `j ↦ n − j` give
Poincaré duality with `d = n`. -/
theorem projective_explicitFormula (hE1 : ZetaExplicitFormula) (n : ℕ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    ∑ j ∈ Finset.range (n + 1), ∑' ρ : {ρ : ℂ // zetaEntireCompletion ρ = 0},
        (analyticOrderNatAt zetaEntireCompletion ρ.1 : ℂ) * bilatFourier u (ρ.1 + j) =
      ∑ j ∈ Finset.range (n + 1), (bilatFourier u j + bilatFourier u (j + 1) +
          zetaArchSide (fun x ↦ u x * cexp ((j : ℂ) * x))) -
        primeSide (fun m ↦ (wittVonMangoldt (cellularWitt (Finset.range (n + 1)) id) m : ℂ))
          (fun m ↦ (wittVonMangoldt (cellularWitt (Finset.range (n + 1)) id) m : ℂ) /
            (m : ℂ) ^ n) u :=
  cellular_explicitFormula_of_duality hE1 (Finset.range (n + 1)) id n (fun j ↦ n - j)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
    (fun j hj ↦ by simp only [Finset.mem_range, id] at hj ⊢; omega) hu hus

/-! ### The Lagrangian Grassmannian `LG(N, 2N)` -/

/-- The cell dimensions of `LG(N, 2N)`: `S ⊆ [N]` has dimension `ΣS = Σ_{k ∈ S} (k + 1)`. -/
def lagrangianCellDim (S : Finset ℕ) : ℕ := ∑ k ∈ S, (k + 1)

/-- **`Λ_{LG}(pᵏ) = log p · #LG(N, 2N)(𝔽_{pᵏ})`.** -/
theorem wittVonMangoldt_lagrangian_prime_pow (N : ℕ) {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (hk : k ≠ 0) :
    wittVonMangoldt (cellularWitt (Finset.range N).powerset lagrangianCellDim) (p ^ k) =
      Real.log p * Nat.card (LagrangianSubFq (GaloisField p k) N) := by
  rw [wittVonMangoldt_apply_prime_pow _ hp.out hk]
  congr 1
  exact ghost_lagrangianFq N p hk

/-- **The explicit formula of `LG(N, 2N)`**, prime side `log p · #LG(N, 2N)(𝔽_{pᵏ})`. The
complement `S ↦ [N] \ S` is Poincaré duality, with `d = Σ_{k<N}(k + 1) = N(N + 1)/2`. -/
theorem lagrangian_explicitFormula (hE1 : ZetaExplicitFormula) (N : ℕ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    ∑ S ∈ (Finset.range N).powerset, ∑' ρ : {ρ : ℂ // zetaEntireCompletion ρ = 0},
        (analyticOrderNatAt zetaEntireCompletion ρ.1 : ℂ) *
          bilatFourier u (ρ.1 + lagrangianCellDim S) =
      ∑ S ∈ (Finset.range N).powerset, (bilatFourier u (lagrangianCellDim S) +
          bilatFourier u (lagrangianCellDim S + 1) +
          zetaArchSide (fun x ↦ u x * cexp ((lagrangianCellDim S : ℂ) * x))) -
        primeSide
          (fun m ↦ (wittVonMangoldt
            (cellularWitt (Finset.range N).powerset lagrangianCellDim) m : ℂ))
          (fun m ↦ (wittVonMangoldt
            (cellularWitt (Finset.range N).powerset lagrangianCellDim) m : ℂ) /
              (m : ℂ) ^ lagrangianCellDim (Finset.range N)) u := by
  have he : ∀ S ∈ (Finset.range N).powerset, lagrangianCellDim (Finset.range N \ S) +
      lagrangianCellDim S = lagrangianCellDim (Finset.range N) := fun S hS ↦ by
    simp only [lagrangianCellDim]
    exact Finset.sum_sdiff (Finset.mem_powerset.mp hS)
  exact cellular_explicitFormula_of_duality hE1 (Finset.range N).powerset lagrangianCellDim
    (lagrangianCellDim (Finset.range N)) (fun S ↦ Finset.range N \ S)
    (fun S _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun S hS ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)) he hu hus

end TauTrack.S75
