import TauTrack.TernarySplit.Gross389Weight2

/-!
# From finitely many ternary coefficients to genus-2 vanishing, at any level

The two steps used at 389 (`Gross389Relation.lean`, `Level389Bilinear.lean`), stated for any
family. Let `S_t` be ternary forms such that each `S_t ⊕ ⟨1⟩` is an even quaternary form of a
common level `M` (`c t : EvenQuatGram M`), and `a_t ∈ ℤ`.

* `orbitalSum_eq_zero_of_sturm`: **if `Σ_t a_t R_{S_t}(n) = 0` for `n ≤ 2·[SL₂(ℤ) : Γ₀(M)]/12`,
  then `Σ_t a_t S_{L_t}(D) = 0` for every `D < 0` and every family of ternary gluings
  `L_t → S' ⊕ S_t` sharing the prime and the first factor `S'`.** Sturm's bound in weight 2
  (`Weight2.ternary_relation_of_sturm`) gives `Σ_t a_t R_{S_t}(n) = 0` for every `n`, and the
  vanishing principle of the gluings (`TernaryGlue.sum_orbitalSum_eq_zero`) carries it to the
  genus-2 orbital sums.
* `orbitalSum_rows_eq_zero_of_sturm`: the same for every row of a square family of gluings
  `L_{ij} → S_i ⊕ S_j`, and `orbitalSum_bilinear_eq_zero_of_sturm` for the bilinear sums
  `Σ_{i,j} x_i a_j S_{L_{ij}}(D)`.

At a prime level `p` with `S_i` Gross's lattices and `L_{ij} = I_i⁻¹ I_j`, the forms `S_i ⊕ ⟨1⟩`
have level `8p` (checked lattice by lattice; at 389 in `Gross389Forms.lean`), the bound is
`2·12·(p + 1)/12 = 2(p + 1)`, and the hypotheses are a finite computation.

Classical links (recalled): J. Sturm (1987); B. Gross (1987); S. Böcherer and R. Schulze-Pillot
(1991).
-/

open PowerSeries
open scoped BigOperators

namespace TauTrack.TernarySplit.Weight2

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.GrossZagier.PrimeLevelDuality CongruenceSubgroup

/-- **Sturm's bound for a ternary combination**, coefficientwise: if `Σ_t a_t R_{S_t}(n)` vanishes
for `n ≤ 2·[SL₂(ℤ) : Γ₀(M)]/12`, it vanishes for every `n`. -/
theorem ternary_relation_all {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι] (c : ι → EvenQuatGram M)
    (S : ι → Matrix (Fin 3) (Fin 3) ℤ)
    (hqf : ∀ t a b e d, qf (c t).G a b e d = 2 * (tf (S t) a b e + d ^ 2)) (a : ι → ℤ)
    (h : ∀ n ≤ 2 * (Gamma0 M).index / 12, ∑ t, a t * (R (S t) n : ℤ) = 0) (n : ℕ) :
    ∑ t, (a t : ℚ) * R (S t) n = 0 := by
  have hP := congrArg (coeff n) (ternary_relation_of_sturm c S hqf a h)
  rw [map_sum, map_zero] at hP
  simp only [map_zsmul, coeff_ternTheta, smul_eq_mul] at hP
  exact_mod_cast hP

/-- **Ternary coefficients to the Sturm bound ⇒ genus-2 vanishing**, for a family of gluings
sharing the prime and the first factor. -/
theorem orbitalSum_eq_zero_of_sturm {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι] (c : ι → EvenQuatGram M)
    (S : ι → Matrix (Fin 3) (Fin 3) ℤ)
    (hqf : ∀ t a b e d, qf (c t).G a b e d = 2 * (tf (S t) a b e + d ^ 2)) (a : ι → ℤ)
    (h : ∀ n ≤ 2 * (Gamma0 M).index / 12, ∑ t, a t * (R (S t) n : ℤ) = 0)
    {N : ℕ} [NeZero N] (G : ι → TernaryGlue N) {q : ℕ} (hq : ∀ t, (G t).q = q)
    (S' : Matrix (Fin 3) (Fin 3) ℤ) (h₁ : ∀ t, (G t).S₁ = S') (h₂ : ∀ t, (G t).S₂ = S t)
    {D : ℤ} (hD : D < 0) :
    ∑ t, (a t : ℚ) * orbitalSum (G t).L.G D = 0 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ D = -(m : ℤ) := ⟨D.natAbs, by omega, by omega⟩
  refine TernaryGlue.sum_orbitalSum_eq_zero G (fun t ↦ (a t : ℚ)) hq (R S')
    (fun t n ↦ by rw [h₁]) (fun n ↦ ?_) hm
  simp_rw [h₂]
  exact ternary_relation_all c S hqf a h n

/-- **Every row**: for a square family of gluings `L_{ij} → S_i ⊕ S_j` sharing the prime, the
coefficients to the Sturm bound give `Σ_j a_j S_{L_{ij}}(D) = 0` for every `i` and `D < 0`. -/
theorem orbitalSum_rows_eq_zero_of_sturm {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (c : ι → EvenQuatGram M) (S : ι → Matrix (Fin 3) (Fin 3) ℤ)
    (hqf : ∀ t a b e d, qf (c t).G a b e d = 2 * (tf (S t) a b e + d ^ 2)) (a : ι → ℤ)
    (h : ∀ n ≤ 2 * (Gamma0 M).index / 12, ∑ t, a t * (R (S t) n : ℤ) = 0)
    {N : ℕ} [NeZero N] (G : ι → ι → TernaryGlue N) {q : ℕ} (hq : ∀ i j, (G i j).q = q)
    (h₁ : ∀ i j, (G i j).S₁ = S i) (h₂ : ∀ i j, (G i j).S₂ = S j) (i : ι) {D : ℤ} (hD : D < 0) :
    ∑ j, (a j : ℚ) * orbitalSum (G i j).L.G D = 0 :=
  orbitalSum_eq_zero_of_sturm c S hqf a h (G i) (hq i) (S i) (h₁ i) (h₂ i) hD

/-- **The bilinear sums**: `Σ_{i,j} x_i a_j S_{L_{ij}}(D) = 0` for every `x` and `D < 0`. -/
theorem orbitalSum_bilinear_eq_zero_of_sturm {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (c : ι → EvenQuatGram M) (S : ι → Matrix (Fin 3) (Fin 3) ℤ)
    (hqf : ∀ t a b e d, qf (c t).G a b e d = 2 * (tf (S t) a b e + d ^ 2)) (a : ι → ℤ)
    (h : ∀ n ≤ 2 * (Gamma0 M).index / 12, ∑ t, a t * (R (S t) n : ℤ) = 0)
    {N : ℕ} [NeZero N] (G : ι → ι → TernaryGlue N) {q : ℕ} (hq : ∀ i j, (G i j).q = q)
    (h₁ : ∀ i j, (G i j).S₁ = S i) (h₂ : ∀ i j, (G i j).S₂ = S j) (x : ι → ℚ) {D : ℤ}
    (hD : D < 0) :
    ∑ i, ∑ j, x i * (a j : ℚ) * orbitalSum (G i j).L.G D = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, orbitalSum_rows_eq_zero_of_sturm c S hqf a h G hq h₁ h₂ i hD, mul_zero]

end TauTrack.TernarySplit.Weight2
