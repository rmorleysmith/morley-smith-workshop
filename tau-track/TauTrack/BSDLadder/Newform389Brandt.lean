module

public import TauTrack.BSDLadder.Newform389Data
public import TauTrack.BSDLadder.Newform389Check

/-!
# Brandt matrices from block checks, and the eigen relation of a combination

`checkBlock_sound` (`Newform389Check.lean`) gives, for one lattice `i` and one prime `p`,
Eichler's relation `Σ_{j ≤ p} r_{k_j}(2n) = rᵢ(2pn) + p rᵢ(2n/p)`: the row `i` of the Brandt
matrix `B(p)` is the multiset of targets `k_j`. Here the rows are combined.

* `sum_range_planeK`: a sum over the plane certificates is a sum over targets weighted by their
  multiplicities (`List.count`), i.e. by the entries `B(p)ᵢₖ`.
* `checkComb`: the Boolean check `Σᵢ vᵢ B(p)ᵢₖ = λ vₖ` for every `k`, evaluated by the kernel.
* `brandt_eigen`: **if the blocks of the lattices with `vᵢ ≠ 0` check and `v` is a left eigenvector
  of `B(p)` with eigenvalue `λ`, then `Σᵢ vᵢ (rᵢ(2pn) + p rᵢ(2n/p)) = λ Σₖ vₖ rₖ(2n)` for every
  `n`**: the `q`-expansion of `Σ vᵢ θᵢ` satisfies the recurrence of a `T_p`-eigenform.
* `Gs_symm`, `Gs_even`, `Gs_finite`, `vv_eq_zero`: the side conditions for the 22 lattices of
  `Newform389Data.lean`.

Classical source: M. Eichler, *Über die Darstellbarkeit von Modulformen durch Thetareihen*,
J. reine angew. Math. 195 (1955), and A. Pizer, *An algorithm for computing modular forms on
`Γ₀(N)`*, J. Algebra 64 (1980) for Brandt matrices (`[memory]`).

Lane D of the 8 Dec 2026 push (round 3).
-/

@[expose] public section

open Matrix

namespace TauTrack.BSDLadder.Newform389

theorem planeK_lt (n : ℕ) : planeK n < 256 := Nat.mod_lt _ (by norm_num)

/-- **A sum over the certificates is a sum over the targets with multiplicities.** -/
theorem sum_range_planeK (F : ℕ → ℕ) (P : List ℕ) :
    ∑ j ∈ Finset.range P.length, F (planeK (P.getD j 0)) =
      ∑ k ∈ Finset.range 256, (P.map planeK).count k * F k := by
  induction P with
  | nil => simp
  | cons a P ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons, List.count_cons,
      add_mul, Finset.sum_add_distrib, beq_iff_eq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.range 256) (planeK a) F,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (planeK_lt a)) h]

/-- **The left-eigenvector check**: `Σ_{i < N} vᵢ #{j : k_{ij} = k} = λ vₖ` for all `k < 256`. -/
def checkComb (N : ℕ) (v : ℕ → ℤ) (lam : ℤ) (P : ℕ → List ℕ) : Bool :=
  (List.range 256).all fun k ↦
    (∑ i ∈ Finset.range N, v i * (((P i).map planeK).count k : ℤ)) == lam * v k

theorem length_of_checkBlock {G : Matrix (Fin 4) (Fin 4) ℤ} {Gs : ℕ → Matrix (Fin 4) (Fin 4) ℤ}
    {p : ℕ} {A A' : List ℤ} {planes : List ℕ} (h : checkBlock G Gs p A A' planes = true) :
    planes.length = p + 1 := by
  simp only [checkBlock, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- **Eichler's relation for a combination of theta series.** -/
theorem brandt_eigen {Gs : ℕ → Matrix (Fin 4) (Fin 4) ℤ} {N : ℕ} (hN : N ≤ 256) (v : ℕ → ℤ)
    (hv : ∀ k, N ≤ k → v k = 0) (lam : ℤ) {p : ℕ} [Fact p.Prime]
    (blk : ℕ → List ℤ × List ℤ × List ℕ)
    (hs : ∀ i < N, (Gs i).IsSymm) (he : ∀ i < N, ∀ a, Even (Gs i a a))
    (hfin : ∀ i < N, ∀ m, {x : Fin 4 → ℤ | qform (Gs i) x = m}.Finite)
    (hblk : ∀ i < N, v i ≠ 0 → checkBlock (Gs i) Gs p (blk i).1 (blk i).2.1 (blk i).2.2 = true)
    (hcomb : checkComb N v lam (fun i ↦ (blk i).2.2) = true) (n : ℕ) :
    ∑ i ∈ Finset.range N, v i * ((rep (Gs i) (2 * p * n) : ℤ) +
      p * if p ∣ n then (rep (Gs i) (2 * (n / p : ℕ)) : ℤ) else 0) =
    lam * ∑ k ∈ Finset.range N, v k * (rep (Gs k) (2 * n) : ℤ) := by
  set R : ℕ → ℕ := fun k ↦ rep (Gs k) (2 * n) with hR
  set c : ℕ → ℕ → ℕ := fun i k ↦ (((blk i).2.2).map planeK).count k with hc
  -- each row
  have hrow : ∀ i ∈ Finset.range N, v i * ((rep (Gs i) (2 * p * n) : ℤ) +
      p * if p ∣ n then (rep (Gs i) (2 * (n / p : ℕ)) : ℤ) else 0) =
      v i * ∑ k ∈ Finset.range 256, (c i k : ℤ) * R k := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h0 : v i = 0
    · rw [h0, zero_mul, zero_mul]
    have hb := hblk i hi h0
    have hsound := checkBlock_sound (hs i hi) (he i hi) (hfin i hi) Gs _ _ _ hb n
    rw [← length_of_checkBlock hb, sum_range_planeK (fun k ↦ rep (Gs k) (2 * n))] at hsound
    have hz : ∑ k ∈ Finset.range 256, (c i k : ℤ) * R k = (rep (Gs i) (2 * p * n) : ℤ) +
        p * if p ∣ n then (rep (Gs i) (2 * (n / p : ℕ)) : ℤ) else 0 := by
      exact_mod_cast hsound
    rw [hz]
  rw [Finset.sum_congr rfl hrow]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  -- the eigenvector condition
  simp only [checkComb, List.all_eq_true, List.mem_range, beq_iff_eq] at hcomb
  have hcol : ∀ k ∈ Finset.range 256, ∑ i ∈ Finset.range N, v i * ((c i k : ℤ) * R k) =
      lam * (v k * R k) := by
    intro k hk
    have h := hcomb k (Finset.mem_range.mp hk)
    rw [← mul_assoc, ← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hcol, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have hsub : Finset.range N ⊆ Finset.range 256 := Finset.range_subset_range.mpr hN
  refine (Finset.sum_subset hsub (f := fun k ↦ v k * (R k : ℤ)) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rw [hv k hk, zero_mul]

/-! ### The side conditions for the 22 lattices -/

theorem vv_eq_zero (k : ℕ) (hk : 22 ≤ k) : vv k = 0 := by
  rw [vv, List.getD_eq_default _ _ (by simpa [vList] using hk)]

theorem Gs_symm (i : ℕ) (hi : i < 22) : (Gs i).IsSymm := by
  have h := (Ls ⟨i, hi⟩).symm
  rwa [Ls_G] at h

theorem Gs_even (i : ℕ) (hi : i < 22) (a : Fin 4) : Even (Gs i a a) := by
  have h := (Ls ⟨i, hi⟩).even a
  rwa [Ls_G] at h

theorem Gs_finite (i : ℕ) (hi : i < 22) (m : ℤ) :
    {x : Fin 4 → ℤ | qform (Gs i) x = m}.Finite := by
  have h := (Ls ⟨i, hi⟩).finite_qform m
  rwa [Ls_G] at h

end TauTrack.BSDLadder.Newform389
