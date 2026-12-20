module

public import TauTrack.Hub.RHPencil
public import TauTrack.S56.LadderMul

/-!
# Hub: local RH bounds the coefficients of an Euler factor

If the coefficients of a multiplicative function at the powers of `p` satisfy the Hecke
recursion `f(e + 2) = s·f(e + 1) − r²·f(e)`, `f(0) = 1`, `f(1) = s` (its Bell series is
`1/(1 − sX + r²X²)`), then:

* `eq_hsum_of_recur`: over any commutative ring, if `s = γ + δ` and `r² = γδ`, then
  `f(e) = Σ_{a ≤ e} γᵃδ^{e−a}`, S56's complete homogeneous sum `hsum`;
* `norm_hsum_le`: `‖Σ γᵃδ^{e−a}‖ ≤ (e + 1)Rᵉ` when `‖γ‖, ‖δ‖ ≤ R`;
* `abs_le_of_heckeRecur`: **if `s² ≤ 4r²` (local RH for the factor, `rh_genus_one_iff`), then
  `|f(e)| ≤ (e + 1)rᵉ`**.

This is the step from the Riemann hypothesis for one Euler factor to the divisor bound
`|a(pᵉ)| ≤ d(pᵉ)·rᵉ` that gives absolute convergence of the Dirichlet series one half-plane
further left (Deligne's use of Weil; here only the elementary step). It replaces the
ladder-specific bound of `S62/H2Package.lean` (`abs_rungFun_two_prime_pow`) at split primes by a
statement about any factor that satisfies local RH. S75 (`docs/ZETA-TATE-CONSOLIDATION.md`).
-/

@[expose] public section

open Complex Finset

namespace TauTrack.Hub

open TauTrack.S56

/-- The coefficients of `1/((1 − γX)(1 − δX))` are the complete homogeneous sums. -/
theorem eq_hsum_of_recur {S : Type*} [CommRing S] {f : ℕ → S} {γ δ : S} (h0 : f 0 = 1)
    (h1 : f 1 = γ + δ) (hrec : ∀ e, f (e + 2) = (γ + δ) * f (e + 1) - γ * δ * f e) (e : ℕ) :
    f e = LadderRing.hsum γ δ e := by
  induction e using Nat.twoStepInduction with
  | zero => simp [h0, LadderRing.hsum]
  | one => rw [h1, LadderRing.hsum_one]
  | more e ih0 ih1 => rw [hrec, ih0, ih1, LadderRing.hsum_rec]

theorem norm_hsum_le {γ δ : ℂ} {R : ℝ} (hγ : ‖γ‖ ≤ R) (hδ : ‖δ‖ ≤ R) (e : ℕ) :
    ‖LadderRing.hsum γ δ e‖ ≤ (e + 1) * R ^ e := by
  have hR : 0 ≤ R := (norm_nonneg γ).trans hγ
  unfold LadderRing.hsum
  calc ‖∑ a ∈ range (e + 1), γ ^ a * δ ^ (e - a)‖
      ≤ ∑ a ∈ range (e + 1), ‖γ ^ a * δ ^ (e - a)‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ range (e + 1), R ^ e := by
        refine sum_le_sum fun a ha ↦ ?_
        have ha' : a ≤ e := by rw [mem_range] at ha; omega
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖γ‖ ^ a * ‖δ‖ ^ (e - a) ≤ R ^ a * R ^ (e - a) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hγ a)
                (pow_le_pow_left₀ (norm_nonneg _) hδ _) (by positivity) (by positivity)
          _ = R ^ e := by rw [← pow_add, Nat.add_sub_cancel' ha']
    _ = (e + 1) * R ^ e := by simp

/-- **Local RH bounds the coefficients**: if `f` satisfies the Hecke recursion of
`1/(1 − sX + r²X²)` and `s² ≤ 4r²`, then `|f(e)| ≤ (e + 1)rᵉ`. -/
theorem abs_le_of_heckeRecur {f : ℕ → ℤ} {s : ℤ} {r : ℕ} (h0 : f 0 = 1) (h1 : f 1 = s)
    (hrec : ∀ e, f (e + 2) = s * f (e + 1) - (r : ℤ) ^ 2 * f e) (hs : s ^ 2 ≤ 4 * (r : ℤ) ^ 2)
    (e : ℕ) : |f e| ≤ (e + 1) * (r : ℤ) ^ e := by
  -- a root `γ` of `X² − sX + r²`, and its partner `δ = s − γ`
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, 1 * (γ * γ) + (-(s : ℂ)) * γ + ((r : ℂ) ^ 2) = 0 :=
    exists_quadratic_eq_zero one_ne_zero (IsAlgClosed.isSquare _)
  set δ : ℂ := s - γ with hδdef
  have hsum : (s : ℂ) = γ + δ := by rw [hδdef]; ring
  have hprod : ((r : ℂ) ^ 2) = γ * δ := by rw [hδdef]; linear_combination hγ
  have hrh := (rh_genus_one_iff (a := (s : ℝ)) (q := (r : ℝ) ^ 2)).mp (by exact_mod_cast hs)
  have hnγ : ‖γ‖ = r := by
    have h := hrh γ (by push_cast; linear_combination hγ)
    rw [Complex.normSq_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg γ) (Nat.cast_nonneg r) two_ne_zero).mp h
  have hnδ : ‖δ‖ = r := by
    have h := hrh δ (by push_cast; rw [hδdef]; linear_combination hγ)
    rw [Complex.normSq_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg δ) (Nat.cast_nonneg r) two_ne_zero).mp h
  have heq := eq_hsum_of_recur (S := ℂ) (f := fun e ↦ (f e : ℂ)) (γ := γ) (δ := δ)
    (by simp [h0]) (by simp [h1, hsum]) (fun e ↦ by simp only [hrec]; push_cast; rw [← hsum,
      ← hprod]) e
  have hb := norm_hsum_le hnγ.le hnδ.le e
  rw [← heq, Complex.norm_intCast] at hb
  exact_mod_cast hb

end TauTrack.Hub
