module

public import TauTrack.FontaineLaffaille.RankTwoGalois

/-!
# The field `ℚ_p(ϖ)`, `ϖ^p = p`, inside `ℚ̄_p`: a gap in the norms

Lemmas for `RankTwoNonsplit`. Write `E = ℚ̄_p` (Mathlib's `PadicAlgCl p`) and `ϖ ∈ O` with
`ϖ^p = p`.

* `norm_coe_mul_varpi_pow`: for `a ∈ ℚ_p^×`, `‖a ϖ^k‖ = ‖ϖ‖^{p v(a) + k}`. So for `k < n < p` the
  norms of `a ϖ^k` and `b ϖ^n` differ (`norm_coe_mul_varpi_pow_ne`): their exponents differ mod `p`.
* **`norm_coe_mul_varpi_pow_le_norm_sum`**: `‖Σ_{k<p} e_k ϖ^k‖ ≥ ‖e_m ϖ^m‖` for every `m < p`
  and `e_k ∈ ℚ_p`. The terms have pairwise distinct norms, so the sum has the largest of them.
* `norm_coe_le_one_of_mul_varpi_pow`: if `‖a ϖ^m‖ ≤ 1` with `m < p`, then `‖a‖ ≤ 1`.
* **`exists_eq_sum_varpi_of_fixed`**: an element of `E` fixed by every `σ ∈ Gal(E/ℚ_p)` with
  `σ ϖ = ϖ` is `Σ_{k<p} b_k ϖ^k` with `b_k ∈ ℚ_p`. If it were not in `ℚ_p(ϖ)`, its minimal
  polynomial over `ℚ_p(ϖ)` would have a second root, reached by an automorphism
  (`minpoly.exists_algEquiv_of_root`); then reduce a polynomial in `ϖ` modulo `X^p − p`.

Classical: the norm gap is the statement that `ℚ_p(p^{1/p})` is totally ramified of degree `p`
with uniformiser `ϖ` (an Eisenstein extension; e.g. Serre, *Local Fields*, I §6).
-/

@[expose] public section

open Polynomial
open scoped Valued

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime] {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

theorem coe_varpi_pow : (ϖ : PadicAlgCl p) ^ p = (p : PadicAlgCl p) := by
  rw [← SubmonoidClass.coe_pow, hϖ]
  simp

theorem norm_varpi_lt_one : ‖(ϖ : PadicAlgCl p)‖ < 1 := by
  by_contra h
  push Not at h
  have h1 := one_le_pow₀ (n := p) h
  rw [norm_varpi_pow hϖ] at h1
  exact absurd h1 (not_le.2 norm_natCast_p_lt_one)

/-- **Norms on `ℚ_p(ϖ)`**: `‖a ϖ^k‖ = ‖ϖ‖^{p v(a) + k}` for `a ∈ ℚ_p^×`. -/
theorem norm_coe_mul_varpi_pow {a : ℚ_[p]} (ha : a ≠ 0) (k : ℕ) :
    ‖(a : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ k‖ =
      ‖(ϖ : PadicAlgCl p)‖ ^ ((p : ℤ) * a.valuation + k) := by
  have hr : 0 < ‖(ϖ : PadicAlgCl p)‖ := norm_varpi_pos hϖ
  have hrp : ‖(ϖ : PadicAlgCl p)‖ ^ p = (p : ℝ)⁻¹ := by
    rw [norm_varpi_pow hϖ, norm_natCast_p]
  rw [norm_mul, norm_pow, PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation ha,
    zpow_add₀ hr.ne', zpow_natCast, zpow_mul, zpow_natCast, hrp, inv_zpow']

theorem norm_coe_mul_varpi_pow_ne {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) {k n : ℕ}
    (hkn : k < n) (hn : n < p) :
    ‖(a : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ k‖ ≠
      ‖(b : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ n‖ := by
  rw [norm_coe_mul_varpi_pow hϖ ha, norm_coe_mul_varpi_pow hϖ hb]
  intro h
  have he := zpow_right_injective₀ (norm_varpi_pos hϖ) (norm_varpi_lt_one hϖ).ne h
  have hd : (n : ℤ) - k = p * (a.valuation - b.valuation) := by linear_combination -he
  have hkn' : (k : ℤ) < n := by exact_mod_cast hkn
  have hn' : (n : ℤ) < p := by exact_mod_cast hn
  have hp0 : (0 : ℤ) ≤ p := by positivity
  rcases le_or_gt (a.valuation - b.valuation) 0 with hv | hv
  · have := mul_nonpos_of_nonneg_of_nonpos hp0 hv
    linarith
  · have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ a.valuation - b.valuation by omega) hp0
    linarith

theorem norm_sum_varpi_aux (e : ℕ → ℚ_[p]) (n : ℕ) (hn : n ≤ p) :
    (∀ k < n, ‖(e k : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ k‖ ≤
      ‖∑ i ∈ Finset.range n, (e i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i‖) ∧
    ((∑ i ∈ Finset.range n, (e i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i) = 0 ∨
      ∃ k < n, e k ≠ 0 ∧ ‖∑ i ∈ Finset.range n, (e i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i‖ =
        ‖(e k : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ k‖) := by
  induction n with
  | zero => exact ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), Or.inl (by simp)⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Finset.sum_range_succ]
    by_cases hen : e n = 0
    · have ht : (e n : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ n = 0 := by simp [hen]
      rw [ht, add_zero]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h1 k hk
        · rw [ht, norm_zero]
          exact norm_nonneg _
      · rcases h2 with h | ⟨k, hk, hek, hS⟩
        · exact Or.inl h
        · exact Or.inr ⟨k, by omega, hek, hS⟩
    · rcases h2 with h | ⟨k, hk, hek, hS⟩
      · rw [h, zero_add]
        refine ⟨fun k' hk' ↦ ?_, Or.inr ⟨n, by omega, hen, rfl⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
        · have := h1 k' hk'
          rw [h, norm_zero] at this
          exact this.trans (norm_nonneg _)
        · exact le_rfl
      · have hne : ‖∑ i ∈ Finset.range n, (e i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i‖ ≠
            ‖(e n : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ n‖ := by
          rw [hS]
          exact norm_coe_mul_varpi_pow_ne hϖ hek hen hk (by omega)
        have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
        refine ⟨fun k' hk' ↦ ?_, Or.inr ?_⟩
        · rw [hmax]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
          · exact (h1 k' hk').trans (le_max_left _ _)
          · exact le_max_right _ _
        · rcases le_total ‖(e n : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ n‖
            ‖∑ i ∈ Finset.range n, (e i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i‖ with hle | hle
          · exact ⟨k, by omega, hek, by rw [hmax, max_eq_left hle, hS]⟩
          · exact ⟨n, by omega, hen, by rw [hmax, max_eq_right hle]⟩

/-- **The norm gap on `ℚ_p(ϖ)`**: `‖e_m ϖ^m‖ ≤ ‖Σ_{k<p} e_k ϖ^k‖` for `m < p`, `e_k ∈ ℚ_p`. -/
theorem norm_coe_mul_varpi_pow_le_norm_sum (e : ℕ → ℚ_[p]) {m : ℕ} (hm : m < p) :
    ‖(e m : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ m‖ ≤
      ‖∑ i ∈ Finset.range p, (e i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i‖ :=
  (norm_sum_varpi_aux hϖ e p le_rfl).1 m hm

/-- Norms of `ℚ_p` are powers of `p`: `‖a ϖ^m‖ ≤ 1` with `m < p` forces `‖a‖ ≤ 1`. -/
theorem norm_coe_le_one_of_mul_varpi_pow {a : ℚ_[p]} {m : ℕ} (hm : m < p)
    (h : ‖(a : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ m‖ ≤ 1) : ‖(a : PadicAlgCl p)‖ ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [norm_coe_mul_varpi_pow hϖ ha] at h
  have h0 : 0 ≤ (p : ℤ) * a.valuation + m := by
    by_contra hneg
    push Not at hneg
    have := one_lt_zpow_of_neg₀ (norm_varpi_pos hϖ) (norm_varpi_lt_one hϖ) hneg
    linarith
  have hv : 0 ≤ a.valuation := by
    by_contra hv
    push Not at hv
    have h1 := mul_le_mul_of_nonneg_left (show a.valuation ≤ -1 by omega)
      (show (0 : ℤ) ≤ p by positivity)
    have : (m : ℤ) < p := by exact_mod_cast hm
    linarith
  rw [PadicAlgCl.norm_extends]
  exact (Padic.norm_le_one_iff_val_nonneg a).2 hv

/-- **Fixed by `Gal(ℚ̄_p/ℚ_p(ϖ))` means in `ℚ_p(ϖ)`**, written as `Σ_{k<p} b_k ϖ^k`. -/
theorem exists_eq_sum_varpi_of_fixed {x : PadicAlgCl p}
    (hx : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      σ (ϖ : PadicAlgCl p) = ϖ → σ x = x) :
    ∃ b : ℕ → ℚ_[p], x = ∑ i ∈ Finset.range p, (b i : PadicAlgCl p) * (ϖ : PadicAlgCl p) ^ i := by
  classical
  set K : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    IntermediateField.adjoin ℚ_[p] {(ϖ : PadicAlgCl p)} with hK
  have hxK : x ∈ K := by
    by_contra hxK
    have : IsAlgClosure K (PadicAlgCl p) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K⟩
    have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have hdeg : (minpoly K x).natDegree ≠ 1 := fun h ↦ hxK (by
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h
      rw [← hy]
      exact y.2)
    set P := (minpoly K x).map (algebraMap K (PadicAlgCl p)) with hP
    have hsep : P.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K x)
    have hnd : P.roots.Nodup := nodup_roots hsep
    have hcard : P.roots.card = (minpoly K x).natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hP, natDegree_map]
    have h2 : 1 < P.roots.toFinset.card := by
      rw [Multiset.toFinset_card_of_nodup hnd, hcard]
      have := minpoly.natDegree_pos hint
      omega
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne h2 x
    have hyroot : aeval y (minpoly K x) = 0 := by
      rw [Multiset.mem_toFinset, mem_roots (map_monic_ne_zero (minpoly.monic hint)), IsRoot,
        eval_map_algebraMap] at hy
      exact hy
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic x) hyroot
    have hσϖ : (σ.restrictScalars ℚ_[p]) (ϖ : PadicAlgCl p) = ϖ :=
      σ.commutes ⟨(ϖ : PadicAlgCl p), IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
    have hσx : σ x = x := hx _ hσϖ
    exact hyx (σ.injective (hσ.trans hσx.symm))
  have hint : IsIntegral ℚ_[p] (ϖ : PadicAlgCl p) := Algebra.IsIntegral.isIntegral _
  have hmem : x ∈ Algebra.adjoin ℚ_[p] {(ϖ : PadicAlgCl p)} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hxK
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, rfl⟩ := hmem
  have hq : (X ^ p - C (p : ℚ_[p])).Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have hqdeg : (X ^ p - C (p : ℚ_[p])).natDegree = p := natDegree_X_pow_sub_C _
  have hq1 : (X ^ p - C (p : ℚ_[p])) ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hqdeg
    exact hp.out.ne_zero hqdeg.symm
  have hqroot : aeval (ϖ : PadicAlgCl p) (X ^ p - C (p : ℚ_[p])) = 0 := by
    simp [coe_varpi_pow hϖ]
  refine ⟨fun i ↦ (P %ₘ (X ^ p - C (p : ℚ_[p]))).coeff i, ?_⟩
  have hlt := natDegree_modByMonic_lt P hq hq1
  rw [hqdeg] at hlt
  show aeval (ϖ : PadicAlgCl p) P = _
  rw [← aeval_modByMonic_eq_self_of_root hqroot, aeval_eq_sum_range' hlt]
  simp only [Algebra.smul_def]

end TauTrack.FontaineLaffaille
