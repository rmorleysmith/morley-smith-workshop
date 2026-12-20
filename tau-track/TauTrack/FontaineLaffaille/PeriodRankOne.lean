module

public import TauTrack.FontaineLaffaille.PeriodCris
public import TauTrack.FontaineLaffaille.WildInertia

/-!
# Rank one on the truncated crystalline period: `T*(M_j(u)) = ω^j ⊗ unr(u)`

On `crisPeriod hϖ` (`ϖ^p = p`, `Fil^i = ϖ^i (O/p)`, `φ_i(ϖ^i y) = (−1)^i y^p`) the rank-one
solutions are those of this morning's `wildPeriod hπ` (`π^{p−1} = −p`), with `u` replaced by
`(−1)^j u`. So the rank-one results of `RankOneWild`, `WildGalois` and `WildInertia` transfer,
and the sign `(−1)^j` of the old normalisation disappears: on the crystalline period the
rank-one object of jump `j` with `φ_j = u` goes to `ω^j ⊗ unr(u)`, Fontaine–Laffaille's
normalisation (`M_1(1)` gives `ω`, the reduction of `t = log[ε]`).

* `norm_pi_le_norm_varpi`, `norm_varpi_pow_succ_le`: `‖π‖ ≤ ‖ϖ‖` and `‖ϖ‖^{j+1} ≤ ‖π‖^j` for
  `j ≤ p − 1` (valuations `1/(p − 1)`, `1/p`).
* `exists_pi_pow_eq_varpi_pow_mul`: `π^j = ϖ^j τ` with `τ^p = (−1)^j π^j`.
* **`crisPeriod_mk_pi_pow_mul`**: `π^j y ∈ Fil^j` and `φ_j(π^j y) = π^j y^p`, which is `(−1)^j`
  times the wild `φ_j`.
* **`exists_eq_mk_pi_pow_mul`**: every solution `x ∈ Fil^j` of `φ_j x = u x` (`j ≤ p − 2`) lies in
  `π^j (O/p)`. Writing `x = ϖ^j z`, `‖ϖ^j z‖ > ‖π^j‖` would make `z^p` dominate, so `‖z‖ ≤ ‖ϖ‖`
  and `‖ϖ^j z‖ ≤ ‖ϖ‖^{j+1} ≤ ‖π‖^j`.
* **`rankOne_cris_iff_wild`**, `homRankOneCrisEquivWild`: the solutions for `(j, u)` on the
  crystalline period are the solutions for `(j, (−1)^j u)` on the wild period.
* **`nat_card_hom_rankOne_cris`**: `T*(M_j(u))` has exactly `p` elements; `nat_card_sol_cris`.
* **`hom_rankOne_cris_inertia`**, **`hom_rankOne_cris_frob`**: inertia acts by
  `kummerRed σ π ^ j` (`= ω(σ)^j`, `hom_rankOne_cris_inertia_omega`), a Frobenius lift by
  `kummerRed σ π ^ j · u`.

Classical: Fontaine–Laffaille (1982); Serre (1972) for the fundamental character.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime] {ϖ π : 𝒪[PadicAlgCl p]}

theorem natCast_p_ne_zero_integer : (p : 𝒪[PadicAlgCl p]) ≠ 0 := by
  intro h
  have h' := congrArg (fun z : 𝒪[PadicAlgCl p] ↦ ‖(z : PadicAlgCl p)‖) h
  simp only [Subring.coe_natCast, ZeroMemClass.coe_zero, norm_zero] at h'
  exact norm_natCast_p_pos.ne' h'

section compare

variable (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))
include hϖ hπ

/-- `‖π‖ ≤ ‖ϖ‖`: valuations `1/(p − 1) ≥ 1/p`. -/
theorem norm_pi_le_norm_varpi : ‖(π : PadicAlgCl p)‖ ≤ ‖(ϖ : PadicAlgCl p)‖ := by
  have hp2 := hp.out.two_le
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
    (n := p * (p - 1)) (Nat.mul_ne_zero hp.out.ne_zero (by omega))).1 ?_
  rw [pow_mul', norm_pi_pow hπ, pow_mul, norm_varpi_pow hϖ]
  exact pow_le_pow_of_le_one (norm_nonneg _) norm_natCast_p_lt_one.le (by omega)

/-- `‖ϖ‖^{j+1} ≤ ‖π‖^j` for `j ≤ p − 1`: `(j + 1)/p ≥ j/(p − 1)`. -/
theorem norm_varpi_pow_succ_le {j : ℕ} (hj : j ≤ p - 1) :
    ‖(ϖ : PadicAlgCl p)‖ ^ (j + 1) ≤ ‖(π : PadicAlgCl p)‖ ^ j := by
  have hp2 := hp.out.two_le
  refine (pow_le_pow_iff_left₀ (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
    (n := p * (p - 1)) (Nat.mul_ne_zero hp.out.ne_zero (by omega))).1 ?_
  have e1 : (‖(ϖ : PadicAlgCl p)‖ ^ (j + 1)) ^ (p * (p - 1)) =
      (‖(ϖ : PadicAlgCl p)‖ ^ p) ^ ((j + 1) * (p - 1)) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have e2 : (‖(π : PadicAlgCl p)‖ ^ j) ^ (p * (p - 1)) =
      (‖(π : PadicAlgCl p)‖ ^ (p - 1)) ^ (j * p) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [e1, e2, norm_varpi_pow hϖ, norm_pi_pow hπ]
  refine pow_le_pow_of_le_one (norm_nonneg _) norm_natCast_p_lt_one.le ?_
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hj ⊢
  nlinarith

/-- `π^j = ϖ^j τ` in `O`, with `τ^p = (−1)^j π^j`. -/
theorem exists_pi_pow_eq_varpi_pow_mul (j : ℕ) :
    ∃ τ : 𝒪[PadicAlgCl p], π ^ j = ϖ ^ j * τ ∧ τ ^ p = (-1) ^ j * π ^ j := by
  obtain ⟨τ, hτ⟩ : ϖ ^ j ∣ π ^ j := by
    rw [Valued.integer.dvd_iff_norm_le]
    simp only [SubmonoidClass.coe_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_pi_le_norm_varpi hϖ hπ) j
  refine ⟨τ, hτ, ?_⟩
  have hπp : π ^ p = -(p : 𝒪[PadicAlgCl p]) * π := by
    rw [← hπ, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  refine mul_left_cancel₀ (pow_ne_zero j natCast_p_ne_zero_integer) ?_
  calc (p : 𝒪[PadicAlgCl p]) ^ j * τ ^ p = (ϖ ^ j * τ) ^ p := by
        rw [mul_pow, ← pow_mul, mul_comm j p, pow_mul, hϖ]
    _ = (π ^ p) ^ j := by rw [← hτ, ← pow_mul, ← pow_mul, mul_comm]
    _ = (p : 𝒪[PadicAlgCl p]) ^ j * ((-1) ^ j * π ^ j) := by
        rw [hπp, mul_pow, neg_pow]
        ring

/-- **The comparison of the two periods on `π^j (O/p)`**: `π^j y ∈ Fil^j` of the crystalline
period, and `φ_j(π^j y) = π^j y^p`, that is `(−1)^j` times the wild `φ_j(π^j y) = (−1)^j π^j y^p`.
-/
theorem crisPeriod_mk_pi_pow_mul {j : ℕ} (hj : j < p) (y : 𝒪[PadicAlgCl p]) :
    ∃ hx : Ideal.Quotient.mk (pIdeal p) (π ^ j * y) ∈ (crisPeriod hϖ).fil (j : ℤ),
      (crisPeriod hϖ).phi j ⟨_, hx⟩ = Ideal.Quotient.mk (pIdeal p) (π ^ j * y ^ p) := by
  obtain ⟨τ, hτ, hτp⟩ := exists_pi_pow_eq_varpi_pow_mul hϖ hπ j
  have hxz : Ideal.Quotient.mk (pIdeal p) (π ^ j * y) =
      Ideal.Quotient.mk (pIdeal p) ϖ ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) (τ * y) := by
    rw [hτ, Int.toNat_natCast, mul_assoc, map_mul, map_pow]
  refine ⟨(crisPeriod_mem_fil hϖ).2 ⟨_, hxz.symm⟩, ?_⟩
  rw [crisPeriod_phi_eq hϖ (Int.natCast_nonneg j) (by exact_mod_cast hj) hxz]
  show ((-1) ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) (τ * y) ^ p : WildPeriod p) =
    Ideal.Quotient.mk (pIdeal p) (π ^ j * y ^ p)
  rw [← map_pow, mul_pow, hτp, Int.toNat_natCast]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (Ideal.Quotient.mk (pIdeal p) π ^ j * Ideal.Quotient.mk (pIdeal p) y ^ p) *
    neg_one_pow_sq (WildPeriod p) j

/-- **Solutions on the crystalline period lie in `π^j (O/p)`**: if `x ∈ Fil^j` solves
`φ_j x = u x` with `j ≤ p − 2`, then `x = π^j y`. Writing `x = ϖ^j z`, the equation says
`‖z^p − c ϖ^j z‖ ≤ ‖p‖` (`c` a lift of `(−1)^j u`). If `‖ϖ^j z‖ > ‖π‖^j`, then
`‖z‖^{p−1} > ‖ϖ‖^j`, so `z^p` dominates and `‖z‖ ≤ ‖ϖ‖`, whence
`‖ϖ^j z‖ ≤ ‖ϖ‖^{j+1} ≤ ‖π‖^j`, a contradiction. -/
theorem exists_eq_mk_pi_pow_mul {u : ZMod p} {j : ℕ} (hj : j ≤ p - 2) {x : WildPeriod p}
    (hx : x ∈ (crisPeriod hϖ).fil (j : ℤ)) (hφ : (crisPeriod hϖ).phi j ⟨x, hx⟩ = u • x) :
    ∃ y : 𝒪[PadicAlgCl p], x = Ideal.Quotient.mk (pIdeal p) (π ^ j * y) := by
  have hp2 := hp.out.two_le
  obtain ⟨z', hz'⟩ := (crisPeriod_mem_fil hϖ).1 hx
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
  have hxz : x = Ideal.Quotient.mk (pIdeal p) ϖ ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) z :=
    hz'.symm
  rw [crisPeriod_phi_eq hϖ (Int.natCast_nonneg j) (by omega) hxz] at hφ
  set c : 𝒪[PadicAlgCl p] := ((((-1) ^ j * u : ZMod p).val : ℕ) : 𝒪[PadicAlgCl p]) with hcdef
  have hc : Ideal.Quotient.mk (pIdeal p) c =
      (-1) ^ j * algebraMap (ZMod p) (WildPeriod p) u := by
    rw [mk_natCast_val, map_mul, map_pow, map_neg, map_one]
  have hφ' : ((-1) ^ j * Ideal.Quotient.mk (pIdeal p) z ^ p : WildPeriod p) =
      algebraMap (ZMod p) (WildPeriod p) u *
        (Ideal.Quotient.mk (pIdeal p) ϖ ^ j * Ideal.Quotient.mk (pIdeal p) z) := by
    rw [← Algebra.smul_def]
    simp only [Int.toNat_natCast] at hφ hxz
    rw [← hxz]
    exact hφ
  have h0 : Ideal.Quotient.mk (pIdeal p) (z ^ p - c * ϖ ^ j * z) = 0 := by
    simp only [map_sub, map_mul, map_pow]
    rw [hc]
    linear_combination (-1) ^ j * hφ' -
      (Ideal.Quotient.mk (pIdeal p) z ^ p) * neg_one_pow_sq (WildPeriod p) j
  rw [mk_eq_zero_iff] at h0
  simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, SubmonoidClass.coe_pow] at h0
  set a := ‖(ϖ : PadicAlgCl p)‖
  set b := ‖(π : PadicAlgCl p)‖
  set t := ‖(z : PadicAlgCl p)‖
  have ha : 0 < a := norm_varpi_pos hϖ
  have hc1 : ‖(c : PadicAlgCl p)‖ ≤ 1 := Valued.integer.mem_iff.1 c.2
  have key : a ^ j * t ≤ b ^ j := by
    by_contra hlt
    push Not at hlt
    have ht : 0 < t := by
      by_contra ht0
      push Not at ht0
      have : a ^ j * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha.le _) ht0
      exact (lt_irrefl _ ((pow_nonneg (norm_nonneg _) _).trans_lt (hlt.trans_le this)))
    -- `‖z‖^{p−1} > ‖ϖ‖^j`
    have h1 : a ^ j < t ^ (p - 1) := by
      have := pow_lt_pow_left₀ hlt (pow_nonneg (norm_nonneg _) _) (n := p - 1) (by omega)
      rw [← pow_mul, mul_comm j, pow_mul, norm_pi_pow hπ, ← norm_varpi_pow hϖ, mul_pow] at this
      have e : (a ^ p) ^ j = (a ^ j) ^ (p - 1) * a ^ j := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, ← pow_mul, ← pow_mul, mul_comm]
      rw [e] at this
      exact lt_of_mul_lt_mul_left this (pow_nonneg (pow_nonneg ha.le _) _)
    have h2 : ‖(c : PadicAlgCl p) * ϖ ^ j * z‖ < ‖(z : PadicAlgCl p) ^ p‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc ‖(c : PadicAlgCl p)‖ * a ^ j * t ≤ 1 * a ^ j * t := by gcongr
        _ = a ^ j * t := by rw [one_mul]
        _ < t ^ (p - 1) * t := mul_lt_mul_of_pos_right h1 ht
        _ = t ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    have h3 : ‖(z : PadicAlgCl p) ^ p - c * ϖ ^ j * z‖ = t ^ p := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg]; exact h2.ne'), norm_neg, max_eq_left h2.le, norm_pow]
    have h4 : t ≤ a := by
      rw [h3, ← norm_varpi_pow hϖ] at h0
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) ha.le hp.out.ne_zero).1 h0
    have h5 : a ^ j * t ≤ b ^ j :=
      calc a ^ j * t ≤ a ^ j * a := mul_le_mul_of_nonneg_left h4 (pow_nonneg ha.le _)
        _ = a ^ (j + 1) := (pow_succ a j).symm
        _ ≤ b ^ j := norm_varpi_pow_succ_le hϖ hπ (by omega)
    exact (lt_irrefl _ (hlt.trans_le h5))
  obtain ⟨y, hy⟩ : π ^ j ∣ ϖ ^ j * z := by
    rw [Valued.integer.dvd_iff_norm_le]
    simpa only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow] using key
  refine ⟨y, ?_⟩
  rw [hxz, Int.toNat_natCast, ← map_pow, ← map_mul, hy]

/-- **The rank-one solutions of the two periods agree**: for `j ≤ p − 2`, `x` solves
`φ_j x = u x` in `Fil^j` of the crystalline period iff it solves `φ_j x = (−1)^j u x` in `Fil^j`
of the wild period. -/
theorem rankOne_cris_iff_wild {u : ZMod p} {j : ℕ} (hj : j ≤ p - 2) {x : WildPeriod p} :
    (∃ hx : x ∈ (crisPeriod hϖ).fil (j : ℤ), (crisPeriod hϖ).phi j ⟨x, hx⟩ = u • x) ↔
      ∃ hx : x ∈ (wildPeriod hπ).fil (j : ℤ),
        (wildPeriod hπ).phi j ⟨x, hx⟩ = ((-1) ^ j * u) • x := by
  have hp2 := hp.out.two_le
  have hsq := neg_one_pow_sq (WildPeriod p) j
  constructor
  · rintro ⟨hx, hφ⟩
    obtain ⟨y, rfl⟩ := exists_eq_mk_pi_pow_mul hϖ hπ hj hx hφ
    obtain ⟨hx', hφ'⟩ := crisPeriod_mk_pi_pow_mul hϖ hπ (j := j) (by omega) y
    have hxz := mk_pi_pow_mul (π := π) j y
    refine ⟨(wildPeriod_mem_fil hπ).2 ⟨_, hxz.symm⟩, ?_⟩
    rw [wildPeriod_phi_eq hπ (Int.natCast_nonneg j) hxz]
    have e : (crisPeriod hϖ).phi j ⟨_, hx⟩ = (crisPeriod hϖ).phi j ⟨_, hx'⟩ := rfl
    rw [e, hφ'] at hφ
    have h2 : (Ideal.Quotient.mk (pIdeal p) (π ^ j * y ^ p) : WildPeriod p) =
        algebraMap (ZMod p) (WildPeriod p) u * Ideal.Quotient.mk (pIdeal p) (π ^ j * y) := by
      rw [← Algebra.smul_def]
      exact hφ
    show ((-1) ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) π ^ (j : ℤ).toNat *
        Ideal.Quotient.mk (pIdeal p) y ^ p : WildPeriod p) =
      ((-1) ^ j * u) • (Ideal.Quotient.mk (pIdeal p) (π ^ j * y) : WildPeriod p)
    rw [Algebra.smul_def]
    simp only [Int.toNat_natCast, map_mul, map_pow, map_neg, map_one] at h2 ⊢
    linear_combination (-1) ^ j * h2
  · rintro ⟨hx, hφ⟩
    obtain ⟨y', hy'⟩ := (wildPeriod_mem_fil hπ).1 hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    have hxy : x = Ideal.Quotient.mk (pIdeal p) (π ^ j * y) := by
      rw [← hy', Int.toNat_natCast, map_mul, map_pow]
    subst hxy
    obtain ⟨hx', hφ'⟩ := crisPeriod_mk_pi_pow_mul hϖ hπ (j := j) (by omega) y
    refine ⟨hx', ?_⟩
    rw [hφ']
    rw [wildPeriod_phi_eq hπ (Int.natCast_nonneg j) (mk_pi_pow_mul j y)] at hφ
    have h2 : ((-1) ^ j * Ideal.Quotient.mk (pIdeal p) π ^ j * Ideal.Quotient.mk (pIdeal p) y ^ p :
        WildPeriod p) = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u) *
          Ideal.Quotient.mk (pIdeal p) (π ^ j * y) := by
      rw [← Algebra.smul_def]
      have hφ' := hφ
      simp only [Int.toNat_natCast] at hφ'
      exact hφ'
    show (Ideal.Quotient.mk (pIdeal p) (π ^ j * y ^ p) : WildPeriod p) =
      u • (Ideal.Quotient.mk (pIdeal p) (π ^ j * y) : WildPeriod p)
    rw [Algebra.smul_def]
    simp only [map_mul, map_pow, map_neg, map_one] at h2 ⊢
    linear_combination (-1) ^ j * h2 -
      (Ideal.Quotient.mk (pIdeal p) π ^ j * Ideal.Quotient.mk (pIdeal p) y ^ p -
        algebraMap (ZMod p) (WildPeriod p) u *
          (Ideal.Quotient.mk (pIdeal p) π ^ j * Ideal.Quotient.mk (pIdeal p) y)) * hsq

/-- The rank-one solution sets, as subtypes of the two period objects. -/
def solCrisEquivWild {u : ZMod p} {j : ℕ} (hj : j ≤ p - 2) :
    {x : crisPeriod hϖ // ∃ hx : x ∈ (crisPeriod hϖ).fil (j : ℤ),
      (crisPeriod hϖ).phi j ⟨x, hx⟩ = u • x} ≃
    {x : wildPeriod hπ // ∃ hx : x ∈ (wildPeriod hπ).fil (j : ℤ),
      (wildPeriod hπ).phi j ⟨x, hx⟩ = ((-1) ^ j * u) • x} :=
  Equiv.subtypeEquiv (α := (crisPeriod hϖ : Type)) (β := (wildPeriod hπ : Type))
    (Equiv.refl (WildPeriod p)) fun _ ↦ rankOne_cris_iff_wild hϖ hπ hj

/-- `T*(M_j(u))` on the crystalline period is `T*(M_j((−1)^j u))` on the wild period: the
bijection keeps the vector `f.hom 1` (`homRankOneCrisEquivWild_hom_one`). -/
noncomputable def homRankOneCrisEquivWild {u : ZMod p} {j : ℕ} (hj : j ≤ p - 2) :
    (concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      crisPeriod hϖ) ≃
    (concentrated (0 : ZMod p) (((-1) ^ j * u) • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
      (j : ℤ) ⟶ wildPeriod hπ) :=
  (homRankOneEquiv _ u j).trans ((solCrisEquivWild hϖ hπ hj).trans (homRankOneEquiv _ _ j).symm)

theorem homRankOneCrisEquivWild_hom_one {u : ZMod p} {j : ℕ} (hj : j ≤ p - 2)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      crisPeriod hϖ) :
    (homRankOneCrisEquivWild hϖ hπ hj f).hom 1 = f.hom 1 := by
  have := (homRankOneEquiv (wildPeriod hπ) ((-1) ^ j * u) (j : ℤ)).apply_symm_apply
    (solCrisEquivWild hϖ hπ hj (homRankOneEquiv _ u j f))
  exact congrArg Subtype.val this

end compare

/-! ## The count and the Galois action -/

section count

variable (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-- **The Fontaine–Laffaille functor in rank one on the crystalline period**: for `u ∈ 𝔽_p^×`
and `0 ≤ j ≤ p − 2`, `T*(M_j(u)) = Hom(M_j(u), crisPeriod)` has exactly `p` elements. -/
theorem nat_card_hom_rankOne_cris {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2) :
    Nat.card (concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      crisPeriod hϖ) = p := by
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  rw [Nat.card_congr (homRankOneCrisEquivWild hϖ hπ hj),
    nat_card_hom_rankOne_wild hπ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu) hj]

/-- The rank-one solution set `{x ∈ Fil^j : φ_j x = u x}` of the crystalline period has `p`
elements. -/
theorem nat_card_sol_cris {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2) :
    Nat.card {x : crisPeriod hϖ // ∃ hx : x ∈ (crisPeriod hϖ).fil (j : ℤ),
      (crisPeriod hϖ).phi j ⟨x, hx⟩ = u • x} = p := by
  rw [← Nat.card_congr (homRankOneEquiv _ u j), nat_card_hom_rankOne_cris hϖ hu hj]

variable (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {π : 𝒪[PadicAlgCl p]}
  (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))

include hπ in
/-- **Inertia on `T*(M_j(u))` over the crystalline period acts by `ζ̄(σ)^j`**,
`ζ̄(σ) = kummerRed σ π = ω(σ)` (`hom_rankOne_cris_inertia_omega`). -/
theorem hom_rankOne_cris_inertia (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {u : ZMod p} (hu : u ≠ 0)
    {j : ℕ} (hj : j ≤ p - 2)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      crisPeriod hϖ) :
    (f ≫ crisPeriodGal σ hϖ).hom 1 = kummerRed σ π ^ j • f.hom 1 := by
  set g := homRankOneCrisEquivWild hϖ hπ hj f
  have hg : g.hom 1 = f.hom 1 := homRankOneCrisEquivWild_hom_one hϖ hπ hj f
  have e1 : (f ≫ crisPeriodGal σ hϖ).hom 1 = (g ≫ wildPeriodGal σ hπ).hom 1 := by
    show galWild σ (f.hom 1) = galWild σ (g.hom 1)
    rw [hg]
  rw [e1, hom_rankOne_wild_inertia σ hπ hσ
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu) hj g, hg]
  rfl

include hπ in
/-- **Frobenius on `T*(M_j(u))` over the crystalline period**: if `σ` induces `x ↦ x^p` on the
residue field, it acts by `ζ̄(σ)^j · u`. With `hom_rankOne_cris_inertia`:
`T*(M_j(u)) = ω^j ⊗ unr(u)`. -/
theorem hom_rankOne_cris_frob
    (hfrob : ∀ x : 𝒪[PadicAlgCl p],
      residue 𝒪[PadicAlgCl p] (galInteger σ x) = residue 𝒪[PadicAlgCl p] x ^ p)
    {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      crisPeriod hϖ) :
    (f ≫ crisPeriodGal σ hϖ).hom 1 = (kummerRed σ π ^ j * u) • f.hom 1 := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hu' : (-1) ^ j * u ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu
  have huu : ((-1 : ZMod p) ^ j * ((-1) ^ j * u)) = u := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  set c : 𝒪[PadicAlgCl p] := ((u.val : ℕ) : 𝒪[PadicAlgCl p])
  have hc0 : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u :=
    mk_natCast_val u
  have hc : Ideal.Quotient.mk (pIdeal p) c =
      algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * ((-1) ^ j * u)) := by rw [huu, hc0]
  obtain ⟨α, hα⟩ := exists_pow_eq_of_norm_eq_one (norm_eq_one_of_mk_eq_algebraMap hu hc0)
  have hσc : σ c = c := by
    simp only [c, Subring.coe_natCast, map_natCast]
  set g := homRankOneCrisEquivWild hϖ hπ hj f
  have hg : g.hom 1 = f.hom 1 := homRankOneCrisEquivWild_hom_one hϖ hπ hj f
  have e1 : (f ≫ crisPeriodGal σ hϖ).hom 1 = (g ≫ wildPeriodGal σ hπ).hom 1 := by
    show galWild σ (f.hom 1) = galWild σ (g.hom 1)
    rw [hg]
  rw [e1, hom_rankOne_wild_frob σ hπ hfrob hu' hj hc hα hσc g, hg, huu]
  rfl

/-- **Inertia acts on `T*(M_j(u))` over the crystalline period by `ω^j`**, Mathlib's mod-`p`
cyclotomic character (`kummerRed_eq_omega`). -/
theorem hom_rankOne_cris_inertia_omega (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {u : ZMod p}
    (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      crisPeriod hϖ) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    (f ≫ crisPeriodGal σ hϖ).hom 1 = ((modularCyclotomicCharacter (PadicAlgCl p)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
        (ZMod p)ˣ) : ZMod p) ^ j • f.hom 1 := by
  intro _ _
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  have hω : kummerRed σ π = ((modularCyclotomicCharacter (PadicAlgCl p)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
        (ZMod p)ˣ) : ZMod p) := kummerRed_eq_omega σ hπ
  rw [hom_rankOne_cris_inertia hϖ σ hπ hσ hu hj f, hω]

end count

end TauTrack.FontaineLaffaille
