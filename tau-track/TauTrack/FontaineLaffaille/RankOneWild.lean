module

public import TauTrack.FontaineLaffaille.WildPeriod

/-!
# The Fontaine–Laffaille functor in rank one on `O_{ℚ̄_p}/p`

`T*(M) = Hom_{Fil,φ}(M, A)` on the rank-one objects `M_j(u)` (`concentrated 0 (u • id) j`), on the
genuine period `A = wildPeriod hπ` (`WildPeriod.lean`) in place of FLRankOne's tame model. Fix
`u ∈ 𝔽_p^×`, `0 ≤ j ≤ p − 2`, a lift `c ∈ O` of `(−1)^j u`, and `α ∈ O` with `α^{p−1} = c`.

* `mem_rankOne_wild_of_root`: `π^j β` with `β^p = cβ` solves `φ_j x = u x` in `Fil^j`.
* **`exists_root_of_mem_rankOne_wild`**: every solution is of this form. Write `x = π^j y`; the
  equation says `‖y^p − cy‖ ≤ ‖π‖^{p−1−j} < 1`. If `‖y‖ < 1` then `‖y‖ ≤ ‖π‖^{p−1−j}` (`β = 0`);
  otherwise `exists_pow_eq_near` gives a root `β` of `X^{p−1} − c` within `‖π‖^{p−1−j}` of `y`.
  Either way `π^j y ≡ π^j β mod p`.
* **`mem_rankOne_wild_iff`**: the solutions are exactly the `l • π^j α`, `l ∈ 𝔽_p` (two roots of
  `X^{p−1} − c` differ by `η ∈ μ_{p−1}`, and `η ≡ redRoot η mod p`).
* `mk_pi_pow_mul_ne_zero`: `π^j α ≠ 0` in `O/p`, as `‖π‖^j > ‖π‖^{p−1} = ‖p‖`.
* **`homRankOneWildEquiv`**: `𝔽_p ≃ (M_j(u) ⟶ wildPeriod hπ)`, `l ↦ (1 ↦ l • π^j α)`
  (`homRankOneWildEquiv_hom_one`); `hom_rankOne_wild_eq_smul`.
* **`nat_card_hom_rankOne_wild`**: `T*(M_j(u))` has exactly `p` elements.

So FLRankOne's rank-one computation holds on `O_{ℚ̄_p}/p` itself; in rank one no comparison with
the tame model is needed.

Classical: Fontaine–Laffaille (1982); Serre (1972) for the fundamental character.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime] {π : 𝒪[PadicAlgCl p]}

/-- A lift `c ∈ O` of a nonzero element of `𝔽_p` is a unit. -/
theorem norm_eq_one_of_mk_eq_algebraMap {c : 𝒪[PadicAlgCl p]} {a : ZMod p} (ha : a ≠ 0)
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) a) :
    ‖(c : PadicAlgCl p)‖ = 1 := by
  set d : 𝒪[PadicAlgCl p] := ((a⁻¹.val : ℕ) : 𝒪[PadicAlgCl p])
  have h1 : Ideal.Quotient.mk (pIdeal p) (c * d) = Ideal.Quotient.mk (pIdeal p) 1 := by
    rw [map_mul, hc, mk_natCast_val, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  rw [mk_eq_mk_iff] at h1
  have hlt : ‖((c * d : 𝒪[PadicAlgCl p]) : PadicAlgCl p) - 1‖ < 1 := by
    simpa using h1.trans_lt norm_natCast_p_lt_one
  have hcd : ‖((c * d : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ = 1 := by
    have hne : ‖((c * d : 𝒪[PadicAlgCl p]) : PadicAlgCl p) - 1‖ ≠ ‖(1 : PadicAlgCl p)‖ := by
      rw [norm_one]
      exact hlt.ne
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rwa [sub_add_cancel, norm_one, max_eq_right hlt.le] at this
  rw [Subring.coe_mul, norm_mul] at hcd
  have hc1 : ‖(c : PadicAlgCl p)‖ ≤ 1 := Valued.integer.mem_iff.1 c.2
  have hd1 : ‖(d : PadicAlgCl p)‖ ≤ 1 := Valued.integer.mem_iff.1 d.2
  refine le_antisymm hc1 ?_
  calc 1 = ‖(c : PadicAlgCl p)‖ * ‖(d : PadicAlgCl p)‖ := hcd.symm
    _ ≤ ‖(c : PadicAlgCl p)‖ * 1 := mul_le_mul_of_nonneg_left hd1 (norm_nonneg _)
    _ = ‖(c : PadicAlgCl p)‖ := mul_one _

/-- A unit of `O` has a `(p − 1)`-st root in `O`. -/
theorem exists_pow_eq_of_norm_eq_one {c : 𝒪[PadicAlgCl p]} (hc : ‖(c : PadicAlgCl p)‖ = 1) :
    ∃ α : 𝒪[PadicAlgCl p], α ^ (p - 1) = c := by
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c : PadicAlgCl p) hp1
  have hz1 : ‖z‖ = 1 := norm_eq_one_of_pow_eq hp1.ne' (by rw [hz, hc])
  exact ⟨⟨z, Valued.integer.mem_iff.2 hz1.le⟩, Subtype.ext (by simpa using hz)⟩

section rankOne

variable (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))
include hπ

theorem wildPeriod_mem_fil {i : ℤ} {x : WildPeriod p} :
    x ∈ (wildPeriod hπ).fil i ↔ ∃ y, Ideal.Quotient.mk (pIdeal p) π ^ i.toNat * y = x :=
  flPeriod_mem_fil

theorem wildPeriod_phi_eq {i : ℤ} (hi : 0 ≤ i) {x z : WildPeriod p}
    (hxz : x = Ideal.Quotient.mk (pIdeal p) π ^ i.toNat * z) (hx : x ∈ (wildPeriod hπ).fil i) :
    (wildPeriod hπ).phi i ⟨x, hx⟩ =
      (-1) ^ i.toNat * Ideal.Quotient.mk (pIdeal p) π ^ i.toNat * z ^ p :=
  flPeriod_phi_eq hi hxz hx

omit hπ in
theorem mk_pi_pow_mul (j : ℕ) (β : 𝒪[PadicAlgCl p]) :
    Ideal.Quotient.mk (pIdeal p) (π ^ j * β) =
      Ideal.Quotient.mk (pIdeal p) π ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) β := by
  rw [map_mul, map_pow, Int.toNat_natCast]

omit hπ in
theorem neg_one_pow_sq (R : Type*) [CommRing R] (j : ℕ) : ((-1 : R) ^ j) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- **A root of `X^p − cX` gives a solution**: `π^j β` with `β^p = cβ` lies in `Fil^j` and has
`φ_j(π^j β) = u π^j β`, where `c` lifts `(−1)^j u`. -/
theorem mem_rankOne_wild_of_root {u : ZMod p} {j : ℕ} {c β : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    (hβ : β ^ p = c * β) :
    ∃ hx : Ideal.Quotient.mk (pIdeal p) (π ^ j * β) ∈ (wildPeriod hπ).fil (j : ℤ),
      (wildPeriod hπ).phi j ⟨_, hx⟩ = u • Ideal.Quotient.mk (pIdeal p) (π ^ j * β) := by
  have hxz := mk_pi_pow_mul (π := π) j β
  refine ⟨(wildPeriod_mem_fil hπ).2 ⟨_, hxz.symm⟩, ?_⟩
  have hB : Ideal.Quotient.mk (pIdeal p) β ^ p =
      Ideal.Quotient.mk (pIdeal p) c * Ideal.Quotient.mk (pIdeal p) β := by
    rw [← map_pow, hβ, map_mul]
  rw [wildPeriod_phi_eq hπ (Int.natCast_nonneg j) hxz]
  show ((-1) ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) π ^ (j : ℤ).toNat *
      Ideal.Quotient.mk (pIdeal p) β ^ p : WildPeriod p) =
    u • (Ideal.Quotient.mk (pIdeal p) (π ^ j * β) : WildPeriod p)
  rw [Algebra.smul_def, hB, hc, hxz]
  simp only [Int.toNat_natCast, map_mul, map_pow, map_neg, map_one]
  linear_combination (Ideal.Quotient.mk (pIdeal p) π ^ j * algebraMap (ZMod p) (WildPeriod p) u *
    Ideal.Quotient.mk (pIdeal p) β) * neg_one_pow_sq (WildPeriod p) j

/-- **The analytic heart**: a solution `x ∈ Fil^j` of `φ_j x = u x` is the class of `π^j β` for
a root `β ∈ O` of `X^p − cX`. Writing `x = π^j y`, the equation says
`‖y^p − cy‖ ≤ ‖π‖^{p−1−j} < 1`. If `‖y‖ < 1` this forces `‖y‖ ≤ ‖π‖^{p−1−j}` (take `β = 0`);
otherwise `exists_pow_eq_near` gives a root `β` of `X^{p−1} − c` with
`‖y − β‖ = ‖y^{p−1} − c‖ ≤ ‖π‖^{p−1−j}`. Either way `π^j y ≡ π^j β mod p`. -/
theorem exists_root_of_mem_rankOne_wild {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    {c : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    {x : WildPeriod p} (hx : x ∈ (wildPeriod hπ).fil (j : ℤ))
    (hφ : (wildPeriod hπ).phi j ⟨x, hx⟩ = u • x) :
    ∃ β : 𝒪[PadicAlgCl p], β ^ p = c * β ∧ x = Ideal.Quotient.mk (pIdeal p) (π ^ j * β) := by
  have hp2 := hp.out.two_le
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_mk_eq_algebraMap (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu) hc
  obtain ⟨y', hy'⟩ := (wildPeriod_mem_fil hπ).1 hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  have hxz : x = Ideal.Quotient.mk (pIdeal p) π ^ (j : ℤ).toNat * Ideal.Quotient.mk (pIdeal p) y :=
    hy'.symm
  rw [wildPeriod_phi_eq hπ (Int.natCast_nonneg j) hxz] at hφ
  have hφ' : ((-1) ^ j * Ideal.Quotient.mk (pIdeal p) π ^ j *
      Ideal.Quotient.mk (pIdeal p) y ^ p : WildPeriod p) =
      algebraMap (ZMod p) (WildPeriod p) u *
        (Ideal.Quotient.mk (pIdeal p) π ^ j * Ideal.Quotient.mk (pIdeal p) y) := by
    rw [← Algebra.smul_def]
    simp only [Int.toNat_natCast] at hφ hxz
    rw [← hxz]
    exact hφ
  have hsq := neg_one_pow_sq (WildPeriod p) j
  have hU : algebraMap (ZMod p) (WildPeriod p) u =
      (-1) ^ j * Ideal.Quotient.mk (pIdeal p) c := by
    rw [hc, map_mul, map_pow, map_neg, map_one]
    linear_combination (-algebraMap (ZMod p) (WildPeriod p) u) * hsq
  have h0 : Ideal.Quotient.mk (pIdeal p) (π ^ j * (y ^ p - c * y)) = 0 := by
    simp only [map_mul, map_pow, map_sub]
    linear_combination (-1) ^ j * hφ' +
      ((-1) ^ j * Ideal.Quotient.mk (pIdeal p) π ^ j * Ideal.Quotient.mk (pIdeal p) y) * hU +
      (Ideal.Quotient.mk (pIdeal p) c * Ideal.Quotient.mk (pIdeal p) π ^ j *
        Ideal.Quotient.mk (pIdeal p) y -
        Ideal.Quotient.mk (pIdeal p) π ^ j * Ideal.Quotient.mk (pIdeal p) y ^ p) * hsq
  rw [mk_eq_zero_iff] at h0
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub] at h0
  rw [norm_pi_pow_mul_le_iff hπ (by omega)] at h0
  set r := ‖(π : PadicAlgCl p)‖ ^ (p - 1 - j) with hr
  have hr1 : r < 1 := pow_lt_one₀ (norm_nonneg _) (norm_pi_lt_one hπ) (by omega)
  have hfac : (y : PadicAlgCl p) ^ p - c * y = y * ((y : PadicAlgCl p) ^ (p - 1) - c) := by
    have : (y : PadicAlgCl p) ^ p = y * (y : PadicAlgCl p) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rw [this]
    ring
  obtain ⟨β, hβ, hyβ⟩ : ∃ β : 𝒪[PadicAlgCl p], β ^ p = c * β ∧
      ‖(y : PadicAlgCl p) - β‖ ≤ r := by
    by_cases hy1 : ‖(y : PadicAlgCl p)‖ < 1
    · refine ⟨0, by rw [zero_pow hp.out.ne_zero, mul_zero], ?_⟩
      have hlt : ‖(y : PadicAlgCl p) ^ (p - 1)‖ < ‖-(c : PadicAlgCl p)‖ := by
        rw [norm_neg, hcn, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hy1 (by omega)
      have hyc : ‖(y : PadicAlgCl p) ^ (p - 1) - c‖ = 1 := by
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne,
          max_eq_right hlt.le, norm_neg, hcn]
      rw [hfac, norm_mul, hyc, mul_one] at h0
      simpa using h0
    · have hyn : ‖(y : PadicAlgCl p)‖ = 1 :=
        le_antisymm (Valued.integer.mem_iff.1 y.2) (not_lt.1 hy1)
      rw [hfac, norm_mul, hyn, one_mul] at h0
      obtain ⟨β, hβ, hdist⟩ := exists_pow_eq_near hcn (h0.trans_lt hr1)
      refine ⟨β, ?_, hdist ▸ h0⟩
      calc β ^ p = β ^ (p - 1) * β := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
        _ = c * β := by rw [hβ]
  refine ⟨β, hβ, ?_⟩
  rw [hxz, Int.toNat_natCast, ← map_pow, ← map_mul, mk_eq_mk_iff]
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
  rw [← mul_sub, norm_pi_pow_mul_le_iff hπ (by omega)]
  exact hyβ

/-- The vector `π^j α` (`‖α‖ = 1`, `j ≤ p − 2`) is nonzero in `O/p`: `‖π‖^j > ‖π‖^{p−1} = ‖p‖`. -/
theorem mk_pi_pow_mul_ne_zero {j : ℕ} (hj : j ≤ p - 2) {α : 𝒪[PadicAlgCl p]}
    (hα : ‖(α : PadicAlgCl p)‖ = 1) : Ideal.Quotient.mk (pIdeal p) (π ^ j * α) ≠ 0 := by
  have hp2 := hp.out.two_le
  rw [Ne, mk_eq_zero_iff, Subring.coe_mul, SubmonoidClass.coe_pow,
    norm_pi_pow_mul_le_iff hπ (by omega), hα]
  exact not_le.2 (pow_lt_one₀ (norm_nonneg _) (norm_pi_lt_one hπ) (by omega))

/-- **`T*(M_j(u))` on the wild period is the `𝔽_p`-line through `π^j α`**, for any root `α ∈ O`
of `X^{p−1} − c`, `c` a lift of `(−1)^j u`: the solutions `x ∈ Fil^j` of `φ_j x = u x` are
exactly the `l • π^j α`, `l ∈ 𝔽_p`. Two roots of `X^{p−1} − c` differ by a `(p − 1)`-st root of
unity `η`, and `η ≡ redRoot η mod p`. -/
theorem mem_rankOne_wild_iff {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    {c α : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    (hα : α ^ (p - 1) = c) {x : WildPeriod p} :
    (∃ hx : x ∈ (wildPeriod hπ).fil (j : ℤ), (wildPeriod hπ).phi j ⟨x, hx⟩ = u • x) ↔
      ∃ l : ZMod p, x = l • Ideal.Quotient.mk (pIdeal p) (π ^ j * α) := by
  have hp2 := hp.out.two_le
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_mk_eq_algebraMap (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu) hc
  have hαn : ‖(α : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_pow_eq (n := p - 1) (by omega) (by rw [← SubmonoidClass.coe_pow, hα, hcn])
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp at hαn
  have hαp : α ^ p = c * α := by
    rw [← hα, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  constructor
  · rintro ⟨hx, hφ⟩
    obtain ⟨β, hβ, rfl⟩ := exists_root_of_mem_rankOne_wild hπ hu hj hc hx hφ
    by_cases hβ0 : β = 0
    · exact ⟨0, by rw [hβ0, mul_zero, map_zero, zero_smul]⟩
    have hβc : β ^ (p - 1) = c := by
      refine mul_right_cancel₀ hβ0 ?_
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, hβ]
    obtain ⟨η, rfl⟩ : α ∣ β := by
      rw [Valued.integer.dvd_iff_norm_le, hαn]
      exact Valued.integer.mem_iff.1 β.2
    have hη : η ^ (p - 1) = 1 := by
      refine mul_left_cancel₀ (pow_ne_zero (p - 1) hα0) ?_
      rw [← mul_pow, hβc, mul_one, hα]
    refine ⟨redRoot (η : PadicAlgCl p), ?_⟩
    rw [Algebra.smul_def, ← mk_eq_algebraMap_redRoot hη, ← map_mul]
    congr 1
    ring
  · rintro ⟨l, rfl⟩
    obtain ⟨hx0, hφ0⟩ := mem_rankOne_wild_of_root hπ hc hαp
    refine ⟨Submodule.smul_mem _ l hx0, ?_⟩
    have e : (⟨l • Ideal.Quotient.mk (pIdeal p) (π ^ j * α), Submodule.smul_mem _ l hx0⟩ :
        (wildPeriod hπ).fil (j : ℤ)) = l • ⟨_, hx0⟩ := rfl
    rw [e, map_smulₛₗ, hφ0, RingHom.id_apply]
    show (l • u • Ideal.Quotient.mk (pIdeal p) (π ^ j * α) : WildPeriod p) =
      u • l • Ideal.Quotient.mk (pIdeal p) (π ^ j * α)
    rw [smul_smul, smul_smul, mul_comm]

/-- `T*(M_j(u))` as a set of vectors: the bijection `𝔽_p → {x ∈ Fil^j : φ_j x = u x}`,
`l ↦ l • π^j α`. -/
noncomputable def rankOneWildSolEquiv {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    {c α : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    (hα : α ^ (p - 1) = c) :
    ZMod p ≃ {x : wildPeriod hπ // ∃ hx : x ∈ (wildPeriod hπ).fil (j : ℤ),
      (wildPeriod hπ).phi j ⟨x, hx⟩ = u • x} := by
  refine Equiv.ofBijective (fun l ↦ ⟨l • Ideal.Quotient.mk (pIdeal p) (π ^ j * α),
    (mem_rankOne_wild_iff hπ hu hj hc hα).2 ⟨l, rfl⟩⟩) ⟨fun l l' h ↦ ?_, fun x ↦ ?_⟩
  · have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu) hc
    have hαn : ‖(α : PadicAlgCl p)‖ = 1 :=
      norm_eq_one_of_pow_eq (n := p - 1) (by have := hp.out.two_le; omega)
        (by rw [← SubmonoidClass.coe_pow, hα, hcn])
    have h0 := mk_pi_pow_mul_ne_zero hπ hj hαn
    have h' : (l • Ideal.Quotient.mk (pIdeal p) (π ^ j * α) : WildPeriod p) =
        l' • Ideal.Quotient.mk (pIdeal p) (π ^ j * α) := congrArg Subtype.val h
    exact smul_left_injective (ZMod p) h0 h'
  · obtain ⟨l, hl⟩ := (mem_rankOne_wild_iff hπ hu hj hc hα).1 x.2
    exact ⟨l, Subtype.ext hl.symm⟩

/-- **`T*(M_j(u)) ≅ 𝔽_p` on the wild period**: `l ∈ 𝔽_p` goes to the morphism `M_j(u) ⟶ O/p`
sending `1` to `l • π^j α` (`homRankOneWildEquiv_hom_one`), and every morphism is of this form. -/
noncomputable def homRankOneWildEquiv {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    {c α : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    (hα : α ^ (p - 1) = c) :
    ZMod p ≃ (concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      wildPeriod hπ) :=
  (rankOneWildSolEquiv hπ hu hj hc hα).trans (homRankOneEquiv _ u j).symm

theorem homRankOneWildEquiv_hom_one {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    {c α : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    (hα : α ^ (p - 1) = c) (l : ZMod p) :
    (homRankOneWildEquiv hπ hu hj hc hα l).hom 1 =
      l • (Ideal.Quotient.mk (pIdeal p) (π ^ j * α) : WildPeriod p) :=
  congrArg Subtype.val ((homRankOneEquiv _ u j).apply_symm_apply _)

/-- Every morphism `M_j(u) ⟶ O/p` sends `1` to an `𝔽_p`-multiple of `π^j α`. -/
theorem hom_rankOne_wild_eq_smul {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    {c α : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    (hα : α ^ (p - 1) = c)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      wildPeriod hπ) :
    ∃ l : ZMod p, f.hom 1 = l • (Ideal.Quotient.mk (pIdeal p) (π ^ j * α) : WildPeriod p) :=
  (mem_rankOne_wild_iff hπ hu hj hc hα).1 (homRankOneEquiv _ u j f).2

/-- **The Fontaine–Laffaille functor in rank one on `O_{ℚ̄_p}/p`**: for `u ∈ 𝔽_p^×` and
`0 ≤ j ≤ p − 2`, `T*(M_j(u)) = Hom(M_j(u), O/p)` has exactly `p` elements. -/
theorem nat_card_hom_rankOne_wild {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2) :
    Nat.card (concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      wildPeriod hπ) = p := by
  set c : 𝒪[PadicAlgCl p] := ((((-1) ^ j * u : ZMod p).val : ℕ) : 𝒪[PadicAlgCl p])
  have hc : Ideal.Quotient.mk (pIdeal p) c =
      algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u) := mk_natCast_val _
  obtain ⟨α, hα⟩ := exists_pow_eq_of_norm_eq_one (norm_eq_one_of_mk_eq_algebraMap
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu) hc)
  rw [← Nat.card_congr (homRankOneWildEquiv hπ hu hj hc hα), Nat.card_zmod]

end rankOne

end TauTrack.FontaineLaffaille
