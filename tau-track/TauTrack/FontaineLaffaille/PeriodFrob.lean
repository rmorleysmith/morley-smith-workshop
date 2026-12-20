module

public import TauTrack.FontaineLaffaille.RankTwoInertia

/-!
# Frobenius lifts on the crystalline period, without a residue-field hypothesis

`hom_rankOne_cris_frob` and `extIncl_comp_gal_of_frob` take `σ` inducing `x ↦ x^p` on the residue
field of `O = 𝒪[ℚ̄_p]`. Here the same conclusions hold for TauCeti's arithmetic Frobenius lifts
(`IsArithFrobeniusLift ℚ_p σ`: `σ` is Frobenius on `ℚ_p^{ur}`), which exist
(`exists_isArithFrobeniusLift`). The proof only uses `σ` on roots of unity of order prime to `p`.

* `apply_eq_pow_of_isArithFrobeniusLift`: `σ ζ = ζ^p` for `ζ^m = 1`, `p ∤ m` (TauCeti's
  `IsArithFrobeniusLift.apply_of_pow_eq_one`, with `#𝓀[ℚ_p] = p`).
* `kummerRed_of_isArithFrobeniusLift`: for `α^{p−1} = c`, `c^{p−1} = 1`, `kummerRed σ α = c mod p`,
  since `σ α / α = α^{p−1} = c`.
* **`hom_rankOne_cris_arithFrob`**: a Frobenius lift acts on `T*(M_j(u))` by `ζ̄(σ)^j · u`.
* **`extIncl_comp_gal_of_arithFrob`**: it acts on the quotient `T*(M_0(u₀))` of `T*(M)` by `u₀`.
* **`exists_frob_hom_rankOne_cris`**: the witness: some `σ ∈ G_{ℚ_p}` acts on every
  `T*(M_j(u))` by `ζ̄(σ)^j · u`.

Classical: Frobenius acts on `T*(M_j(u)) = ω^j ⊗ unr(u)` through the unramified twist
(Fontaine–Laffaille 1982).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime]

/-- A Frobenius lift raises roots of unity of order prime to `p` to the `p`-th power. -/
theorem apply_eq_pow_of_isArithFrobeniusLift {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {m : ℕ} (hm : ¬ p ∣ m) {x : PadicAlgCl p}
    (hx : x ^ m = 1) : σ x = x ^ p := by
  have h := hσ.apply_of_pow_eq_one (coprime_ringChar_padic hm) hx
  rw [_root_.Padic.natCard_residueField p] at h
  exact h

/-- For a Frobenius lift `σ` and `α^{p−1} = c` with `c^{p−1} = 1`: `kummerRed σ α = c mod p`. -/
theorem kummerRed_of_isArithFrobeniusLift {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {c α : 𝒪[PadicAlgCl p]} (hc1 : c ^ (p - 1) = 1)
    (hα : α ^ (p - 1) = c) {a : ZMod p}
    (hca : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) a) :
    kummerRed σ α = a := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hcK : (c : PadicAlgCl p) ^ (p - 1) = 1 := by
    rw [← SubmonoidClass.coe_pow, hc1, OneMemClass.coe_one]
  have hαK : (α : PadicAlgCl p) ^ (p - 1) = c := by rw [← SubmonoidClass.coe_pow, hα]
  have hα1 : (α : PadicAlgCl p) ^ ((p - 1) * (p - 1)) = 1 := by rw [pow_mul, hαK, hcK]
  have hσα : σ α = (α : PadicAlgCl p) ^ p :=
    apply_eq_pow_of_isArithFrobeniusLift hσ (by rw [← pow_two]; exact not_dvd_sub_one_sq) hα1
  have hα0 : (α : PadicAlgCl p) ≠ 0 := by
    intro h
    rw [h, zero_pow (mul_ne_zero hp1 hp1)] at hα1
    exact zero_ne_one hα1
  have hq : σ (α : PadicAlgCl p) / α = c := by
    rw [hσα, div_eq_iff hα0, ← hαK, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  rw [kummerRed, hq]
  apply (algebraMap (ZMod p) 𝓀[PadicAlgCl p]).injective
  rw [← residue_eq_algebraMap_redRoot hc1, residue_eq_algebraMap_of_mk_eq hca]

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-- **A Frobenius lift acts on `T*(M_j(u))` by `ζ̄(σ)^j · u`**: `hom_rankOne_cris_frob` for
TauCeti's `IsArithFrobeniusLift`, through `hom_rankOne_wild_galois` with `c` a `(p − 1)`-st root
of unity lifting `u`. -/
theorem hom_rankOne_cris_arithFrob (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) {u : ZMod p} (hu : u ≠ 0) {j : ℕ}
    (hj : j ≤ p - 2)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      crisPeriod hϖ) :
    (f ≫ crisPeriodGal σ hϖ).hom 1 = (kummerRed σ π ^ j * u) • f.hom 1 := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hu' : (-1 : ZMod p) ^ j * u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu
  have huu : ((-1 : ZMod p) ^ j * ((-1) ^ j * u)) = u := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  obtain ⟨c, hc1, hc⟩ := exists_pow_eq_one_mk_eq hu
  have hcK : (c : PadicAlgCl p) ^ (p - 1) = 1 := by
    rw [← SubmonoidClass.coe_pow, hc1, OneMemClass.coe_one]
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_pow_eq hp1 (by rw [hcK, norm_one])
  obtain ⟨α, hα⟩ := exists_pow_eq_of_norm_eq_one hcn
  have hσc : σ c = c := by
    rw [apply_eq_pow_of_isArithFrobeniusLift hσ not_dvd_sub_one hcK]
    calc (c : PadicAlgCl p) ^ p = (c : PadicAlgCl p) ^ (p - 1) * c := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      _ = c := by rw [hcK, one_mul]
  have hc' : Ideal.Quotient.mk (pIdeal p) c =
      algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * ((-1) ^ j * u)) := by rw [huu, hc]
  set g := homRankOneCrisEquivWild hϖ hπ hj f
  have hg : g.hom 1 = f.hom 1 := homRankOneCrisEquivWild_hom_one hϖ hπ hj f
  have e1 : (f ≫ crisPeriodGal σ hϖ).hom 1 = (g ≫ wildPeriodGal σ hπ).hom 1 := by
    show galWild σ (f.hom 1) = galWild σ (g.hom 1)
    rw [hg]
  rw [e1, hom_rankOne_wild_galois σ hπ hu' hj hc' hα hσc g, hg,
    kummerRed_of_isArithFrobeniusLift hσ hc1 hα hc]
  rfl

/-- **A Frobenius lift acts on the quotient `T*(M_0(u₀))` of `T*(M)` by `u₀`**:
`extIncl_comp_gal_of_frob` for TauCeti's `IsArithFrobeniusLift`. -/
theorem extIncl_comp_gal_of_arithFrob {j : ℕ} (hj1 : 1 ≤ j) {u₀ u c : ZMod p}
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (hσ : IsArithFrobeniusLift ℚ_[p] σ)
    (hu₀ : u₀ ≠ 0) (f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ) :
    (extIncl j hj1 u₀ u c ≫ f ≫ crisPeriodGal σ hϖ).hom 1 =
      u₀ • (extIncl j hj1 u₀ u c ≫ f).hom 1 := by
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  have h := hom_rankOne_cris_arithFrob hϖ σ hσ hπ hu₀ (j := 0) (Nat.zero_le _)
    (extIncl j hj1 u₀ u c ≫ f)
  rw [pow_zero, one_mul] at h
  rw [← Category.assoc]
  exact h

/-- **The Frobenius witness**: some `σ ∈ G_{ℚ_p}` (an arithmetic Frobenius lift, TauCeti's
`exists_isArithFrobeniusLift`) acts on every `T*(M_j(u))` by `ζ̄(σ)^j · u`. -/
theorem exists_frob_hom_rankOne_cris {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, IsArithFrobeniusLift ℚ_[p] σ ∧
      ∀ {u : ZMod p}, u ≠ 0 → ∀ {j : ℕ}, j ≤ p - 2 →
        ∀ f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
          crisPeriod hϖ, (f ≫ crisPeriodGal σ hϖ).hom 1 = (kummerRed σ π ^ j * u) • f.hom 1 := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift ℚ_[p]
  exact ⟨σ, hσ, fun hu _ hj f ↦ hom_rankOne_cris_arithFrob hϖ σ hσ hπ hu hj f⟩

end TauTrack.FontaineLaffaille
