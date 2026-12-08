import TauTrack.FontaineLaffaille.OrdinaryReduction

/-!
# Frobenius on `M(u)` and on `E[p]` over the unramified quadratic extension

`T*(M(u)) = Hom(M(u), crisPeriod)` (`OmegaTwo`) is the set of solutions `0` and `[α ξ]`
(`ξ^{p²−1} = 1`) in `O/p`, where `α^{p²−1} = −cp` and `c` is the Teichmüller lift of `u ∈ 𝔽_p^×`.
Every `σ ∈ G_{ℚ_p}` moves `α` to `α η_σ` with `η_σ^{p²−1} = 1` (`exists_gal_alpha`).

* **`ss_cris_gal_quad`**: `G_{ℚ_{p²}}` (the `τ` fixing `μ_{p²−1}`) acts on `T*(M(u))` through a
  character: `(τ f)(e₀) = η_τ f(e₀)`. So `T*(M(u))` is a line over `𝔽_{p²} ⊂ O/p`, and restricted
  to the unramified quadratic extension it is the character `τ ↦ η̄_τ`; on inertia this is `ω₂`
  (`ss_cris_inertia`).
* **`frob_eta_pow_succ`**: for an arithmetic Frobenius lift `σ`, `η_σ^{p+1} = c · σ(π)/π`
  (`π^{p−1} = −p`): the unit `γ = α^{p+1}/π` has `γ^{p−1} = c`, so `σ γ = γ^p = c γ`.
* **`ss_cris_frob_sq`**, **`ss_cris_frob_sq_omega`**: `σ²` (a Frobenius of `ℚ_{p²}`,
  `frob_sq_root`) acts on `T*(M(u))` by the scalar `u · ω(σ)`:
  `σ²[α ξ] = [α η σ(η) ξ^{p²}] = [α η^{p+1} ξ]`.
* **`ss_cris_frob_not_scalar`**: `σ` itself is not a scalar (it is `𝔽_{p²}`-semilinear:
  `σ[α ξ] = [α η ξ^p]`). So its characteristic polynomial on `T*(M(u))` is `X² − u ω(σ)`.

On `E[p]` (`E/ℤ` with good supersingular reduction at `p ≠ 2`), through the comparison
`E[p] ≃ T*(M(ū))` (`exists_ss_comparison`) and `ū = −1` (`ssUnit_eq_neg_one`):

* **`frob_sq_torsion`**: `σ² = −ω(σ)` on `E[p]`, the Galois form of `[p] = −Frob²`;
* **`frob_not_scalar_torsion`**: `σ` is not a scalar on `E[p]`; so `σ` has characteristic
  polynomial `X² + ω(σ)`: trace `0 = ā_p` and determinant `ω(σ)`;
* **`gal_quad_comm_torsion`**: `G_{ℚ_{p²}}` acts on `E[p]` through an abelian quotient;
* **`frob_sq_torsion_curveX3SubX`**, **`frob_not_scalar_torsion_curveX3SubX`**: the case
  `E_i : y² = x³ − x`, `p ≡ 3 (mod 4)`.

Fill lemmas: `residue_galInteger_of_isArithFrobeniusLift` (a Frobenius lift is `x ↦ x^p` on the
residue field) discharges the `hfrob` hypothesis of `hom_rankOne_wild_frob`
(`hom_rankOne_wild_arithFrob`), `hom_rankOne_cris_frob` and `extIncl_comp_gal_of_frob`.

Classical: Serre (1972), §1.10–1.11 and Prop. 12 (supersingular reduction: `E[p]` is an
`𝔽_{p²}`-line on which tame inertia acts by `ω₂`); Silverman, *AEC* V.2.3.1 (`φ² − a_p φ + p = 0`,
so `φ² = −p` when `a_p = 0`) `[memory]`.
-/

open WeierstrassCurve CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Frobenius lifts and inertia on the residue field -/

section residue

/-- **An arithmetic Frobenius lift induces `x ↦ x^p` on the residue field of `K̄`.** This is the
`hfrob` hypothesis of `hom_rankOne_wild_frob`, `hom_rankOne_cris_frob` and
`extIncl_comp_gal_of_frob`. -/
theorem residue_galInteger_of_isArithFrobeniusLift {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) (x : 𝒪[PadicAlgCl p]) :
    residue 𝒪[PadicAlgCl p] (galInteger σ x) = residue 𝒪[PadicAlgCl p] x ^ p := by
  rw [← map_pow, Valued.integer.residue_eq_residue_iff_norm_sub_lt_one, coe_galInteger_apply,
    SubmonoidClass.coe_pow]
  exact norm_frob_sub_pow_lt_one hσ (Valued.integer.norm_le_one x)

/-- **Inertia acts trivially on the residue field of `K̄`.** -/
theorem residue_galInteger_of_mem_inertia {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ inertiaSubgroup ℚ_[p]) (x : 𝒪[PadicAlgCl p]) :
    residue 𝒪[PadicAlgCl p] (galInteger σ x) = residue 𝒪[PadicAlgCl p] x := by
  rw [Valued.integer.residue_eq_residue_iff_norm_sub_lt_one, coe_galInteger_apply]
  exact norm_inertia_sub_lt_one hσ (Valued.integer.norm_le_one x)

/-- **`hom_rankOne_wild_frob` for every arithmetic Frobenius lift**: the residue-field hypothesis
is `residue_galInteger_of_isArithFrobeniusLift`. -/
theorem hom_rankOne_wild_arithFrob {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) {u : ZMod p} (hu : u ≠ 0) {j : ℕ}
    (hj : j ≤ p - 2) {c α : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    (hα : α ^ (p - 1) = c) (hσc : σ c = c)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      wildPeriod hπ) :
    (f ≫ wildPeriodGal σ hπ).hom 1 = (kummerRed σ π ^ j * ((-1) ^ j * u)) • f.hom 1 :=
  hom_rankOne_wild_frob σ hπ (residue_galInteger_of_isArithFrobeniusLift hσ) hu hj hc hα hσc f

end residue

/-! ## Serre's `ω` as an element of `𝔽_p` -/

section omega

/-- Serre's `ω(σ)`: the mod-`p` cyclotomic character, as an element of `𝔽_p`. -/
noncomputable def omegaRed (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : ZMod p :=
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  ((modularCyclotomicCharacter (PadicAlgCl p)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
      (ZMod p)ˣ) : ZMod p)

theorem kummerRed_eq_omegaRed (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) : kummerRed σ π = omegaRed σ :=
  kummerRed_eq_omega σ hπ

end omega

/-! ## A Frobenius lift on the roots `α ξ` -/

section roots

theorem pow_sq_eq_self {ξ : 𝒪[PadicAlgCl p]} (hξ : ξ ^ (p ^ 2 - 1) = 1) : ξ ^ (p ^ 2) = ξ := by
  have h1 : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)
  rw [← h1, pow_succ, hξ, one_mul]

variable {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hσ : IsArithFrobeniusLift ℚ_[p] σ)
include hσ

/-- A Frobenius lift raises the `(p² − 1)`-st roots of unity to the `p`-th power. -/
theorem frob_root_sq_sub_one {ξ : 𝒪[PadicAlgCl p]} (hξ : ξ ^ (p ^ 2 - 1) = 1) :
    σ (ξ : PadicAlgCl p) = (ξ : PadicAlgCl p) ^ p :=
  apply_eq_pow_of_isArithFrobeniusLift hσ not_dvd_sq_sub_one
    (by rw [← SubmonoidClass.coe_pow, hξ, OneMemClass.coe_one])

/-- **`σ²` fixes `μ_{p²−1}`**: the square of a Frobenius lift lies in `G_{ℚ_{p²}}`. -/
theorem frob_sq_root {ξ : PadicAlgCl p} (hξ : ξ ^ (p ^ 2 - 1) = 1) : σ (σ ξ) = ξ := by
  have hξ1 : ‖ξ‖ ≤ 1 :=
    (norm_eq_one_of_pow_eq (n := p ^ 2 - 1) (by have := one_lt_sq_sub_one (p := p); omega)
      (by rw [hξ, norm_one])).le
  have hξO : (⟨ξ, Valued.integer.mem_iff.2 hξ1⟩ : 𝒪[PadicAlgCl p]) ^ (p ^ 2 - 1) = 1 :=
    Subtype.ext (by simpa using hξ)
  have h := frob_root_sq_sub_one hσ hξO
  have h2 := congrArg Subtype.val (pow_sq_eq_self hξO)
  simp only [SubmonoidClass.coe_pow] at h h2
  rw [h, map_pow, h, ← pow_mul, ← sq, h2]

/-- **`η^{p+1} = c · σ(π)/π`** for a Frobenius lift `σ` and `σ(α) = α η`: the unit
`γ = α^{p+1}/π` has `γ^{p−1} = c`, a root of unity of order prime to `p`, so
`σ(γ) = γ^p = γ c`; compare `σ(α^{p+1}) = σ(γ) σ(π)`. -/
theorem frob_eta_pow_succ {c α π η : 𝒪[PadicAlgCl p]} (hc1 : c ^ (p - 1) = 1)
    (hα : α ^ (p ^ 2 - 1) = -(c * p)) (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))
    (hσα : σ (α : PadicAlgCl p) = α * η) :
    (η : PadicAlgCl p) ^ (p + 1) = c * (σ π / π) := by
  have hpK : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hαK : (α : PadicAlgCl p) ^ (p ^ 2 - 1) = -((c : PadicAlgCl p) * p) := by
    simpa using congrArg Subtype.val hα
  have hπK : (π : PadicAlgCl p) ^ (p - 1) = -(p : PadicAlgCl p) := by
    simpa using congrArg Subtype.val hπ
  have hcK : (c : PadicAlgCl p) ^ (p - 1) = 1 := by simpa using congrArg Subtype.val hc1
  have hπ0 : (π : PadicAlgCl p) ≠ 0 := fun h ↦ pi_ne_zero hπ (Subtype.ext h)
  have hc0 : (c : PadicAlgCl p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by have := hp.out.two_le; omega)] at hcK
    exact zero_ne_one hcK
  have hα0 : (α : PadicAlgCl p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by have := one_lt_sq_sub_one (p := p); omega)] at hαK
    exact mul_ne_zero hc0 hpK (neg_eq_zero.1 hαK.symm)
  have hsq : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    have := Nat.sq_sub_sq p 1
    rw [one_pow] at this
    exact this.symm
  set γ : PadicAlgCl p := (α : PadicAlgCl p) ^ (p + 1) / π with hγ
  have hγc : γ ^ (p - 1) = c := by
    rw [hγ, div_pow, ← pow_mul, hsq, hαK, hπK, neg_div_neg_eq, mul_div_assoc, div_self hpK,
      mul_one]
  have hσγ : σ γ = γ ^ p :=
    apply_eq_pow_of_isArithFrobeniusLift hσ not_dvd_sub_one_sq (by rw [sq, pow_mul, hγc, hcK])
  have hγp : γ ^ p = γ * c := by
    rw [← hγc, ← pow_succ', Nat.sub_add_cancel hp.out.one_le]
  have hαγ : (α : PadicAlgCl p) ^ (p + 1) = γ * π := by rw [hγ, div_mul_cancel₀ _ hπ0]
  have hγ0 : γ ≠ 0 := div_ne_zero (pow_ne_zero _ hα0) hπ0
  have key : γ * π * (η : PadicAlgCl p) ^ (p + 1) = γ * π * (c * (σ π / π)) := by
    calc γ * π * (η : PadicAlgCl p) ^ (p + 1) = (σ (α : PadicAlgCl p)) ^ (p + 1) := by
          rw [hσα, mul_pow, hαγ]
      _ = σ γ * σ π := by rw [← map_pow, hαγ, map_mul]
      _ = γ * π * (c * (σ π / π)) := by
          rw [hσγ, hγp]
          field_simp
  exact mul_left_cancel₀ (mul_ne_zero hγ0 hπ0) key

end roots

/-! ## `G_{ℚ_{p²}}` and the square of a Frobenius lift on `T*(M(u))` -/

section module

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p])) {u : ZMod p}

theorem ssEval_comp_gal (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (f : ssModule u ⟶ crisPeriod hϖ) :
    ssEval hϖ (f ≫ crisPeriodGal σ hϖ) = galWild σ (ssEval hϖ f) := rfl

/-- **`G_{ℚ_{p²}}` acts on `T*(M(u))` through a character**: if `τ` fixes the `(p² − 1)`-st roots
of unity (`τ ∈ G_{ℚ_{p²}}`), there is one `η` with `η^{p²−1} = 1` and `(τ f)(e₀) = η f(e₀)` for
every `f`. On the solutions `[α ξ]`, `τ` fixes `ξ` and moves `α` to `α η` (`exists_gal_alpha`).
So `T*(M(u))` is a line over `𝔽_{p²} = μ_{p²−1} ∪ {0} ⊂ O/p`, and `τ ↦ η̄` is its character. -/
theorem ss_cris_gal_quad {τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hτ : ∀ ζ : PadicAlgCl p, ζ ^ (p ^ 2 - 1) = 1 → τ ζ = ζ) (hu : u ≠ 0) :
    ∃ η : 𝒪[PadicAlgCl p], η ^ (p ^ 2 - 1) = 1 ∧ ∀ f : ssModule u ⟶ crisPeriod hϖ,
      ssEval hϖ (f ≫ crisPeriodGal τ hϖ) = Ideal.Quotient.mk (pIdeal p) η * ssEval hϖ f := by
  obtain ⟨c, α, -, hc1, hc, hα, -⟩ := exists_ss_data hu
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap hu hc
  obtain ⟨η, hη, hτα⟩ := exists_gal_alpha τ hc1 hc hcn hα
  refine ⟨η, hη, fun f ↦ ?_⟩
  obtain ⟨h, hφ⟩ := ss_cris_sol hϖ f
  rw [ssEval_comp_gal]
  rcases exists_root_of_ss_sol hϖ hc hcn hα h hφ with h0 | ⟨ξ, hξ, hx⟩
  · rw [h0, map_zero, mul_zero]
  rw [hx, galWild_mk, ← map_mul]
  congr 1
  apply Subtype.ext
  have hτξ : τ (ξ : PadicAlgCl p) = ξ :=
    hτ _ (by rw [← SubmonoidClass.coe_pow, hξ, OneMemClass.coe_one])
  rw [coe_galInteger_apply, Subring.coe_mul, Subring.coe_mul, Subring.coe_mul, map_mul, hτα, hτξ]
  ring

variable {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}

/-- **The square of a Frobenius lift on `T*(M(u))` is the scalar `u · ζ̄(σ)`**, `ζ̄(σ)` the
reduced Kummer ratio `σ(π)/π` (`π^{p−1} = −p`). On `[α ξ]`: `σ²(α ξ) = α η σ(η) σ²(ξ) =
α η^{p+1} ξ` and `η^{p+1} = c σ(π)/π` (`frob_eta_pow_succ`). -/
theorem ss_cris_frob_sq (hσ : IsArithFrobeniusLift ℚ_[p] σ) (hu : u ≠ 0)
    {π : 𝒪[PadicAlgCl p]} (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))
    (f : ssModule u ⟶ crisPeriod hϖ) :
    ssEval hϖ ((f ≫ crisPeriodGal σ hϖ) ≫ crisPeriodGal σ hϖ) =
      algebraMap (ZMod p) (WildPeriod p) (u * kummerRed σ π) * ssEval hϖ f := by
  obtain ⟨c, α, -, hc1, hc, hα, -⟩ := exists_ss_data hu
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap hu hc
  obtain ⟨h, hφ⟩ := ss_cris_sol hϖ f
  rw [ssEval_comp_gal, ssEval_comp_gal]
  rcases exists_root_of_ss_sol hϖ hc hcn hα h hφ with h0 | ⟨ξ, hξ, hx⟩
  · rw [h0, map_zero, map_zero, mul_zero]
  obtain ⟨η, hη, hσα⟩ := exists_gal_alpha σ hc1 hc hcn hα
  obtain ⟨κ, -, hκ, hκK⟩ := exists_galInteger_eq_mul σ (pi_ne_zero hπ) (galois_pi_pow σ hπ)
  have hk : algebraMap (ZMod p) (WildPeriod p) (kummerRed σ π) =
      Ideal.Quotient.mk (pIdeal p) κ := by
    rw [mk_eq_algebraMap_redRoot hκ, hκK, kummerRed]
  rw [hx, galWild_mk, galWild_mk, map_mul (algebraMap (ZMod p) (WildPeriod p)), ← hc, hk,
    ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  have hξ2 : ((ξ : PadicAlgCl p) ^ p) ^ p = ξ := by
    rw [← pow_mul, ← sq]
    simpa using congrArg Subtype.val (pow_sq_eq_self hξ)
  have hη2 : (η : PadicAlgCl p) * (η : PadicAlgCl p) ^ p = c * κ := by
    rw [← pow_succ', frob_eta_pow_succ hσ hc1 hα hπ hσα, hκK]
  rw [coe_galInteger_apply, coe_galInteger_apply, Subring.coe_mul, map_mul, map_mul, hσα,
    map_mul, hσα, frob_root_sq_sub_one hσ hξ, map_pow, frob_root_sq_sub_one hσ hξ,
    frob_root_sq_sub_one hσ hη, hξ2, Subring.coe_mul, Subring.coe_mul, Subring.coe_mul]
  linear_combination ((α : PadicAlgCl p) * ξ) * hη2

/-- **`σ² = u · ω(σ)` on `T*(M(u))`** for every arithmetic Frobenius lift `σ`
(`kummerRed_eq_omega`). -/
theorem ss_cris_frob_sq_omega (hσ : IsArithFrobeniusLift ℚ_[p] σ) (hu : u ≠ 0)
    (f : ssModule u ⟶ crisPeriod hϖ) :
    ssEval hϖ ((f ≫ crisPeriodGal σ hϖ) ≫ crisPeriodGal σ hϖ) =
      algebraMap (ZMod p) (WildPeriod p) (u * omegaRed σ) * ssEval hϖ f := by
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  rw [← kummerRed_eq_omegaRed σ hπ]
  exact ss_cris_frob_sq hϖ hσ hu hπ f

/-- **A Frobenius lift is not a scalar on `T*(M(u))`**, not even an `O/p`-scalar: on the solutions
`[α]` and `[α ζ]` (`ζ` primitive of order `p² − 1`) it gives `[α η]` and `[α η ζ^p]`, and a common
scalar would force `ζ^p ≡ ζ`, i.e. `ζ^{p−1} = 1`. With `ss_cris_frob_sq`: `σ` has minimal, hence
characteristic, polynomial `X² − u ζ̄(σ)` on the 2-dimensional `T*(M(u))`. -/
theorem ss_cris_frob_not_scalar (hσ : IsArithFrobeniusLift ℚ_[p] σ) (hu : u ≠ 0)
    (k : WildPeriod p) :
    ∃ f : ssModule u ⟶ crisPeriod hϖ, ssEval hϖ (f ≫ crisPeriodGal σ hϖ) ≠ k * ssEval hϖ f := by
  by_contra! H
  obtain ⟨c, α, ζ, hc1, hc, hα, hζ⟩ := exists_ss_data hu
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap hu hc
  have hζO : ζ ^ (p ^ 2 - 1) = 1 := Subtype.ext (by simpa using hζ.pow_eq_one)
  have hn1 : 1 < p ^ 2 - 1 := one_lt_sq_sub_one
  have hζn : ‖(ζ : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_pow_eq (n := p ^ 2 - 1) (by omega) (by rw [hζ.pow_eq_one, norm_one])
  obtain ⟨hpα, -, -⟩ := norm_p_lt_norm_alpha hcn hα
  obtain ⟨η, hη, hσα⟩ := exists_gal_alpha σ hc1 hc hcn hα
  have hηn : ‖(η : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_pow_eq (n := p ^ 2 - 1) (by omega)
      (by rw [← SubmonoidClass.coe_pow, hη, OneMemClass.coe_one, norm_one])
  have hgal : ∀ m : ℕ, galWild σ (Ideal.Quotient.mk (pIdeal p) (α * ζ ^ m)) =
      Ideal.Quotient.mk (pIdeal p) (α * η * ζ ^ (p * m)) := by
    intro m
    rw [galWild_mk]
    congr 1
    apply Subtype.ext
    rw [coe_galInteger_apply, Subring.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, hσα,
      frob_root_sq_sub_one hσ hζO, Subring.coe_mul, Subring.coe_mul, SubmonoidClass.coe_pow,
      ← pow_mul]
  have hval : ∀ m : ℕ, galWild σ (Ideal.Quotient.mk (pIdeal p) (α * ζ ^ m)) =
      k * Ideal.Quotient.mk (pIdeal p) (α * ζ ^ m) := by
    intro m
    obtain ⟨h, hφ⟩ := ss_sol_of_root hϖ hc hcn (root_alpha_mul_pow hα hζO m)
    obtain ⟨f, hf⟩ := exists_ssEval_eq hϖ h hφ
    have := H f
    rwa [ssEval_comp_gal, hf] at this
  have e0 := hval 0
  have e1 := hval 1
  rw [hgal, mul_zero, pow_zero, mul_one, mul_one] at e0
  rw [hgal, mul_one, pow_one] at e1
  have e2 : Ideal.Quotient.mk (pIdeal p) (α * η * ζ ^ p) =
      Ideal.Quotient.mk (pIdeal p) (α * η * ζ) := by
    rw [e1, map_mul (Ideal.Quotient.mk (pIdeal p)) (α * η) ζ, e0,
      map_mul (Ideal.Quotient.mk (pIdeal p)) α ζ, mul_assoc]
  rw [mk_eq_mk_iff] at e2
  have e3 : ((α * η * ζ ^ p : 𝒪[PadicAlgCl p]) : PadicAlgCl p) - ((α * η * ζ : 𝒪[PadicAlgCl p]) :
      PadicAlgCl p) = α * η * ζ * ((ζ : PadicAlgCl p) ^ (p - 1) - 1) := by
    push_cast
    have : (ζ : PadicAlgCl p) ^ p = ζ * ζ ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    rw [this]
    ring
  rw [e3, norm_mul, norm_mul, norm_mul, hηn, hζn, mul_one, mul_one] at e2
  have hlt : ‖(ζ : PadicAlgCl p) ^ (p - 1) - 1‖ < 1 := by
    by_contra! hge
    have := mul_le_mul_of_nonneg_left hge (norm_nonneg (α : PadicAlgCl p))
    rw [mul_one] at this
    exact absurd (this.trans e2) (not_le.2 hpα)
  have hroot : ζ ^ (p - 1) = 1 := by
    refine eq_of_pow_eq_one_of_norm_sub_lt_one not_dvd_sq_sub_one ?_ (one_pow _) ?_
    · rw [← pow_mul, mul_comm, pow_mul, hζO, one_pow]
    · simpa using hlt
  have hdvd := (hζ.pow_eq_one_iff_dvd (p - 1)).1 (by simpa using congrArg Subtype.val hroot)
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hle := Nat.le_of_dvd hp1 hdvd
  have : p - 1 < p ^ 2 - 1 := by
    have := hp.out.two_le
    have : p < p ^ 2 := by nlinarith
    omega
  omega

end module

/-! ## `E[p]` over the unramified quadratic extension -/

section curve

open scoped Classical

variable (W : WeierstrassCurve ℤ)

/-- **`σ² = −ω(σ)` on `E[p]`** for every `E/ℤ` with good supersingular reduction at `p ≠ 2` and
every arithmetic Frobenius lift `σ`: through the comparison `E[p] ≃ T*(M(ū))`
(`exists_ss_comparison`), `σ²` acts by `ū · ω(σ)` (`ss_cris_frob_sq`), and `ū = −1`
(`ssUnit_eq_neg_one`). The Galois form of `[p] = −Frob²`. -/
theorem frob_sq_torsion (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {n : ℤ} (hn : (n : ZMod p) = -omegaRed σ)
    {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : P ∈ Submodule.torsionBy ℤ (W⁄(PadicAlgCl p)).toAffine.Point (p : ℤ)) :
    Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)
      (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P) = n • P := by
  obtain ⟨ϖ, hϖ⟩ := exists_pow_eq_p (p := p)
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  obtain ⟨Φ, hadd, hgal⟩ := exists_ss_comparison W hϖ hp2 hΔ hss
  have hu := ssUnit_ne_zero W hΔ hss
  obtain ⟨f, hf⟩ := Φ.surjective ⟨P, hP⟩
  let Φ' := AddEquiv.mk' Φ hadd
  let e : (ssModule (ssUnit W p) ⟶ crisPeriod hϖ) →+ WildPeriod p :=
    AddMonoidHom.mk' (ssEval hϖ) (ssEval_add hϖ)
  have hU : ssUnit W p * kummerRed σ π = (n : ZMod p) := by
    rw [ssUnit_eq_neg_one W hΔ hss, kummerRed_eq_omegaRed σ hπ, hn, neg_one_mul]
  have h1 : (f ≫ crisPeriodGal σ hϖ) ≫ crisPeriodGal σ hϖ = n • f := by
    apply ssEval_injective hϖ
    rw [ss_cris_frob_sq hϖ hσ hu hπ f, hU, map_intCast, ← zsmul_eq_mul]
    exact (map_zsmul e n f).symm
  have h2 : (Φ (n • f) : (W⁄(PadicAlgCl p)).toAffine.Point) = n • (Φ f : _) :=
    congrArg Subtype.val (map_zsmul Φ' n f)
  have hPf : P = (Φ f : (W⁄(PadicAlgCl p)).toAffine.Point) := by rw [hf]
  rw [hPf, ← hgal σ f, ← hgal σ (f ≫ crisPeriodGal σ hϖ), h1, h2]

/-- **A Frobenius lift is not a scalar on `E[p]`** (`ss_cris_frob_not_scalar` through the
comparison). With `frob_sq_torsion`: for `P` with `σ P ∉ ℤ P`, `σ` has matrix
`[[0, −ω(σ)], [1, 0]]` in the basis `(P, σ P)`, so its trace is `0 = ā_p` and its determinant is
`ω(σ)`. -/
theorem frob_not_scalar_torsion (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) (k : ℤ) :
    ∃ P ∈ Submodule.torsionBy ℤ (W⁄(PadicAlgCl p)).toAffine.Point (p : ℤ),
      Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P ≠ k • P := by
  obtain ⟨ϖ, hϖ⟩ := exists_pow_eq_p (p := p)
  obtain ⟨Φ, hadd, hgal⟩ := exists_ss_comparison W hϖ hp2 hΔ hss
  have hu := ssUnit_ne_zero W hΔ hss
  obtain ⟨f, hf⟩ := ss_cris_frob_not_scalar hϖ hσ hu (k : WildPeriod p)
  refine ⟨Φ f, (Φ f).2, fun h ↦ hf ?_⟩
  let Φ' := AddEquiv.mk' Φ hadd
  let e : (ssModule (ssUnit W p) ⟶ crisPeriod hϖ) →+ WildPeriod p :=
    AddMonoidHom.mk' (ssEval hϖ) (ssEval_add hϖ)
  have h1 : f ≫ crisPeriodGal σ hϖ = k • f := by
    apply Φ.injective
    apply Subtype.ext
    rw [hgal σ f, h]
    exact (congrArg Subtype.val (map_zsmul Φ' k f)).symm
  rw [h1, ← zsmul_eq_mul]
  exact map_zsmul e k f

/-- **`G_{ℚ_{p²}}` acts on `E[p]` through an abelian quotient**: any two `τ, τ'` fixing the
`(p² − 1)`-st roots of unity commute on `E[p]`, since both act on `T*(M(ū))` by scalars in
`μ_{p²−1}` (`ss_cris_gal_quad`). -/
theorem gal_quad_comm_torsion (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p)
    {τ τ' : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hτ : ∀ ζ : PadicAlgCl p, ζ ^ (p ^ 2 - 1) = 1 → τ ζ = ζ)
    (hτ' : ∀ ζ : PadicAlgCl p, ζ ^ (p ^ 2 - 1) = 1 → τ' ζ = ζ)
    {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : P ∈ Submodule.torsionBy ℤ (W⁄(PadicAlgCl p)).toAffine.Point (p : ℤ)) :
    Affine.Point.map (τ' : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)
      (Affine.Point.map (τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P) =
    Affine.Point.map (τ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)
      (Affine.Point.map (τ' : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P) := by
  obtain ⟨ϖ, hϖ⟩ := exists_pow_eq_p (p := p)
  obtain ⟨Φ, -, hgal⟩ := exists_ss_comparison W hϖ hp2 hΔ hss
  have hu := ssUnit_ne_zero W hΔ hss
  obtain ⟨η, -, hη⟩ := ss_cris_gal_quad hϖ hτ hu
  obtain ⟨η', -, hη'⟩ := ss_cris_gal_quad hϖ hτ' hu
  obtain ⟨f, hf⟩ := Φ.surjective ⟨P, hP⟩
  have h1 : (f ≫ crisPeriodGal τ hϖ) ≫ crisPeriodGal τ' hϖ =
      (f ≫ crisPeriodGal τ' hϖ) ≫ crisPeriodGal τ hϖ := by
    apply ssEval_injective hϖ
    rw [hη', hη, hη, hη', mul_left_comm]
  have hPf : P = (Φ f : (W⁄(PadicAlgCl p)).toAffine.Point) := by rw [hf]
  rw [hPf, ← hgal τ f, ← hgal τ' (f ≫ crisPeriodGal τ hϖ), ← hgal τ' f,
    ← hgal τ (f ≫ crisPeriodGal τ' hϖ), h1]

/-- **`E_i : y² = x³ − x` at `p ≡ 3 (mod 4)`: `σ² = −ω(σ)` on `E_i[p]`.** -/
theorem frob_sq_torsion_curveX3SubX (hp4 : p % 4 = 3)
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hσ : IsArithFrobeniusLift ℚ_[p] σ) {n : ℤ}
    (hn : (n : ZMod p) = -omegaRed σ)
    {P : ((CurveX3SubX.curve ℤ)⁄(PadicAlgCl p)).toAffine.Point}
    (hP : P ∈ Submodule.torsionBy ℤ ((CurveX3SubX.curve ℤ)⁄(PadicAlgCl p)).toAffine.Point
      (p : ℤ)) :
    Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)
      (Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P) = n • P :=
  frob_sq_torsion _ (by omega) (not_dvd_Δ_curveX3SubX (by omega))
    (isSupersingular_curveX3SubX_zmod hp4) hσ hn hP

/-- **`E_i` at `p ≡ 3 (mod 4)`: a Frobenius lift is not a scalar on `E_i[p]`.** -/
theorem frob_not_scalar_torsion_curveX3SubX (hp4 : p % 4 = 3)
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hσ : IsArithFrobeniusLift ℚ_[p] σ) (k : ℤ) :
    ∃ P ∈ Submodule.torsionBy ℤ ((CurveX3SubX.curve ℤ)⁄(PadicAlgCl p)).toAffine.Point (p : ℤ),
      Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P ≠ k • P :=
  frob_not_scalar_torsion _ (by omega) (not_dvd_Δ_curveX3SubX (by omega))
    (isSupersingular_curveX3SubX_zmod hp4) hσ k

end curve

end TauTrack.FontaineLaffaille
