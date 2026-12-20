module

public import TauTrack.FontaineLaffaille.RankTwoNonsplit
import all Mathlib.Basic.Logic.Basic
import all Mathlib.NumberTheory.Padics.Complex
import all Mathlib.RingTheory.Valuation.Discrete.Basic
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
import all TauCeti.NumberTheory.LocalField.Uniformizer
import Aesop.Search.Queue
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Prime
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.QuotSMulTop

/-!
# Fontaine–Laffaille in rank two: `T*(M)` does not split on inertia

For `1 ≤ j ≤ p − 2`, `u₀, u, c ∈ 𝔽_p^×`, inertia acts on `T*(M) = Hom(M, crisPeriod)` by
`(ω^j, b; 0, 1)` (`RankTwoGalois`). Here `b` is not a coboundary on `I_{ℚ_p}`.

* **`isUniformizer_neg_p`**: `−p` is a uniformizer of `ℚ_p` (TauCeti's `IsUniformizer`).
* **`exists_mem_inertia_kummerRed_eq`**: `ζ̄ = ω` takes every value `a ∈ 𝔽_p^×` on `I_{ℚ_p}`.
  TauCeti's Kummer character of a uniformizer is onto (`inertiaKummerCharacter_surjective`), and a
  Teichmüller lift of `a` reduces to `a`. **`exists_mem_inertia_omega_eq`**: the same for Mathlib's
  `modularCyclotomicCharacter`.
* **`exists_mem_inertia_kummerRed_pow_ne_one`**: some `σ ∈ I_{ℚ_p}` has `ω(σ)^j ≠ 1`
  (take `ω(σ)` a generator of `𝔽_p^×`).
* `galWild_mul`: `σ ↦ galWild σ` is multiplicative.
* `gal_eq_self_of_inertia`: an inertia-stable line on which restriction to `M_0(u₀)` is nonzero is
  fixed pointwise, since inertia acts trivially on the quotient `T*(M_0(u₀))`.
* **`gal_eq_smul_of_inertia_fixed`**: a morphism `f` fixed by inertia, with `f ∘ ι ≠ 0`, spans a
  `G_{ℚ_p}`-stable line. For `τ ∈ G_{ℚ_p}`, `τ f − μ f` lies in `T*(M_j(u))` and is fixed by
  inertia (`I` is normal), while inertia acts there by `ω^j ≠ 1`.
* **`not_exists_inertia_splitting`**: for `c ≠ 0` no line of `T*(M)` outside the sub is stable
  under `I_{ℚ_p}`; with `not_exists_galois_splitting`.

Classical: inflation–restriction for `H^1(ℚ_p, 𝔽_p(ω^j))`, whose unramified part vanishes as
`ω^j` is nontrivial on inertia; the surjectivity of the tame character (Serre 1972, §1).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## `ω` is onto on inertia -/

/-- **`−p` is a uniformizer of `ℚ_p`**: `−1` has normalized valuation `0`. -/
theorem isUniformizer_neg_p :
    IsUniformizer ℚ_[p]
      (Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero))) := by
  have e : Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.2 (by exact_mod_cast hp.out.ne_zero)) =
      -1 * padicPrimeUnit p := Units.ext (by simp [coe_padicPrimeUnit])
  have h1 : normalizedValuation ℚ_[p] (-1) = 1 := by
    have h := map_mul (normalizedValuation ℚ_[p]) (-1) (-1)
    rw [neg_one_mul, neg_neg, map_one] at h
    have h' := congrArg Multiplicative.toAdd h
    rw [toAdd_mul, toAdd_one] at h'
    exact Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)
  rw [isUniformizer_def, e, map_mul, h1, one_mul]
  exact isUniformizer_padicPrimeUnit p

/-- **`ζ̄ = ω` takes every value of `𝔽_p^×` on inertia.** -/
theorem exists_mem_inertia_kummerRed_eq {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) {a : ZMod p} (ha : a ≠ 0) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      σ ∈ inertiaSubgroup ℚ_[p] ∧ kummerRed σ π = a := by
  obtain ⟨c, hc1, hc⟩ := exists_pow_eq_one_mk_eq ha
  have hc1' : (c : PadicAlgCl p) ^ (p - 1) = 1 := by
    rw [← SubmonoidClass.coe_pow, hc1, OneMemClass.coe_one]
  have : NeZero (p - 1) := ⟨by have := hp.out.two_le; omega⟩
  obtain ⟨⟨σ, hσ⟩, hσc⟩ := inertiaKummerCharacter_surjective (isUniformizer_neg_p (p := p))
    (p - 1) (coprime_ringChar_padic not_dvd_sub_one)
    (rootsOfUnity.mkOfPowEq (c : PadicAlgCl p) hc1')
  refine ⟨σ, hσ, ?_⟩
  rw [← redRoot_inertiaKummerCharacter_neg_p σ hπ hσ, hσc, rootsOfUnity.coe_mkOfPowEq]
  apply (algebraMap (ZMod p) 𝓀[PadicAlgCl p]).injective
  rw [← residue_eq_algebraMap_redRoot hc1, residue_eq_algebraMap_of_mk_eq hc]

/-- **`ω` is onto `𝔽_p^×` on inertia**, for Mathlib's `modularCyclotomicCharacter`. -/
theorem exists_mem_inertia_omega_eq (a : (ZMod p)ˣ) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] ∧
      modularCyclotomicCharacter (PadicAlgCl p)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv = a := by
  intro _ _
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  obtain ⟨σ, hσ, hk⟩ := exists_mem_inertia_kummerRed_eq hπ a.ne_zero
  exact ⟨σ, hσ, Units.ext ((kummerRed_eq_omega σ hπ).symm.trans hk)⟩

/-- **Some `σ ∈ I_{ℚ_p}` has `ω(σ)^j ≠ 1`** for `1 ≤ j ≤ p − 2`: take `ω(σ)` a generator of
`𝔽_p^×`, of order `p − 1`. -/
theorem exists_mem_inertia_kummerRed_pow_ne_one {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      σ ∈ inertiaSubgroup ℚ_[p] ∧ kummerRed σ π ^ j ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨σ, hσ, hk⟩ := exists_mem_inertia_kummerRed_eq hπ g.ne_zero
  refine ⟨σ, hσ, ?_⟩
  rw [hk, ← Units.val_pow_eq_pow_val, Ne, Units.val_eq_one]
  exact pow_ne_one_of_lt_orderOf (by omega) (by omega)

/-! ## Inertia-stable lines -/

/-- `σ ↦ galWild σ` is multiplicative. -/
theorem galWild_mul (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : WildPeriod p) :
    galWild (σ * τ) x = galWild σ (galWild τ x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [galWild_mk, galWild_mk, galWild_mk]
  congr 1

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-- **An inertia-stable line with `f ∘ ι ≠ 0` is fixed by inertia**: inertia acts trivially on
`T*(M_0(u₀))` (`extIncl_comp_gal_of_inertia`), so the eigenvalue is `1`. -/
theorem gal_eq_self_of_inertia {j : ℕ} (hj1 : 1 ≤ j) {u₀ u c : ZMod p} (hu₀ : u₀ ≠ 0)
    (f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ) (hf : extIncl j hj1 u₀ u c ≫ f ≠ 0)
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {l : ZMod p}
    (hl : ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal σ hϖ).hom m = l • f.hom m)
    (m : ZMod p × ZMod p) : (f ≫ crisPeriodGal σ hϖ).hom m = f.hom m := by
  have h := extIncl_comp_gal_of_inertia hϖ hj1 σ hσ hu₀ f
  have h1 : (f ≫ crisPeriodGal σ hϖ).hom ((1 : ZMod p), (0 : ZMod p)) =
      f.hom ((1 : ZMod p), (0 : ZMod p)) := congrArg (fun g ↦ g.hom (1 : ZMod p)) h
  have hx : f.hom ((1 : ZMod p), (0 : ZMod p)) ≠ 0 := fun h0 ↦
    hf (hom_ext (LinearMap.ext_ring h0))
  have hl1 : l = 1 := by
    have e : (l - 1) • f.hom ((1 : ZMod p), (0 : ZMod p)) = 0 := by
      rw [sub_smul, one_smul, ← hl, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right hx)
  rw [hl m, hl1, one_smul]

/-- **A morphism fixed by inertia, with `f ∘ ι ≠ 0`, spans a `G_{ℚ_p}`-stable line.** Write
`f(e₀) = t mod p` with `t^{p−1} = u₀` and `τ t = η t`, `μ = η mod p`. Then `y = τ f(e_j) − μ f(e_j)`
has `φ_j y = u y`, so is a vector of `T*(M_j(u))`, and is fixed by inertia (`I` is normal). Inertia
acts on `T*(M_j(u))` by `ω^j`, which is not `1` on some `σ₀ ∈ I`. So `y = 0`. -/
theorem gal_eq_smul_of_inertia_fixed {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ)
    (hf : extIncl j hj1 u₀ u c ≫ f ≠ 0)
    (hfix : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] →
      ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal σ hϖ).hom m = f.hom m)
    (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ μ : ZMod p, ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal τ hϖ).hom m = μ • f.hom m := by
  have hp2 := hp.out.two_le
  obtain ⟨h0, h1, hφ0, hφ1⟩ := (homExtEquiv hj1 (crisPeriod hϖ) f).2
  have h0' : f.hom ((1 : ZMod p), (0 : ZMod p)) ∈ (crisPeriod hϖ).fil 0 := h0
  have hφ0' : (crisPeriod hϖ).phi 0 ⟨f.hom (1, 0), h0'⟩ = u₀ • f.hom (1, 0) := hφ0
  have h1' : f.hom ((0 : ZMod p), (1 : ZMod p)) ∈ (crisPeriod hϖ).fil (j : ℤ) := h1
  have hφ1' : (crisPeriod hϖ).phi j ⟨f.hom (0, 1), h1'⟩ =
      c • f.hom (1, 0) + u • f.hom (0, 1) := hφ1
  obtain ⟨_, g1, _, gφ1⟩ := (homExtEquiv hj1 (crisPeriod hϖ) (f ≫ crisPeriodGal τ hϖ)).2
  have g1' : (f ≫ crisPeriodGal τ hϖ).hom ((0 : ZMod p), (1 : ZMod p)) ∈
      (crisPeriod hϖ).fil (j : ℤ) := g1
  have gφ1' : (crisPeriod hϖ).phi j ⟨(f ≫ crisPeriodGal τ hϖ).hom (0, 1), g1'⟩ =
      c • (f ≫ crisPeriodGal τ hϖ).hom (1, 0) + u • (f ≫ crisPeriodGal τ hϖ).hom (0, 1) := gφ1
  have hx0 : f.hom ((1 : ZMod p), (0 : ZMod p)) ≠ 0 := fun h ↦
    hf (hom_ext (LinearMap.ext_ring h))
  obtain ⟨t, ht, htx⟩ := exists_lift_pow_eq hϖ hu₀ hx0 h0' hφ0'
  have hc : ‖(((u₀.val : ℕ) : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_mk_eq_algebraMap hu₀ (mk_natCast_val u₀)
  have ht0 : t ≠ 0 := fun h ↦ by
    have := norm_eq_one_of_pow_eq (n := p - 1) (x := (t : PadicAlgCl p)) (by omega)
      (by rw [← SubmonoidClass.coe_pow, ht]; exact hc)
    rw [h, ZeroMemClass.coe_zero, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨η, hη, hη1⟩ := exists_galInteger_eq_mul_of_pow τ ht0 (n := p - 1) (by
    rw [← SubmonoidClass.coe_pow, ht, Subring.coe_natCast, map_natCast])
  set μ := redRoot (η : PadicAlgCl p)
  have key : galWild τ (Ideal.Quotient.mk (pIdeal p) t) = μ • Ideal.Quotient.mk (pIdeal p) t := by
    rw [galWild_mk, hη, map_mul, mk_eq_algebraMap_redRoot hη1, Algebra.smul_def, mul_comm]
  have k0 : (f ≫ crisPeriodGal τ hϖ).hom ((1 : ZMod p), (0 : ZMod p)) = μ • f.hom (1, 0) :=
    (congrArg (galWild τ) htx.symm).trans (key.trans (congrArg (fun x : WildPeriod p ↦ μ • x)
      htx))
  -- `y = τ f(e_j) − μ f(e_j)` is a vector of `T*(M_j(u))`
  obtain ⟨y, hy⟩ : ∃ y : crisPeriod hϖ,
      y = (f ≫ crisPeriodGal τ hϖ).hom ((0 : ZMod p), (1 : ZMod p)) - μ • f.hom (0, 1) :=
    ⟨_, rfl⟩
  have hym : y ∈ (crisPeriod hϖ).fil (j : ℤ) := by
    rw [hy]
    exact sub_mem g1' (Submodule.smul_mem _ μ h1')
  have hφy : (crisPeriod hϖ).phi j ⟨y, hym⟩ = u • y := by
    have e : (⟨y, hym⟩ : (crisPeriod hϖ).fil (j : ℤ)) =
        ⟨_, g1'⟩ - μ • (⟨_, h1'⟩ : (crisPeriod hϖ).fil (j : ℤ)) := Subtype.ext hy
    rw [e, map_sub, map_smul, gφ1', hφ1', k0, hy]
    module
  obtain ⟨gr, hgr⟩ : ∃ gr : concentrated (0 : ZMod p)
      (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶ crisPeriod hϖ, gr.hom 1 = y :=
    ⟨_, congrArg Subtype.val
      ((homRankOneEquiv (crisPeriod hϖ) u (j : ℤ)).apply_symm_apply ⟨y, hym, hφy⟩)⟩
  -- inertia fixes `y`, and acts on it by `ω^j`
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  obtain ⟨σ₀, hσ₀, hk⟩ := exists_mem_inertia_kummerRed_pow_ne_one hπ hj1 hj
  have e1 := hom_rankOne_cris_inertia hϖ σ₀ hπ hσ₀ hu hj gr
  have hconj : τ⁻¹ * σ₀ * τ ∈ inertiaSubgroup ℚ_[p] :=
    (show (inertiaSubgroup ℚ_[p]).Normal from inferInstance).conj_mem' σ₀ hσ₀ τ
  have A : (crisPeriodGal σ₀ hϖ).hom ((f ≫ crisPeriodGal τ hϖ).hom ((0 : ZMod p), (1 : ZMod p))) =
      (f ≫ crisPeriodGal τ hϖ).hom (0, 1) := by
    have hfx : galWild (τ⁻¹ * σ₀ * τ) (f.hom ((0 : ZMod p), (1 : ZMod p))) = f.hom (0, 1) :=
      hfix _ hconj _
    calc galWild σ₀ (galWild τ (f.hom ((0 : ZMod p), (1 : ZMod p))))
        = galWild (σ₀ * τ) (f.hom ((0 : ZMod p), (1 : ZMod p))) := (galWild_mul _ _ _).symm
      _ = galWild (τ * (τ⁻¹ * σ₀ * τ)) (f.hom ((0 : ZMod p), (1 : ZMod p))) := by
          congr 1
          group
      _ = galWild τ (galWild (τ⁻¹ * σ₀ * τ) (f.hom ((0 : ZMod p), (1 : ZMod p)))) :=
          galWild_mul _ _ _
      _ = galWild τ (f.hom ((0 : ZMod p), (1 : ZMod p))) := by rw [hfx]
  have B : (crisPeriodGal σ₀ hϖ).hom (f.hom ((0 : ZMod p), (1 : ZMod p))) = f.hom (0, 1) :=
    hfix σ₀ hσ₀ _
  have e2 : (gr ≫ crisPeriodGal σ₀ hϖ).hom 1 = gr.hom 1 := by
    change (crisPeriodGal σ₀ hϖ).hom (gr.hom 1) = gr.hom 1
    rw [hgr, hy, map_sub, map_smul, A, B]
  have hy0 : y = 0 := by
    have e3 : (kummerRed σ₀ π ^ j - 1) • gr.hom 1 = 0 := by
      rw [sub_smul, one_smul, ← e1, e2, sub_self]
    rw [← hgr]
    exact (smul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hk)
  have k1 : (f ≫ crisPeriodGal τ hϖ).hom ((0 : ZMod p), (1 : ZMod p)) = μ • f.hom (0, 1) := by
    rw [hy] at hy0
    exact sub_eq_zero.1 hy0
  refine ⟨μ, fun m ↦ ?_⟩
  have e4 : m.1 • (μ • f.hom ((1 : ZMod p), (0 : ZMod p))) +
      m.2 • (μ • f.hom ((0 : ZMod p), (1 : ZMod p))) =
        μ • (m.1 • f.hom ((1 : ZMod p), (0 : ZMod p)) +
          m.2 • f.hom ((0 : ZMod p), (1 : ZMod p))) := by
    rw [smul_add, smul_comm m.1 μ, smul_comm m.2 μ]
  exact (extHom_apply hj1 (f ≫ crisPeriodGal τ hϖ) m).trans
    ((congrArg₂ (fun a b : crisPeriod hϖ ↦ m.1 • a + m.2 • b) k0 k1).trans
      (e4.trans (congrArg (fun x : crisPeriod hϖ ↦ μ • x) (extHom_apply hj1 f m).symm)))

/-- **`T*(M)` does not split on inertia for `c ≠ 0`**: no line of `T*(M)` outside the sub
`T*(M_j(u))` is stable under `I_{ℚ_p}`. Equivalently, the cocycle `b` of `(ω^j, b; 0, 1)` is not
a coboundary on inertia. An inertia-stable line is fixed by inertia (`gal_eq_self_of_inertia`),
hence `G_{ℚ_p}`-stable (`gal_eq_smul_of_inertia_fixed`), against `not_exists_galois_splitting`. -/
theorem not_exists_inertia_splitting {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (hc : c ≠ 0) :
    ¬ ∃ f : extModule j hj1 u₀ u c ⟶ crisPeriod hϖ, extIncl j hj1 u₀ u c ≫ f ≠ 0 ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] →
        ∃ l : ZMod p, ∀ m : ZMod p × ZMod p,
          (f ≫ crisPeriodGal σ hϖ).hom m = l • f.hom m := by
  rintro ⟨f, hf, hI⟩
  have hfix : ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ∈ inertiaSubgroup ℚ_[p] →
      ∀ m : ZMod p × ZMod p, (f ≫ crisPeriodGal σ hϖ).hom m = f.hom m := fun σ hσ m ↦ by
    obtain ⟨l, hl⟩ := hI σ hσ
    exact gal_eq_self_of_inertia hϖ hj1 hu₀ f hf hσ hl m
  exact not_exists_galois_splitting hϖ hj1 hj hu₀ hu hc
    ⟨f, hf, gal_eq_smul_of_inertia_fixed hϖ hj1 hj hu₀ hu f hf hfix⟩

end TauTrack.FontaineLaffaille
