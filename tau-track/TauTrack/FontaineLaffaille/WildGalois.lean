module

public import TauTrack.FontaineLaffaille.RankOneWild
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.Topology.Algebra.Valued.Integer
import all Mathlib.Tactic.ITauto
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.LayerTateModule.Basic
import all Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import all Mathlib.CategoryTheory.Limits.Shapes.Terminal
import all Mathlib.Tactic.Monotonicity.Attr
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Concentrated
import all TauTrack.FontaineLaffaille.WildPeriod
import all TauTrack.GaloisSelmer.FLRankOne
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Extension.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# `G_{ℚ_p}` on the wild period and on `T*(M_j(u))`

An element `σ ∈ Gal(ℚ̄_p/ℚ_p)` preserves the spectral norm (TauCeti's `AlgEquiv.norm_apply`), hence
`O` and `pO`, and acts on `O/p`. It sends `π` to `ζ(σ) π`, where `ζ(σ) = σ(π)/π` is a `(p − 1)`-st
root of unity, congruent mod `p` to `kummerRed σ π ∈ 𝔽_p`. So `σ` is an endomorphism of the
period object, and acts on `T*(M_j(u))` by postcomposition.

* `galInteger σ`, `galWild σ`: `σ` on `O` and on `O/p`.
* `exists_galInteger_eq_mul`: if `σ` fixes `x^{p−1}`, then `σ x = x η`, `η = σ(x)/x ∈ μ_{p−1}`.
* `kummerRed σ x = redRoot (σ(x)/x)`; `kummerRatio_pow_eq_one`; `galWild_mk_pi`:
  `σ(π) = kummerRed σ π · π` in `O/p`.
* **`wildPeriodGal σ hπ`**: `σ` as an endomorphism of `wildPeriod hπ` (FLRankOne's
  `flPeriodHom`).
* **`hom_rankOne_wild_galois`**: `σ` acts on `T*(M_j(u))` by `ζ̄(σ)^j · kummerRed σ α`, for `α` a
  root of `X^{p−1} − c` with `σ c = c`.

Classical: Fontaine–Laffaille (1982); Serre (1972) for the fundamental character.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## `G_{ℚ_p}` on `O` and on `O/p` -/

section galois

variable (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)

/-- `σ ∈ G_{ℚ_p}` on `O`: it preserves the spectral norm (`AlgEquiv.norm_apply`). -/
noncomputable def galInteger : 𝒪[PadicAlgCl p] →+* 𝒪[PadicAlgCl p] :=
  RingHom.integerRestrict (σ : PadicAlgCl p →+* PadicAlgCl p) fun x ↦ (AlgEquiv.norm_apply σ x).le

@[simp]
theorem coe_galInteger_apply (x : 𝒪[PadicAlgCl p]) : (galInteger σ x : PadicAlgCl p) = σ x := by rfl

theorem pIdeal_le_comap_galInteger : pIdeal p ≤ (pIdeal p).comap (galInteger σ) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact Ideal.mem_span_singleton_self _

/-- `σ ∈ G_{ℚ_p}` on the wild period ring `O/p`. -/
noncomputable def galWild : WildPeriod p →+* WildPeriod p :=
  Ideal.quotientMap (pIdeal p) (galInteger σ) (pIdeal_le_comap_galInteger σ)

theorem galWild_mk (x : 𝒪[PadicAlgCl p]) :
    galWild σ (Ideal.Quotient.mk (pIdeal p) x) = Ideal.Quotient.mk (pIdeal p) (galInteger σ x) :=
  Ideal.quotientMap_mk

/-- **The reduced Kummer ratio** `redRoot (σ(x)/x) ∈ 𝔽_p`. For `x = π` it is the reduction of the
Kummer character `σ ↦ σ(π)/π` of `π = (−p)^{1/(p−1)}`. -/
noncomputable def kummerRed (x : PadicAlgCl p) : ZMod p := redRoot (σ x / x)

/-- If `σ` fixes `x^{p−1}` (`x ≠ 0`), then `σ x = x η` with `η = σ(x)/x ∈ O` a `(p − 1)`-st root of
unity. -/
theorem exists_galInteger_eq_mul {x : 𝒪[PadicAlgCl p]} (hx : x ≠ 0)
    (hσx : σ ((x : PadicAlgCl p) ^ (p - 1)) = (x : PadicAlgCl p) ^ (p - 1)) :
    ∃ η : 𝒪[PadicAlgCl p], galInteger σ x = x * η ∧ η ^ (p - 1) = 1 ∧
      (η : PadicAlgCl p) = σ x / x := by
  have hxK : (x : PadicAlgCl p) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  obtain ⟨η, hη⟩ : x ∣ galInteger σ x := by
    rw [Valued.integer.dvd_iff_norm_le, coe_galInteger_apply, AlgEquiv.norm_apply]
  have hηK : σ x = x * η := by
    rw [← coe_galInteger_apply, hη, Subring.coe_mul]
  refine ⟨η, hη, ?_, ?_⟩
  · have h1 : (x : PadicAlgCl p) ^ (p - 1) * (η : PadicAlgCl p) ^ (p - 1) =
        (x : PadicAlgCl p) ^ (p - 1) * 1 := by
      rw [← mul_pow, ← hηK, ← map_pow, hσx, mul_one]
    have h2 := mul_left_cancel₀ (pow_ne_zero _ hxK) h1
    exact Subtype.ext (by simpa using h2)
  · rw [hηK, mul_div_cancel_left₀ _ hxK]

variable {π : 𝒪[PadicAlgCl p]} (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))
include hπ

theorem pi_ne_zero : π ≠ 0 := by
  rintro rfl
  have := norm_pi_pos hπ
  simp at this

theorem galois_pi_pow : σ ((π : PadicAlgCl p) ^ (p - 1)) = (π : PadicAlgCl p) ^ (p - 1) := by
  rw [← SubmonoidClass.coe_pow, hπ]
  simp

/-- **The Kummer ratio** `σ(π)/π` is a `(p − 1)`-st root of unity. -/
theorem kummerRatio_pow_eq_one : (σ π / π : PadicAlgCl p) ^ (p - 1) = 1 := by
  obtain ⟨η, -, hη, hηK⟩ := exists_galInteger_eq_mul σ (pi_ne_zero hπ) (galois_pi_pow σ hπ)
  rw [← hηK, ← SubmonoidClass.coe_pow, hη, OneMemClass.coe_one]

/-- In `O/p`, `σ(π) = ζ̄ π` with `ζ̄ = kummerRed σ π ∈ 𝔽_p`. -/
theorem galWild_mk_pi :
    galWild σ (Ideal.Quotient.mk (pIdeal p) π) =
      algebraMap (ZMod p) (WildPeriod p) (kummerRed σ π) * Ideal.Quotient.mk (pIdeal p) π := by
  obtain ⟨η, hσ, hη, hηK⟩ := exists_galInteger_eq_mul σ (pi_ne_zero hπ) (galois_pi_pow σ hπ)
  rw [galWild_mk, hσ, map_mul, mk_eq_algebraMap_redRoot hη, hηK, mul_comm, kummerRed]

/-- **`σ ∈ G_{ℚ_p}` as an endomorphism of the wild period object** (FLRankOne's `flPeriodHom`). -/
noncomputable def wildPeriodGal : wildPeriod hπ ⟶ wildPeriod hπ :=
  flPeriodHom (hπ := mk_pi_pow_eq_zero hπ) (galWild σ) (kummerRed σ π) (galWild_mk_pi σ hπ)

theorem wildPeriodGal_hom_apply (x : WildPeriod p) : (wildPeriodGal σ hπ).hom x = galWild σ x :=
  rfl

/-- **`G_{ℚ_p}` on `T*(M_j(u))` over `O_{ℚ̄_p}/p`**: `σ` acts on every morphism `M_j(u) ⟶ O/p`
by the scalar `ζ̄(σ)^j · kummerRed σ α`, where `ζ̄(σ) = kummerRed σ π` is the reduction of
the Kummer character of `π = (−p)^{1/(p−1)}`, and `α ∈ O` is a root of `X^{p−1} − c` for a lift
`c` of `(−1)^j u` fixed by `σ` (for instance an integer). -/
theorem hom_rankOne_wild_galois {u : ZMod p} (hu : u ≠ 0) {j : ℕ} (hj : j ≤ p - 2)
    {c α : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) ((-1) ^ j * u))
    (hα : α ^ (p - 1) = c) (hσc : σ c = c)
    (f : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶
      wildPeriod hπ) :
    (f ≫ wildPeriodGal σ hπ).hom 1 =
      (kummerRed σ π ^ j * kummerRed σ α) • f.hom 1 := by
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hu) hc
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow (by have := hp.out.two_le; omega)] at hα
    rw [← hα] at hcn
    simp at hcn
  obtain ⟨ζ, hσπ, hζ, hζK⟩ := exists_galInteger_eq_mul σ (pi_ne_zero hπ) (galois_pi_pow σ hπ)
  obtain ⟨η, hσα, hη, hηK⟩ := exists_galInteger_eq_mul σ hα0 (by
    rw [← SubmonoidClass.coe_pow, hα, hσc])
  obtain ⟨l, hl⟩ := hom_rankOne_wild_eq_smul hπ hu hj hc hα f
  have key : galWild σ (l • Ideal.Quotient.mk (pIdeal p) (π ^ j * α) : WildPeriod p) =
      ((kummerRed σ π ^ j * kummerRed σ α) •
        (l • Ideal.Quotient.mk (pIdeal p) (π ^ j * α)) : WildPeriod p) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ringHom_algebraMap_zmod, galWild_mk, map_mul,
      map_pow, hσπ, hσα]
    simp only [map_mul, map_pow]
    rw [kummerRed, kummerRed, ← hζK, ← hηK, ← mk_eq_algebraMap_redRoot hζ,
      ← mk_eq_algebraMap_redRoot hη]
    ring
  have e1 : (f ≫ wildPeriodGal σ hπ).hom 1 = galWild σ (f.hom 1 : WildPeriod p) := rfl
  rw [e1, hl]
  exact key

end galois

end TauTrack.FontaineLaffaille
