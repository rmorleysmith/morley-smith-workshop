module

public import TauTrack.FontaineLaffaille.RankTwoBridge
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import all Mathlib.Basic.Logic.Basic
import all Mathlib.NumberTheory.Padics.Complex
import all Mathlib.Tactic.ITauto
import all Mathlib.Tactic.Inclusion.Core.ToSet
import all Mathlib.Tactic.Monotonicity.Attr
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Concentrated
import all TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import all TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import all TauCeti.NumberTheory.Padics.MultiplicativeCompletion.LayerTateModule.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.FontaineLaffaille.PeriodCris
import all TauTrack.FontaineLaffaille.RankTwo
import all TauTrack.FontaineLaffaille.WildGalois
import all TauTrack.S73.RibetWalk
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.Bicategory.PureCoherence
import Mathlib.Tactic.CategoryTheory.MonoidalComp
import Mathlib.Tactic.Hessenberg.Reduce
import Mathlib.Tactic.Matrix.MulExpand
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Polyrith
import Mathlib.Tactic.Simproc.VecPerm

/-!
# Witnesses for the comparison input of the bridge

`resSplit_of_flComparison` and `not_resSplit_of_flComparison` take a comparison: a monoid hom
`σ : H → M₂(O)` whose reduction is `T*(E)` through an additive bijection `Φ`, equivariant along
`κ : H → G_{ℚ_p}`. Here those hypotheses are satisfied by a genuine instance, so both theorems
have content. The ring is `O = 𝔽_p[[X]]`: a discrete valuation ring with uniformizer `X` and
residue field `𝔽_p`, into which the constants `𝔽_p → O` are a ring map, so a mod-`p`
representation lifts to a monoid hom into `M₂(O)` with no choices.

* `residueEquivPowerSeries`, `nat_card_residueField_powerSeries`: `𝔽_p ≅ 𝔽_p[[X]]/(X)` through
  the constants.
* **`exists_matrix_rep`**: an action of a monoid on an elementary abelian group `A` of order `p²`
  with a stable nonzero vector `x₀` is a monoid hom `σ : H → M₂(𝔽_p[[X]])` with lower-left
  entries in `(X)`, through an additive bijection `Φ : 𝔽_p² ≃ A` with `Φ e₀ = x₀`.
* `crisPeriodGal_one`, `comp_crisPeriodGal_mul`: `G_{ℚ_p}` acts on `T*(E)` on the left.
* **`exists_flComparison_extModule`**: for `1 ≤ j ≤ p − 2`, `u₀, u ≠ 0` and every `c`, `T*(M)`
  of the extension `M = M(j, u₀, u, c)` gives such a `σ` on `H = G_{ℚ_p}` with `κ = id`, the line
  `k e₀` going to `T*(M_j(u))`.
* **`exists_not_resSplit_extModule`**: for `c ≠ 0` all hypotheses of
  `not_resSplit_of_flComparison` hold for this `σ`, and so `¬ ResSplit σ`.
* `extFst`: for `c = 0`, the projection `M ⟶ M_0(u₀)`; it satisfies `FLSplit`'s hypotheses
  (onto from `Fil^0`, kernel in `Fil^1`).
* **`exists_resSplit_extModule`**: for `c = 0` all hypotheses of `resSplit_of_flComparison` hold
  (with `E = M`, `q = extFst`), and so `ResSplit σ`.

Classical: Fontaine–Laffaille (1982); the representations are `ω^j ⊗ unr(u)` by `unr(u₀)`.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule IsLocalRing Matrix
open scoped Valued

namespace TauTrack.FontaineLaffaille

open GaloisSelmer TauTrack.S73.RibetWalk

universe u

/-! ## The residue field of `k[[X]]` -/

/-- Constants reduce onto the residue field of `k[[X]]`. -/
theorem residue_C_surjective (k : Type*) [Field k] :
    Function.Surjective ((residue (PowerSeries k)).comp (PowerSeries.C (R := k))) := by
  intro s
  obtain ⟨x, rfl⟩ := residue_surjective s
  refine ⟨PowerSeries.constantCoeff x, ?_⟩
  show residue _ (PowerSeries.C (PowerSeries.constantCoeff x)) = residue _ x
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    PowerSeries.isUnit_iff_constantCoeff]
  simp

variable {p : ℕ} [hp : Fact p.Prime]

/-- `𝔽_p ≅ 𝔽_p[[X]]/(X)` through the constants. -/
noncomputable def residueEquivPowerSeries : ZMod p ≃+* ResidueField (PowerSeries (ZMod p)) :=
  RingEquiv.ofBijective ((residue (PowerSeries (ZMod p))).comp PowerSeries.C)
    ⟨RingHom.injective _, residue_C_surjective (ZMod p)⟩

theorem residueEquivPowerSeries_apply (a : ZMod p) :
    residueEquivPowerSeries a = residue (PowerSeries (ZMod p)) (PowerSeries.C a) := rfl

theorem nat_card_residueField_powerSeries :
    Nat.card (ResidueField (PowerSeries (ZMod p))) = p := by
  rw [← Nat.card_congr (residueEquivPowerSeries (p := p)).toEquiv, Nat.card_zmod]

/-! ## Matrices for an action with a stable line -/

/-- **An action with a stable line, as matrices over `𝔽_p[[X]]`.** Let a monoid `G` act additively
on an `𝔽_p`-vector space `A` with `#A = p²`, fixing the line through `x₀ ≠ 0`. Choose `x₁` off
that line; `(a, b) ↦ a x₀ + b x₁` is a bijection `𝔽_p² ≃ A`, the action becomes matrices over
`𝔽_p` with lower-left entry `0`, and the constants `𝔽_p → 𝔽_p[[X]]` lift them. -/
theorem exists_matrix_rep {G A : Type*} [Monoid G] [AddCommGroup A] [instA : Module (ZMod p) A]
    (hA : Nat.card A = p ^ 2) (act : G → A →+ A) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) {x₀ : A} (hx₀ : x₀ ≠ 0)
    (hst : ∀ g, ∃ n : ℤ, act g x₀ = n • x₀) :
    ∃ (σ : G →* Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)))
      (Φ : (Fin 2 → ResidueField (PowerSeries (ZMod p))) ≃ A),
      (∀ g, PowerSeries.X ∣ σ g 1 0) ∧ (∀ v w, Φ (v + w) = Φ v + Φ w) ∧
      (∀ g v, Φ ((σ g).map (residue (PowerSeries (ZMod p))) *ᵥ v) = act g (Φ v)) ∧
      Φ (Pi.single 0 1) = x₀ := by
  classical
  have hp2 := hp.out.two_le
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; positivity)
  -- a second vector off the line
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : A, ∀ a : ZMod p, a • x₀ ≠ x₁ := by
    by_contra hcon
    push Not at hcon
    have hs : Function.Surjective (fun a : ZMod p ↦ a • x₀) := fun y ↦ hcon y
    have hle := Nat.card_le_card_of_surjective _ hs
    rw [hA, Nat.card_zmod] at hle
    nlinarith
  let L : (Fin 2 → ZMod p) →ₗ[ZMod p] A :=
    { toFun := fun v ↦ v 0 • x₀ + v 1 • x₁
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun a v ↦ by simp [mul_smul, smul_add] }
  have hL : ∀ v : Fin 2 → ZMod p, L v = v 0 • x₀ + v 1 • x₁ := fun v ↦ rfl
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hL] at hv
    have h1 : v 1 = 0 := by
      by_contra h1
      have e : v 1 • x₁ = -(v 0 • x₀) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact hv
      apply hx₁ (-((v 1)⁻¹ * v 0))
      rw [← inv_smul_smul₀ h1 x₁, e, smul_neg, neg_smul, mul_smul]
    have h0 : v 0 = 0 := by
      rw [h1, zero_smul, add_zero] at hv
      exact (smul_eq_zero.1 hv).resolve_right hx₀
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hbij : Function.Bijective L := hinj.bijective_of_nat_card_le (by
    rw [hA, Nat.card_fun, Nat.card_zmod]
    simp)
  let Le := LinearEquiv.ofBijective L hbij
  have hLe : ∀ v, Le v = L v := fun v ↦ rfl
  let ρ : G → (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) := fun g ↦
    Le.symm.toLinearMap ∘ₗ (act g).toZModLinearMap p ∘ₗ Le.toLinearMap
  have hρ : ∀ g v, ρ g v = Le.symm (act g (Le v)) := fun g v ↦ rfl
  let τ : G →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun := fun g ↦ LinearMap.toMatrix' (ρ g)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        congr 1
        refine LinearMap.ext fun v ↦ ?_
        rw [hρ, hone, LinearEquiv.symm_apply_apply]
        rfl
      map_mul' := fun g h ↦ by
        rw [← LinearMap.toMatrix'_comp]
        congr 1
        refine LinearMap.ext fun v ↦ ?_
        show Le.symm (act (g * h) (Le v)) = Le.symm (act g (Le (Le.symm (act h (Le v)))))
        rw [hmul, LinearEquiv.apply_symm_apply] }
  have hτ : ∀ g v, τ g *ᵥ v = Le.symm (act g (Le v)) := fun g v ↦
    LinearMap.toMatrix'_mulVec (ρ g) v
  let e := residueEquivPowerSeries (p := p)
  let σ : G →* Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)) :=
    (PowerSeries.C (R := ZMod p)).mapMatrix.toMonoidHom.comp τ
  have hσ : ∀ g, (σ g).map (residue (PowerSeries (ZMod p))) = (τ g).map e := fun g ↦ by
    ext i k
    rfl
  let Φ : (Fin 2 → ResidueField (PowerSeries (ZMod p))) ≃ A :=
    (Equiv.piCongrRight fun _ ↦ e.symm.toEquiv).trans Le.toEquiv
  have hΦ : ∀ v, Φ v = Le (fun i ↦ e.symm (v i)) := fun v ↦ rfl
  have hLe0 : Le (Pi.single 0 1) = x₀ := by
    rw [hLe, hL]
    simp
  refine ⟨σ, Φ, fun g ↦ ?_, fun v w ↦ ?_, fun g v ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hst g
    have h10 : τ g 1 0 = 0 := by
      have e1 : τ g 1 0 = ρ g (Pi.single 0 1) 1 := LinearMap.toMatrix'_apply (ρ g) 1 0
      have e2 : ρ g (Pi.single 0 1) = (n : ZMod p) • Pi.single 0 1 := by
        rw [hρ, hLe0, hn, ← Int.cast_smul_eq_zsmul (ZMod p), ← hLe0, ← LinearEquiv.map_smul,
          LinearEquiv.symm_apply_apply]
      rw [e1, e2]
      simp
    have e3 : σ g 1 0 = PowerSeries.C (τ g 1 0) := rfl
    rw [e3, h10, map_zero]
    exact dvd_zero _
  · rw [hΦ, hΦ, hΦ, ← map_add]
    congr 1
    funext i
    simp
  · rw [hΦ, hΦ, hσ]
    have e4 : (fun i ↦ e.symm (((τ g).map e *ᵥ v) i)) = τ g *ᵥ (fun i ↦ e.symm (v i)) := by
      funext i
      have h := RingHom.map_mulVec (e.symm : ResidueField (PowerSeries (ZMod p)) →+* ZMod p)
        ((τ g).map e) v i
      have hmm : ((τ g).map e).map (e.symm : ResidueField (PowerSeries (ZMod p)) →+* ZMod p) =
          τ g := by
        ext k l
        simp
      rw [hmm] at h
      exact h
    rw [e4, hτ, LinearEquiv.apply_symm_apply]
  · rw [hΦ, ← hLe0]
    congr 1
    funext i
    fin_cases i <;> simp

/-! ## `G_{ℚ_p}` acting on `T*(E)` -/

section period

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

theorem crisPeriodGal_one : crisPeriodGal 1 hϖ = 𝟙 (crisPeriod hϖ) := by
  refine hom_ext (LinearMap.ext fun x ↦ ?_)
  show galWild 1 x = x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [galWild_mk]
  rfl

/-- `G_{ℚ_p}` acts on `T*(E) = Hom(E, crisPeriod)` on the left. -/
theorem comp_crisPeriodGal_mul {E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)}
    (f : E ⟶ crisPeriod hϖ) (g h : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    f ≫ crisPeriodGal (g * h) hϖ = (f ≫ crisPeriodGal h hϖ) ≫ crisPeriodGal g hϖ :=
  hom_ext (LinearMap.ext fun m ↦ galWild_mul g h (f.hom m))

theorem nsmul_p_hom_cris {E : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)}
    (f : E ⟶ crisPeriod hϖ) : p • f = 0 := by
  refine hom_ext ?_
  rw [hom_nsmul, hom_zero, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

/-! ## The witnesses -/

/-- **The comparison for `T*(M)`, realized.** For `1 ≤ j ≤ p − 2`, `u₀, u ≠ 0` and every `c`
there are `σ : G_{ℚ_p} → M₂(𝔽_p[[X]])` with lower-left entries in `(X)` and an additive
equivariant bijection `Φ : 𝔽_p² ≃ T*(M)`; `Φ e₀` lies in `T*(M_j(u))` (it kills `M_0(u₀)`). -/
theorem exists_flComparison_extModule {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (c : ZMod p) :
    ∃ (σ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →*
        Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)))
      (Φ : (Fin 2 → ResidueField (PowerSeries (ZMod p))) ≃
        (extModule j hj1 u₀ u c ⟶ crisPeriod hϖ)),
      (∀ h, PowerSeries.X ∣ σ h 1 0) ∧ (∀ v w, Φ (v + w) = Φ v + Φ w) ∧
      (∀ h v, Φ ((σ h).map (residue (PowerSeries (ZMod p))) *ᵥ v) =
        Φ v ≫ crisPeriodGal h hϖ) ∧
      extIncl j hj1 u₀ u c ≫ Φ (Pi.single 0 1) = 0 := by
  have hcard1 := nat_card_hom_rankOne_cris hϖ hu hj
  obtain ⟨g₀, hg₀⟩ : ∃ g : concentrated (0 : ZMod p)
      (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶ crisPeriod hϖ, g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Subsingleton (concentrated (0 : ZMod p)
        (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶ crisPeriod hϖ) :=
      ⟨fun a b ↦ (hcon a).trans (hcon b).symm⟩
    rw [Nat.card_of_subsingleton (0 : concentrated (0 : ZMod p)
        (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) (j : ℤ) ⟶ crisPeriod hϖ)] at hcard1
    exact hp.out.one_lt.ne hcard1
  have hx₀ : extProj j hj1 u₀ u c ≫ g₀ ≠ 0 := fun h ↦
    hg₀ (extProj_comp_injective hj1 (h.trans (Limits.comp_zero).symm))
  have hst : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ n : ℤ,
      Preadditive.rightComp _ (crisPeriodGal g hϖ) (extProj j hj1 u₀ u c ≫ g₀) =
        n • (extProj j hj1 u₀ u c ≫ g₀) := fun g ↦ by
    have htop := zmultiples_eq_top_of_prime_card hcard1 hg₀
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
      (htop ▸ AddSubgroup.mem_top (g₀ ≫ crisPeriodGal g hϖ))
    refine ⟨n, ?_⟩
    show (extProj j hj1 u₀ u c ≫ g₀) ≫ crisPeriodGal g hϖ = _
    rw [Category.assoc, ← hn, Preadditive.comp_zsmul]
  obtain ⟨σ, Φ, h1, h2, h3, h4⟩ := exists_matrix_rep (p := p)
    (instA := AddCommGroup.zmodModule (nsmul_p_hom_cris hϖ))
    (nat_card_hom_ext_cris hϖ hj1 hj hu₀ hu c)
    (fun g ↦ Preadditive.rightComp _ (crisPeriodGal g hϖ))
    (fun f ↦ by
      show f ≫ crisPeriodGal 1 hϖ = f
      rw [crisPeriodGal_one, Category.comp_id])
    (fun g h f ↦ comp_crisPeriodGal_mul hϖ f g h) hx₀ hst
  refine ⟨σ, Φ, h1, h2, h3, ?_⟩
  rw [h4, ← Category.assoc, extIncl_comp_extProj, Limits.zero_comp]

/-- **`not_resSplit_of_flComparison` has content.** For `c ≠ 0`, `1 ≤ j ≤ p − 2`, `u₀, u ≠ 0`,
the `σ` of `exists_flComparison_extModule` satisfies every hypothesis of
`not_resSplit_of_flComparison` (`O = 𝔽_p[[X]]`, `ϖ_O = X`, `H = G_{ℚ_p}`, `κ = id`), and its
reduction does not split. -/
theorem exists_not_resSplit_extModule {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u c : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (hc : c ≠ 0) :
    ∃ (σ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →*
        Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)))
      (Φ : (Fin 2 → ResidueField (PowerSeries (ZMod p))) ≃
        (extModule j hj1 u₀ u c ⟶ crisPeriod hϖ)),
      (∀ h, PowerSeries.X ∣ σ h 1 0) ∧ (∀ v w, Φ (v + w) = Φ v + Φ w) ∧
      (∀ h v, Φ ((σ h).map (residue (PowerSeries (ZMod p))) *ᵥ v) =
        Φ v ≫ crisPeriodGal (MonoidHom.id _ h) hϖ) ∧
      ¬ ResSplit σ := by
  obtain ⟨σ, Φ, h1, h2, h3, -⟩ := exists_flComparison_extModule hϖ hj1 hj hu₀ hu c
  exact ⟨σ, Φ, h1, h2, h3, not_resSplit_of_flComparison hϖ PowerSeries.irreducible_X σ h1
    nat_card_residueField_powerSeries (MonoidHom.id _) (fun τ _ ↦ ⟨τ, rfl⟩) hj1 hj hu₀ hu hc
    Φ h2 h3⟩

end period

/-! ## The split side: `FLSplit`'s hypotheses for `c = 0` -/

section fst

variable {W : Type u} [CommRing W]

theorem extFst_hom_phi_aux {j : ℕ} (hj : 1 ≤ j) {u₀ u : W} {i : ℤ} (x : W × W)
    (hx' : x.1 ∈ (concentrated (0 : W) (u₀ • LinearMap.id : W →ₗ[W] W) ((0 : ℕ) : ℤ)).fil i) :
    (extPhi j u₀ u 0 i x).1 =
      (concentrated (0 : W) (u₀ • LinearMap.id : W →ₗ[W] W) ((0 : ℕ) : ℤ)).phi i ⟨x.1, hx'⟩ := by
  rcases lt_trichotomy i 0 with hlt | rfl | hgt
  · rw [concentrated_phi_of_le _ ((0 : ℕ) : ℤ) (by simpa using hlt.le),
      extPhi_of_ne hlt.ne (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, (((0 : ℕ) : ℤ) - i).toNat = n + 1 :=
      ⟨(((0 : ℕ) : ℤ) - i).toNat - 1, by omega⟩
    rw [hn, zero_pow (Nat.succ_ne_zero n), zero_smul]
    rfl
  · rw [extPhi_zero_apply, concentrated_phi_of_le _ ((0 : ℕ) : ℤ) (by simp)]
    simp
  · rw [concentrated_phi_of_lt _ ((0 : ℕ) : ℤ) (by simpa using hgt)]
    by_cases hij : i = j
    · subst hij
      rw [extPhi_self_apply hj, zero_mul]
    · rw [extPhi_of_ne hgt.ne' hij]
      rfl

/-- For `c = 0`, the projection `M ⟶ M_0(u₀)`, `(x, z) ↦ x`. -/
noncomputable def extFst {j : ℕ} (hj : 1 ≤ j) (u₀ u : W) :
    extModule j hj u₀ u 0 ⟶
      concentrated (0 : W) (u₀ • LinearMap.id : W →ₗ[W] W) ((0 : ℕ) : ℤ) where
  hom := LinearMap.fst W W W
  map_fil i x hx := by
    show x.1 ∈ (concentrated (0 : W) (u₀ • LinearMap.id : W →ₗ[W] W) ((0 : ℕ) : ℤ)).fil i
    rw [mem_concentrated_fil_iff]
    by_cases hi : i ≤ 0
    · exact Or.inl (by simpa using hi)
    · right
      by_cases hij : i ≤ j
      · exact (mem_extFil_iff_of_pos (by omega) hij).1 hx
      · rw [(mem_extFil_iff_of_lt (by omega)).1 hx]
        rfl
  hom_phi i x hx := extFst_hom_phi_aux hj (x : W × W) _

theorem extFst_surj {j : ℕ} (hj : 1 ≤ j) (u₀ u : W) (v : W) :
    ∃ x ∈ (extModule j hj u₀ u 0).fil ((0 : ℕ) : ℤ), (extFst hj u₀ u).hom x = v :=
  ⟨((v, 0) : W × W), mem_extFil_of_nonpos (by simp) _, rfl⟩

theorem extFst_ker {j : ℕ} (hj : 1 ≤ j) (u₀ u : W) (x : extModule j hj u₀ u 0)
    (hx : (extFst hj u₀ u).hom x = 0) : x ∈ (extModule j hj u₀ u 0).fil (((0 : ℕ) : ℤ) + 1) := by
  have h : (x : W × W) ∈ extFil (W := W) j (((0 : ℕ) : ℤ) + 1) :=
    (mem_extFil_iff_of_pos (by simp) (by simpa using hj)).2 hx
  exact h

end fst

section split

variable {ϖ : 𝒪[PadicAlgCl p]} (hϖ : ϖ ^ p = (p : 𝒪[PadicAlgCl p]))
include hϖ

/-- **`resSplit_of_flComparison` has content.** For `c = 0`, `1 ≤ j ≤ p − 2`, `u₀, u ≠ 0`, the
split extension `E = M` with `q = extFst` onto `M_0(u₀)` satisfies `FLSplit`'s hypotheses, the `σ`
of `exists_flComparison_extModule` satisfies the rest (`O = 𝔽_p[[X]]`, `κ = id`), and its
reduction splits. -/
theorem exists_resSplit_extModule {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 2) {u₀ u : ZMod p}
    (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) :
    ∃ (σ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →*
        Matrix (Fin 2) (Fin 2) (PowerSeries (ZMod p)))
      (Φ : (Fin 2 → ResidueField (PowerSeries (ZMod p))) ≃
        (extModule j hj1 u₀ u 0 ⟶ crisPeriod hϖ)),
      (∀ h, PowerSeries.X ∣ σ h 1 0) ∧ (∀ v w, Φ (v + w) = Φ v + Φ w) ∧
      (∀ h v, Φ ((σ h).map (residue (PowerSeries (ZMod p))) *ᵥ v) =
        Φ v ≫ crisPeriodGal (MonoidHom.id _ h) hϖ) ∧
      (∀ v : ZMod p, ∃ x ∈ (extModule j hj1 u₀ u 0).fil ((0 : ℕ) : ℤ),
        (extFst hj1 u₀ u).hom x = v) ∧
      (∀ x, (extFst hj1 u₀ u).hom x = 0 → x ∈ (extModule j hj1 u₀ u 0).fil (((0 : ℕ) : ℤ) + 1)) ∧
      ResSplit σ := by
  obtain ⟨σ, Φ, h1, h2, h3, -⟩ := exists_flComparison_extModule hϖ hj1 hj hu₀ hu 0
  have hp2 := hp.out.two_le
  exact ⟨σ, Φ, h1, h2, h3, extFst_surj hj1 u₀ u, extFst_ker hj1 u₀ u,
    resSplit_of_flComparison hϖ PowerSeries.irreducible_X σ h1
      nat_card_residueField_powerSeries (MonoidHom.id _) hu₀ (j := 0) (by omega)
      (extFst hj1 u₀ u) (extFst_surj hj1 u₀ u) (extFst_ker hj1 u₀ u) Φ h2 h3⟩

end split

end TauTrack.FontaineLaffaille
