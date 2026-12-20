module

public import TauTrack.FontaineLaffaille.SupersingularCurve
public import TauTrack.FontaineLaffaille.PeriodFrob
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Algebra.Group.Subgroup.Defs
import all Mathlib.Algebra.Polynomial.Eval.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.NumberTheory.Padics.Complex
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic
import all TauCeti.Algebra.Category.FilteredFrobeniusModule.Concentrated
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.AdicPoint
import all TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Hom
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import all TauCeti.NumberTheory.Padics.MultiplicativeCompletion.LayerTateModule.Basic
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.RingTheory.FormalGroup.Height.Basic
import all TauCeti.RingTheory.FormalGroup.NSMul.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauCeti.Topology.PathComponent
import all TauTrack.FontaineLaffaille.OmegaTwo
import all TauTrack.FontaineLaffaille.SupersingularFormal
import all TauTrack.FontaineLaffaille.TateModel
import all TauTrack.FontaineLaffaille.WildGalois
import all TauTrack.FontaineLaffaille.WildPeriod
import all TauTrack.GaloisSelmer.FLRankOne
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.CategoryTheory.Category.Pairwise
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Bicones
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.MonoidalComp
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Majorized
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Monomial.Predicates
import Mathlib.Tactic.Echelon.Core
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Data.ZMod.OrderOf

/-!
# Good ordinary reduction: the connected part `Ê[p] ↪ T*(M_1(−ā⁻¹))`

For `E/ℤ` with good ordinary reduction at `p ≠ 2` (formal group of height one), `[p](T) =
pT + ⋯ + aT^p + ⋯` with `p ∤ a`. The connected part `Ê[p]` of `E[p](K̄)` (`K̄ = PadicAlgCl p`),
the `p`-torsion points reducing to `O`, is studied through the formal parameter `t = −x/y`.

* `exists_pSeries_eq_ord`: the height-one shape `[p] = pT + pT²A + aT^p + T^{p+1}B` (TauCeti's
  `isOrdinary_iff_height_formalGroup_eq_one`).
* **`norm_tParam_of_torsion_ord`** (and `_algCl`): a `p`-torsion point with `‖x‖ > 1` has
  `‖t‖^{p−1} = ‖p‖` and `a t^{p−1} ≡ −p` up to `‖p‖ ‖t‖`: the slope-`1/(p−1)` segment of the
  Newton polygon of `[p]`.
* **`exists_beta_near`**: Hensel's lemma at the ordinary radius. With `π^{p−1} = −p` and
  `c^{p−1} = 1`, `c ≡ a⁻¹`, the parameter lies within `‖π‖` of `π β`, `β^{p−1} = c`, unique by
  `ordClass_eq`; `ordClass π c t = [π β]` in `O/p`.
* `ordClass_inertia`, `ordClass_gal`: `σ ∈ I_{ℚ_p}` multiplies the class by `ω(σ)`; every
  `σ ∈ G_{ℚ_p}` moves the nearest root to the nearest root.
* `one_lt_norm_xCoord_formalPointHom`, `exists_formalPointHom_eq_of_conn`, **`conn_add_algCl`**:
  connected `p`-torsion is formal (TauCeti's `formalPoint_eq_some`, `x · t² u(t) = 1`), so
  **`ordConn`**, the points with `pP = 0` and `P = O` or `‖x(P)‖ > 1`, is a subgroup, and
  `t(P + Q) ≡ t(P) + t(Q)` up to `‖π‖²` on it.
* **`exists_ord_comparison`**: an injective `G_{ℚ_p}`-equivariant homomorphism
  `Ê[p] → T*(M_1(−ā⁻¹)) = Hom(M_1(−ā⁻¹), O/p)`, `P ↦ (1 ↦ [π β_P])`; hence `#Ê[p] ≤ p`.
  Additivity is the formal group law against the `𝔽_p`-line of solutions
  (`exists_root_of_mem_rankOne_wild`); injectivity is `‖π β‖ = ‖π‖ > ‖p‖`.
* **`ordConn_inertia`**: `σ(P) = [ω(σ)] P` for `σ ∈ I_{ℚ_p}`, `P ∈ Ê[p]`.
* **`ordConn_arithFrob`**: `σ(P) = [ζ̄(σ) ā⁻¹] P` for an arithmetic Frobenius lift `σ`.

So `Ê[p]`, when nonzero, is the line `ω ⊗ unr(ā⁻¹)`.

Classical: Serre (1972), §1.11 (ordinary reduction: inertia acts on the connected part of
`E[p]` by `ω`); Fontaine–Laffaille (1982); Lubin–Tate (1966) for the Newton polygon of `[p]`.
-/

@[expose] public section

open WeierstrassCurve PowerSeries CategoryTheory TauCeti TauCeti.FilteredFrobeniusModule
open scoped Valued

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## `[p]` at height one -/

section series

variable (W : WeierstrassCurve ℤ)

theorem order_pSeries_zmod_ord (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) :
    (PowerSeries.map (Int.castRingHom (ZMod p)) (pSeries W p)).order = (p : ℕ) := by
  have := isElliptic_baseChange_zmod W hΔ
  have h1 := (isOrdinary_iff_height_formalGroup_eq_one (W.baseChange (ZMod p))).1 hord
  rw [show ((1 : ℕ∞)) = ((1 : ℕ) : ℕ∞) from rfl, FormalGroup.height_eq_natCast_iff,
    pow_one] at h1
  rw [pSeries, map_nsmulSeries_formalGroup]
  exact h1

/-- **Below `p` the coefficients of `[p]` are divisible by `p`** (height one). -/
theorem dvd_coeff_pSeries_ord (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) {n : ℕ} (hn : n < p) :
    (p : ℤ) ∣ coeff n (pSeries W p) := by
  have h := coeff_of_lt_order n (by rw [order_pSeries_zmod_ord W hΔ hord]; exact_mod_cast hn)
  rw [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

/-- **The coefficient of `T^p` in `[p]` is prime to `p`** (height exactly one). -/
theorem not_dvd_coeff_pSeries_ord (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) :
    ¬ (p : ℤ) ∣ coeff p (pSeries W p) := by
  have h := (order_eq_nat.1 (order_pSeries_zmod_ord W hΔ hord)).1
  rw [coeff_map, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

/-- **The shape of `[p]` at height one**: `[p](T) = pT + pT²A(T) + a T^p + T^{p+1} B(T)`
(`p ≠ 2`). -/
theorem exists_pSeries_eq_ord (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) :
    ∃ A B : PowerSeries ℤ, pSeries W p = C (p : ℤ) * X + C (p : ℤ) * X ^ 2 * A +
      C (coeff p (pSeries W p)) * X ^ p + X ^ (p + 1) * B := by
  have hq : 3 ≤ p := by have := hp.out.two_le; omega
  refine ⟨PowerSeries.mk fun n ↦
      if n + 2 < p then coeff (n + 2) (pSeries W p) / p else 0,
    PowerSeries.mk fun n ↦ coeff (n + p + 1) (pSeries W p), ?_⟩
  ext n
  simp only [map_add, coeff_C_mul, coeff_X, mul_assoc, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · interval_cases n
    · simp [coeff_zero_pSeries, show (0 : ℕ) ≠ p by omega]
    · simp [show (1 : ℕ) ≠ p by omega, hp.out.ne_zero]
  rcases Nat.lt_or_ge n p with hn | hn
  · have hd := dvd_coeff_pSeries_ord W hΔ hord hn
    simp only [show n ≠ 1 by omega, h2, show n ≠ p by omega,
      show ¬ (p + 1 ≤ n) by omega, show n - 2 + 2 = n by omega, hn, ↓reduceIte, mul_zero,
      add_zero, zero_add]
    exact (Int.mul_ediv_cancel' hd).symm
  rcases eq_or_lt_of_le hn with rfl | hn'
  · simp only [show p ≠ 1 by omega, h2, show ¬ (p - 2 + 2 < p) by omega,
      show ¬ (p + 1 ≤ p) by omega, ↓reduceIte]
    simp
  · simp only [show n ≠ 1 by omega, h2, show ¬ (n - 2 + 2 < p) by omega,
      show n ≠ p by omega, show p + 1 ≤ n by omega,
      show n - (p + 1) + p + 1 = n by omega, ↓reduceIte]
    simp

end series

/-! ## The connected part over `ℂ_p` -/

section formal

open scoped Classical

variable (W : WeierstrassCurve ℤ) {ϖ : 𝓞_ℂ_[p]}

theorem exists_coe_nsmul_eq_ord (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) [Fact (IsAdic (Ideal.span {ϖ}))]
    (P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ})) :
    ∃ α₁ α₂ : 𝓞_ℂ_[p], ((p • P : FormalGroupPoint _ _) : 𝓞_ℂ_[p]) =
      (p : 𝓞_ℂ_[p]) * P + (p : 𝓞_ℂ_[p]) * (P : 𝓞_ℂ_[p]) ^ 2 * α₁ +
        ((coeff p (pSeries W p) : ℤ) : 𝓞_ℂ_[p]) * (P : 𝓞_ℂ_[p]) ^ p +
        (P : 𝓞_ℂ_[p]) ^ (p + 1) * α₂ := by
  obtain ⟨A, B, hAB⟩ := exists_pSeries_eq_ord W hp2 hΔ hord
  generalize coeff p (pSeries W p) = a at hAB ⊢
  have hev := P.hasEval
  refine ⟨PowerSeries.aeval hev (PowerSeries.map (algebraMap ℤ 𝓞_ℂ_[p]) A),
    PowerSeries.aeval hev (PowerSeries.map (algebraMap ℤ 𝓞_ℂ_[p]) B), ?_⟩
  have e : PowerSeries.eval₂ (RingHom.id 𝓞_ℂ_[p]) (P : 𝓞_ℂ_[p]) = PowerSeries.aeval hev := by
    rw [PowerSeries.coe_aeval, Algebra.algebraMap_self]
  rw [FormalGroupPoint.coe_nsmul, e,
    show (formalGroup (W.baseChange 𝓞_ℂ_[p])).nsmulSeries p =
      PowerSeries.map (algebraMap ℤ 𝓞_ℂ_[p]) (pSeries W p) from
      (map_nsmulSeries_formalGroup W _ p).symm, hAB]
  simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.aeval_X, map_natCast,
    eq_intCast, map_intCast]

/-- **The connected `p`-torsion at height one sits on `‖t‖^{p−1} = ‖p‖`**: a nonzero
`p`-torsion point `(x, y)` of `E(ℂ_p)` reducing to `O` (`‖x‖ > 1`) has `t = −x/y` with
`‖t‖^{p−1} = ‖p‖` and `a t^{p−1} ≡ −p` up to `‖p‖ ‖t‖` (`a` the coefficient of `T^p`). -/
theorem norm_tParam_of_torsion_ord (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) {x y : ℂ_[p]}
    (hns : (cpCurve W p).toAffine.Nonsingular x y) (htor : p • Affine.Point.some x y hns = 0)
    (hx1 : 1 < ‖x‖) :
    -x / y ≠ 0 ∧ ‖-x / y‖ ^ (p - 1) = ‖(p : ℂ_[p])‖ ∧
      ‖((coeff p (pSeries W p) : ℤ) : ℂ_[p]) * (-x / y) ^ (p - 1) + p‖ ≤
        ‖(p : ℂ_[p])‖ * ‖-x / y‖ := by
  have := isElliptic_cpCurve (p := p) W (fun h ↦ hΔ (h ▸ dvd_zero _))
  obtain ⟨hxy, -⟩ := norm_y_of_one_lt W hns.1 hx1
  have hx0 : x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hx1)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans (hx1.trans hxy))
  have ht0 : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.2 hx0) hy0
  have ht1 : ‖-x / y‖ < 1 := by
    rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.2 hy0)]
    exact hxy
  let t₀ : 𝓞_ℂ_[p] := ⟨-x / y, PadicComplexInt.mem_iff_norm_le_one.2 ht1.le⟩
  have h0 : t₀ ≠ 0 := fun h ↦ ht0 (congrArg Subtype.val h)
  have : Fact (IsAdic (Ideal.span {t₀})) := ⟨isAdic_span_singleton_cp h0 ht1⟩
  have haux : ∀ P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {t₀}), P ≠ -P →
      ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {t₀}),
        U ≠ P ∧ U ≠ -P ∧ U ≠ -U := fun P _ ↦ formal_aux W hp2 h0 ht1 P
  obtain ⟨T, hT⟩ := exists_formalPointHom_eq W h0 haux hns hx1 le_rfl
  have hTt : ((T : 𝓞_ℂ_[p]) : ℂ_[p]) = -x / y := by
    rw [← tParam_formalPointHom W haux T, hT, tParam_some]
  have hpT : p • T = 0 := by
    apply (W.baseChange 𝓞_ℂ_[p]).formalPointHom_injective (S := ℂ_[p]) _ haux
    rw [map_nsmul, hT, htor, map_zero]
  obtain ⟨α₁, α₂, hα⟩ := exists_coe_nsmul_eq_ord W hp2 hΔ hord T
  rw [hpT, FormalGroupPoint.coe_zero] at hα
  have hα' := congrArg (Subtype.val : 𝓞_ℂ_[p] → ℂ_[p]) hα
  push_cast at hα'
  have hq1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hq2 : p - 1 + 2 = p + 1 := by omega
  have hn := newton_root (m := p - 1) (π := (p : ℂ_[p]))
    (a := ((coeff p (pSeries W p) : ℤ) : ℂ_[p])) (t := -x / y) (α₁ := (α₁ : ℂ_[p]))
    (α₂ := (α₂ : ℂ_[p])) (norm_intCast_cp_eq_one (not_dvd_coeff_pSeries_ord W hΔ hord)) ht0 ht1
    (norm_coe_cpInt_le_one _) (norm_coe_cpInt_le_one _)
    (by rw [hq1, hq2, ← hTt]; exact hα'.symm)
  exact ⟨ht0, hn⟩

/-- `norm_tParam_of_torsion_ord` on `E(K̄)`, through the isometry `K̄ → ℂ_p`. -/
theorem norm_tParam_of_torsion_ord_algCl (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : p • P = 0) (hP0 : P ≠ 0) (hx : 1 < ‖P.xCoord‖) :
    tParam P ≠ 0 ∧ ‖tParam P‖ ^ (p - 1) = ‖(p : PadicAlgCl p)‖ ∧
      ‖((coeff p (pSeries W p) : ℤ) : PadicAlgCl p) * tParam P ^ (p - 1) + p‖ ≤
        ‖(p : PadicAlgCl p)‖ * ‖tParam P‖ := by
  have key : ∀ (C : WeierstrassCurve ℂ_[p]), cpCurve W p = C → ∀ Q : C.toAffine.Point,
      p • Q = 0 → Q ≠ 0 → 1 < ‖Q.xCoord‖ → tParam Q ≠ 0 ∧
        ‖tParam Q‖ ^ (p - 1) = ‖(p : ℂ_[p])‖ ∧
        ‖((coeff p (pSeries W p) : ℤ) : ℂ_[p]) * tParam Q ^ (p - 1) + p‖ ≤
          ‖(p : ℂ_[p])‖ * ‖tParam Q‖ := by
    intro C hC Q hQ hQ0 hQx
    subst hC
    cases Q with
    | zero => exact absurd rfl hQ0
    | some x y h => exact norm_tParam_of_torsion_ord W hp2 hΔ hord h hQ hQx
  have hP'0 : Affine.Point.map (algClToCp (p := p)) P ≠ 0 := fun h ↦
    hP0 (Affine.Point.map_injective algClToCp (h.trans (map_zero _).symm))
  have hP'p : p • Affine.Point.map (algClToCp (p := p)) P = 0 := by
    rw [← map_nsmul, hP, map_zero]
  have hP'x : 1 < ‖(Affine.Point.map (algClToCp (p := p)) P).xCoord‖ := by
    rw [Affine.Point.xCoord_map, norm_algClToCp]
    exact hx
  obtain ⟨h1, h2, h3⟩ := key _ (cpCurve_eq W) _ hP'p hP'0 hP'x
  rw [tParam_map_algClToCp] at h1 h2 h3
  have hn (z : PadicAlgCl p) : ‖z‖ = ‖algClToCp z‖ := (norm_algClToCp z).symm
  refine ⟨fun h ↦ h1 (by rw [h, map_zero]), ?_, ?_⟩
  · rw [hn (tParam P), hn (p : PadicAlgCl p), map_natCast]
    exact h2
  · rw [hn (_ + _), hn (p : PadicAlgCl p), hn (tParam P), map_natCast]
    simpa only [map_add, map_mul, map_pow, map_intCast, map_natCast] using h3

end formal

/-! ## Inertia on the connected part: the character `ω` -/

section inertia

variable {π : 𝒪[PadicAlgCl p]} (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))

include hπ in
/-- **Hensel's lemma at the ordinary radius**: if `‖t‖^{p−1} = ‖p‖`, `a t^{p−1} ≡ −p` up to
`‖p‖ ‖t‖` and `c ≡ a⁻¹` is a unit, then `t` lies within `‖π‖` of `π β` with `β^{p−1} = c`
(`π^{p−1} = −p`): `y = t/π` has `‖y^{p−1} − c‖ < 1`. -/
theorem exists_beta_near {c : 𝒪[PadicAlgCl p]} (hcn : ‖(c : PadicAlgCl p)‖ = 1) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hca : ‖(c : PadicAlgCl p) * a - 1‖ < 1) {t : PadicAlgCl p}
    (ht : ‖t‖ ^ (p - 1) = ‖(p : PadicAlgCl p)‖)
    (hat : ‖(a : PadicAlgCl p) * t ^ (p - 1) + p‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖t‖) :
    ∃ β : 𝒪[PadicAlgCl p], β ^ (p - 1) = c ∧
      ‖t - (π : PadicAlgCl p) * β‖ < ‖(π : PadicAlgCl p)‖ := by
  have hn0 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hπK : (π : PadicAlgCl p) ^ (p - 1) = -(p : PadicAlgCl p) := by
    simpa using congrArg Subtype.val hπ
  have hP0 := norm_natCast_p_pos (p := p)
  have hP1 := norm_natCast_p_lt_one (p := p)
  have haN : ‖(a : PadicAlgCl p)‖ = 1 := norm_intCast_algCl_eq_one ha
  have hπpos := norm_pi_pos hπ
  have hπ0 : (π : PadicAlgCl p) ≠ 0 := norm_pos_iff.1 hπpos
  have htπ : ‖t‖ = ‖(π : PadicAlgCl p)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn0).1 (ht.trans (norm_pi_pow hπ).symm)
  have hπ1 := norm_pi_lt_one hπ
  have hy : ‖t / π‖ ≤ 1 := by rw [norm_div, htπ, div_self hπpos.ne']
  let y : 𝒪[PadicAlgCl p] := ⟨t / π, Valued.integer.mem_iff.2 hy⟩
  have hkey : ‖t ^ (p - 1) + c * p‖ < ‖(p : PadicAlgCl p)‖ := by
    have e : (a : PadicAlgCl p) * (t ^ (p - 1) + c * p) =
        ((a : PadicAlgCl p) * t ^ (p - 1) + p) + p * (c * a - 1) := by ring
    have h1 : ‖(a : PadicAlgCl p) * (t ^ (p - 1) + c * p)‖ = ‖t ^ (p - 1) + c * p‖ := by
      rw [norm_mul, haN, one_mul]
    rw [← h1, e]
    refine norm_add_lt_of_lt ?_ ?_
    · calc _ ≤ ‖(p : PadicAlgCl p)‖ * ‖t‖ := hat
        _ < ‖(p : PadicAlgCl p)‖ * 1 := by gcongr; exact htπ ▸ hπ1
        _ = _ := mul_one _
    · rw [norm_mul]
      calc _ < ‖(p : PadicAlgCl p)‖ * 1 := by gcongr
        _ = _ := mul_one _
  have hy1 : ‖(y : PadicAlgCl p) ^ (p - 1) - c‖ < 1 := by
    have hp0 : (p : PadicAlgCl p) ≠ 0 := norm_pos_iff.1 hP0
    have e : (y : PadicAlgCl p) ^ (p - 1) - c = (t ^ (p - 1) + c * p) / (-(p : PadicAlgCl p)) := by
      show (t / π) ^ (p - 1) - c = _
      rw [div_pow, hπK]
      field_simp
      ring
    rw [e, norm_div, norm_neg, div_lt_one hP0]
    exact hkey
  obtain ⟨β, hβ, hdist⟩ := exists_pow_eq_near_of_not_dvd not_dvd_sub_one hcn hy1
  refine ⟨β, hβ, ?_⟩
  have e : t - (π : PadicAlgCl p) * β = π * ((y : PadicAlgCl p) - β) := by
    show t - (π : PadicAlgCl p) * β = π * (t / π - β)
    field_simp
  rw [e, norm_mul, hdist]
  exact mul_lt_of_lt_one_right hπpos hy1

open scoped Classical in
/-- **The class of the nearest root of `X^p + cpX`** in `O/p` at the ordinary radius: `[π β]`
with `β^{p−1} = c` and `‖t − π β‖ < ‖π‖`, `0` if there is none. -/
noncomputable def ordClass (π c : 𝒪[PadicAlgCl p]) (t : PadicAlgCl p) : WildPeriod p :=
  if h : ∃ β : 𝒪[PadicAlgCl p], β ^ (p - 1) = c ∧
      ‖t - (π : PadicAlgCl p) * β‖ < ‖(π : PadicAlgCl p)‖ then
    Ideal.Quotient.mk (pIdeal p) (π * h.choose) else 0

theorem ordClass_eq {π c β : 𝒪[PadicAlgCl p]} (hcn : ‖(c : PadicAlgCl p)‖ = 1)
    {t : PadicAlgCl p} (hβ : β ^ (p - 1) = c)
    (h : ‖t - (π : PadicAlgCl p) * β‖ < ‖(π : PadicAlgCl p)‖) :
    ordClass π c t = Ideal.Quotient.mk (pIdeal p) (π * β) := by
  unfold ordClass
  split_ifs with hex
  swap
  · exact absurd ⟨β, hβ, h⟩ hex
  obtain ⟨hβ', h'⟩ := hex.choose_spec
  have hπpos : 0 < ‖(π : PadicAlgCl p)‖ := (norm_nonneg _).trans_lt h
  have hn0 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hβn : ‖(β : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_pow_eq hn0 (by rw [← SubmonoidClass.coe_pow, hβ, hcn])
  have hc : hex.choose = β := by
    have hb : ‖(π : PadicAlgCl p) * ((hex.choose : PadicAlgCl p) - β)‖ <
        ‖(π : PadicAlgCl p)‖ := by
      have e : (π : PadicAlgCl p) * ((hex.choose : PadicAlgCl p) - β) =
          (t - π * β) - (t - π * hex.choose) := by ring
      rw [e]
      exact norm_sub_lt_of_lt h h'
    rw [norm_mul] at hb
    have hlt := (mul_lt_iff_lt_one_right hπpos).1 hb
    have := norm_pow_sub_pow_eq_of_not_dvd not_dvd_sub_one hβn hlt
    rw [← SubmonoidClass.coe_pow, ← SubmonoidClass.coe_pow, hβ', hβ, sub_self, norm_zero] at this
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 this.symm))
  rw [hc]

include hπ in
/-- **Inertia acts on the connected classes by `ω`**: for `σ ∈ I_{ℚ_p}`, if `t` is within `‖π‖`
of `π β` (`β^{p−1} = c`, `c^{p−1} = 1`), then the class of `σ t` is `ω(σ)` times the class of
`t`: `σ` fixes `β` (order prime to `p`) and `σ(π) ≡ ω(σ) π` (`galWild_mk_pi`,
`kummerRed_eq_omega`). -/
theorem ordClass_inertia (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {c β : 𝒪[PadicAlgCl p]} (hc1 : c ^ (p - 1) = 1)
    (hcn : ‖(c : PadicAlgCl p)‖ = 1) {t : PadicAlgCl p} (hβ : β ^ (p - 1) = c)
    (h : ‖t - (π : PadicAlgCl p) * β‖ < ‖(π : PadicAlgCl p)‖) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    ordClass π c (σ t) = algebraMap (ZMod p) (WildPeriod p)
      ((modularCyclotomicCharacter (PadicAlgCl p)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
          (ZMod p)ˣ) : ZMod p) * ordClass π c t := by
  intro _ _
  obtain ⟨η, hση, hη, -⟩ := exists_galInteger_eq_mul σ (pi_ne_zero hπ) (galois_pi_pow σ hπ)
  have hσβ : σ (β : PadicAlgCl p) = β := by
    refine inertia_apply_eq_self hσ not_dvd_sub_one_sq ?_
    rw [pow_two, pow_mul, ← SubmonoidClass.coe_pow, hβ, ← SubmonoidClass.coe_pow, hc1,
      OneMemClass.coe_one]
  have hηβ : (η * β) ^ (p - 1) = c := by rw [mul_pow, hη, one_mul, hβ]
  have hd : ‖σ t - (π : PadicAlgCl p) * ((η * β : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ <
      ‖(π : PadicAlgCl p)‖ := by
    have e : σ t - (π : PadicAlgCl p) * ((η * β : 𝒪[PadicAlgCl p]) : PadicAlgCl p) =
        σ (t - π * β) := by
      rw [map_sub, map_mul, hσβ, ← coe_galInteger_apply, hση, Subring.coe_mul,
        Subring.coe_mul]
      ring
    rw [e, AlgEquiv.norm_apply]
    exact h
  rw [ordClass_eq hcn hηβ hd, ordClass_eq hcn hβ h, ← kummerRed_eq_omega σ hπ]
  calc Ideal.Quotient.mk (pIdeal p) (π * (η * β))
      = galWild σ (Ideal.Quotient.mk (pIdeal p) π) * Ideal.Quotient.mk (pIdeal p) β := by
        rw [galWild_mk, hση]
        simp only [map_mul, mul_assoc]
    _ = _ := by rw [galWild_mk_pi σ hπ, mul_assoc, ← map_mul (Ideal.Quotient.mk (pIdeal p)) π β]

end inertia

/-! ## `Ê[p]` is a subgroup: the formal group law on the connected part -/

section conn

open scoped Classical

variable (W : WeierstrassCurve ℤ) {ϖ : 𝓞_ℂ_[p]}

theorem norm_le_of_mem_span {t : 𝓞_ℂ_[p]} (ht : t ∈ Ideal.span {ϖ}) :
    ‖(t : ℂ_[p])‖ ≤ ‖(ϖ : ℂ_[p])‖ := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 ht
  push_cast
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_coe_cpInt_le_one r)

/-- **A nonzero formal point reduces to `O`**: TauCeti's `x · t² u(t) = 1`, `u(t)` a unit,
gives `‖x‖ = ‖t‖⁻² > 1`. -/
theorem one_lt_norm_xCoord_formalPointHom [(cpCurve W p).IsElliptic] (h1 : ‖(ϖ : ℂ_[p])‖ < 1)
    [Fact (IsAdic (Ideal.span {ϖ}))]
    (haux : ∀ P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), P ≠ -P →
      ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    {T : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ})} (hT : T ≠ 0) :
    1 < ‖((W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux T).xCoord‖ := by
  have hT0 : (T : 𝓞_ℂ_[p]) ≠ 0 := fun h ↦ hT (FormalGroupPoint.ext (by simpa using h))
  have hI : IsAdic (Ideal.span {ϖ}) := Fact.out
  have hm := (W.baseChange 𝓞_ℂ_[p]).xCoord_formalPoint_mul_eq_one (K := ℂ_[p]) hI T.property hT0
  have hu := isUnit_cpInt_iff.1 ((W.baseChange 𝓞_ℂ_[p]).isUnit_formalUEval
    (hI.isTopologicallyNilpotent_of_mem T.property))
  have ht := norm_le_of_mem_span T.property
  have htpos : 0 < ‖((T : 𝓞_ℂ_[p]) : ℂ_[p])‖ := norm_pos_iff.2 fun h ↦ hT0 (Subtype.ext h)
  have e (z : 𝓞_ℂ_[p]) : algebraMap 𝓞_ℂ_[p] ℂ_[p] z = z := rfl
  rw [formalPointHom_apply]
  have hn := congrArg norm hm
  rw [map_mul, map_pow, e, e, norm_mul, norm_mul, norm_pow, norm_one, hu, mul_one] at hn
  by_contra h
  push Not at h
  have h2 : ‖((T : 𝓞_ℂ_[p]) : ℂ_[p])‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg _) (ht.trans_lt h1) two_ne_zero
  have := mul_le_mul_of_nonneg_right h (pow_pos htpos 2).le
  linarith

theorem one_lt_norm_xCoord_of_some {F : Type*} [NormedField F] {C : WeierstrassCurve F}
    {x y : F} {h : C.toAffine.Nonsingular x y}
    (hc : Affine.Point.some x y h = 0 ∨ 1 < ‖(Affine.Point.some x y h).xCoord‖) : 1 < ‖x‖ := by
  rcases hc with hc | hc
  · cases hc
  · simpa using hc

/-- **Connected `p`-torsion is formal** (good ordinary reduction): a `p`-torsion point with
`‖x‖ > 1` is the formal point with parameter `t ∈ (ϖ)` once `‖p‖ ≤ ‖ϖ‖^{p−1}`. -/
theorem exists_formalPointHom_eq_of_conn [(cpCurve W p).IsElliptic] (hp2 : p ≠ 2)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hord : (W.baseChange (ZMod p)).IsOrdinary p) (h0 : ϖ ≠ 0)
    [Fact (IsAdic (Ideal.span {ϖ}))]
    (haux : ∀ P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), P ≠ -P →
      ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    (hϖ : ‖(p : ℂ_[p])‖ ≤ ‖(ϖ : ℂ_[p])‖ ^ (p - 1)) (R : (cpCurve W p).toAffine.Point)
    (hR : p • R = 0) (hc : R = 0 ∨ 1 < ‖R.xCoord‖) :
    ∃ T, (W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux T = R := by
  cases R with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    have hx := one_lt_norm_xCoord_of_some hc
    obtain ⟨-, hn, -⟩ := norm_tParam_of_torsion_ord W hp2 hΔ hord h hR hx
    refine exists_formalPointHom_eq W h0 haux h hx ?_
    have hq : p - 1 ≠ 0 := by have := hp.out.two_le; omega
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq).1 (hn ▸ hϖ)

/-- **`Ê[p]` is a subgroup, and the group law on it is addition to second order**: for
connected `p`-torsion `P, Q` of `E(ℂ_p)`, `P + Q` and `−P` are connected and
`‖t(P + Q) − t(P) − t(Q)‖ ≤ ‖ϖ‖²` whenever `‖p‖ ≤ ‖ϖ‖^{p−1}`. -/
theorem conn_add_of_torsion (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) (h0 : ϖ ≠ 0) (h1 : ‖(ϖ : ℂ_[p])‖ < 1)
    (hϖ : ‖(p : ℂ_[p])‖ ≤ ‖(ϖ : ℂ_[p])‖ ^ (p - 1))
    {P Q : (W.baseChange ℂ_[p]).toAffine.Point} (hP : p • P = 0) (hQ : p • Q = 0)
    (hPc : P = 0 ∨ 1 < ‖P.xCoord‖) (hQc : Q = 0 ∨ 1 < ‖Q.xCoord‖) :
    (P + Q = 0 ∨ 1 < ‖(P + Q).xCoord‖) ∧ (-P = 0 ∨ 1 < ‖(-P).xCoord‖) ∧
      ‖tParam (P + Q) - tParam P - tParam Q‖ ≤ ‖(ϖ : ℂ_[p])‖ ^ 2 := by
  have key : ∀ (C : WeierstrassCurve ℂ_[p]), cpCurve W p = C → ∀ P Q : C.toAffine.Point,
      p • P = 0 → p • Q = 0 → (P = 0 ∨ 1 < ‖P.xCoord‖) → (Q = 0 ∨ 1 < ‖Q.xCoord‖) →
      (P + Q = 0 ∨ 1 < ‖(P + Q).xCoord‖) ∧ (-P = 0 ∨ 1 < ‖(-P).xCoord‖) ∧
        ‖tParam (P + Q) - tParam P - tParam Q‖ ≤ ‖(ϖ : ℂ_[p])‖ ^ 2 := by
    intro C hC P Q hP hQ hPc hQc
    subst hC
    have := isElliptic_cpCurve (p := p) W (fun h ↦ hΔ (h ▸ dvd_zero _))
    have : Fact (IsAdic (Ideal.span {ϖ})) := ⟨isAdic_span_singleton_cp h0 h1⟩
    have haux : ∀ P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), P ≠ -P →
        ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}),
          U ≠ P ∧ U ≠ -P ∧ U ≠ -U := fun P _ ↦ formal_aux W hp2 h0 h1 P
    have hconn (T : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ})) :
        (W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux T = 0 ∨
          1 < ‖((W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux T).xCoord‖ := by
      by_cases hT : T = 0
      · exact Or.inl (by rw [hT, map_zero])
      · exact Or.inr (one_lt_norm_xCoord_formalPointHom W h1 haux hT)
    obtain ⟨T₁, rfl⟩ := exists_formalPointHom_eq_of_conn W hp2 hΔ hord h0 haux hϖ P hP hPc
    obtain ⟨T₂, rfl⟩ := exists_formalPointHom_eq_of_conn W hp2 hΔ hord h0 haux hϖ Q hQ hQc
    refine ⟨?_, ?_, ?_⟩
    · rw [← map_add]
      exact hconn _
    · rw [← map_neg]
      exact hconn _
    · rw [← map_add]
      exact norm_tParam_add_sub_le W haux T₁ T₂
  exact key _ (cpCurve_eq W) P Q hP hQ hPc hQc

theorem conn_map_iff {P : (W⁄(PadicAlgCl p)).toAffine.Point} :
    (Affine.Point.map (algClToCp (p := p)) P = 0 ∨
        1 < ‖(Affine.Point.map (algClToCp (p := p)) P).xCoord‖) ↔
      (P = 0 ∨ 1 < ‖P.xCoord‖) := by
  rw [Affine.Point.xCoord_map, norm_algClToCp]
  constructor
  · rintro (h | h)
    · exact Or.inl (Affine.Point.map_injective algClToCp (h.trans (map_zero _).symm))
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h, map_zero])
    · exact Or.inr h

/-- `conn_add_of_torsion` on `E(K̄)`, with `‖ϖ‖ = ‖π‖`, `π^{p−1} = −p`. -/
theorem conn_add_algCl (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) {π : 𝒪[PadicAlgCl p]}
    (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p])) {P Q : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : p • P = 0) (hQ : p • Q = 0) (hPc : P = 0 ∨ 1 < ‖P.xCoord‖)
    (hQc : Q = 0 ∨ 1 < ‖Q.xCoord‖) :
    (P + Q = 0 ∨ 1 < ‖(P + Q).xCoord‖) ∧ (-P = 0 ∨ 1 < ‖(-P).xCoord‖) ∧
      ‖tParam (P + Q) - tParam P - tParam Q‖ ≤ ‖(π : PadicAlgCl p)‖ ^ 2 := by
  have hm : ‖algClToCp (π : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_algClToCp]
    exact (norm_pi_lt_one hπ).le
  let ϖ' : 𝓞_ℂ_[p] := ⟨algClToCp (π : PadicAlgCl p), PadicComplexInt.mem_iff_norm_le_one.2 hm⟩
  have e : ‖(ϖ' : ℂ_[p])‖ = ‖(π : PadicAlgCl p)‖ := norm_algClToCp _
  have h0' : ϖ' ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞_ℂ_[p] ↦ ‖(z : ℂ_[p])‖) h
    simp only [e, ZeroMemClass.coe_zero, norm_zero] at h'
    exact (norm_pi_pos hπ).ne' h'
  have hpn : ‖(p : ℂ_[p])‖ = ‖(p : PadicAlgCl p)‖ := by
    rw [← map_natCast (algClToCp (p := p)) p, norm_algClToCp]
  obtain ⟨h1, h2, h3⟩ := conn_add_of_torsion W hp2 hΔ hord h0'
    (by rw [e]; exact norm_pi_lt_one hπ) (le_of_eq (by rw [e, hpn, norm_pi_pow hπ]))
    (P := Affine.Point.map algClToCp P) (Q := Affine.Point.map algClToCp Q)
    (by rw [← map_nsmul, hP, map_zero]) (by rw [← map_nsmul, hQ, map_zero])
    ((conn_map_iff W).2 hPc) ((conn_map_iff W).2 hQc)
  refine ⟨(conn_map_iff W).1 (by rwa [map_add]), (conn_map_iff W).1 (by rwa [map_neg]), ?_⟩
  rw [← map_add, tParam_map_algClToCp, tParam_map_algClToCp, tParam_map_algClToCp, ← map_sub,
    ← map_sub, norm_algClToCp, e] at h3
  exact h3

/-- **The connected part `Ê[p]`** of `E[p](K̄)`: the `p`-torsion points reducing to `O`
(`P = O` or `‖x(P)‖ > 1`), a subgroup by the formal group law (`conn_add_algCl`). -/
noncomputable def ordConn (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) :
    AddSubgroup (W⁄(PadicAlgCl p)).toAffine.Point where
  carrier := {P | p • P = 0 ∧ (P = 0 ∨ 1 < ‖P.xCoord‖)}
  zero_mem' := ⟨nsmul_zero p, Or.inl rfl⟩
  add_mem' := by
    rintro P Q ⟨hP, hPc⟩ ⟨hQ, hQc⟩
    obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
    exact ⟨by rw [nsmul_add, hP, hQ, add_zero],
      (conn_add_algCl W hp2 hΔ hord hπ hP hQ hPc hQc).1⟩
  neg_mem' := by
    rintro P ⟨hP, hPc⟩
    obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
    exact ⟨by rw [neg_nsmul, hP, neg_zero], (conn_add_algCl W hp2 hΔ hord hπ hP hP hPc hPc).2.1⟩

theorem mem_ordConn {hp2 : p ≠ 2} {hΔ : ¬ (p : ℤ) ∣ W.Δ}
    {hord : (W.baseChange (ZMod p)).IsOrdinary p} {P : (W⁄(PadicAlgCl p)).toAffine.Point} :
    P ∈ ordConn W hp2 hΔ hord ↔ p • P = 0 ∧ (P = 0 ∨ 1 < ‖P.xCoord‖) :=
  Iff.rfl

end conn

/-! ## The comparison `Ê[p] ↪ T*(M_1(−ā⁻¹))` -/

section comparison

open scoped Classical
open GaloisSelmer

variable {π : 𝒪[PadicAlgCl p]} (hπ : π ^ (p - 1) = -(p : 𝒪[PadicAlgCl p]))

theorem ordClass_of_norm_lt {c : 𝒪[PadicAlgCl p]} (hcn : ‖(c : PadicAlgCl p)‖ = 1)
    {t : PadicAlgCl p} (h : ‖t‖ < ‖(π : PadicAlgCl p)‖) : ordClass π c t = 0 := by
  unfold ordClass
  split_ifs with hex
  swap
  · rfl
  exfalso
  obtain ⟨β, hβ, h'⟩ := hex
  have hβn : ‖(β : PadicAlgCl p)‖ = 1 :=
    norm_eq_one_of_pow_eq (n := p - 1) (by have := hp.out.two_le; omega)
      (by rw [← SubmonoidClass.coe_pow, hβ, hcn])
  have e : (π : PadicAlgCl p) * β = t - (t - π * β) := by ring
  have hb : ‖(π : PadicAlgCl p) * β‖ < ‖(π : PadicAlgCl p)‖ := by
    rw [e]
    exact norm_sub_lt_of_lt h h'
  rw [norm_mul, hβn, mul_one] at hb
  exact lt_irrefl _ hb

include hπ in
/-- **Every `σ ∈ G_{ℚ_p}` moves the nearest root**: `[π β] ↦ [σ(π β)] = [π · η σ(β)]`, where
`σ(π) = π η`, `η^{p−1} = 1`, and `σ` fixes the Teichmüller lift `c`. -/
theorem ordClass_gal (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {c : 𝒪[PadicAlgCl p]}
    (hc1 : c ^ (p - 1) = 1) {u : ZMod p}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) u)
    (hcn : ‖(c : PadicAlgCl p)‖ = 1) {t : PadicAlgCl p}
    (ht : t = 0 ∨ ∃ β : 𝒪[PadicAlgCl p], β ^ (p - 1) = c ∧
      ‖t - (π : PadicAlgCl p) * β‖ < ‖(π : PadicAlgCl p)‖) :
    ordClass π c (σ t) = galWild σ (ordClass π c t) := by
  have hπpos := norm_pi_pos hπ
  rcases ht with rfl | ⟨β, hβ, h⟩
  · rw [map_zero, ordClass_of_norm_lt hcn (by rwa [norm_zero]), map_zero]
  · obtain ⟨η, hση, hη, -⟩ := exists_galInteger_eq_mul σ (pi_ne_zero hπ) (galois_pi_pow σ hπ)
    have hσc := galInteger_eq_self_of_pow σ hc1 hc
    have hη' : (η * galInteger σ β) ^ (p - 1) = c := by
      rw [mul_pow, hη, one_mul, ← map_pow, hβ, hσc]
    have hd : ‖σ t - (π : PadicAlgCl p) * ((η * galInteger σ β : 𝒪[PadicAlgCl p]) :
        PadicAlgCl p)‖ < ‖(π : PadicAlgCl p)‖ := by
      have e : σ t - (π : PadicAlgCl p) * ((η * galInteger σ β : 𝒪[PadicAlgCl p]) :
          PadicAlgCl p) = σ (t - π * β) := by
        rw [map_sub, map_mul, ← coe_galInteger_apply, hση, Subring.coe_mul, Subring.coe_mul,
          coe_galInteger_apply]
        ring
      rw [e, AlgEquiv.norm_apply]
      exact h
    rw [ordClass_eq hcn hβ h, galWild_mk, ordClass_eq hcn hη' hd]
    congr 1
    rw [map_mul, hση, mul_assoc]

variable (W : WeierstrassCurve ℤ)

/-- The unit `ā⁻¹ ∈ 𝔽_p^×`, `a` the coefficient of `T^p` in `[p]` (height one). -/
noncomputable def ordUnit (W : WeierstrassCurve ℤ) (p : ℕ) : ZMod p :=
  ((coeff p (pSeries W p) : ℤ) : ZMod p)⁻¹

theorem coeff_zmod_ne_zero_ord (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) :
    ((coeff p (pSeries W p) : ℤ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_coeff_pSeries_ord W hΔ hord

theorem ordUnit_ne_zero (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hord : (W.baseChange (ZMod p)).IsOrdinary p) :
    ordUnit W p ≠ 0 :=
  inv_ne_zero (coeff_zmod_ne_zero_ord W hΔ hord)

theorem norm_mul_coeff_sub_one_lt_ord (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) {c : 𝒪[PadicAlgCl p]}
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) (ordUnit W p)) :
    ‖(c : PadicAlgCl p) * ((coeff p (pSeries W p) : ℤ) : PadicAlgCl p) - 1‖ < 1 := by
  have h : Ideal.Quotient.mk (pIdeal p)
      (c * ((coeff p (pSeries W p) : ℤ) : 𝒪[PadicAlgCl p])) =
      Ideal.Quotient.mk (pIdeal p) 1 := by
    rw [map_mul, hc, map_intCast, ← map_intCast (algebraMap (ZMod p) (WildPeriod p)), ← map_mul,
      ordUnit, inv_mul_cancel₀ (coeff_zmod_ne_zero_ord W hΔ hord), map_one, map_one]
  rw [mk_eq_mk_iff] at h
  push_cast at h
  exact h.trans_lt norm_natCast_p_lt_one

include hπ in
/-- **Every connected `p`-torsion point is `O` or near a root `π β`**, `β^{p−1} = c ≡ ā⁻¹`. -/
theorem torsion_param_ord (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) {c : 𝒪[PadicAlgCl p]}
    (hcn : ‖(c : PadicAlgCl p)‖ = 1)
    (hc : Ideal.Quotient.mk (pIdeal p) c = algebraMap (ZMod p) (WildPeriod p) (ordUnit W p))
    {P : (W⁄(PadicAlgCl p)).toAffine.Point} (hP : P ∈ ordConn W hp2 hΔ hord) :
    (P = 0 ∧ tParam P = 0) ∨ (P ≠ 0 ∧ ∃ β : 𝒪[PadicAlgCl p], β ^ (p - 1) = c ∧
      ‖tParam P - (π : PadicAlgCl p) * β‖ < ‖(π : PadicAlgCl p)‖) := by
  obtain ⟨hP, hPc⟩ := (mem_ordConn W).1 hP
  rcases hPc with hP0 | hx
  · exact Or.inl ⟨hP0, by rw [hP0, tParam_zero]⟩
  · have hP0 : P ≠ 0 := by
      rintro rfl
      norm_num at hx
    obtain ⟨-, h2, h3⟩ := norm_tParam_of_torsion_ord_algCl W hp2 hΔ hord hP hP0 hx
    exact Or.inr ⟨hP0, exists_beta_near hπ hcn (not_dvd_coeff_pSeries_ord W hΔ hord)
      (norm_mul_coeff_sub_one_lt_ord W hΔ hord hc) h2 h3⟩

/-- The rank-one Fontaine–Laffaille module of the connected part: `M_1(−ā⁻¹)`, weight one. -/
noncomputable abbrev ordModule (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :=
  concentrated (0 : ZMod p) ((-ordUnit W p) • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
    ((1 : ℕ) : ℤ)

theorem hom_one_add {u : ZMod p} {j : ℤ} {A : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p))
    (0 : ZMod p)} (f g : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)
      j ⟶ A) : (f + g).hom 1 = f.hom 1 + g.hom 1 :=
  by rfl

theorem hom_one_nsmul {u : ZMod p} {j : ℤ} {A : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p))
    (0 : ZMod p)} (k : ℕ) (f : concentrated (0 : ZMod p)
      (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) j ⟶ A) : (k • f).hom 1 = k • f.hom 1 := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul]; rfl
  | succ k ih => rw [succ_nsmul, succ_nsmul, hom_one_add, ih]

theorem hom_one_injective {u : ZMod p} {j : ℤ}
    {A : FilteredFrobeniusModule.{0} (RingHom.id (ZMod p)) (0 : ZMod p)}
    {f g : concentrated (0 : ZMod p) (u • LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) j ⟶ A}
    (h : f.hom 1 = g.hom 1) : f = g :=
  (homRankOneEquiv A u j).injective (Subtype.ext h)

/-- **The connected part of an ordinary curve embeds in `T*(M_1(−ā⁻¹))`**, Galois-equivariantly:
`P ↦ (1 ↦ [π β])`, `π β` the nearest root of `X^p + p c X` to the parameter of `P`
(`ordClass`). Additivity is the formal group law to second order (`conn_add_algCl`) against
the `𝔽_p`-line of solutions (`exists_root_of_mem_rankOne_wild`); injectivity is
`‖π β‖ = ‖π‖ > ‖p‖`. So `#Ê[p] ≤ p`. -/
theorem exists_ord_comparison (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) :
    ∃ Ψ : ordConn W hp2 hΔ hord →+ (ordModule W p ⟶ wildPeriod hπ),
      Function.Injective Ψ ∧ Nat.card (ordConn W hp2 hΔ hord) ≤ p ∧
      ∀ (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (P : ordConn W hp2 hΔ hord),
        ∃ hσP : Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)
            (P : (W⁄(PadicAlgCl p)).toAffine.Point) ∈ ordConn W hp2 hΔ hord,
          Ψ ⟨_, hσP⟩ = Ψ P ≫ wildPeriodGal σ hπ := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hu := ordUnit_ne_zero W hΔ hord
  have hu' : -ordUnit W p ≠ 0 := neg_ne_zero.2 hu
  have hj : (1 : ℕ) ≤ p - 2 := by omega
  obtain ⟨c, hc1, hc⟩ := exists_pow_eq_one_mk_eq hu
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap hu hc
  have hc' : Ideal.Quotient.mk (pIdeal p) c =
      algebraMap (ZMod p) (WildPeriod p) ((-1) ^ (1 : ℕ) * -ordUnit W p) := by
    rw [pow_one, neg_one_mul, neg_neg]
    exact hc
  have hπpos := norm_pi_pos hπ
  have hπ1 := norm_pi_lt_one hπ
  have hpπ : ‖(p : PadicAlgCl p)‖ < ‖(π : PadicAlgCl p)‖ := by
    rw [← norm_pi_pow hπ]
    exact pow_lt_self_of_lt_one₀ hπpos hπ1 (by omega)
  set E := ordConn W hp2 hΔ hord with hE
  have hlift (P : E) : ∃ β' : 𝒪[PadicAlgCl p],
      Ideal.Quotient.mk (pIdeal p) β' =
        ordClass π c (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) ∧
      ‖tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point) - β'‖ < ‖(π : PadicAlgCl p)‖ ∧
      (β' = 0 ∨ ∃ β : 𝒪[PadicAlgCl p], β ^ (p - 1) = c ∧ β' = π * β) := by
    rcases torsion_param_ord hπ W hp2 hΔ hord hcn hc P.2 with ⟨-, h0⟩ | ⟨-, β, hβ, h⟩
    · refine ⟨0, ?_, ?_, Or.inl rfl⟩
      · rw [h0, ordClass_of_norm_lt hcn (by rwa [norm_zero]), map_zero]
      · rwa [h0, ZeroMemClass.coe_zero, sub_zero, norm_zero]
    · exact ⟨π * β, (ordClass_eq hcn hβ h).symm, by rw [Subring.coe_mul]; exact h,
        Or.inr ⟨β, hβ, rfl⟩⟩
  have hsol (P : E) : ∃ f : ordModule W p ⟶ wildPeriod hπ,
      f.hom 1 = ordClass π c (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) := by
    obtain ⟨β', hβ', -, h0 | ⟨β, hβ, rfl⟩⟩ := hlift P
    · exact ⟨0, by rw [← hβ', h0, map_zero]; rfl⟩
    · have hβp : β ^ p = c * β := by
        rw [← hβ, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      obtain ⟨hx, hφ⟩ := mem_rankOne_wild_of_root hπ hc' hβp
      refine ⟨(homRankOneEquiv _ (-ordUnit W p) ((1 : ℕ) : ℤ)).symm ⟨_, hx, hφ⟩, ?_⟩
      rw [← hβ']
      exact (congrArg Subtype.val ((homRankOneEquiv _ _ _).apply_symm_apply _)).trans
        (congrArg (Ideal.Quotient.mk (pIdeal p)) (by rw [pow_one] : π ^ 1 * β = π * β))
  choose Ψ hΨ using hsol
  have hadd (P Q : E) :
      ordClass π c (tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point)) =
        ordClass π c (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) +
          ordClass π c (tParam (Q : (W⁄(PadicAlgCl p)).toAffine.Point)) := by
    obtain ⟨β₁, hβ₁, hd₁, -⟩ := hlift P
    obtain ⟨β₂, hβ₂, hd₂, -⟩ := hlift Q
    have hs : ordClass π c (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) +
        ordClass π c (tParam (Q : (W⁄(PadicAlgCl p)).toAffine.Point)) =
          (Ψ P + Ψ Q).hom 1 := by
      rw [hom_one_add, hΨ, hΨ]
      rfl
    have hsβ : (Ψ P + Ψ Q).hom 1 = Ideal.Quotient.mk (pIdeal p) (β₁ + β₂) := by
      rw [← hs, map_add, hβ₁, hβ₂]
    obtain ⟨hx, hφ⟩ := (homRankOneEquiv _ (-ordUnit W p) ((1 : ℕ) : ℤ) (Ψ P + Ψ Q)).2
    obtain ⟨β₃, hβ₃, hx3⟩ := exists_root_of_mem_rankOne_wild hπ hu' hj hc' hx hφ
    rw [pow_one] at hx3
    have hx3' : (Ψ P + Ψ Q).hom 1 = Ideal.Quotient.mk (pIdeal p) (π * β₃) := hx3
    obtain ⟨hP, hPc⟩ := (mem_ordConn W).1 P.2
    obtain ⟨hQ, hQc⟩ := (mem_ordConn W).1 Q.2
    have herr := (conn_add_algCl W hp2 hΔ hord hπ hP hQ hPc hQc).2.2
    have hπ2 : ‖(π : PadicAlgCl p)‖ ^ 2 < ‖(π : PadicAlgCl p)‖ :=
      pow_lt_self_of_lt_one₀ hπpos hπ1 (by norm_num)
    have h3 : ‖tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) -
        ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ < ‖(π : PadicAlgCl p)‖ := by
      have e : tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) -
          ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p) =
          (tParam ((P : (W⁄(PadicAlgCl p)).toAffine.Point) +
              (Q : (W⁄(PadicAlgCl p)).toAffine.Point)) -
            tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point) -
            tParam (Q : (W⁄(PadicAlgCl p)).toAffine.Point)) +
          (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point) - β₁) +
          (tParam (Q : (W⁄(PadicAlgCl p)).toAffine.Point) - β₂) := by
        push_cast
        ring
      rw [e]
      exact norm_add_lt_of_lt (norm_add_lt_of_lt (herr.trans_lt hπ2) hd₁) hd₂
    rw [hs, hx3']
    by_cases hβ0 : β₃ = 0
    · rw [hβ0, mul_zero, map_zero]
      apply ordClass_of_norm_lt hcn
      have hb : ‖((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p)‖ < ‖(π : PadicAlgCl p)‖ := by
        have h' : Ideal.Quotient.mk (pIdeal p) (β₁ + β₂) = 0 := by
          rw [← hsβ, hx3', hβ0, mul_zero, map_zero]
        exact (mk_eq_zero_iff.1 h').trans_lt hpπ
      have e : tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) =
          (tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) -
            ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p)) +
          ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p) := by ring
      rw [e]
      exact norm_add_lt_of_lt h3 hb
    · have hβc : β₃ ^ (p - 1) = c := by
        refine mul_right_cancel₀ hβ0 ?_
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, hβ₃]
      apply ordClass_eq hcn hβc
      have hb : ‖((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p) - π * β₃‖ <
          ‖(π : PadicAlgCl p)‖ := by
        have h' : Ideal.Quotient.mk (pIdeal p) (β₁ + β₂) =
            Ideal.Quotient.mk (pIdeal p) (π * β₃) := by rw [← hsβ, hx3']
        have h'' := mk_eq_mk_iff.1 h'
        rw [Subring.coe_mul] at h''
        exact h''.trans_lt hpπ
      have e : tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) - π * β₃ =
          (tParam ((P + Q : E) : (W⁄(PadicAlgCl p)).toAffine.Point) -
            ((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p)) +
          (((β₁ + β₂ : 𝒪[PadicAlgCl p]) : PadicAlgCl p) - π * β₃) := by ring
      rw [e]
      exact norm_add_lt_of_lt h3 hb
  have hker (P : E) (h : ordClass π c (tParam (P : (W⁄(PadicAlgCl p)).toAffine.Point)) = 0) :
      P = 0 := by
    rcases torsion_param_ord hπ W hp2 hΔ hord hcn hc P.2 with ⟨h0, -⟩ | ⟨-, β, hβ, hd⟩
    · exact Subtype.ext h0
    · exfalso
      have hβn : ‖(β : PadicAlgCl p)‖ = 1 :=
        norm_eq_one_of_pow_eq (n := p - 1) (by omega)
          (by rw [← SubmonoidClass.coe_pow, hβ, hcn])
      rw [ordClass_eq hcn hβ hd, mk_eq_zero_iff, Subring.coe_mul, norm_mul, hβn, mul_one] at h
      exact absurd hpπ (not_lt.2 h)
  have hΨadd (P Q : E) : Ψ (P + Q) = Ψ P + Ψ Q :=
    hom_one_injective (by rw [hΨ, hadd, ← hΨ P, ← hΨ Q, hom_one_add]; rfl)
  let Ψh : E →+ (ordModule W p ⟶ wildPeriod hπ) := AddMonoidHom.mk' Ψ hΨadd
  have hinj : Function.Injective Ψh := by
    refine (injective_iff_map_eq_zero Ψh).2 fun P hP ↦ hker P ?_
    rw [← hΨ P]
    change Ψ P = 0 at hP
    rw [hP]
    rfl
  have hcardH := nat_card_hom_rankOne_wild hπ hu' hj
  have : Finite (ordModule W p ⟶ wildPeriod hπ) :=
    Nat.finite_of_card_ne_zero (by rw [hcardH]; exact hp.out.ne_zero)
  refine ⟨Ψh, hinj, (Nat.card_le_card_of_injective Ψh hinj).trans hcardH.le, fun σ P ↦ ?_⟩
  have hσP : Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p)
      (P : (W⁄(PadicAlgCl p)).toAffine.Point) ∈ E := by
    obtain ⟨hP, hPc⟩ := (mem_ordConn W).1 P.2
    refine (mem_ordConn W).2 ⟨by rw [← map_nsmul, hP, map_zero], ?_⟩
    rcases hPc with h | h
    · exact Or.inl (by rw [h, map_zero])
    · right
      rw [Affine.Point.xCoord_map]
      show 1 < ‖σ (P : (W⁄(PadicAlgCl p)).toAffine.Point).xCoord‖
      rw [AlgEquiv.norm_apply]
      exact h
  refine ⟨hσP, hom_one_injective ?_⟩
  show (Ψ ⟨_, hσP⟩).hom 1 = galWild σ ((Ψ P).hom 1)
  rw [hΨ, hΨ, tParam_map_gal]
  refine ordClass_gal hπ σ hc1 hc hcn ?_
  rcases torsion_param_ord hπ W hp2 hΔ hord hcn hc P.2 with ⟨-, h0⟩ | ⟨-, h⟩
  · exact Or.inl h0
  · exact Or.inr h

omit hπ in
/-- **Inertia acts on `Ê[p]` by `ω`** (good ordinary reduction): for `σ ∈ I_{ℚ_p}` and
`P ∈ Ê[p]`, `σ(P) = [ω(σ)] P`. Through `exists_ord_comparison` and `hom_rankOne_wild_inertia`:
on `T*(M_1(u))` inertia acts by `ζ̄(σ) = ω(σ)` (`kummerRed_eq_omega`). -/
theorem ordConn_inertia (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hσ : σ ∈ inertiaSubgroup ℚ_[p]) {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : P ∈ ordConn W hp2 hΔ hord) :
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
    Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P =
      ((modularCyclotomicCharacter (PadicAlgCl p)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
          (ZMod p)ˣ) : ZMod p).val • P := by
  intro _ _
  have hu' : -ordUnit W p ≠ 0 := neg_ne_zero.2 (ordUnit_ne_zero W hΔ hord)
  have hj : (1 : ℕ) ≤ p - 2 := by have := hp.out.two_le; omega
  obtain ⟨π, hπ⟩ := exists_pow_eq_neg_p (p := p)
  obtain ⟨Ψ, hinj, -, hgal⟩ := exists_ord_comparison hπ W hp2 hΔ hord
  obtain ⟨hσP, hΨσ⟩ := hgal σ ⟨P, hP⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ((modularCyclotomicCharacter (PadicAlgCl p)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (PadicAlgCl p) p) σ.toRingEquiv :
        (ZMod p)ˣ) : ZMod p).val := ⟨_, rfl⟩
  rw [← hk]
  have h : Ψ ⟨_, hσP⟩ = Ψ (k • ⟨P, hP⟩) := by
    rw [hΨσ, map_nsmul]
    apply hom_one_injective
    rw [hom_rankOne_wild_inertia σ hπ hσ hu' hj, pow_one, kummerRed_eq_omega σ hπ,
      hom_one_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), hk, ZMod.natCast_zmod_val]
  exact congrArg Subtype.val (hinj h)

include hπ in
/-- **A Frobenius lift acts on `Ê[p]` by `ζ̄(σ) · ā⁻¹`** (good ordinary reduction): for TauCeti's
arithmetic Frobenius lifts `σ` (which exist, `exists_isArithFrobeniusLift`) and `P ∈ Ê[p]`,
`σ(P) = [ζ̄(σ) ā⁻¹] P`, `ζ̄(σ) = kummerRed σ π`, `a` the coefficient of `T^p` in `[p]`. With
`ordConn_inertia`: `Ê[p] ≅ ω ⊗ unr(ā⁻¹)`. Through `hom_rankOne_wild_galois`, where
`kummerRed σ α = ā⁻¹` for `α^{p−1} = c ≡ ā⁻¹` (`kummerRed_of_isArithFrobeniusLift`). -/
theorem ordConn_arithFrob (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hord : (W.baseChange (ZMod p)).IsOrdinary p) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {P : (W⁄(PadicAlgCl p)).toAffine.Point}
    (hP : P ∈ ordConn W hp2 hΔ hord) :
    Affine.Point.map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) P =
      (kummerRed σ π * ordUnit W p).val • P := by
  have hu := ordUnit_ne_zero W hΔ hord
  have hu' : -ordUnit W p ≠ 0 := neg_ne_zero.2 hu
  have hj : (1 : ℕ) ≤ p - 2 := by have := hp.out.two_le; omega
  obtain ⟨c, hc1, hc⟩ := exists_pow_eq_one_mk_eq hu
  have hcn : ‖(c : PadicAlgCl p)‖ = 1 := norm_eq_one_of_mk_eq_algebraMap hu hc
  have hc' : Ideal.Quotient.mk (pIdeal p) c =
      algebraMap (ZMod p) (WildPeriod p) ((-1) ^ (1 : ℕ) * -ordUnit W p) := by
    rw [pow_one, neg_one_mul, neg_neg]
    exact hc
  obtain ⟨α, hα⟩ := exists_pow_eq_of_norm_eq_one hcn
  have hσc : σ (c : PadicAlgCl p) = c := by
    rw [← coe_galInteger_apply, galInteger_eq_self_of_pow σ hc1 hc]
  obtain ⟨Ψ, hinj, -, hgal⟩ := exists_ord_comparison hπ W hp2 hΔ hord
  obtain ⟨hσP, hΨσ⟩ := hgal σ ⟨P, hP⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (kummerRed σ π * ordUnit W p).val := ⟨_, rfl⟩
  rw [← hk]
  have h : Ψ ⟨_, hσP⟩ = Ψ (k • ⟨P, hP⟩) := by
    rw [hΨσ, map_nsmul]
    apply hom_one_injective
    rw [hom_rankOne_wild_galois σ hπ hu' hj hc' hα hσc, pow_one,
      kummerRed_of_isArithFrobeniusLift hσ hc1 hα hc, hom_one_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p), hk, ZMod.natCast_zmod_val]
  exact congrArg Subtype.val (hinj h)

end comparison

/-! ## A witness: `y² = x³ + x` at `p = 5` -/

section witness

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `y² = x³ + x` over `ℤ`. -/
abbrev curveX3AddXInt : WeierstrassCurve ℤ := ⟨0, 0, 0, 1, 0⟩

theorem not_dvd_Δ_curveX3AddX : ¬ ((5 : ℕ) : ℤ) ∣ curveX3AddXInt.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  decide

/-- `y² = x³ + x` has `4` points over `𝔽₅`, so `a_5 = 2`. -/
theorem frobeniusTrace_curveX3AddX_five :
    (curveX3AddXInt.baseChange (ZMod 5)).frobeniusTrace = 2 := by
  have h : (curveX3AddXInt.baseChange (ZMod 5)).pointCount = 4 := by
    rw [pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun P : ZMod 5 × ZMod 5 ↦ P.2 ^ 2 = P.1 ^ 3 + P.1) fun P ↦ by
        rw [Affine.equation_iff]; simp), Nat.card_eq_fintype_card]
    decide
  rw [frobeniusTrace_def, h, Nat.card_zmod]
  norm_num

/-- **Good ordinary reduction occurs**: `y² = x³ + x` at `p = 5`, with `5 ∤ Δ = −64` and
`a_5 = 2` prime to `5` (TauCeti's trace criterion). So the hypotheses of `exists_ord_comparison`,
`ordConn_inertia` and `ordConn_arithFrob` are met. -/
theorem isOrdinary_curveX3AddX_five : (curveX3AddXInt.baseChange (ZMod 5)).IsOrdinary 5 := by
  have := isElliptic_baseChange_zmod curveX3AddXInt not_dvd_Δ_curveX3AddX
  rw [← not_isSupersingular, isSupersingular_iff_dvd_frobeniusTrace,
    frobeniusTrace_curveX3AddX_five]
  decide

end witness

end TauTrack.FontaineLaffaille
