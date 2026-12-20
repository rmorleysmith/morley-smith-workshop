module

public import TauTrack.FontaineLaffaille.TateModel
public import TauTrack.FontaineLaffaille.OmegaTwo
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Torsion.Free
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Order
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.Topology.Algebra.Valued.NormedValued
public import TauCeti.RingTheory.PowerSeries.Evaluation
import all Mathlib.Algebra.Polynomial.Eval.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.ZMod.Defs
import all Mathlib.RingTheory.Ideal.Span
import all Mathlib.RingTheory.PowerSeries.Basic
import all Mathlib.Tactic.ITauto
import all Mathlib.Tactic.Inclusion.Core.ToSet
import all Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.AdicPoint
import all TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Hom
import all TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
import all TauCeti.NumberTheory.Padics.MultiplicativeCompletion.LayerTateModule.Basic
import all TauCeti.RingTheory.FormalGroup.Height.Basic
import all TauCeti.RingTheory.FormalGroup.NSMul.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.FontaineLaffaille.OmegaTwo
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.CategoryTheory.Category.Pairwise
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Bicones
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.MonoidalComp
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.LaurentExpansion
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.CoordinateRing
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Cover
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ProjModel
import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Data.ZMod.OrderOf

/-!
# Supersingular reduction: `E[p] = Ê[p]` on the circle `‖t‖^{p²−1} = ‖p‖`

Let `E/ℤ` have good supersingular reduction at `p ≠ 2` (`p ∤ Δ`, `E/𝔽_p` supersingular). We work
in `ℂ_p` through TauCeti's formal group of `E` over `𝓞_ℂ_p` with the `(ϖ)`-adic topology.

* **`exists_pSeries_eq`**: the height is two (TauCeti's
  `isSupersingular_iff_height_formalGroup_eq_two`), so `[p](T) = pT + pT²A + aT^{p²} + T^{p²+1}B`
  over `ℤ` with `p ∤ a` (`not_dvd_coeff_pSeries`).
* `isAdic_span_singleton_cp`: `(ϖ)` is an ideal of definition of `𝓞_ℂ_p` for `0 < ‖ϖ‖ < 1`;
  `formal_aux` supplies the auxiliary points of TauCeti's `formalPoint_add` (`p ≠ 2`).
* **`exists_coe_nsmul_eq`**: the parameter of `p • P` is `[p]` evaluated at the parameter of `P`.
* **`newton_root`**: the Newton polygon of `πT + πT²α₁ + aT^{m+1} + T^{m+2}α₂` (`‖a‖ = 1`) has the
  single slope: a nonzero root has `‖t‖^m = ‖π‖` and `a t^m ≡ −π` up to `‖π‖ ‖t‖`.
* **`one_lt_norm_x`**: every nonzero `p`-torsion point of `E(ℂ_p)` has `‖x‖ > 1`, i.e. reduces to
  `O`: an integral `(x, y)` would reduce to a nonzero root of `ΨSq_p` on `E/𝔽̄_p`
  (`nsmul_some_eq_zero_iff`, TauCeti's `eval_ΨSq_eq_zero_iff_zsmul_eq_zero`), a nonzero
  `p`-torsion point of a supersingular curve. With `norm_y_of_one_lt` (`‖y‖² = ‖x‖³`) the
  parameter `t = −x/y` lies in the maximal ideal.
* **`exists_formalPointHom_eq`**, **`exists_formalPointHom_eq_of_torsion`**: such a point is the
  formal point with parameter `t` (TauCeti's `formalPoint_eq_some`), so `E[p] = Ê[p]`.
* **`norm_tParam_of_torsion`**: a nonzero `P ∈ E[p]` has `‖t‖^{p²−1} = ‖p‖` and
  `a t^{p²−1} ≡ −p` up to `‖p‖ ‖t‖`: the roots of `[p]` are near those of `pT + aT^{p²}`.
* **`norm_tParam_add_sub_le`**, **`norm_tParam_add_sub_le_of_torsion`**: `t(P + Q) ≡ t(P) + t(Q)`
  up to `‖ϖ‖²` (TauCeti's `formalAddEval_sub_add_mem`).

Classical: Serre (1972), §1.10–1.11 (`E[p]` for supersingular reduction, the slope
`1/(p² − 1)`); Lubin–Tate (1966) for formal groups; Silverman, *AEC* IV, VII.2.
-/

@[expose] public section

open WeierstrassCurve PowerSeries

namespace TauTrack.FontaineLaffaille

variable {p : ℕ} [hp : Fact p.Prime]

section series

variable (W : WeierstrassCurve ℤ)

/-- The multiplication-by-`p` series `[p]_Ê(T) ∈ ℤ⟦T⟧` of the formal group of `W`. -/
noncomputable abbrev pSeries (p : ℕ) : PowerSeries ℤ := (formalGroup W).nsmulSeries p

/-- `W` has good reduction at `p` and its reduction is elliptic. -/
theorem isElliptic_baseChange_zmod (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    (W.baseChange (ZMod p)).IsElliptic :=
  ⟨by
    rw [isUnit_iff_ne_zero, baseChange, map_Δ, ne_eq, algebraMap_int_eq, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hΔ⟩

theorem order_pSeries_zmod (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) :
    (PowerSeries.map (Int.castRingHom (ZMod p)) (pSeries W p)).order = (p ^ 2 : ℕ) := by
  have := isElliptic_baseChange_zmod W hΔ
  have h2 := (isSupersingular_iff_height_formalGroup_eq_two (W.baseChange (ZMod p))).1 hss
  rw [show ((2 : ℕ∞)) = ((2 : ℕ) : ℕ∞) from rfl, FormalGroup.height_eq_natCast_iff] at h2
  rw [pSeries, map_nsmulSeries_formalGroup]
  exact h2

/-- **Below `p²` the coefficients of `[p]` are divisible by `p`** (height two). -/
theorem dvd_coeff_pSeries (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) {n : ℕ} (hn : n < p ^ 2) :
    (p : ℤ) ∣ coeff n (pSeries W p) := by
  have h := coeff_of_lt_order n (by rw [order_pSeries_zmod W hΔ hss]; exact_mod_cast hn)
  rw [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

/-- **The coefficient of `T^{p²}` in `[p]` is prime to `p`** (height exactly two). -/
theorem not_dvd_coeff_pSeries (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) :
    ¬ (p : ℤ) ∣ coeff (p ^ 2) (pSeries W p) := by
  have h := (order_eq_nat.1 (order_pSeries_zmod W hΔ hss)).1
  rw [coeff_map, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

omit hp in
theorem coeff_zero_pSeries : coeff 0 (pSeries W p) = 0 := by
  simp [pSeries]

omit hp in
theorem coeff_one_pSeries : coeff 1 (pSeries W p) = p :=
  (formalGroup W).coeff_one_nsmulSeries p

/-- **The shape of `[p]` at height two**: `[p](T) = pT + pT²A(T) + a T^{p²} + T^{p²+1} B(T)`
with `a` the coefficient of `T^{p²}`. -/
theorem exists_pSeries_eq (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) :
    ∃ A B : PowerSeries ℤ, pSeries W p = C (p : ℤ) * X + C (p : ℤ) * X ^ 2 * A +
      C (coeff (p ^ 2) (pSeries W p)) * X ^ (p ^ 2) + X ^ (p ^ 2 + 1) * B := by
  have hq : 4 ≤ p ^ 2 := by
    have := hp.out.two_le
    nlinarith
  refine ⟨PowerSeries.mk fun n ↦
      if n + 2 < p ^ 2 then coeff (n + 2) (pSeries W p) / p else 0,
    PowerSeries.mk fun n ↦ coeff (n + p ^ 2 + 1) (pSeries W p), ?_⟩
  ext n
  simp only [map_add, coeff_C_mul, coeff_X, mul_assoc, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · interval_cases n
    · simp [coeff_zero_pSeries, show (0 : ℕ) ≠ p ^ 2 by omega]
    · simp [show (1 : ℕ) ≠ p ^ 2 by omega, hp.out.ne_zero]
  rcases Nat.lt_or_ge n (p ^ 2) with hn | hn
  · have hd := dvd_coeff_pSeries W hΔ hss hn
    simp only [show n ≠ 1 by omega, h2, show n ≠ p ^ 2 by omega,
      show ¬ (p ^ 2 + 1 ≤ n) by omega, show n - 2 + 2 = n by omega, hn, ↓reduceIte, mul_zero,
      add_zero, zero_add]
    exact (Int.mul_ediv_cancel' hd).symm
  rcases eq_or_lt_of_le hn with rfl | hn'
  · simp only [show p ^ 2 ≠ 1 by omega, h2, show ¬ (p ^ 2 - 2 + 2 < p ^ 2) by omega,
      show ¬ (p ^ 2 + 1 ≤ p ^ 2) by omega, ↓reduceIte]
    simp
  · simp only [show n ≠ 1 by omega, h2, show ¬ (n - 2 + 2 < p ^ 2) by omega,
      show n ≠ p ^ 2 by omega, show p ^ 2 + 1 ≤ n by omega,
      show n - (p ^ 2 + 1) + p ^ 2 + 1 = n by omega, ↓reduceIte]
    simp

end series

section adic

open Topology Filter

/-- **The `ϖ`-adic topology of `𝓞_ℂ_p` is its norm topology** for `0 < ‖ϖ‖ < 1`: `(ϖ)^n` is the
closed ball of radius `‖ϖ‖^n`, which is open, and these balls shrink to `0`. -/
theorem isAdic_span_singleton_cp {ϖ : 𝓞_ℂ_[p]} (h0 : ϖ ≠ 0) (h1 : ‖(ϖ : ℂ_[p])‖ < 1) :
    IsAdic (Ideal.span {ϖ}) := by
  have hv := PadicComplexInt.integers_normedFieldValuation (p := p)
  have hϖ0 : (ϖ : ℂ_[p]) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
  have hmem (n : ℕ) (x : 𝓞_ℂ_[p]) :
      x ∈ Ideal.span {ϖ} ^ n ↔ ‖(x : ℂ_[p])‖ ≤ ‖(ϖ : ℂ_[p])‖ ^ n :=
    hv.mem_span_singleton_pow_iff_norm_le
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · have e : ((Ideal.span {ϖ} ^ n : Ideal 𝓞_ℂ_[p]) : Set 𝓞_ℂ_[p]) =
        Subtype.val ⁻¹' Metric.closedBall (0 : ℂ_[p]) (‖(ϖ : ℂ_[p])‖ ^ n) := by
      ext x
      rw [SetLike.mem_coe, hmem, Set.mem_preimage, mem_closedBall_zero_iff]
    rw [e]
    exact (IsUltrametricDist.isOpen_closedBall (0 : ℂ_[p])
      (pow_ne_zero _ (norm_ne_zero_iff.2 hϖ0))).preimage continuous_subtypeVal
  · rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
    refine ⟨n, fun x hx ↦ hts (hεt ?_)⟩
    rw [Metric.mem_ball, ZeroMemClass.coe_zero, dist_zero_right]
    exact ((hmem n x).1 hx).trans_lt hn

theorem norm_coe_cpInt_le_one (x : 𝓞_ℂ_[p]) : ‖(x : ℂ_[p])‖ ≤ 1 :=
  PadicComplexInt.mem_iff_norm_le_one.1 x.2

theorem isUnit_cpInt_iff {x : 𝓞_ℂ_[p]} : IsUnit x ↔ ‖(x : ℂ_[p])‖ = 1 := by
  have hv := PadicComplexInt.integers_normedFieldValuation (p := p)
  have h1 : ‖(x : ℂ_[p])‖ ≤ 1 := norm_coe_cpInt_le_one x
  have h2 : ‖(x : ℂ_[p])‖ < 1 ↔ ¬ IsUnit x := hv.norm_algebraMap_lt_one_iff
  constructor
  · intro hu
    by_contra hne
    exact h2.1 (lt_of_le_of_ne h1 hne) hu
  · intro he
    by_contra hu
    exact (h2.2 hu).ne he

/-- `‖k‖` in `ℂ_p` is `‖k‖` in `ℚ_p`. -/
theorem norm_intCast_cp (k : ℤ) : ‖(k : ℂ_[p])‖ = ‖(k : ℚ_[p])‖ := by
  rw [← PadicComplex.norm_extends' p, map_intCast]
  congr 1
  exact (map_intCast (UniformSpace.Completion.coeRingHom (α := PadicAlgCl p)) k).symm

theorem norm_intCast_cp_eq_one {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) : ‖(k : ℂ_[p])‖ = 1 := by
  rw [norm_intCast_cp]
  exact le_antisymm (Padic.norm_int_le_one k)
    (not_lt.1 (fun h ↦ hk (Padic.norm_intCast_lt_one_iff.1 h)))

theorem norm_intCast_cp_le_one (k : ℤ) : ‖(k : ℂ_[p])‖ ≤ 1 := by
  rw [norm_intCast_cp]
  exact Padic.norm_int_le_one k

theorem isUnit_two_cpInt (hp2 : p ≠ 2) : IsUnit (2 : 𝓞_ℂ_[p]) := by
  rw [isUnit_cpInt_iff, show ((2 : 𝓞_ℂ_[p]) : ℂ_[p]) = ((2 : ℤ) : ℂ_[p]) by
    rw [Int.cast_ofNat]; exact map_ofNat (algebraMap 𝓞_ℂ_[p] ℂ_[p]) 2]
  exact norm_intCast_cp_eq_one (p := p) (k := 2) (by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have h2 := hp.out.two_le
    have : p = 2 := by omega
    exact hp2 this)

end adic

section formal

open scoped Classical

variable (W : WeierstrassCurve ℤ)

/-- The curve over `ℂ_p` seen through `𝓞_ℂ_p`, where TauCeti's formal group lives. -/
noncomputable abbrev cpCurve (p : ℕ) [Fact p.Prime] : WeierstrassCurve ℂ_[p] :=
  (W.baseChange 𝓞_ℂ_[p]).baseChange ℂ_[p]

theorem isElliptic_cpCurve (hΔ : W.Δ ≠ 0) : (cpCurve W p).IsElliptic :=
  ⟨by
    rw [isUnit_iff_ne_zero]
    simp only [cpCurve, baseChange, map_Δ, map_intCast, algebraMap_int_eq, eq_intCast]
    exact_mod_cast hΔ⟩

variable {ϖ : 𝓞_ℂ_[p]}

/-- **Auxiliary parameters exist** (for TauCeti's `formalPoint_add`): among `ϖ, ϖ², ϖ³`, which
are distinct, nonzero, and not `2`-torsion (`2` is a unit), one avoids `P` and `−P`. -/
theorem formal_aux (hp2 : p ≠ 2) (h0 : ϖ ≠ 0) (h1 : ‖(ϖ : ℂ_[p])‖ < 1)
    [Fact (IsAdic (Ideal.span {ϖ}))]
    (P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ})) :
    ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}),
      U ≠ P ∧ U ≠ -P ∧ U ≠ -U := by
  have hϖ0 : (ϖ : ℂ_[p]) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
  have hpos : 0 < ‖(ϖ : ℂ_[p])‖ := norm_pos_iff.2 hϖ0
  let U (k : ℕ) : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}) :=
    ⟨ϖ ^ (k + 1), Ideal.mem_span_singleton.2 (dvd_pow_self ϖ (Nat.succ_ne_zero k))⟩
  have hnorm (k : ℕ) : ‖((U k : 𝓞_ℂ_[p]) : ℂ_[p])‖ = ‖(ϖ : ℂ_[p])‖ ^ (k + 1) := by
    simp [U]
  have hinj : ∀ i j, U i = U j → i = j := by
    intro i j h
    have := congrArg (fun V : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}) ↦
      ‖((V : 𝓞_ℂ_[p]) : ℂ_[p])‖) h
    simp only [hnorm] at this
    have := (pow_right_injective₀ hpos h1.ne) this
    omega
  have hne (k : ℕ) : U k ≠ -U k := by
    intro h
    have h2 : (2 : ℕ) • U k = 0 := by
      rw [two_nsmul]
      nth_rewrite 2 [h]
      exact add_neg_cancel _
    have h0' := FormalGroupPoint.eq_zero_of_nsmul_eq_zero
      (by exact_mod_cast isUnit_two_cpInt hp2) h2
    have := congrArg (fun V : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}) ↦
      ‖((V : 𝓞_ℂ_[p]) : ℂ_[p])‖) h0'
    simp only [hnorm, FormalGroupPoint.coe_zero, ZeroMemClass.coe_zero, norm_zero] at this
    exact (pow_pos hpos _).ne' this
  by_contra hcon
  push Not at hcon
  have hc (k : ℕ) : U k = P ∨ U k = -P := by
    by_contra h
    push Not at h
    exact hne k (hcon (U k) h.1 h.2)
  rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1' | h1' <;> rcases hc 2 with h2 | h2 <;>
    first
    | exact absurd (hinj 0 1 (h0.trans h1'.symm)) (by norm_num)
    | exact absurd (hinj 0 2 (h0.trans h2.symm)) (by norm_num)
    | exact absurd (hinj 1 2 (h1'.trans h2.symm)) (by norm_num)

/-- **`[p]` at a parameter, in its height-two shape**: the parameter of `p • P` is
`p t + p t² α₁ + a t^{p²} + t^{p²+1} α₂` with `t` the parameter of `P`, `α₁, α₂ ∈ 𝓞_ℂ_p`. -/
theorem exists_coe_nsmul_eq (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) [Fact (IsAdic (Ideal.span {ϖ}))]
    (P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ})) :
    ∃ α₁ α₂ : 𝓞_ℂ_[p], ((p • P : FormalGroupPoint _ _) : 𝓞_ℂ_[p]) =
      (p : 𝓞_ℂ_[p]) * P + (p : 𝓞_ℂ_[p]) * (P : 𝓞_ℂ_[p]) ^ 2 * α₁ +
        ((coeff (p ^ 2) (pSeries W p) : ℤ) : 𝓞_ℂ_[p]) * (P : 𝓞_ℂ_[p]) ^ (p ^ 2) +
        (P : 𝓞_ℂ_[p]) ^ (p ^ 2 + 1) * α₂ := by
  obtain ⟨A, B, hAB⟩ := exists_pSeries_eq W hΔ hss
  generalize coeff (p ^ 2) (pSeries W p) = a at hAB ⊢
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

end formal

section newton

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_add3_lt {x y z : K} {c : ℝ} (hx : ‖x‖ < c) (hy : ‖y‖ < c) (hz : ‖z‖ < c) :
    ‖x + y + z‖ < c :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)) hz)

/-- **The Newton polygon of a height-two series**: a nonzero root `t` (`‖t‖ < 1`) of
`π T + π T² α₁ + a T^{m+1} + T^{m+2} α₂` with `‖a‖ = 1`, `‖αᵢ‖ ≤ 1` has `‖t‖^m = ‖π‖`, and
then `a t^m ≡ −π` up to `‖π‖ ‖t‖`. -/
theorem newton_root {m : ℕ} {π a t α₁ α₂ : K} (ha : ‖a‖ = 1) (ht0 : t ≠ 0)
    (ht1 : ‖t‖ < 1) (h1 : ‖α₁‖ ≤ 1) (h2 : ‖α₂‖ ≤ 1)
    (h : π * t + π * t ^ 2 * α₁ + a * t ^ (m + 1) + t ^ (m + 2) * α₂ = 0) :
    ‖t‖ ^ m = ‖π‖ ∧ ‖a * t ^ m + π‖ ≤ ‖π‖ * ‖t‖ := by
  set s := ‖t‖ with hsdef
  set r := ‖π‖ with hrdef
  have hs : 0 < s := norm_pos_iff.2 ht0
  have hr : 0 ≤ r := norm_nonneg _
  have n1 : ‖π * t‖ = r * s := norm_mul _ _
  have n2 : ‖π * t ^ 2 * α₁‖ ≤ r * s ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) h1
  have n3 : ‖a * t ^ (m + 1)‖ = s ^ (m + 1) := by rw [norm_mul, norm_pow, ha, one_mul]
  have n4 : ‖t ^ (m + 2) * α₂‖ ≤ s ^ (m + 2) := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) h2
  have hs2 : s ^ 2 < s := by nlinarith
  have hsm : s ^ (m + 2) < s ^ (m + 1) := pow_lt_pow_right_of_lt_one₀ hs ht1 (by omega)
  have key : s ^ (m + 1) = r * s := by
    rcases lt_trichotomy (s ^ (m + 1)) (r * s) with hlt | heq | hgt
    · exfalso
      have hr0 : 0 < r := by
        by_contra hr0
        have : r = 0 := le_antisymm (not_lt.1 hr0) hr
        rw [this, zero_mul] at hlt
        exact (not_lt.2 (by positivity : (0 : ℝ) ≤ s ^ (m + 1))) hlt
      have e : π * t = -(π * t ^ 2 * α₁ + a * t ^ (m + 1) + t ^ (m + 2) * α₂) := by
        linear_combination h
      have hb := norm_add3_lt (n2.trans_lt (by nlinarith)) (n3.trans_lt hlt)
        (n4.trans_lt (hsm.trans hlt))
      rw [e, norm_neg] at n1
      exact (n1 ▸ hb).false
    · exact heq
    · exfalso
      have e : a * t ^ (m + 1) = -(π * t + π * t ^ 2 * α₁ + t ^ (m + 2) * α₂) := by
        linear_combination h
      have hb := norm_add3_lt (n1.trans_lt hgt) (n2.trans_lt (by nlinarith)) (n4.trans_lt hsm)
      rw [e, norm_neg] at n3
      exact (n3 ▸ hb).false
  refine ⟨?_, ?_⟩
  · rw [pow_succ] at key
    exact mul_right_cancel₀ hs.ne' key
  · have e : t * (a * t ^ m + π) = -(π * t ^ 2 * α₁ + t ^ (m + 2) * α₂) := by
      linear_combination h
    have hb : ‖t * (a * t ^ m + π)‖ ≤ r * s ^ 2 := by
      rw [e, norm_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le n2 (n4.trans ?_))
      rw [pow_succ, key]
      nlinarith
    rw [norm_mul] at hb
    have : s * ‖a * t ^ m + π‖ ≤ s * (r * s) := by nlinarith
    exact le_of_mul_le_mul_left this hs

end newton

section pole

open scoped Classical

/-- **`n`-torsion through the division polynomial**: `n • (x, y) = 0` iff `ΨSqₙ(x) = 0`
(TauCeti's `eval_ΨSq_eq_zero_iff_zsmul_eq_zero`, read on affine points). -/
theorem nsmul_some_eq_zero_iff {F : Type*} [Field F] (C : WeierstrassCurve F) {x y : F}
    (h : C.toAffine.Nonsingular x y) (n : ℕ) :
    n • Affine.Point.some x y h = 0 ↔ (C.ΨSq n).eval x = 0 := by
  rw [C.eval_ΨSq_eq_zero_iff_zsmul_eq_zero h (n : ℤ)]
  have e : Jacobian.Point.fromAffine (Affine.Point.some x y h) =
      (Jacobian.Point.toAffineAddEquiv C.toJacobian).symm (Affine.Point.some x y h) := rfl
  rw [e, natCast_zsmul, ← map_nsmul, AddEquivClass.map_eq_zero_iff]

variable (W : WeierstrassCurve ℤ)

theorem cpCurve_equation_iff {x y : ℂ_[p]} : (cpCurve W p).toAffine.Equation x y ↔
    y ^ 2 + (W.a₁ : ℂ_[p]) * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  rw [Affine.equation_iff]
  simp only [cpCurve, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, algebraMap_int_eq,
    eq_intCast, map_intCast]

theorem norm_dominant {K : Type*} [NormedField K] [IsUltrametricDist K] {a b : K}
    (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

/-- On the curve, an integral `x` forces an integral `y`. -/
theorem norm_y_le_one {x y : ℂ_[p]} (h : (cpCurve W p).toAffine.Equation x y) (hx : ‖x‖ ≤ 1) :
    ‖y‖ ≤ 1 := by
  rw [cpCurve_equation_iff] at h
  by_contra hy
  push Not at hy
  have c1 := norm_intCast_cp_le_one (p := p) W.a₁
  have c2 := norm_intCast_cp_le_one (p := p) W.a₂
  have c3 := norm_intCast_cp_le_one (p := p) W.a₃
  have c4 := norm_intCast_cp_le_one (p := p) W.a₄
  have c6 := norm_intCast_cp_le_one (p := p) W.a₆
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hlhs : ‖y ^ 2 + (W.a₁ : ℂ_[p]) * x * y + W.a₃ * y‖ = ‖y‖ ^ 2 := by
    rw [add_assoc, norm_dominant, norm_pow]
    rw [norm_pow]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_mul]
      calc ‖(W.a₁ : ℂ_[p])‖ * ‖x‖ * ‖y‖ ≤ 1 * 1 * ‖y‖ := by gcongr
        _ < ‖y‖ ^ 2 := by nlinarith
    · rw [norm_mul]
      calc ‖(W.a₃ : ℂ_[p])‖ * ‖y‖ ≤ 1 * ‖y‖ := by gcongr
        _ < ‖y‖ ^ 2 := by nlinarith
  have hrhs : ‖x ^ 3 + (W.a₂ : ℂ_[p]) * x ^ 2 + W.a₄ * x + W.a₆‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (c6))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
      · rw [norm_mul, norm_pow]
        calc ‖(W.a₂ : ℂ_[p])‖ * ‖x‖ ^ 2 ≤ 1 * 1 ^ 2 := by gcongr
          _ = 1 := by norm_num
    · rw [norm_mul]
      calc ‖(W.a₄ : ℂ_[p])‖ * ‖x‖ ≤ 1 * 1 := by gcongr
        _ = 1 := by norm_num
  rw [h] at hlhs
  nlinarith

/-- **A pole of `x` is a pole of order `3/2` of `y`**: if `‖x‖ > 1` then `‖y‖ > ‖x‖` and
`‖y‖² = ‖x‖³`. -/
theorem norm_y_of_one_lt {x y : ℂ_[p]} (h : (cpCurve W p).toAffine.Equation x y)
    (hx : 1 < ‖x‖) : ‖x‖ < ‖y‖ ∧ ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
  rw [cpCurve_equation_iff] at h
  have c1 := norm_intCast_cp_le_one (p := p) W.a₁
  have c2 := norm_intCast_cp_le_one (p := p) W.a₂
  have c3 := norm_intCast_cp_le_one (p := p) W.a₃
  have c4 := norm_intCast_cp_le_one (p := p) W.a₄
  have c6 := norm_intCast_cp_le_one (p := p) W.a₆
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have h32 : ‖x‖ ^ 2 < ‖x‖ ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  have h21 : ‖x‖ < ‖x‖ ^ 2 := by simpa using pow_lt_pow_right₀ hx (by norm_num : 1 < 2)
  have h30 : 1 < ‖x‖ ^ 3 := one_lt_pow₀ hx (by norm_num)
  have hrhs : ‖x ^ 3 + (W.a₂ : ℂ_[p]) * x ^ 2 + W.a₄ * x + W.a₆‖ = ‖x‖ ^ 3 := by
    rw [add_assoc, add_assoc, norm_dominant, norm_pow]
    rw [norm_pow]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow]
      calc ‖(W.a₂ : ℂ_[p])‖ * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 := by gcongr
        _ < ‖x‖ ^ 3 := by rw [one_mul]; exact h32
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]
        calc ‖(W.a₄ : ℂ_[p])‖ * ‖x‖ ≤ 1 * ‖x‖ := by gcongr
          _ < ‖x‖ ^ 3 := by rw [one_mul]; exact h21.trans h32
      · exact c6.trans_lt h30
  have hxy : ‖x‖ < ‖y‖ := by
    by_contra hle
    push Not at hle
    have hb : ‖y ^ 2 + (W.a₁ : ℂ_[p]) * x * y + W.a₃ * y‖ ≤ ‖x‖ ^ 2 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_pow]; exact pow_le_pow_left₀ hy0 hle 2
        · rw [norm_mul, norm_mul]
          calc ‖(W.a₁ : ℂ_[p])‖ * ‖x‖ * ‖y‖ ≤ 1 * ‖x‖ * ‖x‖ := by gcongr
            _ = ‖x‖ ^ 2 := by ring
      · rw [norm_mul]
        calc ‖(W.a₃ : ℂ_[p])‖ * ‖y‖ ≤ 1 * ‖x‖ := by gcongr
          _ ≤ ‖x‖ ^ 2 := by rw [one_mul]; exact h21.le
    rw [h, hrhs] at hb
    exact absurd hb (not_le.2 h32)
  refine ⟨hxy, ?_⟩
  have hlhs : ‖y ^ 2 + (W.a₁ : ℂ_[p]) * x * y + W.a₃ * y‖ = ‖y‖ ^ 2 := by
    rw [add_assoc, norm_dominant, norm_pow]
    rw [norm_pow]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_mul]
      calc ‖(W.a₁ : ℂ_[p])‖ * ‖x‖ * ‖y‖ ≤ 1 * ‖x‖ * ‖y‖ := by gcongr
        _ < ‖y‖ ^ 2 := by nlinarith
    · rw [norm_mul]
      calc ‖(W.a₃ : ℂ_[p])‖ * ‖y‖ ≤ 1 * ‖y‖ := by gcongr
        _ < ‖y‖ ^ 2 := by nlinarith
  rw [← hlhs, h, hrhs]

/-- **Supersingular reduction: every nonzero `p`-torsion point reduces to `O`.** If `x` were
integral, `(x̄, ȳ)` would be a nonzero point of the reduction with `ΨSq_p(x̄) = 0`, so a
nonzero `p`-torsion point over `𝔽̄_p`: there is none. -/
theorem one_lt_norm_x (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hss : (W.baseChange (ZMod p)).IsSupersingular p)
    {x y : ℂ_[p]} (hns : (cpCurve W p).toAffine.Nonsingular x y)
    (htor : p • Affine.Point.some x y hns = 0) : 1 < ‖x‖ := by
  by_contra hx
  push Not at hx
  have hy := norm_y_le_one W hns.1 hx
  set x₀ : 𝓞_ℂ_[p] := ⟨x, PadicComplexInt.mem_iff_norm_le_one.2 hx⟩ with hx₀
  set y₀ : 𝓞_ℂ_[p] := ⟨y, PadicComplexInt.mem_iff_norm_le_one.2 hy⟩ with hy₀
  have hinj : Function.Injective (algebraMap 𝓞_ℂ_[p] ℂ_[p]) := Subtype.val_injective
  -- the root over `𝓞_ℂ_p`
  have hΨC : ((cpCurve W p).ΨSq p).eval x = 0 := (nsmul_some_eq_zero_iff _ hns p).1 htor
  have hΨO : ((W.baseChange 𝓞_ℂ_[p]).ΨSq p).eval x₀ = 0 := by
    rw [cpCurve, baseChange, map_ΨSq, Polynomial.eval_map,
      show x = algebraMap 𝓞_ℂ_[p] ℂ_[p] x₀ from rfl, Polynomial.eval₂_at_apply] at hΨC
    exact hinj (hΨC.trans (map_zero _).symm)
  have heqO : (W.baseChange 𝓞_ℂ_[p]).toAffine.Equation x₀ y₀ :=
    (Affine.map_equation (W.baseChange 𝓞_ℂ_[p]) hinj x₀ y₀).1 hns.1
  -- reduce to `𝔽̄_p`
  let k := IsLocalRing.ResidueField 𝓞_ℂ_[p]
  let Ω := AlgebraicClosure k
  let : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  let φ : 𝓞_ℂ_[p] →+* Ω := (algebraMap k Ω).comp (IsLocalRing.residue 𝓞_ℂ_[p])
  have hC : (W.baseChange (ZMod p)).baseChange Ω = (W.baseChange 𝓞_ℂ_[p]).map φ := by
    simp only [baseChange, map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hΔΩ : ((W.baseChange (ZMod p)).baseChange Ω).Δ ≠ 0 := by
    simp only [baseChange, map_Δ, map_intCast, algebraMap_int_eq, eq_intCast]
    rw [Ne, CharP.intCast_eq_zero_iff Ω p]
    exact hΔ
  have : ((W.baseChange (ZMod p)).baseChange Ω).IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔΩ⟩
  have heqΩ : ((W.baseChange (ZMod p)).baseChange Ω).toAffine.Equation (φ x₀) (φ y₀) := by
    rw [hC]
    exact heqO.map φ
  have hnsΩ := Affine.equation_iff_nonsingular.1 heqΩ
  have htorΩ : p • Affine.Point.some _ _ hnsΩ = 0 := by
    rw [nsmul_some_eq_zero_iff, hC, map_ΨSq, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      hΨO, map_zero]
  have := isElliptic_baseChange_zmod W hΔ
  have hbot := (isSupersingular_iff_of_isAlgClosed Ω).1 hss
  have hmem : Affine.Point.some _ _ hnsΩ ∈
      AddSubgroup.torsionBy ((W.baseChange (ZMod p)).baseChange Ω).toAffine.Point p := by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    exact htorΩ
  rw [hbot, AddSubgroup.mem_bot] at hmem
  exact Affine.Point.some_ne_zero _ hmem

end pole

section param

open scoped Classical

/-- The formal parameter `t = −x/y` of an affine point, `0` at `O`. -/
noncomputable def tParam {F : Type*} [Field F] {C : WeierstrassCurve F} (P : C.toAffine.Point) :
    F :=
  -P.xCoord / P.yCoord

@[simp] theorem tParam_zero {F : Type*} [Field F] {C : WeierstrassCurve F} :
    tParam (0 : C.toAffine.Point) = 0 := by
  simp [tParam]

theorem tParam_some {F : Type*} [Field F] {C : WeierstrassCurve F} {x y : F}
    (h : C.toAffine.Nonsingular x y) : tParam (Affine.Point.some x y h) = -x / y := by rfl

variable (W : WeierstrassCurve ℤ) {ϖ : 𝓞_ℂ_[p]}

theorem cpCurve_eq : cpCurve W p = W.baseChange ℂ_[p] := by
  simp only [cpCurve, baseChange, map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- The parameter of the point of the formal group with parameter `t` is `t`. -/
theorem tParam_formalPointHom [(cpCurve W p).IsElliptic] [Fact (IsAdic (Ideal.span {ϖ}))]
    (haux : ∀ P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), P ≠ -P →
      ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    (T : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ})) :
    tParam ((W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux T) =
      ((T : 𝓞_ℂ_[p]) : ℂ_[p]) := by
  rw [formalPointHom_apply]
  exact (W.baseChange 𝓞_ℂ_[p]).neg_xCoord_div_yCoord_formalPoint (K := ℂ_[p]) Fact.out _

/-- **A point near `O` comes from the formal group**: if `‖x‖ > 1` and `‖−x/y‖ ≤ ‖ϖ‖`, the point
`(x, y)` is the formal point with parameter `−x/y ∈ (ϖ)` (TauCeti's `formalPoint_eq_some`, with
`−1/y = (−x/y) · x⁻¹ ∈ (ϖ)`). -/
theorem exists_formalPointHom_eq [(cpCurve W p).IsElliptic] (h0 : ϖ ≠ 0)
    [Fact (IsAdic (Ideal.span {ϖ}))]
    (haux : ∀ P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), P ≠ -P →
      ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    {x y : ℂ_[p]} (hns : (cpCurve W p).toAffine.Nonsingular x y) (hx : 1 < ‖x‖)
    (ht : ‖-x / y‖ ≤ ‖(ϖ : ℂ_[p])‖) :
    ∃ T, (W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux T =
      Affine.Point.some x y hns := by
  obtain ⟨hxy, -⟩ := norm_y_of_one_lt W hns.1 hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hx)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans (hx.trans hxy))
  have hϖ0 : (ϖ : ℂ_[p]) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
  have hq : ‖-x / y / ϖ‖ ≤ 1 := by
    rw [norm_div (-x / y), div_le_one (norm_pos_iff.2 hϖ0)]
    exact ht
  have hxinv : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hx.le
  let q₀ : 𝓞_ℂ_[p] := ⟨-x / y / ϖ, PadicComplexInt.mem_iff_norm_le_one.2 hq⟩
  let r₀ : 𝓞_ℂ_[p] := ⟨x⁻¹, PadicComplexInt.mem_iff_norm_le_one.2 hxinv⟩
  have hmem : ϖ * q₀ ∈ Ideal.span {ϖ} :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)
  refine ⟨⟨ϖ * q₀, hmem⟩, ?_⟩
  rw [formalPointHom_apply]
  refine (W.baseChange 𝓞_ℂ_[p]).formalPoint_eq_some (K := ℂ_[p]) Fact.out (s := ϖ * q₀ * r₀)
    _ (Ideal.mul_mem_right _ _ hmem) hns ?_ ?_
  · show (ϖ : ℂ_[p]) * (-x / y / ϖ) * y = -x
    field_simp
  · show (ϖ : ℂ_[p]) * (-x / y / ϖ) * x⁻¹ * y = -1
    field_simp

/-- **The `p`-torsion sits on the circle `‖t‖^{p²−1} = ‖p‖`** (good supersingular reduction):
a nonzero `p`-torsion point `(x, y)` has parameter `t = −x/y ≠ 0` with `‖t‖^{p²−1} = ‖p‖`, and
`a t^{p²−1} ≡ −p` up to `‖p‖ ‖t‖`, where `a` is the coefficient of `T^{p²}` in `[p]`. So the
nonzero roots of `[p]` are close to the roots of `pT + aT^{p²}`: the single slope
`1/(p² − 1)` of its Newton polygon. -/
theorem norm_tParam_of_torsion (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) {x y : ℂ_[p]}
    (hns : (cpCurve W p).toAffine.Nonsingular x y) (htor : p • Affine.Point.some x y hns = 0) :
    -x / y ≠ 0 ∧ ‖-x / y‖ ^ (p ^ 2 - 1) = ‖(p : ℂ_[p])‖ ∧
      ‖((coeff (p ^ 2) (pSeries W p) : ℤ) : ℂ_[p]) * (-x / y) ^ (p ^ 2 - 1) + p‖ ≤
        ‖(p : ℂ_[p])‖ * ‖-x / y‖ := by
  have := isElliptic_cpCurve (p := p) W (fun h ↦ hΔ (h ▸ dvd_zero _))
  have hx1 := one_lt_norm_x W hΔ hss hns htor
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
  obtain ⟨α₁, α₂, hα⟩ := exists_coe_nsmul_eq W hΔ hss T
  rw [hpT, FormalGroupPoint.coe_zero] at hα
  have hα' := congrArg (Subtype.val : 𝓞_ℂ_[p] → ℂ_[p]) hα
  push_cast at hα'
  have hq1 : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)
  have hq2 : p ^ 2 - 1 + 2 = p ^ 2 + 1 := by omega
  have hn := newton_root (m := p ^ 2 - 1) (π := (p : ℂ_[p]))
    (a := ((coeff (p ^ 2) (pSeries W p) : ℤ) : ℂ_[p])) (t := -x / y) (α₁ := (α₁ : ℂ_[p]))
    (α₂ := (α₂ : ℂ_[p])) (norm_intCast_cp_eq_one (not_dvd_coeff_pSeries W hΔ hss)) ht0 ht1
    (norm_coe_cpInt_le_one _) (norm_coe_cpInt_le_one _)
    (by rw [hq1, hq2, ← hTt]; exact hα'.symm)
  exact ⟨ht0, hn⟩

/-- **The formal group law is addition to second order**: for formal points `T₁, T₂` on `(ϖ)`,
`t(P₁ + P₂) ≡ t(P₁) + t(P₂)` up to `‖ϖ‖²` (TauCeti's `formalAddEval_sub_add_mem`). -/
theorem norm_tParam_add_sub_le [(cpCurve W p).IsElliptic] [Fact (IsAdic (Ideal.span {ϖ}))]
    (haux : ∀ P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), P ≠ -P →
      ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    (T₁ T₂ : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ})) :
    ‖tParam ((W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux (T₁ + T₂)) -
        tParam ((W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux T₁) -
        tParam ((W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux T₂)‖ ≤
      ‖(ϖ : ℂ_[p])‖ ^ 2 := by
  rw [tParam_formalPointHom, tParam_formalPointHom, tParam_formalPointHom,
    FormalGroupPoint.coe_add]
  have hm := (W.baseChange 𝓞_ℂ_[p]).formalAddEval_sub_add_mem
    (Fact.out : IsAdic (Ideal.span {ϖ})) (k := 1) (by simpa using T₁.property)
    (by simpa using T₂.property)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  obtain ⟨r, hr⟩ := hm
  have hr' := congrArg (Subtype.val : 𝓞_ℂ_[p] → ℂ_[p]) hr
  push_cast at hr'
  rw [sub_sub, hr', norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_coe_cpInt_le_one r)

/-- **Every `p`-torsion point comes from the formal group** on `(ϖ)` once
`‖p‖ ≤ ‖ϖ‖^{p²−1}`: `E[p] = Ê[p]`. -/
theorem exists_formalPointHom_eq_of_torsion [(cpCurve W p).IsElliptic] (hp2 : p ≠ 2)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hss : (W.baseChange (ZMod p)).IsSupersingular p) (h0 : ϖ ≠ 0)
    [Fact (IsAdic (Ideal.span {ϖ}))]
    (haux : ∀ P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), P ≠ -P →
      ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    (hϖ : ‖(p : ℂ_[p])‖ ≤ ‖(ϖ : ℂ_[p])‖ ^ (p ^ 2 - 1)) (R : (cpCurve W p).toAffine.Point)
    (hR : p • R = 0) :
    ∃ T, (W.baseChange 𝓞_ℂ_[p]).formalPointHom (S := ℂ_[p]) _ haux T = R := by
  cases R with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    obtain ⟨-, hn, -⟩ := norm_tParam_of_torsion W hp2 hΔ hss h hR
    refine exists_formalPointHom_eq W h0 haux h (one_lt_norm_x W hΔ hss h hR) ?_
    have hq : p ^ 2 - 1 ≠ 0 := by have := one_lt_sq_sub_one (p := p); omega
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq).1 (hn ▸ hϖ)

/-- `norm_tParam_of_torsion` for points of `E(ℂ_p)`. -/
theorem norm_tParam_of_torsion' (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) {P : (W.baseChange ℂ_[p]).toAffine.Point}
    (hP : p • P = 0) (hP0 : P ≠ 0) :
    tParam P ≠ 0 ∧ ‖tParam P‖ ^ (p ^ 2 - 1) = ‖(p : ℂ_[p])‖ ∧
      ‖((coeff (p ^ 2) (pSeries W p) : ℤ) : ℂ_[p]) * tParam P ^ (p ^ 2 - 1) + p‖ ≤
        ‖(p : ℂ_[p])‖ * ‖tParam P‖ := by
  have key : ∀ (C : WeierstrassCurve ℂ_[p]), cpCurve W p = C → ∀ P : C.toAffine.Point,
      p • P = 0 → P ≠ 0 → tParam P ≠ 0 ∧ ‖tParam P‖ ^ (p ^ 2 - 1) = ‖(p : ℂ_[p])‖ ∧
        ‖((coeff (p ^ 2) (pSeries W p) : ℤ) : ℂ_[p]) * tParam P ^ (p ^ 2 - 1) + p‖ ≤
          ‖(p : ℂ_[p])‖ * ‖tParam P‖ := by
    intro C hC P hP hP0
    subst hC
    cases P with
    | zero => exact absurd rfl hP0
    | some x y h => exact norm_tParam_of_torsion W hp2 hΔ hss h hP
  exact key _ (cpCurve_eq W) P hP hP0

/-- **The formal group law on `E[p]`**: for `p`-torsion points of `E(ℂ_p)` and `ϖ` with
`‖p‖ ≤ ‖ϖ‖^{p²−1}`, `t(P + Q) ≡ t(P) + t(Q)` up to `‖ϖ‖²`. -/
theorem norm_tParam_add_sub_le_of_torsion (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    (hss : (W.baseChange (ZMod p)).IsSupersingular p) (h0 : ϖ ≠ 0) (h1 : ‖(ϖ : ℂ_[p])‖ < 1)
    (hϖ : ‖(p : ℂ_[p])‖ ≤ ‖(ϖ : ℂ_[p])‖ ^ (p ^ 2 - 1))
    {P Q : (W.baseChange ℂ_[p]).toAffine.Point} (hP : p • P = 0) (hQ : p • Q = 0) :
    ‖tParam (P + Q) - tParam P - tParam Q‖ ≤ ‖(ϖ : ℂ_[p])‖ ^ 2 := by
  have key : ∀ (C : WeierstrassCurve ℂ_[p]), cpCurve W p = C → ∀ P Q : C.toAffine.Point,
      p • P = 0 → p • Q = 0 → ‖tParam (P + Q) - tParam P - tParam Q‖ ≤ ‖(ϖ : ℂ_[p])‖ ^ 2 := by
    intro C hC P Q hP hQ
    subst hC
    have := isElliptic_cpCurve (p := p) W (fun h ↦ hΔ (h ▸ dvd_zero _))
    have : Fact (IsAdic (Ideal.span {ϖ})) := ⟨isAdic_span_singleton_cp h0 h1⟩
    have haux : ∀ P : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}), P ≠ -P →
        ∃ U : FormalGroupPoint (W.baseChange 𝓞_ℂ_[p]) (Ideal.span {ϖ}),
          U ≠ P ∧ U ≠ -P ∧ U ≠ -U := fun P _ ↦ formal_aux W hp2 h0 h1 P
    obtain ⟨T₁, rfl⟩ := exists_formalPointHom_eq_of_torsion W hp2 hΔ hss h0 haux hϖ P hP
    obtain ⟨T₂, rfl⟩ := exists_formalPointHom_eq_of_torsion W hp2 hΔ hss h0 haux hϖ Q hQ
    rw [← map_add]
    exact norm_tParam_add_sub_le W haux T₁ T₂
  exact key _ (cpCurve_eq W) P Q hP hQ

end param

end TauTrack.FontaineLaffaille
