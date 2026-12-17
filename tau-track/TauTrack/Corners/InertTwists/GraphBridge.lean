/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HodgeRho.GraphDivisors
import TauTrack.Corners.InertTwists.TwistDescent

/-!
# The two Gaussian graphs and the dual descent model at two

Write H = [E × 0] + [0 × E], K = classD4 for the CM product at i. In the plane
with integral coordinates H and K, the two graph classes Γᵢ and Γ₋ᵢ have
coordinates (1,1) and (1,−1). Their lattice M has index two. The maps
`graphs` and `reduce` give free coordinates on M and on M/2M respectively.
Reducing the embedded lattice in the ambient plane instead loses the diagonal.

For the actual short model B of TwistDescent, D = −q and P = u² + 64,
the two roots D(u ± 8i) of the quadratic factor give a basis of B[2].
`lattice_comparison` identifies the reduction of M with this group over any
characteristic-zero extension of ℚ containing i. The Galois action on the
left is the class action of S75, and on the right it is the action on points.
Their common permutation depends on i alone. The identification uses a choice
of i, matching Γᵢ to (D(u + 8i),0).

At two the augmentation has no invariant section under complex conjugation.
Away from two, the graph coordinates split into a fixed line and a sign line.
This comparison concerns finite modules and gives no comparison of local
Selmer conditions. See S75/TateGaussEtale, HodgeRho/GraphDivisors (Weil and
Lang on graph classes), and Silverman, The Arithmetic of Elliptic Curves,
III.2 and X.4 for the group law and descent.
-/

noncomputable section

open TauCeti.Hodge WeierstrassCurve WeierstrassCurve.Affine
open TauTrack.S43 TauTrack.S51 TauTrack.S75 TauTrack.HodgeRho.GraphDivisors
open TauTrack.IsogenyBSD

namespace TauTrack.Corners.InertTwists.GraphBridge

/-- The integral plane spanned by H and D₄, in that order. -/
def plane (z : ℤ × ℤ) : StandardWeightOne.Lattice (Fin 3) :=
  z.1 • (classEx0 + class0xE) + z.2 • classD4

theorem plane_injective : Function.Injective plane := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have h1 := congrFun h (.inl 1)
  have h2 := congrFun h (.inl 0)
  simp only [plane, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show (classEx0 + class0xE) (.inl 1) = 1 by decide,
    show (classEx0 + class0xE) (.inl 0) = 0 by decide,
    show classD4 (.inl 1) = 0 by decide, show classD4 (.inl 0) = -1 by decide] at h1 h2
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

/-- Integral graph coordinates inside the plane. -/
def pair : ℤ × ℤ →+ ℤ × ℤ where
  toFun z := (z.1 + z.2, z.1 - z.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> ring

def graphs (z : ℤ × ℤ) := plane (pair z)

theorem graphs_formula (z : ℤ × ℤ) :
    graphs z = z.1 • classGraphI + z.2 • conjClass classGraphI := by
  simp only [graphs, plane, pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, classD4,
    S75.conjClass_classGraphI]
  module

theorem graphs_injective : Function.Injective graphs := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have h' := plane_injective h
  change (x + y, x - y) = (x' + y', x' - y') at h'
  simp only [Prod.mk.injEq] at *
  omega

/-- The obstruction to integral graph coordinates in the ambient plane. -/
def parity : ℤ × ℤ →+ ZMod 2 where
  toFun z := z.1 - z.2
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem pair_range : pair.range = parity.ker := by
  ext ⟨x,y⟩
  rw [AddMonoidHom.mem_ker]
  change (∃ z : ℤ × ℤ, (z.1 + z.2, z.1 - z.2) = (x,y)) ↔ (x : ZMod 2) - y = 0
  rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num only [Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    simp only [Prod.mk.injEq] at h
    omega
  · intro h
    refine ⟨((x+y)/2,(x-y)/2), ?_⟩
    simp only [Prod.mk.injEq]
    omega

theorem graph_index : pair.range.index = 2 := by
  have hr : parity.range = ⊤ := by
    apply AddMonoidHom.range_eq_top.mpr
    intro a
    obtain ⟨x,hx⟩ := ZMod.intCast_surjective a
    exact ⟨(x,0), by simpa [parity] using hx⟩
  rw [pair_range, AddSubgroup.index_ker, hr, AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]

variable {L : Type*} [Field L] [Algebra ℚ L] [CharZero L]
  {ι : L} (hi : ι ^ 2 = -1) (u : ℤ) (q : ℕ) [Fact q.Prime]

abbrev target (u : ℤ) (q : ℕ) := twoIsogenyTarget (lhsA u q) (lhsB q)

local instance : (target u q).IsElliptic :=
  isElliptic_twoIsogenyTarget (lhsB_ne q) (disc_ne u q)

abbrev curve (u : ℤ) (q : ℕ) (L : Type*) [Field L] [Algebra ℚ L] :=
  ((target u q).baseChange L).toAffine

def root (u : ℤ) (q : ℕ) (ι : L) : L := -(q : L) * (u + 8 * ι)

theorem ns_root (hi : ι ^ 2 = -1) :
    (curve u q L).Nonsingular (root u q ι) 0 := by
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
  simp [curve, target, twoIsogenyTarget, lhsA, lhsB, twoTorsionCurveQ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, root]
  linear_combination 64 * (q : L)^3 * ((u : L) + 8 * ι) * hi

theorem ns_zero : (curve u q L).Nonsingular 0 0 := by
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
  simp [curve, target, twoIsogenyTarget, twoTorsionCurveQ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map]

def pt (hi : ι ^ 2 = -1) := Point.some _ _ (ns_root u q hi)

/-- The point (0,0), the sum of the two marked points. -/
def originRoot (L : Type*) [Field L] [Algebra ℚ L] [CharZero L] := Point.some _ _ (ns_zero (L := L) u q)

omit [Algebra ℚ L] in
theorem roots_ne (hi : ι ^ 2 = -1) : root u q ι ≠ root u q (-ι) := by
  have hn : ι ≠ 0 := by rintro rfl; norm_num at hi
  have hq : (q : L) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime q).ne_zero
  intro h
  unfold root at h
  apply mul_ne_zero hq hn
  linear_combination -1/16 * h

omit [Algebra ℚ L] [CharZero L] in
theorem neg_sq_one (hi : ι ^ 2 = -1) : (-ι)^2 = -1 := by rw [neg_sq,hi]

variable [DecidableEq L]

theorem sum_roots (hi : ι ^ 2 = -1) :
    pt u q hi + pt u q (neg_sq_one hi) = originRoot u q L := by
  rw [pt, pt, originRoot, Point.add_of_X_ne (roots_ne u q hi), Point.some.injEq,
    Affine.slope_of_X_ne (roots_ne u q hi), sub_self, zero_div]
  simp [curve, target, twoIsogenyTarget, twoTorsionCurveQ, lhsA, lhsB, root,
    WeierstrassCurve.baseChange, WeierstrassCurve.map,
    Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
  ring

theorem double_pt (hi : ι ^ 2 = -1) : 2 • pt u q hi = 0 := by
  rw [two_nsmul, pt, Point.some_add_self_eq_zero_iff]
  simp [Affine.evalEval_polynomialY, curve, target, twoIsogenyTarget, twoTorsionCurveQ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map]


/-- Integral graph coordinates reduced *before* passage to the ambient plane. -/
abbrev Bits := ZMod 2 × ZMod 2

abbrev tors (u : ℤ) (q : ℕ) (L : Type*) [Field L] [Algebra ℚ L] [DecidableEq L] :=
  (nsmulAddMonoidHom (α := (curve u q L).Point) 2).ker

private def bit (P : (curve u q L).Point) (h : 2 • P = 0) :
    ZMod 2 →+ (curve u q L).Point where
  toFun x := if x = 0 then 0 else P
  map_zero' := by simp
  map_add' x y := by
    rw [two_nsmul] at h
    have bits (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide
    rcases bits x with rfl|rfl <;> rcases bits y with rfl|rfl <;>
      simp [h, show (1 : ZMod 2) + 1 = 0 by decide]

def realize (hi : ι ^ 2 = -1) : Bits →+ (curve u q L).Point :=
  (bit u q (pt u q hi) (double_pt u q hi)).coprod
    (bit u q (pt u q (neg_sq_one hi)) (double_pt u q (neg_sq_one hi)))

theorem cases_bits (z : Bits) :
    z = 0 ∨ z = (1,0) ∨ z = (0,1) ∨ z = (1,1) := by revert z; decide

theorem realize_first (hi : ι ^ 2 = -1) : realize u q hi (1,0) = pt u q hi := by
  simp [realize,bit]

theorem realize_second (hi : ι ^ 2 = -1) :
    realize u q hi (0,1) = pt u q (neg_sq_one hi) := by
  simp [realize,bit]

theorem realize_diag (hi : ι ^ 2 = -1) : realize u q hi (1,1) = originRoot u q L := by
  simpa [realize,bit] using sum_roots u q hi

theorem injective_realize (hi : ι ^ 2 = -1) : Function.Injective (realize u q hi) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro z hz
  rw [AddMonoidHom.mem_ker] at hz
  rcases cases_bits z with rfl | rfl | rfl | rfl
  · rfl
  · rw [realize_first] at hz
    exact (Point.some_ne_zero _ hz).elim
  · rw [realize_second] at hz
    exact (Point.some_ne_zero _ hz).elim
  · rw [realize_diag] at hz
    exact (Point.some_ne_zero _ hz).elim

theorem range_realize (hi : ι ^ 2 = -1) : (realize u q hi).range = tors u q L := by
  ext P
  rw [tors, AddMonoidHom.mem_ker]
  change (∃ z, realize u q hi z = P) ↔ 2 • P = 0
  constructor
  · rintro ⟨z,rfl⟩
    rw [← map_nsmul, show 2 • z = 0 from (by revert z; decide), map_zero]
  · intro h2
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hns =>
      rw [two_nsmul, Point.some_add_self_eq_zero_iff] at h2
      have hy : y = 0 := by
        simp [Affine.evalEval_polynomialY, curve, target, twoIsogenyTarget, twoTorsionCurveQ,
          WeierstrassCurve.baseChange, WeierstrassCurve.map] at h2
        exact h2
      subst y
      have he := hns.1
      rw [Affine.equation_iff] at he
      simp [curve, target, twoIsogenyTarget, twoTorsionCurveQ, lhsA, lhsB,
          WeierstrassCurve.baseChange, WeierstrassCurve.map] at he
      have hf : x * ((x - root u q ι) * (x - root u q (-ι))) = 0 := by
        unfold root
        linear_combination -he - 64 * x * (q : L)^2 * hi
      rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hf
      rcases hf with rfl|rfl|rfl
      · exact ⟨(1,1), realize_diag u q hi⟩
      · exact ⟨(1,0), realize_first u q hi⟩
      · exact ⟨(0,1), realize_second u q hi⟩

/-- The two integral graph generators descend to an additive basis of the full
group of points killed by two. -/
def graphEquiv (hi : ι ^ 2 = -1) : Bits ≃+ tors u q L :=
  AddEquiv.ofBijective
    ((realize u q hi).codRestrict (tors u q L) (fun z ↦ by
      rw [← range_realize u q hi]
      exact ⟨z,rfl⟩))
    (by
      constructor
      · exact fun _ _ h ↦ injective_realize u q hi (congrArg Subtype.val h)
      · rintro ⟨P,hP⟩
        rw [← range_realize u q hi] at hP
        obtain ⟨z,rfl⟩ := hP
        exact ⟨z,rfl⟩)

def reduce : ℤ × ℤ →+ Bits where
  toFun z := (z.1,z.2)
  map_zero' := by simp
  map_add' x y := by simp

theorem reduce_surjective : Function.Surjective reduce := by
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(a,b),rfl⟩

/-- Thus Bits is the reduction of the graph lattice itself. -/
theorem reduce_kernel (z : ℤ × ℤ) :
    reduce z = 0 ↔ ∃ w : ℤ × ℤ, graphs z = (2 : ℤ) • graphs w := by
  have h (w : ℤ × ℤ) : graphs ((2 : ℤ) • w) = (2 : ℤ) • graphs w := by
    rw [graphs_formula, graphs_formula]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul]
  simp_rw [← h, graphs_injective.eq_iff]
  change ((z.1 : ZMod 2), (z.2 : ZMod 2)) = (0,0) ↔ _
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b), Prod.ext (by simpa using ha) (by simpa using hb)⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    simp

theorem ambient_collapse :
    reduce (pair (1,0)) = reduce (pair (0,1)) ∧ reduce (1,0) ≠ reduce (0,1) := by
  decide +kernel

/-- Permutation on the two marked graphs, or on the two marked roots. -/
def act (σ : L ≃ₐ[ℚ] L) (ι : L) {R : Type*} (z : R × R) :=
  if σ ι = ι then z else z.swap

omit [CharZero L] in
theorem graph_action (σ : L ≃ₐ[ℚ] L) (ι : L) (z : ℤ × ℤ) :
    galClass σ ι (graphs z) = graphs (act σ ι z) := by
  by_cases h : σ ι = ι
  · simp [galClass, act, h]
  rw [galClass, act, ite_eq_right h, ite_eq_right h]
  change conjClass ((z.1 + z.2) • (classEx0 + class0xE) + (z.1 - z.2) • classD4) =
    (z.2 + z.1) • (classEx0 + class0xE) + (z.2 - z.1) • classD4
  rw [map_add, map_smul, map_smul, map_add, S75.conjClass_classEx0,
    S75.conjClass_class0xE, conjClass_classD4]
  module

omit [CharZero L] in
theorem reduce_action (σ : L ≃ₐ[ℚ] L) (ι : L) (z : ℤ × ℤ) :
    reduce (act σ ι z) = act σ ι (reduce z) := by
  unfold act
  split <;> rfl

/-- Genuine Galois action on points, via base change of the rational model. -/
def actPoint (σ : L ≃ₐ[ℚ] L) : (curve u q L).Point →+ (curve u q L).Point :=
  Point.map (W' := (target u q).toAffine) σ.toAlgHom

theorem map_root (hi : ι ^ 2 = -1) (σ : L ≃ₐ[ℚ] L) {κ : L} (hk : κ ^ 2 = -1)
    (he : σ ι = κ) : actPoint u q σ (pt u q hi) = pt u q hk := by
  rw [actPoint, pt, pt, Point.map_some, Point.some.injEq]
  simp [root, he, map_ofNat]

theorem graphEquiv_equivariant (hi : ι ^ 2 = -1) (σ : L ≃ₐ[ℚ] L) (z : Bits) :
    actPoint u q σ (graphEquiv u q hi z).val = (graphEquiv u q hi (act σ ι z)).val := by
  change actPoint u q σ (realize u q hi z) = realize u q hi (act σ ι z)
  have h0 : actPoint u q σ (originRoot u q L) = originRoot u q L := by
    rw [actPoint, originRoot, Point.map_some, Point.some.injEq]
    simp
  unfold act
  split
  next h =>
    rcases cases_bits z with rfl|rfl|rfl|rfl
    · simp
    · rw [realize_first, map_root u q hi σ hi h]
    · rw [realize_second, map_root u q _ σ (neg_sq_one hi) (by rw [map_neg,h])]
    · rw [realize_diag, h0]
  next h =>
    have he : σ ι = -ι := by
      have heq : (σ ι)^2 = ι^2 := by rw [← map_pow,hi,map_neg,map_one]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_left h
    rcases cases_bits z with rfl|rfl|rfl|rfl
    · simp
    · rw [Prod.swap_prod_mk, realize_first, realize_second, map_root u q hi σ _ he]
    · rw [Prod.swap_prod_mk, realize_first, realize_second,
        map_root u q _ σ hi (by rw [map_neg,he,neg_neg])]
    · rw [Prod.swap_prod_mk, realize_diag, h0]

omit [CharZero L] in
/-- No invariant lift of 1 along the augmentation to the trivial module.
The kernel of the augmentation is the diagonal. -/
theorem nonsplit (σ : L ≃ₐ[ℚ] L) (ι : L) (hσ : σ ι ≠ ι) :
    ¬ ∃ z : Bits, z.1 + z.2 = 1 ∧ act σ ι z = z := by
  simp only [act, ite_eq_right hσ]
  decide

/-- The involution is genuinely attained, taking L = ℂ. -/
theorem nonsplit_complex :
    ¬ ∃ z : Bits, z.1 + z.2 = 1 ∧ act (Complex.conjAe.restrictScalars ℚ) Complex.I z = z := by
  apply nonsplit
  change (starRingEnd ℂ) Complex.I ≠ Complex.I
  rw [Complex.conj_I]
  exact fun h ↦ Complex.I_ne_zero (by linear_combination -1/2 * h)

/-- In the free coordinates of `graphs`, this is the comparison from M to B[2]. -/
def compareGraph (hi : ι ^ 2 = -1) : (ℤ × ℤ) →+ tors u q L :=
  (graphEquiv u q hi).toAddMonoidHom.comp reduce

/-- Surjection with kernel 2M, equivariant under the class action and point action. -/
theorem lattice_comparison (hi : ι ^ 2 = -1) :
    Function.Surjective (compareGraph u q hi) ∧
    (∀ z, compareGraph u q hi z = 0 ↔ ∃ w, graphs z = (2 : ℤ) • graphs w) ∧
    ∀ (σ : L ≃ₐ[ℚ] L) (z : ℤ × ℤ),
      galClass σ ι (graphs z) = graphs (act σ ι z) ∧
      actPoint u q σ (compareGraph u q hi z).val = (compareGraph u q hi (act σ ι z)).val := by
  refine ⟨(graphEquiv u q hi).surjective.comp reduce_surjective, ?_, ?_⟩
  · intro z
    change graphEquiv u q hi (reduce z) = 0 ↔ _
    rw [← map_zero (graphEquiv u q hi), (graphEquiv u q hi).injective.eq_iff, reduce_kernel]
  · intro σ z
    refine ⟨graph_action σ ι z, ?_⟩
    change actPoint u q σ (graphEquiv u q hi (reduce z)).val =
      (graphEquiv u q hi (reduce (act σ ι z))).val
    rw [reduce_action, graphEquiv_equivariant]

/-- The graph change of basis is invertible over any field of characteristic other
than two. The index defect is confined to the prime two. -/
def oddChange (K : Type*) [Field K] [NeZero (2 : K)] : (K × K) ≃ₗ[K] (K × K) where
  toFun z := (z.1 + z.2, z.1 - z.2)
  invFun z := ((z.1 + z.2)/2, (z.1 - z.2)/2)
  left_inv z := by
    have := NeZero.ne (2 : K)
    ext <;> dsimp <;> field_simp <;> ring
  right_inv z := by
    have := NeZero.ne (2 : K)
    ext <;> dsimp <;> field_simp <;> ring
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

theorem oddChange_swap (K : Type*) [Field K] [NeZero (2 : K)] (z : K × K) :
    oddChange K z.swap = ((oddChange K z).1, -(oddChange K z).2) := by
  ext <;> simp [oddChange]
  ring

end TauTrack.Corners.InertTwists.GraphBridge
