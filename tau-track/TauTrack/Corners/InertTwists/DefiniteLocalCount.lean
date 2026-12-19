/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteLocalTower
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Topology.ClopenBox

open WeierstrassCurve TauCeti TauCeti.ContCohomology NumberField
open TopologicalSpace Topology TauTrack.Kolyvagin TauTrack.KolyvaginDeep

/-!
# One signed family detecting all modified Selmer groups

Embed G_K into the countable product of copies of the discrete separable
closure by evaluation. Compactness gives an embedding, hence there are only
countably many clopen subsets. A continuous cocycle with finite coefficients
is determined by finitely many such fibres. The countable allocation of
DefiniteLocalTower can therefore be made before any support is chosen.
-/

namespace TauTrack.Corners.InertTwists.Definite
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve ℚ} [E.IsElliptic] {n : ℕ} [NeZero n]

set_option maxHeartbeats 500000 in
theorem global_countable : Countable (Global K E n) := by
  classical
  let L := SeparableClosure K
  let G := AbsoluteGaloisGroup K
  let M := (E⁄K).TorsionCoeff n
  have cA (F : Type) [Field F] (R : Type) [Field R] [Algebra R F] [Countable R]
      [Algebra.IsAlgebraic R F] : Countable F := by
    have h := Algebraic.countable R F
    have he : {x : F | IsAlgebraic R x} = Set.univ :=
      Set.eq_univ_of_forall (Algebra.IsAlgebraic.isAlgebraic)
    rwa [he,Set.countable_univ_iff] at h
  have : Countable K := @cA K _ ℚ _ _ (by clear cA; infer_instance) _
  have : Countable L := cA L K
  clear cA
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  let f : G → (L → L) := fun g x => g x
  have h : Continuous f := continuous_pi fun x =>
    (Algebra.IsIntegral.isIntegral (R := K) x).isLocallyConstant_apply.continuous
  have hi : Function.Injective f := fun u v e => AlgEquiv.ext (congrFun e)
  have : SecondCountableTopology G := (h.isClosedEmbedding hi).isEmbedding.secondCountableTopology
  have : Countable (Clopens G) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let a : Z1 G M → M → Clopens G := fun z m =>
    ⟨z.val ⁻¹' {m},(isClopen_discrete _).preimage (show Continuous z.val from z.property.1)⟩
  have hia : Function.Injective a := by
    intro x y he
    apply Subtype.ext
    funext g
    have hy : g ∈ a y (x.val g) := by rw [← he]; exact rfl
    exact Eq.symm (show y.val g = x.val g from hy)
  have : Countable (Z1 G M) := Function.Injective.countable hia
  exact Function.Surjective.countable (QuotientAddGroup.mk_surjective (s := (B1 G M).addSubgroupOf (Z1 G M)))

variable [IsGalois ℚ K] [IsTotallyComplex K] {N q p k : ℕ} [hp : Fact p.Prime]

theorem detect_all {C : WeierstrassCurve ℤ} [(C⁄ℚ).IsElliptic]
    (hK : Module.finrank ℚ K = 2) (hd : NumberField.discr K = -(q:ℤ))
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hρ : RhoBarSurjective (C⁄ℚ) p)
    (hN : N ≠ 0) (hq : q ≠ 0) (hΔ : C.Δ ≠ 0) :
    ∃ (ε : ℕ → ℤ) (L : ∀ l : Site (C⁄ℚ) N q p k ε, Lines K l),
      ∀ x : Global K (C⁄ℚ) (p^k), ∀ bound : ℕ, ∃ l, bound < l.val ∧
        ordExp p (projection (L l) x) = ordExp p x := by
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : Countable (Global K (C⁄ℚ) (p^k)) := global_countable
  obtain ⟨x,hx⟩ := exists_surjective_nat (Global K (C⁄ℚ) (p^k))
  obtain ⟨ε,L,hL⟩ := detect_sequence hK hd hp2 hk hρ hN hq hΔ x
  refine ⟨ε,L,fun y b => ?_⟩
  obtain ⟨n,rfl⟩ := hx y
  exact hL n b

open scoped Classical in
theorem detect_modified {C : WeierstrassCurve ℤ} [(C⁄ℚ).IsElliptic]
    (hK : Module.finrank ℚ K = 2) (hd : NumberField.discr K = -(q:ℤ))
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (hρ : RhoBarSurjective (C⁄ℚ) p)
    (hN : N ≠ 0) (hq : q ≠ 0) (hΔ : C.Δ ≠ 0) :
    ∃ (ε : ℕ → ℤ) (L : ∀ l : Site (C⁄ℚ) N q p k ε, Lines K l),
      ∀ s, ∀ x ∈ modified L s, ∃ l ∉ s, ∀ m : ℕ, p^m • x ∈ ordinary L l ↔ p^m • x = 0 := by
  obtain ⟨ε,L,hL⟩ := detect_all hK hd hp2 hk hρ hN hq hΔ
  refine ⟨ε,L,fun s x _ => ?_⟩
  obtain ⟨l,hl,h⟩ := hL x (s.sup Subtype.val)
  refine ⟨l,fun he => (not_le.mpr hl) (Finset.le_sup he),fun m => ?_⟩
  change projection (L l) (p^m • x) = 0 ↔ _
  rw [map_nsmul,pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) _),h,
    pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) _)]

end TauTrack.Corners.InertTwists.Definite
