/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.BipartiteModel
import TauTrack.Corners.InertTwists.BipartiteMatching

/-!
# Exactly what nonemptiness of a bare Layer asserts

Under the nonzero half-amplitude hypothesis the existential quantifier
over abstract systems adds nothing to the paired Selmer upper bound.
When the half-amplitude vanishes even the bound disappears.
-/

open WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped Classical
noncomputable section
namespace TauTrack.Corners.InertTwists.Bipartite

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ} {p : ℕ} [hp : Fact p.Prime]

def Shape (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) (p : ℕ)
    (c : Fin (precision A p) → ℕ) : Prop :=
  Nonempty (W.selmerGroup (placeEmb (K := ℚ)) (testOrder (predicted A) p) ≃+ Paired p c)

theorem layer_nonempty :
    Nonempty (Layer W A p) ↔ ∃ c, Shape W A p c ∧
      (A/2 = 0 ∨ tailLen c 0 ≤ (A/2).natAbs.factorization p) := by
  constructor
  · rintro ⟨L⟩
    refine ⟨L.D.col ∅,⟨L.paired⟩,or_iff_not_imp_left.mpr fun hb => ?_⟩
    obtain ⟨u,hu,he⟩ := L.root
    have hl : (A/2).natAbs.factorization p < precision A p := by
      rw [precision,predicted_valuation]; omega
    have h : L.D.depth ∅ = (A/2).natAbs.factorization p := by
      rw [System.depth,he,divExp,ordExp_smul_eq_of_isUnit hu]
      exact (depth_cast hb).trans (min_eq_right hl.le)
    have hm := (L.D.visible (h.trans_lt hl)).1
    change L.D.mass ∅ ≤ _
    omega
  rintro ⟨c,⟨e⟩,ha⟩
  let k := precision A p
  let δ := if A/2 = 0 then k else (A/2).natAbs.factorization p - tailLen c 0
  let b : ZMod (p^k) := ((A/2 : ℤ) : ZMod (p^k))
  have hb : divExp p k b = min k (δ + tailLen c 0) := by
    by_cases h : A/2 = 0
    · have hz : b = 0 := by simp [b,h]
      rw [hz,divExp,ordExp,addOrderOf_zero]
      simp [δ,h]
    rw [show divExp p k b = _ from depth_cast (k := k) (p := p) h]
    simp only [δ,ite_eq_right h]
    rw [Nat.sub_add_cancel (ha.resolve_left h)]
  refine ⟨{ Site := ℕ
            D := Model.system c δ b hb
            root := ⟨1,isUnit_one,?_⟩
            paired := ?_ }⟩
  · rw [one_smul]
    change Model.reading c δ b ∅ = b
    simp [Model.reading]
  · change _ ≃+ Paired p (Model.cols c ∅)
    rw [Model.cols_empty]
    exact e

theorem layer_nonempty_iff (hb : A/2 ≠ 0) :
    Nonempty (Layer W A p) ↔
      ∃ c, Shape W A p c ∧ tailLen c 0 ≤ (A/2).natAbs.factorization p := by
  simp only [layer_nonempty,hb,false_or]

theorem layer_zero (hb : A/2 = 0) :
    Nonempty (Layer W A p) ↔ ∃ c, Shape W A p c := by
  simp only [layer_nonempty,hb,true_or,and_true]

end TauTrack.Corners.InertTwists.Bipartite
