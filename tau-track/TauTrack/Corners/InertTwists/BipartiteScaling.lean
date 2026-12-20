/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.BipartiteProfile

/-!
# What the local identities cannot fix

The homogeneous local laws survive multiplication of every coefficient
by the same power of p. The successive differences are unchanged as long
as the bottom remains visible. The normalized Gross root, in contrast,
is an extra condition sensitive to this rescaling.
-/

open TauTrack.KolyvaginDeep
noncomputable section
namespace TauTrack.Corners.InertTwists.Bipartite.System

variable {ι : Type} [DecidableEq ι] {p k : ℕ} [Fact p.Prime] (D : System ι p k)

private theorem shift_ord (x : ZMod (p^k)) (a : ℕ) :
    ordExp p (p^a • x) = ordExp p x - a :=
  ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) x) a

def scale (a : ℕ) : System ι p k where
  col := D.col
  value s := p^a • D.value s
  interlace := D.interlace
  detect := D.detect
  residual := D.residual
  free t ht := by
    obtain ⟨i,hi,hc,hv⟩ := D.free t ht
    exact ⟨i,hi,hc,by rw [shift_ord,shift_ord,hv]⟩
  reciprocity s t hs e := by
    obtain ⟨y,hb,he,hl⟩ := D.reciprocity s t hs e
    refine ⟨y,hb,he,?_⟩
    have ht := ordExp_le_zmod (p := p) (N := k) (D.value t)
    have hy := ordExp_le_zmod (p := p) (N := k) y
    rw [shift_ord] at hl
    rw [shift_ord,hl,shift_ord]
    unfold divExp
    rw [shift_ord]
    omega

theorem depth_scale (a : ℕ) (s : Finset ι) :
    (D.scale a).depth s = min k (D.depth s + a) := by
  change k - ordExp p (p^a • D.value s) = min k (k - ordExp p (D.value s) + a)
  have := ordExp_le_zmod (p := p) (N := k) (D.value s)
  rw [shift_ord]
  omega

theorem no_unit_scale {a : ℕ} (hk : 0 < k) (ha : 0 < a) : ¬ (D.scale a).Primitive := by
  rintro ⟨s,_,hu⟩
  have he : (D.scale a).depth s = 0 := (unit_iff _).mp hu
  rw [depth_scale] at he
  omega

theorem scale_profile {a : ℕ} (h : D.depth ∅ + a < k) :
    (D.scale a).defect = D.defect + a ∧
    ∀ r, (D.scale a).minimumAt r = D.minimumAt r + a := by
  have hh := (D.visible (by omega)).1
  have hd : (D.scale a).defect = D.defect + a := by
    change (D.scale a).depth ∅ - D.mass ∅ = _
    rw [depth_scale]
    omega
  refine ⟨hd,fun r => ?_⟩
  rw [minimumAt,minimumAt,hd,add_right_comm]
  rfl

end TauTrack.Corners.InertTwists.Bipartite.System
