/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.BipartiteRoot

/-!
# A zero initial scalar and the even rank ladder

At a fixed positive precision k use the common core depth from rigidity.
The root may vanish. A free summand of rank 2r contributes r rows of
length k. After 2r sites the paired torsion profile is visible provided
its half-length plus the core depth is less than k.
-/

open TauTrack.KolyvaginDeep
noncomputable section
namespace TauTrack.Corners.InertTwists.Bipartite

variable {ι : Type} [DecidableEq ι] {p k : ℕ} [hp : Fact p.Prime]

def withFree (r : ℕ) (c : Fin k → ℕ) (j : Fin k) := r + c j

theorem free_row (r : ℕ) (c : Fin k → ℕ) {a : ℕ} (h : a < r) :
    row (withFree r c) a = k := by
  have he (j : Fin k) : a < withFree r c j := h.trans_le (Nat.le_add_right _ _)
  simp [row,he]

theorem free_tail (r : ℕ) (c : Fin k → ℕ) (a : ℕ) :
    tailLen (withFree r c) (r+a) = tailLen c a := by
  unfold tailLen withFree
  exact Finset.sum_congr rfl fun j _ => by omega

theorem depth_zero_iff (x : ZMod (p^k)) : divExp p k x = k ↔ x = 0 := by
  have hx := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) x
  have := ordExp_add_divExp hx
  rw [← ordExp_eq_zero_iff hx]
  omega

namespace System
variable (D : System ι p k)

/-- The core depth is computed at any even core even when the root is zero. -/
def coreDepth := D.depth (Classical.choose D.core_exists)

theorem formula (hk : 0 < k) (s : Finset ι) :
    D.depth s = min k (D.coreDepth + D.mass s) := by
  obtain ⟨δ,hδ,_,hv⟩ := D.rigidity hk
  have eq : D.coreDepth = δ := by
    rw [coreDepth,hv,(Classical.choose_spec D.core_exists).1,add_zero,min_eq_right hδ]
  rw [eq,hv]

/-- Two-sided minimum formula with clipping at k, including zero roots. -/
theorem clipped_minimum (hk : 0 < k) (r : ℕ) :
    let d := min k (D.coreDepth + tailLen (D.col ∅) r)
    (∀ s : Finset ι, s.card ≤ 2*r → d ≤ D.depth s) ∧
      ∃ s : Finset ι, s.card = 2*r ∧ D.depth s = d := by
  constructor
  · intro s hs
    rw [D.formula hk]
    apply min_le_min le_rfl
    apply Nat.add_le_add_left
    unfold mass tailLen
    exact Finset.sum_le_sum fun j _ => by have := D.interlace_all s j; omega
  obtain ⟨s,_,_,hs,hc⟩ := D.extend (s := ∅) (by simp) r
  have hm : D.mass s = tailLen (D.col ∅) r := by simp [mass,tailLen,hc]
  exact ⟨s,by simpa using hs,by rw [D.formula hk,hm]⟩

/-- Two sites per free pair, then exactly the finite rows. -/
theorem after_free {r : ℕ} {c : Fin k → ℕ} (hc : D.col ∅ = withFree r c)
    (hv : D.coreDepth + tailLen c 0 < k) (a : ℕ) :
    let d := D.coreDepth + tailLen c a
    (∀ s : Finset ι, s.card ≤ 2*(r+a) → d ≤ D.depth s) ∧
      ∃ s : Finset ι, s.card = 2*(r+a) ∧ D.depth s = d := by
  have hm := D.clipped_minimum (by omega) (r+a)
  have hl := tail_mono c a
  rw [hc,free_tail,min_eq_right (by omega : D.coreDepth + tailLen c a ≤ k)] at hm
  exact hm

/-- The first *nonzero definite* coefficient. A unit needs more. -/
theorem first_nonzero {r : ℕ} {c : Fin k → ℕ} (hc : D.col ∅ = withFree r c)
    (hv : D.coreDepth + tailLen c 0 < k) :
    IsLeast {n | ∃ s : Finset ι, Even s.card ∧ s.card = n ∧ D.value s ≠ 0} (2*r) := by
  constructor
  · obtain ⟨s,hs,he⟩ := (D.after_free hc hv 0).2
    rw [add_zero] at hs
    refine ⟨s,by rw [hs]; exact even_two_mul _,hs,fun hz => ?_⟩
    have hh : D.depth s = k := (depth_zero_iff _).mpr hz
    omega
  rintro n ⟨s,⟨a,ha⟩,rfl,hs⟩
  by_contra! hlt
  have hr : a < r := by omega
  have hl := (D.clipped_minimum (by omega) a).1 s (by omega)
  have he := peel (withFree r c) a
  rw [free_row _ _ hr] at he
  rw [hc] at hl
  apply hs
  apply (depth_zero_iff _).mp
  change D.depth s = k
  have hu : D.depth s ≤ k := divExp_le _ _ _
  omega

end System
end TauTrack.Corners.InertTwists.Bipartite
