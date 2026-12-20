/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.BipartiteRigidity

/-!
# Local length balance gives the column inequalities

Use the same even localization at every truncation. The key operation is
multiplication by p on a witness at depth h+1. Its image loses at most one
digit and belongs to the previous layer. This proves interlacing without
positing an inequality on any individual invariant factor.
-/

open TauTrack.KolyvaginDeep
noncomputable section
namespace TauTrack.Corners.InertTwists.Bipartite

variable {p k : ℕ} {c d : Fin k → ℕ} {x z : ZMod (p^k)}

def truncLen (c : Fin k → ℕ) (h : ℕ) := ∑ j, if j.val < h then c j else 0

theorem trunc_full (c : Fin k → ℕ) : truncLen c k = tailLen c 0 := by
  simp [truncLen,tailLen]

theorem trunc_step (c : Fin k → ℕ) (j : Fin k) :
    truncLen c (j.val+1) = truncLen c j.val + c j := by
  have step (i : Fin k) : (if i.val < j.val+1 then c i else 0) =
      (if i.val < j.val then c i else 0) + (if i = j then c i else 0) := by
    by_cases he : i = j
    · subst i; simp
    have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp only [he, ↓reduceIte, add_zero]
    split <;> split <;> first | rfl | omega
  simp only [truncLen,step,Finset.sum_add_distrib]
  simp

/-- Even and odd local images have complementary lengths b and a and a
common strict kernel. The local image of the odd free generator is y.
A maximal odd image decomposes into a multiple of y and a contribution
from the paired part, killed by its half-length power of p. -/
structure LocalEdge (p k : ℕ) (c d : Fin k → ℕ) (x z : ZMod (p^k)) where
  X : Type
  [group : AddCommGroup X]
  loc : X →+ ZMod (p^k)
  a : ℕ → ℕ
  b : ℕ → ℕ
  dual : ∀ h ≤ k, a h + b h = h
  strict : ∀ h ≤ k, ∃ n, 2 * truncLen c h = n + b h ∧ h + 2 * truncLen d h = n + a h
  max_image : ∀ h ≤ k, ∃ w, p^h • w = (0 : X) ∧ ordExp p (loc w) = b h
  image_le : ∀ h ≤ k, ∀ w, p^h • w = (0 : X) → ordExp p (loc w) ≤ b h
  y : ZMod (p^k)
  generator : ordExp p y ≤ a k
  split_image : ∃ (n : ℕ) (u : ZMod (p^k)), p^(tailLen d 0) • u = 0 ∧
    ordExp p (n • y + u) = a k
  law : ordExp p x = ordExp p (p ^ divExp p k z • y)

attribute [instance] LocalEdge.group

namespace LocalEdge
variable (e : LocalEdge p k c d x z)

theorem balance (h : ℕ) (hh : h ≤ k) : truncLen d h + e.b h = truncLen c h := by
  have := e.dual h hh
  obtain ⟨_,_,_⟩ := e.strict h hh
  omega

theorem full : tailLen d 0 + e.b k = tailLen c 0 := by
  simpa only [trunc_full] using e.balance k le_rfl

variable [Fact p.Prime]

include e in
theorem columns (j : Fin k) : d j ≤ c j ∧ c j ≤ d j + 1 := by
  have h0 := e.balance j.val j.isLt.le
  have h1 := e.balance (j.val+1) j.isLt
  rw [trunc_step,trunc_step] at h1
  obtain ⟨w,hw,ew⟩ := e.max_image j.val j.isLt.le
  obtain ⟨v,hv,ev⟩ := e.max_image (j.val+1) j.isLt
  have lo := e.image_le _ j.isLt w (by rw [pow_succ,mul_nsmul,hw,smul_zero])
  have hi := e.image_le _ j.isLt.le (p • v) (by rw [← mul_nsmul,← pow_succ',hv])
  have he := ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) (e.loc v)) 1
  rw [pow_one] at he
  rw [map_nsmul,he,ev] at hi
  rw [ew] at lo
  change e.b j.val ≤ e.b (j.val+1) at lo
  omega

theorem generator_loss :
    tailLen c 0 - tailLen d 0 ≤ divExp p k e.y ∧
    (tailLen c 0 < k → divExp p k e.y = tailLen c 0 - tailLen d 0) := by
  have ha := e.dual k le_rfl
  have hb := e.full
  have hy := e.generator
  unfold divExp
  refine ⟨by omega,fun hm => ?_⟩
  obtain ⟨n,u,hu,he⟩ := e.split_image
  let r := max (ordExp p e.y) (tailLen d 0)
  have hz : p^r • (n • e.y + u) = 0 := by
    rw [smul_add,smul_comm _ n, (pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) e.y) r).mpr (le_max_left _ _),
      smul_zero,zero_add]
    exact (pow_nsmul_eq_zero_iff_ordExp_le hu r).mpr
      ((ordExp_le_of_pow_nsmul hu).trans (le_max_right _ _))
  have le := ordExp_le_of_pow_nsmul hz
  unfold r at le
  omega

theorem free (h : ordExp p e.y = k) :
    tailLen c 0 ≤ tailLen d 0 ∧ ordExp p x = ordExp p z := by
  have ha := e.dual k le_rfl
  have hb := e.full
  have hy := e.generator
  refine ⟨by omega,?_⟩
  rw [e.law,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) e.y),h]
  have := ordExp_add_divExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) z)
  omega

end LocalEdge

/-- The only fresh-site requests are a full-order reading of one even
element and a full-order reading of the odd free generator. -/
def System.ofLocal {ι : Type} [DecidableEq ι] [Fact p.Prime]
    (col : Finset ι → Fin k → ℕ) (value : Finset ι → ZMod (p^k))
    (edge : ∀ s t, Even s.card → Adj s t → LocalEdge p k (col s) (col t) (value s) (value t))
    (even : ∀ s, ∀ hs : Even s.card, ∃ i, ∃ hi : i ∉ s,
      let e := edge s (insert i s) hs (.inl ⟨i,hi,rfl⟩)
      ∃ w, p^k • w = (0 : e.X) ∧ ordExp p (e.loc w) = row (col s) 0)
    (odd : ∀ t, Odd t.card → ∃ i, ∃ hi : i ∉ t, ∃ hs : Even (insert i t).card,
      ordExp p (edge _ _ hs (.inr ⟨i,hi,rfl⟩)).y = k)
    (R : Residual (fun s => tailLen (col s) 0 = 0)) : System ι p k where
  col := col
  value := value
  interlace s t hs h := (edge s t hs h).columns
  detect s hs := by
    obtain ⟨i,hi,w,hw,hv⟩ := even s hs
    let e := edge s (insert i s) hs (.inl ⟨i,hi,rfl⟩)
    have le := e.image_le k le_rfl w hw
    refine ⟨i,hi,?_⟩
    rw [← hv]
    exact (Nat.add_le_add_left le _).trans e.full.le
  free t ht := by
    obtain ⟨i,hi,hs,hy⟩ := odd t ht
    exact ⟨i,hi,(edge _ _ hs (.inr ⟨i,hi,rfl⟩)).free hy⟩
  residual := R
  reciprocity s t hs h := by
    let e := edge s t hs h
    exact ⟨e.y,e.generator_loss.1,e.generator_loss.2,e.law⟩

end TauTrack.Corners.InertTwists.Bipartite
