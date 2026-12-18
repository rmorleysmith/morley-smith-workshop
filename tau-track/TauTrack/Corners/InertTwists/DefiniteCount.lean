/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteSystem

/-!
# Counting the actual modified group from parity at the root

No decomposition, target order or bound is required here. If every jump
in the lengths of the torsion layers at the empty support is even, taking
half of each jump loses no information.
-/

open NumberField WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField Classical
noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

open Bipartite

variable {p k : ℕ} [hp : Fact p.Prime]

def sizeAt (p : ℕ) (G : Type*) [AddCommGroup G] (j : ℕ) :=
  lenExp p (AddSubgroup.torsionBy G (p^j))

def PairedJumps (p k : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  ∀ j < k, Even (sizeAt p G (j+1) - sizeAt p G j)

theorem count_jumps (G : Type*) [AddCommGroup G] [Finite G]
    (hk : ∀ x : G, p^k • x = 0) (he : PairedJumps p k G) :
    Nat.card G = p^(2 * ∑ j : Fin k, (sizeAt p G (j.val+1) - sizeAt p G j.val) / 2) := by
  have ht : AddSubgroup.torsionBy G (p^k) = ⊤ := by
    ext x; simp only [AddSubgroup.mem_top, iff_true]
    change (p : ℤ)^k • x = 0
    rw [← Nat.cast_pow, natCast_zsmul, hk]
  have mono (j : ℕ) : sizeAt p G j ≤ sizeAt p G (j+1) := by
    have sub : AddSubgroup.torsionBy G (p^j) ≤ AddSubgroup.torsionBy G (p^(j+1)) := by
      intro x hx
      change (p : ℤ)^j • x = 0 at hx
      change (p : ℤ)^(j+1) • x = 0
      rw [pow_succ',mul_smul,hx,smul_zero]
    exact ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
      (AddSubgroup.card_dvd_of_le sub)) p
  have tel (r : ℕ) (hr : r ≤ k) : 2 * (∑ j ∈ Finset.range r,
      (sizeAt p G (j+1) - sizeAt p G j) / 2) = sizeAt p G r := by
    induction r with
    | zero => simp [sizeAt,lenExp]
    | succ r ih =>
      rw [Finset.sum_range_succ,mul_add,ih (by omega)]
      obtain ⟨b,hb⟩ := he r hr
      have := mono r
      omega
  rw [← Finset.sum_range (fun j => (sizeAt p G (j+1) - sizeAt p G j) / 2),tel k le_rfl,
    sizeAt,ht,lenExp,AddSubgroup.card_top]
  exact natCard_eq_pow_lenExp _ hk

variable {E : WeierstrassCurve ℚ} {N q : ℕ} {ε : ℕ → ℤ} {A P : ℤ}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

namespace Realization

variable (R : Realization K E N q p k ε P)

theorem quadratic_count [E.IsElliptic] (h : PairedJumps p k (modified R.L ∅)) :
    Nat.card ((E⁄K).selmerGroup (placeEmb (K := K)) (p^k)) = p^(2*R.D.mass ∅) := by
  rw [← modified_empty R.L,System.mass,R.shape]
  let G := modified R.L ∅
  let : Finite G := R.finite ∅
  have kill (x : G) : p^k • x = 0 := Subtype.ext
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) x.val)
  simpa only [tailLen,Nat.sub_zero,columns,sizeAt,G] using count_jumps G kill h

theorem visible_root [Fact q.Prime] {h4 : q % 4 = 3}
    (r : Root q h4 N E A P) (hb : A/2 ≠ 0) (hk : (A/2).natAbs.factorization p < k) :
    R.D.depth ∅ = (A/2).natAbs.factorization p := by
  rw [System.depth,R.initial,r.normalized,depth_cast hb,min_eq_right hk.le]

theorem exact_count [E.IsElliptic] [Fact q.Prime] {h4 : q % 4 = 3}
    (r : Root q h4 N E A P) (hb : A/2 ≠ 0) (hk : (A/2).natAbs.factorization p < k)
    (h : PairedJumps p k (modified R.L ∅)) :
    Nat.card ((E⁄K).selmerGroup (placeEmb (K := K)) (p^k)) * p^(2*R.D.defect) =
      p^(predicted A).factorization p := by
  have hi := R.visible_root r hb hk
  have hv := (R.D.visible (hi.trans_lt hk)).1
  rw [R.quadratic_count h,← pow_add,predicted_valuation,← hi,hv]
  congr 1
  omega

end Realization
end TauTrack.Corners.InertTwists.Definite
