/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedHecke

/-!
# The two inputs to the Hecke relation

The geometric input consists of distinct nested ideals of the right
index. The modular input consists of the row sum and the eigenvalue
equation. No Hecke identity for the CM values is assumed.
-/

open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived

open TauTrack.TernarySplit.General
variable {N h : ℕ} [NeZero h] {a b : ℚ} {C : ClassList N a b h}
    {D : ℤ} {hd : D % 4 = 0 ∨ D % 4 = 1} {l r : ℕ} {i : Fin h}

local notation "H" => ℍ[ℚ,a,0,b]


open Matrix GrossIntegral

structure Eigen (C : ClassList N a b h) (ψ : Fin h → ℤ)
    (l : ℕ) (t : ℤ) : Prop where
  degree : ∀ i, ∑ j, brandtMatrix C l i j = ((l+1 : ℕ) : ℚ)
  eigen : brandtMatrix C l *ᵥ (fun i => (weighted C ψ i : ℚ)) =
    (t:ℚ) • (fun i => (weighted C ψ i : ℚ))

variable {ψ : Fin h → ℤ} {t : ℤ} {n : ℕ}

theorem apply_row (hl : 0 < l) (hn : 0 < n) (X : Neighbour C i n)
    (Y : ZMod (l+1) → Neighbour C i (n*l))
    (sub : ∀ z, (Y z).J ≤ X.J) (inj : Function.Injective fun z => (Y z).J)
    (he : Eigen C ψ l t) :
    (∑ z, weighted C ψ ((Y z).label (Nat.mul_pos hn hl))) = t * weighted C ψ (X.label hn) := by
  let f := fun z => (Y z).label (Nat.mul_pos hn hl)
  let s := fun j => Finset.univ.filter fun z => f z = j
  obtain ⟨g,hg,hx⟩ := X.normalized hn
  have h0 : qnrd g ≠ 0 := by
    rw [hg]; exact div_ne_zero (mul_ne_zero (by positivity) (C.nI_ne i)) (C.nI_ne _)
  have le (j) : ((s j).card : ℚ) ≤ brandtMatrix C l (X.label hn) j := by
    rw [← count_neighbours _ _ _ hl]
    have mem : ∀ z ∈ s j, rmul (Y z).J (qinv g) ∈ neighbours C (X.label hn) j l := by
      intro z hz
      have eq : f z = j := (Finset.mem_filter.mp hz).2
      rw [← eq]; exact nest X hn hl hg hx _ (sub z)
    have hle := Set.ncard_le_ncard_of_injOn (f := fun z => rmul (Y z).J (qinv g))
      (s := (s j : Set (ZMod (l+1)))) mem (by
        intro z _ w _ h
        have heq := congrArg (fun J => rmul J g) h
        simp only [rmul_rmul,qinv_mul h0,rmul_one] at heq
        exact inj heq) (finite_neighbours _ _ _ _)
    rw [Set.ncard_coe_finset] at hle
    exact_mod_cast hle
  have sum (w : Fin h → ℚ) :
      (∑ z, w (f z)) = ∑ j, ((s j).card : ℚ) * w j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ z ∈ s j, w (f z) = _
    rw [Finset.sum_congr rfl (g := fun _ => w j)
      (fun z hz => congrArg w (Finset.mem_filter.mp hz).2),Finset.sum_const,nsmul_eq_mul]
  have total := sum (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at total
  have eq (j) : ((s j).card : ℚ) = brandtMatrix C l (X.label hn) j := by
    by_contra ne
    have lt := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => le k)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (le j) ne⟩
    rw [← total,he.degree] at lt
    exact lt_irrefl _ lt
  have out := sum (fun j => (weighted C ψ j : ℚ))
  simp_rw [eq] at out
  have hw := congrFun he.eigen (X.label hn)
  change (∑ j, brandtMatrix C l (X.label hn) j * (weighted C ψ j : ℚ)) =
    (t:ℚ) * (weighted C ψ (X.label hn) : ℚ) at hw
  exact_mod_cast out.trans hw

end TauTrack.Corners.InertTwists.Derived
