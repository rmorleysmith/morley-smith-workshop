/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.RaisedUnique

/-!
# Cyclicity of the residual dual suffices for the Gross unit test

Use the right action on rows and the left action on eigenfunctions.
We need only generate modulo the span of the eigenvalue relations.
The dual pairing is evaluation, so no stabilizer weight is inverted.
-/

open WeierstrassCurve NumberField TauCeti TauTrack.KolyvaginDeep
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

variable {E : WeierstrassCurve ℚ} {N q p k : ℕ} {ε : ℕ → ℤ}
    {K : Type} [Field K] [NumberField K] {s : Finset (Site E N q p k ε)}

namespace Raised

def pair {ι : Type} [Fintype ι] (v f : ι → ZMod p) := ∑ i, v i * f i

def rightHecke (B : Raised K s) (l : ℕ) (v : Fin B.C.h → ZMod p) (j : Fin B.C.h) :=
  ∑ i, v i * (B.C.θ.bZ l i j : ZMod p)

/-- A single generator suffices after killing the row relations. The
closure condition only involves the operators used in the lift. -/
def cyclic (B : Raised K s) : Prop :=
  ∃ z : Fin B.C.h → ZMod p, ∀ S : Submodule (ZMod p) (Fin B.C.h → ZMod p),
    z ∈ S →
    (∀ r ∈ B.rows, (fun j => (r j : ZMod p)) ∈ S) →
    (∀ l a, selected s l a → ∀ v ∈ S, B.rightHecke l v ∈ S) →
    S = ⊤

variable {B : Raised K s} {f : Fin B.C.h → ZMod p} {l : ℕ} {a : ℤ}

theorem residual_eigen (hf : Rows.residual B.rows p f) (h : selected s l a) (i : Fin B.C.h) :
    ∑ j, (B.C.θ.bZ l i j : ZMod p) * f j = (a : ZMod p) * f i := by
  have e := hf _ ⟨l,a,h,i,fun _ => rfl⟩
  simpa [sub_mul,ite_mul,Finset.sum_sub_distrib,sub_eq_zero] using e

theorem pair_rightHecke (hf : Rows.residual B.rows p f) (h : selected s l a)
    (v : Fin B.C.h → ZMod p) : pair (B.rightHecke l v) f = (a : ZMod p) * pair v f := by
  unfold pair rightHecke
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.mul_sum,residual_eigen hf h,mul_left_comm]

theorem multiplicityOne_of_cyclic (h : B.cyclic) : B.multiplicityOne := by
  obtain ⟨z,hz⟩ := h
  let S : Submodule (ZMod p) (Fin B.C.h → ZMod p) := {
    carrier := {v | ∃ c : ZMod p, ∀ f, Rows.residual B.rows p f → pair v f = c * pair z f}
    zero_mem' := ⟨0,by simp [pair]⟩
    add_mem' := by
      rintro v w ⟨x,hx⟩ ⟨y,hy⟩
      refine ⟨x+y,fun f hf => ?_⟩
      rw [add_mul, ← hx f hf, ← hy f hf]
      simp [pair,add_mul,Finset.sum_add_distrib]
    smul_mem' := by
      rintro c v ⟨x,hx⟩
      refine ⟨c*x,fun f hf => ?_⟩
      rw [mul_assoc, ← hx f hf]
      simp [pair,mul_assoc,Finset.mul_sum] }
  have hs : S = ⊤ := by
    refine hz S ⟨1,by simp⟩ ?_ ?_
    · intro r hr
      exact ⟨0,fun f hf => by rw [zero_mul]; exact hf r hr⟩
    · rintro l a ha v ⟨x,hx⟩
      exact ⟨a*x,fun f hf => by rw [pair_rightHecke hf ha,hx f hf,mul_assoc]⟩
  have coord (i : Fin B.C.h) : ∃ x : ZMod p, ∀ f, Rows.residual B.rows p f → f i = x * pair z f := by
    have hi : (fun j => if i = j then (1 : ZMod p) else 0) ∈ S := by simp [hs]
    obtain ⟨x,hx⟩ := hi
    exact ⟨x,fun f hf => by simpa [pair,ite_mul] using hx f hf⟩
  intro f g hf hg i j
  obtain ⟨x,hx⟩ := coord i
  obtain ⟨y,hy⟩ := coord j
  rw [hx f hf,hx g hg,hy f hf,hy g hg]
  ring

/-- The one-generator test is exact. If there is a nonzero residual
eigenfunction one may take any of its nonzero coordinates as generator.
Separation by a linear functional proves sufficiency of that coordinate. -/
theorem cyclic_iff [Fact p.Prime] : B.cyclic ↔ B.multiplicityOne := by
  refine ⟨multiplicityOne_of_cyclic,fun h => ?_⟩
  let e (i : Fin B.C.h) := fun j => if i = j then (1 : ZMod p) else 0
  have pivot : ∃ z, ∀ f, Rows.residual B.rows p f → pair z f = 0 → ∀ j, f j = 0 := by
    by_cases hx : ∃ g, Rows.residual B.rows p g ∧ ∃ i, g i ≠ 0
    · obtain ⟨g,hg,i,hi⟩ := hx
      refine ⟨e i,fun f hf hz j => ?_⟩
      have eq : f i = 0 := by simpa [pair,e,ite_mul] using hz
      have he := h g f hg hf i j
      rw [eq,zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hi
    · exact ⟨0,fun f hf _ j => Classical.byContradiction fun hn => hx ⟨f,hf,j,hn⟩⟩
  obtain ⟨z,hz⟩ := pivot
  refine ⟨z,fun S hs hr _ => ?_⟩
  by_contra hn
  obtain ⟨φ,hφ,hker⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
  let g (i : Fin B.C.h) := φ (e i)
  have ev (x : Fin B.C.h → ZMod p) : pair x g = φ x := by
    have ex : ∑ j, x j • e j = x := by
      funext i
      simp [Finset.sum_apply,e,mul_ite]
    conv_rhs => rw [← ex,map_sum]
    simp [pair,g]
  have hg : Rows.residual B.rows p g :=
    fun r h => (ev (fun j => (r j : ZMod p))).trans (hker (hr r h))
  have he := hz g hg ((ev z).trans (hker hs))
  apply hφ
  exact LinearMap.ext fun x => by rw [← ev]; simp [pair,he]


end Raised

/-- Any aligned computation on a cyclic core settles the same unit
test, including when the coefficient prime divides the unit index. -/
theorem Realization.primitive_iff_aligned [IsGalois ℚ K] [Fact p.Prime] {P : ℤ}
    (R : Realization K E N q p k ε P) (hk : 0 < k) (he : Even s.card) (hn : s.Nonempty)
    (hc : ∀ j, columns R.L s j = 0) (hm : (R.forms s he hn).cyclic)
    (D : Raised K s) (t : Raised.Alignment (R.forms s he hn) D) :
    R.D.Primitive ↔ IsUnit (D.scalar : ZMod (p^k)) :=
  (R.unit_at_core hk s he hn hc).trans (Raised.unit_iff (Raised.multiplicityOne_of_cyclic hm) t).symm

end TauTrack.Corners.InertTwists.Definite
