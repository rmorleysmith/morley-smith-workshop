/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceIndex

/-!
# The normalized heights generate the square of the trace lattice

The square here is the product of ideals of ℤ, embedded in ℝ. The key
integrality step is that d ∣ x² and d ∣ y² imply d ∣ xy. It works even
at 2 and does not require the existence of a nonzero trace.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

theorem subgroup_generator (I : AddSubgroup ℤ) :
    ∃ d : ℤ, AddSubgroup.zmultiples d = I := by
  simpa using AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one I

private theorem square_cross (I : AddSubgroup ℝ) (x y : ℤ)
    (hx : (x : ℝ)^2 ∈ I) (hy : (y : ℝ)^2 ∈ I) : (x : ℝ) * y ∈ I := by
  let J := I.comap (Int.castAddHom ℝ)
  obtain ⟨d,hd⟩ := subgroup_generator J
  have he (z : ℤ) : d ∣ z ↔ (z : ℝ) ∈ I := by
    rw [← Int.mem_zmultiples_iff, hd]; rfl
  have h1 : d ∣ x^2 := (he _).mpr (by simpa using hx)
  have h2 : d ∣ y^2 := (he _).mpr (by simpa using hy)
  have h3 : d ∣ x*y := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [mul_pow, sq d]
    exact mul_dvd_mul h1 h2
  simpa using (he _).mp h3

private def roots (I : AddSubgroup ℝ) : AddSubgroup ℤ where
  carrier := {z | (z : ℝ)^2 ∈ I}
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    change (a : ℝ)^2 ∈ I at ha
    simpa using ha
  add_mem' := by
    intro a b ha hb
    have hc := square_cross I a b ha hb
    change ((↑(a + b) : ℝ)^2) ∈ I
    rw [Int.cast_add, add_sq, mul_assoc, two_mul]
    exact I.add_mem (I.add_mem ha (I.add_mem hc hc)) hb

inductive TraceHeight (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] : ℝ → Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K) :
    TraceHeight N q E W D.heightRatio

def heightLattice (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] : AddSubgroup ℝ :=
  AddSubgroup.closure {x | TraceHeight N q E W x}

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}

theorem LocalFamily.square_mem (h : LocalFamily q W A)
    {z : ℤ} (hz : z ∈ traceLattice N q E W) : (z : ℝ)^2 ∈ heightLattice N q E W := by
  suffices he : traceLattice N q E W ≤ roots (heightLattice N q E W) from he hz
  rw [traceLattice, AddSubgroup.closure_le]
  intro x hx
  change (x : ℝ)^2 ∈ heightLattice N q E W
  change TraceCoordinate N q E W x at hx
  cases hx with
  | mk D hc hu ψ =>
    obtain ⟨φ,he,hφ⟩ := D.height_index h hc hu
    have hm : D.heightRatio ∈ heightLattice N q E W :=
      AddSubgroup.subset_closure (TraceHeight.mk D hc hu)
    obtain ⟨m,hm'⟩ := hφ ψ
    rw [hm', Int.cast_mul, mul_pow, ← he, mul_comm]
    have hm2 := (heightLattice N q E W).zsmul_mem hm (m^2 : ℤ)
    rw [zsmul_eq_mul, Int.cast_pow] at hm2
    exact hm2

theorem LocalFamily.height_lattice (h : LocalFamily q W A) {d : ℤ}
    (hd : AddSubgroup.zmultiples d = traceLattice N q E W) :
    heightLattice N q E W = AddSubgroup.zmultiples ((d : ℝ)^2) := by
  apply le_antisymm
  · rw [heightLattice, AddSubgroup.closure_le]
    intro x hx
    change TraceHeight N q E W x at hx
    cases hx with
    | mk D hc hu =>
      obtain ⟨φ,he,-⟩ := D.height_index h hc hu
      have hm : φ D.basePoint ∈ traceLattice N q E W :=
        AddSubgroup.subset_closure (TraceCoordinate.mk D hc hu φ)
      rw [← hd, Int.mem_zmultiples_iff] at hm
      obtain ⟨m,hm'⟩ := hm
      rw [he, hm', Int.cast_mul, mul_pow, mul_comm]
      exact ⟨m^2,by simp [zsmul_eq_mul]⟩
  · rw [AddSubgroup.zmultiples_le]
    exact h.square_mem (by rw [← hd, Int.mem_zmultiples_iff])

theorem LocalFamily.square_iff (h : LocalFamily q W A) (z : ℤ) :
    (z : ℝ)^2 ∈ heightLattice N q E W ↔ z ∈ traceLattice N q E W := by
  refine ⟨fun hz => ?_, h.square_mem⟩
  obtain ⟨d,hd⟩ := subgroup_generator (traceLattice N q E W)
  rw [h.height_lattice hd] at hz
  obtain ⟨m,hm⟩ := hz
  rw [← hd, Int.mem_zmultiples_iff]
  apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  change m • (d : ℝ)^2 = (z : ℝ)^2 at hm
  rw [zsmul_eq_mul, mul_comm] at hm
  exact ⟨m,by exact_mod_cast hm.symm⟩

end TauTrack.Corners.InertTwists
