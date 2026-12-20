/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ClassLocal

/-!
# Two residue tests on a cubic lattice

On a norm-zero lattice of period three, (1-s)² = -3s. Thus a
mod-three reduction applied to the first difference factors through
the coinvariants. Two reductions at split primes suffice below.
-/

@[expose] public section

open Module WeierstrassCurve NumberField TauCeti
noncomputable section
namespace TauTrack.Corners.InertTwists.Capitulation

variable {M : Type} [AddCommGroup M] {s : Module.End ℤ M}

/-- Read the first difference on two residue lines. -/
theorem two_lines (hs : s^3 = 1) (hf : ∀ x, s x = x → x = 0)
    (L R : M →+ ZMod 3) (x y : M)
    (hx : L x = 1 ∧ L (s x) = 1 ∧ R x = 1 ∧ R (s x) = 2)
    (hy : L y = 1 ∧ L (s y) = 0 ∧ R y = 1 ∧ R (s y) = 2) :
    9 ∣ Nat.card (M ⧸ Difference s) := by
  let u := (L.prod R).comp (1-s).toAddMonoidHom
  have ker : (Difference s).toAddSubgroup ≤ u.ker := by
    rintro _ ⟨a,rfl⟩
    have norm := norm_zero s hs hf
    norm_num [Finset.sum_range_succ] at norm
    have eq : (1-s)*(1-s) = -((3 : ℕ) • (s : Module.End ℤ M)) := by
      calc
        _ = (1 + s + s^2) - (3 : ℕ) • s := by noncomm_ring
        _ = _ := by rw [norm,zero_sub]
    have h : (1-s) ((1-s) a) = -((3 : ℕ) • (s a)) := by
      rw [← mul_apply_eq_comp, eq]
      simp
    change L.prod R ((1-s) ((1-s) a)) = 0
    rw [h]
    ext <;> simp [nsmul_eq_mul, show (3 : ZMod 3) = 0 by decide]
  let v : (M ⧸ Difference s) →+ (ZMod 3 × ZMod 3) := QuotientAddGroup.lift _ u ker
  have surj : Function.Surjective v := by
    rintro ⟨a,b⟩
    refine ⟨(Difference s).mkQ ((-a-b).val • x + a.val • y),?_⟩
    change u _ = _
    have hu : u x = (0, -1) := by
      ext <;> simp [u,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
      norm_num
    have hv : u y = (1, -1) := by
      ext <;> simp [u,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2]
      norm_num
    rw [map_add,map_nsmul,map_nsmul,hu,hv]
    ext <;> simp [nsmul_eq_mul]
  simpa [Nat.card_prod, Nat.card_zmod] using AddSubgroup.card_dvd_of_surjective surj

end TauTrack.Corners.InertTwists.Capitulation
