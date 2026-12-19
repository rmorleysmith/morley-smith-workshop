/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.RaisedUniqueCyclic

/-!
# The full finite simultaneous solution module is a line

At each precision with a primitive lift, any unit coordinate of that
lift identifies all solutions with the coefficient ring. This is
freeness over the coefficient ring after fixing the eigensystem.
Freeness over a localized integral Hecke algebra is a separate issue.
-/

open WeierstrassCurve NumberField TauCeti TauTrack.KolyvaginDeep
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

namespace Rows

variable {ι : Type} [Fintype ι] (R : Set (ι → ℤ)) (p n : ℕ)

def kernel : Submodule (ZMod (p^n)) (ι → ZMod (p^n)) where
  carrier := {v | ∀ r ∈ R, ∑ i, (r i : ZMod (p^n)) * v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw r hr
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hv r hr,hw r hr,add_zero]
  smul_mem' := by
    intro c v hv r hr
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,hv r hr,mul_zero]

def coordinate (i : ι) : kernel R p n →ₗ[ZMod (p^n)] ZMod (p^n) where
  toFun v := v.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R p n} {f : ι → ℤ}

theorem solves_iff_mem : solves R p n f ↔ (fun j => (f j : ZMod (p^n))) ∈ kernel R p n := by
  change (∀ r ∈ R, (p : ℤ)^n ∣ ∑ i, r i * f i) ↔ ∀ r ∈ R, ∑ i, (r i : ZMod (p^n)) * f i = 0
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

variable [hp : Fact p.Prime]

theorem coordinate_bijective (h : multiplicityOne R p) (hf : solves R p n f)
    {i : ι} (hi : ¬ (p : ℤ) ∣ f i) : Function.Bijective (coordinate R p n i) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hz
    change v.val i = 0 at hz
    let g (j : ι) : ℤ := (v.val j).val
    have hg : (fun j => (g j : ZMod (p^n))) = v.val := by
      funext j
      simp [g]
    have hs : solves R p n g := solves_iff_mem.mpr (hg.symm ▸ v.property)
    have hz' : g i = 0 := by simp [g,hz]
    apply Subtype.ext
    funext j
    change v.val j = 0
    rw [← hg,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
    cases n with
    | zero => simp
    | succ n => exact kill_of_pivot h hf.reduce hi hs hz' j
  · intro x
    have hc : IsCoprime (f i) ((p : ℤ)^n) := by
      apply IsCoprime.pow_right
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
      exact (hp.out.coprime_iff_not_dvd.mpr (by
        rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hi)).symm
    obtain ⟨u,v,hu⟩ := hc
    have he := congrArg (Int.cast : ℤ → ZMod (p^n)) hu
    push_cast at he
    rw [← Nat.cast_pow,ZMod.natCast_self,mul_zero,add_zero] at he
    let F : kernel R p n := ⟨_,solves_iff_mem.mp hf⟩
    refine ⟨(x * u) • F,?_⟩
    change x * u * (f i : ZMod (p^n)) = x
    rw [mul_assoc,he,mul_one]

def lineEquiv (h : multiplicityOne R p) (hf : solves R p n f)
    {i : ι} (hi : ¬ (p : ℤ) ∣ f i) : kernel R p n ≃ₗ[ZMod (p^n)] ZMod (p^n) :=
  LinearEquiv.ofBijective _ (coordinate_bijective h hf hi)

end Rows

namespace Raised

variable {E : WeierstrassCurve ℚ} {N q p k : ℕ} {ε : ℕ → ℤ}
    {K : Type} [Field K] [NumberField K] {s : Finset (Site E N q p k ε)}
    {B : Raised K s} [Fact p.Prime]

/-- Every precision through the required extra digit has a simultaneous
solution module freely parametrized by this same pivot. -/
theorem free_line (h : B.multiplicityOne) :
    ∃ i : Fin B.C.h, ∀ n ≤ digits p q k, ∃ e : Rows.kernel B.rows p n ≃ₗ[ZMod (p^n)] ZMod (p^n),
      ∀ v, e v = v.val i := by
  obtain ⟨i,hi⟩ := B.primitive
  refine ⟨i,fun n hn => ?_⟩
  have hf : Rows.solves B.rows p n B.F :=
    fun r hr => (pow_dvd_pow (p : ℤ) hn).trans (B.solves r hr)
  exact ⟨Rows.lineEquiv h hf hi,fun _ => rfl⟩

end Raised
end TauTrack.Corners.InertTwists.Definite
