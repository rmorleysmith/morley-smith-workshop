/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MeanIteration

/-!
# From the residual line to the full cyclic negative group
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

/-- At order p a second line would cost p². -/
theorem one_line {G : Type*} [AddCommGroup G] {p : ℕ} [hp : Fact p.Prime]
    (A : AddSubgroup G) (kill : ∀ x : G, x ∈ A → p • x = 0) (small : ¬ p^2 ∣ Nat.card A)
    {x : G} (hx : x ∈ A) (hn : x ≠ 0) :
    A = AddSubgroup.zmultiples x := by
  have hf : Finite A := Nat.finite_of_card_ne_zero (fun h => small (h.symm ▸ dvd_zero _))
  have hpg : IsPGroup p (Multiplicative A) := by
    intro a
    refine ⟨1,?_⟩
    rw [pow_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,toAdd_one]
    exact Subtype.ext (kill _ a.toAdd.property)
  obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp hpg
  change Nat.card A = p^j at hj
  have hj' : j ≤ 1 := by
    by_contra! h
    exact small (hj.symm ▸ pow_dvd_pow p (show 2 ≤ j from h))
  have ho : addOrderOf x = p := addOrderOf_eq_prime (kill x hx) hn
  refine (AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hx) ?_).symm
  rw [Nat.card_zmultiples,ho,hj]
  exact (pow_le_pow_right₀ hp.out.one_le hj').trans (pow_one _).le

/-- A generator of full order lifts the order-p line through every layer. -/
theorem lift_line {G : Type*} [AddCommGroup G] {p : ℕ} (A : AddSubgroup G)
    {x : G} (hx : x ∈ A) {N : ℕ}
    (hl : ∀ y ∈ A, p • y = 0 → ∃ c : ℤ, y = c • (p^N • x))
    {n : ℕ} (hn : n ≤ N+1) {y : G} (hy : y ∈ A) (hz : p^n • y = 0) :
    ∃ c : ℤ, y = c • x := by
  induction n generalizing y with
  | zero =>
    simp only [pow_zero,one_smul] at hz
    exact ⟨0,by rw [hz,zero_smul]⟩
  | succ n ih =>
    rw [pow_succ',mul_smul] at hz
    obtain ⟨c,hc⟩ := hl _ (A.nsmul_mem hy _) hz
    let v := c • (p^(N-n) • x)
    have hv : v ∈ A := A.zsmul_mem (A.nsmul_mem hx _) _
    have he : p^n • (y-v) = 0 := by
      unfold v
      rw [nsmul_sub,hc,smul_comm (p^n) c,← mul_smul,← pow_add,
        Nat.add_sub_of_le (by omega : n ≤ N),sub_self]
    obtain ⟨a,ha⟩ := ih (by omega) (A.sub_mem hy hv) he
    refine ⟨a+c*(p^(N-n) : ℕ),?_⟩
    rw [add_smul,mul_smul,natCast_zsmul]
    exact sub_eq_iff_eq_add.mp ha

end TauTrack.Corners.InertTwists
