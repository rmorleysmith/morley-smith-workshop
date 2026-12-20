/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormPartial
public import TauTrack.Corners.InertTwists.DerivativePoint

/-!
# The order exponent from the depth of the first coefficient
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists

open Polynomial Finset TauCeti TauTrack.Kolyvagin
open WeierstrassCurve

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N M : ℕ}

set_option maxHeartbeats 1200000

open TauCeti.ContCohomology TauTrack.KolyvaginDeep

variable [E.IsElliptic] [DecidableEq F] [hp : Fact p.Prime]


omit hp in
theorem range_lower {V : Type*} [AddCommGroup V] {x y : V} {d : ℕ} (hd : d ≤ N)
    (h : x-y ∈ nsmulRange (p^N)) :
    x ∈ nsmulRange (p^d) ↔ y ∈ nsmulRange (p^d) := by
  have h' : x-y ∈ nsmulRange (p^d) := by
    obtain ⟨a,ha⟩ := h
    obtain ⟨c,hc⟩ := Nat.pow_dvd_pow p hd
    refine ⟨c • a,?_⟩
    rw [nsmulAddMonoidHom_apply,← mul_smul,← hc]
    exact ha
  exact ⟨fun hx => by simpa using sub_mem hx h',fun hy => by simpa using add_mem h' hy⟩

omit hp in
theorem range_signed {V : Type*} [AddCommGroup V] (x : V) (r M : ℕ) :
    (-1 : ℤ)^r • x ∈ nsmulRange M ↔ x ∈ nsmulRange M := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_smul,neg_one_smul,AddSubgroup.neg_mem_iff,ih]

/-- Read the exact order one layer at a time, down to the zero
class. The support and the point stay at the original level. -/
theorem normPoint_order_iff (H : HeegnerSystem E (p^N) ι Γ A)
    (hA : ∀ s, ∀ a : A s, p^N • a = 0 → a = 0)
    (hu : IsUnit ((p^N : ℕ) : F)) (hp' : IsUnit (p : F))
    (ht : ∀ P : E.toAffine.Point, p • P = 0 → P = 0) (s : Finset ι)
    {d : ℕ} (hd : d ≤ N) :
    normPoint H s s.card ∈ nsmulRange (p^d) ↔ ordExp p (H.kappa hA hu s) ≤ N-d := by
  have ha (t) (a : A t) (h : p^d • a = 0) : a = 0 := by
    apply hA
    obtain ⟨c,hc⟩ := Nat.pow_dvd_pow p hd
    rw [hc,mul_comm,mul_smul,h,smul_zero]
  have hu' : IsUnit ((p^d : ℕ) : F) := by rw [Nat.cast_pow]; exact hp'.pow _
  have he := h1PowIncl_kappa_eq_pow_nsmul hd H hA ha hu hu' s
  rw [range_lower hd (normPoint_leading H s),range_signed,
    ← pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := N) (H.kappa hA hu s)),← he,
    map_eq_zero_iff _ (h1PowIncl_injective_of_torsion_eq_zero E hd ht),derivative_zero_iff]
  rfl

end TauTrack.Corners.InertTwists
