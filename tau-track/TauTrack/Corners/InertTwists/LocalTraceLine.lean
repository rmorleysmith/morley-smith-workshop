/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SilentSource

/-!
# The order-p negative line at a Kolyvagin prime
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

/-- In a cyclic group of order p^(m+1), any nonzero element of
order p generates the entire subgroup killed by p. -/
theorem cyclic_residue {G : Type*} [AddCommGroup G] {p m : ℕ} [hp : Fact p.Prime]
    {u x y : G} (hu : addOrderOf u = p^(m+1))
    (hx : ∃ a : ℕ, x = a • u) (kx : p • x = 0) (nx : x ≠ 0)
    (hy : ∃ a : ℕ, y = a • u) (ky : p • y = 0) :
    ∃ c : ℤ, y = c • x := by
  let A := AddSubgroup.zmultiples (p^m • u)
  have mem (v : G) (hv : ∃ a : ℕ, v = a • u) (kv : p • v = 0) : v ∈ A := by
    obtain ⟨a,rfl⟩ := hv
    rw [← mul_smul,← addOrderOf_dvd_iff_nsmul_eq_zero,hu,pow_succ'] at kv
    obtain ⟨c,hc⟩ := (Nat.mul_dvd_mul_iff_left hp.out.pos).mp kv
    rw [hc,Nat.mul_comm,mul_smul]
    exact A.nsmul_mem (AddSubgroup.mem_zmultiples _) _
  have dvd : Nat.card A ∣ p := by
    unfold A
    rw [Nat.card_zmultiples,addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,← pow_succ',
      ← addOrderOf_dvd_iff_nsmul_eq_zero,hu]
  have hf : Finite A := Nat.finite_of_card_ne_zero
    (fun h => hp.out.ne_zero (zero_dvd_iff.mp (h ▸ dvd)))
  have h : AddSubgroup.zmultiples x = A :=
    AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem (mem x hx kx))
      (by rw [Nat.card_zmultiples x,addOrderOf_eq_prime kx nx]; exact Nat.le_of_dvd hp.out.pos dvd)
  have hy' := mem y hy ky
  rw [← h,AddSubgroup.mem_zmultiples_iff] at hy'
  exact ⟨hy'.choose,hy'.choose_spec.symm⟩

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)

open private local_signed from TauTrack.Corners.InertTwists.SignedRise

omit [IsTotallyComplex K] in
include hK in
theorem local_negative_span (h2 : p ≠ 2) (i : P) (hi : HasGoodReductionAt W i.1.v)
    {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    {x y : UpperH K W p m} (hx : x ∈ negSlice σ W p m 1)
    (nx : L i.1 x ≠ 0) (hy : y ∈ negSlice σ W p m 1) :
    ∃ c : ℤ, L i.1 y = c • L i.1 x := by
  have : NeZero (p^(m+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have lag := lagrangianInvolutionDeep_at_kolyvaginPlacePow (M := m+1) (N := m+1)
      h2 (Nat.succ_pos m) le_rfl i.1
  obtain ⟨u,_,_,ho,gen⟩ := lag.cyclic_eigen (-1) (by simp)
  have span (z : UpperH K W p m) (hz : z ∈ negSlice σ W p m 1) :
      ∃ a : ℕ, L i.1 z = a • u := by
    have hs := hz.1
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at hs
    have he := local_signed (b := m) (δ := -1) (x := z) hK hg i
      (by rw [neg_one_zsmul,hz.2.2 g hg])
    obtain ⟨a,ha⟩ := gen (L i.1 z) ((condition_iff_unramified i.1 hi z).mp (hs _))
      (by simpa only [Int.cast_neg,Int.cast_one] using he)
    exact ⟨a.val,by rw [← Nat.cast_smul_eq_nsmul (ZMod (p^(m+1))), ZMod.natCast_zmod_val,ha]⟩
  have kill (z : UpperH K W p m) (hz : z ∈ negSlice σ W p m 1) : p • L i.1 z = 0 := by
    rw [← map_nsmul,show p • z = 0 by simpa only [pow_one] using hz.2.1,map_zero]
  exact cyclic_residue (m := m)
    ((addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) u)).trans
      (congrArg (p ^ ·) ho)) (span x hx) (kill x hx) nx (span y hy) (kill y hy)

end TauTrack.Corners.InertTwists
