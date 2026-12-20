/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FourNonvanishing

/-!
# One factor of two suffices in the entire coordinate lattice

The inert auxiliary fields give coordinates of the form 2b with b odd.
Even if traces from other fields change the generator, its 2-part is
at most two. Thus the comparison at every power of four reduces to 4C.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}

namespace TraceResult

theorem odd_coordinate (H : TraceResult N q E W A) :
    ∃ b : ℤ, Odd b ∧ 2*b ∈ traceLattice N q E W := by
  obtain ⟨_,_,_,K,_,_,_,_,hK,hd,_,D,hD⟩ := H.towers 0
  obtain ⟨b,ho,-,⟨φ,hφ⟩,-⟩ := hD.index
  exact ⟨b,ho,hφ ▸ AddSubgroup.subset_closure (TraceCoordinate.mk D hD.complete hD.unramified φ)⟩

theorem two_suffices (H : TraceResult N q E W A) (z : ℤ) :
    (∃ k : ℕ, (2 : ℤ)^k * z ∈ traceLattice N q E W) ↔
      2*z ∈ traceLattice N q E W := by
  refine ⟨?_, fun he => ⟨1,by simpa using he⟩⟩
  rintro ⟨k,hk⟩
  obtain ⟨b,ho,hb⟩ := H.odd_coordinate
  have hc : IsCoprime b (2 : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, show (2 : ℤ).natAbs = 2 from rfl, Nat.coprime_two_right]
    rw [Int.odd_iff] at ho
    rw [Nat.odd_iff]
    omega
  obtain ⟨u,v,hu⟩ := (show IsCoprime b ((2 : ℤ)^k) from hc.pow_right)
  let I := traceLattice N q E W
  have hx := I.add_mem (I.zsmul_mem hb (u*z)) (I.zsmul_mem hk (2*v))
  rw [smul_eq_mul, smul_eq_mul, show u*z*(2*b) + 2*v*(2^k*z) = 2*z by
    linear_combination 2*z * hu] at hx
  exact hx

theorem four_suffices (H : TraceResult N q E W A)
    {F : ℂ → ℂ} (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ) :
    (∃ k : ℕ, (4 : ℝ)^k * centralRatio W F ∈ heightLattice N q E W) ↔
      4 * centralRatio W F ∈ heightLattice N q E W := by
  refine (exists_congr fun k => H.compare_lattices hF k).trans ((H.two_suffices _).trans ?_)
  simpa using (H.compare_lattices (N := N) (E := E) hF 1).symm

/-- A group order bound intrinsic to all the available traces, including
sources outside the inert construction. -/
theorem generator_bound (H : TraceResult N q E W A) {d : ℤ}
    (hd : AddSubgroup.zmultiples d = traceLattice N q E W) :
    d ≠ 0 ∧ ¬ (4 : ℤ) ∣ d ∧ Nat.card W.sha ∣ d.natAbs^2 := by
  obtain ⟨b,ho,hb⟩ := H.odd_coordinate
  rw [← hd, Int.mem_zmultiples_iff] at hb
  have hf : ¬ (4 : ℤ) ∣ d := by
    intro ht
    have := ht.trans hb
    rw [Int.odd_iff] at ho
    omega
  have hn : d ≠ 0 := fun e => hf (e ▸ dvd_zero _)
  have hm : d ∈ traceLattice N q E W := by rw [← hd, Int.mem_zmultiples_iff]
  exact ⟨hn,hf,(H.sha_dvd_coordinate hm hn).2⟩

end TraceResult

open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
local instance : Fact (Nat.Prime 73) := ⟨prime_73⟩

/-- Unbounded common twisting primes with all four rational Sha groups finite. -/
theorem simultaneous_finite_sha (X : ℕ) :
    ∃ q > X, q.Prime ∧ q ≡ 159 [MOD 49922948] ∧
    ∀ t n : ℤ, t^2 - 4*n = -(q : ℤ) →
      Finite (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ∧
      Finite (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ∧
      Finite (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ∧
      Finite (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha := by
  obtain ⟨p,hX,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq X
    (by decide : 49922948 ≠ 0) (by decide : Nat.Coprime 159 49922948)
  refine ⟨p,hX,hp,hr,?_⟩
  intro t n ht
  let : Fact p.Prime := ⟨hp⟩
  have := twist_elliptic E17Q (q := p) (t := t) (n := n) (by exact_mod_cast ht)
  have := twist_elliptic E73Q (q := p) (t := t) (n := n) (by exact_mod_cast ht)
  have := twist_elliptic E89Q (q := p) (t := t) (n := n) (by exact_mod_cast ht)
  have := twist_elliptic E113Q (q := p) (t := t) (n := n) (by exact_mod_cast ht)
  obtain ⟨_,_,_,K,_,_,_,_,hK,hd,ψ,_,_,⟨_,_,_,h17⟩,⟨_,_,_,h73⟩,⟨_,_,_,h89⟩,⟨_,_,_,h113⟩⟩ :=
    four_nonvanishing (q := p) hr 0 ht
  exact ⟨h17.finite,h73.finite,h89.finite,h113.finite⟩

end TauTrack.Corners.InertTwists
