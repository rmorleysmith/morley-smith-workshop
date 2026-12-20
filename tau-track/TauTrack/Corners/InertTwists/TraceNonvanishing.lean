/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.CuspTest
public import TauTrack.Corners.InertTwists.TracePrimitive
public import TauTrack.Corners.InertTwists.InertAux

/-!
# Nonvanishing, exact 2-part of the trace index, and finiteness of Sha

One cusp-order test on the original model supplies the missing infinite-order
point. Use the undoubled sum. The previously constructed doubled system then
gives rank one over K and bounds the rational Sha by the odd index squared.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  {A : ℤ}
  (D : ReadySource hK hd N q E W)

structure ReadySource.Nonvanishing : Prop where
  complete : D.Complete
  unramified : ¬ (q : ℤ) ∣ NumberField.discr K
  infinite : ¬ IsOfFinAddOrder D.basePoint
  twice : ∃ P : (W⁄K).toAffine.Point, (2 : ℕ) • P = D.basePoint
  rank : Module.finrank ℤ (W⁄K).toAffine.Point = 1
  positive : 0 < D.heightRatio
  finite : Finite W.sha
  index : ∃ b : ℤ, Odd b ∧ D.heightRatio = 4 * (b : ℝ)^2 ∧
    (∃ φ : (W⁄K).toAffine.Point →+ ℤ, φ D.basePoint = 2 * b) ∧
    Nat.card W.sha ∣ b.natAbs ^ 2

variable {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic]

theorem CuspTest.nonvanishing {M : PrimeModel N V} (H : CuspTest M q)
    (h : LocalFamily q W A) (h4 : q % 4 = 3) (h2 : N ≠ 2) (hi : ¬ IsSquare (N : ZMod q))
    (hw : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ho : Odd (Nat.card (ClassGal K 1)))
    (D : ReadySource hK hd N q (V⁄ℚ) W) (hB : D.B = M.B) (hc : D.Complete) :
    D.Nonvanishing := by
  let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  obtain ⟨T,k,ht,htor,ha,hnd⟩ := H.shift
  rw [← hB] at ht
  have he := D.trace_at_twist_prime hw
  rw [ha] at he
  have hp := D.half_descent he
  have hdif := D.half_defect hw h4 h2 hi ht he σ
  have hn : D.reflection σ (D.halfTrace k) - D.halfTrace k ≠ 0 := by
    rw [hdif, ← map_zero (cuspLift (V⁄ℚ) K 1)]
    exact fun hz => hnd _ ho (addOrderOf_dvd_iff_zsmul_eq_zero.mpr (cuspLift_injective hz))
  have hf : IsOfFinAddOrder (D.reflection σ (D.halfTrace k) - D.halfTrace k) := by
    obtain ⟨m,hm,hmT⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htor
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, ?_⟩
    rw [hdif, ← map_nsmul, smul_comm m, hmT, smul_zero, map_zero]
  have hq2 : q ≠ 2 := by omega
  have hy := D.infinite_of_defect h H.two hu hq2 hp hn
  obtain ⟨b,hodd,hh,φ,hφ⟩ := D.height_primitive h hc H.two hu hq2 hp hf hn
  have hb : 2*b ∈ traceLattice N q (V⁄ℚ) W := by
    rw [← hφ]
    exact AddSubgroup.subset_closure (TraceCoordinate.mk D hc hu φ)
  have hbn : b ≠ 0 := by rw [Int.odd_iff] at hodd; omega
  obtain ⟨hfin,hdiv⟩ := h.sha_dvd_coordinate hb (mul_ne_zero two_ne_zero hbn)
  rw [Int.natAbs_mul, mul_pow, show (2 : ℤ).natAbs = 2 from rfl] at hdiv
  have hcop := (Nat.coprime_two_right.mpr (h.odd_of_finite hfin)).pow_right 2
  refine ⟨hc,hu,hy,?_,D.rank_of_trace h hc hu hy,?_,hfin,b,hodd,hh,⟨φ,hφ⟩,
    hcop.dvd_of_dvd_mul_left hdiv⟩
  · obtain ⟨P,-,hP⟩ := hp
    exact ⟨P,hP⟩
  · rw [hh]
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hbn
    positivity

end TauTrack.Corners.InertTwists
