/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayKummer

/-!
# The negative Frobenius line is a split copy of the roots of unity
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

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open IntermediateField

variable {F : Type} [Field F] [NumberField F]

section

variable (E : WeierstrassCurve F) [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime]
local notation "V" => E.TorsionCoeff p
local notation "G" => AbsoluteGaloisGroup F
local notation "μ" => KummerCoeff F p

/-- A split coefficient injection, with both maps equivariant for the
whole group over F. -/
structure RaySplit where
  inc : μ →+ V
  retr : V →+ μ
  inc_smul : ∀ (g : G) x, inc (g • x) = g • inc x
  retr_smul : ∀ (g : G) x, retr (g • x) = g • retr x
  left : ∀ x, retr (inc x) = x

private def minusSpace (g : G) : AddSubgroup V where
  carrier := {x | g • x = -x}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change g • a = -a at ha
    change g • b = -b at hb
    change g • (a+b) = -(a+b)
    rw [smul_add,ha,hb,neg_add]
  neg_mem' := by
    intro a ha
    change g • a = -a at ha
    change g • (-a) = - -a
    rw [smul_neg,ha]

omit [NumberField F] [E.IsElliptic] in
private theorem two_cancel (h2 : p ≠ 2) (x : V) (h : x = -x) : x = 0 := by
  have hn : (2 : ZMod p) ≠ 0 := by
    have : ¬p ∣ 2 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp e)
    simpa using (show (↑(2:ℕ) : ZMod p) ≠ 0 by rwa [Ne,ZMod.natCast_eq_zero_iff])
  have hz : (2 : ZMod p) • x = 0 := by rw [two_smul,add_eq_zero_iff_eq_neg]; exact h
  exact (smul_eq_zero.mp hz).resolve_left hn

/-- Pair the moving line against any nonzero fixed vector. The kernel
is exactly its span, hence misses the negative line. -/
theorem split_of_involution (g : G) (h2 : p ≠ 2)
    (sq : ∀ x : V, g • g • x = x)
    (move : ∃ x : V, g • x ≠ x) (other : ∃ x : V, g • x ≠ -x)
    (acts : ∀ h : G, (∀ x : V, h • x = x) ∨ (∀ x : V, h • x = g • x)) :
    Nonempty (RaySplit E p) := by
  have unit : IsUnit (p : F) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  obtain ⟨b,hb⟩ := other
  let P := g • b + b
  have pn : P ≠ 0 := fun h => hb (add_eq_zero_iff_eq_neg.mp h)
  have pg : g • P = P := by unfold P; rw [smul_add,sq,add_comm]
  have ph (h : G) : h • P = P := (acts h).elim (fun t => t _) (fun t => (t _).trans pg)
  let f := E.torsionCoeffWeilPairing p unit P
  have pf : P ∈ f.ker := E.torsionCoeffWeilPairing_self p unit P
  have eqv (h : G) (x : V) : f (h • x) = h • f x := by
    simpa only [ph] using E.torsionCoeffWeilPairing_smul p unit h P x
  have count := E.natCard_torsionCoeff unit
  have ck : Nat.card f.ker = p := by
    apply card_line count
    · intro e
      rw [e,AddSubgroup.mem_bot] at pf
      exact pn pf
    intro e
    exact pn (E.torsionCoeffWeilPairing_nondegenerate p unit (fun x =>
      show x ∈ f.ker by rw [e]; trivial))
  let L := minusSpace E p g
  have cl : Nat.card L = p := by
    apply card_line count
    · obtain ⟨a,ha⟩ := move
      have mem : g • a - a ∈ L := by
        change g • (g • a - a) = -(g • a - a)
        rw [smul_sub,sq,neg_sub]
      intro e
      rw [e,AddSubgroup.mem_bot,sub_eq_zero] at mem
      exact ha mem
    intro e
    have h : g • P = -P := show P ∈ L by rw [e]; trivial
    exact pn (two_cancel E p h2 P (pg.symm.trans h))
  have inj : Function.Injective (f.comp L.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hxk : (x : V) ∈ f.ker := hx
    obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (mem_zmultiples_of_prime_card ck (g := (⟨P,pf⟩ : f.ker))
        (g' := (⟨x,hxk⟩ : f.ker)) (fun t => pn (congrArg Subtype.val t)))
    have eq : z • P = (x : V) := congrArg Subtype.val hz
    have fix : g • (x : V) = (x : V) := by rw [← eq,smul_comm g z P,pg]
    exact Subtype.ext (two_cancel E p h2 x (fix.symm.trans x.property))
  let e := AddEquiv.ofBijective (f.comp L.subtype)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj,cl.trans (natCard_kummerCoeff unit).symm⟩)
  refine ⟨L.subtype.comp e.symm.toAddMonoidHom,f,?_,eqv,fun x => e.apply_symm_apply x⟩
  intro h x
  have mem : h • (e.symm x : V) ∈ L := by
    rcases acts h with hh|hh
    · rw [hh]; exact (e.symm x).property
    rw [hh,show g • (e.symm x : V) = -(e.symm x : V) from (e.symm x).property]
    exact L.neg_mem (e.symm x).property
  apply congrArg Subtype.val (show e.symm (h • x) = (⟨_,mem⟩ : L) from ?_)
  apply e.injective
  rw [e.apply_symm_apply]
  change _ = f (h • (e.symm x : V))
  rw [eqv,show f (e.symm x : V) = x from e.apply_symm_apply x]

end

/-- The chart supplies the two-action hypothesis over the actual
base-changed curve, simultaneously for every ray modulus. -/
theorem RayChart.split {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [Algebra k F] {σ : K →ₐ[k] SeparableClosure k}
    {W : WeierstrassCurve k} [W.IsElliptic] {p m : ℕ} [hp : Fact p.Prime]
    {i : KolyvaginPlacePow K W p (m+1)} {ψ : F →ₐ[k] SeparableClosure k}
    {w : HeightOneSpectrum (𝓞 F)} {g : AbsoluteGaloisGroup F}
    (chart : RayChart σ W i F ψ w g) (h2 : p ≠ 2) : Nonempty (RaySplit (W⁄F) p) := by
  let e := torsionEquiv k F ψ W p
  let ρ := absoluteGaloisGroupEquivFixingSubgroup k F ψ
  have eq (h : AbsoluteGaloisGroup F) (x : W.TorsionCoeff p) :
      e ((ρ h : AbsoluteGaloisGroup k) • x) = h • e x := torsionEquiv_smul k F ψ W p h x
  apply split_of_involution _ _ g h2
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← eq,← eq]
    apply congrArg e
    have dv : p ∣ p^(m+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
    apply torsionCoeffCastIncl_injective W dv
    rw [torsionCoeffCastIncl_smul,torsionCoeffCastIncl_smul]
    exact chart.square _
  · obtain ⟨x,hx⟩ := chart.nonscalar 1 (by simp)
    refine ⟨e x,fun h => hx ?_⟩
    rw [one_smul]
    exact e.injective ((eq g x).trans h)
  · obtain ⟨x,hx⟩ := chart.nonscalar (-1) (by simp)
    refine ⟨e x,fun h => hx ?_⟩
    rw [neg_one_smul]
    apply e.injective
    rw [eq,h,map_neg]
  intro h
  rcases (chart.action _).mp (ρ h).property with t|t
  · left
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← eq,t]
  right
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← eq,← eq,t]

end TauTrack.Corners.InertTwists
