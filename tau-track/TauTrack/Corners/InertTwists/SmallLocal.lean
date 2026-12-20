/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SingletonExponent
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.KolyvaginDeep.FiniteSingularDeep
import all TauTrack.KolyvaginDeep.KolyvaginPlacePow

/-!
# Small local classes at a Kolyvagin prime

Use the local Euler characteristic and trivial action on torsion.
The coefficient descent adapts KolyvaginDeep/FiniteSingularDeep, using
local injectivity in place of the global no-torsion hypothesis.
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

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] {M N : ℕ}

theorem local_order_card (ℓ : KolyvaginPlacePow K W p N) (h : M ≤ N) :
    Nat.card (LocalH1Pow W p M ℓ) = (p^M)^4 := by
  let F := ℓ.w.adicCompletion K
  let E := (W⁄K)⁄F
  let := HeightOneSpectrum.finitePadicExtension ℓ.w
  let q := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hn : ¬ (q : ℕ) ∣ p^M := fun hd => ℓ.isKolyvagin.not_dvd (q.2.dvd_of_dvd_pow hd)
  have hu : IsUnit ((p^M : ℕ) : F) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)).isUnit
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have heq : AddSubgroup.torsionBy E.toAffine.Point (p ^ M : ℕ) ≃ E.TorsionCoeff (p ^ M) :=
    (E.baseTorsionEquivInvariants (p ^ M)).toEquiv.trans
      { toFun := Subtype.val
        invFun := fun T ↦ ⟨T, fun g ↦ (ℓ.ofLe h).smul_torsionCoeff_base_eq_self T g⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  change Nat.card (H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p^M))) = _
  rw [natCard_H1_torsionCoeff_of_not_dvd E q hn hu, Nat.card_congr heq,
    E.natCard_torsionCoeff hu, ← pow_mul]

omit [W.IsElliptic] in
private theorem small_lift (ℓ : KolyvaginPlacePow K W p N) (hMN : M ≤ N)
    {c : LocalH1Pow W p N ℓ} (hc : p^M • c = 0) :
    ∃ c' : LocalH1Pow W p M ℓ, h1PowIncl ((W⁄K)⁄(ℓ.w.adicCompletion K)) hMN c' = c := by
  let F := ℓ.w.adicCompletion K
  let E := (W⁄K)⁄F
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨P,hP⟩ := hc
    have hz (g : AbsoluteGaloisGroup F) :
        p^M • ((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p^N)) g).1 = 0 := by
      have he := congrArg (fun f : AbsoluteGaloisGroup F → E.TorsionCoeff (p^N) => (f g).1) hP
      exact he.symm.trans (show (g • P - P).1 = 0 by rw [ℓ.smul_torsionCoeff_base_eq_self, sub_self]; rfl)
    let f : AbsoluteGaloisGroup F → E.TorsionCoeff (p^M) := fun g =>
      ⟨((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p^N)) g).1,
        AddSubgroup.torsionBy.nsmul_iff.mpr (hz g)⟩
    have hf : Continuous f := by
      rw [continuous_discrete_rng]
      intro y
      have he : f ⁻¹' {y} =
          (z : AbsoluteGaloisGroup F → E.TorsionCoeff (p^N)) ⁻¹' {torsionCoeffPowIncl E hMN y} := by
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor <;> intro h <;> have e := congrArg Subtype.val h <;> exact Subtype.ext e
      rw [he]
      exact (isOpen_discrete _).preimage (mem_Z1_iff.mp z.2).1
    have hf' : groupCohomology.IsCocycle₁ f := by
      intro g h
      have e := congrArg Subtype.val ((mem_Z1_iff.mp z.2).2 g h)
      exact Subtype.ext e
    let t : Z1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p^M)) := ⟨f,mem_Z1_iff.mpr ⟨hf,hf'⟩⟩
    refine ⟨(t : H1 _ _), ?_⟩
    rw [h1PowIncl, explicitCoeff1_mk]
    rfl

theorem small_local_divisible (ℓ : KolyvaginPlacePow K W p N) (h : M+1 = N)
    {v : LocalH1Pow W p N ℓ} (hv : p^M • v = 0) : ∃ u, p • u = v := by
  subst N
  let V := LocalH1Pow W p (M+1) ℓ
  have hc := local_order_card ℓ le_rfl
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [show Nat.card V = _ from hc]; exact pow_ne_zero _ (pow_ne_zero _ hp.out.ne_zero))
  let f := nsmulAddMonoidHom (α := V) p
  let g := nsmulAddMonoidHom (α := V) (p^M)
  have aux (i : ℕ) (hi : i ≤ M+1) :
      Nat.card (nsmulAddMonoidHom (α := V) (p^i)).ker ≤ (p^i)^4 := by
    let j := h1PowIncl (p := p) ((W⁄K)⁄(ℓ.w.adicCompletion K)) hi
    have hf : Finite (LocalH1Pow W p i ℓ) :=
      Nat.finite_of_card_ne_zero (by rw [local_order_card ℓ hi]; exact pow_ne_zero _ (pow_ne_zero _ hp.out.ne_zero))
    rw [← local_order_card ℓ hi]
    exact le_trans (AddSubgroup.card_le_of_le (show _ ≤ j.range from
      fun _ hu => small_lift ℓ hi hu)) (Nat.card_le_card_of_surjective j.rangeRestrict j.rangeRestrict_surjective)
  have hk : Nat.card f.ker ≤ p^4 := by have e := aux 1 (by omega); rw [pow_one] at e; exact e
  have hl : f.range ≤ g.ker := by
    rintro _ ⟨x,rfl⟩
    change p^M • (p • x) = 0
    rw [← mul_smul, ← pow_succ]
    exact pow_nsmul_eq_zero_of_zmodModule (N := M+1) (p := p) x
  have he : f.range = g.ker := by
    apply AddSubgroup.eq_of_le_of_card_ge hl
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hp.out.pos 4)
    apply le_trans (Nat.mul_le_mul_left _ (aux M (by omega)))
    rw [← mul_pow, mul_comm p, ← pow_succ, ← hc, ← AddSubgroup.card_ker_mul_card_range f]
    exact Nat.mul_le_mul_right _ hk
  exact (show v ∈ f.range by rw [he]; exact hv)

end TauTrack.Corners.InertTwists
