/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.CMChart

/-!
# A fresh inert prime above an arbitrary starting conductor

Adapt HeegnerBridge.System.trace_systemPoint to allow the starting conductor
to contain split factors. The generator is only needed to compare with the
Hecke orbit, and drops out of the result.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open scoped MatrixGroups Manifold

section

variable {K : Type} [Field K] (V : WeierstrassCurve K)
  {L M : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K L] [IsAbelianGalois K L]
  [FiniteDimensional K M] [IsAbelianGalois K M]

theorem orbitSum_eq_powers (h : L ≤ M) (P : (V⁄M).toAffine.Point)
    (σ : AbelianGal K M) (hσ : σ ∈ (abelianGalProj h).ker)
    {k : ℕ} (ho : orderOf σ = k) (hc : Nat.card (abelianGalProj h).ker = k) :
    orbitSum V h P = ∑ i ∈ Finset.range k, (σ ^ (i+1)) • P := by
  rw [Finset.sum_range]
  let e : Fin k → (abelianGalProj h).ker := fun i => ⟨σ ^ (i.val+1), Subgroup.pow_mem _ hσ _⟩
  have bij : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j he => ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]⟩
    have he' : σ ^ (i.val+1) = σ ^ (j.val+1) := congrArg Subtype.val he
    rw [pow_succ, pow_succ, mul_left_inj] at he'
    exact Fin.ext (pow_injOn_Iio_orderOf (x := σ) (ho.symm ▸ i.isLt) (ho.symm ▸ j.isLt) he')
  exact (Fintype.sum_bijective e bij _ _ fun _ => rfl).symm

end

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2)
  (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)

include hK hdiscr in
theorem inertKernel (f g r : ℕ) [NeZero f] [NeZero g] [Fact r.Prime]
    (he : g = f * r) (hr : ¬ r ∣ f)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = Ideal.span {(r : 𝓞 K)}) :
    let G := (abelianGalProj (ringClassFieldOf_le hK (show f ∣ g by rw [he]; exact dvd_mul_right _ _))).ker
    Nat.card G = r + 1 ∧ IsCyclic G := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  subst g
  let L := ringClassFieldOf K f
  let M := ringClassFieldOf K (f*r)
  let e := kerAbelianGalProjEquiv (ringClassFieldOf_le hK (dvd_mul_right f r))
  dsimp only
  constructor
  · rw [Nat.card_congr e.toEquiv,
      Nat.card_congr (IntermediateField.fixingSubgroupEquiv (L.comap M.val)).toEquiv,
      IsGalois.card_aut_eq_finrank]
    exact finrank_ringClassFieldOf_mul_over hK f hr (hw ▸ w.isPrime) (Or.inr hdiscr)
  · have := isCyclic_fixingSubgroup_ringClassFieldOf_mul hK f hr hw
    exact isCyclic_of_injective e.toMonoidHom e.injective

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {N : ℕ} [Fact N.Prime] [NeZero N] (B : CMChart N E)
  (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
  (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)

def cmPoint (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) :
    ((E⁄K)⁄(ringClassFieldOf K f)).toAffine.Point :=
  B.point hK ψ H f hf (Or.inr hdiscr) (cls_ne_cls'_of_one hK H hN1 hnd1 f hf) 1

theorem trace_cmPoint (f g r : ℕ) [NeZero f] [NeZero g] [Fact r.Prime]
    (he : g = f * r) (hr : ¬ r ∣ f)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = Ideal.span {(r : 𝓞 K)})
    (hf : ¬ N ∣ f) (hg : ¬ N ∣ g) (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (r : ℤ),
      B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero) A • τ) =
        a • B.pointC τ) :
    relTrace (E⁄K) (ringClassFieldOf_le hK (show f ∣ g by rw [he]; exact dvd_mul_right _ _))
        (cmPoint hK hdiscr B ψ H hN1 hnd1 g hg) =
      a • cmPoint hK hdiscr B ψ H hN1 hnd1 f hf := by
  let b := ringClassFieldOf_le hK (show f ∣ g by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨hc, hcyc⟩ := inertKernel hK hdiscr f g r he hr w hw
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (abelianGalProj b).ker)
  have ho : orderOf σ.val = r + 1 := (Subgroup.orderOf_coe σ).trans (hσ.trans hc)
  apply (abelianGaloisLevel (E⁄K) (ringClassFieldOf K f)).incl_injective
  rw [incl_relTrace, orbitSum_eq_powers _ b _ σ.val σ.property ho hc, map_zsmul]
  apply mapPointCoeffToC_injective E K ψ
  rw [mapPointCoeffToC_incl, map_zsmul, mapPointCoeffToC_incl, map_sum]
  unfold cmPoint
  rw [B.map_complex hK ψ H f _ _ _ 1 (heegnerTau_spec hK ψ H f hf 1)]
  exact B.sum_powers hK ψ H f r g he hr (hw ▸ w.isPrime) hf hg
    (Or.inr hdiscr) (Or.inr hdiscr) (cls_ne_cls'_of_one hK H hN1 hnd1 _ hf)
    (cls_ne_cls'_of_one hK H hN1 hnd1 _ hg) a hHecke σ.val σ.property ho

end TauTrack.Corners.InertTwists
