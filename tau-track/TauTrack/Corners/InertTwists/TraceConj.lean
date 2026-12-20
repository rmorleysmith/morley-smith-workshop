/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RelativeTrace
public import TauTrack.HeegnerBridge.SystemConj

/-!
# Dihedral conjugation commutes with every relative ring class trace

The anticyclotomic action inverts each element of the restriction kernel.
Inversion just reindexes the sum. There is no division by the kernel order.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ}
    {τ : AbsoluteGaloisGroup ℚ}

    (hK : Module.finrank ℚ K = 2) (W : WeierstrassCurve ℚ)
    (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup)
    {f g : ℕ} [NeZero f] [NeZero g]

include hK hτ in
theorem conj_incl_smul {P Q : ((W⁄K)⁄(ringClassFieldOf K g)).toAffine.Point}
    (he : conjPoint ℚ K σ₀ W τ ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K g)).incl P) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K g)).incl Q)
    (a : AbelianGal K (ringClassFieldOf K g)) :
    conjPoint ℚ K σ₀ W τ ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K g)).incl (a • P)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K g)).incl (a⁻¹ • Q) := by
  obtain ⟨b,hb⟩ := (abelianGaloisLevel (W⁄K) (ringClassFieldOf K g)).res_surjective a⁻¹
  have hc := abelianGaloisLevel_res_conjGal_ringClassFieldOf σ₀ hK (W⁄K) g hτ b
  rw [hb, inv_inv] at hc
  rw [← hc, GaloisLevel.incl_smul, conjPoint_smul, he, ← GaloisLevel.incl_smul, hb, hc]

include hK hτ in
theorem conj_relTrace (l : ringClassFieldOf K f ≤ ringClassFieldOf K g)
    {P Q : ((W⁄K)⁄(ringClassFieldOf K g)).toAffine.Point}
    (he : conjPoint ℚ K σ₀ W τ ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K g)).incl P) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K g)).incl Q) :
    conjPoint ℚ K σ₀ W τ ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl
      (relTrace (W⁄K) l P)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl (relTrace (W⁄K) l Q) := by
  rw [incl_relTrace, incl_relTrace, orbitSum, orbitSum, map_sum, map_sum, map_sum]
  exact Fintype.sum_equiv (Equiv.inv (abelianGalProj l).ker) _ _
    (fun a => conj_incl_smul hK W hτ he a.val)

omit [NumberField K] [IsGalois ℚ K] in
theorem relTrace_smul {V : WeierstrassCurve K}
    {L M : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K M] [IsAbelianGalois K M]
    (l : L ≤ M) (a : AbelianGal K M) (P : (V⁄M).toAffine.Point) :
    relTrace V l (a • P) = abelianGalProj l a • relTrace V l P := by
  apply (abelianGaloisLevel V L).incl_injective
  rw [incl_relTrace, incl_smul_relTrace, orbitSum, orbitSum, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm i.val a P

include hK hτ in
theorem conj_signed_trace (l : ringClassFieldOf K f ≤ ringClassFieldOf K g)
    (c : ℤ) (a : AbelianGal K (ringClassFieldOf K g))
    {P T : ((W⁄K)⁄(ringClassFieldOf K g)).toAffine.Point}
    (he : conjPoint ℚ K σ₀ W τ ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K g)).incl P) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K g)).incl ((-1 : ℤ) • a • P + T)) :
    conjPoint ℚ K σ₀ W τ ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl
      (c • relTrace (W⁄K) l P)) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl
        ((-1 : ℤ) • abelianGalProj l a • (c • relTrace (W⁄K) l P) + c • relTrace (W⁄K) l T) := by
  rw [map_zsmul, map_zsmul, conj_relTrace hK W hτ l he, ← map_zsmul, map_add,
    map_zsmul (relTrace (W⁄K) l), relTrace_smul, smul_add, neg_one_zsmul, neg_one_zsmul,
    smul_neg, smul_comm c (abelianGalProj l a)]

end TauTrack.Corners.InertTwists
