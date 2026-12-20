/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.HeegnerNorm

/-!
# Restriction across a fresh inert prime

For g = f r with r inert and prime to q f, restriction identifies
Gal(K[qg]/K[g]) with Gal(K[qf]/K[f]). Here q may be any positive integer.

First look in the other direction. Inertia at r maps onto Gal(K[g]/K[f])
and fixes K[qf]. So restriction from Gal(K[qg]/K[qf]) is surjective,
and both groups have order r + 1. The two kernel comparisons in a
commuting square of surjections are equivalent. This gives the desired
reindexing of the q-trace, including when q is split.
-/

@[expose] public section

open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.LocalFieldsRamification TauTrack.Kolyvagin
open NumberField IsDedekindDomain

noncomputable section

namespace TauTrack.Corners.InertTwists

section Square

variable {K : Type} [Field K]
  {A B C D : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K A] [IsAbelianGalois K A]
  [FiniteDimensional K B] [IsAbelianGalois K B]
  [FiniteDimensional K C] [IsAbelianGalois K C]
  [FiniteDimensional K D] [IsAbelianGalois K D]
  (ab : A ≤ B) (ac : A ≤ C) (bd : B ≤ D) (cd : C ≤ D)

private def restrictKernel :
    (abelianGalProj cd).ker →* (abelianGalProj ab).ker where
  toFun σ := ⟨abelianGalProj bd σ.val, by
    rw [MonoidHom.mem_ker, abelianGalProj_comp, ← abelianGalProj_comp ac cd,
      MonoidHom.mem_ker.mp σ.property, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

private theorem transpose_bijective
    (h : Function.Bijective (restrictKernel ab ac bd cd)) :
    Function.Bijective (restrictKernel ac ab cd bd) := by
  constructor
  · intro x y hxy
    have he : abelianGalProj cd x.val = abelianGalProj cd y.val :=
      congrArg Subtype.val hxy
    let z : (abelianGalProj cd).ker :=
      ⟨x.val / y.val, by rw [MonoidHom.mem_ker, map_div, he, div_self']⟩
    have hz : restrictKernel ab ac bd cd z = 1 := by
      apply Subtype.ext
      change abelianGalProj bd (x.val / y.val) = 1
      rw [map_div, MonoidHom.mem_ker.mp x.property, MonoidHom.mem_ker.mp y.property, div_self']
    have h1 := h.1 (hz.trans (map_one _).symm)
    exact Subtype.ext (div_eq_one.mp (congrArg Subtype.val h1))
  · intro x
    obtain ⟨y, hy⟩ := abelianGalProj_surjective cd x.val
    -- Correct a lift of x by the unique element of the kernel over C.
    let z : (abelianGalProj ab).ker :=
      ⟨abelianGalProj bd y, by
        rw [MonoidHom.mem_ker, abelianGalProj_comp, ← abelianGalProj_comp ac cd, hy,
          MonoidHom.mem_ker.mp x.property]⟩
    obtain ⟨u, hu⟩ := h.2 z
    have he : abelianGalProj bd u.val = abelianGalProj bd y := congrArg Subtype.val hu
    refine ⟨⟨y / u.val, by rw [MonoidHom.mem_ker, map_div, he, div_self']⟩, Subtype.ext ?_⟩
    change abelianGalProj cd (y / u.val) = x.val
    rw [map_div, MonoidHom.mem_ker.mp u.property, div_one, hy]

end Square

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2)
  (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
  (q f g r : ℕ) [NeZero q] [NeZero f] [NeZero g] [Fact r.Prime]
  (he : g = f * r) (hr : ¬ r ∣ q * f)
  (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = Ideal.span {(r : 𝓞 K)})

include hK hd he hr hw in
private theorem inert_bijective :
    Function.Bijective (restrictKernel
      (ringClassFieldOf_le hK (show f ∣ g by rw [he]; exact dvd_mul_right _ _))
      (ringClassFieldOf_le hK (dvd_mul_left f q))
      (ringClassFieldOf_le hK (dvd_mul_left g q))
      (ringClassFieldOf_le hK (show q*f ∣ q*g by rw [he, ← mul_assoc]; exact dvd_mul_right _ _))) := by
  have hf : ¬ r ∣ f := fun h => hr (dvd_mul_of_dvd_right h q)
  rw [Nat.bijective_iff_surjective_and_card]
  refine ⟨?_, ((inertKernel hK hd (q*f) (q*g) r (by rw [he, mul_assoc]) hr w hw).1).trans
    (inertKernel hK hd f g r he hf w hw).1.symm⟩
  subst g
  intro σ
  let τ : SeparableClosure K →ₐ[K] SeparableClosure (w.adicCompletion K) := IsSepClosed.lift
  obtain ⟨u, hu, hσ⟩ := inertia_surjective_ringClassFieldOf_mul hK f (Fact.out : r.Prime)
    hf hw τ ((mem_ker_abelianGalProj_iff _ σ.val).mp σ.property)
  have hnd : ¬ w.asIdeal ∣ Ideal.span {((q*f : ℕ) : 𝓞 K)} := by
    rw [hw, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
    exact fun h => hr (RingOfIntegers.natCast_dvd_natCast.mp h)
  have hfix := inertia_le_fixingSubgroup_ringClassFieldOf hK (q*f) hnd τ hu
  let L := ringClassFieldOf K (q*(f*r))
  refine ⟨⟨(AbelianGal.mulEquiv K L).symm
    (AlgEquiv.restrictNormalHom L (absoluteGaloisGroupMap τ u)), ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker, abelianGalProj_restrictNormalHom]
    apply AbelianGal.ext
    change AlgEquiv.restrictNormalHom (ringClassFieldOf K (q*f)) (absoluteGaloisGroupMap τ u) = 1
    rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
    exact hfix
  · apply Subtype.ext
    simp only [restrictKernel, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [abelianGalProj_restrictNormalHom]
    exact AbelianGal.ext hσ

/-- Restriction identifies the two q-kernels across a fresh inert r-step. -/
def conductorSquare :
    (abelianGalProj (ringClassFieldOf_le hK (dvd_mul_left g q))).ker ≃*
      (abelianGalProj (ringClassFieldOf_le hK (dvd_mul_left f q))).ker :=
  MulEquiv.ofBijective _ (transpose_bijective _ _ _ _
    (inert_bijective hK hd q f g r he hr w hw))

theorem conductorSquare_apply
    (σ : (abelianGalProj (ringClassFieldOf_le hK (dvd_mul_left g q))).ker) :
    (conductorSquare hK hd q f g r he hr w hw σ).val =
      abelianGalProj (ringClassFieldOf_le hK
        (show q*f ∣ q*g by rw [he, ← mul_assoc]; exact dvd_mul_right _ _)) σ.val := rfl

end TauTrack.Corners.InertTwists
