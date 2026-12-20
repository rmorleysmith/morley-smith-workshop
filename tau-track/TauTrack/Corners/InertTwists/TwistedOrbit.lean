/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistedSystem

/-!
# The bottom trace is one character sum

Tracing after twisting computes the unnormalised genus-character sum.
In particular, passing through the Hilbert class field introduces no
extra factor in the point whose divisibility matters for descent.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

section Trace

variable {K : Type} [Field K] (V : WeierstrassCurve K)
  {L M : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K L] [IsAbelianGalois K L]
  [FiniteDimensional K M] [IsAbelianGalois K M]

theorem absolute_relTrace [Fintype (AbelianGal K L)] [Fintype (AbelianGal K M)]
    (a : L ≤ M) (P : (V⁄M).toAffine.Point) :
    (abelianGaloisLevel V L).incl (∑ σ : AbelianGal K L, σ • relTrace V a P) =
      (abelianGaloisLevel V M).incl (∑ σ : AbelianGal K M, σ • P) := by
  let f := abelianGalProj a
  choose s hs using abelianGalProj_surjective a
  let e : AbelianGal K L × f.ker ≃ AbelianGal K M :=
    { toFun := fun z => s z.1 * z.2.val
      invFun := fun x => (f x, ⟨(s (f x))⁻¹ * x, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, show f (s (f x)) = f x from hs _, inv_mul_cancel]⟩)
      left_inv := fun z => by
        have h : f (s z.1 * z.2.val) = z.1 := by
          rw [map_mul, MonoidHom.mem_ker.mp z.2.property, mul_one]; exact hs _
        apply Prod.ext
        · exact h
        · apply Subtype.ext
          exact show (s (f (s z.1 * z.2.val)))⁻¹ * (s z.1 * z.2.val) = z.2.val by
            rw [h, inv_mul_cancel_left]
      right_inv := fun _ => mul_inv_cancel_left _ _ }
  rw [← Equiv.sum_comp e (fun σ => σ • P), Fintype.sum_prod_type, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have he := incl_smul_relTrace V a P (s σ)
  rw [hs, orbitSum, Finset.smul_sum] at he
  exact he.trans (congrArg (abelianGaloisLevel V M).incl
    (Finset.sum_congr rfl fun i _ => (mul_smul (s σ) i.val P).symm))

variable {V} {W : WeierstrassCurve K} {α : SeparableClosure K}

theorem TwistMap.signed_orbit (d : TwistMap V W α) (ha : α ∈ M)
    (σ : AbelianGal K M) (P : (V⁄M).toAffine.Point) :
    (abelianGaloisLevel W M).incl (σ • d.atLevel ha P) =
      d.e ((abelianGaloisLevel V M).incl
        (if σ.val ⟨α, ha⟩ = ⟨α, ha⟩ then σ • P else -(σ • P))) := by
  obtain ⟨g, rfl⟩ := (abelianGaloisLevel V M).res_surjective σ
  have he : ((abelianGaloisLevel V M).res g).val ⟨α, ha⟩ = ⟨α, ha⟩ ↔ g α = α := by
    rw [← Subtype.val_inj]
    exact (congrArg (· = α) (AlgEquiv.restrictNormal_commutes g M ⟨α, ha⟩)).to_iff
  rw [show (abelianGaloisLevel V M).res g = (abelianGaloisLevel W M).res g from rfl,
    GaloisLevel.incl_smul, d.incl_atLevel]
  change _ = d.e ((abelianGaloisLevel V M).incl
    (if ((abelianGaloisLevel V M).res g).val ⟨α, ha⟩ = ⟨α, ha⟩ then
      (abelianGaloisLevel V M).res g • P else -((abelianGaloisLevel V M).res g • P)))
  by_cases hg : g α = α
  · rw [ite_eq_left (he.mpr hg), GaloisLevel.incl_smul, d.action, ite_eq_left hg]
  · rw [ite_eq_right (mt he.mp hg), map_neg, map_neg, GaloisLevel.incl_smul,
      d.action, ite_eq_right hg, neg_neg]

/-- The character is read directly on the root in the finite extension. -/
def genusSum [Fintype (AbelianGal K M)] (ha : α ∈ M) (P : (V⁄M).toAffine.Point) :=
  ∑ σ : AbelianGal K M, if σ.val ⟨α, ha⟩ = ⟨α, ha⟩ then σ • P else -(σ • P)

theorem TwistMap.trace_genusSum [Fintype (AbelianGal K M)]
    (d : TwistMap V W α) (ha : α ∈ M) (P : (V⁄M).toAffine.Point) :
    (abelianGaloisLevel W M).incl (∑ σ : AbelianGal K M, σ • d.atLevel ha P) =
      d.e ((abelianGaloisLevel V M).incl (genusSum (V := V) ha P)) := by
  rw [genusSum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ => d.signed_orbit ha σ P

end Trace

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  (D : ReadySource hK hd N q E W)

/-- One sum over K[q], displayed at q·1 to avoid a dependent field cast. -/
theorem ReadySource.basePoint_genusSum :
    letI : Finite (AbelianGal K (ringClassFieldOf K (q*1))) :=
      Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
    letI : Fintype (AbelianGal K (ringClassFieldOf K (q*1))) := Fintype.ofFinite _
    (W⁄K).basePointCoeff D.basePoint =
      D.d.e ((abelianGaloisLevel (E⁄K) (ringClassFieldOf K (q*1))).incl
        (genusSum (V := E⁄K) (ringClassFieldOf_le hK (dvd_mul_right q 1) D.mem)
          (D.upper 1 D.hN1))) := by
  let _ : Finite (AbelianGal K (ringClassFieldOf K (q*1))) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K (q*1))) := Fintype.ofFinite _
  let _ : Finite (AbelianGal K (ringClassFieldOf K 1)) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K 1)) := Fintype.ofFinite _
  have h := (exists_basePointCoeff_eq_incl_sum (W⁄K) (ringClassFieldOf K 1)
    (D.point 1 D.hN1)).choose_spec
  refine h.trans ?_
  simp only [PrimeSource.point, Nat.cast_one, legendreSym.at_one, one_zsmul, PrimeSource.unsigned]
  rw [absolute_relTrace, D.d.trace_genusSum]

end TauTrack.Corners.InertTwists
