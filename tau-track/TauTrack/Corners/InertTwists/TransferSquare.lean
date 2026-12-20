/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayOrigin
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension

/-!
# Localizing an embedding and its stabilizer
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

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 6000
set_option quotPrecheck false

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (ψ : F →ₐ[k] SeparableClosure k)
    (v : HeightOneSpectrum (𝓞 k))
    (ι : SeparableClosure k →ₐ[k] SeparableClosure (v.adicCompletion k))

local notation "G" => AbsoluteGaloisGroup k
local notation "U" => ψ.fieldRange.fixingSubgroup
local notation "L" => v.adicCompletion k
local notation "H" => AbsoluteGaloisGroup L

variable (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
local notation "M" => w.adicCompletion F
variable (φw : w.adicCompletion F →ₐ[v.adicCompletion k] SeparableClosure (v.adicCompletion k))

/-- A local embedding is determined on the global subfield, by the
semilocal tensor product decomposition. No normality is needed. -/
theorem extension_unique (φw' : M →ₐ[L] SeparableClosure L)
    (eq : ∀ x, φw (algebraMap F M x) = φw' (algebraMap F M x)) : φw = φw' := by
  let i : {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver v.asIdeal} := ⟨w,inferInstance⟩
  let e := v.adicCompletionSemilocalEquiv k (𝓞 F) F
  have all (z) : φw (e z i) = φw' (e z i) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,Pi.add_apply,ha,hb]
    | tmul a x =>
      rw [HeightOneSpectrum.adicCompletionSemilocalEquiv_tmul,map_mul,map_mul]
      exact congrArg₂ (· * ·) ((φw.commutes a).trans (φw'.commutes a).symm) (eq x)
  apply AlgHom.ext
  intro x
  obtain ⟨z,hz⟩ := e.surjective (Pi.single i x)
  have h := all z
  rwa [hz,Pi.single_eq_same] at h

variable (t : AbsoluteGaloisGroup k)
    (ext : ∀ x, ι (t (ψ x)) = φw (algebraMap F (w.adicCompletion F) x))

include ext in
theorem local_square :
    ∃ r : SeparableClosure F →ₐ[F] SeparableClosure M,
      ∀ x, sepEquiv L M φw (ι (t x)) = r (sepEquiv k F ψ x) := by
  let a := sepEquiv k F ψ
  let b := sepEquiv L M φw
  let f := ι.comp t.toAlgHom
  let r : SeparableClosure F →ₐ[F] SeparableClosure M :=
    { toRingHom := b.toRingEquiv.toRingHom.comp (f.toRingHom.comp a.symm.toRingEquiv.toRingHom)
      commutes' := by
        intro x
        change b (ι (t (a.symm (algebraMap F _ x)))) = _
        have ha : a.symm (algebraMap F _ x) = ψ x := by
          apply a.injective
          rw [AlgEquiv.apply_symm_apply]
          exact (separableClosureRingEquiv_symm_apply_eq_algebraMap k F ψ x).symm
        rw [ha,ext,IsScalarTower.algebraMap_apply F M (SeparableClosure M)]
        exact separableClosureRingEquiv_symm_apply_eq_algebraMap L M φw _ }
  refine ⟨r,fun x => ?_⟩
  change b (ι (t x)) = b (ι (t (a.symm (a x))))
  rw [AlgEquiv.symm_apply_apply]

include ext in
theorem local_stabilizer (g : H) :
    t⁻¹ * absoluteGaloisGroupMap ι g * t ∈ U ↔ g ∈ φw.fieldRange.fixingSubgroup := by
  have agrees (x : F) :
      (t⁻¹ * absoluteGaloisGroupMap ι g * t) (ψ x) = ψ x ↔
        g (φw (algebraMap F M x)) = φw (algebraMap F M x) := by
    change t.symm (absoluteGaloisGroupMap ι g (t (ψ x))) = ψ x ↔ _
    rw [AlgEquiv.symm_apply_eq,← (show Function.Injective ι from ι.injective).eq_iff,absoluteGaloisGroupMap_commutes,ext]
  rw [IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    have e : g.toAlgHom.comp φw = φw := extension_unique v w _ _
      (fun x => (agrees x).mp (h _ ⟨x,rfl⟩))
    rintro _ ⟨x,rfl⟩
    exact AlgHom.congr_fun e x
  rintro h _ ⟨x,rfl⟩
  exact (agrees x).mpr (h _ ⟨_,rfl⟩)

end TauTrack.Corners.InertTwists
