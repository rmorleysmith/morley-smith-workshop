module

public import TauTrack.HodgeRho.LocalFrobenius
public import TauTrack.S56.Sha27ThreeStrictZero
public import TauCeti.NumberTheory.LocalField.RatCompletion
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension

/-!
# Minkowski for `Gal(ℚ̄/ℚ)` through the embeddings `ι_ℓ : ℚ̄ → ℚ̄_ℓ`

A character of `Gal(ℚ̄/ℚ)` with open kernel that kills `glob '' I(ℚ̄_ℓ/ℚ_ℓ)` for every prime
`ℓ` is trivial (`eq_one_of_glob_inertia`). Here `glob` is the restriction to `ℚ̄` through
`iota : ℚ̄ → ℚ̄_ℓ` (HodgeRho/LocalFrobenius), so the local inertia groups are the honest ones of
`ℚ_ℓ`, at one place above `ℓ`.

The proof transports the character to `AbsoluteGaloisGroup ℚ = Gal(ℚˢ/ℚ)` and applies S56's
`eq_one_of_forall_inertia`, whose local embeddings `τ_v : ℚˢ → ℚ_vˢ` are free data. We take
`τ_v = φ_v⁻¹ ∘ ι_ℓ`, with `φ_v : \bar{ℚ_v} ≃ \bar{ℚ_ℓ}` the identification over `ℚ_ℓ` (`ℚ_v` is a
degree-one extension of `ℚ_ℓ`, TauCeti's `instFinitePadicExtensionAdicCompletion`). An inertia
element `g` of `ℚ_v` is conjugated by `φ_v` to an inertia element `σ` of `ℚ_ℓ`
(`mem_inertiaSubgroup_iff_of_semiconj`), and the element of `G_ℚ` it induces through `τ_v` is
`glob σ` (`restrict_map_tauV`).
-/

@[expose] public section

open IsDedekindDomain NumberField TauCeti
open scoped NumberField

namespace TauTrack.LargeImage

open TauTrack.HodgeRho.LocalFrobenius

local notation "Qbar" => AlgebraicClosure ℚ

section Bridge

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- `\bar{ℚ_v} ≃ \bar{ℚ_ℓ}` over `ℚ_ℓ`, `ℓ` the prime of `v`. -/
noncomputable def algClEquiv :
    AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[ℚ_[Rat.HeightOneSpectrum.natGenerator v]]
      AlgebraicClosure ℚ_[Rat.HeightOneSpectrum.natGenerator v] :=
  IsAlgClosure.equiv _ _ _

/-- Every element of `\bar{ℚ_v}` is separable over `ℚ_v` (characteristic zero). -/
theorem mem_sepClosure (x : AlgebraicClosure (v.adicCompletion ℚ)) :
    x ∈ separableClosure (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) :=
  (mem_separableClosure_iff).2 (Algebra.IsSeparable.isSeparable _ x)

/-- `ι_ℓ` as a ring map (its `ℚ`-algebra structure is not needed below). -/
noncomputable def iotaRing (ℓ : ℕ) [Fact ℓ.Prime] : Qbar →+* AlgebraicClosure ℚ_[ℓ] :=
  (iota (p := ℓ)).toRingHom

theorem iotaRing_apply (ℓ : ℕ) [Fact ℓ.Prime] (x : Qbar) : iotaRing ℓ x = iota x :=
  rfl

/-- The ring map `τ_v = φ_v⁻¹ ∘ ι_ℓ : ℚˢ → ℚ_vˢ`. -/
noncomputable def tauVRing : SeparableClosure ℚ →+* SeparableClosure (v.adicCompletion ℚ) :=
  RingHom.codRestrict
    ((algClEquiv v).symm.toRingEquiv.toRingHom.comp
      ((iotaRing (Rat.HeightOneSpectrum.natGenerator v)).comp
        (algebraMap (SeparableClosure ℚ) Qbar)))
    (separableClosure (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)))
    fun _ ↦ mem_sepClosure v _

section NoRatAlgebra

-- the `ℚ`-algebra structures of S56's statement: those of the separable closures
attribute [-instance] DivisionRing.toRatAlgebra

/-- **The local embedding `τ_v = φ_v⁻¹ ∘ ι_ℓ : ℚˢ → ℚ_vˢ`.** -/
noncomputable def tauV : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) where
  toRingHom := tauVRing v
  commutes' q := DFunLike.congr_fun (RingHom.ext_rat
    ((tauVRing v).comp (algebraMap ℚ (SeparableClosure ℚ)))
    (algebraMap ℚ (SeparableClosure (v.adicCompletion ℚ)))) q

theorem coe_tauV (x : SeparableClosure ℚ) :
    (tauV v x : AlgebraicClosure (v.adicCompletion ℚ)) =
      (algClEquiv v).symm (iota (p := Rat.HeightOneSpectrum.natGenerator v) (x : Qbar)) :=
  rfl

/-- The conjugate `φ_v g φ_v⁻¹ ∈ Gal(\bar{ℚ_ℓ}/ℚ_ℓ)` of `g ∈ Gal(\bar{ℚ_v}/ℚ_v)`. -/
noncomputable def conjV (g : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ))) :
    Gal(AlgebraicClosure ℚ_[Rat.HeightOneSpectrum.natGenerator v]/
      ℚ_[Rat.HeightOneSpectrum.natGenerator v]) :=
  (algClEquiv v).symm.trans ((g.restrictScalars _).trans (algClEquiv v))

theorem conjV_apply (g : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)))
    (y : AlgebraicClosure ℚ_[Rat.HeightOneSpectrum.natGenerator v]) :
    conjV v g y = algClEquiv v (g ((algClEquiv v).symm y)) :=
  rfl

/-- Conjugation by `φ_v` carries inertia of `ℚ_v` into inertia of `ℚ_ℓ`. -/
theorem conjV_mem_inertia {g : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ))}
    (hg : g ∈ inertiaSubgroup (v.adicCompletion ℚ)) :
    conjV v g ∈ inertiaSubgroup ℚ_[Rat.HeightOneSpectrum.natGenerator v] :=
  (RingEquiv.mem_inertiaSubgroup_iff_of_semiconj (algClEquiv v).toRingEquiv
    (τ := g) (σ := conjV v g) fun x ↦ by
      simp only [AlgEquiv.coe_toRingEquiv, conjV_apply, AlgEquiv.symm_apply_apply]).2 hg

/-- **The element of `G_ℚ` induced by `g` through `τ_v` is `glob (φ_v g φ_v⁻¹)`.** -/
theorem restrict_map_tauV (g : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)))
    (x : Qbar) :
    DFunLike.coe (F := Gal(Qbar/ℚ)) ((absoluteGaloisGroupRestrictEquiv ℚ).symm
      (absoluteGaloisGroupMap (tauV v) (absoluteGaloisGroupRestrictEquiv _ g))) x =
      glob (conjV v g) x := by
  set x' : SeparableClosure ℚ := ⟨x, (mem_separableClosure_iff).2
    (Algebra.IsSeparable.isSeparable ℚ x)⟩
  have hx : (x' : Qbar) = x := rfl
  rw [← hx, absoluteGaloisGroupRestrictEquiv_symm_apply_coe]
  have h := congrArg (fun y : SeparableClosure (v.adicCompletion ℚ) ↦
    (y : AlgebraicClosure (v.adicCompletion ℚ)))
    (absoluteGaloisGroupMap_commutes (tauV v) (absoluteGaloisGroupRestrictEquiv _ g) x')
  simp only [coe_tauV, coe_absoluteGaloisGroupRestrictEquiv_apply] at h
  refine (iota (p := Rat.HeightOneSpectrum.natGenerator v)).injective ?_
  calc iota (p := Rat.HeightOneSpectrum.natGenerator v)
        ((absoluteGaloisGroupMap (tauV v) (absoluteGaloisGroupRestrictEquiv _ g) x' :
          SeparableClosure ℚ) : Qbar)
      = algClEquiv v (g ((algClEquiv v).symm (iota (p := Rat.HeightOneSpectrum.natGenerator v)
          (x' : Qbar)))) := by rw [← h, AlgEquiv.apply_symm_apply]
    _ = iota (glob (conjV v g) (x' : Qbar)) := by rw [iota_glob, conjV_apply]

end NoRatAlgebra

end Bridge

section Minkowski

attribute [-instance] DivisionRing.toRatAlgebra

/-- **Minkowski through `ι_ℓ`.** A homomorphism `χ : Gal(ℚ̄/ℚ) → A` that is trivial on the fixing
group of a number field `F ⊆ ℚ̄` (so continuous) and on `glob '' I_ℓ` for every prime `ℓ` is
trivial. -/
theorem eq_one_of_glob_inertia {A : Type*} [Group A] (χ : Gal(Qbar/ℚ) →* A)
    (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]
    (hF : ∀ σ ∈ F.fixingSubgroup, χ σ = 1)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (τ : Gal(AlgebraicClosure ℚ_[ℓ]/ℚ_[ℓ])),
      τ ∈ inertiaSubgroup ℚ_[ℓ] → χ (glob τ) = 1) :
    χ = 1 := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have hcont : Continuous χ := by
    refine continuous_of_continuousAt_one χ ?_
    refine (continuousAt_const (y := (1 : A))).congr ?_
    filter_upwards [F.fixingSubgroup_isOpen.mem_nhds F.fixingSubgroup.one_mem] with σ hσ
    exact (hF σ hσ).symm
  let e := absoluteGaloisGroupRestrictEquiv ℚ
  let χB : ContinuousMonoidHom (AbsoluteGaloisGroup ℚ) A :=
    { toMonoidHom := χ.comp e.symm.toMonoidHom
      continuous_toFun := hcont.comp e.symm.continuous }
  have hB : χB = 1 := by
    refine TauTrack.S56.Sha27Three.eq_one_of_forall_inertia χB (tauV) fun v g hg ↦ ?_
    obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.1 hg
    have he : e.symm (absoluteGaloisGroupMap (tauV v) (absoluteGaloisGroupRestrictEquiv _ g')) =
        glob (conjV v g') :=
      AlgEquiv.ext (restrict_map_tauV v g')
    change χ (e.symm (absoluteGaloisGroupMap (tauV v) (absoluteGaloisGroupRestrictEquiv _ g'))) = 1
    rw [he]
    exact h _ _ (conjV_mem_inertia v hg')
  ext σ
  have := DFunLike.congr_fun hB (e σ)
  change χ (e.symm (e σ)) = 1 at this
  rw [MonoidHom.one_apply]
  exact (congrArg χ (e.symm_apply_apply σ)).symm.trans this

end Minkowski

end TauTrack.LargeImage
