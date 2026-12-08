import TauCeti.NumberTheory.LFunctions.Grossencharacter.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# Idele class characters from ideal data: the descent

Let `K` be a number field and `𝔪` a modulus. Hecke's characters were first given on ideals: a
homomorphism `Ψ` on the fractional ideals prime to `𝔪`, together with an infinity type
`n : (K →+* ℂ) → ℤ`, such that on the principal ideals of the ray

  `Ψ((β)) · ∏_w σ_w(β)^{n σ_w} · conj(σ_w β)^{n σ̄_w} = 1`   (`β ≡ 1 mod^× 𝔪`),

the product running over the infinite places `w`, `σ_w = w.embedding`, `σ̄_w` its conjugate
(`IdealData`, `archValue`). This file builds from such data a continuous character of the idele
class group, Chevalley's form of the same object.

* `zConjPow a b`: `z ↦ z^a conj(z)^b` on `ℂˣ`; `archAt n w`: its transport to `K_wˣ` along the
  extension `K_w → ℂ` of `σ_w`; `archChar n`: the product of the `archAt n w` over all infinite
  places, a continuous character of the ideles (`continuous_archChar`), with
  `archChar_unitEmbedding`: on a principal idele it is `archValue n β`.
* `IdealData.onCongr`: on the ideles congruent to one modulo `𝔪`, the character
  `x ↦ Ψ(ideal of x_f) · archChar n x`. It is trivial on the principal ideles congruent to one
  (`onCongr_unitEmbedding`): this is the compatibility on the ray.
* `IdealData.toIdele`: every idele is congruent to one after multiplication by a principal idele
  (TauCeti's weak approximation `exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup`), and the
  value does not depend on the principal idele (`toIdeleFun_eq`). So `onCongr` extends to a
  homomorphism of the idele group, trivial on the principal ideles (`toIdele_unitEmbedding`).
* `IdealData.continuous_toIdele`: on the open congruence subgroup the ideal is trivial and the
  character is `archChar n`; a homomorphism continuous at `1` is continuous.
* `IdealData.toHeckeCharacter`: the descent to the idele class group, a TauCeti
  `HeckeCharacter K`, with `toHeckeCharacter_mk_of_mem`: on the class of an idele congruent to one
  it is `Ψ(ideal of x_f) · archChar n x`.

The descent follows the construction of TauCeti's `rayClassQuotient`
(`Ideles/Ray/ClassQuotient.lean`), with the ray class of the ideal replaced by the value of `Ψ`
times the archimedean factor.

Classical sources: E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur
Verteilung der Primzahlen*, Math. Z. 1 (1918), 357–376, and 6 (1920), 11–51; C. Chevalley,
*La théorie du corps de classes*, Ann. of Math. 41 (1940), 394–418; J. Neukirch, *Algebraic
Number Theory*, Chapter VI, §1, and Chapter VII, §6, Proposition (6.11).
-/

noncomputable section

namespace TauTrack.Grossen

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields
open scoped NumberField ComplexConjugate nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-! ### The archimedean factor -/

/-- `z ↦ z^a conj(z)^b` on `ℂˣ`. -/
def zConjPow (a b : ℤ) : ℂˣ →* ℂˣ :=
  zpowGroupHom a * (zpowGroupHom b).comp (Units.map (starRingEnd ℂ).toMonoidHom)

theorem zConjPow_apply (a b : ℤ) (z : ℂˣ) :
    zConjPow a b z = z ^ a * Units.map (starRingEnd ℂ).toMonoidHom z ^ b :=
  rfl

theorem coe_zConjPow_apply (a b : ℤ) (z : ℂˣ) :
    (zConjPow a b z : ℂ) = (z : ℂ) ^ a * conj (z : ℂ) ^ b := by
  simp [zConjPow_apply, Units.val_zpow_eq_zpow_val]

theorem continuous_zConjPow (a b : ℤ) : Continuous (zConjPow a b) := by
  have h : Continuous (Units.map (starRingEnd ℂ).toMonoidHom) :=
    Continuous.units_map _ Complex.continuous_conj
  exact (continuous_zpow a).mul ((continuous_zpow b).comp h)

/-- The archimedean factor at an infinite place `w`, on `K_wˣ`: `u ↦ ι(u)^a conj(ι u)^b`, with
`ι : K_w → ℂ` the extension of `σ_w = w.embedding`, `a = n σ_w` and `b = n σ̄_w`. -/
def archAt (n : AlgebraicInfinityType K) (w : InfinitePlace K) : w.Completionˣ →* ℂˣ :=
  (zConjPow (n w.embedding) (n (ComplexEmbedding.conjugate w.embedding))).comp
    (Units.map (Completion.extensionEmbedding w).toMonoidHom)

omit [NumberField K] in
theorem continuous_archAt (n : AlgebraicInfinityType K) (w : InfinitePlace K) :
    Continuous (archAt n w) :=
  (continuous_zConjPow _ _).comp
    (Continuous.units_map _ (Completion.isometry_extensionEmbedding w).continuous)

/-- The archimedean character of the ideles: the product over the infinite places of the
archimedean factors of the coordinates. -/
def archChar (n : AlgebraicInfinityType K) : IdeleGroup (𝓞 K) K →* ℂˣ :=
  ∏ w : InfinitePlace K, (archAt n w).comp w.ideleInfiniteCoord

theorem archChar_apply (n : AlgebraicInfinityType K) (x : IdeleGroup (𝓞 K) K) :
    archChar n x = ∏ w : InfinitePlace K, archAt n w (w.ideleInfiniteCoord x) := by
  simp [archChar]

theorem continuous_archChar (n : AlgebraicInfinityType K) : Continuous (archChar n) := by
  have h : ⇑(archChar n) = fun x ↦ ∏ w : InfinitePlace K, archAt n w (w.ideleInfiniteCoord x) :=
    funext (archChar_apply n)
  rw [h]
  exact continuous_finsetProd _ fun w _ ↦
    (continuous_archAt n w).comp w.continuous_ideleInfiniteCoord

omit [NumberField K] in
/-- The extension of `σ_w` to `K_w` restricts to `σ_w` on `K`. -/
theorem extensionEmbedding_algebraMap (w : InfinitePlace K) (x : K) :
    Completion.extensionEmbedding w (algebraMap K w.Completion x) = w.embedding x := by
  rw [Completion.algebraMap_apply_eq_coe, Completion.extensionEmbedding_coe, WithAbs.equiv_apply,
    WithAbs.ofAbs_toAbs]

/-- The archimedean value of `β ∈ Kˣ`: `∏_w σ_w(β)^{n σ_w} conj(σ_w β)^{n σ̄_w}`. -/
def archValue (n : AlgebraicInfinityType K) (β : Kˣ) : ℂˣ :=
  ∏ w : InfinitePlace K, zConjPow (n w.embedding) (n (ComplexEmbedding.conjugate w.embedding))
    (Units.map w.embedding.toMonoidHom β)

/-- On a principal idele the archimedean character is the archimedean value. -/
theorem archChar_unitEmbedding (n : AlgebraicInfinityType K) (β : Kˣ) :
    archChar n (IdeleGroup.unitEmbedding (𝓞 K) K β) = archValue n β := by
  rw [archChar_apply, archValue]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [InfinitePlace.ideleInfiniteCoord_unitEmbedding, archAt, MonoidHom.comp_apply]
  congr 1
  exact Units.ext (by simp [extensionEmbedding_algebraMap])

/-! ### Ideal data -/

/-- **Hecke's ideal data** for a modulus `𝔪`: a character `ideal` of the fractional ideals prime to
`𝔪` and an infinity type `infType`, compatible on the ray: for `β ≡ 1 mod^× 𝔪`,
`Ψ((β)) · archValue n β = 1`. -/
structure IdealData (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) where
  /-- The character on the fractional ideals prime to `𝔪`. -/
  ideal : idealsPrimeTo 𝔪 →* ℂˣ
  /-- The exponent of each complex embedding. -/
  infType : AlgebraicInfinityType K
  /-- Hecke's compatibility on the ray. -/
  ray_compat : ∀ (β : Kˣ) (hβ : IsCongrOne 𝔪 β),
    ideal ⟨toPrincipalIdeal (𝓞 K) K β, hβ.toPrincipalIdeal_mem_idealsPrimeTo⟩ *
      archValue infType β = 1

namespace IdealData

variable {𝔪 : Modulus K} (D : IdealData K 𝔪)

/-- The ideal of the finite part of an idele congruent to one, inside the ideals prime to
`𝔪`. -/
def idealOfCongr (𝔪 : Modulus K) : ideleCongrOneSubgroup 𝔪 →* idealsPrimeTo 𝔪 :=
  MonoidHom.codRestrict
    ((toFractionalIdeal.comp (IdeleGroup.toFiniteIdele (𝓞 K) K)).comp
      (ideleCongrOneSubgroup 𝔪).subtype) (idealsPrimeTo 𝔪)
    fun x ↦ toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo x.property

theorem coe_idealOfCongr (x : ideleCongrOneSubgroup 𝔪) :
    ((idealOfCongr 𝔪 x : idealsPrimeTo 𝔪) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K x) :=
  rfl

/-- **The character on the ideles congruent to one**: `x ↦ Ψ(ideal of x_f) · archChar n x`. -/
def onCongr : ideleCongrOneSubgroup 𝔪 →* ℂˣ :=
  D.ideal.comp (idealOfCongr 𝔪) * (archChar D.infType).comp (ideleCongrOneSubgroup 𝔪).subtype

theorem onCongr_apply (x : ideleCongrOneSubgroup 𝔪) :
    D.onCongr x = D.ideal (idealOfCongr 𝔪 x) * archChar D.infType x :=
  rfl

/-- **The compatibility on the ray**: `onCongr` is trivial on the principal ideles congruent to
one. -/
theorem onCongr_unitEmbedding (β : Kˣ)
    (hβ : IdeleGroup.unitEmbedding (𝓞 K) K β ∈ ideleCongrOneSubgroup 𝔪) :
    D.onCongr ⟨_, hβ⟩ = 1 := by
  have hβ' := unitEmbedding_mem_ideleCongrOneSubgroup_iff.mp hβ
  have hI : idealOfCongr 𝔪 ⟨_, hβ⟩ =
      ⟨toPrincipalIdeal (𝓞 K) K β, hβ'.toPrincipalIdeal_mem_idealsPrimeTo⟩ :=
    Subtype.ext (by
      rw [coe_idealOfCongr]
      simp only [IdeleGroup.toFiniteIdele_unitEmbedding, toFractionalIdeal_unitEmbedding])
  rw [onCongr_apply, hI]
  exact (congrArg _ (archChar_unitEmbedding D.infType β)).trans (D.ray_compat β hβ')

/-- Two representatives of one idele class that are both congruent to one have the same value. -/
theorem onCongr_eq {x : IdeleGroup (𝓞 K) K} (α β : Kˣ)
    (hα : IdeleGroup.unitEmbedding (𝓞 K) K α * x ∈ ideleCongrOneSubgroup 𝔪)
    (hβ : IdeleGroup.unitEmbedding (𝓞 K) K β * x ∈ ideleCongrOneSubgroup 𝔪) :
    D.onCongr ⟨_, hα⟩ = D.onCongr ⟨_, hβ⟩ := by
  have hγ : IdeleGroup.unitEmbedding (𝓞 K) K (α * β⁻¹) ∈ ideleCongrOneSubgroup 𝔪 := by
    convert (ideleCongrOneSubgroup 𝔪).mul_mem hα ((ideleCongrOneSubgroup 𝔪).inv_mem hβ) using 1
    rw [map_mul, map_inv]
    group
  have hsplit : (⟨_, hα⟩ : ideleCongrOneSubgroup 𝔪) = ⟨_, hγ⟩ * ⟨_, hβ⟩ :=
    Subtype.ext (by simp only [Subgroup.coe_mul, map_mul, map_inv]; group)
  rw [hsplit, map_mul, D.onCongr_unitEmbedding, one_mul]

/-- The value at an idele, computed on a representative congruent to one. -/
def toIdeleFun (x : IdeleGroup (𝓞 K) K) : ℂˣ :=
  D.onCongr ⟨_, (exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup 𝔪 x).choose_spec⟩

theorem toIdeleFun_eq {x : IdeleGroup (𝓞 K) K} (α : Kˣ)
    (hα : IdeleGroup.unitEmbedding (𝓞 K) K α * x ∈ ideleCongrOneSubgroup 𝔪) :
    D.toIdeleFun x = D.onCongr ⟨_, hα⟩ :=
  D.onCongr_eq _ _ _ hα

/-- **The character of the idele group.** -/
def toIdele : IdeleGroup (𝓞 K) K →* ℂˣ where
  toFun := D.toIdeleFun
  map_one' := by
    rw [D.toIdeleFun_eq 1 (by simp)]
    exact (congrArg D.onCongr (Subtype.ext (by simp))).trans (map_one _)
  map_mul' x y := by
    obtain ⟨α, hα⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup 𝔪 x
    obtain ⟨β, hβ⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup 𝔪 y
    have hmul : IdeleGroup.unitEmbedding (𝓞 K) K (α * β) * (x * y) =
        IdeleGroup.unitEmbedding (𝓞 K) K α * x * (IdeleGroup.unitEmbedding (𝓞 K) K β * y) := by
      rw [map_mul, mul_mul_mul_comm]
    have hαβ : IdeleGroup.unitEmbedding (𝓞 K) K (α * β) * (x * y) ∈ ideleCongrOneSubgroup 𝔪 :=
      hmul ▸ (ideleCongrOneSubgroup 𝔪).mul_mem hα hβ
    rw [D.toIdeleFun_eq _ hαβ, D.toIdeleFun_eq _ hα, D.toIdeleFun_eq _ hβ, ← map_mul]
    exact congrArg D.onCongr (Subtype.ext hmul)

theorem toIdele_apply (x : IdeleGroup (𝓞 K) K) : D.toIdele x = D.toIdeleFun x :=
  rfl

/-- On an idele congruent to one, the character is `onCongr`. -/
theorem toIdele_of_mem {x : IdeleGroup (𝓞 K) K} (hx : x ∈ ideleCongrOneSubgroup 𝔪) :
    D.toIdele x = D.onCongr ⟨x, hx⟩ := by
  rw [toIdele_apply, D.toIdeleFun_eq 1 (by simpa using hx)]
  exact congrArg D.onCongr (Subtype.ext (by simp))

/-- The character is trivial on the principal ideles. -/
theorem toIdele_unitEmbedding (β : Kˣ) : D.toIdele (IdeleGroup.unitEmbedding (𝓞 K) K β) = 1 := by
  rw [toIdele_apply, D.toIdeleFun_eq β⁻¹ (by simp)]
  exact (congrArg D.onCongr (Subtype.ext (by simp))).trans (map_one _)

/-- On the idele congruence subgroup the ideal is trivial and the character is `archChar n`. -/
theorem toIdele_of_mem_ideleCongruenceSubgroup {x : IdeleGroup (𝓞 K) K}
    (hx : x ∈ ideleCongruenceSubgroup 𝔪) : D.toIdele x = archChar D.infType x := by
  rw [D.toIdele_of_mem (ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪 hx), onCongr_apply]
  have h1 : idealOfCongr 𝔪 ⟨x, ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪 hx⟩ = 1 :=
    Subtype.ext (by
      rw [coe_idealOfCongr, OneMemClass.coe_one]
      exact toFractionalIdeal_toFiniteIdele_eq_one_iff.mpr
        (ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hx))
  rw [h1, map_one, one_mul]

theorem continuous_toIdele : Continuous D.toIdele := by
  refine continuous_of_continuousAt_one D.toIdele ?_
  have hev : archChar D.infType =ᶠ[nhds 1] D.toIdele :=
    Filter.eventuallyEq_of_mem ((isOpen_ideleCongruenceSubgroup 𝔪).mem_nhds
      (ideleCongruenceSubgroup 𝔪).one_mem) fun x hx ↦
        (D.toIdele_of_mem_ideleCongruenceSubgroup hx).symm
  exact (continuous_archChar D.infType).continuousAt.congr hev

/-- **The Hecke character of the ideal data**: the descent of `toIdele` to the idele class
group. -/
def toHeckeCharacter : HeckeCharacter K where
  toMonoidHom := QuotientGroup.lift _ D.toIdele <| by
    rintro _ ⟨β, rfl⟩
    exact MonoidHom.mem_ker.mpr (D.toIdele_unitEmbedding β)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr D.continuous_toIdele

theorem toHeckeCharacter_mk (x : IdeleGroup (𝓞 K) K) :
    D.toHeckeCharacter (x : IdeleClassGroup (𝓞 K) K) = D.toIdele x :=
  rfl

/-- On the class of an idele congruent to one, the Hecke character is
`Ψ(ideal of x_f) · archChar n x`. -/
theorem toHeckeCharacter_mk_of_mem {x : IdeleGroup (𝓞 K) K} (hx : x ∈ ideleCongrOneSubgroup 𝔪) :
    D.toHeckeCharacter (x : IdeleClassGroup (𝓞 K) K) =
      D.ideal (idealOfCongr 𝔪 ⟨x, hx⟩) * archChar D.infType x := by
  rw [toHeckeCharacter_mk, D.toIdele_of_mem hx, onCongr_apply]

end IdealData

end TauTrack.Grossen
