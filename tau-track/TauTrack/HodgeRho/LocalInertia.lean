module

public import TauTrack.HodgeRho.LocalFrobenius
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Cyclotomic
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import all TauCeti.Algebra.Module.Torsion.TateModule
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import all TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import all TauCeti.NumberTheory.LocalField.Padic
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.RepresentationTheory.RestrictScalars
import all TauCeti.RingTheory.MvPowerSeries.Primitive.Basic
import all TauCeti.RingTheory.PowerSeries.Primitive
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauTrack.HodgeRho.CMEigenbasis
import all TauTrack.HodgeRho.InertiaInvariants
import all TauTrack.HodgeRho.LocalFrobenius
import all TauTrack.S54.Gauss32
import all TauTrack.Siegel.Hodge

/-!
# The actual inertia groups at `2` and `3`

InertiaInvariants proved `dim (⋀⁴ V_ℓ)^I = 20` for any `I ⊆ Gal(ℚ̄/ℚ)` with four local properties.
Here `I` is the actual inertia group: `inertiaAt p = glob '' I(ℚ̄_p/ℚ_p)`, the image of TauCeti's
`inertiaSubgroup ℚ_[p]` under LocalFrobenius' restriction `glob` along `iota : ℚ̄ → ℚ̄_p`.

## The local properties

* (i) `chi_inertia`: **`χ_ℓ = 1` on `I_p`, `ℓ ≠ p`** (inertia fixes roots of unity of order prime
  to `p`, TauCeti's `apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one`).
* (ii) `glob_fix`, `tate_fix`: **at good reduction inertia fixes `E(ℚ̄)[n]`, `p ∤ n`**, so acts
  trivially on `T_ℓ` (Néron–Ogg–Shafarevich, TauCeti's
  `map_eq_self_of_mem_inertiaSubgroup_algebraicClosure`, pulled back along `iota`);
  `rhoR_inertia_two`, `rhoI_inertia_three`: `I_2` is trivial on `V_ρ`, `I_3` on `V_i`.
* (iii) `exists_inertia_ne`: **inertia at `p` moves every primitive `p^n`-th root of unity,
  `p^n > 2`**. Our argument: the Artin symbol of `p` is a Frobenius lift `τ₀` with `χ_p(τ₀) = 1`
  (TauCeti's local class field theory); if inertia fixed `x`, the closed stabilizer of `x` would
  contain the closure of `⟨τ₀⟩ I_p`, which is everything, while some `ρ` has `χ_p(ρ) = −1` and
  sends `x` to `x⁻¹ ≠ x`. `exists_inertia_two_moves`, `exists_inertia_three_moves`: `I_2` moves
  `i`, `I_3` moves `ρ`.
* (iv) is a named input here: an element of `I_2` fixing `i` with `ρ_i ≠ ±1` (resp. of `I_3`
  fixing `ρ`, `ρ_ρ ≠ ±1`). Classically: the Hecke character of `32a2` has conductor `(1 + i)³` and
  order `4` on the units of `ℤ_2[i]`, and that of `27a3` has conductor `(√−3)² = (3)`, order `6`
  on inertia. Witness: InertiaInvariants' `model_shape`. InertiaTwistTwo's `hdiag_two` and
  InertiaTwistThree's `hdiag_three` prove (iv), by explicit quartic and sextic twists.

## Results

`finrank_inertia_two_glob`, `finrank_inertia_three_glob`: **`dim (⋀⁴ V_ℓ)^{I_p} = 20` for the
actual inertia groups**, given (iv), `ℓ ≠ p`.

Classical sources: Serre–Tate, *Good reduction of abelian varieties* (1968); Serre, *Local
Fields*, IV §4 (cyclotomic character and inertia); Lubin–Tate (1965) for `χ_p` of the Artin
symbol of `p`.
-/

@[expose] public section

open Module TauCeti WeierstrassCurve ValuativeRel IsLocalRing
open scoped Classical TensorProduct

namespace TauTrack.HodgeRho.LocalInertia

open FourfoldClasses WedgeMonomial CMEigenbasis LocalFrobenius

local notation "Qbar" => AlgebraicClosure ℚ

variable {p : ℕ} [Fact p.Prime]

/-- **(iii) locally: inertia at `p` moves a primitive `p^n`-th root of unity, `p^n > 2`.** -/
theorem exists_inertia_ne {x : AlgebraicClosure ℚ_[p]} {n : ℕ} (hx : IsPrimitiveRoot x (p ^ n))
    (hn : 2 < p ^ n) : ∃ τ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]), τ ∈ inertiaSubgroup ℚ_[p] ∧
      τ x ≠ x := by
  by_contra! h
  have : Fact (1 < p ^ n) := ⟨by omega⟩
  obtain ⟨τ₀, hτ₀⟩ := QuotientGroup.mk_surjective
    (ClassFieldTheory.artinMap ℚ_[p] (padicPrimeUnit p))
  have hF := ClassFieldTheory.isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer ℚ_[p]
    (isUniformizer_padicPrimeUnit p) τ₀ hτ₀
  have hχ := ClassFieldTheory.localCyclotomicCharacter_artinMap_padic_uniformizer p τ₀ hτ₀
  have hspec (σ : Field.absoluteGaloisGroup ℚ_[p]) :
      DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) σ x =
        x ^ (PadicInt.toZModPow n (localCyclotomicCharacter p ℚ_[p] σ : ℤ_[p])).val :=
    cyclotomicCharacter.spec (L := AlgebraicClosure ℚ_[p]) p σ.toRingEquiv x hx.pow_eq_one
  have h0 : DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) τ₀ x = x := by
    rw [hspec, hχ, Units.val_one, map_one, ZMod.val_one, pow_one]
  let H : Subgroup (Field.absoluteGaloisGroup ℚ_[p]) :=
    MulAction.stabilizer Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]) x
  have hmem (σ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) :
      σ ∈ MulAction.stabilizer Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]) x ↔ σ x = x :=
    MulAction.mem_stabilizer_iff
  have hH : IsClosed (H : Set (Field.absoluteGaloisGroup ℚ_[p])) :=
    Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x)
  have hle : Subgroup.zpowers τ₀ ⊔ inertiaSubgroup ℚ_[p] ≤ H :=
    sup_le (Subgroup.zpowers_le.mpr ((hmem τ₀).mpr h0)) fun τ hτ ↦ (hmem τ).mpr (h τ hτ)
  have htop := hF.topologicalClosure_zpowers_sup_inertiaSubgroup
  obtain ⟨ρ, hρ⟩ := surjective_localCyclotomicCharacter_ratPadic p (-1)
  have hρx : DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) ρ x = x :=
    (hmem ρ).mp ((htop ▸ Subgroup.topologicalClosure_minimal _ hle hH) (Subgroup.mem_top ρ))
  rw [hspec, hρ] at hρx
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, hx.pow_eq_one⟩
  conv_rhs at hρx => rw [← pow_one x]
  rw [hfin.pow_eq_pow_iff_modEq, ← hx.eq_orderOf] at hρx
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hρx
  rw [ZMod.natCast_zmod_val, Units.val_neg, Units.val_one, map_neg, map_one, Nat.cast_one] at e
  have e2 : ((2 : ℕ) : ZMod (p ^ n)) = 0 := by
    rw [Nat.cast_ofNat]
    linear_combination -e
  rw [ZMod.natCast_eq_zero_iff] at e2
  exact absurd (Nat.le_of_dvd (by norm_num) e2) (by omega)

/-- **Inertia at `p` in `Gal(ℚ̄/ℚ)`** (for the place of `iota`). -/
noncomputable def inertiaAt (p : ℕ) [Fact p.Prime] : Set (Qbar ≃ₐ[ℚ] Qbar) :=
  glob '' {τ | τ ∈ inertiaSubgroup ℚ_[p]}

/-- Inertia fixes roots of unity of order prime to `p`, after restriction to `ℚ̄`. -/
theorem glob_root_inertia {τ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])}
    (hτ : τ ∈ inertiaSubgroup ℚ_[p]) {m : ℕ} (hm : m.Coprime p) {ζ : Qbar} (hζ : ζ ^ m = 1) :
    glob τ ζ = ζ := by
  refine (iota (p := p)).injective ?_
  change iota (glob τ ζ) = iota ζ
  rw [iota_glob]
  exact apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hτ (by rwa [ringChar_res])
    (by rw [← map_pow, hζ, map_one])

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type*) [Field k] [Algebra ℤ_[ℓ] k]

open FourfoldGalois in
/-- **(i) `χ_ℓ = 1` on inertia at `p ≠ ℓ`.** -/
theorem chi_inertia (hℓ : ℓ ≠ p) {τ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])}
    (hτ : τ ∈ inertiaSubgroup ℚ_[p]) : chiK ℓ k (glob τ) = 1 := by
  have hcop : ∀ n, (ℓ ^ n).Coprime p := fun n ↦
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Fact.out Fact.out).mpr hℓ)
  have h : (cyclotomicCharacter Qbar ℓ (glob τ).toRingEquiv : ℤ_[ℓ]) = (1 : ℕ) :=
    coe_cyclotomicCharacter_eq_natCast ℓ fun n t ht ↦ by
      rw [pow_one]
      exact glob_root_inertia hτ (hcop n) ht
  rw [chiK, h, Nat.cast_one, map_one]

omit [Algebra ℤ_[ℓ] k] in
/-- **Good reduction: inertia fixes prime-to-`p` torsion**, globally: TauCeti's
`map_eq_self_of_mem_inertiaSubgroup_algebraicClosure` pulled back along `iota`. -/
theorem glob_fix {E : WeierstrassCurve ℚ} (W : WeierstrassCurve 𝒪[ℚ_[p]]) (hΔ : IsUnit W.Δ)
    (hE : E⁄(AlgebraicClosure ℚ_[p]) = (W⁄ℚ_[p])⁄(AlgebraicClosure ℚ_[p]))
    {τ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])} (hτ : τ ∈ inertiaSubgroup ℚ_[p]) {n : ℕ}
    (hn : ¬ p ∣ n) {P : (E⁄Qbar).toAffine.Point} (hP : n • P = 0) :
    Affine.Point.map (glob τ).toAlgHom P = P := by
  have : IsIntegral 𝒪[ℚ_[p]] (W⁄ℚ_[p]) := ⟨⟨W, rfl⟩⟩
  have : (integralModel 𝒪[ℚ_[p]] (W⁄ℚ_[p])).IsElliptic := by
    rw [integralModel_bc]
    exact ⟨hΔ⟩
  have hn' : (n : 𝓀[ℚ_[p]]) ≠ 0 := by
    have := charP_residueField ℚ_[p] p
    rwa [ne_eq, CharP.cast_eq_zero_iff 𝓀[ℚ_[p]] p]
  set σ' : AlgebraicClosure ℚ_[p] →ₐ[ℚ] AlgebraicClosure ℚ_[p] := (τ.restrictScalars ℚ).toAlgHom
  have hcomm : (iota (p := p)).comp (glob τ).toAlgHom = σ'.comp iota :=
    AlgHom.ext fun x ↦ iota_glob τ x
  have hmap : Affine.Point.map iota (Affine.Point.map (glob τ).toAlgHom P) =
      Affine.Point.map σ' (Affine.Point.map (iota (p := p)) P) := by
    rw [Affine.Point.map_map, Affine.Point.map_map, hcomm]
  have hcast (Q : (E⁄(AlgebraicClosure ℚ_[p])).toAffine.Point) :
      ptCast hE (Affine.Point.map σ' Q) = Affine.Point.map τ.toAlgHom (ptCast hE Q) :=
    ptCast_map hE σ' τ.toAlgHom (fun _ ↦ rfl) Q
  set Q := ptCast hE (Affine.Point.map (iota (p := p)) P)
  have hQ : n • Q = 0 := by
    rw [← map_nsmul, ← map_nsmul, hP, map_zero, map_zero]
  have key := Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure hn' hτ
    (P := Q) (by rw [hQ, map_zero])
  apply Affine.Point.map_injective (W' := E) (iota (p := p))
  apply (ptCast hE).injective
  rw [hmap, hcast, key]

omit [Algebra ℤ_[ℓ] k] in
/-- A Galois element fixing every `ℓ`-power torsion point is trivial on the Tate module. -/
theorem tate_fix (E : WeierstrassCurve ℚ) (g : Qbar ≃ₐ[ℚ] Qbar)
    (hfix : ∀ n, ∀ P : (E⁄Qbar).toAffine.Point, (ℓ ^ n) • P = 0 →
      Affine.Point.map g.toAlgHom P = P) :
    E.tateModuleGaloisRepresentation ℓ g = 1 := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  rw [coe_proj_tateModuleGaloisRepresentation, one_apply_eq_self]
  exact hfix n _ (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n x).2)

/-- `p ∤ ℓⁿ` for primes `ℓ ≠ p`. -/
theorem not_dvd_pow (hℓ : ℓ ≠ p) (n : ℕ) : ¬ p ∣ ℓ ^ n := fun hdvd ↦
  hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
    ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)).symm

open FourfoldGalois TauTrack.S54 in
/-- **(ii) at `2`: inertia at `2` is trivial on `V_ρ`** (`27a3` has good reduction at `2`). -/
theorem rhoR_inertia_two (hℓ : ℓ ≠ 2) {τ : Gal(AlgebraicClosure ℚ_[2]/ℚ_[2])}
    (hτ : τ ∈ inertiaSubgroup ℚ_[2]) : rhoR ℓ k (glob τ) = 1 := by
  rw [rhoR, tate_fix ℓ _ _ fun n P hP ↦
    glob_fix (wR 2) (isUnit_wR (by norm_num)) bc_wR.symm hτ (not_dvd_pow ℓ hℓ n) hP,
    LinearMap.baseChange_one]

open FourfoldGalois in
/-- **(ii) at `3`: inertia at `3` is trivial on `V_i`** (`32a2` has good reduction at `3`). -/
theorem rhoI_inertia_three (hℓ : ℓ ≠ 3) {τ : Gal(AlgebraicClosure ℚ_[3]/ℚ_[3])}
    (hτ : τ ∈ inertiaSubgroup ℚ_[3]) : rhoI ℓ k (glob τ) = 1 := by
  rw [rhoI, tate_fix ℓ _ _ fun n P hP ↦
    glob_fix (wI 3) (isUnit_wI (by norm_num)) bc_wI.symm hτ (not_dvd_pow ℓ hℓ n) hP,
    LinearMap.baseChange_one]

/-- **(iii) Inertia at `p` moves a primitive `p^n`-th root of unity of `ℚ̄`**, `p^n > 2`. -/
theorem exists_inertia_glob_ne {x : Qbar} {n : ℕ} (hx : IsPrimitiveRoot x (p ^ n))
    (hn : 2 < p ^ n) : ∃ σ ∈ inertiaAt p, σ x ≠ x := by
  obtain ⟨τ, hτ, hne⟩ := exists_inertia_ne (hx.map_of_injective (iota (p := p)).injective) hn
  refine ⟨glob τ, ⟨τ, hτ, rfl⟩, fun h ↦ hne ?_⟩
  have e := congrArg (iota (p := p)) h
  rwa [iota_glob] at e

section Assembled

open FourfoldGalois InertiaInvariants

variable {ℓ k} [CharZero k] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12} {li lr : k}
  {ei : Basis (Fin 2) k (Vi ℓ k)} {er : Basis (Fin 2) k (Vr ℓ k)}

/-- **(iii) at `2`: an element of inertia at `2` moves `i`.** -/
theorem exists_inertia_two_moves (hξ : IsPrimitiveRoot ξ 12) :
    ∃ σ ∈ inertiaAt 2, σ (ξ ^ 3) ≠ ξ ^ 3 := by
  have h : IsPrimitiveRoot (ξ ^ 3) (2 ^ 2) := by
    simpa using hξ.pow_of_dvd (by norm_num) (by norm_num : 3 ∣ 12)
  exact exists_inertia_glob_ne h (by norm_num)

/-- **(iii) at `3`: an element of inertia at `3` moves `ρ`.** -/
theorem exists_inertia_three_moves (hξ : IsPrimitiveRoot ξ 12) :
    ∃ σ ∈ inertiaAt 3, σ (ξ ^ 4) ≠ ξ ^ 4 := by
  have h : IsPrimitiveRoot (ξ ^ 4) (3 ^ 1) := by
    simpa using hξ.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 12)
  exact exists_inertia_glob_ne h (by norm_num)

/-- **`dim (⋀⁴ V_ℓ)^{I_2} = 20` for the actual inertia group at `2`**, `ℓ ≠ 2`, given (iv): an
element of `I_2` fixing `i` with `ρ_i ≠ ±1`. (i)–(iii) are discharged. -/
theorem finrank_inertia_two_glob (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (er : Basis (Fin 2) k (Vr ℓ k)) (hℓ : ℓ ≠ 2)
    (hdiag : ∃ σ ∈ inertiaAt 2, σ (ξ ^ 3) = ξ ^ 3 ∧ rhoI ℓ k σ ≠ 1 ∧ rhoI ℓ k σ ≠ -1) :
    finrank k (fixed4 (galV ℓ k) (inertiaAt 2)) = 20 := by
  refine finrank_inertia_two hli hei er (inertiaAt 2) ?_ ?_ ?_ hdiag
  · rintro _ ⟨τ, hτ, rfl⟩
    exact chi_inertia ℓ k (by omega) hτ
  · rintro _ ⟨τ, hτ, rfl⟩
    exact rhoR_inertia_two ℓ k hℓ hτ
  · obtain ⟨σ, hσ, hne⟩ := exists_inertia_two_moves (ξ := ξ) (by assumption)
    exact ⟨σ, hσ, hne⟩

/-- **`dim (⋀⁴ V_ℓ)^{I_3} = 20` for the actual inertia group at `3`**, `ℓ ≠ 3`, given (iv): an
element of `I_3` fixing `ρ` with `ρ_ρ ≠ ±1`. (i)–(iii) are discharged. -/
theorem finrank_inertia_three_glob (hlr : lr ^ 2 + lr + 1 = 0)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (ei : Basis (Fin 2) k (Vi ℓ k))
    (hℓ : ℓ ≠ 3)
    (hdiag : ∃ σ ∈ inertiaAt 3, σ (ξ ^ 4) = ξ ^ 4 ∧ rhoR ℓ k σ ≠ 1 ∧ rhoR ℓ k σ ≠ -1) :
    finrank k (fixed4 (galV ℓ k) (inertiaAt 3)) = 20 := by
  refine finrank_inertia_three hlr her ei (inertiaAt 3) ?_ ?_ ?_ hdiag
  · rintro _ ⟨τ, hτ, rfl⟩
    exact chi_inertia ℓ k (by omega) hτ
  · rintro _ ⟨τ, hτ, rfl⟩
    exact rhoI_inertia_three ℓ k hℓ hτ
  · obtain ⟨σ, hσ, hne⟩ := exists_inertia_three_moves (ξ := ξ) (by assumption)
    exact ⟨σ, hσ, hne⟩

end Assembled

end TauTrack.HodgeRho.LocalInertia
