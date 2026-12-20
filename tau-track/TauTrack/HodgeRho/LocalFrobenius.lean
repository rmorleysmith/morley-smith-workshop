module

public import TauTrack.HodgeRho.IsotypicFrobenius
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Frobenius
public import TauCeti.NumberTheory.LocalField.Padic
public import TauTrack.S54.Gauss27
public import TauTrack.S54.Gauss32
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.CharP.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import all Mathlib.FieldTheory.PolynomialGaloisGroup
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Algebra.Module.Torsion.TateModule
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.Geometry.Hodge.Decomposition
import all TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.LocalField.Padic
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.RepresentationTheory.RestrictScalars
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauTrack.HodgeRho.CMEigenbasis
import all TauTrack.HodgeRho.IsotypicFrobenius
import all TauTrack.HodgeRho.WedgeMonomial
import all TauTrack.S54.CubicCount
import all TauTrack.S54.Gauss32
import all TauTrack.S54.QuarticCount
import all TauTrack.S62.WeilFrobenius
import all TauTrack.S69.TwistTheta
import all TauTrack.Siegel.Hodge
import Aesop.Search.Queue
import TauCeti.Algebra.Prime.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Data.Nat.Pow
import TauCeti.Data.Nat.Prime.IntCast
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Two
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Multiplicity
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# A genuine split Frobenius, and the Tate count with no hypothesis

IsotypicFrobenius reduced the `χ_ℓ²`-isotypic part of `⋀⁴ V_ℓ(E_i² × E_ρ²)` to one element
`σ ∈ Gal(ℚ̄/K)`, `K = ℚ(ζ₁₂)`, with `χ_ℓ(σ) = p` and `ρ(σ)² = a ρ(σ) − p` on both Tate modules
(`SplitFrob`). Here `σ` is the restriction to `ℚ̄` of an arithmetic Frobenius lift in
`Gal(ℚ̄_p/ℚ_p)`, `p ≡ 1 (mod 12)`.

## From `ℚ̄_p` to `ℚ̄`

* `iota : ℚ̄ →ₐ[ℚ] ℚ̄_p` (`IsAlgClosed.lift`) and `glob σ`: the restriction of `σ ∈ Gal(ℚ̄_p/ℚ_p)`
  to `ℚ̄` through `iota` (`AlgEquiv.restrictNormal`), with `iota (glob σ x) = σ (iota x)`.
* `iota_glob_root`, `glob_xi`, `chi_glob`: for an arithmetic Frobenius lift (TauCeti's
  `IsArithFrobeniusLift`), `glob σ ζ = ζ ^ p` on roots of unity of order prime to `p`; so
  `glob σ` fixes `ξ` when `p ≡ 1 (12)` and **`χ_ℓ(glob σ) = p`**.
* `ptCast`, `ptCast_map`: points of two equal Weierstrass curves, compatibly with Galois.
* `glob_rel`: **`σ (σ P) = a_p • σ P − p • P` on `E(ℚ̄)[n]`, `p ∤ n`**, for `E` over `ℚ` equal over
  `ℚ̄_p` to a minimal model with good reduction: TauCeti's `map_map_eq_of_isArithFrobeniusLift`
  (Silverman AEC V.2.3.1, VII.7.1) pulled back along `iota`.
* `tate_rel`, `baseChange_rel`: the relation on the Tate module and on `V = k ⊗ T_ℓ`.

## The two curves at `p`

`wI p : y² = x³ − x` and `wR p : y² + y = x³` over `𝒪[ℚ_p]`; `hasGood_bc` (unit discriminant
`64`, `−27`), `trace_reduction_bc` (the trace of the reduction is that of the curve over `𝔽_p`,
through `𝓀[ℚ_p] ≅ 𝔽_p`). `rhoI_rel`, `rhoR_rel`, `splitFrob_glob`: **`SplitFrob` for
`glob σ` with `a = a_p(32a2)`, `a' = a_p(27a3)`**.

## The count

* `exists_splitFrob`: a split Frobenius with nondegenerate traces for every `ℓ`: at `13`
  (`a₁₃ = 6`, `a'₁₃ = 5`, S54 Gauss32 and Gauss27) if `ℓ ≠ 13`, at `37` (`a₃₇ = −2`, `a'₃₇ = 11`)
  if `ℓ = 13`.
* `finrank_isotypic4_eq`: **the `χ_ℓ²`-isotypic part of `⋀⁴ V_ℓ` for `Gal(ℚ̄/F)` has rank
  `18, 14, 14, 12, 11` over `F = K, ℚ(i), ℚ(ρ), ℚ(√3), ℚ`**, the pole orders of `L(H⁴, s)` at
  `s = 3`; `finrank_isotypic2_eq`: `8, 7, 7, 6, 6` for `⋀²` and `χ_ℓ`.

Classical sources: Tate (1965), Pohlmann (1968) for the Tate conjecture on CM abelian varieties;
Deuring (1953), Shimura–Taniyama (1961) for Frobenius as the CM element; Silverman, *AEC* V.2.3.1
and VII.7.1 for the local Frobenius relation (TauCeti).
-/

@[expose] public section

open Module TauCeti WeierstrassCurve ValuativeRel IsLocalRing
open scoped Classical TensorProduct

namespace TauTrack.HodgeRho.LocalFrobenius

open FourfoldClasses WedgeMonomial CMEigenbasis

local notation "Qbar" => AlgebraicClosure ℚ

variable {p : ℕ} [Fact p.Prime]

/-- An embedding `ℚ̄ → ℚ̄_p` over `ℚ`. -/
noncomputable def iota : Qbar →ₐ[ℚ] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift

/-- **The restriction of `σ ∈ Gal(ℚ̄_p/ℚ_p)` to `ℚ̄`** through `iota`: the decomposition group at
`p` (for the place of `iota`) inside `Gal(ℚ̄/ℚ)`. -/
noncomputable def glob (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) :
    Qbar ≃ₐ[ℚ] Qbar :=
  letI := (iota (p := p)).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ Qbar (AlgebraicClosure ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((iota (p := p)).commutes x).symm
  (σ.restrictScalars ℚ).restrictNormal Qbar

theorem iota_glob (σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) (x : Qbar) :
    iota (glob σ x) = σ (iota x) := by
  let := (iota (p := p)).toRingHom.toAlgebra
  have : IsScalarTower ℚ Qbar (AlgebraicClosure ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((iota (p := p)).commutes x).symm
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) Qbar x

theorem ringChar_res : ringChar 𝓀[ℚ_[p]] = p := by
  have := charP_residueField ℚ_[p] p
  exact ringChar.eq 𝓀[ℚ_[p]] p

theorem card_res : Nat.card 𝓀[ℚ_[p]] = p := Padic.natCard_residueField p

/-- **An arithmetic Frobenius lift raises roots of unity of order prime to `p` to the `p`-th
power**, after restriction to `ℚ̄`. -/
theorem iota_glob_root {σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {m : ℕ} (hm : m.Coprime p) {ζ : Qbar} (hζ : ζ ^ m = 1) :
    glob σ ζ = ζ ^ p := by
  refine (iota (p := p)).injective ?_
  change iota (glob σ ζ) = iota (ζ ^ p)
  rw [iota_glob, map_pow]
  have h := hσ.apply_of_pow_eq_one (m := m) (by rwa [ringChar_res]) (ζ := iota ζ)
    (by rw [← map_pow, hζ, map_one])
  rw [card_res] at h
  exact h

theorem glob_xi {σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) (hp : p % 12 = 1) {ξ : Qbar}
    (hξ : IsPrimitiveRoot ξ 12) : glob σ ξ = ξ := by
  have hcop : (12 : ℕ).Coprime p := by
    rw [Nat.coprime_comm, Nat.Coprime, ← Nat.mod_add_div p 12, hp]
    simp [Nat.gcd_comm]
  rw [iota_glob_root hσ hcop hξ.pow_eq_one, ← Nat.mod_add_div p 12, hp, pow_add, pow_mul,
    hξ.pow_eq_one, one_pow, mul_one, pow_one]

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`χ_ℓ(Frob_p) = p`** for `ℓ ≠ p`. -/
theorem chi_glob {σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) (hℓ : ℓ ≠ p) :
    (cyclotomicCharacter Qbar ℓ (glob σ).toRingEquiv : ℤ_[ℓ]) = p := by
  have hcop : ∀ n, (ℓ ^ n).Coprime p := fun n ↦
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Fact.out Fact.out).mpr hℓ)
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar (ℓ ^ n)
  have h1 :=
    cyclotomicCharacter.spec (L := Qbar) ℓ (glob σ).toRingEquiv t (n := n) ht.pow_eq_one
  have h2 := iota_glob_root hσ (hcop n) ht.pow_eq_one
  have h3 : t ^ ((PadicInt.toZModPow n)
      (cyclotomicCharacter Qbar ℓ (glob σ).toRingEquiv : ℤ_[ℓ])).val = t ^ p := by
    rw [← h2, ← h1]
    rfl
  have hfin : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨ℓ ^ n, pow_pos (Fact.out : ℓ.Prime).pos _, ht.pow_eq_one⟩
  rw [hfin.pow_eq_pow_iff_modEq, ← ht.eq_orderOf] at h3
  rw [map_natCast, ← ZMod.natCast_zmod_val ((PadicInt.toZModPow n) _)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h3

/-! ### The two curves over `ℤ_p`: good reduction and the trace of the reduction -/

/-- The point count is invariant under a ring isomorphism of the base field. -/
theorem pointCount_map_ringEquiv {F F' : Type*} [Field F] [Field F'] (e : F ≃+* F')
    (W : WeierstrassCurve F) : (W.map (e : F →+* F')).pointCount = W.pointCount := by
  rw [pointCount_def, pointCount_def]
  congr 1
  refine Nat.card_congr ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun P ↦ ?_).symm
  exact (Affine.map_equation W.toAffine (f := (e : F →+* F')) e.injective P.1 P.2).symm

/-- `𝓀[ℚ_p] ≅ 𝔽_p`. -/
noncomputable def resEquiv : 𝓀[ℚ_[p]] ≃+* ZMod p :=
  (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)).trans PadicInt.residueField

/-- `y² = x³ − x` over `𝒪[ℚ_p]`. -/
noncomputable abbrev wI (p : ℕ) [Fact p.Prime] : WeierstrassCurve 𝒪[ℚ_[p]] :=
  CurveX3SubX.curve 𝒪[ℚ_[p]]

/-- `y² + y = x³` over `𝒪[ℚ_p]`. -/
noncomputable abbrev wR (p : ℕ) [Fact p.Prime] : WeierstrassCurve 𝒪[ℚ_[p]] := ⟨0, 0, 1, 0, 0⟩

theorem wR_Δ : (wR p).Δ = -27 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

section Good

variable (W : WeierstrassCurve 𝒪[ℚ_[p]])

theorem integralModel_bc [IsIntegral 𝒪[ℚ_[p]] (W⁄ℚ_[p])] :
    integralModel 𝒪[ℚ_[p]] (W⁄ℚ_[p]) = W :=
  WeierstrassCurve.map_injective (IsFractionRing.injective 𝒪[ℚ_[p]] ℚ_[p])
    (baseChange_integralModel_eq 𝒪[ℚ_[p]] (W⁄ℚ_[p]))

theorem hasGood_bc (hΔ : IsUnit W.Δ) : (W⁄ℚ_[p]).HasGoodReduction 𝒪[ℚ_[p]] := by
  have : IsIntegral 𝒪[ℚ_[p]] (W⁄ℚ_[p]) := ⟨⟨W, rfl⟩⟩
  refine (hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[ℚ_[p]] _).mpr ?_
  rwa [integralModel_bc]

theorem reduction_bc [IsMinimal 𝒪[ℚ_[p]] (W⁄ℚ_[p])] :
    (W⁄ℚ_[p]).reduction 𝒪[ℚ_[p]] = W.map (residue 𝒪[ℚ_[p]]) := by
  rw [reduction, integralModel_bc]

/-- **The trace of the reduction** of `W⁄ℚ_p` is the trace of `W` mod `p` over `𝔽_p`. -/
theorem trace_reduction_bc [IsMinimal 𝒪[ℚ_[p]] (W⁄ℚ_[p])] :
    ((W⁄ℚ_[p]).reduction 𝒪[ℚ_[p]]).frobeniusTrace =
      (W.map (((resEquiv (p := p)) : 𝓀[ℚ_[p]] →+* ZMod p).comp
        (residue 𝒪[ℚ_[p]]))).frobeniusTrace := by
  rw [reduction_bc, ← WeierstrassCurve.map_map, frobeniusTrace_def, frobeniusTrace_def,
    pointCount_map_ringEquiv, Padic.natCard_residueField, Nat.card_zmod]

end Good

theorem isUnit_wI (hp : p ≠ 2) : IsUnit (wI p).Δ := by
  rw [CurveX3SubX.Δ_curve]
  have h : ¬ (p : ℤ) ∣ 64 := by
    intro h
    have h2 : p ∣ 2 ^ 6 := by exact_mod_cast h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow h2))
  simpa using Padic.isUnit_intCast_integerRing h

theorem isUnit_wR (hp : p ≠ 3) : IsUnit (wR p).Δ := by
  rw [wR_Δ]
  have h : ¬ (p : ℤ) ∣ -27 := by
    intro h
    have h2 : p ∣ 3 ^ 3 := by
      have := (Int.dvd_neg.mp h)
      exact_mod_cast this
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow h2))
  simpa using Padic.isUnit_intCast_integerRing h

theorem map_wI : (wI p).map (((resEquiv (p := p)) : 𝓀[ℚ_[p]] →+* ZMod p).comp
    (residue 𝒪[ℚ_[p]])) = CurveX3SubX.curve (ZMod p) := by
  ext <;> simp [CurveX3SubX.curve]

theorem map_wR : (wR p).map (((resEquiv (p := p)) : 𝓀[ℚ_[p]] →+* ZMod p).comp
    (residue 𝒪[ℚ_[p]])) = TauTrack.S54.curve27 (ZMod p) := by
  ext <;> simp [TauTrack.S54.curve27]

theorem bc_wI : ((wI p)⁄ℚ_[p])⁄(AlgebraicClosure ℚ_[p]) =
    (CurveX3SubX.curve ℚ)⁄(AlgebraicClosure ℚ_[p]) := by
  ext <;> simp [CurveX3SubX.curve]

theorem bc_wR : ((wR p)⁄ℚ_[p])⁄(AlgebraicClosure ℚ_[p]) =
    (TauTrack.S54.curve27 ℚ)⁄(AlgebraicClosure ℚ_[p]) := by
  ext <;> simp [TauTrack.S54.curve27]

/-! ### From `ℚ̄_p` to `ℚ̄`: points of equal curves -/

section Cast

variable {L : Type*} [Field L]

/-- Points of equal curves. -/
noncomputable def ptCast {V₁ V₂ : WeierstrassCurve L} (h : V₁ = V₂) :
    V₁.toAffine.Point ≃+ V₂.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

theorem ptCast_some {V₁ V₂ : WeierstrassCurve L} (h : V₁ = V₂) {x y : L}
    (hxy : V₁.toAffine.Nonsingular x y) :
    ptCast h (Affine.Point.some x y hxy) = Affine.Point.some x y (h ▸ hxy) := by
  subst h
  rfl

theorem ptCast_map {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ L] [Algebra R₂ L]
    {W₁ : WeierstrassCurve R₁} {W₂ : WeierstrassCurve R₂} (h : W₁⁄L = W₂⁄L) (f₁ : L →ₐ[R₁] L)
    (f₂ : L →ₐ[R₂] L) (hf : ∀ x, f₁ x = f₂ x) (P : (W₁⁄L).toAffine.Point) :
    ptCast h (Affine.Point.map f₁ P) = Affine.Point.map f₂ (ptCast h P) := by
  cases P with
  | zero =>
    change ptCast h (Affine.Point.map f₁ 0) = Affine.Point.map f₂ (ptCast h 0)
    rw [map_zero, map_zero, map_zero]
  | some x y hxy =>
    rw [Affine.Point.map_some, ptCast_some, ptCast_some, Affine.Point.map_some]
    simp only [hf]

end Cast

/-- **Frobenius on prime-to-`p` torsion, globally**: for `E` over `ℚ` equal over `ℚ̄_p` to a
minimal model `W` with good reduction, the restriction of an arithmetic Frobenius lift satisfies
`σ (σ P) = a_p • σ P − p • P` on `E(ℚ̄)[n]`, `p ∤ n` (TauCeti's
`map_map_eq_of_isArithFrobeniusLift`, transported through `iota`). -/
theorem glob_rel {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℚ_[p]} [IsMinimal 𝒪[ℚ_[p]] W]
    (hW : W.HasGoodReduction 𝒪[ℚ_[p]])
    (hE : E⁄(AlgebraicClosure ℚ_[p]) = W⁄(AlgebraicClosure ℚ_[p]))
    {σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) {n : ℕ} (hn : ¬ p ∣ n) {P : (E⁄Qbar).toAffine.Point}
    (hP : n • P = 0) :
    Affine.Point.map (glob σ).toAlgHom (Affine.Point.map (glob σ).toAlgHom P) =
      (W.reduction 𝒪[ℚ_[p]]).frobeniusTrace • Affine.Point.map (glob σ).toAlgHom P - p • P := by
  classical
  have hn' : (n : 𝓀[ℚ_[p]]) ≠ 0 := by
    have := charP_residueField ℚ_[p] p
    rwa [ne_eq, CharP.cast_eq_zero_iff 𝓀[ℚ_[p]] p]
  set σ' : AlgebraicClosure ℚ_[p] →ₐ[ℚ] AlgebraicClosure ℚ_[p] := (σ.restrictScalars ℚ).toAlgHom
  have hcomm : (iota (p := p)).comp (glob σ).toAlgHom = σ'.comp iota :=
    AlgHom.ext fun x ↦ iota_glob σ x
  have hmap (Q : (E⁄Qbar).toAffine.Point) :
      Affine.Point.map iota (Affine.Point.map (glob σ).toAlgHom Q) =
        Affine.Point.map σ' (Affine.Point.map (iota (p := p)) Q) := by
    rw [Affine.Point.map_map, Affine.Point.map_map, hcomm]
  have hcast (Q : (E⁄(AlgebraicClosure ℚ_[p])).toAffine.Point) :
      ptCast hE (Affine.Point.map σ' Q) = Affine.Point.map σ.toAlgHom (ptCast hE Q) :=
    ptCast_map hE σ' σ.toAlgHom (fun _ ↦ rfl) Q
  set Q := ptCast hE (Affine.Point.map (iota (p := p)) P)
  have hQ : n • Q = 0 := by
    rw [← map_nsmul, ← map_nsmul, hP, map_zero, map_zero]
  have key := Affine.Point.map_map_eq_of_isArithFrobeniusLift hW hσ hn' hQ
  rw [Padic.natCard_residueField] at key
  apply Affine.Point.map_injective (W' := E) (iota (p := p))
  apply (ptCast hE).injective
  rw [hmap, hmap, hcast, hcast, key, map_sub, map_sub, map_zsmul, map_zsmul, map_nsmul, map_nsmul,
    hmap, hcast]

section TateRel

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A relation on every `ℓ`-power torsion level holds on the Tate module. -/
theorem tate_rel (E : WeierstrassCurve ℚ) (g : Qbar ≃ₐ[ℚ] Qbar) (a : ℤ) (q : ℕ)
    (hrel : ∀ n, ∀ P : (E⁄Qbar).toAffine.Point, (ℓ ^ n) • P = 0 →
      Affine.Point.map g.toAlgHom (Affine.Point.map g.toAlgHom P) =
        a • Affine.Point.map g.toAlgHom P - q • P) :
    E.tateModuleGaloisRepresentation ℓ g * E.tateModuleGaloisRepresentation ℓ g =
      a • E.tateModuleGaloisRepresentation ℓ g - q • 1 := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  have hx : (ℓ ^ n) • (TateModule.proj n x : (E⁄Qbar).toAffine.Point) = 0 := by
    exact AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n x).2
  rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_sub, map_zsmul, map_nsmul, AddSubgroup.coe_sub,
    AddSubgroup.coe_zsmul, AddSubgroup.coe_nsmul, coe_proj_tateModuleGaloisRepresentation,
    coe_proj_tateModuleGaloisRepresentation]
  exact hrel n _ hx

end TateRel

section Assemble

open TauTrack.HodgeRho.FourfoldGalois TauTrack.HodgeRho.IsotypicFrobenius TauTrack.S54

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type*) [Field k] [Algebra ℤ_[ℓ] k]

/-- The relation `f² = a f − q` survives `k ⊗ –`. -/
theorem baseChange_rel {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] {f : M →ₗ[ℤ_[ℓ]] M} {a : ℤ}
    {q : ℕ} (h : f * f = a • f - q • 1) :
    f.baseChange k * f.baseChange k = (a : k) • f.baseChange k - (q : k) • 1 := by
  have e := congrArg (Module.End.baseChangeHom ℤ_[ℓ] k M) h
  rw [map_mul, map_sub, map_zsmul, map_nsmul, map_one] at e
  have e1 : ((a : k) • f.baseChange k) = a • f.baseChange k := LinearMap.ext fun x ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    exact Int.cast_smul_eq_zsmul k a _
  have e2 : ((q : k) • (1 : Module.End k (k ⊗[ℤ_[ℓ]] M))) = q • 1 := LinearMap.ext fun x ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    exact Nat.cast_smul_eq_nsmul k q _
  rw [e1, e2]
  exact e

/-- **`ρ_i(Frob_p)² = a_p(E_i) ρ_i(Frob_p) − p`** on `V_i`, for `p ≡ 1 (12)`, `ℓ ≠ p`. -/
theorem rhoI_rel (hp : p % 12 = 1) (hℓ : ℓ ≠ p)
    {σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) :
    rhoI ℓ k (glob σ) * rhoI ℓ k (glob σ) =
      ((curve32 (ZMod p)).frobeniusTrace : k) • rhoI ℓ k (glob σ) - (p : k) • 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  have hW := hasGood_bc (wI p) (isUnit_wI hp2)
  have ha : (((wI p)⁄ℚ_[p]).reduction 𝒪[ℚ_[p]]).frobeniusTrace =
      (curve32 (ZMod p)).frobeniusTrace := by
    rw [trace_reduction_bc, map_wI]
    congr 1
  refine baseChange_rel ℓ k (tate_rel ℓ _ _ _ _ fun n P hP ↦ ?_)
  rw [← ha]
  refine glob_rel hW bc_wI.symm hσ ?_ hP
  intro hdvd
  exact hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
    ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)).symm

/-- **`ρ_ρ(Frob_p)² = a_p(E_ρ) ρ_ρ(Frob_p) − p`** on `V_ρ`. -/
theorem rhoR_rel (hp : p % 12 = 1) (hℓ : ℓ ≠ p)
    {σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) :
    rhoR ℓ k (glob σ) * rhoR ℓ k (glob σ) =
      ((curve27 (ZMod p)).frobeniusTrace : k) • rhoR ℓ k (glob σ) - (p : k) • 1 := by
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at hp
  have hW := hasGood_bc (wR p) (isUnit_wR hp3)
  have ha : (((wR p)⁄ℚ_[p]).reduction 𝒪[ℚ_[p]]).frobeniusTrace =
      (curve27 (ZMod p)).frobeniusTrace := by
    rw [trace_reduction_bc, map_wR]
  refine baseChange_rel ℓ k (tate_rel ℓ _ _ _ _ fun n P hP ↦ ?_)
  rw [← ha]
  refine glob_rel hW bc_wR.symm hσ ?_ hP
  intro hdvd
  exact hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
    ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)).symm

/-- **`SplitFrob` holds for the restriction of an arithmetic Frobenius lift at `p ≡ 1 (12)`**, with
the traces of `y² = x³ − x` and `y² + y = x³` over `𝔽_p`. -/
theorem splitFrob_glob [CharZero k] (hp : p % 12 = 1) (hℓ : ℓ ≠ p) {ξ : Qbar}
    (hξ : IsPrimitiveRoot ξ 12) {σ : AlgebraicClosure ℚ_[p] ≃ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]}
    (hσ : IsArithFrobeniusLift ℚ_[p] σ) :
    SplitFrob ℓ ξ k (glob σ) p (curve32 (ZMod p)).frobeniusTrace
      (curve27 (ZMod p)).frobeniusTrace := by
  have hx := glob_xi hσ hp hξ
  refine ⟨⟨by rw [map_pow, hx], by rw [map_pow, hx]⟩, ?_, ?_, ?_⟩
  · rw [chiK, chi_glob ℓ hσ hℓ, map_natCast, Int.cast_natCast]
  · rw [Int.cast_natCast]
    exact rhoI_rel ℓ k hp hℓ hσ
  · rw [Int.cast_natCast]
    exact rhoR_rel ℓ k hp hℓ hσ

/-- **A split Frobenius with nondegenerate traces exists for every `ℓ`**: at `13` (`a = 6`,
`a' = 5`) when `ℓ ≠ 13`, at `37` (`a = −2`, `a' = 11`) when `ℓ = 13`. -/
theorem exists_splitFrob [CharZero k] {ξ : Qbar} (hξ : IsPrimitiveRoot ξ 12) :
    ∃ (σ : Qbar ≃ₐ[ℚ] Qbar) (p a a' : ℤ), SplitFrob ℓ ξ k σ p a a' ∧ Nondeg p a a' := by
  by_cases hℓ : ℓ = 13
  · have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    have h := splitFrob_glob ℓ k (p := 37) (by norm_num) (by omega) hξ
      (isArithFrobeniusLift_arithFrobLift ℚ_[37])
    rw [frobeniusTrace_curve32_eq (p := 37) (by decide) (m := 1) (k := 3) (by norm_num)
      (by decide), frobeniusTrace_curve27_eq (p := 37) (by decide) (a := 11) (d := 1)
      (by norm_num) (by decide)] at h
    exact ⟨_, _, _, _, h, by simpa using nondeg_37⟩
  · have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have h := splitFrob_glob ℓ k (p := 13) (by norm_num) hℓ hξ
      (isArithFrobeniusLift_arithFrobLift ℚ_[13])
    rw [frobeniusTrace_curve32_thirteen, frobeniusTrace_curve27_thirteen] at h
    exact ⟨_, _, _, _, h, by simpa using nondeg_13⟩

variable {ℓ k} [CharZero k] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12} {li lr : k}
  {ei : Basis (Fin 2) k (Vi ℓ k)} {er : Basis (Fin 2) k (Vr ℓ k)}

/-- **The Tate conjecture count for `H⁴(E_i² × E_ρ²)`, `ℓ`-adically, with no hypothesis**: the
`χ_ℓ²`-isotypic part of `⋀⁴ V_ℓ` for `Gal(ℚ̄/F)` has rank `18, 14, 14, 12, 11` over
`F = K, ℚ(i), ℚ(ρ), ℚ(√3), ℚ`, the pole orders of `L(H⁴, s)` at `s = 3`. -/
theorem finrank_isotypic4_eq (hli : li ^ 2 = -1) (hlr : lr ^ 2 + lr + 1 = 0)
    (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) :
    finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 (ΓK ξ)) = 18 ∧
      finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 (ΓI ξ)) = 14 ∧
      finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 (ΓR ξ)) = 14 ∧
      finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 (ΓS ξ)) = 12 ∧
      finrank k ↥(⋀[k]^4 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 2 ΓQ) = 11 := by
  obtain ⟨σ, p, a, a', hS, hN⟩ := exists_splitFrob ℓ k hξ
  exact finrank_isotypic4 hli hlr hei her hS hN

/-- **The divisor count, `ℓ`-adically, with no hypothesis**: `8, 7, 7, 6, 6`. -/
theorem finrank_isotypic2_eq (hli : li ^ 2 = -1) (hlr : lr ^ 2 + lr + 1 = 0)
    (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) :
    finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 (ΓK ξ)) = 8 ∧
      finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 (ΓI ξ)) = 7 ∧
      finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 (ΓR ξ)) = 7 ∧
      finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 (ΓS ξ)) = 6 ∧
      finrank k ↥(⋀[k]^2 (VA ℓ k) ⊓ twistFixed (galV ℓ k) (chiK ℓ k) 1 ΓQ) = 6 := by
  obtain ⟨σ, p, a, a', hS, hN⟩ := exists_splitFrob ℓ k hξ
  exact finrank_isotypic2 hli hlr hei her hS hN

end Assemble

end TauTrack.HodgeRho.LocalFrobenius
