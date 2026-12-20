/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.KolyvaginDeep.KolyvaginPlacePow
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Units.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.CategoryTheory.Conj
import all Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.FieldTheory.Normal.Defs
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import all Mathlib.RingTheory.Valuation.ValuationSubring
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.Algebra.Algebra.Hom
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Archimedean
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Extension
import all TauCeti.CategoryTheory.Exact.Abelian
import all TauCeti.CategoryTheory.Exact.Projective
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Basic
import all TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauTrack.FontaineLaffaille.OmegaTwo
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.ConjugationAction
import all TauTrack.Kolyvagin.DerivativeInvariance
import all TauTrack.Kolyvagin.DescentClass
import all TauTrack.Kolyvagin.FiniteSingular
import all TauTrack.Kolyvagin.HeegnerSystem
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.KolyvaginDeep.KolyvaginPlacePow
import all TauTrack.KolyvaginDeep.ModuleOrder
import all TauTrack.S54.Gauss32
import all TauTrack.S56.Sha27ThreeMuLocal
import all TauTrack.Siegel.Hodge
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Cubic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Chart.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Invariance
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RingTheory.Norm.Henselian
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Depth-`n` level inclusions, global reciprocity, and the finite–singular inequality

Provides the arithmetic-cohomological core of Stage 2 for Kolyvagin's theorem at modulus `p ^ N`:

1. **Finite abelian group core at `p ^ j`**:
   * `range_nsmul_pow_eq_ker_nsmul_of_card_eq_mul`: if `#H = p ^ j * c` (`j ≥ 1`) and `#H[p] ≤ p`,
     then `p ^ j • H = H[c]`.
   * `exists_nsmul_pow_eq_of_involution` and `exists_nsmul_pow_eq_of_quadFrob_combo`: over a
     quadratic finite field `F₂/F` with `p ^ j ∣ q + 1`, `p ^ j ∣ a_q` and `Fr ≠ ±1` on `C(F₂)[p]`,
     `((q + 1)/p^j) • Fr P - (a_q/p^j) • P = 0` forces `P ∈ p ^ j • C(F₂)`.
2. **Level-inclusion exactness (`h1PowIncl`)**:
   * For `M ≤ N`, `h1PowIncl E hMN : H¹(F, E[p^M]) →+ H¹(F, E[p^N])` commutes with `toPointH1`,
     `torsionRes`, and `galoisConj`, and preserves `selmerSpacePow` and `IsSelmerAway`.
   * When `E(F)[p] = 0`, `h1PowIncl E hMN` is **injective** (`h1PowIncl_injective_of_torsion_eq_zero`)
     with image `{ c ∈ H¹(F, E[p^N]) | p ^ M • c = 0 }` (`h1PowIncl_surj_of_pow_nsmul_eq_zero`).
   * At a level-`p^N` Kolyvagin place `ℓ`, `h1PowIncl` is **locally injective**
     (`h1PowIncl_local_injective`) and **reflects unramifiedness**
     (`h1PowIncl_local_mem_unramified_iff`), because `G_{K_w}` fixes `E[p^N]`.
3. **Global reciprocity at modulus `p ^ M`** (`sum_localTateWeilPairing_pow_eq_zero_of_isSelmerAway`).
4. **Heegner level compatibility and depth-`N` finite–singular inequality**:
   * `HeegnerSystem.ofDvd` lowers the modulus of a `HeegnerSystem` from `m₂` to `m₁ ∣ m₂` on the
     identical Heegner points and levels, and `h1PowIncl_kappa_eq_pow_nsmul` proves
     `h1PowIncl (κ_{s, M}) = p ^ (N - M) • κ_{s, N}`.
   * **`HeegnerSystem.singDiv_locAtPow_le_divExp`**: combines the `p ^ M` finite–singular lemma
     with `h1PowIncl_kappa_eq_pow_nsmul` to establish
     `singDiv p N (U N ℓ) (loc_ℓ κ_{s, N}) ≤ divExp p N (loc_ℓ κ_{s \ {ℓ}, N})`.
-/

@[expose] public section

namespace TauTrack.KolyvaginDeep

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields
  IntermediateField ValuativeRel IsLocalRing IsDedekindDomain NumberField MonoidAlgebra
  TauTrack.Kolyvagin
open scoped AdicCompletionExtension

section FiniteAbelianPow

variable {H : Type*} [AddCommGroup H] [Finite H]

/-- **Cyclic `p`-Sylow divisibility criterion at `p ^ j`**: if `#H = p ^ j * c` (`1 ≤ j`) and
`#H[p] ≤ p`, then `p ^ j • H = H[c]`, i.e., `c • h = 0 ↔ ∃ y, p ^ j • y = h`. -/
theorem range_nsmul_pow_eq_ker_nsmul_of_card_eq_mul {p j c : ℕ} [hp : Fact p.Prime] (hj : 1 ≤ j)
    (hcard : Nat.card H = p ^ j * c)
    (htors : Nat.card (nsmulAddMonoidHom (α := H) p).ker ≤ p) :
    (nsmulAddMonoidHom (α := H) (p ^ j)).range = (nsmulAddMonoidHom (α := H) c).ker := by
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hcard; omega
  set k := c.factorization p
  set d := ordCompl[p] c
  have hcd : p ^ k * d = c := Nat.ordProj_mul_ordCompl_eq_self c p
  have hpd : ¬ p ∣ d := Nat.not_dvd_ordCompl hp.out hc0
  have hcard' : Nat.card H = p ^ ((j + k - 1) + 1) * d := by
    rw [show (j + k - 1) + 1 = j + k by omega, pow_add, mul_assoc, hcd, hcard]
  have hker_c : Nat.card (nsmulAddMonoidHom (α := H) c).ker ≤ c := by
    rw [← hcd]
    exact natCard_ker_nsmul_pow_mul_le htors (natCard_ker_nsmul_le_of_coprime hcard' hpd) k
  have hker_pj : Nat.card (nsmulAddMonoidHom (α := H) (p ^ j)).ker ≤ p ^ j := by
    have h1 : Nat.card (nsmulAddMonoidHom (α := H) 1).ker ≤ 1 := by
      have : Subsingleton (nsmulAddMonoidHom (α := H) 1).ker :=
        ⟨fun a b ↦ Subtype.ext (by
          have ha : a.1 = 0 := (one_nsmul a.1).symm.trans a.2
          have hb : b.1 = 0 := (one_nsmul b.1).symm.trans b.2
          rw [ha, hb])⟩
      rw [Nat.card_unique]
    simpa using natCard_ker_nsmul_pow_mul_le htors h1 j
  have hle : (nsmulAddMonoidHom (α := H) (p ^ j)).range ≤ (nsmulAddMonoidHom (α := H) c).ker := by
    rintro _ ⟨y, rfl⟩
    change c • (p ^ j • y) = 0
    rw [← mul_smul, mul_comm, ← hcard]
    exact card_nsmul_eq_zero'
  have hmul : Nat.card (nsmulAddMonoidHom (α := H) (p ^ j)).range *
      Nat.card (nsmulAddMonoidHom (α := H) (p ^ j)).ker = p ^ j * c := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange
        (nsmulAddMonoidHom (α := H) (p ^ j))).toEquiv,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, hcard]
  have hrange_ge : c ≤ Nat.card (nsmulAddMonoidHom (α := H) (p ^ j)).range := by
    have hker_pos : 0 < Nat.card (nsmulAddMonoidHom (α := H) (p ^ j)).ker := Nat.card_pos
    nlinarith
  exact AddSubgroup.eq_of_le_of_card_ge hle (hker_c.trans hrange_ge)

/-- **Involution criterion at `p ^ j`**: on a finite abelian group `G` with an involution `F`, an
odd prime `p`, and `1 ≤ j`, if `#G^± = p ^ j * (m' ∓ a')` and `#G^±[p] ≤ p`, then
`m' • F x - a' • x = 0` implies `x ∈ p ^ j • G`. -/
theorem exists_nsmul_pow_eq_of_involution {G : Type*} [AddCommGroup G] [Finite G]
    {p j : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hj : 1 ≤ j) (F : G →+ G) (hF2 : ∀ x, F (F x) = x)
    {m' a' : ℤ}
    (hplus : (Nat.card (F - AddMonoidHom.id G).ker : ℤ) = ((p ^ j : ℕ) : ℤ) * (m' - a'))
    (hminus : (Nat.card (F + AddMonoidHom.id G).ker : ℤ) = ((p ^ j : ℕ) : ℤ) * (m' + a'))
    (htplus : Nat.card (nsmulAddMonoidHom (α := (F - AddMonoidHom.id G).ker) p).ker ≤ p)
    (htminus : Nat.card (nsmulAddMonoidHom (α := (F + AddMonoidHom.id G).ker) p).ker ≤ p)
    {x : G} (hx : m' • F x - a' • x = 0) : ∃ y : G, p ^ j • y = x := by
  have hpj_pos : (0 : ℤ) < (p ^ j : ℕ) := by exact_mod_cast pow_pos hp.out.pos j
  have hcplus_pos : 0 ≤ m' - a' := by
    have h1 : (0 : ℤ) ≤ (Nat.card (F - AddMonoidHom.id G).ker : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hcminus_pos : 0 ≤ m' + a' := by
    have h1 : (0 : ℤ) ≤ (Nat.card (F + AddMonoidHom.id G).ker : ℤ) := Nat.cast_nonneg _
    nlinarith
  set cp := (m' - a').toNat
  set cm := (m' + a').toNat
  have hcp : (cp : ℤ) = m' - a' := Int.toNat_of_nonneg hcplus_pos
  have hcm : (cm : ℤ) = m' + a' := Int.toNat_of_nonneg hcminus_pos
  have hcardp : Nat.card (F - AddMonoidHom.id G).ker = p ^ j * cp := by
    exact_mod_cast (show (Nat.card (F - AddMonoidHom.id G).ker : ℤ) = ((p ^ j : ℕ) : ℤ) * (cp : ℤ) by
      rw [hcp, hplus])
  have hcardm : Nat.card (F + AddMonoidHom.id G).ker = p ^ j * cm := by
    exact_mod_cast (show (Nat.card (F + AddMonoidHom.id G).ker : ℤ) = ((p ^ j : ℕ) : ℤ) * (cm : ℤ) by
      rw [hcm, hminus])
  let xplus : (F - AddMonoidHom.id G).ker := ⟨x + F x, by
    change F (x + F x) - (x + F x) = 0
    rw [map_add, hF2]; abel⟩
  let xminus : (F + AddMonoidHom.id G).ker := ⟨x - F x, by
    change F (x - F x) + (x - F x) = 0
    rw [map_sub, hF2]; abel⟩
  have hxplus_ker : xplus ∈ (nsmulAddMonoidHom (α := (F - AddMonoidHom.id G).ker) cp).ker := by
    apply Subtype.ext
    change cp • (x + F x) = 0
    rw [← natCast_zsmul, hcp]
    have hFx := congrArg F hx
    rw [map_sub, map_zsmul, map_zsmul, hF2, map_zero] at hFx
    have hsum : (m' - a') • (x + F x) = (m' • F x - a' • x) + (m' • x - a' • F x) := by
      rw [sub_smul, smul_add, smul_add]; abel
    rw [hsum, hx, hFx, add_zero]
  have hxminus_ker : xminus ∈ (nsmulAddMonoidHom (α := (F + AddMonoidHom.id G).ker) cm).ker := by
    apply Subtype.ext
    change cm • (x - F x) = 0
    rw [← natCast_zsmul, hcm]
    have hFx := congrArg F hx
    rw [map_sub, map_zsmul, map_zsmul, hF2, map_zero] at hFx
    have hdiff : (m' + a') • (x - F x) = (m' • x - a' • F x) - (m' • F x - a' • x) := by
      rw [add_smul, smul_sub, smul_sub]; abel
    rw [hdiff, hFx, hx, sub_self]
  rw [← range_nsmul_pow_eq_ker_nsmul_of_card_eq_mul hj hcardp htplus] at hxplus_ker
  rw [← range_nsmul_pow_eq_ker_nsmul_of_card_eq_mul hj hcardm htminus] at hxminus_ker
  obtain ⟨yp, hyp⟩ := hxplus_ker
  obtain ⟨ym, hym⟩ := hxminus_ker
  have h2x : p ^ j • (yp.1 + ym.1) = 2 • x := by
    have hp1 : p ^ j • yp.1 = x + F x := congrArg Subtype.val hyp
    have hm1 : p ^ j • ym.1 = x - F x := congrArg Subtype.val hym
    rw [nsmul_add, hp1, hm1, two_nsmul]; abel
  have hcop2 : Nat.Coprime 2 (p ^ j) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm).pow_right j
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop2
  push_cast at huv
  refine ⟨u • (yp.1 + ym.1) + v • x, ?_⟩
  calc p ^ j • (u • (yp.1 + ym.1) + v • x)
      = u • (p ^ j • (yp.1 + ym.1)) + (v * ((p ^ j : ℕ) : ℤ)) • x := by
        rw [nsmul_add, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul,
          mul_comm ((p ^ j : ℕ) : ℤ) u, mul_comm ((p ^ j : ℕ) : ℤ) v, ← smul_smul, natCast_zsmul]
    _ = (u * (2 : ℤ) + v * ((p ^ j : ℕ) : ℤ)) • x := by
        rw [h2x, ← natCast_zsmul, smul_smul, add_smul]
        norm_cast
    _ = x := by
        have huv' : u * 2 + v * ((p ^ j : ℕ) : ℤ) = 1 := by simpa [Nat.cast_pow] using huv
        rw [huv', one_smul]

private theorem finite_point_baseChange_pow {F F₂ : Type*} [Field F] [Field F₂] [Fintype F₂]
    [Algebra F F₂] (C : WeierstrassCurve F) : Finite (C⁄F₂).toAffine.Point :=
  Finite.of_injective (fun Q : (C⁄F₂).toAffine.Point ↦ match Q with
    | .zero => (none : Option (F₂ × F₂))
    | .some x y _ => some (x, y))
    (fun a b h ↦ by
      cases a with
      | zero => cases b with | zero => rfl | some => cases h
      | some x₁ y₁ h₁ => cases b with
        | zero => cases h
        | some x₂ y₂ h₂ => cases h; rfl)

/-- **Finite-field core of B7 at `p ^ j`**: over a quadratic extension `F₂/F`, if `p` is an odd
prime with `p ^ j ∣ (#F + 1)` and `p ^ j ∣ a_q` (`1 ≤ j`), and `Fr` is neither `+1` nor `−1` on
`C(F₂)[p]`, then `m' • Fr P - a' • P = 0` forces `P ∈ p ^ j • C(F₂)`. -/
theorem exists_nsmul_pow_eq_of_quadFrob_combo
    {F F₂ : Type*} [Field F] [Fintype F] [Field F₂] [Fintype F₂] [Algebra F F₂] [DecidableEq F₂]
    (C : WeierstrassCurve F) [C.IsElliptic] (hdeg : Module.finrank F F₂ = 2)
    {p j : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hj : 1 ≤ j) (hpF : (p : F₂) ≠ 0) {m' a' : ℤ}
    (hm : ((p ^ j : ℕ) : ℤ) * m' = (Nat.card F : ℤ) + 1)
    (ha : ((p ^ j : ℕ) : ℤ) * a' = C.frobeniusTrace)
    (hne1 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ P)
    (hne2 : ∃ P : (C⁄F₂).toAffine.Point, p • P = 0 ∧ quadFrob C P ≠ -P)
    {P : (C⁄F₂).toAffine.Point} (hP : m' • quadFrob C P - a' • P = 0) :
    ∃ Y : (C⁄F₂).toAffine.Point, p ^ j • Y = P := by
  have ⟨htp, htm⟩ := natCard_torsion_quadFrob_le C hdeg hp2 hpF hne1 hne2
  refine @exists_nsmul_pow_eq_of_involution (C⁄F₂).toAffine.Point _ (finite_point_baseChange_pow C)
    p j _ hp2 hj (quadFrob C) (quadFrob_quadFrob C hdeg) m' a' ?_ ?_ htp htm P hP
  · rw [natCard_ker_quadFrob_sub_id C hdeg, ← hm, ← ha]; ring
  · rw [natCard_ker_quadFrob_add_id C hdeg, ← hm, ← ha]; ring

end FiniteAbelianPow

section LevelInclusion

variable {F : Type*} [Field F] (E : WeierstrassCurve F)

/-- Natural Galois-equivariant inclusion `E(Fˢ)[p^M] →+[G_F] E(Fˢ)[p^N]` for `M ≤ N`. -/
noncomputable def torsionCoeffPowIncl {p M N : ℕ} (hMN : M ≤ N) :
    E.TorsionCoeff (p ^ M) →+[AbsoluteGaloisGroup F] E.TorsionCoeff (p ^ N) where
  toFun := torsionCoeffCastIncl E (Nat.pow_dvd_pow p hMN)
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := torsionCoeffCastIncl_smul E (Nat.pow_dvd_pow p hMN)

/-- Level inclusion `H¹(F, E[p^M]) →+ H¹(F, E[p^N])` induced by `E[p^M] ↪ E[p^N]`. -/
noncomputable def h1PowIncl {p M N : ℕ} (hMN : M ≤ N) :
    H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p ^ M)) →+
      H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p ^ N)) :=
  explicitCoeff1 (AbsoluteGaloisGroup F) _ (torsionCoeffPowIncl E hMN)
    continuous_of_discreteTopology

theorem toPointH1_h1PowIncl {p M N : ℕ} (hMN : M ≤ N)
    (c : H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p ^ M))) :
    explicitCoeff1 (AbsoluteGaloisGroup F) _ (E.torsionCoeffIncl (p ^ N))
        continuous_of_discreteTopology (h1PowIncl E hMN c) =
      explicitCoeff1 (AbsoluteGaloisGroup F) _ (E.torsionCoeffIncl (p ^ M))
        continuous_of_discreteTopology c := by
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    rfl

theorem torsionRes_h1PowIncl {L : Type*} [Field L] [Algebra F L]
    (ρ : SeparableClosure F →ₐ[F] SeparableClosure L) {p M N : ℕ} (hMN : M ≤ N)
    (c : H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p ^ M))) :
    E.torsionRes ρ (p ^ N) (h1PowIncl E hMN c) =
      h1PowIncl (E⁄L) hMN (E.torsionRes ρ (p ^ M) c) := by
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    simp only [h1PowIncl, WeierstrassCurve.torsionRes_eq_explicitMap1, explicitCoeff1_mk,
      explicitMap1_mk]
    congr 1

theorem galoisConj_h1PowIncl {k K : Type*} [Field k] [Field K] [Algebra k K] [Normal k K]
    (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) {p M N : ℕ} (hMN : M ≤ N)
    (τ : AbsoluteGaloisGroup k) (c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M))) :
    galoisConj k K σ₀ W (p ^ N) τ (h1PowIncl (W⁄K) hMN c) =
      h1PowIncl (W⁄K) hMN (galoisConj k K σ₀ W (p ^ M) τ c) := by
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    simp only [h1PowIncl, galoisConj, conj1, explicitCoeff1_mk, explicitMap1_mk]
    congr 1
    apply Subtype.ext
    funext g
    apply Subtype.ext
    set x := (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff (p ^ M))
      (conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k K σ₀) τ g)
    obtain ⟨P, hP⟩ := (torsionEquiv k K σ₀ W (p ^ M)).surjective x
    have hPN : (torsionEquiv k K σ₀ W (p ^ N))
        (torsionCoeffPowIncl W hMN P) = torsionCoeffPowIncl (W⁄K) hMN x := by
      apply Subtype.ext
      rw [← hP]
      rfl
    change (conjCoeff (torsionEquiv k K σ₀ W (p ^ N)) τ (torsionCoeffPowIncl (W⁄K) hMN x)).1 =
      (conjCoeff (torsionEquiv k K σ₀ W (p ^ M)) τ x).1
    rw [← hPN, ← hP, conjCoeff_apply, conjCoeff_apply,
      AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    rfl

/-- If `E(F)[p] = 0`, then `E(F)[p^k] = 0` for all `k`. -/
theorem torsion_pow_eq_zero_of_torsion_eq_zero [DecidableEq F] {p : ℕ}
    (htors : ∀ P : E.toAffine.Point, p • P = 0 → P = 0) :
    ∀ k : ℕ, ∀ P : E.toAffine.Point, p ^ k • P = 0 → P = 0 := by
  intro k
  induction k with
  | zero => intro P hP; simpa using hP
  | succ k ih =>
    intro P hP
    rw [pow_succ, mul_nsmul] at hP
    exact ih P (htors _ hP)

/-- If `E(F)[p] = 0`, then `h1PowIncl : H¹(F, E[p^M]) →+ H¹(F, E[p^N])` is **injective**. -/
theorem h1PowIncl_injective_of_torsion_eq_zero [DecidableEq F] {p M N : ℕ} (hMN : M ≤ N)
    (htors : ∀ P : E.toAffine.Point, p • P = 0 → P = 0) :
    Function.Injective (h1PowIncl (p := p) E hMN) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    rw [h1PowIncl, explicitCoeff1_mk, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨P, hP⟩ := hc
    -- `p ^ M • P` is `G_F`-fixed and killed by `p ^ (N - M)`, hence `0` since `E(F)[p] = 0`.
    have hfix : ∀ g : AbsoluteGaloisGroup F, g • (p ^ M • P.1) = p ^ M • P.1 := by
      intro g
      have hg := congrArg (fun f : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N) ↦ (f g).1) hP
      have hzM : p ^ M • (z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ M)) g = 0 :=
        AddSubgroup.torsionBy.nsmul _
      have hg' : g • P.1 - P.1 = ((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ M)) g).1 :=
        hg
      have h0 : p ^ M • (g • P.1 - P.1) = 0 := by
        rw [hg']
        exact congrArg Subtype.val hzM
      rw [nsmul_sub, smul_comm] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨Q, hQ⟩ := E.mem_H0_pointCoeff_iff.1 hfix
    have hQ0 : Q = 0 := by
      refine torsion_pow_eq_zero_of_torsion_eq_zero E htors (N - M) Q ?_
      apply E.basePointCoeff_injective
      rw [map_nsmul, map_zero, hQ, ← mul_nsmul, ← pow_add, show M + (N - M) = N by omega]
      exact AddSubgroup.torsionBy.nsmul_iff.mp P.2
    have hPM : p ^ M • P.1 = 0 := by rw [← hQ, hQ0, map_zero]
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨⟨P.1, AddSubgroup.torsionBy.nsmul_iff.mpr hPM⟩, ?_⟩
    ext g
    exact congrArg (fun f : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N) ↦ (f g).1) hP

/-- If `E(F)[p] = 0` and `p ^ N` is invertible in `F`, then every class `c ∈ H¹(F, E[p^N])` killed
by `p ^ M` (`M ≤ N`) lies in the image of `h1PowIncl : H¹(F, E[p^M]) →+ H¹(F, E[p^N])`. -/
theorem h1PowIncl_surj_of_pow_nsmul_eq_zero [DecidableEq F] [E.IsElliptic] {p M N : ℕ} (hMN : M ≤ N)
    (hpM : IsUnit ((p ^ M : ℕ) : F))
    (htors : ∀ P : E.toAffine.Point, p • P = 0 → P = 0)
    {c : H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p ^ N))} (hc : p ^ M • c = 0) :
    ∃ c' : H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p ^ M)), h1PowIncl E hMN c' = c := by
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    -- Define `π : E[p^N] →+[G_F] E[p^(N - M)]`, `P ↦ p ^ M • P`.
    let π : E.TorsionCoeff (p ^ N) →+[AbsoluteGaloisGroup F] E.TorsionCoeff (p ^ (N - M)) :=
      { toFun := fun P ↦ ⟨p ^ M • P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← mul_nsmul, ← pow_add, show M + (N - M) = N by omega]
          exact AddSubgroup.torsionBy.nsmul_iff.mp P.2)⟩
        map_zero' := Subtype.ext (nsmul_zero _)
        map_add' := fun a b ↦ Subtype.ext (nsmul_add _ _ _)
        map_smul' := fun g P ↦ Subtype.ext (by
          change p ^ M • (g • P.1) = g • (p ^ M • P.1)
          rw [smul_comm]) }
    let π1 := explicitCoeff1 (AbsoluteGaloisGroup F) _ π continuous_of_discreteTopology
    -- `h1PowIncl (N - M ≤ N) (π1 [z]) = p ^ M • [z] = 0`, so `π1 [z] = 0` by injectivity!
    have hcomp : h1PowIncl E (Nat.sub_le N M) (π1 (z : H1 _ _)) = p ^ M • (z : H1 _ _) := by
      dsimp only [π1]
      rw [h1PowIncl, explicitCoeff1_mk, explicitCoeff1_mk, ← QuotientAddGroup.mk_nsmul]
      congr 1
    have hπ0 : π1 (z : H1 _ _) = 0 :=
      h1PowIncl_injective_of_torsion_eq_zero E (Nat.sub_le N M) htors
        (by rw [hcomp, hc, map_zero])
    dsimp only [π1] at hπ0
    rw [explicitCoeff1_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hπ0
    obtain ⟨P, hP⟩ := hπ0
    -- Lift `P ∈ E[p^(N - M)]` to `Q ∈ E[p^N]` with `p ^ M • Q = P`.
    obtain ⟨Q₀, hQ₀⟩ := exists_nsmul_eq_of_isUnit (W := E) hpM P.1
    have hQN : p ^ N • Q₀ = 0 := by
      rw [show N = M + (N - M) by omega, pow_add, mul_nsmul, hQ₀]
      exact AddSubgroup.torsionBy.nsmul_iff.mp P.2
    let Q : E.TorsionCoeff (p ^ N) := ⟨Q₀, AddSubgroup.torsionBy.nsmul_iff.mpr hQN⟩
    -- Subtract `d0 Q` from `z`; the result takes values in `E[p^M]`.
    have hz'_mem : ∀ g : AbsoluteGaloisGroup F,
        p ^ M • (((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g).1 - (g • Q.1 - Q.1)) = 0 := by
      intro g
      have hg := congrArg (fun f : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ (N - M)) ↦ (f g).1) hP
      have hg' : g • P.1 - P.1 = p ^ M • ((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g).1 :=
        hg
      rw [nsmul_sub, nsmul_sub, smul_comm, hQ₀, hg', sub_self]
    let f' : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ M) := fun g ↦
      ⟨((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g).1 - (g • Q.1 - Q.1),
        AddSubgroup.torsionBy.nsmul_iff.mpr (hz'_mem g)⟩
    have hf'_cont : Continuous f' := by
      rw [continuous_discrete_rng]
      intro y
      have hcontN : Continuous (fun g : AbsoluteGaloisGroup F ↦
          (z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g - (g • Q - Q)) :=
        (mem_Z1_iff.1 z.2).1.sub ((continuous_id.smul continuous_const).sub continuous_const)
      have hpre : f' ⁻¹' {y} =
          (fun g : AbsoluteGaloisGroup F ↦
            (z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g - (g • Q - Q)) ⁻¹'
            {torsionCoeffPowIncl E hMN y} := by
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro h
          have hv : (f' g).1 = y.1 := congrArg Subtype.val h
          exact Subtype.ext hv
        · intro h
          have hv : ((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g - (g • Q - Q)).1 =
              (torsionCoeffPowIncl E hMN y).1 := congrArg Subtype.val h
          exact Subtype.ext hv
      rw [hpre]
      exact (isOpen_discrete _).preimage hcontN
    have hf'_coc : groupCohomology.IsCocycle₁ f' := by
      intro g h
      apply Subtype.ext
      have hzc : ((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) (g * h)).1 =
          g • ((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) h).1 +
          ((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g).1 :=
        congrArg Subtype.val ((mem_Z1_iff.1 z.2).2 g h)
      change ((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) (g * h)).1 -
          ((g * h) • Q.1 - Q.1) =
        g • (((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) h).1 - (h • Q.1 - Q.1)) +
          (((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g).1 - (g • Q.1 - Q.1))
      rw [hzc, smul_sub, smul_sub, mul_smul]
      abel
    let z' : Z1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p ^ M)) :=
      ⟨f', mem_Z1_iff.2 ⟨hf'_cont, hf'_coc⟩⟩
    refine ⟨(z' : H1 _ _), ?_⟩
    rw [h1PowIncl, explicitCoeff1_mk, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨-Q, ?_⟩
    ext g
    change g • (-Q.1) - (-Q.1) =
      (((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g).1 - (g • Q.1 - Q.1)) -
        ((z : AbsoluteGaloisGroup F → E.TorsionCoeff (p ^ N)) g).1
    rw [smul_neg]
    abel

end LevelInclusion

section GlobalReciprocityPow

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]

/-- **Global reciprocity at arbitrary nonzero modulus `m`** (in particular `m = p ^ M`):
if `a, b ∈ H¹(K, E[m])` satisfy the Selmer conditions away from a finite set `S` of finite places,
their local Tate pairings at the places of `S` sum to zero. -/
theorem sum_localTateWeilPairing_pow_eq_zero_of_isSelmerAway {m : ℕ} (hm0 : m ≠ 0)
    (ρ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Finset (HeightOneSpectrum (𝓞 K))) {a b : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff m)}
    (ha : IsSelmerAway E m S a) (hb : IsSelmerAway E m S b) :
    ∑ v ∈ S, (E⁄(v.adicCompletion K)).localTateWeilPairing m (Nat.cast_ne_zero.2 hm0).isUnit
      (E.torsionRes (ρ v) m a) (E.torsionRes (ρ v) m b) = 0 := by
  classical
  have : NeZero m := ⟨hm0⟩
  have hmK : IsUnit (m : K) := (Nat.cast_ne_zero.2 hm0).isUnit
  have h := E.finsum_localTateWeilPairing_add_sum_infiniteTateWeilPairing_eq_zero m hmK a b ρ
    (fun w ↦ placeEmb (Sum.inr w))
  dsimp only at h
  have hinf : ∀ w : InfinitePlace K, (E⁄w.Completion).infiniteTateWeilPairing m
      (E.torsionRes (placeEmb (Sum.inr w)) m a) (E.torsionRes (placeEmb (Sum.inr w)) m b) = 0 := by
    intro w
    have hw : (Sum.inr w : Place K) ∉ Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))) := by
      rintro ⟨u, -, hu⟩
      exact Sum.inl_ne_inr hu
    refine (E⁄w.Completion).infiniteTateWeilPairing_eq_zero_of_mem_ker m ?_ ?_
    · rw [AddMonoidHom.mem_ker, ← pointRes_torsionCoeffIncl]
      exact ha _ hw
    · rw [AddMonoidHom.mem_ker, ← pointRes_torsionCoeffIncl]
      exact hb _ hw
  rw [Finset.sum_eq_zero fun w _ ↦ hinf w, add_zero,
    finsum_eq_sum_of_support_subset _ (s := S) fun v hv ↦ by
      by_contra hvS
      apply hv
      have hv' : (Sum.inl v : Place K) ∉ Sum.inl '' (S : Set (HeightOneSpectrum (𝓞 K))) := by
        rintro ⟨u, hu, huv⟩
        exact hvS (Sum.inl_injective huv ▸ hu)
      have ha' := torsionRes_mem_ker_of_pointRes_eq_zero v (ρ v) (ha _ hv')
      have hb' := torsionRes_mem_ker_of_pointRes_eq_zero v (ρ v) (hb _ hv')
      rw [← range_kummerMap _ _ (by simpa using hmK.map (algebraMap K (v.adicCompletion K)))]
        at ha' hb'
      obtain ⟨P, hP⟩ := ha'
      obtain ⟨Q, hQ⟩ := hb'
      beta_reduce
      rw [← hP, ← hQ]
      exact localTateWeilPairing_kummerMap_kummerMap_eq_zero _ _ _ P Q] at h
  exact h

end GlobalReciprocityPow

section LocalLevelInclusion

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  {W : WeierstrassCurve k} {p : ℕ} [Fact p.Prime]

omit [NumberField k] [Fact p.Prime] in
/-- `c ∈ Sel_{p^M}(E/K) ↔ h1PowIncl c ∈ Sel_{p^N}(E/K)`. -/
theorem h1PowIncl_mem_selmerSpacePow_iff [W.IsElliptic] {M N : ℕ} (hMN : M ≤ N)
    (c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M))) :
    c ∈ selmerSpacePow W p M ↔ h1PowIncl (W⁄K) hMN c ∈ selmerSpacePow W p N := by
  simp only [selmerSpacePow, AddSubgroup.mem_toZModSubmodule, mem_selmerGroup_iff,
    mem_shafarevichTateGroup_iff]
  constructor <;> intro h v
  · have := h v
    rwa [← toPointH1_h1PowIncl (W⁄K) hMN c] at this
  · have := h v
    rwa [toPointH1_h1PowIncl (W⁄K) hMN c] at this

omit [NumberField k] [Fact p.Prime] in
/-- `IsSelmerAway` descends along `h1PowIncl`. -/
theorem isSelmerAway_pow_of_h1PowIncl {M N : ℕ} (hMN : M ≤ N)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    {c : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M))}
    (hc : IsSelmerAway (W⁄K) (p ^ N) S (h1PowIncl (W⁄K) hMN c)) :
    IsSelmerAway (W⁄K) (p ^ M) S c := fun v hv ↦ by
  have := hc v hv
  unfold toPointH1 at this ⊢
  rwa [toPointH1_h1PowIncl (W⁄K) hMN c] at this

/-- At a level-`p^N` Kolyvagin place `ℓ`, `h1PowIncl` on local cohomology
`H¹(K_w, E[p^M]) →+ H¹(K_w, E[p^N])` is **injective**, because `G_{K_w}` fixes `E[p^N]`. -/
theorem h1PowIncl_local_injective {M N : ℕ} (hMN : M ≤ N) (ℓ : KolyvaginPlacePow K W p N) :
    Function.Injective (h1PowIncl (p := p) ((W⁄K)⁄(ℓ.w.adicCompletion K)) hMN) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    rw [h1PowIncl, explicitCoeff1_mk, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨P, hP⟩ := hc
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    ext g
    have hg := congrArg (fun f : AbsoluteGaloisGroup (ℓ.w.adicCompletion K) →
      ((W⁄K)⁄(ℓ.w.adicCompletion K)).TorsionCoeff (p ^ N) ↦ (f g).1) hP
    have hPfix := ℓ.smul_torsionCoeff_base_eq_self P g
    have hP0 : (g • P - P).1 = 0 := by rw [hPfix, sub_self]; rfl
    change (g • (0 : ((W⁄K)⁄(ℓ.w.adicCompletion K)).TorsionCoeff (p ^ M)) - 0).1 = _
    rw [smul_zero, sub_zero]
    exact hP0.symm.trans hg

/-- At a level-`p^N` Kolyvagin place `ℓ`, `h1PowIncl` **preserves and reflects** unramifiedness:
`v ∈ U M ℓ ↔ h1PowIncl v ∈ U N ℓ`. -/
theorem h1PowIncl_local_mem_unramified_iff {M N : ℕ} (hMN : M ≤ N)
    (ℓ : KolyvaginPlacePow K W p N) (v : LocalH1Pow W p M ℓ) :
    v ∈ unramifiedAtPow W p M ℓ ↔
      h1PowIncl ((W⁄K)⁄(ℓ.w.adicCompletion K)) hMN v ∈ unramifiedAtPow W p N ℓ := by
  let Kw := ℓ.w.adicCompletion K
  let E := (W⁄K)⁄Kw
  induction v using QuotientAddGroup.induction_on with
  | _ z =>
    have hIN : ∀ i ∈ separableClosureInertiaSubgroup Kw, ∀ P : E.TorsionCoeff (p ^ N), i • P = P :=
      ℓ.isKolyvagin.inertia
    have hIM : ∀ i ∈ separableClosureInertiaSubgroup Kw, ∀ P : E.TorsionCoeff (p ^ M), i • P = P :=
      fun i hi P ↦ by
        apply torsionCoeffCastIncl_injective E (Nat.pow_dvd_pow p hMN)
        rw [torsionCoeffCastIncl_smul]
        exact hIN i hi _
    constructor
    · intro hv
      rw [unramifiedAtPow, mem_unramified, mem_unramifiedTorsionCohomology_iff] at hv ⊢
      have hzI : ∀ i ∈ separableClosureInertiaSubgroup Kw,
          (z : AbsoluteGaloisGroup Kw → E.TorsionCoeff (p ^ M)) i = 0 :=
        fun i hi ↦ apply_eq_zero_of_explicitRes1_eq_zero _ hIM z hv hi
      rw [h1PowIncl, explicitCoeff1_mk]
      exact explicitRes1_eq_zero_of_apply_eq_zero _ _ fun i hi ↦ by
        change torsionCoeffPowIncl E hMN ((z : AbsoluteGaloisGroup Kw → E.TorsionCoeff (p ^ M)) i) = 0
        rw [hzI i hi, map_zero]
    · intro hv
      rw [unramifiedAtPow, mem_unramified, mem_unramifiedTorsionCohomology_iff,
        h1PowIncl, explicitCoeff1_mk] at hv
      rw [unramifiedAtPow, mem_unramified, mem_unramifiedTorsionCohomology_iff]
      refine explicitRes1_eq_zero_of_apply_eq_zero _ _ fun i hi ↦ ?_
      have h0 := apply_eq_zero_of_explicitRes1_eq_zero _ hIN _ hv hi
      exact torsionCoeffCastIncl_injective E (Nat.pow_dvd_pow p hMN) h0

end LocalLevelInclusion

section HeegnerLevelCompat

variable {K : Type*} [Field K] {W : WeierstrassCurve K} {ι : Type*} [DecidableEq ι]
  {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
  {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]

/-- Lower the modulus of a `HeegnerSystem` from `m₂` to any divisor `m₁ ∣ m₂`, keeping the
exact same Galois levels, generators, transversals, and Heegner points. -/
noncomputable def heegnerSystemOfDvd {m₁ m₂ : ℕ} (hdvd : m₁ ∣ m₂) (H : HeegnerSystem W m₂ ι Γ A) :
    HeegnerSystem W m₁ ι Γ A where
  level := H.level
  N_le := H.N_le
  σ := H.σ
  m := H.m
  pow_m := H.pow_m
  a := H.a
  p_dvd_m q := hdvd.trans (H.p_dvd_m q)
  p_dvd_a q := (Int.natCast_dvd_natCast.mpr hdvd).trans (H.p_dvd_a q)
  R := H.R
  isTransversal := H.isTransversal
  y := H.y
  trace := H.trace

/-- **Level compatibility of Kolyvagin classes**: for `M ≤ N`,
`h1PowIncl (κ_{s, M}) = p ^ (N - M) • κ_{s, N}` inside `H¹(K, E[p^N])`! -/
theorem h1PowIncl_kappa_eq_pow_nsmul [W.IsElliptic] {p M N : ℕ} (hMN : M ≤ N)
    (H : HeegnerSystem W (p ^ N) ι Γ A)
    (hAN : ∀ s, ∀ a : A s, p ^ N • a = 0 → a = 0)
    (hAM : ∀ s, ∀ a : A s, p ^ M • a = 0 → a = 0)
    (hmN : IsUnit ((p ^ N : ℕ) : K)) (hmM : IsUnit ((p ^ M : ℕ) : K))
    (s : Finset ι) :
    h1PowIncl W hMN ((heegnerSystemOfDvd (Nat.pow_dvd_pow p hMN) H).kappa hAM hmM s) =
      p ^ (N - M) • H.kappa hAN hmN s := by
  set HM := heegnerSystemOfDvd (Nat.pow_dvd_pow p hMN) H
  have hPeq : (HM.level s).incl (HM.derivativePoint s) = (H.level s).incl (H.derivativePoint s) := rfl
  obtain ⟨RN, hRN⟩ := exists_nsmul_eq_of_isUnit (W := W) hmN ((H.level s).incl (H.derivativePoint s))
  let RM : W.PointCoeff := p ^ (N - M) • RN
  have hRM : p ^ M • RM = (HM.level s).incl (HM.derivativePoint s) := by
    rw [hPeq, ← hRN]
    change p ^ M • (p ^ (N - M) • RN) = p ^ N • RN
    rw [← mul_nsmul, ← pow_add, show (N - M) + M = N by omega]
  rw [HeegnerSystem.kappa, HeegnerSystem.kappa,
    DescentDatum.kappa_eq_descentClass _ hmM hRM,
    DescentDatum.kappa_eq_descentClass _ hmN hRN]
  -- Uniqueness of `p^M`-th parts in `E(K[s])` gives `Q_M g = p ^ (N - M) • Q_N g`.
  have hQ : ∀ g : AbsoluteGaloisGroup K,
      (HM.descentDatum hAM s).Q g = p ^ (N - M) • (H.descentDatum hAN s).Q g := by
    intro g
    refine (HM.descentDatum hAM s).eq_of_nsmul_eq ((HM.descentDatum hAM s).smul_Q g)
      (fun n hn ↦ by rw [smul_comm, (H.descentDatum hAN s).smul_Q g n hn]) ?_
    rw [(HM.descentDatum hAM s).nsmul_Q, ← mul_nsmul, ← pow_add,
      show (N - M) + M = N by omega, (H.descentDatum hAN s).nsmul_Q, hPeq]
  rw [DescentDatum.descentClass, DescentDatum.descentClass, h1PowIncl]
  let zM : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff (p ^ M)) :=
    ⟨(HM.descentDatum hAM s).descentCocycle hRM, (HM.descentDatum hAM s).descentCocycle_mem_Z1 hRM⟩
  let zN : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff (p ^ N)) :=
    ⟨(H.descentDatum hAN s).descentCocycle hRN, (H.descentDatum hAN s).descentCocycle_mem_Z1 hRN⟩
  change explicitCoeff1 (AbsoluteGaloisGroup K) _ (torsionCoeffPowIncl W hMN) _
      (zM : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff (p ^ M))) =
    p ^ (N - M) • (zN : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff (p ^ N)))
  rw [explicitCoeff1_mk, ← QuotientAddGroup.mk_nsmul]
  congr 1
  ext g
  change ((HM.descentDatum hAM s).descentCocycle hRM g).1 =
    p ^ (N - M) • ((H.descentDatum hAN s).descentCocycle hRN g).1
  rw [DescentDatum.coe_descentCocycle, DescentDatum.coe_descentCocycle, hQ g]
  change g • (p ^ (N - M) • RN) - p ^ (N - M) • RN - p ^ (N - M) • (H.descentDatum hAN s).Q g =
    p ^ (N - M) • (g • RN - RN - (H.descentDatum hAN s).Q g)
  rw [nsmul_sub, nsmul_sub, smul_comm]

end HeegnerLevelCompat

section FiniteSingularPow

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  [IsGalois k K] {W : WeierstrassCurve k} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime]

theorem isIntegral_valExt_fs {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] : IsIntegral 𝒪[M] (E⁄M) :=
  isIntegral_valuationSubring_baseChange E

theorem isElliptic_integralModel_valExt_fs {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_fs E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

theorem isElliptic_integralModel_eq_fs {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂)
    [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    (hE₁ : (integralModel 𝒪[L] E₁).IsElliptic) :
    (integralModel 𝒪[L] E₂).IsElliptic := by
  subst h; exact hE₁

theorem integralModel_map_residue_valExt_fs {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).map
        (residue (valuation M).valuationSubring) =
      ((integralModel 𝒪[L] E).map (residue 𝒪[L]))⁄𝓀[M] := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_fs E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  change (integralModel 𝒪[M] (E⁄M)).map (residue 𝒪[M]) = _
  rw [h, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg _ (RingHom.ext fun x ↦ (ResidueField.algebraMap_residue x).symm)

theorem integralModel_map_residue_congr_fs {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂)
    [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂] :
    (integralModel (valuation L).valuationSubring E₁.toAffine).map
        (residue (valuation L).valuationSubring) =
      (integralModel (valuation L).valuationSubring E₂.toAffine).map
        (residue (valuation L).valuationSubring) := by
  subst h; rfl

theorem integralModel_map_residue_baseChange_tower_fs {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] {D : WeierstrassCurve 𝓀[L]}
    (hD : (integralModel (valuation L).valuationSubring E.toAffine).map
        (residue (valuation L).valuationSubring) = D) :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).map
        (residue (valuation M).valuationSubring) = D⁄𝓀[M] := by
  rw [integralModel_map_residue_valExt_fs (M := M) E]
  exact congrArg (·⁄𝓀[M]) hD

private theorem cast_reductionHom_mapAlong_fs {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    [DecidableEq L] [DecidableEq M] [DecidableEq 𝓀[L]] [DecidableEq 𝓀[M]]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]
    {D : WeierstrassCurve 𝓀[L]}
    (hD : (integralModel (valuation L).valuationSubring E.toAffine).map
        (residue (valuation L).valuationSubring) = D)
    (P : E.toAffine.Point) :
    haveI := isElliptic_integralModel_valExt_fs (M := M) E
    haveI : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
      inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
    AddEquiv.cast (M := fun V ↦ V.toAffine.Point)
        (integralModel_map_residue_baseChange_tower_fs (M := M) E hD)
        (Affine.Point.reductionHom (valuation M)
          (Affine.Point.mapAlong (algebraMap L M) (algebraMap L M).injective P)) =
      Affine.Point.mapAlong (algebraMap 𝓀[L] 𝓀[M]) (algebraMap 𝓀[L] 𝓀[M]).injective
        (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hD
          (Affine.Point.reductionHom (valuation L) P)) := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_fs E
  have := isElliptic_integralModel_valExt_fs (M := M) E
  have : (integralModel (valuation L).valuationSubring E.toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[L] E).IsElliptic)
  rcases P with _ | ⟨x, y, hxy⟩
  · have h0 : Affine.Point.mapAlong (algebraMap L M) (algebraMap L M).injective
        (0 : E.toAffine.Point) = (0 : (E⁄M).toAffine.Point) := rfl
    rw [← Affine.Point.zero_def, h0, map_zero, map_zero, map_zero, map_zero,
      Affine.Point.mapAlong_zero]
    rfl
  · have hnsM_pt : (E⁄M).toAffine.Nonsingular (algebraMap L M x) (algebraMap L M y) :=
      (Affine.map_nonsingular E.toAffine (algebraMap L M).injective x y).mpr hxy
    have hsome : Affine.Point.mapAlong (algebraMap L M) (algebraMap L M).injective
        (Affine.Point.some x y hxy) =
        Affine.Point.some (W' := (E⁄M).toAffine) (algebraMap L M x) (algebraMap L M y)
          hnsM_pt := rfl
    by_cases hx : valuation L x ≤ 1
    · have hy : valuation L y ≤ 1 :=
        Affine.valuation_y_le_one_of_valuation_x_le_one (valuation L) hxy.left hx
      have hxM : valuation M (algebraMap L M x) ≤ 1 :=
        (ValuativeRel.isEquiv (valuation L)
          ((valuation M).comap (algebraMap L M))).le_one_iff_le_one.mp hx
      have hnsL := (Affine.some_mem_nonsingularReduction_iff (valuation L) hxy hx).mp (by simp)
      have hnsM := (Affine.some_mem_nonsingularReduction_iff (valuation M) hnsM_pt hxM).mp (by simp)
      rw [hsome,
        Affine.Point.reductionHom_some_of_valuation_le_one (valuation M) _ hxM hnsM,
        Affine.Point.reductionHom_some_of_valuation_le_one (valuation L) _ hx hnsL,
        AddEquiv.cast_apply, AddEquiv.cast_apply,
        Affine.Point.cast_some (integralModel_map_residue_baseChange_tower_fs (M := M) E hD),
        Affine.Point.cast_some hD, Affine.Point.mapAlong_some]
      congr 1
    · have hx1 : 1 < valuation L x := not_le.mp hx
      have hxM1 : 1 < valuation M (algebraMap L M x) :=
        (ValuativeRel.isEquiv (valuation L)
          ((valuation M).comap (algebraMap L M))).one_lt_iff_one_lt.mp hx1
      rw [hsome, Affine.Point.reductionHom_some_of_one_lt _ _ hxM1,
        Affine.Point.reductionHom_some_of_one_lt _ _ hx1, map_zero, map_zero]
      rfl

private theorem map_P0_F_eq_fs {Kw : Type*} [Field Kw] [DecidableEq Kw]
    (E : WeierstrassCurve Kw)
    (F : IntermediateField Kw (AlgebraicClosure Kw))
    [DecidableEq F]
    (P₀ : E.toAffine.Point) :
    letI := Classical.decEq (AlgebraicClosure Kw)
    Affine.Point.map F.val
        (Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective P₀) =
      Affine.Point.map (separableClosure Kw (AlgebraicClosure Kw)).val
        (E.pointCoeffEquiv.symm (E.basePointCoeff P₀)) := by
  let : DecidableEq (AlgebraicClosure Kw) := Classical.decEq (AlgebraicClosure Kw)
  rcases P₀ with _ | ⟨x, y, hxy⟩
  · have h0 : Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective
        (0 : E.toAffine.Point) = (0 : (E⁄F).toAffine.Point) := rfl
    rw [← Affine.Point.zero_def, h0, map_zero, map_zero, map_zero, map_zero]
  · have hnsF_pt : (E⁄F).toAffine.Nonsingular (algebraMap Kw F x) (algebraMap Kw F y) :=
      (Affine.map_nonsingular E.toAffine (algebraMap Kw F).injective x y).mpr hxy
    have hsome : Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective
        (Affine.Point.some x y hxy) =
        Affine.Point.some (W' := (E⁄F).toAffine)
          (algebraMap Kw F x) (algebraMap Kw F y) hnsF_pt := rfl
    rw [hsome, basePointCoeff_some, AddEquiv.symm_apply_apply, Affine.Point.map_some]
    change Affine.Point.some _ _ _ = Affine.Point.some
      ((separableClosure Kw (AlgebraicClosure Kw)).val (algebraMap Kw (SeparableClosure Kw) x))
      ((separableClosure Kw (AlgebraicClosure Kw)).val (algebraMap Kw (SeparableClosure Kw) y)) _
    congr 1

private theorem quadFrob_combo_of_red_zero_fs
    {kv Kw : Type*} [Field kv] [ValuativeRel kv] [TopologicalSpace kv] [IsNonarchimedeanLocalField kv]
    [Field Kw] [ValuativeRel Kw] [TopologicalSpace Kw] [IsNonarchimedeanLocalField Kw]
    [Algebra kv Kw] [ValuativeExtension kv Kw] [DecidableEq Kw]
    [Fintype 𝓀[kv]] [Fintype 𝓀[Kw]] [DecidableEq 𝓀[Kw]]
    (E : WeierstrassCurve Kw) [IsIntegral 𝒪[Kw] E] [(integralModel 𝒪[Kw] E).IsElliptic]
    [(integralModel (valuation Kw).valuationSubring E.toAffine).IsElliptic]
    (C : WeierstrassCurve 𝓀[kv])
    (hKw_red : (integralModel (valuation Kw).valuationSubring E.toAffine).map
        (residue (valuation Kw).valuationSubring) = C⁄𝓀[Kw])
    (F : Type*) [Field F] [Algebra Kw F] [DecidableEq F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeExtension Kw F] [DecidableEq 𝓀[F]]
    [(integralModel (valuation F).valuationSubring (E⁄F).toAffine).IsElliptic]
    (D'_F : (E⁄F).toAffine.Point) (P₀ : E.toAffine.Point) (m' a' : ℤ)
    (hDF_red :
      let hCF := integralModel_map_residue_baseChange_tower_fs (M := F) E hKw_red
      AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hCF
          (Affine.Point.reductionHom (valuation F) D'_F) =
        Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
          (quadFrob C (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hKw_red
            (Affine.Point.reductionHom (valuation Kw) P₀))))
    (hredQ :
      let P₀_F : (E⁄F).toAffine.Point :=
        Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective P₀
      Affine.Point.reductionHom (valuation F) (m' • D'_F - a' • P₀_F) = 0) :
    let redP₀ : (C⁄𝓀[Kw]).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point) hKw_red
        (Affine.Point.reductionHom (valuation Kw) P₀)
    m' • quadFrob C redP₀ - a' • redP₀ = 0 := by
  let hCF := integralModel_map_residue_baseChange_tower_fs (M := F) E hKw_red
  let redP₀ : (C⁄𝓀[Kw]).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point) hKw_red
      (Affine.Point.reductionHom (valuation Kw) P₀)
  let P₀_F : (E⁄F).toAffine.Point :=
    Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective P₀
  have hred_P₀F : AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF
      (Affine.Point.reductionHom (valuation F) P₀_F) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective redP₀ :=
    cast_reductionHom_mapAlong_fs (M := F) E hKw_red P₀
  apply Affine.Point.mapAlong_injective (algebraMap 𝓀[Kw] 𝓀[F])
    (algebraMap 𝓀[Kw] 𝓀[F]).injective
  rw [Affine.Point.mapAlong_zero, sub_eq_add_neg, Affine.Point.mapAlong_add,
    Affine.Point.mapAlong_neg, ← sub_eq_add_neg, Affine.Point.mapAlong_zsmul,
    Affine.Point.mapAlong_zsmul, ← hDF_red, ← hred_P₀F]
  have hQ_cast : AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF
      (Affine.Point.reductionHom (valuation F) (m' • D'_F - a' • P₀_F)) =
    m' • AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF
        (Affine.Point.reductionHom (valuation F) D'_F) -
      a' • AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF
        (Affine.Point.reductionHom (valuation F) P₀_F) := by
    rw [map_sub, map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  change m' • AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point)
      hCF (Affine.Point.reductionHom (valuation F) D'_F) -
    a' • AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[F] ↦ V.toAffine.Point) hCF
      (Affine.Point.reductionHom (valuation F) P₀_F) = 0
  rw [← hQ_cast, hredQ, map_zero]

/-- **Finite–singular step at modulus `p ^ M`** (`1 ≤ M ≤ N`): if `loc_ℓ(κ_{s, M})` is unramified
at a level-`p^N` Kolyvagin place `ℓ` of good reduction, then `loc_ℓ(κ_{s \ {q}, M}) = 0`. -/
theorem locAtPow_eq_zero_of_mem_unramified {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {ι : Type*} [DecidableEq ι]
    {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem (W⁄K) (p ^ M) ι Γ A)
    (hA : ∀ s, ∀ a : A s, p ^ M • a = 0 → a = 0)
    (hm : IsUnit ((p ^ M : ℕ) : K)) (hp2 : p ≠ 2)
    (s : Finset ι) {q : ι} (hq : q ∈ s) (ℓ : KolyvaginPlacePow K W p N)
    [IsIntegral 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))]
    [(integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).IsElliptic]
    [DecidableEq (ℓ.w.adicCompletion K)]
    [Fintype 𝓀[ℓ.v.adicCompletion k]] [Fintype 𝓀[ℓ.w.adicCompletion K]]
    [DecidableEq 𝓀[ℓ.w.adicCompletion K]]
    (hm_eq : (H.m q : ℤ) = (Nat.card 𝓀[ℓ.v.adicCompletion k] : ℤ) + 1)
    (ha_eq : H.a q =
      ((integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
        (residue 𝒪[ℓ.v.adicCompletion k])).frobeniusTrace)
    {y' : A s} (hy' : (H.level s).incl y' = (H.level (s.erase q)).incl (H.y (s.erase q)))
    (hcompat : (H.level s).incl (∑ r ∈ H.R s, r • groupRingAct (Γ s) (A s)
        (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) y') =
      (H.level (s.erase q)).incl (H.derivativePoint (s.erase q)))
    (hsplit : ∀ g : AbsoluteGaloisGroup (ℓ.w.adicCompletion K),
      absoluteGaloisGroupMap (localization ℓ.w) g ∈ (H.level (s.erase q)).N)
    (hram : ∃ g ∈ separableClosureInertiaSubgroup (ℓ.w.adicCompletion K),
      (H.level s).res (absoluteGaloisGroupMap (localization ℓ.w) g) = H.σ s q)
    (hfrob_cong : ∀ (P₀ : ((W⁄K)⁄(ℓ.w.adicCompletion K)).toAffine.Point),
      ((W⁄K)⁄(ℓ.w.adicCompletion K)).basePointCoeff P₀ =
        (W⁄K).pointCoeffBaseChange (localization ℓ.w)
          ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q))) →
      ∃ (F : IntermediateField (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)))
        (_ : FiniteDimensional (ℓ.w.adicCompletion K) F)
        (D'_F : (((W⁄K)⁄(ℓ.w.adicCompletion K))⁄F).toAffine.Point),
        letI := Classical.decEq (AlgebraicClosure (ℓ.w.adicCompletion K))
        letI := Classical.decEq F
        letI := finiteIntermediateFieldValuativeRel (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        letI := finiteIntermediateFieldTopology (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        haveI := finiteIntermediateField_isNonarchimedeanLocalField (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        haveI := finiteIntermediateField_valuativeExtension (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        letI := Classical.decEq 𝓀[F]
        let C := (integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
          (residue 𝒪[ℓ.v.adicCompletion k])
        let hW := baseChange_square (k := ℓ.v.adicCompletion k) (F₀ := K)
          (F := ℓ.w.adicCompletion K) W
        haveI : IsIntegral 𝒪[ℓ.w.adicCompletion K] ((W⁄(ℓ.v.adicCompletion k))⁄
            (ℓ.w.adicCompletion K)) :=
          isIntegral_valExt_fs (W⁄(ℓ.v.adicCompletion k))
        haveI : IsIntegral 𝒪[ℓ.w.adicCompletion K] ((W⁄K)⁄(ℓ.w.adicCompletion K)) :=
          hW ▸ inferInstance
        haveI : (integralModel 𝒪[ℓ.w.adicCompletion K]
            ((W⁄K)⁄(ℓ.w.adicCompletion K))).IsElliptic :=
          isElliptic_integralModel_eq_fs hW
            (isElliptic_integralModel_valExt_fs (W⁄(ℓ.v.adicCompletion k)))
        haveI : (integralModel (valuation (ℓ.w.adicCompletion K)).valuationSubring
            ((W⁄K)⁄(ℓ.w.adicCompletion K)).toAffine).IsElliptic :=
          inferInstanceAs ((integralModel 𝒪[ℓ.w.adicCompletion K]
            ((W⁄K)⁄(ℓ.w.adicCompletion K))).IsElliptic)
        haveI := isElliptic_integralModel_valExt_fs (M := F) ((W⁄K)⁄(ℓ.w.adicCompletion K))
        let hKw_red := (integralModel_map_residue_congr_fs hW.symm).trans
          (integralModel_map_residue_valExt_fs (M := ℓ.w.adicCompletion K) (W⁄(ℓ.v.adicCompletion k)))
        let hCF := integralModel_map_residue_baseChange_tower_fs (M := F)
          ((W⁄K)⁄(ℓ.w.adicCompletion K)) hKw_red
        Affine.Point.map F.val D'_F =
          Affine.Point.map (separableClosure (ℓ.w.adicCompletion K)
            (AlgebraicClosure (ℓ.w.adicCompletion K))).val
            (((W⁄K)⁄(ℓ.w.adicCompletion K)).pointCoeffEquiv.symm
              ((W⁄K).pointCoeffBaseChange (localization ℓ.w)
                ((H.level s).incl (H.partialDerivativePoint s q)))) ∧
        AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hCF
            (Affine.Point.reductionHom (valuation F) D'_F) =
          Affine.Point.mapAlong (algebraMap 𝓀[ℓ.w.adicCompletion K] 𝓀[F])
            (algebraMap 𝓀[ℓ.w.adicCompletion K] 𝓀[F]).injective
            (quadFrob C (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hKw_red
              (Affine.Point.reductionHom (valuation (ℓ.w.adicCompletion K)) P₀))))
    (hu : (W⁄K).torsionRes (localization ℓ.w) (p ^ M) (H.kappa hA hm s) ∈
      ((W⁄K)⁄(ℓ.w.adicCompletion K)).unramifiedTorsionCohomology (p ^ M)) :
    (W⁄K).torsionRes (localization ℓ.w) (p ^ M) (H.kappa hA hm (s.erase q)) = 0 := by
  let kv := ℓ.v.adicCompletion k
  let Kw := ℓ.w.adicCompletion K
  let C := (integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])
  have hW : (W⁄kv)⁄Kw = (W⁄K)⁄Kw := baseChange_square W
  have : IsIntegral 𝒪[Kw] ((W⁄kv)⁄Kw) := isIntegral_valExt_fs (W⁄kv)
  have : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW ▸ inferInstance
  have : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
    isElliptic_integralModel_eq_fs hW (isElliptic_integralModel_valExt_fs (W⁄kv))
  have : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).IsElliptic :=
    inferInstanceAs ((integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic)
  have hp_res : (p : 𝓀[Kw]) ≠ 0 := by
    let := HeightOneSpectrum.finitePadicExtension ℓ.w
    set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.w)
    have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
    have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
    exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr ℓ.isKolyvagin.not_dvd
  have hpM_res : ((p ^ M : ℕ) : 𝓀[Kw]) ≠ 0 := by push_cast; exact pow_ne_zero M hp_res
  have hpMKw : IsUnit ((p ^ M : ℕ) : Kw) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero M hp.out.ne_zero)).isUnit
  -- Step 1: `P_{s\q}` is `Kw`-rational, and `loc_ℓ κ_{s\q, M} = kummerMap (p^M) P₀`.
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ((W⁄K)⁄Kw).toAffine.Point,
      ((W⁄K)⁄Kw).basePointCoeff P₀ =
        (W⁄K).pointCoeffBaseChange (localization ℓ.w)
          ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q))) :=
    ((W⁄K)⁄Kw).mem_H0_pointCoeff_iff.1 fun g ↦ by
      rw [← (W⁄K).pointCoeffBaseChange_smul,
        (H.level (s.erase q)).smul_incl_of_mem _ (hsplit g)]
  obtain ⟨R', hR'⟩ := exists_nsmul_eq_of_isUnit hm
    ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q)))
  rw [HeegnerSystem.kappa, DescentDatum.kappa_eq_descentClass _ hm hR',
    (H.descentDatum hA (s.erase q)).torsionRes_descentClass_eq_kummerMap_of_split
      (localization ℓ.w) hR' hpMKw hsplit hP₀]
  -- Step 2: inertia lift `g` of `σ_q` gives `Q_s(φ g) = m' • D' y_s - a' • P_{s\q}`.
  obtain ⟨g, hgI, hgres⟩ := hram
  obtain ⟨m', hm'⟩ := H.p_dvd_m q
  obtain ⟨a', ha'⟩ := H.p_dvd_a q
  have hQ_eq := H.Q_eq_of_res_eq_sigma hA s hq hy' hcompat hm'.symm ha'.symm hgres
  -- Step 3: apply (S3) to obtain `D'_F` over a finite `F/Kw`, and form `Q_F`.
  obtain ⟨F, hFfin, D'_F, hDF_val, hDF_red⟩ := hfrob_cong P₀ hP₀
  let : DecidableEq (AlgebraicClosure Kw) := Classical.decEq (AlgebraicClosure Kw)
  let : DecidableEq F := Classical.decEq F
  let := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  let := finiteIntermediateFieldTopology Kw (AlgebraicClosure Kw) F
  have := finiteIntermediateField_isNonarchimedeanLocalField Kw (AlgebraicClosure Kw) F
  have := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  let : DecidableEq 𝓀[F] := Classical.decEq 𝓀[F]
  have := isElliptic_integralModel_valExt_fs (M := F) ((W⁄K)⁄Kw)
  let P₀_F : (((W⁄K)⁄Kw)⁄F).toAffine.Point :=
    Affine.Point.mapAlong (algebraMap Kw F) (algebraMap Kw F).injective P₀
  let Q_F : (((W⁄K)⁄Kw)⁄F).toAffine.Point := (m' : ℤ) • D'_F - a' • P₀_F
  have hQF_val : Affine.Point.map F.val Q_F =
      Affine.Point.map (separableClosure Kw (AlgebraicClosure Kw)).val
        (((W⁄K)⁄Kw).pointCoeffEquiv.symm
          ((W⁄K).pointCoeffBaseChange (localization ℓ.w)
            ((H.descentDatum hA s).Q (absoluteGaloisGroupMap (localization ℓ.w) g)))) := by
    dsimp only [Q_F]
    rw [map_sub, map_zsmul, map_zsmul, hDF_val, map_P0_F_eq_fs ((W⁄K)⁄Kw) F P₀,
      hQ_eq, map_sub, map_zsmul, map_zsmul, map_sub, map_zsmul, map_zsmul,
      map_sub, map_zsmul, map_zsmul, ← hP₀]
  -- Step 4: `κ_s` unramified forces `reductionHom (valuation F) Q_F = 0`.
  obtain ⟨R, hR⟩ := exists_nsmul_eq_of_isUnit hm ((H.level s).incl (H.derivativePoint s))
  have hu' : (W⁄K).torsionRes (localization ℓ.w) (p ^ M) ((H.descentDatum hA s).descentClass hR) ∈
      ((W⁄K)⁄Kw).unramifiedTorsionCohomology (p ^ M) := by
    rw [← DescentDatum.kappa_eq_descentClass _ hm hR]
    exact hu
  have hredQ : Affine.Point.reductionHom (valuation F) Q_F = 0 :=
    (H.descentDatum hA s).reductionHom_Q_eq_zero_of_mem_unramified (localization ℓ.w) hR hpM_res
      hu' hgI F Q_F hQF_val
  -- Step 5: descend along `𝓀[Kw] ↪ 𝓀[F]` to `m' • Fr(red P₀) - a' • red P₀ = 0`.
  let hKw_red := (integralModel_map_residue_congr_fs hW.symm).trans
    (integralModel_map_residue_valExt_fs (M := Kw) (W⁄kv))
  have hcombo := quadFrob_combo_of_red_zero_fs ((W⁄K)⁄Kw) C hKw_red F D'_F P₀ (m' : ℤ) a'
    hDF_red hredQ
  -- Step 6: `exists_nsmul_pow_eq_of_quadFrob_combo` forces `red P₀ ∈ p^M • C(𝓀[Kw])` and hence
  -- `kummerMap (p^M) P₀ = 0`.
  have ⟨hne1, hne2⟩ := (ℓ.toKolyvaginPlace (hM.trans hMN)).exists_torsion_quadFrob_ne
  have hm'z : ((p ^ M : ℕ) : ℤ) * (m' : ℤ) = (Nat.card 𝓀[kv] : ℤ) + 1 := by
    rw [← hm_eq]; exact_mod_cast hm'.symm
  have ha'z : ((p ^ M : ℕ) : ℤ) * a' = C.frobeniusTrace := by rw [← ha_eq, ha']
  obtain ⟨yred, hyred⟩ := exists_nsmul_pow_eq_of_quadFrob_combo C
    ℓ.isKolyvagin.inertiaDegree_eq hp2 hM hp_res hm'z ha'z hne1 hne2 hcombo
  have hred_div :
      letI : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).IsElliptic :=
        inferInstanceAs ((integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic)
      ∃ y, p ^ M • y = Affine.Point.reductionHom (valuation Kw) P₀ := by
    refine ⟨(AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point)
      hKw_red).symm yred, ?_⟩
    apply (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[Kw] ↦ V.toAffine.Point)
      hKw_red).injective
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    exact hyred
  exact kummerMap_eq_zero_of_reductionHom_mem_nsmul ((W⁄K)⁄Kw) hpM_res hpMKw hred_div

/-- **Depth-`N` finite–singular divisibility inequality**:
`singDiv p N (U N ℓ) (loc_ℓ κ_{s, N}) ≤ divExp p N (loc_ℓ κ_{s \ {q}, N})`.
Proved by transporting `p ^ r • κ_{s, N} = h1PowIncl (κ_{s, N - r})` and invoking
`locAtPow_eq_zero_of_mem_unramified` at modulus `p ^ (N - r)`. -/
theorem singDiv_locAtPow_le_divExp {N : ℕ}
    {ι : Type*} [DecidableEq ι]
    {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem (W⁄K) (p ^ N) ι Γ A)
    (hAp : ∀ s, ∀ a : A s, p • a = 0 → a = 0)
    (hAN : ∀ s, ∀ a : A s, p ^ N • a = 0 → a = 0)
    (hmN : IsUnit ((p ^ N : ℕ) : K)) (hp2 : p ≠ 2)
    (s : Finset ι) {q : ι} (hq : q ∈ s) (ℓ : KolyvaginPlacePow K W p N)
    [IsIntegral 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))]
    [(integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).IsElliptic]
    [DecidableEq (ℓ.w.adicCompletion K)]
    [Fintype 𝓀[ℓ.v.adicCompletion k]] [Fintype 𝓀[ℓ.w.adicCompletion K]]
    [DecidableEq 𝓀[ℓ.w.adicCompletion K]]
    (hm_eq : (H.m q : ℤ) = (Nat.card 𝓀[ℓ.v.adicCompletion k] : ℤ) + 1)
    (ha_eq : H.a q =
      ((integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
        (residue 𝒪[ℓ.v.adicCompletion k])).frobeniusTrace)
    {y' : A s} (hy' : (H.level s).incl y' = (H.level (s.erase q)).incl (H.y (s.erase q)))
    (hcompat : (H.level s).incl (∑ r ∈ H.R s, r • groupRingAct (Γ s) (A s)
        (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (H.σ s t) (H.m t)) y') =
      (H.level (s.erase q)).incl (H.derivativePoint (s.erase q)))
    (hsplit : ∀ g : AbsoluteGaloisGroup (ℓ.w.adicCompletion K),
      absoluteGaloisGroupMap (localization ℓ.w) g ∈ (H.level (s.erase q)).N)
    (hram : ∃ g ∈ separableClosureInertiaSubgroup (ℓ.w.adicCompletion K),
      (H.level s).res (absoluteGaloisGroupMap (localization ℓ.w) g) = H.σ s q)
    (hfrob_cong : ∀ (P₀ : ((W⁄K)⁄(ℓ.w.adicCompletion K)).toAffine.Point),
      ((W⁄K)⁄(ℓ.w.adicCompletion K)).basePointCoeff P₀ =
        (W⁄K).pointCoeffBaseChange (localization ℓ.w)
          ((H.level (s.erase q)).incl (H.derivativePoint (s.erase q))) →
      ∃ (F : IntermediateField (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)))
        (_ : FiniteDimensional (ℓ.w.adicCompletion K) F)
        (D'_F : (((W⁄K)⁄(ℓ.w.adicCompletion K))⁄F).toAffine.Point),
        letI := Classical.decEq (AlgebraicClosure (ℓ.w.adicCompletion K))
        letI := Classical.decEq F
        letI := finiteIntermediateFieldValuativeRel (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        letI := finiteIntermediateFieldTopology (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        haveI := finiteIntermediateField_isNonarchimedeanLocalField (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        haveI := finiteIntermediateField_valuativeExtension (ℓ.w.adicCompletion K)
          (AlgebraicClosure (ℓ.w.adicCompletion K)) F
        letI := Classical.decEq 𝓀[F]
        let C := (integralModel 𝒪[ℓ.v.adicCompletion k] (W⁄(ℓ.v.adicCompletion k))).map
          (residue 𝒪[ℓ.v.adicCompletion k])
        let hW := baseChange_square (k := ℓ.v.adicCompletion k) (F₀ := K)
          (F := ℓ.w.adicCompletion K) W
        haveI : IsIntegral 𝒪[ℓ.w.adicCompletion K] ((W⁄(ℓ.v.adicCompletion k))⁄
            (ℓ.w.adicCompletion K)) :=
          isIntegral_valExt_fs (W⁄(ℓ.v.adicCompletion k))
        haveI : IsIntegral 𝒪[ℓ.w.adicCompletion K] ((W⁄K)⁄(ℓ.w.adicCompletion K)) :=
          hW ▸ inferInstance
        haveI : (integralModel 𝒪[ℓ.w.adicCompletion K]
            ((W⁄K)⁄(ℓ.w.adicCompletion K))).IsElliptic :=
          isElliptic_integralModel_eq_fs hW
            (isElliptic_integralModel_valExt_fs (W⁄(ℓ.v.adicCompletion k)))
        haveI : (integralModel (valuation (ℓ.w.adicCompletion K)).valuationSubring
            ((W⁄K)⁄(ℓ.w.adicCompletion K)).toAffine).IsElliptic :=
          inferInstanceAs ((integralModel 𝒪[ℓ.w.adicCompletion K]
            ((W⁄K)⁄(ℓ.w.adicCompletion K))).IsElliptic)
        haveI := isElliptic_integralModel_valExt_fs (M := F) ((W⁄K)⁄(ℓ.w.adicCompletion K))
        let hKw_red := (integralModel_map_residue_congr_fs hW.symm).trans
          (integralModel_map_residue_valExt_fs (M := ℓ.w.adicCompletion K) (W⁄(ℓ.v.adicCompletion k)))
        let hCF := integralModel_map_residue_baseChange_tower_fs (M := F)
          ((W⁄K)⁄(ℓ.w.adicCompletion K)) hKw_red
        Affine.Point.map F.val D'_F =
          Affine.Point.map (separableClosure (ℓ.w.adicCompletion K)
            (AlgebraicClosure (ℓ.w.adicCompletion K))).val
            (((W⁄K)⁄(ℓ.w.adicCompletion K)).pointCoeffEquiv.symm
              ((W⁄K).pointCoeffBaseChange (localization ℓ.w)
                ((H.level s).incl (H.partialDerivativePoint s q)))) ∧
        AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hCF
            (Affine.Point.reductionHom (valuation F) D'_F) =
          Affine.Point.mapAlong (algebraMap 𝓀[ℓ.w.adicCompletion K] 𝓀[F])
            (algebraMap 𝓀[ℓ.w.adicCompletion K] 𝓀[F]).injective
            (quadFrob C (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hKw_red
              (Affine.Point.reductionHom (valuation (ℓ.w.adicCompletion K)) P₀)))) :
    singDiv p N (unramifiedAtPow W p N ℓ) (locAtPow W p N ℓ (H.kappa hAN hmN s)) ≤
      divExp p N (locAtPow W p N ℓ (H.kappa hAN hmN (s.erase q))) := by
  -- Equivalent to: `ordExp (loc_ℓ κ_{s\q, N}) ≤ singOrd (U N ℓ) (loc_ℓ κ_{s, N})`.
  set r := singOrd p (unramifiedAtPow W p N ℓ) (locAtPow W p N ℓ (H.kappa hAN hmN s))
  have hr_le : r ≤ N :=
    ordExp_le_zmod (p := p) (N := N)
      ((unramifiedAtPow W p N ℓ).mkQ (locAtPow W p N ℓ (H.kappa hAN hmN s)))
  have hord_le : ordExp p (locAtPow W p N ℓ (H.kappa hAN hmN (s.erase q))) ≤ r := by
    by_cases hrN : r = N
    · rw [hrN]
      exact ordExp_le_zmod (p := p) (N := N) _
    · have hM_pos : 1 ≤ N - r := by omega
      have hMN : N - r ≤ N := Nat.sub_le N r
      set M := N - r
      have hr_eq : N - M = r := by omega
      have hAM : ∀ t, ∀ a : A t, p ^ M • a = 0 → a = 0 := by
        intro t
        induction M with
        | zero => intro a ha; simpa using ha
        | succ k ih =>
          intro a ha
          rw [pow_succ, mul_nsmul] at ha
          exact ih a (hAp t _ ha)
      have hmM : IsUnit ((p ^ M : ℕ) : K) :=
        (Nat.cast_ne_zero.mpr (pow_ne_zero M hp.out.ne_zero)).isUnit
      -- `p ^ r • loc_ℓ κ_{s, N} ∈ U N ℓ` transports to `loc_ℓ κ_{s, M} ∈ U M ℓ`.
      have hmem_N : p ^ r • locAtPow W p N ℓ (H.kappa hAN hmN s) ∈ unramifiedAtPow W p N ℓ :=
        (pow_nsmul_mem_iff_singOrd_le (p := p) (N := N) _ _ r).mpr le_rfl
      have hcomp_s : h1PowIncl ((W⁄K)⁄(ℓ.w.adicCompletion K)) hMN
          (locAtPow W p M ℓ ((heegnerSystemOfDvd (Nat.pow_dvd_pow p hMN) H).kappa hAM hmM s)) =
          p ^ r • locAtPow W p N ℓ (H.kappa hAN hmN s) := by
        have h1 : locAtPow W p M ℓ
            ((heegnerSystemOfDvd (Nat.pow_dvd_pow p hMN) H).kappa hAM hmM s) =
            (W⁄K).torsionRes (localization ℓ.w) (p ^ M)
              ((heegnerSystemOfDvd (Nat.pow_dvd_pow p hMN) H).kappa hAM hmM s) := rfl
        have h2 : locAtPow W p N ℓ (H.kappa hAN hmN s) =
            (W⁄K).torsionRes (localization ℓ.w) (p ^ N) (H.kappa hAN hmN s) := rfl
        rw [h1, h2, ← torsionRes_h1PowIncl (W⁄K) (localization ℓ.w) hMN,
          h1PowIncl_kappa_eq_pow_nsmul hMN H hAN hAM hmN hmM s, hr_eq, map_nsmul]
      have hmem_M : (W⁄K).torsionRes (localization ℓ.w) (p ^ M)
            ((heegnerSystemOfDvd (Nat.pow_dvd_pow p hMN) H).kappa hAM hmM s) ∈
          ((W⁄K)⁄(ℓ.w.adicCompletion K)).unramifiedTorsionCohomology (p ^ M) :=
        (h1PowIncl_local_mem_unramified_iff hMN ℓ _).mpr (hcomp_s.symm ▸ hmem_N)
      -- Apply the `p ^ M` finite–singular lemma to get `loc_ℓ κ_{s\q, M} = 0`!
      have hzero_M : (W⁄K).torsionRes (localization ℓ.w) (p ^ M)
          ((heegnerSystemOfDvd (Nat.pow_dvd_pow p hMN) H).kappa hAM hmM (s.erase q)) = 0 :=
        locAtPow_eq_zero_of_mem_unramified hM_pos hMN (heegnerSystemOfDvd (Nat.pow_dvd_pow p hMN) H)
          hAM hmM hp2 s hq ℓ hm_eq ha_eq hy' hcompat hsplit hram hfrob_cong hmem_M
      -- Push back to level `N`: `p ^ r • loc_ℓ κ_{s\q, N} = 0`, so `ordExp ≤ r`!
      have hzero_N : p ^ r • locAtPow W p N ℓ (H.kappa hAN hmN (s.erase q)) = 0 := by
        have hcomp_sq : h1PowIncl ((W⁄K)⁄(ℓ.w.adicCompletion K)) hMN
            ((W⁄K).torsionRes (localization ℓ.w) (p ^ M)
              ((heegnerSystemOfDvd (Nat.pow_dvd_pow p hMN) H).kappa hAM hmM (s.erase q))) =
            p ^ r • locAtPow W p N ℓ (H.kappa hAN hmN (s.erase q)) := by
          have h2 : locAtPow W p N ℓ (H.kappa hAN hmN (s.erase q)) =
              (W⁄K).torsionRes (localization ℓ.w) (p ^ N) (H.kappa hAN hmN (s.erase q)) := rfl
          rw [h2, ← torsionRes_h1PowIncl (W⁄K) (localization ℓ.w) hMN,
            h1PowIncl_kappa_eq_pow_nsmul hMN H hAN hAM hmN hmM (s.erase q), hr_eq, map_nsmul]
        rw [← hcomp_sq, hzero_M, map_zero]
      exact (pow_nsmul_eq_zero_iff_ordExp_le
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) _) r).mp hzero_N
  exact Nat.sub_le_sub_left hord_le N

end FiniteSingularPow

end TauTrack.KolyvaginDeep
