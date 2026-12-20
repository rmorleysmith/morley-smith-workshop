/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.OddImage
public import TauTrack.Corners.InertTwists.PrimaryTest
public import TauTrack.Kolyvagin.SelmerSystem
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField

/-!
# Exact odd descent at rank zero

When E(ℚ) has two points, multiplication by every odd positive integer is
the identity on E(ℚ). Thus the Selmer map is an isomorphism in every odd
degree. Apply the finite test in PrimaryTest to Ш without assuming its finiteness.
The fixed-vector proof follows KolyvaginDeep/Main.torsion_over_rat_eq_zero.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauTrack.Kolyvagin
namespace TauTrack.Corners.InertTwists

theorem no_rational_torsion (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h2 : RhoBarSurjective W p)
    (Q : W.toAffine.Point) (hQ : p • Q = 0) : Q = 0 := by
  let P : W.TorsionCoeff p := ⟨W.basePointCoeff Q,
    AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← map_nsmul, hQ, map_zero])⟩
  obtain ⟨σ, hσ⟩ := h2 (AddEquiv.neg (W.TorsionCoeff p))
  have h1 : σ • P = P := Subtype.ext (WeierstrassCurve.smul_basePointCoeff W σ Q)
  have h2' : σ • P = -P := hσ P
  have h2P : 2 • P = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp (h1.symm.trans h2')
  have hpP : p • P = 0 := Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp P.2)
  have hP : P = 0 := by
    have hcop : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm
    have hord := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2P)
      (addOrderOf_dvd_of_nsmul_eq_zero hpP)
    rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hord
    exact hord
  exact W.basePointCoeff_injective ((congrArg Subtype.val hP).trans (map_zero _).symm)

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]

theorem FullOddImage.no_odd (hi : FullOddImage W) :
    ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ ≠ 2 → ∀ P : W.toAffine.Point, ℓ • P = 0 → P = 0 :=
  fun ℓ _ hℓ ↦ no_rational_torsion W hℓ (hi ℓ hℓ)

theorem selmerSha_bijective (hc : Nat.card W.toAffine.Point = 2) {m : ℕ} (hm : Odd m) :
    Function.Bijective (W.selmerShaMap (placeEmb (K := ℚ)) m) := by
  have hu : IsUnit (m : ℚ) := (Nat.cast_ne_zero.mpr (by obtain ⟨k,hk⟩ := hm; omega)).isUnit
  refine ⟨?_, W.selmerShaMap_surjective _ hu⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro c h
  obtain ⟨x, rfl⟩ := (W.exact_kummerSelmerMap_selmerShaMap (placeEmb (K := ℚ)) hu c).mp h
  have hx : x = 0 := by
    induction x using QuotientAddGroup.induction_on with
    | _ P =>
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨P, ?_⟩
      change m • P = P
      obtain ⟨k, rfl⟩ := hm
      have h2 : (2 : ℕ) • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (hc ▸ addOrderOf_dvd_natCard P)
      rw [add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  rw [hx, map_zero]

@[no_expose] noncomputable def oddSelmerEquiv (hc : Nat.card W.toAffine.Point = 2) {m : ℕ} (hm : Odd m) :
    W.selmerGroup (placeEmb (K := ℚ)) m ≃+ AddSubgroup.torsionBy W.sha m :=
  AddEquiv.ofBijective _ (selmerSha_bijective hc hm)

noncomputable def selmerSize (E : WeierstrassCurve ℚ) (m : ℕ) :=
  Nat.card (E.selmerGroup (placeEmb (K := ℚ)) m)

theorem selmerSize_eq (hc : Nat.card W.toAffine.Point = 2) {m : ℕ} (hm : Odd m) :
    selmerSize W m = Nat.card (AddSubgroup.torsionBy W.sha m) :=
  Nat.card_congr (oddSelmerEquiv hc hm).toEquiv

variable {N : ℕ}

omit [W.IsElliptic] in
theorem layer_two (h₂ : AddSubgroup.torsionBy W.sha 2 = ⊥) (ho : Odd N) :
    Nat.card (AddSubgroup.torsionBy W.sha (testOrder N 2)) = 2 ^ N.factorization 2 := by
  have hn : ¬ 2 ∣ N := by simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using ho
  rw [testOrder, Nat.factorization_eq_zero_of_not_dvd hn, pow_zero]
  rw [pow_one, Nat.cast_ofNat, h₂, AddSubgroup.card_bot]

/-- Divisibility at one depth per odd prime suffices for an upper bound and finiteness. -/
theorem sha_bound (hc : Nat.card W.toAffine.Point = 2)
    (h₂ : AddSubgroup.torsionBy W.sha 2 = ⊥) (ho : Odd N)
    (hb : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → selmerSize W (testOrder N ℓ) ∣ ℓ ^ N.factorization ℓ) :
    Finite W.sha ∧ Nat.card W.sha ∣ N := by
  have hn : N ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  let : NeZero N := ⟨hn⟩
  apply finite_and_card_dvd_of_layers (sha_torsion W) hn (W.finite_torsionBy_sha N)
  intro p hp
  by_cases h : p = 2
  · subst p; exact (layer_two h₂ ho).dvd
  · rw [← selmerSize_eq hc (show Odd (testOrder N p) from (hp.odd_of_ne_two h).pow)]
    exact hb p hp h

theorem sha_card_iff_selmer (hc : Nat.card W.toAffine.Point = 2)
    (h₂ : AddSubgroup.torsionBy W.sha 2 = ⊥) (ho : Odd N) :
    Nat.card W.sha = N ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → selmerSize W (testOrder N ℓ) = ℓ ^ N.factorization ℓ := by
  have hn : N ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  let : NeZero N := ⟨hn⟩
  rw [card_eq_iff_layers (sha_torsion W) hn (W.finite_torsionBy_sha N)]
  constructor
  · intro hall ℓ hp h
    rw [selmerSize_eq hc (show Odd (testOrder N ℓ) from (hp.odd_of_ne_two h).pow)]
    exact hall ℓ hp
  · intro hall ℓ hp
    by_cases h : ℓ = 2
    · subst ℓ; exact layer_two h₂ ho
    rw [← selmerSize_eq hc (show Odd (testOrder N ℓ) from (hp.odd_of_ne_two h).pow)]
    exact hall ℓ hp h

end TauTrack.Corners.InertTwists
