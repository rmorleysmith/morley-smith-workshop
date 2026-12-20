/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistLocal

/-!
# Multiplicative reduction in the unramified tower

At Iₙ the local index is n or gcd(2,n) according as the tangents
split or do not split (Tate's algorithm, Silverman, Advanced Topics IV.9).
In either case n kills the component quotient. The same proof works after
any unramified extension. Combine with the Frobenius coboundary argument
in Corners/BSD99/UnramifiedNode99 and the setup of LocalThree99.
-/

@[expose] public section

open WeierstrassCurve TauCeti IsDedekindDomain NumberField ValuativeRel IsLocalRing
open TauTrack.Corners.BSD99 TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField

namespace TauTrack.Corners.InertTwists

open IsDiscreteValuationRing

/-- The exact alternatives at a node over any nonarchimedean local field.
In particular splitting over an extension can change the index, but the
discriminant valuation is always an annihilator. -/
theorem node_index {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [DecidableEq M] (V : WeierstrassCurve 𝒪[M])
    (hc : IsUnit V.c₄) {n : ℕ} (hn : n ≠ 0) (hd : addVal 𝒪[M] V.Δ = n) :
    ((V⁄M).toAffine.nonsingularReduction (valuation M)).index = n ∨
    ((V⁄M).toAffine.nonsingularReduction (valuation M)).index = Nat.gcd 2 n := by
  have : Finite (ResidueField (valuation M).valuationSubring) := inferInstanceAs (Finite 𝓀[M])
  have : HenselianLocalRing (valuation M).valuationSubring := inferInstanceAs (HenselianLocalRing 𝒪[M])
  have : IsMinimal 𝒪[M] (V⁄M) := isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ _ V (.inr hc)
  have hΔ : V.Δ ≠ 0 := fun h ↦ by simp [h] at hd
  obtain ⟨π,hπ⟩ := exists_irreducible 𝒪[M]
  obtain ⟨C,s,hC⟩ := exists_isTateTerminal (K := M) hπ V hΔ
  have hs : ∃ k, s = .I k := by
    by_contra! hh
    have hu : IsUnit (C • V).c₄ := by
      rw [variableChange_c₄]
      exact ((C.u⁻¹).isUnit.pow 4).mul hc
    exact hπ.not_isUnit (isUnit_of_dvd_unit (hC.dvd_c₄ hh) hu)
  obtain ⟨k, rfl⟩ := hs
  have hk := hC.addVal_Δ_eq hπ
  rw [variableChange_Δ, addVal_mul, addVal_eq_zero_iff.mpr ((C.u⁻¹).isUnit.pow 12),
    zero_add, hd, Nat.cast_inj] at hk
  subst k
  have he : integralModel (valuation M).valuationSubring (C.baseChange M • V.baseChange M) = C • V := by
    erw [integralModel_baseChange_smul, integralModel_baseChange_self]
  have hidx := Affine.index_nonsingularReduction_eq_tateLocalIndex (valuation M)
    (W := C.baseChange M • V.baseChange M) (ϖ := π) hπ.maximalIdeal_eq (s := .I n) (by
      rw [he]; exact hC)
  erw [he, Affine.index_nonsingularReduction_baseChange_smul] at hidx
  rw [hidx]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  by_cases ht : (C • V).HasTateTangentRoot π
  · exact Or.inl (tateLocalIndex_I_add_one_of_hasTateTangentRoot ht j)
  · exact Or.inr (tateLocalIndex_I_add_one_of_not_hasTateTangentRoot ht j)

/-- Base change scales the local valuation by the ramification index.
Here it suffices to know the valuation of the image of one uniformizer. -/
theorem scale_valuation {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (f : R →+* S)
    {π x : R} (hp : Irreducible π) {n e : ℕ}
    (hx : addVal R x = n) (he : addVal S (f π) = e) : addVal S (f x) = ↑(n * e) := by
  have ha := (addVal_eq_iff_associated x (π^n)).mp (hx.trans (hp.addVal_pow n).symm)
  rw [(addVal_eq_iff_associated _ _).mpr (ha.map f), map_pow, addVal_pow, he,
    nsmul_eq_mul, Nat.cast_mul]

/-- Every point maps to the nonsingular subgroup after multiplication by
the scaled discriminant valuation, independently of the residue degree. -/
theorem node_nsmul {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [DecidableEq M] (V : WeierstrassCurve ℤ)
    (E : WeierstrassCurve M) [IsIntegral (valuation M).valuationSubring E]
    (hE : E = V.baseChange M) (hc : IsUnit (V.c₄ : 𝒪[M])) {n : ℕ} (hn : n ≠ 0)
    (hd : addVal 𝒪[M] (V.Δ : 𝒪[M]) = n) (P : E.toAffine.Point) :
    n • P ∈ E.toAffine.nonsingularReduction (valuation M) := by
  let Vo := V.map (Int.castRingHom 𝒪[M])
  have hbase : Vo.baseChange M = V.baseChange M := by
    simp only [Vo, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg V.map (RingHom.ext_int _ _)
  have hi := node_index Vo (by rwa [map_c₄, eq_intCast]) hn (by rwa [map_Δ, eq_intCast])
  have hidx : ((Vo⁄M).toAffine.nonsingularReduction (valuation M)).index ∣ n :=
    hi.elim (fun h ↦ h.dvd) (fun h ↦ h.symm ▸ Nat.gcd_dvd_right 2 n)
  replace hE := hE.trans hbase.symm
  subst E
  obtain ⟨k,hk⟩ := hidx
  rw [hk, mul_comm, mul_smul]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_index_mem _ P) k

end TauTrack.Corners.InertTwists
