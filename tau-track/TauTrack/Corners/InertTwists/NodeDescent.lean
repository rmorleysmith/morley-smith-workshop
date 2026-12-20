/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NodeIndex
public import TauTrack.LocalTamagawa.PrimePower

/-!
# Vanishing at a node, including nonsplit and ramified base change

Use LocalTamagawa/PrimePower for quadratic ramification and the norm argument
from Corners/BSD99/LocalThree99 for an unramified ring class extension.
Only the local valuation of the discriminant and the unit c₄ are needed.
-/

@[expose] public section

open WeierstrassCurve TauCeti IsDedekindDomain NumberField ValuativeRel IsLocalRing
open TauTrack.Corners.BSD99 TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField

namespace TauTrack.Corners.InertTwists

open IsDiscreteValuationRing TauTrack.LocalTamagawa

variable {K : Type} [Field K] [NumberField K] {n m p : ℕ}

/-- A nodal equation over the completion. No condition on the residue
characteristic relative to m, and no choice of tangent or singular point. -/
theorem node_vanish_local (hK : Module.finrank ℚ K = 2) (V : WeierstrassCurve ℤ)
    (w : HeightOneSpectrum (𝓞 K)) (hc : IsUnit (V.c₄ : 𝒪[w.adicCompletion K]))
    (hn : n ≠ 0) (hv : addVal 𝒪[w.adicCompletion K] (V.Δ : 𝒪[w.adicCompletion K]) = n)
    (hm : Nat.Coprime n m) : DescentClassesVanishAt (V⁄ℚ) m w := by
  intro f _ hf P D
  let L := w.adicCompletion K
  let O := 𝒪[L]
  let Vo := V.map (Int.castRingHom O)
  have hΔ : V.Δ ≠ 0 := by intro h; simp [h] at hv
  have : (V⁄ℚ).IsElliptic := LargeImage.isElliptic_Q V hΔ
  have hbase : Vo.baseChange L = ((V⁄ℚ)⁄K)⁄L := baseChange_map_integer_eq V w
  have hmin : IsMinimal O (((V⁄ℚ)⁄K)⁄L) := by
    rw [← hbase]
    exact isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ O Vo
      (.inr (by rwa [map_c₄, eq_intCast]))
  have hz : (V.Δ : O) ∈ IsLocalRing.maximalIdeal O := by
    by_contra he
    have h0 := addVal_eq_zero_iff.mpr (notMem_maximalIdeal.mp he)
    rw [hv] at h0
    exact hn (by exact_mod_cast h0)
  obtain ⟨x,y,hxy⟩ := Affine.exists_isSingular_of_Δ_eq_zero
    ((integralModel O (((V⁄ℚ)⁄K)⁄L)).map (residue O)).toAffine (by
      rw [integralModel_eq_of_baseChange_eq hbase, map_Δ, map_Δ, eq_intCast]
      rwa [residue_eq_zero_iff])
  have h2 : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap K L) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  classical
  refine TauTrack.Corners.BSD99.DescentDatum.pointRes_classQ_eq_zero_of_unramified_of_nsmul_mem
    (localization w) D h2 hxy (fun d _ ↦ ?_)
    fun g hg ↦ inertia_le_fixingSubgroup_ringClassFieldOf hK f hf (localization w) hg
  intro _ _ _ _ _
  let M := unramifiedExtension L (SeparableClosure L) d
  obtain ⟨π,hπ⟩ := exists_irreducible O
  have hirr := TauCeti.IsUnramified.irreducible_algebraMap (K := L) (L := M) hπ
  have he := scale_valuation (algebraMap O 𝒪[M]) hπ hv
    (e := 1) (by rw [Nat.cast_one]; exact addVal_uniformizer hirr)
  rw [map_intCast, mul_one] at he
  have hc' := hc.map (algebraMap O 𝒪[M])
  rw [map_intCast] at hc'
  refine ⟨n, hm, fun Q ↦ node_nsmul V _ ?_ hc' hn he Q⟩
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg V.map (RingHom.ext_int _ _)

/-- At vₚ(Δ) = n > 0, the quadratic base change has valuation n or 2n.
For odd m prime to n this covers even the ramified case. -/
theorem node_vanish (hK : Module.finrank ℚ K = 2) (V : WeierstrassCurve ℤ)
    (hp : p.Prime) {u : ℤ} (hΔ : V.Δ = (p : ℤ)^n * u) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ¬ (p : ℤ) ∣ V.c₄) (hn : n ≠ 0) (hm : Nat.Coprime n m) (ho : Nat.Coprime 2 m)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : (Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) : ℕ) = p) :
    DescentClassesVanishAt (V⁄ℚ) m w := by
  let r := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ))
  let _ := w.finitePadicExtension
  let L := w.adicCompletion K
  have : Fact (r : ℕ).Prime := ⟨r.2⟩
  have : CharP 𝓀[L] p := by rw [← hw]; exact charP_residueField L (r : ℕ)
  have unitCast (x : ℤ) (h : ¬ (p : ℤ) ∣ x) : IsUnit (x : 𝒪[L]) := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_intCast]
    exact mt (CharP.intCast_eq_zero_iff 𝓀[L] p x).mp h
  obtain ⟨e,he,hev⟩ := addVal_natCast_eq_one_or_two hK hp w (CharP.cast_eq_zero 𝓀[L] p)
  refine node_vanish_local hK V w (unitCast _ hc) (n := n*e)
    (mul_ne_zero hn (by omega)) ?_ (hm.mul_left (by rcases he with rfl | rfl; exact Nat.coprime_one_left _; exact ho))
  rw [hΔ, Int.cast_mul, Int.cast_pow, Int.cast_natCast, addVal_mul, addVal_pow, hev,
    addVal_eq_zero_iff.mpr (unitCast _ hu), add_zero, nsmul_eq_mul, Nat.cast_mul]

end TauTrack.Corners.InertTwists
