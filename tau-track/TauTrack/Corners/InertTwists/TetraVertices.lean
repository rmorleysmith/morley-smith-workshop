/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TetraDirections
public import TauTrack.Corners.InertTwists.GlobalAxis

/-!
# The Tate pairing labels a tetrahedron

For p = 3 the self-pairing on each line is independent of the choice
of nonzero representative. The values ±1 identify vertices 2 and 3.
The Kummer condition distinguishes vertex 0 from the other null vertex 1.
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists

open WeierstrassCurve NumberField IsDedekindDomain TauTrack.Kolyvagin
open scoped NumberField Classical LinearAlgebra.Projectivization MatrixGroups

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {v : HeightOneSpectrum (𝓞 ℚ)}

local notation "V₃" => Fin 2 → ZMod 3
local notation "H₃" => SiteSpace W 3 v
local notation "P₃" => ℙ (ZMod 3) (SiteSpace W 3 v)

/-- The labelling refers only to intrinsic local data. -/
def TateVertices (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : HeightOneSpectrum (𝓞 ℚ))
    (e : Fin 4 ≃ ℙ (ZMod 3) (SiteSpace W 3 v)) : Prop :=
  ∀ (i : Fin 4) (x : SiteSpace W 3 v) (hx : x ≠ 0),
    Projectivization.mk (ZMod 3) x hx = e i →
      (x ∈ siteKummer W 3 v ↔ i = 0) ∧ sitePairing W 3 v x x = tetraValue i

theorem TateVertices.unique {e f : Fin 4 ≃ P₃}
    (he : TateVertices W v e) (hf : TateVertices W v f) : e = f := by
  apply Equiv.ext
  intro i
  obtain ⟨j,hj⟩ := f.surjective (e i)
  obtain ⟨ke,qe⟩ := he i _ _ (Projectivization.mk_rep (e i))
  obtain ⟨kf,qf⟩ := hf j _ _ ((Projectivization.mk_rep (e i)).trans hj.symm)
  have sep : ∀ i j, (i = 0 ↔ j = 0) → tetraValue i = tetraValue j → i = j := by decide
  exact hj.symm.trans (congrArg f (sep j i (kf.symm.trans ke) (qf.symm.trans qe)))

/-- The canonical four vertices are those of the actual projective
representation. Each tetrahedral rotation can be realized in any
displayed chart by a determinant-one matrix. -/
theorem SitePlane.tetrahedron (plane : SitePlane W 3 v) :
    ∃ e : Fin 4 ≃ P₃, TateVertices W v e ∧
      ∃ f : (V₃) ≃ₗ[ZMod 3] H₃, ∀ i,
        Projectivization.map f.toLinearMap f.injective (tetraPoint i) = e i := by
  obtain ⟨u,kum,q,-⟩ := plane.axes (by decide)
  let f := (LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3)).trans u
  let t := Projectivization.map f.toLinearMap f.injective
  have ti : Function.Injective t := Projectivization.map_injective _ _
  have : Finite (P₃) := Nat.finite_of_card_ne_zero (by rw [plane.directions]; decide)
  have bij := (ti.comp tetraPoint_bijective.1).bijective_of_nat_card_le
    (by rw [plane.directions,Nat.card_fin])
  refine ⟨Equiv.ofBijective _ bij,?_,f,fun _ => rfl⟩
  intro i x hx eq
  change Projectivization.mk (ZMod 3) x hx = t (tetraPoint i) at eq
  unfold t tetraPoint at eq
  rw [Projectivization.map_mk,Projectivization.mk_eq_mk_iff'] at eq
  obtain ⟨a,ea⟩ := eq
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (ea.symm.trans (zero_smul (ZMod 3) (f.toLinearMap (tetraVector i))))
  rw [← ea,← map_smul]
  change (u ((a • tetraVector i) 0,(a • tetraVector i) 1) ∈ siteKummer W 3 v ↔ i = 0) ∧
    sitePairing W 3 v (u ((a • tetraVector i) 0,(a • tetraVector i) 1))
      (u ((a • tetraVector i) 0,(a • tetraVector i) 1)) = _
  rw [kum,q]
  exact (by decide : ∀ i (a : ZMod 3), a ≠ 0 →
    ((a • tetraVector i) 1 = 0 ↔ i = 0) ∧
    2 * (a • tetraVector i) 0 * (a • tetraVector i) 1 = tetraValue i) i a ha

theorem SitePlane.unique_tetrahedron (plane : SitePlane W 3 v) :
    ∃! e, TateVertices W v e := by
  obtain ⟨e,he,-⟩ := plane.tetrahedron
  exact ⟨e,he,fun _ h => h.unique he⟩

/-- For trivial rational Selmer the second endpoint occurs exactly
when the single-prime duality comparison holds. -/
theorem TateVertices.realized (plane : SitePlane W 3 v)
    {e : Fin 4 ≃ P₃} (he : TateVertices W v e)
    (zero : ∀ y ∈ selmerSpace W 3, y = 0)
    (i : Fin 4) (x : H₃) (hx : x ≠ 0) (hi : Projectivization.mk (ZMod 3) x hx = e i) :
    x ∈ relaxedImage W 3 v ↔ i = 1 ∧ SiteDuality W 3 v := by
  obtain ⟨hxk,hxq⟩ := he i x hx hi
  obtain ⟨f,kum,q,mem⟩ := plane.global_axis (by decide) zero
  obtain ⟨⟨a,b⟩,rfl⟩ := f.surjective x
  rw [kum] at hxk
  rw [q] at hxq
  have nz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! z
    rw [z.1,z.2] at hx
    exact hx (map_zero f)
  have rule : ∀ i (a b : ZMod 3), (a ≠ 0 ∨ b ≠ 0) → (b = 0 ↔ i = 0) →
      2*a*b = tetraValue i → (a = 0 ↔ i = 1) := by decide
  rw [mem,rule i a b nz hxk hxq]
  exact and_congr_right fun hi => or_iff_right (fun hb =>
    (by decide : (1 : Fin 4) ≠ 0) (hi.symm.trans (hxk.mp hb)))

/-- Every tetrahedral rotation lifts to a linear map of the actual
Tate plane. Such a map need not preserve its pairing. -/
theorem TateVertices.rotate {e : Fin 4 ≃ P₃} (he : TateVertices W v e)
    (plane : SitePlane W 3 v) (π : alternatingGroup (Fin 4)) :
    ∃ L : H₃ ≃ₗ[ZMod 3] H₃, ∀ i, L • e i = e (π.val i) := by
  obtain ⟨d,hd,f,hf⟩ := plane.tetrahedron
  have eq := he.unique hd
  subst d
  obtain ⟨M,hM⟩ := tetraPoint_action π
  let L := f.symm.trans ((DistribMulAction.toLinearEquiv (ZMod 3) (V₃) M).trans f)
  refine ⟨L, fun i => ?_⟩
  rw [← hf,← hf,← hM]
  unfold tetraPoint
  rw [Projectivization.smul_mk,Projectivization.map_mk,Projectivization.map_mk,
    Projectivization.smul_mk,Projectivization.mk_eq_mk_iff']
  use 1
  rw [one_smul]
  change f (M • tetraVector i) = f (M • f.symm (f (tetraVector i)))
  rw [f.symm_apply_apply]

end TauTrack.Corners.InertTwists
