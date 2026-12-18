/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.TetraVertices

/-!
# The double transposition lifts to a quarter turn

The matrix S exchanges the two null directions and negates the
self-pairing in characteristic three. Its lift squares to −I.
With zero ordinary Selmer the one-prime comparison asks whether
this quarter turn carries the Kummer line onto the global image.
-/

noncomputable section

namespace TauTrack.Corners.InertTwists

open WeierstrassCurve NumberField IsDedekindDomain TauTrack.Kolyvagin Equiv
open scoped NumberField Classical LinearAlgebra.Projectivization

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {v : HeightOneSpectrum (𝓞 ℚ)}

local notation "V₃" => Fin 2 → ZMod 3
local notation "H₃" => SiteSpace W 3 v
local notation "P₃" => ℙ (ZMod 3) (SiteSpace W 3 v)
local notation "σ₄" => (swap 0 1 * swap 2 3 : Perm (Fin 4))

private theorem tetra_turn_value {e : Fin 4 ≃ P₃} (he : TateVertices W v e)
    (J : H₃ ≃ₗ[ZMod 3] H₃) (turn : ∀ i, J • e i = e (σ₄ i)) (x : H₃) :
    sitePairing W 3 v (J x) (J x) = -sitePairing W 3 v x x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨i,hi⟩ := e.surjective (Projectivization.mk (ZMod 3) x hx)
  have step := turn i
  rw [hi,Projectivization.smul_mk] at step
  exact (he _ (J x) _ step).2.trans ((tetraValue_S i).trans (congrArg Neg.neg (he _ _ hx hi.symm).2.symm))

/-- An explicit lift of the only nonidentity tetrahedral rotation
preserving the null pair. On vectors it takes four steps to return. -/
theorem TateVertices.quarter {e : Fin 4 ≃ P₃} (he : TateVertices W v e) (plane : SitePlane W 3 v) :
    ∃ J : H₃ ≃ₗ[ZMod 3] H₃,
      (∀ i, J • e i = e (σ₄ i)) ∧ (∀ x, J (J x) = -x) ∧
      (∀ x, sitePairing W 3 v (J x) (J x) = -sitePairing W 3 v x x) := by
  obtain ⟨d,hd,f,hf⟩ := plane.tetrahedron
  have eq := he.unique hd
  subst d
  let J := f.symm.trans ((DistribMulAction.toLinearEquiv (ZMod 3) (V₃) tetraS).trans f)
  have turn (i) : J • e i = e (σ₄ i) := by
    rw [← hf,← hf,← tetraPoint_S]
    unfold tetraPoint
    rw [Projectivization.smul_mk,Projectivization.map_mk,Projectivization.map_mk,
      Projectivization.smul_mk,Projectivization.mk_eq_mk_iff']
    use 1
    rw [one_smul]
    change f (tetraS • tetraVector i) = f (tetraS • f.symm (f (tetraVector i)))
    rw [f.symm_apply_apply]
  refine ⟨J,turn,?_,tetra_turn_value he J turn⟩
  intro x
  obtain ⟨t,rfl⟩ := f.surjective x
  have action (z : V₃) : J (f z) = f (tetraS • z) := by
    change f (tetraS • f.symm (f z)) = _
    rw [f.symm_apply_apply]
  have sq : ∀ z : V₃, tetraS • (tetraS • z) = -z := by decide
  rw [action,action,sq,map_neg]

/-- A projective test with any lift of the designated rotation.
The equivalence tests the whole image, including its zero element. -/
theorem TateVertices.quarter_comparison {e : Fin 4 ≃ P₃} (he : TateVertices W v e)
    (plane : SitePlane W 3 v) (zero : ∀ y ∈ selmerSpace W 3, y = 0)
    (J : H₃ ≃ₗ[ZMod 3] H₃) (turn : ∀ i, J • e i = e (σ₄ i)) :
    SiteDuality W 3 v ↔ ∀ x, x ∈ siteKummer W 3 v ↔ J x ∈ relaxedImage W 3 v := by
  have member (x : H₃) (hx : x ≠ 0) :
      J x ∈ relaxedImage W 3 v ↔ x ∈ siteKummer W 3 v ∧ SiteDuality W 3 v := by
    obtain ⟨i,hi⟩ := e.surjective (Projectivization.mk (ZMod 3) x hx)
    have step := turn i
    rw [hi,Projectivization.smul_mk] at step
    have pair : ∀ i, σ₄ i = 1 ↔ i = 0 := by decide
    rw [(he _ _ hx hi.symm).1,← pair i]
    exact he.realized plane zero _ (J x) _ step
  constructor
  · intro dual x
    by_cases hx : x = 0
    · simp [hx]
    rw [member x hx,and_iff_left dual]
  intro test
  let u := (e 0).rep
  have ne : u ≠ 0 := (e 0).rep_ne_zero
  have mem : u ∈ siteKummer W 3 v :=
    (he 0 u ne (Projectivization.mk_rep _)).1.mpr rfl
  exact ((member u ne).mp ((test u).mp mem)).2

end TauTrack.Corners.InertTwists
