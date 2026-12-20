/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.CompleteTower
public import TauTrack.Corners.InertTwists.Simultaneous

/-!
# A common auxiliary field at all levels dividing M

Fix the twist first. A single imaginary quadratic field and complex embedding
work for every eligible prime model with level dividing M, and for every
integral presentation. Specialize to the common progression of Simultaneous.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {q M : ℕ} [Fact q.Prime]

def CommonTower (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (ψ : SeparableClosure K →+* ℂ) (M q : ℕ) [Fact q.Prime] : Prop :=
  ∀ {N : ℕ} [Fact N.Prime] [NeZero N] {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic]
    (A : PrimeModel N V), N ∣ M → N ≠ 2 → ¬ IsSquare (N : ZMod q) →
    A.B.twoChart → A.B.frickeNeg → ∀ {t n : ℤ}, t^2 - 4*n = -(q : ℤ) →
    ∀ [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic],
    ∃ D : ReadySource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)),
      D.ψ = ψ ∧ D.B = A.B ∧ D.Complete

theorem exists_common_tower (hM : M ≠ 0) (h4 : q % 4 = 3) (X : ℕ) :
    ∃ r > X, r.Prime ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : IsTotallyComplex K) (hK : Module.finrank ℚ K = 2)
      (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
      (ψ : SeparableClosure K →+* ℂ),
      NumberField.discr K = -(r : ℤ) ∧ ¬ (q : ℤ) ∣ NumberField.discr K ∧
        CommonTower hK hd ψ M q := by
  obtain ⟨r,hr,hp,-,-,K,_,_,_,_,hK,he,hd,hd',hs⟩ :=
    exists_splitAuxiliary (mul_ne_zero hM (Fact.out : q.Prime).ne_zero) X
  have : Algebra.IsAlgebraic ℚ (SeparableClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ψ := (IsAlgClosed.lift : SeparableClosure K →ₐ[ℚ] ℂ).toRingHom
  refine ⟨r,hr,hp,K,inferInstance,inferInstance,inferInstance,inferInstance,hK,⟨hd,hd'⟩,
    ψ,he,(hs q (dvd_mul_left _ _)).1,?_⟩
  intro N hN _ V _ A hNM h2 hi hT hF t n ht _
  obtain ⟨-,H,-,-,hne⟩ := hs N (dvd_mul_of_dvd_left hNM q)
  have hN1 := hN.out.not_dvd_one
  have hNq : ¬ N ∣ q := fun h => hi (by
    rw [(Nat.prime_dvd_prime_iff_eq hN.out Fact.out).mp h, ZMod.natCast_self]
    exact IsSquare.zero)
  exact ⟨A.twist hK ⟨hd,hd'⟩ h4 ht ψ H hN1 (hne 1 hN1) hNq,rfl,rfl,
    A.complete hK ⟨hd,hd'⟩ h4 ht ψ H hN1 (hne 1 hN1) hNq hT hF h2 hi⟩

private theorem inert_of_residue {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 3) (hr : q ≡ 159 [MOD p])
    (hn : ∀ x : ZMod p, (159 : ZMod p) ≠ x * x) : ¬ IsSquare (p : ZMod q) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← legendreSym.eq_neg_one_iff', legendreSym.quadratic_reciprocity_one_mod_four hp4
    (by omega), legendreSym.eq_neg_one_iff', (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr]
  rintro ⟨x,hx⟩
  exact hn x (by simpa using hx)

local instance : Fact (Nat.Prime 73) := ⟨prime_73⟩

/-- The four twists have complete systems over the very same field. -/
theorem four_complete (hr : q ≡ 159 [MOD 49922948]) (X : ℕ) {t n : ℤ}
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    ∃ r > X, r.Prime ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : IsTotallyComplex K) (hK : Module.finrank ℚ K = 2)
      (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
      (ψ : SeparableClosure K →+* ℂ),
      NumberField.discr K = -(r : ℤ) ∧ ¬ (q : ℤ) ∣ NumberField.discr K ∧
      (∃ D : ReadySource hK hd 17 q E17Q (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.ψ = ψ ∧ D.B = model17.B ∧ D.Complete) ∧
      (∃ D : ReadySource hK hd 73 q E73Q (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.ψ = ψ ∧ D.B = model73.B ∧ D.Complete) ∧
      (∃ D : ReadySource hK hd 89 q E89Q (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.ψ = ψ ∧ D.B = model89.B ∧ D.Complete) ∧
      (∃ D : ReadySource hK hd 113 q E113Q (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.ψ = ψ ∧ D.B = model113.B ∧ D.Complete) := by
  have h4 : q % 4 = 3 := Nat.ModEq.of_dvd (by decide : 4 ∣ 49922948) hr
  obtain ⟨r,hx,hp,K,_,_,_,_,hK,hd,ψ,he,hu,hc⟩ :=
    exists_common_tower (M := (17 * 73 * 89 * 113)) (by decide) h4 X
  have h17 := inert_of_residue (p := 17) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h73 := inert_of_residue (p := 73) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h89 := inert_of_residue (p := 89) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h113 := inert_of_residue (p := 113) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact ⟨r,hx,hp,K,inferInstance,inferInstance,inferInstance,inferInstance,hK,hd,ψ,he,hu,
    hc model17 (by decide) (by decide) h17 twoChart17 frickeNeg17 ht,
    hc model73 (by decide) (by decide) h73 twoChart73 frickeNeg73 ht,
    hc model89 (by decide) (by decide) h89 twoChart89 frickeNeg89 ht,
    hc model113 (by decide) (by decide) h113 twoChart113 frickeNeg113 ht⟩

end TauTrack.Corners.InertTwists
