/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceSelmer

/-!
# Infinite-order Heegner traces for the four prime twist families

Each single-level theorem applies throughout its inert family, independently
of the common progression. The last theorem uses the progression in
Simultaneous and the level calculation of CommonTower.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
local instance : Fact (Nat.Prime 73) := ⟨prime_73⟩

variable {q : ℕ} [Fact q.Prime] {t n : ℤ}

open TauTrack.Corners.ShaAmplitude.Level17 in
theorem nonvanishing17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    TraceResult 17 q E17Q (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ))) := by
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact (cuspTest17 h4 hi).result h4 (by decide) (by simpa using hi) ht
    (grossCentral17 h4 hi ht)

open TauTrack.Corners.ShaAmplitude.Level73 in
theorem nonvanishing73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    TraceResult 73 q E73Q (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ))) := by
  have := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact (cuspTest73 h4 hi).result h4 (by decide) (by simpa using hi) ht
    (grossCentral73 h4 hi ht)

open TauTrack.Corners.ShaAmplitude.Level89 in
theorem nonvanishing89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    TraceResult 89 q E89Q (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ))) := by
  have := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact (cuspTest89 h4 hi).result h4 (by decide) (by simpa using hi) ht
    (grossCentral89 h4 hi ht)

open TauTrack.Corners.ShaAmplitude.Level113 in
theorem nonvanishing113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    TraceResult 113 q E113Q (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ))) := by
  have := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact (cuspTest113 h4 hi).result h4 (by decide) (by simpa using hi) ht
    (grossCentral113 h4 hi ht)

private theorem inert_of_residue {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 3) (hr : q ≡ 159 [MOD p])
    (hn : ∀ x : ZMod p, (159 : ZMod p) ≠ x * x) : ¬ IsSquare (p : ZMod q) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← legendreSym.eq_neg_one_iff', legendreSym.quadratic_reciprocity_one_mod_four hp4
    (by omega), legendreSym.eq_neg_one_iff', (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr]
  rintro ⟨x,hx⟩
  exact hn x (by simpa using hx)

/-- Nonvanishing for all four traces over one auxiliary field and one embedding. -/
theorem four_nonvanishing (hr : q ≡ 159 [MOD 49922948]) (X : ℕ) {t n : ℤ}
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
        D.ψ = ψ ∧ D.B = model17.B ∧ D.Nonvanishing) ∧
      (∃ D : ReadySource hK hd 73 q E73Q (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.ψ = ψ ∧ D.B = model73.B ∧ D.Nonvanishing) ∧
      (∃ D : ReadySource hK hd 89 q E89Q (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.ψ = ψ ∧ D.B = model89.B ∧ D.Nonvanishing) ∧
      (∃ D : ReadySource hK hd 113 q E113Q (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.ψ = ψ ∧ D.B = model113.B ∧ D.Nonvanishing) := by
  have h4 : q % 4 = 3 := Nat.ModEq.of_dvd (by decide : 4 ∣ 49922948) hr
  have h17 := inert_of_residue (p := 17) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h73 := inert_of_residue (p := 73) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h89 := inert_of_residue (p := 89) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h113 := inert_of_residue (p := 113) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have hcop : Nat.Coprime (17 * 73 * 89 * 113) q := by
    exact (((coprime_of_nonsquare h17).mul_left (coprime_of_nonsquare h73)).mul_left
      (coprime_of_nonsquare h89)).mul_left (coprime_of_nonsquare h113)
  obtain ⟨r,hx,hp,K,_,_,_,_,hK,hd,ψ,he,hu,hc⟩ :=
    exists_nonzero_tower (by decide) hcop h4 X
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  have := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact ⟨r,hx,hp,K,inferInstance,inferInstance,inferInstance,inferInstance,hK,hd,ψ,he,hu,
    hc model17 (by decide) (by decide) h17 (cuspTest17 h4 (by simpa using h17)) ht
      (local_twist17 h4 (by simpa using h17) ht),
    hc model73 (by decide) (by decide) h73 (cuspTest73 h4 (by simpa using h73)) ht
      (local_twist73 h4 (by simpa using h73) ht),
    hc model89 (by decide) (by decide) h89 (cuspTest89 h4 (by simpa using h89)) ht
      (local_twist89 h4 (by simpa using h89) ht),
    hc model113 (by decide) (by decide) h113 (cuspTest113 h4 (by simpa using h113)) ht
      (local_twist113 h4 (by simpa using h113) ht)⟩

end TauTrack.Corners.InertTwists
