/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SemistableTwist

/-!
# What is left of the arbitrary-depth Kolyvagin upper bound

The sign −1 descent of KolyvaginDeep/Main now needs a global point system
and its trace bound. Allow any finite exceptional set and a prime-to-ℓ
multiplier as in HeegnerDenom/SystemHeckeDeep. The quadratic field and
the set of places may vary with ℓ.
-/

@[expose] public section

open WeierstrassCurve TauCeti IsDedekindDomain NumberField ValuativeRel IsLocalRing
open TauTrack.Corners.BSD99 TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField

namespace TauTrack.Corners.InertTwists

open TauTrack.BSDBridge TauTrack.Corners.ShaAmplitude
open scoped Classical

structure LocalFamily (q : ℕ) (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) : Prop
    extends FamilyData W A where
  all_places : OddLocal W q

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ} {ℓ q : ℕ}

/-- The remaining hypotheses for the sign −1 theorem of KolyvaginDeep/Main.
The local vanishing, residual representation and Mordell–Weil hypotheses
are all supplied by LocalFamily. -/
inductive GlobalInput (W : WeierstrassCurve ℚ) [W.IsElliptic] (q : ℕ)
    (A : ℤ) (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hb : B.Finite)
    {hg : ∀ v, v ∉ B → HasGoodReductionAt W v}
    {y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W ℓ B hg (-1) y)
    (hdiv : ∀ Q : (W⁄K).toAffine.Point, ℓ ^ ((A / 2).natAbs.factorization ℓ + 1) • Q ≠ y)

/-- One integral coordinate of the trace suffices at every prime when
it divides the nonzero half-amplitude. -/
theorem trace_bound {G : Type*} [AddCommGroup G] (φ : G →+ ℤ) {y : G}
    {b : ℤ} (hb : b ≠ 0) (hy : φ y ∣ b) (hl : ℓ.Prime) (Q : G) :
    ℓ ^ (b.natAbs.factorization ℓ + 1) • Q ≠ y := by
  intro h
  apply Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr hb) hl
  rw [← Int.natCast_dvd]
  apply dvd_trans _ hy
  rw [← h, map_nsmul, nsmul_eq_mul]
  exact dvd_mul_right _ _

theorem GlobalInput.of_mul [Fact ℓ.Prime]
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hb : B.Finite)
    {hg : ∀ v, v ∉ B → HasGoodReductionAt W v}
    {k : ℤ} (hk : (k : ZMod ℓ) ≠ 0) {y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsMulDeep hK hd σ W ℓ B hg (-1) k y)
    (hdiv : ∀ Q : (W⁄K).toAffine.Point, ℓ ^ ((A / 2).natAbs.factorization ℓ + 1) • Q ≠ y) :
    GlobalInput W q A ℓ :=
  .mk hK hd hu σ hb pts.toRingClassHeegnerPointsDeep (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk hdiv)

theorem GlobalInput.bound (h : LocalFamily q W A) [hl : Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    (d : GlobalInput W q A ℓ) :
    selmerSize W (testOrder (predicted A) ℓ) ∣ ℓ ^ (predicted A).factorization ℓ := by
  cases d with
  | mk hK hd hu σ hb pts hdiv =>
    have ho := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ ℓ from
      fun hd' ↦ h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl.out).mp hd').symm)
    have hb' := kolyvagin_deep_over_rat_of_sign_neg_one_of_vanishing hK hd σ W h2
      (fun w N ↦ h.all_places hK hu _ (ho.pow_right N) w) (h.image ℓ h2) hb pts hdiv
    rw [selmerSize_eq h.points (show Odd (testOrder (predicted A) ℓ) from
      (hl.out.odd_of_ne_two h2).pow), testOrder, predicted_valuation]
    exact hb'.2 _

theorem LocalFamily.of_global (h : LocalFamily q W A)
    (d : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ ≠ 2 → GlobalInput W q A ℓ) :
    Finite W.sha ∧ Nat.card W.sha ∣ predicted A ∧
    (FormalConjectures.StrongBSD W.toAffine ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ (A / 2).natAbs →
        ℓ ^ (predicted A).factorization ℓ ∣ selmerSize W (testOrder (predicted A) ℓ)) := by
  have hb (ℓ : ℕ) (hl : ℓ.Prime) (h2 : ℓ ≠ 2) :
      selmerSize W (testOrder (predicted A) ℓ) ∣ ℓ ^ (predicted A).factorization ℓ := by
    let : Fact ℓ.Prime := ⟨hl⟩
    exact (d ℓ h2).bound h h2
  exact ⟨(h.upper hb).1, (h.upper hb).2, h.strong_iff_lower hb⟩

variable {q : ℕ} [hq : Fact q.Prime] {t n : ℤ}

section At17

open TauTrack.BSDLadder.Level17 TauTrack.Corners.ShaAmplitude.Level17

theorem local_twist17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    LocalFamily q (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E17Q ht
  have hne : q ≠ 17 := by omega
  exact ⟨odd_twist17 h4 hi h, oddLocal17 h4 hne h⟩

end At17

section At73

open TauTrack.Level73 TauTrack.Corners.ShaAmplitude.Level73

theorem local_twist73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    LocalFamily q (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E73Q ht
  have hne : q ≠ 73 := by omega
  exact ⟨odd_twist73 h4 hi h,
    (oddLocal_ns (k := -1) (p := 73) (by decide) (by decide) h4 hne h).1⟩

end At73

section At89

open TauTrack.Level89 TauTrack.Corners.ShaAmplitude.Level89

theorem local_twist89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    LocalFamily q (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E89Q ht
  have hne : q ≠ 89 := by omega
  exact ⟨odd_twist89 h4 hi h,
    (oddLocal_ns (k := 1) (p := 89) (by decide) (by decide) h4 hne h).1⟩

end At89

section At113

open TauTrack.Level113 TauTrack.Corners.ShaAmplitude.Level113

theorem local_twist113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    LocalFamily q (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E113Q ht
  have hne : q ≠ 113 := by omega
  exact ⟨odd_twist113 h4 hi h,
    (oddLocal_ns (k := -2) (p := 113) (by decide) (by decide) h4 hne h).1⟩

end At113

end TauTrack.Corners.InertTwists
