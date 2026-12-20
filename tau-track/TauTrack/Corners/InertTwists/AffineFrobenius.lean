/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.InertStep

/-!
# The affine Frobenius congruence after twisting

At an odd inert step the genus root at the upper level must be multiplied by
the quadratic character to form a Frobenius pair with the lower root. Applying
the twist in these two coordinates hence introduces precisely the character
on the upper point. The calculation works for every Galois translate.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists.InertStep

open IsLocalRing ValuativeRel TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerDenom
open scoped AdicCompletionExtension ValuativeRel

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {W : WeierstrassCurve ℚ} {p f g : ℕ} [Fact p.Prime] [NeZero f] [NeZero g]
  (a : InertStep K W p f g) (γ : AbelianGal K (ringClassFieldOf K g))

/-- Passing two local pairs through the ring-class reduction homomorphisms. -/
theorem red_of_pairs (hgood : HasGoodReductionAt W a.u.v)
    {P : ((W⁄K)⁄(ringClassFieldOf K g)).toAffine.Point}
    {Q : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point}
    {x y : ringClassFieldOf K g} {z w : ringClassFieldOf K f} {hx hz : _}
    (hP : P = .some x y hx) (hQ : Q = .some z w hz)
    (h1 : a.Pair γ x z) (h2 : a.Pair γ y w) :
    ringClassRedAt W a.u hgood g (γ • P) =
      ringClassFrobRedAt W a.u hgood g f a.split (abelianGalProj a.le γ • Q) := by
  let L := a.u.w.adicCompletion K
  let F := ringClassLocalField K a.u.w g
  let _ := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  have _ := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  unfold Pair at h1 h2
  obtain ⟨hx₁, hx₀, hx_eq⟩ := FrobPair.bounds h1
  obtain ⟨hy₁, hy₀, hy_eq⟩ := FrobPair.bounds h2
  rw [hP, hQ, AbelianGal.smul_def, AbelianGal.smul_def, Affine.Point.map_some, Affine.Point.map_some]
  exact ringClassRedAt_eq_ringClassFrobRedAt_of_coords W a.u hgood g f a.split rfl rfl a.r
    (natCard_residueField_rat_eq_primesEquiv a.u.v) hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

private theorem pair_root {q : ℕ} [Fact q.Prime] (h4 : q % 4 = 3) (hr2 : a.r ≠ 2)
    {α : SeparableClosure K} (hs : α^2 = -(q : SeparableClosure K)) (ha : α ∈ ringClassFieldOf K f) :
    a.Pair γ ((legendreSym q (a.r : ℤ) : ringClassFieldOf K g) * (⟨α, a.le ha⟩ : ringClassFieldOf K g))
      (⟨α, ha⟩ : ringClassFieldOf K f) := by
  let L := a.u.w.adicCompletion K
  let F := ringClassLocalField K a.u.w g
  let _ := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  have _ := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  have : Fact a.r.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv a.u.v).2⟩
  have : CharP 𝓀[F] a.r := (RingHom.charP_iff_charP (algebraMap 𝓀[L] 𝓀[F]) a.r).mp a.char
  apply FrobPair.root h4 hr2
  · let β : ringClassFieldOf K f := ⟨α, ha⟩
    change ringClassToLocal K a.u.w g (γ.val (IntermediateField.inclusion a.le β)) =
      algebraMap L F (ringClassSplitToLocal K a.u.w f a.split ((abelianGalProj a.le γ).val β))
    rw [← ringClassToLocal_inclusion K a.u.w f g a.le a.split]
    exact congrArg (ringClassToLocal K a.u.w g)
      (AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion a.le) γ.val β).symm
  · apply (ringClassFieldOf K f).val.injective
    rw [map_pow, map_neg, map_natCast]
    exact hs

private theorem pair_change (hr2 : a.r ≠ 2) (V : WeierstrassCurve ℤ) (t : ℤ)
    {b x y : ringClassFieldOf K g} {c z w : ringClassFieldOf K f}
    (hb : a.Pair γ b c) (h1 : a.Pair γ x z) (h2 : a.Pair γ y w) :
    a.Pair γ (b^2*x) (c^2*z) ∧
    a.Pair γ (b^3*y - b^2*((t-b)/2)*(V.a₁*x+V.a₃)) (c^3*w - c^2*((t-c)/2)*(V.a₁*z+V.a₃)) := by
  let L := a.u.w.adicCompletion K
  let F := ringClassLocalField K a.u.w g
  let _ := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  have _ := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  have : Fact a.r.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv a.u.v).2⟩
  have : CharP 𝓀[L] a.r := a.char
  have : CharP 𝓀[F] a.r := (RingHom.charP_iff_charP (algebraMap 𝓀[L] 𝓀[F]) a.r).mp a.char
  unfold Pair at hb h1 h2 ⊢
  have hi := FrobPair.int (a.i γ) (a.j γ) a.r
  have hb2 := FrobPair.mul hb hb
  have hb3 := hb2.mul hb
  rw [pow_two, pow_two, show b^3 = b*b*b by ring, show c^3 = c*c*c by ring]
  exact ⟨hb2.mul h1, (hb3.mul h2).sub ((hb2.mul (((hi t).sub hb).half hr2)).mul
    (((hi V.a₁).mul h1).add (hi V.a₃)))⟩

/-- The affine Frobenius relation for the descended twists of two points whose
original coordinates form Frobenius pairs. The character occurs once, even
when the Galois translate changes the chosen genus root. -/
theorem twist_affine {V : WeierstrassCurve ℤ} {t n : ℤ}
    (a : InertStep K ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) p f g)
    (γ : AbelianGal K (ringClassFieldOf K g))
    (hgood : HasGoodReductionAt ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) a.u.v)
    {q : ℕ} [hq : Fact q.Prime] (h4 : q % 4 = 3) (hr2 : a.r ≠ 2) (hrq : a.r ≠ q)
    {α : SeparableClosure K} (hu : α ≠ 0)
    (hsq : α^2 = algebraMap ℚ (SeparableClosure K) ((t : ℚ)^2 - 4*(n : ℚ)))
    (hs : α^2 = -(q : SeparableClosure K)) (ha : α ∈ ringClassFieldOf K f)
    (x y : ringClassFieldOf K g) (z w : ringClassFieldOf K f)
    (hx : (((V⁄ℚ)⁄K)⁄(ringClassFieldOf K g)).toAffine.Nonsingular x y)
    (hz : (((V⁄ℚ)⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular z w)
    (h1 : a.Pair γ x z) (h2 : a.Pair γ y w) :
    ringClassRedAt _ a.u hgood g
        (γ • (TwistMap.ofRoot (V⁄ℚ) hu hsq).atLevel (a.le ha) (.some x y hx)) =
      legendreSym q (a.r : ℤ) • ringClassFrobRedAt _ a.u hgood g f a.split
        (abelianGalProj a.le γ • (TwistMap.ofRoot (V⁄ℚ) hu hsq).atLevel ha (.some z w hz)) := by
  have hb := a.pair_root γ h4 hr2 hs ha
  obtain ⟨_, hQ⟩ := TwistMap.atLevel_ofRoot_some V hu hsq ha z w hz
  have hn : ((a.r : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq hq.out (Rat.HeightOneSpectrum.primesEquiv a.u.v).2]
    exact Ne.symm hrq
  rcases legendreSym.eq_one_or_neg_one q hn with he | he
  · rw [he, one_zsmul]
    rw [he, Int.cast_one, one_mul] at hb
    obtain ⟨_, hP⟩ := TwistMap.atLevel_ofRoot_some V hu hsq (a.le ha) x y hx
    obtain ⟨hX, hY⟩ := a.pair_change γ hr2 V t hb h1 h2
    exact a.red_of_pairs γ hgood hP hQ hX hY
  · rw [he, neg_one_zsmul, ← neg_eq_iff_eq_neg, ← map_neg, ← smul_neg]
    rw [he, Int.cast_neg, Int.cast_one, neg_one_mul] at hb
    obtain ⟨_, hP⟩ := TwistMap.neg_atLevel_ofRoot_some V hu hsq (a.le ha) x y hx
    obtain ⟨hX, hY⟩ := a.pair_change γ hr2 V t hb h1 h2
    exact a.red_of_pairs γ hgood hP hQ hX hY

end TauTrack.Corners.InertTwists.InertStep
