/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteBridge

/-!
# A pair of raised primes when the half-amplitude is a prime

Compatibility with the older Layer interface uses the full decomposition.
The pair test itself only needs even jumps at the empty support.
-/

open NumberField WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open TauTrack.BSDBridge
open scoped NumberField Classical
noncomputable section
namespace TauTrack.Corners.InertTwists.Definite.Model

open Bipartite

variable {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
    {N q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime] {P A : ℤ}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (M : Definite.Model K q N E W A P) {ε : ℕ → ℤ}
    (R : Realization K E N q p (precision A p) ε P)

def asLayer (h2 : p ≠ 2)
    (e : modified R.L ∅ ≃+ Paired p (columns R.L ∅)) : Layer W A p := by
  let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsAlgClosed.lift
  let g := Classical.choose (exists_moving σ hq.out.pos M.a M.square)
  have hg := Classical.choose_spec (exists_moving σ hq.out.pos M.a M.square)
  have ha : M.a^2 = algebraMap ℚ K (M.t^2 - 4*M.n) := by
    rw [M.discr,map_neg,map_natCast,M.square]
  refine Layer.ofQuadratic M.root.base h2 M.degree (g := g) hg.1 hg.2.1
    (SelmerTwist.ofRoot σ M.twist M.a ha hg.2.2 _) R.D
    ⟨1,isUnit_one,by rw [R.initial,M.root.normalized,one_smul]⟩ ?_
  rw [R.shape,← modified_empty R.L]
  exact e

include M in
theorem prime_pair (h : FamilyData W A) (h2 : p ≠ 2) (hA : (A/2).natAbs = p)
    (he : PairedJumps p (precision A p) (modified R.L ∅)) :
    FormalConjectures.StrongBSD W.toAffine ↔
      (∃ s hs hn, s.card = 2 ∧ IsUnit ((R.forms s hs hn).scalar : ZMod (p^precision A p))) ∧
      ∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ p → selmerSize W l = 1 := by
  have hd : p ∣ (A/2).natAbs := by rw [hA]
  have v : (predicted A).factorization p = 2 := by
    rw [predicted_valuation,hA,Nat.Prime.factorization_self hp.out]
  have w := M.lower R h h2 he hd
  unfold Witness at w
  conv_rhs at w => rw [v]
  have hu : selmerSize W (testOrder (predicted A) p) ∣ p ^ (predicted A).factorization p :=
    ⟨_,(M.count R h h2 he).symm⟩
  have away {l : ℕ} (hl : l.Prime) (hne : l ≠ p) :
      (predicted A).factorization l = 0 := by
    rw [predicted_valuation,hA,Nat.factorization_eq_zero_of_not_dvd,mul_zero]
    exact fun hdiv => hne ((Nat.prime_dvd_prime_iff_eq hl hp.out).mp hdiv)
  rw [h.strong_iff_selmer,← w]
  constructor
  · intro eq
    exact ⟨(eq p hp.out h2).symm.dvd,fun l hl h2' hne => by
      simpa [testOrder,away hl hne] using eq l hl h2'⟩
  rintro ⟨hlower,haway⟩ l hl h2'
  by_cases eq : l = p
  · subst l
    exact Nat.dvd_antisymm hu hlower
  simpa [testOrder,away hl eq] using haway l hl h2' eq

end TauTrack.Corners.InertTwists.Definite.Model
