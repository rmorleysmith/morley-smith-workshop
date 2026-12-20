/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ChartFrobenius
public import TauTrack.Corners.InertTwists.AffineFrobenius
public import TauTrack.Corners.InertTwists.TraceFrobenius
public import TauTrack.Corners.InertTwists.FrickeTwo

/-!
# The twisted Heegner congruence at every depth

Apply the two additive maps of ChartFrobenius to the original point,
then descend along the isomorphism of relative restriction kernels.
The sign on the root cancels the change of conductor sign. The same
multiplier 2 works independently of the number of places.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  (D : ReadySource hK hd N q E W)

variable [IsGalois ℚ K] (p : ℕ) [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
  (hB : twoPlaces N q ⊆ B₁)

/-- S3 with multiplier two in the exact descent interface. -/
def Frobenius : Prop :=
  ∀ (s : Finset (KolyvaginPlaceAway K W p B₁))
    (u : KolyvaginPlaceAway K W p B₁), u ∈ s →
    ∀ (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))),
    (2 : ℤ) • ringClassRedAt W u.1 (D.goodAt hB u.1.v u.2) (kolyvaginConductor s) (γ • D.system s) =
      (2 : ℤ) • ringClassFrobRedAt W u.1 (D.goodAt hB u.1.v u.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase u)) (kolyvagin_localGalois_le_erase hK s u)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset u s))) γ •
            D.system (s.erase u))

end ReadySource

namespace InertStep

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic] {t n : ℤ}
  [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
local notation "W" => WeierstrassCurve.quadraticTwistOf (V⁄ℚ) (t : ℚ) (n : ℚ)
variable (D : ReadySource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)))

variable {p : ℕ} [Fact p.Prime] {f g : ℕ} [NeZero f] [NeZero g]

theorem upper (a : InertStep K W p (q*f) (q*g))
    (γ : AbelianGal K (ringClassFieldOf K (q*g)))
    (hgood : HasGoodReductionAt W a.u.v) (hf : ¬ N ∣ f) (hg : ¬ N ∣ g)
    (h4 : q % 4 = 3) (hr2 : a.r ≠ 2) (hrq : a.r ≠ q)
    (hu : D.α ≠ 0) (hsq : D.α^2 = algebraMap ℚ (SeparableClosure K) ((t : ℚ)^2 - 4*(n : ℚ)))
    (he : D.d = TwistMap.ofRoot (V⁄ℚ) hu hsq)
    (hT : D.B.twoChart) (hM : ¬ (a.r : ℤ) ∣ D.B.denom) :
    (2 : ℤ) • ringClassRedAt W a.u hgood (q*g) (γ • D.upperTwist g hg) =
      (2 : ℤ) • (legendreSym q (a.r : ℤ) • ringClassFrobRedAt W a.u hgood
        (q*g) (q*f) a.split (abelianGalProj a.le γ • D.upperTwist f hf)) := by
  have ha := ringClassFieldOf_le hK (dvd_mul_right q f) D.mem
  let d := TwistMap.ofRoot (V⁄ℚ) hu hsq
  let R : (((V⁄ℚ)⁄K)⁄(ringClassFieldOf K (q*g))).toAffine.Point →+
      RingClassRedPoint W a.u hgood (q*g) :=
    AddMonoidHom.mk' (fun P => ringClassRedAt W a.u hgood (q*g) (γ • d.atLevel (a.le ha) P))
      (by intros; simp only [map_add, smul_add])
  let S : (((V⁄ℚ)⁄K)⁄(ringClassFieldOf K (q*f))).toAffine.Point →+
      RingClassRedPoint W a.u hgood (q*g) :=
    AddMonoidHom.mk' (fun P => legendreSym q (a.r : ℤ) • ringClassFrobRedAt W a.u hgood
      (q*g) (q*f) a.split (abelianGalProj a.le γ • d.atLevel ha P))
      (by intros; simp only [map_add, smul_add])
  unfold ReadySource.upperTwist
  rw [he]
  exact a.compare γ hd D.ψ D.H D.hN1 D.hnd1 (D.level_away hf) (D.level_away hg)
    R S D.B hT hM (a.twist_affine γ hgood h4 hr2 hrq hu hsq D.sq ha)

end InertStep

namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic] {t n : ℤ}
  [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
local notation "W" => WeierstrassCurve.quadraticTwistOf (V⁄ℚ) (t : ℚ) (n : ℚ)
variable (D : ReadySource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)))

variable {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
  (hB : twoPlaces N q ⊆ B₁)

theorem frobenius_of_root (h4 : q % 4 = 3)
    (hu : D.α ≠ 0) (hsq : D.α^2 = algebraMap ℚ (SeparableClosure K) ((t : ℚ)^2 - 4*(n : ℚ)))
    (he : D.d = TwistMap.ofRoot (V⁄ℚ) hu hsq)
    (hT : D.B.twoChart)
    (haway : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ 2 ∧
      ¬ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ D.B.denom) :
    D.Frobenius p hB := by
  intro s u hus γ
  refine D.trace_frob hB s u hus 2 ?_ γ
  intro δ
  let r := kolyvaginPrime K W p B₁ u
  have hp := kolyvaginPrime_prime u
  have hq : r ≠ q := fun h => u.2 (hB (Or.inr h))
  have hrq : ¬ r ∣ q := fun h => hq ((Nat.prime_dvd_prime_iff_eq hp Fact.out).mp h)
  have hr := not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s u
  have hm : kolyvaginConductor s = kolyvaginConductor (s.erase u) * r :=
    (Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hus).symm.trans (mul_comm _ _)
  let a : InertStep K W p (q * kolyvaginConductor (s.erase u)) (q * kolyvaginConductor s) :=
    ⟨hK, u.1, (congrArg (q * ·) hm).trans (mul_assoc _ _ _).symm,
     fun h => (hp.dvd_mul.mp h).elim hrq hr, kolyvaginPlace_asIdeal_eq hK u,
     upperSplit hB hK s u⟩
  exact a.upper D δ (D.goodAt hB u.1.v u.2) (not_dvd_kolyvaginConductor hK D.H _)
    (not_dvd_kolyvaginConductor hK D.H _) h4 (haway u.1.v u.2).1 hq hu hsq he hT (haway u.1.v u.2).2

end ReadySource

end TauTrack.Corners.InertTwists
