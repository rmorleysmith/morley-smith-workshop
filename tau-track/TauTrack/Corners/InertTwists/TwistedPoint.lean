/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.GenusRoot
public import TauTrack.Corners.InertTwists.TwistMap
public import TauTrack.Corners.InertTwists.TwistFrobenius
public import TauTrack.Corners.InertTwists.HeegnerNorm

/-!
# Twisting a prime-level Heegner orbit

At f use the CM point at qf. Twist before tracing away q. At a fresh
inert prime r the two routes down the conductor square agree by transitivity.
The unsigned trace still obeys the original Hecke relation. Multiplication
by the character of f supplies exactly the sign of the twist.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open scoped MatrixGroups Manifold

/-- Data shared by all conductors. No points on the twist or trace
identities on CM points are inputs. -/
structure PrimeSource {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] where
  B : CMChart N E
  ψ : SeparableClosure K →+* ℂ
  H : HeegnerPrime K N
  hN1 : ¬ N ∣ 1
  hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1
  hNq : ¬ N ∣ q
  α : SeparableClosure K
  mem : α ∈ ringClassFieldOf K q
  sq : α^2 = -(q : SeparableClosure K)
  d : TwistMap (E⁄K) (W⁄K) α
  coeff : ∀ v (hv : HasGoodReductionAt E v) (hw : HasGoodReductionAt W v),
    frobeniusTraceAt W v hw =
      legendreSym q ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) * frobeniusTraceAt E v hv

namespace PrimeSource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  (D : PrimeSource hK hd N q E W)

/-- A single genus root at conductor q, independent of all auxiliary primes. -/
def ofIntegral (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (V : WeierstrassCurve ℤ) [(V⁄ℚ).IsElliptic]
    (h4 : q % 4 = 3) {t n : ℤ} (h : t^2 - 4*n = -(q : ℤ))
    [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (B : CMChart N (V⁄ℚ)) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1) (hNq : ¬ N ∣ q) :
    PrimeSource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  let ex := exists_genus_root hK h4 q (dvd_refl q)
  let α := ex.choose
  have hs : α^2 = -(q : SeparableClosure K) := ex.choose_spec.2
  have hu : α ≠ 0 := fun hz => by
    rw [hz, zero_pow (by decide)] at hs
    exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)) hs.symm
  have h' : (t : ℚ)^2 - 4*(n : ℚ) = -(q : ℚ) := by exact_mod_cast h
  exact ⟨B, ψ, H, hN1, hnd1, hNq, α, ex.choose_spec.1, hs,
    TwistMap.ofRoot (V⁄ℚ) hu (by rw [h']; simpa using hs),
    frobeniusTraceAt_neg_prime V h4 h⟩

include D in
theorem level_away {f : ℕ} (hf : ¬ N ∣ f) : ¬ N ∣ q*f :=
  fun h => ((Fact.out : N.Prime).dvd_mul.mp h).elim D.hNq hf

def upper (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) :=
  cmPoint hK hd D.B D.ψ D.H D.hN1 D.hnd1 (q*f) (D.level_away hf)

def unsigned (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) :=
  relTrace (W⁄K) (ringClassFieldOf_le hK (dvd_mul_left f q))
    (D.d.atLevel (ringClassFieldOf_le hK (dvd_mul_right q f) D.mem) (D.upper f hf))

/-- The signed, descended point in W(K[f]). -/
def point (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) :=
  legendreSym q (f : ℤ) • D.unsigned f hf

theorem trace_unsigned (f g r : ℕ) [NeZero f] [NeZero g] [Fact r.Prime]
    (he : g = f*r) (hr : ¬ r ∣ q*f)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = Ideal.span {(r : 𝓞 K)})
    (hf : ¬ N ∣ f) (hg : ¬ N ∣ g) (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (r : ℤ),
      D.B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero) A • τ) =
        a • D.B.pointC τ) :
    relTrace (W⁄K) (ringClassFieldOf_le hK (show f ∣ g by rw [he]; exact dvd_mul_right _ _))
      (D.unsigned g hg) = a • D.unsigned f hf := by
  have hq : q*g = q*f*r := by rw [he, mul_assoc]
  have b := ringClassFieldOf_le hK (show q*f ∣ q*g by rw [hq]; exact dvd_mul_right _ _)
  have ha := ringClassFieldOf_le hK (dvd_mul_right q f) D.mem
  have H := trace_cmPoint hK hd D.B D.ψ D.H D.hN1 D.hnd1 (q*f) (q*g) r hq hr w hw
    (D.level_away hf) (D.level_away hg) a hHecke
  unfold unsigned upper
  rw [relTrace_trans, ← relTrace_trans _ (ringClassFieldOf_le hK (dvd_mul_left f q)) b,
    D.d.trace_atLevel b ha, H, map_zsmul, map_zsmul]

theorem trace_point (f g r : ℕ) [NeZero f] [NeZero g] [Fact r.Prime]
    (he : g = f*r) (hr : ¬ r ∣ q*f)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = Ideal.span {(r : 𝓞 K)})
    (hf : ¬ N ∣ f) (hg : ¬ N ∣ g) (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (r : ℤ),
      D.B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero) A • τ) =
        a • D.B.pointC τ) :
    relTrace (W⁄K) (ringClassFieldOf_le hK (show f ∣ g by rw [he]; exact dvd_mul_right _ _))
      (D.point g hg) = (legendreSym q (r : ℤ) * a) • D.point f hf := by
  unfold point
  rw [map_zsmul, D.trace_unsigned f g r he hr w hw hf hg a hHecke,
    he, Nat.cast_mul, legendreSym.mul, ← mul_smul, ← mul_smul]
  congr 1
  ring

end PrimeSource

end TauTrack.Corners.InertTwists
