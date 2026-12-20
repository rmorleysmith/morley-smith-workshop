/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SignedFrobenius

/-!
# S3 at every odd descent prime for the four prime models

Fix a finite exceptional set before the descent prime. Allow enlarging
it. Doubling is invertible at every odd prime. The outstanding geometric
input to the descent interface is the sign −1 conjugation law.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauTrack.KolyvaginDeep

namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  (D : ReadySource hK hd N q E W)

def excluded : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  twoPlaces N q ∪ {v | ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ 2 * D.B.denom}

theorem finite_excluded : D.excluded.Finite := by
  refine (twoPlaces_finite N q).union ?_
  have hn : 2 * D.B.denom ≠ 0 := mul_ne_zero two_ne_zero D.B.denom_ne
  have hi : Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  refine (Set.Finite.preimage hi.injOn (Finset.finite_toSet
    (Finset.range ((2 * D.B.denom).natAbs + 1)))).subset ?_
  intro v hv
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.ofNat_dvd_left.mp hv)))

theorem subset_excluded : twoPlaces N q ⊆ D.excluded := Set.subset_union_left

variable [IsGalois ℚ K]

def Reduces : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hb : D.excluded ⊆ B₁),
    D.Frobenius p (D.subset_excluded.trans hb)

variable {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
  (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)

/-- Only S4, specialised to the points already constructed. -/
structure Conjugation (p : ℕ) [Fact p.Prime] (B₁ : Set (HeightOneSpectrum (𝓞 ℚ))) where
  /-- An element `τ₀ ∈ G_ℚ \ G_K` (any complex conjugation) for (S4). -/
  τ₀ : AbsoluteGaloisGroup ℚ
  τ₀_not_mem : τ₀ ∉ σ₀.fieldRange.fixingSubgroup
  /-- The Galois translate `σ'_s ∈ Gal(K[s]/K)` of (S4). -/
  σ' : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))
  /-- The torsion discrepancy `t_s ∈ W(K[s])_tors` of (S4). -/
  t : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor s))).toAffine.Point
  isOfFinAddOrder_t : ∀ s, IsOfFinAddOrder (t s)
  /-- **(S4)** Complex conjugation relation `τ₀ y_s = − (σ'_s • y_s) + t_s` for all `s`. -/
  conj_y : ∀ (s : Finset (KolyvaginPlaceAway K W p B₁)),
    conjPoint ℚ K σ₀ W τ₀
      ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl (D.system s)) =
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      ((-1 : ℤ) • σ' s • D.system s + t s)

def compatibilityOfConjugation (hr : D.Reduces) (hb : D.excluded ⊆ B₁)
    (C : D.Conjugation σ₀ p B₁) : D.Compatibility (p := p) (D.subset_excluded.trans hb) σ₀ 2 where
  frob_cong_mul := hr p hb
  τ₀ := C.τ₀
  τ₀_not_mem := C.τ₀_not_mem
  σ' := C.σ'
  t := C.t
  isOfFinAddOrder_t := C.isOfFinAddOrder_t
  conj_y := C.conj_y

theorem global_of_conjugation {A : ℤ} (hr : D.Reduces) (hp : p ≠ 2)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (hb : D.excluded ⊆ B₁) (hf : B₁.Finite)
    (C : D.Conjugation σ₀ p B₁)
    (hdiv : ∀ Q : (W⁄K).toAffine.Point,
      p ^ ((A / 2).natAbs.factorization p + 1) • Q ≠ D.basePoint) :
    GlobalInput W q A p := by
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp (by exact_mod_cast h))
  exact D.globalInput _ (D.compatibilityOfConjugation σ₀ hr hb C) hu hf hk hdiv

end ReadySource

theorem PrimeModel.frobenius {N q : ℕ} [hN : Fact N.Prime] [NeZero N] [hq : Fact q.Prime]
    {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic] (A : PrimeModel N V)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (h4 : q % 4 = 3) {t n : ℤ} (h : t^2 - 4*n = -(q : ℤ))
    [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1) (hNq : ¬ N ∣ q)
    (hT : A.B.twoChart) :
    (A.twist hK hd h4 h ψ H hN1 hnd1 hNq).Reduces := by
  let D := A.twist hK hd h4 h ψ H hN1 hnd1 hNq
  have hu : D.α ≠ 0 := by
    intro hz
    have hs := D.sq
    rw [hz, zero_pow (by decide)] at hs
    exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)) hs.symm
  have hsq : D.α^2 = algebraMap ℚ (SeparableClosure K) ((t : ℚ)^2 - 4*(n : ℚ)) := by
    rw [show (t : ℚ)^2 - 4*(n : ℚ) = -(q : ℚ) by exact_mod_cast h]
    simpa using D.sq
  intro p _ B₁ hb
  refine D.frobenius_of_root _ h4 hu hsq rfl hT ?_
  intro v hv
  have hne : ¬ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ 2 * D.B.denom :=
    fun h => hv (hb (Or.inr h))
  exact ⟨fun he => hne (by rw [he]; norm_num), fun h => hne (dvd_mul_of_dvd_right h _)⟩

theorem PrimeModel.exists_frobenius_tower {N q : ℕ} [hN : Fact N.Prime] [NeZero N] [hq : Fact q.Prime]
    {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic] (A : PrimeModel N V)
    (h4 : q % 4 = 3) {t n : ℤ} (h : t^2 - 4*n = -(q : ℤ))
    [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hT : A.B.twoChart) (hne : N ≠ q) (X : ℕ) :
    ∃ (r : ℕ), X < r ∧ r.Prime ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : IsTotallyComplex K) (hK : Module.finrank ℚ K = 2)
      (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3),
      NumberField.discr K = -(r : ℤ) ∧ ¬ (q : ℤ) ∣ NumberField.discr K ∧
      ∃ D : ReadySource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.B = A.B ∧ D.Reduces := by
  obtain ⟨r, hr, hp, -, -, K, _, _, _, _, hK, he, hd, hd', hsplit⟩ :=
    exists_splitAuxiliary (mul_ne_zero hN.out.ne_zero hq.out.ne_zero) X
  obtain ⟨-, H, -, -, hnd⟩ := hsplit N (dvd_mul_right _ _)
  have : Algebra.IsAlgebraic ℚ (SeparableClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K _
  let ψ := (IsAlgClosed.lift : SeparableClosure K →ₐ[ℚ] ℂ).toRingHom
  have hN1 := hN.out.not_dvd_one
  have hNq : ¬ N ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hN.out hq.out).mp hd)
  exact ⟨r, hr, hp, K, inferInstance, inferInstance, inferInstance, inferInstance, hK,
    ⟨hd, hd'⟩, he, (hsplit q (dvd_mul_left _ _)).1,
    A.twist hK ⟨hd, hd'⟩ h4 h ψ H hN1 (hnd 1 hN1) hNq, rfl,
    A.frobenius hK ⟨hd, hd'⟩ h4 h ψ H hN1 (hnd 1 hN1) hNq hT⟩

theorem twoChart17 : model17.B.twoChart := trivial
local instance : Fact (Nat.Prime 73) := ⟨TauTrack.Level73.prime_73⟩
theorem twoChart73 : model73.B.twoChart := frickeTwo73
theorem twoChart89 : model89.B.twoChart := frickeTwo89
theorem twoChart113 : model113.B.twoChart := frickeTwo113

end TauTrack.Corners.InertTwists
