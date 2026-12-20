/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.TripleCount

/-!
# The four leading positive invariant exponents
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

section

universe u

variable {A : Type*} {J : Type u} [AddCommGroup A] [AddCommGroup J] [Finite A] [Finite J]
    {p d : ℕ} [hp : Fact p.Prime]

/-- A split pair at the exponent fills the first two places of
the descending invariant factor list, including a trivial pair. -/
theorem pair_front (f : (ZMod (p^d) × ZMod (p^d)) × J ≃+ A)
    (kill : ∀ x : A, p^d • x = 0) :
    invFactorExp p A 0 = d ∧ invFactorExp p A 1 = d := by
  by_cases hd : d = 0
  · exact ⟨le_antisymm (invFactorExp_le_modulus kill 0) (by omega),
      le_antisymm (invFactorExp_le_modulus kill 1) (by omega)⟩
  have pos := Nat.pos_of_ne_zero hd
  have kj (x : J) : p^d • x = 0 := by
    have h := kill (f (0,x))
    rw [← map_nsmul,← map_zero f] at h
    exact congrArg Prod.snd (f.injective h)
  have ku (x : ZMod (p^d) × J) : p^d • x = 0 :=
    Prod.ext (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := d) x.1) (kj x.2)
  have shift := invFactorExp_congr (p := p) (f.symm.trans AddEquiv.prodAssoc)
  have first {V : Type u} [AddCommGroup V] [Finite V] (k : ∀ x : V, p^d • x = 0) :
      invFactorExp p (ZMod (p^d) × V) 0 = d := by
    simp [invFactorExp, invariantFactors_zmod_pow_prod (p := p) pos k, hp.out.factorization_pow]
  exact ⟨(shift 0).trans (first ku), (shift 1).trans
    ((invFactorExp_zmod_pow_prod_succ (p := p) pos ku 0).trans (first kj))⟩

end

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "M₀" => peak (m := m) T h2 hρ
local notation "L" => locAtPow W p (m+1)

attribute [local instance] strict_finite
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "c₀" => invFactorExp p G₀
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

local notation "J" => (fun (s : Finset P) => strictGroup σ s 1)
local notation "C" => (fun (d : ℕ) => ZMod (p^d) × ZMod (p^d))
local notation "d₁" => (M₀ 1 - 1)
local notation "d₃" => (M₀ 3 - M₀ 2)

/-- The first and third jumps supply two copies each, independently
of the size of the intervening even jump. -/
theorem ReadySource.four_positive_factors (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    c₀ 0 = d₁ ∧ c₀ 1 = d₁ ∧ c₀ 2 = d₃ ∧ c₀ 3 = d₃ := by
  obtain ⟨t,ct,mt,⟨f⟩,kf⟩ := D.first_positive_block hc σ h2 hρ h hu ht hdv ∅
  obtain ⟨w,_,_,_,⟨g⟩,kg⟩ := D.second_positive_block hc σ h2 hρ h hu ht hdv ct mt ∅
  obtain ⟨c,d⟩ := pair_front g kg
  obtain ⟨a,b⟩ := pair_front f kf
  exact ⟨a,b,(pair_shift f kf 0).trans c,(pair_shift f kf 1).trans d⟩

end TauTrack.Corners.InertTwists
