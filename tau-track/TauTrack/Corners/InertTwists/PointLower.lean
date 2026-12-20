/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.QuadraticGap
public import TauTrack.Corners.InertTwists.ResidualProbe

/-!
# From a primitive point and residual data to the full chain
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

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
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

local notation "L" => locAtPow W p (m+1)

/-- The working modulus grows with the trace depth, but the auxiliary
rational class only needs coefficients in W[p]. -/
theorem ReadySource.quadratic_of_residual (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    (rel : RationalRelaxed W p (w.image (fun i => i.1.v) : Finset _)) :
    X₀ = p^(2*m) := by
  have hρ := h.image p h2
  exact D.quadratic_of_visible hc σ h2 hρ h hu ht hdv ((full_at T h2 hρ).mpr prim)
    (.inl pair.le) (visible_of_residual T h2 hρ (Set.Subset.refl _) rel)

/-- A first derivative may replace the rational class, even if the
prime used to construct it lies outside the pair. -/
theorem ReadySource.quadratic_of_probe (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    {i : P} (hi : i ∈ w) {r : P} (probe : L i.1 (κ {r}) ≠ 0) :
    X₀ = p^(2*m) :=
  D.quadratic_of_visible hc σ h2 hρ h hu ht hdv ((full_at T h2 hρ).mpr prim)
    (.inl pair.le) (.inr (.inl ⟨i,hi,r,probe⟩))

/-- For a rise anywhere in the tower it is enough to check all but
one site. This gives the first square at arbitrary depth. -/
theorem ReadySource.first_square_of_probes (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {u : Finset P} (rise : 1 < ordExp p (κ u))
    (test : ∀ i ∈ u, ∀ j ∈ u, i ≠ j →
      ∃ r : P, L i.1 (κ {r}) ≠ 0 ∨ L j.1 (κ {r}) ≠ 0) :
    p^2 ∣ X₀ := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,hs,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have lower := quadratic_of_singletons T h2 hρ D.finite_excluded hv he hz ez rise test
  rw [hs,pow_add p (m+1) (2*1),mul_one] at lower
  exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)).mp lower

/-- Combine a visible primitive pair with the residual negative test.
No quadratic or rational lower bound appears in the inputs. -/
theorem ReadySource.chain_of_visible (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (pair : w.card = 2)
    (prim : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint w)
    (vis : VisibleSupport T h2 hρ w)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) :
    ChainInput N q E W p m := by
  have count := D.quadratic_of_visible hc σ h2 hρ h hu ht hdv
    ((full_at T h2 hρ).mpr prim) (.inl pair.le) vis
  apply (chain_iff_quadratic h h2).mpr
  exact .mk D hc hu ht σ (by rw [count]; exact pow_dvd_pow _ (Nat.sub_le _ _)) small

end TauTrack.Corners.InertTwists
