/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RingAnnihilator
public import TauTrack.Corners.InertTwists.TerminalSupport

/-!
# Equality of the three orders at every edge

At a prime in the support the parent is obtained by deleting this
prime. Its local order is exactly the child's singular order and
exactly the child's full local order.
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)


local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k : ℕ}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000


private theorem order_squeeze {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod (p^n)) V]
    (U : Submodule (ZMod (p^n)) V) (x y : V)
    (hl : singDiv p n U y ≤ divExp p n x)
    (hu : ∀ d : ℕ, d • x = 0 → d • y = 0) :
    ordExp p y = ordExp p x ∧ singOrd p U y = ordExp p x := by
  have hx := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) x
  have hy := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) y
  have h1 := ordExp_le_of_pow_nsmul (hu _ (pow_ordExp_nsmul_eq_zero hx))
  have h2 : ordExp p (U.mkQ y) ≤ ordExp p y := ordExp_map_le U.mkQ.toAddMonoidHom hy
  have h3 := ordExp_le_of_pow_nsmul hx
  unfold singDiv divExp at hl
  unfold singOrd
  omega

omit [IsTotallyComplex K] [IsGalois ℚ K] [W.IsElliptic] in
def localSingOrder {n : ℕ} (r : KolyvaginPlacePow K W p n)
    (y : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^n))) :=
  singOrd p (unramifiedAtPow W p n r) (locAtPow W p n r y)

omit [IsTotallyComplex K] [IsGalois ℚ K] [W.IsElliptic] in
private theorem edge_aux {n : ℕ} (r : KolyvaginPlacePow K W p n)
    (x y : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^n)))
    (hl : singularAt r y ≤ divExp p n (locAtPow W p n r x))
    (hu : ∀ d : ℕ, d • locAtPow W p n r x = 0 → d • locAtPow W p n r y = 0) :
    ordExp p (locAtPow W p n r y) = ordExp p (locAtPow W p n r x) ∧
    localSingOrder r y = ordExp p (locAtPow W p n r x) :=
  order_squeeze (unramifiedAtPow W p n r) (locAtPow W p n r x) (locAtPow W p n r y) hl hu

private theorem local_kill {s : Finset P} {i : P} (hi : i ∈ s) (d : ℕ)
    (h : d • locAtPow W p (m+1) i.1 (κ (s.erase i)) = 0) :
    d • locAtPow W p (m+1) i.1 (κ s) = 0 := by
  exact deep_local_kill hK hd h2 (Nat.succ_pos m) hρ pts s hi d h

private theorem local_div {s : Finset P} {i : P} (hi : i ∈ s) :
    singularAt i.1 (κ s) ≤ divExp p (m+1) (locAtPow W p (m+1) i.1 (κ (s.erase i))) := by
  have h := deepHeegnerSystem_singDiv_le hK hd h2 (Nat.succ_pos m) hρ pts s hi
  unfold singularAt ringClassKappa
  dsimp only
  exact h

theorem edge_order {s : Finset P} {i : P} (hi : i ∈ s) :
    ordExp p (locAtPow W p (m+1) i.1 (κ s)) = ordExp p (locAtPow W p (m+1) i.1 (κ (s.erase i))) ∧
    localSingOrder i.1 (κ s) = ordExp p (locAtPow W p (m+1) i.1 (κ (s.erase i))) :=
  edge_aux i.1 (κ (s.erase i)) (κ s)
    (local_div pts h2 hρ hi) (local_kill pts h2 hρ hi)

omit [IsTotallyComplex K] [IsGalois ℚ K] [W.IsElliptic] in
private theorem unramified_aux {n : ℕ} (r : KolyvaginPlacePow K W p n)
    (y : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^n)))
    (h : localSingOrder r y = ordExp p (locAtPow W p n r y)) (a : ℕ) :
    p^a • locAtPow W p n r y ∈ unramifiedAtPow W p n r ↔ p^a • locAtPow W p n r y = 0 := by
  rw [pow_nsmul_mem_iff_singOrd_le, pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) (locAtPow W p n r y))]
  exact iff_of_eq (congrArg (· ≤ a) h)

/-- At a support prime every unramified p-power multiple is zero. -/
theorem unramified_iff_zero {s : Finset P} {i : P} (hi : i ∈ s) (a : ℕ) :
    p^a • locAtPow W p (m+1) i.1 (κ s) ∈ unramifiedAtPow W p (m+1) i.1 ↔
      p^a • locAtPow W p (m+1) i.1 (κ s) = 0 := by
  obtain ⟨h,h'⟩ := edge_order pts h2 hρ hi
  exact unramified_aux i.1 (κ s) (h'.trans h.symm) a

theorem max_support {s : Finset P} (hs : MaxThrough pts h2 hρ s)
    (r : P) (hr : r ∉ s) (i : P) (hi : i ∈ insert r s) :
    p^(ordExp p (κ s)) • locAtPow W p (m+1) i.1 (κ (insert r s)) = 0 := by
  rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) (locAtPow W p (m+1) i.1 (κ (insert r s)))), (edge_order pts h2 hρ hi).1]
  exact (ordExp_map_le (locAtPow W p (m+1) i.1).toAddMonoidHom
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1)
      (κ ((insert r s).erase i)))).trans (hs _ (by
        rw [Finset.card_erase_of_mem hi, Finset.card_insert_of_notMem hr]; omega))

/-- The only remaining clause of ExtensionRule. -/
def MaxExtension (n : ℕ) : Prop :=
  ∀ s : Finset P, s.card < n → Even s.card → MaxThrough pts h2 hρ s →
    ordExp p (κ s) < m+1 →
    ∃ ℓ : P, ℓ ∉ s ∧ ∀ t : Finset P, t.card ≤ s.card+2 →
      ordExp p (κ t) ≤ ordExp p (κ (insert ℓ s))

theorem extension_iff (n : ℕ) :
    ExtensionRule (m := m) pts h2 hρ n ↔ MaxExtension (m := m) pts h2 hρ n :=
  ⟨fun h s a e u o => (h s a e u o).1,
    fun h s a e u o => ⟨h s a e u o, max_support pts h2 hρ u⟩⟩

/-- Divisibility of the trace supplies the local half of strict primitivity. -/
theorem strict_iff_of_divisible (hdv : ∃ Q, p^m • Q = Y) (i : P) :
    StrictPrimitive pts h2 hρ i ↔
      ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint {i} := by
  rw [← ring_primitive_iff pts h2 hρ]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hz : p • κ ∅ = 0 := by
    unfold ringClassKappa
    dsimp only
    rw [HeegnerSystem.kappa_empty_eq_kummerMap _ _ _
      (deepHeegnerSystem_basePointCoeff_yK hK hd h2 (Nat.succ_pos m) pts),
      ← map_nsmul, WeierstrassCurve.kummerMap_eq_zero_iff]
    obtain ⟨Q,hQ⟩ := hdv
    exact ⟨Q,by rw [pow_succ', mul_smul, hQ]⟩
  apply deep_local_kill hK hd h2 (Nat.succ_pos m) hρ pts {i} (Finset.mem_singleton_self i)
  rw [Finset.erase_singleton]
  change p • locAtPow W p (m+1) i.1 (κ ∅) = 0
  rw [← map_nsmul, hz, map_zero]

end TauTrack.Corners.InertTwists
