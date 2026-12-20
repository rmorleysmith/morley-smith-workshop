/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RootFrobenius

public import TauTrack.HeegnerDenom.SystemDenom

/-!
# Integral coordinate pairs related by Frobenius

Record the two local lifts explicitly. The resulting arithmetic works for
both charts, including the half in the change of Weierstrass coordinates.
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
open IsLocalRing ValuativeRel TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerDenom
open scoped AdicCompletionExtension ValuativeRel

variable {A B F L : Type} [Field A] [Field B] [Field F] [Field L]
  [ValuativeRel F] [ValuativeRel L] [Algebra L F] [ValuativeExtension L F]

def FrobPair (i : A →+* F) (j : B →+* L) (r : ℕ) (x : A) (y : B) : Prop :=
  ∃ (a : 𝒪[F]) (b : 𝒪[L]), (a : F) = i x ∧ (b : L) = j y ∧
    residue 𝒪[F] a = algebraMap 𝓀[L] 𝓀[F] (residue 𝒪[L] b) ^ r

namespace FrobPair

variable {i : A →+* F} {j : B →+* L} {r : ℕ} {x z : A} {y w : B}

theorem of_bounds (hx : valuation F (i x) ≤ 1) (hy : valuation L (j y) ≤ 1)
    (he : residue 𝒪[F] ⟨i x, hx⟩ = algebraMap 𝓀[L] 𝓀[F] (residue 𝒪[L] ⟨j y, hy⟩) ^ r) :
    FrobPair i j r x y := ⟨⟨i x, hx⟩, ⟨j y, hy⟩, rfl, rfl, he⟩

theorem bounds (h : FrobPair i j r x y) :
    ∃ (hx : valuation F (i x) ≤ 1) (hy : valuation L (j y) ≤ 1),
      residue 𝒪[F] ⟨i x, hx⟩ = algebraMap 𝓀[L] 𝓀[F] (residue 𝒪[L] ⟨j y, hy⟩) ^ r := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  rw [← ha, ← hb]
  exact ⟨a.property,b.property,he⟩

theorem mul (h : FrobPair i j r x y) (h' : FrobPair i j r z w) : FrobPair i j r (x*z) (y*w) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨c,d,hc,hd,he'⟩ := h'
  exact ⟨a*c,b*d, by simp [ha,hc], by simp [hb,hd], by rw [map_mul, he, he', map_mul, map_mul, mul_pow]⟩

theorem divPow (h : FrobPair i j r x y) (h' : FrobPair i j r z w)
    (hu : valuation L (j w) = 1) (k : ℕ) :
    z ≠ 0 ∧ w ≠ 0 ∧ FrobPair i j r (x/z^k) (y/w^k) := by
  obtain ⟨ha,hb,he⟩ := h.bounds
  obtain ⟨hc,hd,he'⟩ := h'.bounds
  obtain ⟨hw,hz,hx,hy,heq⟩ := frob_cong_div_pow r k ha hb he hc hd he' hu
  refine ⟨fun h => hz (by rw [h,map_zero]), fun h => hw (by rw [h,map_zero]), ?_⟩
  exact ⟨⟨_,hx⟩,⟨_,hy⟩, by rw [map_div₀,map_pow], by rw [map_div₀,map_pow], heq⟩

variable [Fact r.Prime] [CharP 𝓀[F] r]

theorem int (i : A →+* F) (j : B →+* L) (r : ℕ) [Fact r.Prime] [CharP 𝓀[F] r] (n : ℤ) :
    FrobPair i j r (n : A) (n : B) := by
  refine ⟨n,n,by simp,by simp,?_⟩
  rw [map_intCast,map_intCast,map_intCast]
  exact (map_intCast (frobenius 𝓀[F] r) n).symm

theorem add (h : FrobPair i j r x y) (h' : FrobPair i j r z w) : FrobPair i j r (x+z) (y+w) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨c,d,hc,hd,he'⟩ := h'
  exact ⟨a+c,b+d, by simp [ha,hc], by simp [hb,hd],
    by rw [map_add, he, he', map_add, map_add, add_pow_char]⟩

theorem sub (h : FrobPair i j r x y) (h' : FrobPair i j r z w) : FrobPair i j r (x-z) (y-w) := by
  simpa [sub_eq_add_neg] using h.add ((int i j r (-1)).mul h')

theorem half [CharP 𝓀[L] r] (hr : r ≠ 2) (h : FrobPair i j r x y) :
    FrobPair i j r (x/2) (y/2) := by
  have hu : valuation L (j ((2 : ℤ) : B)) = 1 := by
    rw [map_intCast]
    apply valuation_intCast_eq_one_of_not_dvd (ℓ := r)
    exact fun hd => hr ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) Nat.prime_two).mp
      (by exact_mod_cast hd))
  simpa using (h.divPow (int i j r 2) hu 1).2.2

theorem root {q : ℕ} [Fact q.Prime] (h4 : q % 4 = 3) (hr : r ≠ 2)
    (hxy : i x = algebraMap L F (j y)) (hy : y^2 = -(q : B)) :
    FrobPair i j r ((legendreSym q (r : ℤ) : A) * x) y := by
  have hs : (j y)^2 = -(q : L) := by rw [← map_pow,hy,map_neg,map_natCast]
  have hu : valuation L (j y) ≤ 1 := by
    by_contra! h
    have hh : 1 < valuation L ((j y)^2) := by rw [map_pow]; exact one_lt_pow₀ h (by decide)
    rw [hs] at hh
    apply hh.not_ge
    simpa using ((valuation L).mem_valuationSubring_iff _).mp (-(q : 𝒪[L])).property
  let b : 𝒪[L] := ⟨j y,hu⟩
  have hb : b^2 = -(q : 𝒪[L]) := by apply Subtype.ext; simpa [b] using hs
  refine ⟨(legendreSym q (r : ℤ) : 𝒪[F]) * algebraMap 𝒪[L] 𝒪[F] b, b, ?_, rfl, ?_⟩
  · rw [map_mul,map_intCast,hxy]
    simp [b]
  · rw [map_mul,map_intCast, ← ResidueField.algebraMap_residue,
        root_pow_neg_prime (r := r) h4 hr (by rw [← map_pow, ← map_pow, hb]; simp)]

end FrobPair

end TauTrack.Corners.InertTwists
