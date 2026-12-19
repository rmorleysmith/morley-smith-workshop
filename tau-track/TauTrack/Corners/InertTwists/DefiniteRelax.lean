/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedLower

/-!
# Recovering the relaxed auxiliary class

At a site of any realized positive precision, take the p-torsion of
the singleton line. This does not require its distinguished class to
generate the line. Alternatively use a second conductor pair at the
desired site. The first nonzero class of that square supplies a witness,
even without the existence of a raised realization.
-/

open WeierstrassCurve TauCeti NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite
open Bipartite
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic]
    {N q p k : ℕ} [hp : Fact p.Prime] {ε : ℕ → ℤ} {P : ℤ}

local notation "G" => Global K E (p^1)
local notation "F" => ZMod p
local notation "V" => TauCeti.GlobalNumberFields.Place K
local notation "H" => kummer K E (p^1)

def Relaxed (x : V) (d : G) : Prop := d ≠ 0 ∧ ∀ v, v ≠ x → d ∈ H v

set_option maxHeartbeats 1200000 in
/-- A single odd vertex over the chosen prime supplies the witness
from its free summand. Its scalar can be zero at the full precision. -/
theorem OddClass.relaxed {L : ∀ t : Site E N q p k ε, Lines K t}
    {t : Site E N q p k ε} {z : ZMod (p^k)} (u : OddClass L {t} z)
    (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2) (hρ : RhoBarSurjective E p) (hk : 1 ≤ k) :
    ∃ d : G, Relaxed (Sum.inl (L t).w) d := by
  let a : ZMod (p^k) := (p : ZMod (p^k))^(k-1)
  have ha : a ≠ 0 := by
    unfold a
    rw [← Nat.cast_pow,ne_eq,ZMod.natCast_eq_zero_iff,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
    omega
  have hz : p^1 • a = 0 := by
    rw [nsmul_eq_mul,Nat.cast_pow]
    unfold a
    rw [← pow_add,show 1 + (k-1) = k by omega,← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  have hkills : p^1 • (u.line a).val = 0 :=
    congrArg Subtype.val (show p^1 • u.line a = 0 by rw [← map_nsmul,hz,map_zero])
  obtain ⟨d,hd⟩ := h1PowIncl_surj_of_pow_nsmul_eq_zero (E⁄K) hk
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)).isUnit
    (torsion_over_K_eq_zero hK h2 hρ) hkills
  refine ⟨d,fun e => ha (u.injective ?_),fun v hv => ?_⟩
  · rw [map_zero]
    exact Subtype.ext (hd.symm.trans (by rw [e,map_zero]; rfl))
  have hm : (u.line a).val ∈ ⨅ w : V, ⨅ _ : ∀ l ∈ ({t} : Finset _), w ≠ Sum.inl (L l).w,
      kummer K E (p^k) w := (u.line a).property.1
  simp only [AddSubgroup.mem_iInf, Finset.mem_singleton, forall_eq] at hm
  have hx := hm v hv
  change (E⁄K).pointRes (placeEmb v) (toPointH1 (E⁄K) (p^1) d) = 0
  unfold toPointH1
  rw [← toPointH1_h1PowIncl (E⁄K) hk d,hd]
  exact hx

/-- No equality of the conductor depth and the raised depth is needed. -/
theorem Realization.relaxed (R : Realization K E N q p k ε P)
    (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2) (hρ : RhoBarSurjective E p)
    (hk : 1 ≤ k) (t : Site E N q p k ε) :
    ∃ d : G, Relaxed (Sum.inl (R.L t).w) d :=
  (R.classes {t} (by simp)).relaxed hK h2 hρ hk

/-- The seed classes use a second conductor pair with axes u,v.
The only boundary identity needed is at the top and the only
exception they all share is the desired auxiliary place x. -/
structure Seed (E : WeierstrassCurve ℚ) (x u v : V) (value : F) where
  base : Global K E (p^1)
  left : Global K E (p^1)
  right : Global K E (p^1)
  top : Global K E (p^1)
  away₀ : ∀ w : V, w ≠ x → base ∈ kummer K E (p^1) w
  away₁ : ∀ w : V, w ≠ x → w ≠ u → left ∈ kummer K E (p^1) w
  away₂ : ∀ w : V, w ≠ x → w ≠ v → right ∈ kummer K E (p^1) w
  away₃ : ∀ w : V, w ≠ x → w ≠ u → w ≠ v → top ∈ kummer K E (p^1) w
  lower₁ : Comparison u base left
  lower₂ : Comparison v base right
  upper₁ : Comparison u right top
  upper₂ : Comparison v left top
  boundary : Global K E (p^1) →+ F
  top_eq : ∃ a : Fˣ, boundary top = a.val * value

omit [E.IsElliptic] [IsGalois ℚ K] in
theorem Seed.relaxed {x u v : V} {z : F} (S : Seed E x u v z) (hu : IsUnit z) :
    ∃ d : G, Relaxed x d := by
  by_cases h₀ : S.base = 0
  · by_cases h₁ : S.left = 0
    · by_cases h₂ : S.right = 0
      · refine ⟨S.top,?_,fun w hw => ?_⟩
        · obtain ⟨a,ha⟩ := S.top_eq
          exact fun hz => (a.isUnit.mul hu).ne_zero (ha.symm.trans (by rw [hz,map_zero]))
        by_cases h : w = u
        · subst w; exact S.upper₁.closed h₂
        by_cases e : w = v
        · subst w; exact S.upper₂.closed h₁
        exact S.away₃ w hw h e
      refine ⟨S.right,h₂,fun w hw => ?_⟩
      by_cases h : w = v
      · subst w; exact S.lower₂.closed h₀
      exact S.away₂ w hw h
    refine ⟨S.left,h₁,fun w hw => ?_⟩
    by_cases h : w = u
    · subst w; exact S.lower₁.closed h₀
    exact S.away₁ w hw h
  exact ⟨S.base,h₀,S.away₀⟩

/-- The finite-square input independent of any choice of relaxed class.
A bound may depend on the class. -/
def Responds (E : WeierstrassCurve ℚ) (N q : ℕ) (x y : V) (b sx sy z : F) : Prop :=
  ∀ d : Global K E (p^1), Relaxed x d → ∃ B : ℕ, ∀ {sign : ℕ → ℤ} {t : Site E N q p 1 sign}
    (L : Lines K t), B < t.val → projection L d ≠ 0 → Sum.inl L.w ≠ x ∧
      Sum.inl L.w ≠ y ∧ Nonempty (Square x y L d b sx sy z)

omit [E.IsElliptic] in
theorem Responds.patch {x y : V} {b sx sy z : F} (h : Responds E N q x y b sx sy z)
    (s : ∃ d : G, Relaxed x d) :
    Nonempty (Patch x y b sx sy z E N q) := by
  obtain ⟨d,hd⟩ := s
  obtain ⟨B,hB⟩ := h d hd
  exact ⟨⟨d,hd.1,hd.2,B,hB⟩⟩

end TauTrack.Corners.InertTwists.Definite

namespace TauTrack.Corners.InertTwists.Definite
open Bipartite
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic]
    {N q p k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {ε : ℕ → ℤ} {P A : ℤ}

local notation "V" => TauCeti.GlobalNumberFields.Place K

omit [IsTotallyComplex K] in
theorem Model.patch_of_site {b sx sy z : ZMod p} {y : V}
    (M : Model K q N E W A P) (h2 : p ≠ 2) (R : Realization K E N q p k ε P)
    (hk : 1 ≤ k) (t : Site E N q p k ε)
    (h : Responds E N q (Sum.inl (R.L t).w) y b sx sy z) :
    Nonempty (Patch (Sum.inl (R.L t).w) y b sx sy z E N q) :=
  h.patch (R.relaxed M.degree h2 (M.root.full p h2) hk t)

omit [E.IsElliptic] [IsTotallyComplex K] [Fact q.Prime] in
theorem Responds.patch_of_seed {b sx sy z z' : ZMod p} {x y u v : V}
    (h : Responds E N q x y b sx sy z) (S : Seed E x u v z') (hu : IsUnit z') :
    Nonempty (Patch x y b sx sy z E N q) :=
  h.patch (S.relaxed hu)

end TauTrack.Corners.InertTwists.Definite
