/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteBoundary

/-!
# The same fixed reciprocity law for the seed and both passes

The classes and orientations are inputs *before* the scalar test.
The only comparison at either conductor prime is restriction to inertia
against the fixed tame character times inverse Frobenius evaluation.
All four boundary equalities at a raising prime use one signed basis.
-/

open WeierstrassCurve TauCeti NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open IsDedekindDomain TauTrack.LocalTamagawa TauCeti.ContCohomology ValuativeRel
open scoped NumberField Classical AdicCompletionExtension

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
local notation "G" => Global K E (p^1)
local notation "F" => ZMod (p^1)
local notation "H" => kummer K E (p^1)
local notation "I" => KolyvaginPlacePow K E p 1
local notation "L" => locAtPow E p 1
local notation "U" => unramifiedAtPow E p 1
local notation "B" => localPairingAtPow E p 1
local notation "T" => localConjAtPow E p 1
local notation "V" => LocalH1Pow E p 1

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4500

namespace Fixed

/-- Four specified classes at a raising prime. The local constraints
are separate predicates on this data. -/
structure Sheet (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve ℚ) (p : ℕ) where
  base : Global K E (p^1)
  left : Global K E (p^1)
  right : Global K E (p^1)
  top : Global K E (p^1)

variable {x y t : KolyvaginPlacePow K E p 1} {δ : ZMod (p^1)}
    {a : Axis x} {b : Axis y} {e : Frame t δ} {s : Sheet K E p}
    {r l m z : ZMod p}

local notation "At" => TauCeti.GlobalNumberFields.Place K

/-- Each direction has one orientation shared by the two parallel
edges. The finite/singular maps are not fields of this structure. -/
structure Edges (a : Axis x) (b : Axis y) (t : I) (s : Sheet K E p) : Prop where
  away₀ : ∀ w : At, w ≠ Sum.inl t.w → s.base ∈ H w
  away₁ : ∀ w : At, w ≠ Sum.inl t.w → w ≠ Sum.inl x.w → s.left ∈ H w
  away₂ : ∀ w : At, w ≠ Sum.inl t.w → w ≠ Sum.inl y.w → s.right ∈ H w
  away₃ : ∀ w : At, w ≠ Sum.inl t.w → w ≠ Sum.inl x.w → w ≠ Sum.inl y.w → s.top ∈ H w
  lower₁ : a.Edge s.base s.left
  lower₂ : b.Edge s.base s.right
  upper₁ : a.Edge s.right s.top
  upper₂ : b.Edge s.left s.top

/-- Four first reciprocity identities, not four unrelated unit multiples. -/
structure Law (e : Frame t δ) (s : Sheet K E p) (r l m z : ZMod p) : Prop where
  root : e.Reads s.base r
  first : e.Reads s.left l
  second : e.Reads s.right m
  mixed : e.Reads s.top z

theorem Law.unique (h2 : p ≠ 2) {r' l' m' z' : ZMod p}
    (h : Law e s r l m z) (h' : Law e s r' l' m' z') :
    r = r' ∧ l = l' ∧ m = m' ∧ z = z' :=
  ⟨e.unique h2 h.root h'.root,e.unique h2 h.first h'.first,
    e.unique h2 h.second h'.second,e.unique h2 h.mixed h'.mixed⟩

/-- Forget the fixed local data only after verifying the identities. -/
def Edges.seed (h2 : p ≠ 2) (d : Edges a b t s) (h : Law e s r l m z) :
    Seed E (Sum.inl t.w) (Sum.inl x.w) (Sum.inl y.w) z where
  base := s.base
  left := s.left
  right := s.right
  top := s.top
  away₀ := d.away₀
  away₁ := d.away₁
  away₂ := d.away₂
  away₃ := d.away₃
  lower₁ := a.comparison d.lower₁
  lower₂ := b.comparison d.lower₂
  upper₁ := a.comparison d.upper₁
  upper₂ := b.comparison d.upper₂
  boundary := e.boundary h2
  top_eq := ⟨1,by rw [e.read_eq h2 h.mixed,Units.val_one,one_mul]⟩

/-- A concrete transverse test on the top class at x and the sign
of the three lower finite localizations at the raising prime. -/
structure Conditions (a : Axis x) (b : Axis y) (e : Frame t δ) (s : Sheet K E p) : Prop
    extends Edges a b t s where
  transverse : readFrob x (L x s.top) = 0
  opposite : ∀ c ∈ [s.base,s.left,s.right], T t (L t c) = (-δ) • L t c

def Conditions.response (h2 : p ≠ 2) (d : Conditions a b e s)
    (h : Law e s 0 0 0 z) : SignedResponse x.w y.w t δ z where
  toSeed := d.toEdges.seed h2 h
  finite₀ := (e.zero_iff _).mp h.root
  finite₁ := (e.zero_iff _).mp h.first
  finite₂ := (e.zero_iff _).mp h.second
  transverse ht := finite_injective x _ ((good_iff x a.good _).mpr ht) d.transverse
  rep := z.val • e.basis
  eigen := by rw [map_nsmul,e.eigen,smul_comm]
  congruent := (unramified_kummer e.good _).mp (e.congruent h.mixed)
  singular hv := by
    have he := (U t).add_mem (e.congruent h.mixed) hv
    rw [sub_add_cancel] at he
    have hz := (e.zero_iff s.top).mpr ((good_iff t e.good _).mp he)
    exact e.read_eq h2 hz

/-- An independently indexed collection of oriented frames and
classes. The assignment cannot depend on a detecting class or on z. -/
structure Family (a : Axis x) (b : Axis y) where
  bad : Set (HeightOneSpectrum (𝓞 ℚ))
  finite : bad.Finite
  fresh : ∀ t : I, t.v ∉ bad → x.w ≠ t.w ∧ y.w ≠ t.w
  frame : ∀ (t : I), t.v ∉ bad → ∀ δ : F, δ = 1 ∨ δ = -1 → Frame t δ
  sheet : ∀ (t : I), t.v ∉ bad → ∀ δ : F, δ = 1 ∨ δ = -1 → Sheet K E p

def Family.Realizes (D : Family a b) (r l m z : ZMod p) : Prop :=
  ∀ (t : I) (ht : t.v ∉ D.bad) (δ : F) (hδ : δ = 1 ∨ δ = -1),
    Conditions a b (D.frame t ht δ hδ) (D.sheet t ht δ hδ) ∧
    Law (D.frame t ht δ hδ) (D.sheet t ht δ hδ) r l m z

theorem Family.supply (h2 : p ≠ 2) (D : Family a b) (h : D.Realizes 0 0 0 z) :
    OppositeSupply E x.w y.w z := by
  refine ⟨D.bad,D.finite,fun t ht => ⟨(D.fresh t ht).1,
    (D.frame t ht 1 (.inl rfl)).good,?_⟩⟩
  intro δ hδ
  obtain ⟨c,law⟩ := h t ht δ hδ
  exact ⟨c.response h2 law,c.opposite⟩

end Fixed
end TauTrack.Corners.InertTwists.Definite
