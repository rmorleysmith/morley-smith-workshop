/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteReciprocity
import TauTrack.Corners.InertTwists.DerivedSquarefree

/-!
# Two passes using the fixed first reciprocity law

The same local predicate is used for the seed and the two passes.
The inputs include actual classes and local orientations. Their geometric
construction and normalization to the Brandt periods remain to be proved.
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

open Fixed

variable [IsTotallyComplex K] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {q N : ℕ} [hq : Fact q.Prime] {A P : ℤ}
    {x y u v : KolyvaginPlacePow K E p 1} {δ : ZMod (p^1)}
    {a : Axis x} {b : Axis y} {c : Axis u} {d : Axis v}

/-- Use a specified second square at x to start both passes through the
first pair. Both sets of boundary formulas live in local quotients. -/
theorem Model.signed_lower (M : Model K q N E W A P) (h2 : p ≠ 2)
    {z w : ZMod p} (D : Family a b) (first : D.Realizes 0 0 0 z)
    (e : Frame x δ) (s : Sheet K E p) (edges : Edges c d x s)
    (second : Law e s 0 0 0 w) (hz : IsUnit z) (hw : IsUnit w) :
    p^2 ∣ selmerSize W p :=
  M.signed_lower_of_supply h2 (D.supply h2 first) hz ((edges.seed h2 second).relaxed hw)

omit [W.IsElliptic] in
/-- The top value cannot change while the classes, raising prime and
oriented local generator are held fixed. The bad set is finite. -/
theorem Model.realizes_unique (M : Model K q N E W A P) (h2 : p ≠ 2)
    {r l m z r' l' m' z' : ZMod p} (D : Family a b) (h : D.Realizes r l m z)
    (h' : D.Realizes r' l' m' z') : r = r' ∧ l = l' ∧ m = m' ∧ z = z' := by
  obtain ⟨t,ht,_⟩ := detect_raw M.degree h2 le_rfl (M.root.full p h2)
    (0 : G) D.finite
  exact (h t ht 1 (.inl rfl)).2.unique h2 (h' t ht 1 (.inl rfl)).2

end TauTrack.Corners.InertTwists.Definite

open WeierstrassCurve TauCeti NumberField
open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived

open TauTrack.TernarySplit.General
variable {N h : ℕ} [NeZero h] {a b : ℚ} {C : ClassList N a b h}
    {D : ℤ} {hd : D % 4 = 0 ∨ D % 4 = 1} {l r : ℕ} {i : Fin h}

local notation "H" => ℍ[ℚ,a,0,b]

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

local notation "Cl" => ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))

variable {p : ℕ} [hp : Fact p.Prime] {E : WeierstrassCurve ℚ}

variable {hn hf hi}

open Definite Bipartite TauTrack.Kolyvagin TauTrack.KolyvaginDeep
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {C₀ : WeierstrassCurve ℤ} [(C₀⁄ℚ).IsElliptic]
    {q k : ℕ} [hq : Fact q.Prime] {P : ℤ} {ε : ℕ → ℤ}

theorem Pair.signed_lower (U : Pair hn hf hi C l r) {ψ : Fin h → ℤ}
    (_hD : D = -(q:ℤ))
    (hl : PrimeAt (C₀⁄ℚ) N D p l) (hr : PrimeAt (C₀⁄ℚ) N D p r)
    (g : Positive C ψ (C₀⁄ℚ))
    (M : Model K q N (C₀⁄ℚ) W (amplitude C ψ D) P)
    (_hd : NumberField.discr K = D)
    (h2 : p ≠ 2)
    {x y : KolyvaginPlacePow K (C₀⁄ℚ) p 1}
    (_hx : below x = l) (_hy : below y = r)
    {ax : Fixed.Axis x} {ay : Fixed.Axis y}
    (R : Fixed.Family ax ay)
    (law : R.Realizes (P : ZMod p) (single U.X ψ hl) (single U.Y ψ hr) (U.derived ψ hl hr))
    {m n : ℕ} (U' : Pair hn hf hi C m n)
    (hm : PrimeAt (C₀⁄ℚ) N D p m) (hn' : PrimeAt (C₀⁄ℚ) N D p n)
    {u v : KolyvaginPlacePow K (C₀⁄ℚ) p 1}
    (_hu : below u = m) (_hv : below v = n) (_fresh : l ≠ m ∧ l ≠ n)
    {au : Fixed.Axis u} {av : Fixed.Axis v}
    (δ : ZMod (p^1)) (_sign : δ = 1 ∨ δ = -1)
    (e : Fixed.Frame x δ) (s : Fixed.Sheet K (C₀⁄ℚ) p)
    (edges : Fixed.Edges au av x s)
    (seed : Fixed.Law e s (P : ZMod p) (single U'.X ψ hm) (single U'.Y ψ hn')
      (U'.derived ψ hm hn'))
    (hdv : p ∣ (amplitude C ψ D/2).natAbs)
    (unit : IsUnit (U.derived ψ hl hr)) (other : IsUnit (U'.derived ψ hm hn')) :
    p^2 ∣ selmerSize W p := by
  have hz : (P : ZMod p) = 0 := by
    rw [M.root.normalized,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hdv
  obtain ⟨hx,hy⟩ := g.singles U hl hr h2
  obtain ⟨hu,hv⟩ := g.singles U' hm hn' h2
  rw [hz,hx,hy] at law
  rw [hz,hu,hv] at seed
  exact M.signed_lower h2 R law e s edges seed unit other

end TauTrack.Corners.InertTwists.Derived
