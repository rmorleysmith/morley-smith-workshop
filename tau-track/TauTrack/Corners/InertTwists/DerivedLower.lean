/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteCharacters
import TauTrack.Corners.InertTwists.DerivedTrace
import TauTrack.Corners.InertTwists.DefiniteLocalCount
import TauTrack.Corners.InertTwists.DefinitePrecision

/-!
# From a conductor pair to residual Selmer

A finite conditional argument inspired by Sweeting, Prop. 5.3.13 and
Lemma 8.2.4 (author version). Both conductor faces are needed. A dual
class relaxed at the first prime need not itself be transverse there.
The auxiliary signed prime varies, while the two conductor primes stay
fixed. No equality between the two kinds of definite periods is assumed.
-/

open WeierstrassCurve TauCeti NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite
open Bipartite
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
    {N q p k l r : ℕ} [hp : Fact p.Prime] {ε : ℕ → ℤ}

local notation "G" => Global K E (p^1)
local notation "F" => ZMod p
local notation "V" => TauCeti.GlobalNumberFields.Place K
local notation "H" => kummer K E (p^1)

omit [IsGalois ℚ K] [IsTotallyComplex K] [E.IsElliptic] [Fact p.Prime] in
/-- On one edge compare the outgoing singular coordinate with the
incoming finite one. The target may have two coordinates. -/
structure Comparison (v : V) (before after : G) where
  T : Type
  [group : AddCommGroup T]
  singular : G →+ T
  finite : G →+ T
  kernel : singular.ker = H v
  relation : singular after = finite before

/-- The four indefinite classes at one auxiliary prime. The signed
boundary coordinate only tests the Kummer condition on the ordinary
line. Pairing at each conductor place vanishes on the intersection of
the transverse and Kummer conditions. -/
structure Square (x y : V) {t : Site E N q p 1 ε} (L : Lines K t)
    (d : G) (b sx sy z : F) where
  base : G
  left : G
  right : G
  top : G
  away₀ : ∀ v : V, v ≠ Sum.inl L.w → base ∈ H v
  away₁ : ∀ v : V, v ≠ Sum.inl L.w → v ≠ x → left ∈ H v
  away₂ : ∀ v : V, v ≠ Sum.inl L.w → v ≠ y → right ∈ H v
  lower₁ : Comparison x base left
  lower₂ : Comparison y base right
  upper₁ : Comparison x right top
  upper₂ : Comparison y left top
  boundary : G →+ F
  ordinary_at : ∀ c ∈ [base,left,right,top], projection L c = 0
  exact_at : ∀ c : G, projection L c = 0 → boundary c = 0 → c ∈ H (Sum.inl L.w)
  root_eq : ∃ u : Fˣ, boundary base = u.val * b
  left_eq : ∃ u : Fˣ, boundary left = u.val * sx
  right_eq : ∃ u : Fˣ, boundary right = u.val * sy
  top_eq : ∃ u : Fˣ, boundary top = u.val * z
  reading : G →+ F
  faithful : ∀ c ∈ H (Sum.inl L.w), reading c = 0 → projection L c = 0
  pair₁ : G →+ F
  pair₂ : G →+ F
  transverse₁ : top ∈ H x → pair₁ top = 0
  transverse₂ : top ∈ H y → pair₂ top = 0
  reciprocity : pair₁ top + pair₂ top + reading d * boundary top = 0

omit [IsGalois ℚ K] [IsTotallyComplex K] [E.IsElliptic] [Fact p.Prime] in
theorem Comparison.closed {v : V} {a b : G} (C : Comparison v a b) (ha : a = 0) :
    b ∈ H v := by
  let := C.group
  subst a
  rw [← C.kernel,AddMonoidHom.mem_ker,C.relation,map_zero]

omit [IsTotallyComplex K] [E.IsElliptic] in
theorem Square.residual {x y : V} {t : Site E N q p 1 ε} {L : Lines K t}
    {d : G} {z : F} (S : Square x y L d 0 0 0 z)
    (hd : d ∈ H (Sum.inl L.w)) (ht : projection L d ≠ 0) (hu : IsUnit z) :
    ∃ c : G, c ≠ 0 ∧ ∀ v, c ∈ H v := by
  by_contra! h
  have trivial (c : G) (hc : ∀ v, c ∈ H v) : c = 0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := h c hn
    exact hv (hc v)
  have at_t (c : G) (hc : c ∈ [S.base,S.left,S.right,S.top])
      (he : ∃ u : Fˣ, S.boundary c = u.val * 0) : c ∈ H (Sum.inl L.w) := by
    obtain ⟨u,hb⟩ := he
    exact S.exact_at c (S.ordinary_at c hc) (hb.trans (mul_zero _))
  have h₀ : S.base = 0 := by
    apply trivial
    intro v
    by_cases e : v = Sum.inl L.w
    · subst v; exact at_t _ (by simp) S.root_eq
    exact S.away₀ v e
  have h₁ : S.left = 0 := by
    apply trivial
    intro v
    by_cases e : v = Sum.inl L.w
    · subst v; exact at_t _ (by simp) S.left_eq
    by_cases f : v = x
    · subst v; exact S.lower₁.closed h₀
    exact S.away₁ v e f
  have h₂ : S.right = 0 := by
    apply trivial
    intro v
    by_cases e : v = Sum.inl L.w
    · subst v; exact at_t _ (by simp) S.right_eq
    by_cases f : v = y
    · subst v; exact S.lower₂.closed h₀
    exact S.away₂ v e f
  obtain ⟨u,hb⟩ := S.top_eq
  have he := S.reciprocity
  rw [S.transverse₁ (S.upper₁.closed h₂),S.transverse₂ (S.upper₂.closed h₁),
    zero_add,zero_add,hb] at he
  exact ht (S.faithful d hd ((mul_eq_zero.mp he).resolve_right (u.isUnit.mul hu).ne_zero))

/-- A relaxed class and finite reciprocity at sufficiently large auxiliary
sites. The class need only satisfy the Kummer condition away from x. -/
structure Patch (x y : V) (b sx sy z : F) (E : WeierstrassCurve ℚ) (N q : ℕ) where
  d : Global K E (p^1)
  nonzero : d ≠ 0
  relaxed : ∀ v, v ≠ x → d ∈ kummer K E (p^1) v
  bound : ℕ
  supply : ∀ {sign : ℕ → ℤ} {t : Site E N q p 1 sign} (L : Lines K t), bound < t.val →
    projection L d ≠ 0 → Sum.inl L.w ≠ x ∧ Sum.inl L.w ≠ y ∧
      Nonempty (Square x y L d b sx sy z)

variable {C₀ : WeierstrassCurve ℤ} [(C₀⁄ℚ).IsElliptic] [hq : Fact q.Prime]
    {A P : ℤ}

theorem Model.residual_of_patch (M : Model K q N (C₀⁄ℚ) W A P)
    (hd : NumberField.discr K = -(q:ℤ)) (h2 : p ≠ 2)
    (hN : N ≠ 0)
    {x y : V} {z : F} (S : Patch x y 0 0 0 z (C₀⁄ℚ) N q) (hu : IsUnit z) :
    selmerSize W p ≠ 1 := by
  have hρ := M.root.full p h2
  have hΔ : C₀.Δ ≠ 0 := by
    intro hz
    have he := (C₀⁄ℚ).isUnit_Δ.ne_zero
    change (C₀.map (algebraMap ℤ ℚ)).Δ ≠ 0 at he
    rw [map_Δ,hz,map_zero] at he
    exact he rfl
  obtain ⟨sign,L,find⟩ := detect_all M.degree hd h2 (k := 1) le_rfl hρ hN hq.out.ne_zero hΔ
  obtain ⟨t,ht,he⟩ := find S.d S.bound
  have hn : projection (L t) S.d ≠ 0 := by
    rw [ne_eq,← ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := 1) _),he,ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := 1) _)]
    exact S.nonzero
  obtain ⟨hx,_,⟨B⟩⟩ := S.supply (L t) ht hn
  obtain ⟨c,hc,ha⟩ := B.residual (S.relaxed _ hx) hn hu
  have hm : c ∈ modified L ∅ := by
    simp [modified, AddSubgroup.mem_iInf,ha]
  rw [modified_empty] at hm
  intro h
  have hcard := (M.transport h2 1).symm.trans (show selmerSize W (p^1) = 1 by rwa [pow_one])
  have hs := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact hc (congrArg Subtype.val (hs.elim ⟨c,hm⟩ 0))

end TauTrack.Corners.InertTwists.Definite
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

def axis {m : ℕ} (X : ∀ A : Cl, Cycle (point hn hf hi C A) m) (ψ : Fin h → ℤ)
    (A : Cl) (i : ZMod (m+1)) : ZMod p :=
  weighted C ψ (((X A).pt i).label (X A).prime.pos)

variable {hn hf hi}

def single (X : ∀ A : Cl, Cycle (point hn hf hi C A) l) (ψ : Fin h → ℤ)
    (hl : PrimeAt E N D p l) : ZMod p :=
  ∑ A : Cl, ∑ i, ZMod.castHom hl.order (ZMod p) i * axis hn hf hi X ψ A i

/-- Conjugation is allowed a different shift at every class. -/
def Reflects (X : ∀ A : Cl, Cycle (point hn hf hi C A) l) (ψ : Fin h → ℤ) (p : ℕ) [Fact p.Prime] :=
  ∃ (e : Cl ≃ Cl) (c : Cl → ZMod (l+1)), ∀ A i,
    axis hn hf hi X ψ (e A) (c A - i) = (axis hn hf hi X ψ A i : ZMod p)

theorem single_zero (X : ∀ A : Cl, Cycle (point hn hf hi C A) l) {ψ : Fin h → ℤ}
    (hl : PrimeAt E N D p l) (el : Eigen C ψ l (E.LFunction l)) (h2 : p ≠ 2)
    (hr : Reflects X ψ p) : single X ψ hl = 0 := by
  let f := axis (p := p) hn hf hi X ψ
  have zero (A : Cl) : ∑ i, f A i = 0 := by
    let j := (point hn hf hi C A).1
    let U : Neighbour C j 1 := ⟨C.I j,le_rfl,fun y hy => by simpa using hy,
      C.left_mul j,by simp⟩
    have eq := apply_row (X A).prime.pos Nat.one_pos U
      (fun i => glue U ((X A).pt i) (Nat.coprime_one_left _))
      (fun _ => inf_le_left) (by
        intro i k h
        exact (X A).distinct (recover_left _ _ U (Nat.coprime_one_right _) ((inf_comm _ _).trans
          (h.trans (inf_comm _ _))))) el
    have he (i) : (glue U ((X A).pt i) (Nat.coprime_one_left _)).label
        (Nat.mul_pos Nat.one_pos (X A).prime.pos) = ((X A).pt i).label (X A).prime.pos := by
      unfold Neighbour.label
      congr 2
      exact Subtype.ext (inf_of_le_right ((X A).pt i).below)
    simp_rw [he] at eq
    unfold f axis
    rw [← Int.cast_sum,eq,Int.cast_mul,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hl.trace,zero_mul]
  obtain ⟨e,c,hc⟩ := hr
  let g := ZMod.castHom hl.order (ZMod p)
  let a := fun A => ∑ i, g i * f A i
  have rev (A : Cl) : a (e A) = -a A := by
    let u : Equiv.Perm (ZMod (l+1)) := ⟨fun i => c A-i,fun i => c A-i,
      fun i => sub_sub_cancel _ _,fun i => sub_sub_cancel _ _⟩
    have h (i) : g (u i) * f (e A) (u i) = g (c A) * f A i - g i * f A i := by
      change g (c A - i) * axis hn hf hi X ψ (e A) (c A-i) = _
      rw [hc,map_sub,sub_mul]
    unfold a
    rw [← Equiv.sum_comp u (fun i => g i * f (e A) i)]
    simp_rw [h]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,zero,mul_zero,zero_sub]
  have h := e.sum_comp a
  simp_rw [rev,Finset.sum_neg_distrib] at h
  have ht : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 from
      fun he => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp he)))
  apply (mul_eq_zero.mp (show (2:ZMod p) * single X ψ hl = 0 from ?_)).resolve_left ht
  rw [two_mul]
  change (∑ A, a A) + ∑ A, a A = 0
  exact neg_eq_iff_add_eq_zero.mp h

open Definite Bipartite TauTrack.Kolyvagin TauTrack.KolyvaginDeep
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {C₀ : WeierstrassCurve ℤ} [(C₀⁄ℚ).IsElliptic]
    {q k : ℕ} [hq : Fact q.Prime] {P : ℤ} {ε : ℕ → ℤ}

/-- Valuation one. The input on the original order is the actual
mixed moment. The output is existence of a unit on a different order.
The finite reciprocity square and the raised realization are hypotheses. -/
theorem Pair.raised_of_unit (U : Pair hn hf hi C l r) {ψ : Fin h → ℤ}
    (hD : D = -(q:ℤ)) (_hne : q ≠ 3)
    (hl : PrimeAt (C₀⁄ℚ) N D p l) (hr : PrimeAt (C₀⁄ℚ) N D p r)
    (el : Eigen C ψ l ((C₀⁄ℚ).LFunction l)) (er : Eigen C ψ r ((C₀⁄ℚ).LFunction r))
    (fx : Reflects U.X ψ p) (fy : Reflects U.Y ψ p)
    (M : Model K q N (C₀⁄ℚ) W (amplitude C ψ D) P)
    (h : FamilyData W (amplitude C ψ D)) (hd : NumberField.discr K = D)
    (h2 : p ≠ 2)
    (x : Above K l) (y : Above K r)
    (S : Patch (Sum.inl x.w) (Sum.inl y.w) (P : ZMod p) (single U.X ψ hl)
      (single U.Y ψ hr) (U.derived ψ hl hr) (C₀⁄ℚ) N q)
    (R : Realization K (C₀⁄ℚ) N q p k ε P)
    (he : PairedJumps p k (modified R.L ∅)) (hk : 1 < k)
    (h1 : (amplitude C ψ D/2).natAbs.factorization p = 1)
    (hu : IsUnit (U.derived ψ hl hr)) : Model.RaisedAt R 1 := by
  have hz : (P : ZMod p) = 0 := by
    rw [M.root.normalized,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ht : p ∣ (amplitude C ψ D/2).natAbs := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at h1
      omega
    exact Int.natCast_dvd.mpr ht
  rw [hz,single_zero U.X hl el h2 fx,single_zero U.Y hr er h2 fy] at S
  exact (M.residualAt R h h2 h1 hk he).mpr
    (M.residual_of_patch (hd.trans hD) h2 (by rintro rfl; exact hl.away (by simp)) S hu)

end TauTrack.Corners.InertTwists.Derived
