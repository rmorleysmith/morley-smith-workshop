/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteRelaxPair

/-!
# Two independent residual classes from two passes through the square

First produce one nonzero Selmer class. Feed it back in as the relaxed
test class and detect it at a fresh place. The next nonzero class is
ordinary there, hence outside its span. No even-length hypothesis is used.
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


/-- A nonzero element in the kernel and one outside it force two
factors of p on any group killed by p. -/
theorem two_readings {M V₀ : Type*} [AddCommGroup M] [AddCommGroup V₀]
    (kill : ∀ a : M, p • a = 0) (f : M →+ V₀)
    (c d : M) (hc : c ≠ 0) (fc : f c = 0) (fd : f d ≠ 0) :
    p^2 ∣ Nat.card M := by
  let A := AddSubgroup.zmultiples c
  have hq : QuotientAddGroup.mk' A d ≠ 0 := by
    intro h
    have hd : d ∈ A := (QuotientAddGroup.eq_zero_iff d).mp h
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp hd
    exact fd (by rw [← hi,map_zsmul,fc,smul_zero])
  have ord : addOrderOf (QuotientAddGroup.mk' A d) = p :=
    addOrderOf_eq_prime (by rw [← map_nsmul,kill,map_zero]) hq
  have div := addOrderOf_dvd_natCard (QuotientAddGroup.mk' A d)
  rw [ord] at div
  rw [A.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_zmultiples,
    addOrderOf_eq_prime (kill c) hc,sq]
  exact mul_dvd_mul_right div _

omit [IsGalois ℚ K] [IsTotallyComplex K] [E.IsElliptic] in
theorem two_selmer {V₀ : Type*} [AddCommGroup V₀] (f : G →+ V₀)
    (c d : G) (hc : c ≠ 0) (fc : f c = 0) (fd : f d ≠ 0)
    (ac : ∀ v, c ∈ H v) (ad : ∀ v, d ∈ H v) :
    p^2 ∣ Nat.card ((E⁄K).selmerGroup (placeEmb (K := K)) (p^1)) := by
  let S := (E⁄K).selmerGroup (placeEmb (K := K)) (p^1)
  have mem (a : G) (ha : ∀ v, a ∈ H v) : a ∈ S := by
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff]
    exact fun v => ha v
  refine two_readings ?_ (f.comp S.subtype) ⟨c,mem c ac⟩ ⟨d,mem d ad⟩
    (fun e => hc (congrArg Subtype.val e)) fc fd
  intro a
  apply Subtype.ext
  change p • a.val = (0 : G)
  have hz := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := 1) a.val
  exact (congrArg (fun m : ℕ => m • a.val) (pow_one p).symm).trans hz

omit [IsTotallyComplex K] [E.IsElliptic] in
theorem Square.kernel {x y : V} {t : Site E N q p 1 ε} {L : Lines K t}
    {d : G} {z : F} (S : Square x y L d 0 0 0 z)
    (hd : d ∈ H (Sum.inl L.w)) (ht : projection L d ≠ 0) (hu : IsUnit z) :
    ∃ c : G, c ≠ 0 ∧ projection L c = 0 ∧ ∀ v, c ∈ H v := by
  by_contra! h
  have trivial (c : G) (hmem : c ∈ [S.base,S.left,S.right,S.top]) (hc : ∀ v, c ∈ H v) : c = 0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := h c hn (S.ordinary_at c hmem)
    exact hv (hc v)
  have at_t (c : G) (hc : c ∈ [S.base,S.left,S.right,S.top])
      (he : ∃ u : Fˣ, S.boundary c = u.val * 0) : c ∈ H (Sum.inl L.w) := by
    obtain ⟨u,hb⟩ := he
    exact S.exact_at c (S.ordinary_at c hc) (hb.trans (mul_zero _))
  have h₀ : S.base = 0 := by
    apply trivial _ (by simp)
    intro v
    by_cases e : v = Sum.inl L.w
    · subst v; exact at_t _ (by simp) S.root_eq
    exact S.away₀ v e
  have h₁ : S.left = 0 := by
    apply trivial _ (by simp)
    intro v
    by_cases e : v = Sum.inl L.w
    · subst v; exact at_t _ (by simp) S.left_eq
    by_cases f : v = x
    · subst v; exact S.lower₁.closed h₀
    exact S.away₁ v e f
  have h₂ : S.right = 0 := by
    apply trivial _ (by simp)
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


variable {C₀ : WeierstrassCurve ℤ} [(C₀⁄ℚ).IsElliptic] [hq : Fact q.Prime]
    {A P : ℤ}

theorem Model.square_lower (M : Model K q N (C₀⁄ℚ) W A P)
    (hd : NumberField.discr K = -(q:ℤ)) (h2 : p ≠ 2) (hN : N ≠ 0)
    {x y : V} {z : F} (T : Responds (C₀⁄ℚ) N q x y 0 0 0 z) (hu : IsUnit z)
    (start : ∃ a, Relaxed (E := C₀⁄ℚ) (p := p) x a) :
    p^2 ∣ selmerSize W p := by
  have hρ := M.root.full p h2
  have hΔ : C₀.Δ ≠ 0 := by
    intro hz
    have he := (C₀⁄ℚ).isUnit_Δ.ne_zero
    change (C₀.map (algebraMap ℤ ℚ)).Δ ≠ 0 at he
    rw [map_Δ,hz,map_zero] at he
    exact he rfl
  obtain ⟨sign,L,find⟩ := detect_all M.degree hd h2 (k := 1) le_rfl hρ hN hq.out.ne_zero hΔ
  have pass (d : Global K (C₀⁄ℚ) (p^1)) (ha : Relaxed x d) :
      ∃ t, projection (L t) d ≠ 0 ∧ ∃ c, c ≠ 0 ∧ projection (L t) c = 0 ∧
        ∀ v, c ∈ kummer K (C₀⁄ℚ) (p^1) v := by
    obtain ⟨n,hn⟩ := T d ha
    obtain ⟨t,ht,he⟩ := find d n
    have nz : projection (L t) d ≠ 0 := by
      rw [ne_eq,← ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := 1) _),he,ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := 1) _)]
      exact ha.1
    obtain ⟨nx,_,⟨S⟩⟩ := hn (L t) ht nz
    exact ⟨t,nz,S.kernel (ha.2 _ nx) nz hu⟩
  obtain ⟨a,ha⟩ := start
  obtain ⟨_,_,d,nd,_,ad⟩ := pass a ha
  obtain ⟨t,fd,c,nc,fc,ac⟩ := pass d ⟨nd,fun v _ => ad v⟩
  have he := M.transport h2 1
  rw [← show selmerSize W (p^1) = selmerSize W p by rw [pow_one],he]
  exact two_selmer _ c d nc fc fd ac ad

end TauTrack.Corners.InertTwists.Definite
