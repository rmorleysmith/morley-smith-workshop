/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteRelaxLocal
import TauTrack.Corners.InertTwists.DefiniteDouble

/-!
# Two passes with actual local Tate pairings

The extra local input is the opposite sign on the three lower
localizations. The top class only needs a signed representative
modulo the unramified subspace.
-/

open WeierstrassCurve TauCeti NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open IsDedekindDomain TauTrack.LocalTamagawa
open TauCeti.ContCohomology
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
local notation "G" => Global K E (p^1)
local notation "P" => HeightOneSpectrum (𝓞 K)
local notation "F" => ZMod (p^1)
local notation "H" => kummer K E (p^1)
local notation "I" => KolyvaginPlacePow K E p 1
local notation "L" => locAtPow E p 1
local notation "U" => unramifiedAtPow E p 1
local notation "B" => localPairingAtPow E p 1
local notation "T" => localConjAtPow E p 1

set_option maxHeartbeats 1200000


/-- At a signed site the three lower localizations are on the
opposite eigenspace to the singular representative. -/
def OppositeSupply (E : WeierstrassCurve ℚ) (x y : P) (z : ZMod p) : Prop :=
  ∃ S : Set (HeightOneSpectrum (𝓞 ℚ)), S.Finite ∧
    ∀ t : KolyvaginPlacePow K E p 1, t.v ∉ S → x ≠ t.w ∧ HasGoodReductionAt E t.v ∧
      ∀ δ : F, (δ = 1 ∨ δ = -1) → ∃ a : SignedResponse x y t δ z,
        ∀ c ∈ [a.base,a.left,a.right], localConjAtPow E p 1 t (locAtPow E p 1 t c) =
          (-δ) • locAtPow E p 1 t c

variable [IsTotallyComplex K] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {q N : ℕ} [hq : Fact q.Prime] {A R : ℤ}

theorem Model.signed_lower_of_supply {x y : P} {z : ZMod p}
    (M : Model K q N E W A R) (h2 : p ≠ 2)
    (h : OppositeSupply E x y z) (hu : IsUnit z)
    (s : ∃ d : G, Relaxed (Sum.inl x) d) : p^2 ∣ selmerSize W p := by
  have pass (d : G) (hd : Relaxed (Sum.inl x) d) :
      ∃ (f : G →+ F) (c : G), c ≠ 0 ∧ f c = 0 ∧ f d ≠ 0 ∧ ∀ v, c ∈ H v := by
    obtain ⟨S,hS,give⟩ := h
    obtain ⟨t,ht,he⟩ := detect_raw M.degree h2 le_rfl (M.root.full p h2) d hS
    obtain ⟨ne,good,give⟩ := give t ht
    have nz : L t d ≠ 0 := by
      rw [ne_eq,← ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := 1) _),he,ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := 1) _)]
      exact hd.1
    have hm := unramified_of_kummer t good (hd.2 _ (fun e => ne (Sum.inl.inj e).symm))
    obtain ⟨δ,hδ,test⟩ := detecting_sign
      (lagrangianInvolutionDeep_at_kolyvaginPlacePow h2 le_rfl le_rfl t) hm nz
    obtain ⟨a,op⟩ := give δ hδ
    obtain ⟨c,hc,cl,ac⟩ := a.residual_lower hu ne hd test
    let f : G →+ F := ((B t).flip a.rep).toAddMonoidHom.comp (L t)
    refine ⟨f,c,hc,?_,?_,ac⟩
    · change B t (L t c) a.rep = 0
      have iso := (lagrangianInvolutionDeep_at_kolyvaginPlacePow h2 le_rfl le_rfl t).isometry
        (L t c) a.rep
      rw [op c cl,a.eigen] at iso
      have he : B t (L t c) a.rep = -B t (L t c) a.rep := by
        rcases hδ with rfl|rfl <;> simpa using iso.symm
      apply (isUnit_two_zmod_pow h2 1).smul_eq_zero.mp
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp he
    · intro ht
      obtain ⟨u,hb⟩ := a.top_eq
      exact (u.isUnit.mul hu).ne_zero (hb.symm.trans (a.singular (test _ a.eigen ht)))
  obtain ⟨a,ha⟩ := s
  obtain ⟨_,d,nd,_,_,ad⟩ := pass a ha
  obtain ⟨f,c,nc,fc,fd,ac⟩ := pass d ⟨nd,fun v _ => ad v⟩
  rw [← show selmerSize W (p^1) = selmerSize W p by rw [pow_one],M.transport h2]
  exact two_selmer f c d nc fc fd ac ad

end TauTrack.Corners.InertTwists.Definite
