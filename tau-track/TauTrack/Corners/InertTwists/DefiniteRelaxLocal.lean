/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteRelax
import TauTrack.Corners.InertTwists.RayGood
import TauTrack.Corners.InertTwists.TateSymmetry

/-!
# Pairing at a detecting prime

One can work directly with the local Tate pairing. Pick a nonzero
Frobenius component of the relaxed class at a detecting place. The
matching singular response cannot pair trivially with that class.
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

omit [IsGalois ℚ K] [E.IsElliptic] in
/-- One of the two signed components of u detects every singular
response with that sign. No eigen condition on u is needed. -/
theorem detecting_sign {V : Type} [AddCommGroup V] [Module F V]
    {b : V →ₗ[F] V →ₗ[F] F} {τ : V →ₗ[F] V} {A : Submodule F V}
    (h : LagrangianInvolutionDeep p 1 b τ A) {u : V} (hu : u ∈ A) (ne : u ≠ 0) :
    ∃ δ : F, (δ = 1 ∨ δ = -1) ∧ ∀ v : V, τ v = δ • v → b u v = 0 → v ∈ A := by
  have test (δ : F) (hδ : δ * δ = 1) (hc : u + δ • τ u ≠ 0) (v : V)
      (hv : τ v = δ • v) (hz : b u v = 0) : v ∈ A := by
    have mem := A.add_mem hu (A.smul_mem δ (h.preserves u hu))
    have he : τ (u + δ • τ u) = δ • (u + δ • τ u) := by
      rw [map_add,map_smul,h.involutive,smul_add,smul_smul,hδ,one_smul,add_comm]
    have ht : b (τ u) v = 0 := by
      rw [← h.isometry,h.involutive,hv,map_smul,hz,smul_zero]
    have eq : b (u + δ • τ u) v = 0 := by
      rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,ht,hz,smul_zero,zero_add]
    have le := h.ordExp_le_singDiv_of_pairing_eq_zero hδ mem he hv eq
    have pos := (ordExp_eq_zero_iff
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := 1) _)).not.mpr hc
    have small : singOrd p A v ≤ 0 := by
      change ordExp p _ ≤ 1 - singOrd p A v at le
      omega
    simpa using (pow_nsmul_mem_iff_singOrd_le (p := p) (N := 1) A v 0).mpr small
  by_cases e : u + (1 : F) • τ u = 0
  · refine ⟨-1,.inr rfl,test _ (by simp) ?_⟩
    intro e'
    rw [neg_one_smul,← sub_eq_add_neg,sub_eq_zero] at e'
    rw [one_smul,← e',← two_nsmul] at e
    apply ne
    apply (isUnit_two_zmod_pow h.hp2 1).smul_eq_zero.mp
    rwa [two_smul,← two_nsmul]
  exact ⟨1,.inl rfl,test _ (by simp) e⟩

omit [IsGalois ℚ K] in
/-- Restriction of the global reciprocity theorem to two places. -/
theorem pair_vanish {x : P} {d c : G} (t : I) (ne : x ≠ t.w)
    (hd : Relaxed (Sum.inl x) d)
    (hc : ∀ w, w ≠ Sum.inl x → w ≠ Sum.inl t.w → c ∈ H w)
    (hx : (E⁄K).torsionRes (localization x) (p^1) c = 0) :
    B t (L t d) (L t c) = 0 := by
  let : Fact (p^1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  have s (v : TauCeti.GlobalNumberFields.Place K)
      (hv : v ∉ Sum.inl '' (↑({x,t.w} : Finset P) : Set P)) :
      v ≠ Sum.inl x ∧ v ≠ Sum.inl t.w :=
    ⟨fun e => hv ⟨x,by simp,e.symm⟩,fun e => hv ⟨t.w,by simp,e.symm⟩⟩
  have sum := sum_localTateWeilPairing_eq_zero_of_isSelmerAway (E := E⁄K)
    (p := p^1) localization {x,t.w} (a := c) (b := d)
    (fun w hw => hc w (s w hw).1 (s w hw).2) (fun w hw => hd.2 w (s w hw).1)
  rw [Finset.sum_pair ne,hx,map_zero,AddMonoidHom.zero_apply,zero_add] at sum
  exact sum

omit [IsGalois ℚ K] [E.IsElliptic] in
theorem unramified_of_kummer (t : I) (h : HasGoodReductionAt E t.v)
    {d : G} (hd : d ∈ H (Sum.inl t.w)) : L t d ∈ U t := by
  let : Fact (p^1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  have hv := HeightOneSpectrum.under_eq_iff_liesOver.mpr t.liesOver
  have away : t.w.under (𝓞 ℚ) ≠ rayAt (p^1) := by
    have hq : rayAt (p^1) = rayAt p := congrArg Rat.HeightOneSpectrum.primesEquiv.symm
      (Subtype.ext (pow_one p))
    rw [hv,hq]
    exact place_ne_rayAt t
  rw [unramifiedAtPow,mem_unramified,unramifiedTorsionCohomology_eq_unramifiedH1]
  apply (ray_good_iff t.w (by rw [hv]; exact h) away d).mp
  exact (mem_siteKummer_iff _ _ _ _).mpr hd


/-- A finite response in the singular quotient. The sign condition
is imposed on a representative modulo Kummer. -/
structure SignedResponse (x y : P) (t : I) (δ : F) (z : ZMod p)
    extends Seed E (Sum.inl t.w) (Sum.inl x) (Sum.inl y) z where
  finite₀ : base ∈ H (Sum.inl t.w)
  finite₁ : left ∈ H (Sum.inl t.w)
  finite₂ : right ∈ H (Sum.inl t.w)
  transverse : top ∈ H (Sum.inl x) → (E⁄K).torsionRes (localization x) (p^1) top = 0
  rep : LocalH1Pow E p 1 t
  eigen : T t rep = δ • rep
  congruent : L t top - rep ∈ siteKummer (E⁄K) (p^1) t.w
  singular : rep ∈ U t → boundary top = 0

theorem SignedResponse.residual_lower {x y : P} {d : G} {t : I} {δ : F} {z : ZMod p}
    (S : SignedResponse x y t δ z) (hu : IsUnit z)
    (ne : x ≠ t.w) (hd : Relaxed (Sum.inl x) d)
    (test : ∀ v, T t v = δ • v → B t (L t d) v = 0 → v ∈ U t) :
    ∃ c : G, c ≠ 0 ∧ c ∈ [S.base,S.left,S.right] ∧ ∀ w, c ∈ H w := by
  by_contra! none
  have trivial (c : G) (hc : c ∈ [S.base,S.left,S.right]) (h : ∀ w, c ∈ H w) : c = 0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := none c hn hc
    exact hv (h v)
  have h₀ : S.base = 0 := by
    apply trivial _ (by simp)
    intro w
    by_cases e : w = Sum.inl t.w
    · subst w; exact S.finite₀
    exact S.away₀ w e
  have h₁ : S.left = 0 := by
    apply trivial _ (by simp)
    intro w
    by_cases e : w = Sum.inl t.w
    · subst w; exact S.finite₁
    by_cases f : w = Sum.inl x
    · subst w; exact S.lower₁.closed h₀
    exact S.away₁ w e f
  have h₂ : S.right = 0 := by
    apply trivial _ (by simp)
    intro w
    by_cases e : w = Sum.inl t.w
    · subst w; exact S.finite₂
    by_cases f : w = Sum.inl y
    · subst w; exact S.lower₂.closed h₀
    exact S.away₂ w e f
  have hz := S.transverse (S.upper₁.closed h₂)
  have off (w) (hx : w ≠ Sum.inl x) (ht : w ≠ Sum.inl t.w) : S.top ∈ H w := by
    by_cases f : w = Sum.inl y
    · subst w; exact S.upper₂.closed h₁
    exact S.away₃ w ht hx f
  have htop := pair_vanish t ne hd off hz
  have : Fact (p^1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  have heq : B t (L t d) (L t S.top - S.rep) = 0 :=
    kummer_isotropic (E⁄K) (p^1) t.w _ S.congruent _
      ((mem_siteKummer_iff _ _ _ _).mpr (hd.2 _ (fun e => ne (Sum.inl.inj e).symm)))
  rw [map_sub,htop,zero_sub,neg_eq_zero] at heq
  obtain ⟨a,ha⟩ := S.top_eq
  exact (a.isUnit.mul hu).ne_zero (ha.symm.trans (S.singular (test _ S.eigen heq)))


theorem SignedResponse.residual {x y : P} {d : G} {t : I} {δ : F} {z : ZMod p}
    (S : SignedResponse x y t δ z) (hu : IsUnit z)
    (ne : x ≠ t.w) (hd : Relaxed (Sum.inl x) d)
    (test : ∀ v, T t v = δ • v → B t (L t d) v = 0 → v ∈ U t) :
    ∃ c : G, c ≠ 0 ∧ ∀ w, c ∈ H w := by
  obtain ⟨c,hc,_,ac⟩ := S.residual_lower hu ne hd test
  exact ⟨c,hc,ac⟩

/-- Two signs outside a finite exceptional set. Good reduction is
recorded only at the rational places being used. -/
def SignedSupply (E : WeierstrassCurve ℚ) (x y : P) (z : ZMod p) : Prop :=
  ∃ S : Set (HeightOneSpectrum (𝓞 ℚ)), S.Finite ∧
    ∀ t : KolyvaginPlacePow K E p 1, t.v ∉ S → x ≠ t.w ∧ HasGoodReductionAt E t.v ∧
      ∀ δ : F, (δ = 1 ∨ δ = -1) → Nonempty (SignedResponse x y t δ z)

variable [IsTotallyComplex K] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {q N : ℕ} [hq : Fact q.Prime] {A R : ℤ}

/-- The two global classes are paired via the actual local Tate
pairings at x and t. The arithmetic responses need no dual witness as
input and no reciprocity sum among their fields. -/
theorem Model.residual_of_signed {x y : P} {z : ZMod p}
    (M : Model K q N E W A R) (h2 : p ≠ 2)
    (h : SignedSupply E x y z) (hu : IsUnit z)
    (s : ∃ d : G, Relaxed (Sum.inl x) d) : selmerSize W p ≠ 1 := by
  obtain ⟨d,hd⟩ := s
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
  obtain ⟨a⟩ := give δ hδ
  obtain ⟨c,hc,ha⟩ := a.residual hu ne hd test
  have mem : c ∈ (E⁄K).selmerGroup (placeEmb (K := K)) (p^1) := by
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff]
    exact fun v => ha v
  intro e
  have hcard := (M.transport h2 1).symm.trans (show selmerSize W (p^1) = 1 by rwa [pow_one])
  have hs := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact hc (congrArg Subtype.val (hs.elim ⟨c,mem⟩ 0))

/-- A signed response at a unit pair plus a seed on a second pair
gives residual nonvanishing with no arithmetic realization. -/
theorem Model.residual_of_signed_seed {x y : P} {z w : ZMod p}
    {u v : TauCeti.GlobalNumberFields.Place K}
    (M : Model K q N E W A R) (h2 : p ≠ 2)
    (h : SignedSupply E x y z) (hu : IsUnit z)
    (S : Seed E (Sum.inl x) u v w) (hw : IsUnit w) :
    selmerSize W p ≠ 1 :=
  M.residual_of_signed h2 h hu (S.relaxed hw)

/-- The odd singleton line of the same raised system suffices when
the first conductor site lies in its site family. -/
theorem Model.raised_of_signed {y : P} {z : ZMod p} {k : ℕ} {ε : ℕ → ℤ}
    (M : Model K q N E W A R) (h2 : p ≠ 2)
    (D : Realization K E N q p k ε R) (x : Site E N q p k ε)
    (h : SignedSupply E (D.L x).w y z) (hu : IsUnit z)
    (hw : FamilyData W A) (he : PairedJumps p k (modified D.L ∅))
    (hk : 1 < k) (h1 : (A/2).natAbs.factorization p = 1) :
    Model.RaisedAt D 1 :=
  (M.residualAt D hw h2 h1 hk he).mpr
    (M.residual_of_signed h2 h hu (D.relaxed M.degree h2 (M.root.full p h2) hk.le x))

end TauTrack.Corners.InertTwists.Definite
