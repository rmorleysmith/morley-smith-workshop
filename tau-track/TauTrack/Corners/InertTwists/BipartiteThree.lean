/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.OddBSD
public import TauTrack.KolyvaginDeep.KolyvaginPlacePow

/-!
# Admissibility at three

The exclusion of both residues ±1 in the standard level-raising condition
(Chan-Ho Kim, arXiv:2203.12161, §4.1) leaves no primes at 3. A choice
of Frobenius sign can still distinguish two lines on the torsion of the
curve. This local calculation does not construct level raising or a
reciprocity law.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open TauTrack.BSDBridge
open NumberField IsDedekindDomain ValuativeRel IsLocalRing
open scoped NumberField Classical AdicCompletionExtension

noncomputable section

namespace TauTrack.Corners.InertTwists

/-- Every unit squares to one modulo three. -/
theorem no_standard_residue_three (ℓ : ℕ) (h : ¬ 3 ∣ ℓ) :
    (ℓ : ZMod 3)^2 = 1 := by
  have hu : (ℓ : ZMod 3) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  exact (by decide : ∀ a : ZMod 3, a ≠ 0 → a^2 = 1) _ hu

/-- Kolyvagin primes miss the standard condition in every residue
characteristic. Their residues still distinguish the two signs for odd p. -/
theorem auxiliary_sign_residue {ℓ p n : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2)
    (h : p^(n+1) ∣ ℓ+1) :
    (ℓ : ZMod (p^(n+1))) = -1 ∧ (ℓ : ZMod p)^2 = 1 ∧ (ℓ : ZMod p) ≠ 1 := by
  have e {d : ℕ} (hd : d ∣ ℓ+1) : (ℓ : ZMod d) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  refine ⟨e h, ?_⟩
  rw [e ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h)]
  refine ⟨by simp, fun he => ?_⟩
  have hz : ((2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    simpa only [he] using neg_add_cancel (1 : ZMod p)
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hz))

/-- The target 9 makes the prime 3 indispensable even when all other
odd primes have trivial residual Selmer group. -/
theorem FamilyData.strong_iff_nine {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {A : ℤ} (h : FamilyData W A) (hA : (A / 2).natAbs = 3) :
    FormalConjectures.StrongBSD W.toAffine ↔
      selmerSize W 27 = 9 ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → selmerSize W p = 1 := by
  have v3 : (predicted A).factorization 3 = 2 := by
    rw [predicted_valuation, hA, Nat.Prime.factorization_self Nat.prime_three]

  have away {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
      (predicted A).factorization p = 0 := by
    rw [predicted_valuation, hA, Nat.factorization_eq_zero_of_not_dvd, mul_zero]
    exact fun hd => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  rw [h.strong_iff_selmer]
  unfold testOrder
  constructor
  · intro he
    exact ⟨by simpa [v3] using he 3 Nat.prime_three (by decide),
      fun p hp h2 h3 => by simpa [away hp h3] using he p hp h2⟩
  rintro ⟨h3,ho⟩ p hp h2
  by_cases h : p = 3
  · subst p
    simpa [v3] using h3
  simpa [away hp h] using ho p hp h2 h

open TauTrack.Level73 TauTrack.Level89
open TauTrack.Corners.ShaAmplitude.Level73 TauTrack.Corners.ShaAmplitude.Level89

theorem three_test_73_m31 : FamilyData (E73Q.quadraticTwistOf 1 8) (-6) := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hi : ¬ IsSquare (73 : ZMod 31) := by
    rintro ⟨x,hx⟩
    exact (by decide : ∀ x : ZMod 31, 73 ≠ x*x) x hx
  have h := odd_twist73 (t := 1) (n := 8) (by decide) hi (by norm_num)
  simpa only [Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, amp73_m31] using h

theorem three_test_89_m23 : FamilyData (E89Q.quadraticTwistOf 1 6) (-6) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hi : ¬ IsSquare (89 : ZMod 23) := by
    rintro ⟨x,hx⟩
    exact (by decide : ∀ x : ZMod 23, 89 ≠ x*x) x hx
  have h := odd_twist89 (t := 1) (n := 6) (by decide) hi (by norm_num)
  simpa only [Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, amp89_m23] using h

section SignedBasis

variable {p m : ℕ} [hp : Fact p.Prime]

local notation "R" => ZMod (p^(m+1))

private theorem cancel_primitive {V : Type*} [AddCommGroup V] [Module R V]
    {x : V} (hx : p^m • x ≠ 0) {c : R} (e : c • x = 0) : c = 0 := by
  have hm := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x
  have ho : ordExp p x = m+1 := by
    have := ordExp_le_zmod (p := p) (N := m+1) x
    have := mt (pow_nsmul_eq_zero_iff_ordExp_le hm m).mpr hx
    omega
  have hd := addOrderOf_dvd_of_nsmul_eq_zero (show c.val • x = 0 by
    rwa [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_zmod_val])
  rw [addOrderOf_eq_pow_ordExp hm, ho] at hd
  exact ZMod.val_injective _ (by simpa using Nat.eq_zero_of_dvd_of_lt hd c.val_lt)

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    {W : WeierstrassCurve k} [W.IsElliptic] (i : KolyvaginPlacePow K W p (m+1))

local notation "E" => W⁄(i.v.adicCompletion k)
local notation "T" => WeierstrassCurve.TorsionCoeff (E) (p^(m+1))
local notation "Φ" => frobLift (i.v.adicCompletion k)

set_option maxHeartbeats 1000000 in
/-- A signed Frobenius basis on the torsion itself, before passing to
unramified cohomology. Lift the two residual witnesses separately and
take their sum and difference with their Frobenius images. -/
theorem auxiliary_frobenius_basis (h2 : p ≠ 2) :
    ∃ f : (R × R) ≃ₗ[R] T, ∀ a b, Φ • f (a,b) = f (a,-b) := by
  have lift (x : (E).TorsionCoeff p) : ∃ y : T,
      p^m • y = torsionCoeffCastIncl (E) (dvd_pow_self _ (Nat.succ_ne_zero _)) x := by
    have hu : IsUnit ((p^m : ℕ) : i.v.adicCompletion k) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)).isUnit
    obtain ⟨y,hy⟩ := exists_nsmul_eq_of_isUnit (W := E) hu x.val
    refine ⟨⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩, Subtype.ext hy⟩
    rw [pow_succ,mul_nsmul,hy]
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.property
  obtain ⟨x,hx⟩ := i.isKolyvagin.frob_ne (-1) (by simp)
  obtain ⟨y,hy⟩ := i.isKolyvagin.frob_ne 1 (by simp)
  obtain ⟨s,hs⟩ := lift x
  obtain ⟨t,ht⟩ := lift y
  let u := Φ • s + s
  let v := Φ • t - t
  have hu : p^m • u ≠ 0 := by
    unfold u
    rw [nsmul_add,smul_comm,hs,← torsionCoeffCastIncl_smul,← map_add]
    rw [neg_one_smul] at hx
    exact fun he => hx (add_eq_zero_iff_eq_neg.mp (torsionCoeffCastIncl_injective _ _
      (he.trans (map_zero _).symm)))
  have hv : p^m • v ≠ 0 := by
    unfold v
    rw [nsmul_sub,smul_comm,ht,← torsionCoeffCastIncl_smul,← map_sub]
    rw [one_smul] at hy
    exact fun he => hy (sub_eq_zero.mp (torsionCoeffCastIncl_injective _ _
      (he.trans (map_zero _).symm)))
  let φ := (AddMonoidHom.mk' (fun z : T => Φ • z) (smul_add Φ)).toZModLinearMap (p^(m+1))
  have fu : φ u = u := by
    change Φ • (Φ • s + s) = _
    rw [smul_add,i.isKolyvagin.frob_sq,add_comm s]
  have fv : φ v = -v := by
    change Φ • (Φ • t - t) = -(Φ • t - t)
    rw [smul_sub,i.isKolyvagin.frob_sq,neg_sub]
  let f : (R × R) →ₗ[R] T :=
    { toFun := fun z => z.1 • u + z.2 • v
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,
        RingHom.id_apply,smul_eq_mul] }
  have fe (a b : R) : φ (f (a,b)) = f (a,-b) := by
    change φ (a • u + b • v) = a • u + (-b) • v
    rw [map_add,map_smul,map_smul,fu,fv,smul_neg,neg_smul]
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨a,b⟩ hab
    have ha := (fe a b).symm
    rw [hab,map_zero] at ha
    change a • u + (-b) • v = 0 at ha
    change a • u + b • v = 0 at hab
    rw [neg_smul,← sub_eq_add_neg, sub_eq_zero] at ha
    rw [← ha,← two_smul R] at hab
    have hz := (isUnit_two_zmod_pow h2 (m+1)).smul_eq_zero.mp hab
    exact Prod.ext (cancel_primitive hu hz) (cancel_primitive hv (ha.symm.trans hz))
  have count : Nat.card T = Nat.card (R × R) := by
    rw [(E).natCard_torsionCoeff (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)).isUnit,
      Nat.card_prod,Nat.card_zmod,pow_two]
  exact ⟨LinearEquiv.ofBijective f (inj.bijective_of_nat_card_le count.le), fe⟩

/-- At a good place put r = size of the residue field. Although
r² = 1 mod p, for *each* choice of sign ε the Frobenius eigenvalues
are ε and rε in a basis over the full coefficient ring. Compare the
signed eigenline condition in Sweeting, arXiv:2012.11771, Def. 3.1.2,
here only at finite level. -/
theorem auxiliary_signed_basis [IsGalois k K] (h2 : p ≠ 2)
    [IsIntegral 𝒪[i.v.adicCompletion k] (E)]
    [(integralModel 𝒪[i.v.adicCompletion k] (E)).IsElliptic] :
    (Nat.card 𝓀[i.v.adicCompletion k] : ZMod p)^2 = 1 ∧
    (Nat.card 𝓀[i.v.adicCompletion k] : ZMod p) ≠ 1 ∧
    ∀ ε : R, ε * ε = 1 → ∃ f : (R × R) ≃ₗ[R] T,
      ∀ a b, Φ • f (a,b) = f (ε*a, (Nat.card 𝓀[i.v.adicCompletion k] : R)*ε*b) := by
  obtain ⟨hr,hs,hne⟩ := auxiliary_sign_residue h2
    (pow_dvd_card_add_one_and_trace_of_kolyvaginPlacePow h2 (Nat.succ_pos m) i).1
  refine ⟨hs,hne,fun ε he => ?_⟩
  obtain ⟨f,hf⟩ := auxiliary_frobenius_basis i h2
  rcases eq_one_or_eq_neg_one_of_mul_self_eq_one h2 he with rfl|rfl
  · exact ⟨f,fun a b => by simp only [hr,one_mul,mul_one,neg_one_mul,hf]⟩
  refine ⟨(LinearEquiv.prodComm R R R).trans f, fun a b => ?_⟩
  change Φ • f (b,a) = f ((Nat.card 𝓀[i.v.adicCompletion k] : R)*(-1)*b,(-1)*a)
  rw [hf,hr,neg_mul_neg,one_mul,one_mul,neg_one_mul]

end SignedBasis

end TauTrack.Corners.InertTwists
