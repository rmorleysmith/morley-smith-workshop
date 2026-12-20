/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.CompleteTower

/-!
# Integral coordinates of the bottom traces

Allow different auxiliary fields for different primes. Every nonzero
integer combination b of coordinates forces finiteness and #Ш ∣ b².
This gives an upper bound even before comparison with the Gross amplitude.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauTrack.KolyvaginDeep

theorem coordinate_of_infinite_order {G : Type} [AddCommGroup G] [Module.Finite ℤ G]
    {x : G} (hx : ¬ IsOfFinAddOrder x) : ∃ φ : G →+ ℤ, φ x ≠ 0 := by
  let T := Submodule.torsion ℤ G
  have hn : T.mkQ x ≠ 0 := by
    intro he
    have h : x ∈ T.toAddSubgroup := (Submodule.Quotient.mk_eq_zero T).mp he
    rw [show T.toAddSubgroup = AddCommGroup.torsion G from Submodule.torsion_int] at h
    exact hx h
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℤ hn
  exact ⟨(φ.comp T.mkQ).toAddMonoidHom,hφ⟩

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A b : ℤ}

inductive TraceCoordinate (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] : ℤ → Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (φ : (W⁄K).toAffine.Point →+ ℤ) : TraceCoordinate N q E W (φ D.basePoint)

def traceLattice (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] : AddSubgroup ℤ :=
  AddSubgroup.closure {z | TraceCoordinate N q E W z}

theorem trace_layer (h : LocalFamily q W A) (hmem : b ∈ traceLattice N q E W) (hb : b ≠ 0)
    {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (n : ℕ) :
    Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * b.natAbs.factorization p) := by
  let m := b.natAbs.factorization p
  have hex : ∃ z, TraceCoordinate N q E W z ∧ ¬ (↑(p^(m+1)) : ℤ) ∣ z := by
    by_contra! hall
    have hs : traceLattice N q E W ≤ AddSubgroup.zmultiples (↑(p^(m+1)) : ℤ) := by
      rw [traceLattice, AddSubgroup.closure_le]
      exact fun z hz => Int.mem_zmultiples_iff.mpr (hall z hz)
    exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr hb) hp.out
      (Int.natCast_dvd.mp (Int.mem_zmultiples_iff.mp (hs hmem)))
  obtain ⟨z, hz, hn⟩ := hex
  cases hz with
  | @mk K _ _ _ _ hK hd D hc hu φ =>
    have hdiv : ∀ Q : (W⁄K).toAffine.Point, p ^ (m+1) • Q ≠ D.basePoint := by
      intro Q he
      apply hn
      rw [← he, map_nsmul, nsmul_eq_mul]
      exact dvd_mul_right _ _
    let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
    have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
    have ho := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ p from
      fun hd' ↦ h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp hd').symm)
    exact (kolyvagin_deep_over_rat_of_sign_neg_one_of_vanishing hK hd σ W h2
      (fun w k => h.all_places hK hu _ (ho.pow_right k) w) (h.image p h2) D.finite_excluded
      (D.doubled hc σ p (Set.Subset.refl _)) (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk hdiv)).2 n

theorem LocalFamily.sha_dvd_coordinate (h : LocalFamily q W A)
    (hmem : b ∈ traceLattice N q E W) (hb : b ≠ 0) :
    Finite W.sha ∧ Nat.card W.sha ∣ b.natAbs ^ 2 := by
  have hn := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hb)
  let : NeZero (b.natAbs ^ 2) := ⟨hn⟩
  apply finite_and_card_dvd_of_layers (sha_torsion W) hn (W.finite_torsionBy_sha _)
  intro p hp
  by_cases h2 : p = 2
  · subst p
    have ht (m : ℕ) : ∀ x : W.sha, (2 : ℕ)^m • x = 0 → x = 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        intro x hx
        rw [pow_succ', mul_smul] at hx
        have hh := AddSubgroup.torsionBy.nsmul_iff.mpr hx
        rw [Nat.cast_ofNat, h.sha_two, AddSubgroup.mem_bot] at hh
        exact ih x hh
    have he : AddSubgroup.torsionBy W.sha (testOrder (b.natAbs ^ 2) 2) = ⊥ := by
      rw [AddSubgroup.eq_bot_iff_forall]
      exact fun x hx => ht _ x (AddSubgroup.torsionBy.nsmul_iff.mp hx)
    rw [he, AddSubgroup.card_bot]
    exact one_dvd _
  let : Fact p.Prime := ⟨hp⟩
  rw [testOrder, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact trace_layer h hmem hb h2 _

theorem LocalFamily.finite_of_basePoint (h : LocalFamily q W A)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (hy : ¬ IsOfFinAddOrder D.basePoint) : Finite W.sha := by
  let : Module.Finite ℤ (W⁄K).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr (Affine.fg_point_of_numberField (W := (W⁄K).toAffine))
  obtain ⟨φ,hφ⟩ := coordinate_of_infinite_order hy
  exact (h.sha_dvd_coordinate (N := N) (E := E)
    (AddSubgroup.subset_closure (TraceCoordinate.mk D hc hu φ)) hφ).1

end TauTrack.Corners.InertTwists
