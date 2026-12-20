/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SelmerRestriction

/-!
# Exponent and paired factors on the rational side

Restrict the rational Selmer group before applying the 1991 structure
theorem over K. The equality case makes the restriction onto the full
quadratic Sha layer. The cardinality lemma is from KolyvaginDeep/Main.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

private theorem natCard_dvd_of_injective_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) : Nat.card A ∣ Nat.card B := by
  have h1 : Nat.card A = Nat.card f.range :=
    Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨f x, ⟨x, rfl⟩⟩)
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
  rw [h1]
  exact ⟨f.range.index, by rw [mul_comm, AddSubgroup.index_mul_card]⟩

def PairedLayer (p : ℕ) (G : Type) [AddCommGroup G] : Prop :=
  ∃ (r : ℕ) (e : Fin r → ℕ), Nonempty (G ≃+
    ((i : Fin r) → ZMod (p ^ e i) × ZMod (p ^ e i)))

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

theorem TraceWitness.structure_bound (hw : TraceWitness N q E W (p^(m+1)))
    (h : LocalFamily q W A) (h2 : p ≠ 2) (hn : m+1 ≤ n) :
    let S := W.selmerGroup (placeEmb (K := ℚ)) (p^n)
    ∃ d ≤ m, Nat.card S ∣ p^(2*d) ∧ (∀ x : S, p^d • x = 0) ∧
      (Nat.card S = p^(2*d) → PairedLayer p S) := by
  cases hw with
  | @mk K _ _ _ _ hK hd D hc hu hdiv =>
    let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
    have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
    have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
    obtain ⟨u,R,_,_,_,_,_,_,_,_,hle,_,_,_,_,_,hcard,hkill,heq⟩ :=
      kolyvagin_deep_structure_over_K_of_vanishing hK hd σ W h2
        (fun w k => h.all_places hK hu _ (ho.pow_right k) w) (h.image p h2) D.finite_excluded
        (by decide : (-1 : ℤ) * -1 = 1) (D.doubled hc σ p (Set.Subset.refl _))
        (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk hdiv) hn
    obtain ⟨f,hf⟩ := selmer_injects_quadratic_sha hK σ W h.points h2 n
    have hdv := natCard_dvd_of_injective_hom f hf
    refine ⟨u 0 - u (2*R), by omega, hdv.trans hcard, ?_, ?_⟩
    · intro x
      exact hf (by rw [map_nsmul, hkill, map_zero])
    intro hs
    have hnum := Nat.dvd_antisymm hcard (hs ▸ hdv)
    have : Finite (AddSubgroup.torsionBy (W⁄K).sha (p^n)) :=
      Nat.finite_of_card_ne_zero (hnum.symm ▸ pow_ne_zero _ hp.out.ne_zero)
    have hb := (Nat.bijective_iff_injective_and_card f).mpr ⟨hf,hs.trans hnum.symm⟩
    obtain ⟨e⟩ := heq hnum
    exact ⟨2*R,fun i => u i - u (i+1), ⟨(AddEquiv.ofBijective f hb).trans e⟩⟩

theorem TraceWitness.sharp_layer (hw : TraceWitness N q E W (p^(m+1)))
    (h : LocalFamily q W A) (h2 : p ≠ 2) (hn : m+1 ≤ n)
    (he : selmerSize W (p^n) = p^(2*m)) :
    PairedLayer p (W.selmerGroup (placeEmb (K := ℚ)) (p^n)) := by
  obtain ⟨d,hd,hc,_,hf⟩ := hw.structure_bound h h2 hn
  change selmerSize W (p^n) ∣ _ at hc
  rw [he] at hc
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hc
  have : d = m := by omega
  exact hf (this.symm ▸ he)

end TauTrack.Corners.InertTwists
