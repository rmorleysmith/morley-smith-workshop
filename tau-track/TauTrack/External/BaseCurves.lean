/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.Vocabulary
public import TauTrack.GenusOneBSD.PrimeLevelInvariants
public import TauTrack.Level73.Modularity73
public import TauTrack.Level89.Modularity89
public import TauTrack.Level113.Modularity113

/-!
# Prime-conductor base curves

Coprimality of the discriminant and c₄ proves both global minimality and
semistability. The value of the trace at the unique bad prime will distinguish
the two kinds of multiplicative reduction after twisting.
-/

@[expose] public section

open WeierstrassCurve
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

namespace TauTrack.External

open TauTrack.NeumannSetzer

/-- The global and local data of the base equation. Here e is the exponent
of N in the minimal discriminant and a is the trace at 3. -/
structure BaseFacts (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (N : ℕ) [Fact N.Prime] (e : ℕ) (a : ℤ) : Prop where
  minimal : IsGlobalMinimal ℤ E
  semistable : IsSemistable ℤ E
  good : ∀ (p : ℕ) [Fact p.Prime], p ≠ N → GoodAt E p
  multiplicative : MultiplicativeAt E N
  valuation : minimalDiscVal E N = e
  levelTrace : ap E N = 1
  three : ap E 3 = a
  super_zero : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → SupersingularAt E p → ap E p = 0

/-- The only bad prime of the base is its level. -/
theorem BaseFacts.good_iff {E : WeierstrassCurve ℚ} [E.IsElliptic] {N e : ℕ}
    [Fact N.Prime] {a : ℤ} (B : BaseFacts E N e a) {p : ℕ} [Fact p.Prime] :
    GoodAt E p ↔ p ≠ N := by
  refine ⟨fun hg he => ?_, B.good p⟩
  subst p
  exact ((multiplicativeAt_iff E N).mp B.multiplicative).1 hg

private theorem of_model (V : WeierstrassCurve ℤ) [(V.baseChange ℚ).IsElliptic]
    {N : ℕ} [hN : Fact N.Prime] {e : ℕ} {a : ℤ}
    (he : e ≠ 0) (hΔ : V.Δ = -((N : ℤ) ^ e)) (hc : IsCoprime V.c₄ V.Δ)
    (hn : (V.map (Int.castRingHom (ZMod N))).frobeniusTrace = 1)
    (ht : (V.map (Int.castRingHom (ZMod 3))).frobeniusTrace = a)
    (ha : a = 0 ∨ a = 2) :
    BaseFacts (V.baseChange ℚ) N e a := by
  have hm := isGlobalMinimal_baseChange_of_isCoprime (K := ℚ) V hc.symm
  have hs := isSemistable_baseChange_of_isCoprime (F := ℚ) V hc.symm
  have hv : minimalDiscVal (V.baseChange ℚ) N = e := by
    apply minimalDiscVal_of_factor (V := V) rfl (hm.isMinimal (place N)) (d := -1)
    · rw [hΔ, mul_neg_one]
    · rw [dvd_neg]
      exact (Nat.prime_iff_prime_int.mp hN.out).not_isUnit ∘ isUnit_of_dvd_one
  have h3 : ap (V.baseChange ℚ) 3 = a :=
    (ap_of_minimal (V := V) rfl (hm.isMinimal (place 3))).trans ht
  refine ⟨hm,hs,?_,?_,hv,(ap_of_minimal (V := V) rfl (hm.isMinimal (place N))).trans hn,h3,?_⟩
  · intro p hp hpN
    apply goodAt_of_model (V := V) rfl (hm.isMinimal (place p))
    rw [hΔ, dvd_neg]
    intro hd
    exact hpN ((Nat.prime_dvd_prime_iff_eq hp.out hN.out).mp
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hd)))
  · have h := (isSemistable_iff_forall_hasGoodReduction_or_hasMultiplicativeReduction
      (O := ℤ) _).mp hs (place N)
    exact h.resolve_left fun hg => he (hv.symm.trans ((minimalDiscVal_eq_zero_iff _ N).mpr hg))
  · intro p hp hp2 h
    by_cases h3p : p = 3
    · subst p
      have hd := h.2
      rw [h3] at hd ⊢
      rcases ha with rfl | rfl
      · rfl
      · norm_num at hd
    have := hp.out.two_le
    obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two hp2
    by_contra hne
    exact (ordinaryAt_of_ap_ne_zero h.1 (by omega) hne).2 h.2

theorem base17 : BaseFacts E17Q 17 4 0 := by
  refine of_model curve17a1 (by decide) (by rw [Δ_curve17a1]; norm_num)
    TauTrack.GenusOneBSD.isCoprime_c₄_Δ_curve17a1 frobeniusTrace_curve17a1_17 ?_ (.inl rfl)
  rw [frobeniusTrace_curve17a1, Nat.card_eq_fintype_card]
  decide +kernel

theorem base73 : BaseFacts E73Q 73 2 0 := by
  refine of_model curve73a1 (by decide) (by simpa using Δ_curve73a1)
    (isCoprime_c₄_Δ_nsCurve1 (N := 73) (k := -1) (by decide))
    frobeniusTrace_curve73a1_seventythree ?_ (.inl rfl)
  rw [frobeniusTrace_curve73a1, Nat.card_eq_fintype_card]
  decide +kernel

theorem base89 : BaseFacts E89Q 89 2 2 :=
  of_model curve89 (by decide) (by rw [Δ_curve89]; norm_num)
    (isCoprime_c₄_Δ_nsCurve1 (N := 89) (k := 1) (by decide))
    frobeniusTrace_curve89_level frobeniusTrace_curve89_p3 (.inr rfl)

theorem base113 : BaseFacts E113Q 113 2 2 :=
  of_model curve113 (by decide) (by rw [Δ_curve113]; norm_num)
    (isCoprime_c₄_Δ_nsCurve1 (N := 113) (k := -2) (by decide))
    frobeniusTrace_curve113_level frobeniusTrace_curve113_p3 (.inr rfl)

end TauTrack.External
