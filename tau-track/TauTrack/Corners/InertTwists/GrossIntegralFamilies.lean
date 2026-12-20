/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.GrossIntegral

/-!
# Four primitive Brandt eigenlines at the root

The single rational Brandt equation at 2 cuts out the desired eigenline
in each family. At every p, any integral eigenfunction on that line with
one coordinate nonzero mod p then gives the same normalized Gross period
up to a unit. This argument uses no condition on p relative to the
quaternion stabilizers.
-/

@[expose] public section

open NumberField TauCeti TauCeti.Multiquadratic
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.Corners.Embeddings TauTrack.Corners.ShaAmplitude
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossPrime

noncomputable section
namespace TauTrack.Corners.InertTwists.GrossIntegral

open Matrix

variable {q : ℕ} [hq : Fact q.Prime] (h4 : q % 4 = 3)

section At17

open TauTrack.TernarySplit.Q17 TauTrack.GrossPrime.Q17 TauTrack.MassFormula.Level17
open TauTrack.Corners.ShaAmplitude.Level17

variable (hi : ¬ IsSquare (17 : ZMod q))

def period17 := period classList17 psi17_0 h4 (by simpa using hi)

def normalized17 := period17 h4 hi / unitIndex q

omit hq in
theorem amplitude17_eq :
    amplitude classList17 psi17_0 (-(q : ℤ)) = amp17 (-(q : ℤ)) := by
  have hs (i : Fin 2) : (classList17.glue i i).S₁ = S17 i := (glueAll17_spec i i).2.1
  unfold amplitude
  simp_rw [hs]
  rfl

theorem period17_eq : period17 h4 hi = unitIndex q * (amp17 (-(q : ℤ)) / 2) := by
  rw [period17,period_eq,amplitude17_eq]

theorem normalized17_eq : normalized17 h4 hi = amp17 (-(q : ℤ)) / 2 := by
  rw [normalized17,period17_eq,Int.mul_ediv_cancel_left _ (by unfold unitIndex; split <;> decide)]

theorem root17 {f : Fin 2 → ℤ} {p k : ℕ} [Fact p.Prime]
    (he : brandt17 2 *ᵥ (fun i => (f i : ℚ)) =
      ((curve17_0.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℚ) • (fun i => (f i : ℚ)))
    (hv : ∃ i, ¬ (p : ℤ) ∣ f i) :
    let P := classSum classList17 h4 (by simpa using hi) f
    unitIndex q ∣ P ∧ ∃ u : ZMod (p^k), IsUnit u ∧
      ((P / unitIndex q : ℤ) : ZMod (p^k)) = u • ((amp17 (-(q : ℤ)) / 2 : ℤ) : ZMod (p^k)) := by
  rw [← amplitude17_eq]
  refine root_of_line classList17 psi17_0 h4 (by simpa using hi) ⟨1,by decide⟩ ?_ hv
  obtain ⟨z,hz⟩ := (eigenline17_0 _).mp he
  refine ⟨z,hz.trans ?_⟩
  congr 1
  funext i
  rw [weighted,Int.cast_mul,Int.cast_natCast]
  rfl

end At17

section At73

open TauTrack.TernarySplit.Q73 TauTrack.GrossPrime.Q73 TauTrack.MassFormula.Level73
open TauTrack.Corners.ShaAmplitude.Level73

variable (hi : ¬ IsSquare (73 : ZMod q))

def period73 := period classList73 psi73_0 h4 (by simpa using hi)

def normalized73 := period73 h4 hi / unitIndex q

omit hq in
theorem amplitude73_eq :
    amplitude classList73 psi73_0 (-(q : ℤ)) = amp73 (-(q : ℤ)) := by
  have hs (i : Fin 6) : (classList73.glue i i).S₁ = S73 i := (glueAll73_spec i i).2.1
  unfold amplitude
  simp_rw [hs]
  rfl

theorem period73_eq : period73 h4 hi = unitIndex q * (amp73 (-(q : ℤ)) / 2) := by
  rw [period73,period_eq,amplitude73_eq]

theorem normalized73_eq : normalized73 h4 hi = amp73 (-(q : ℤ)) / 2 := by
  rw [normalized73,period73_eq,Int.mul_ediv_cancel_left _ (by unfold unitIndex; split <;> decide)]

theorem root73 {f : Fin 6 → ℤ} {p k : ℕ} [Fact p.Prime]
    (he : brandt73 2 *ᵥ (fun i => (f i : ℚ)) =
      ((curve73_0.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℚ) • (fun i => (f i : ℚ)))
    (hv : ∃ i, ¬ (p : ℤ) ∣ f i) :
    let P := classSum classList73 h4 (by simpa using hi) f
    unitIndex q ∣ P ∧ ∃ u : ZMod (p^k), IsUnit u ∧
      ((P / unitIndex q : ℤ) : ZMod (p^k)) = u • ((amp73 (-(q : ℤ)) / 2 : ℤ) : ZMod (p^k)) := by
  rw [← amplitude73_eq]
  refine root_of_line classList73 psi73_0 h4 (by simpa using hi) ⟨1,by decide⟩ ?_ hv
  obtain ⟨z,hz⟩ := (eigenline73_0 _).mp he
  refine ⟨z,hz.trans ?_⟩
  congr 1
  funext i
  rw [weighted,Int.cast_mul,Int.cast_natCast]
  rfl

end At73

section At89

open TauTrack.TernarySplit.Q89 TauTrack.GrossPrime.Q89 TauTrack.MassFormula.Level89
open TauTrack.Corners.ShaAmplitude.Level89

variable (hi : ¬ IsSquare (89 : ZMod q))

def period89 := period classList89 psi89_0 h4 (by simpa using hi)

def normalized89 := period89 h4 hi / unitIndex q

omit hq in
theorem amplitude89_eq :
    amplitude classList89 psi89_0 (-(q : ℤ)) = amp89 (-(q : ℤ)) := by
  have hs (i : Fin 8) : (classList89.glue i i).S₁ = S89 i := (glueAll89_spec i i).2.1
  unfold amplitude
  simp_rw [hs]
  rfl

theorem period89_eq : period89 h4 hi = unitIndex q * (amp89 (-(q : ℤ)) / 2) := by
  rw [period89,period_eq,amplitude89_eq]

theorem normalized89_eq : normalized89 h4 hi = amp89 (-(q : ℤ)) / 2 := by
  rw [normalized89,period89_eq,Int.mul_ediv_cancel_left _ (by unfold unitIndex; split <;> decide)]

theorem root89 {f : Fin 8 → ℤ} {p k : ℕ} [Fact p.Prime]
    (he : brandt89 2 *ᵥ (fun i => (f i : ℚ)) =
      ((curve89_0.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℚ) • (fun i => (f i : ℚ)))
    (hv : ∃ i, ¬ (p : ℤ) ∣ f i) :
    let P := classSum classList89 h4 (by simpa using hi) f
    unitIndex q ∣ P ∧ ∃ u : ZMod (p^k), IsUnit u ∧
      ((P / unitIndex q : ℤ) : ZMod (p^k)) = u • ((amp89 (-(q : ℤ)) / 2 : ℤ) : ZMod (p^k)) := by
  rw [← amplitude89_eq]
  refine root_of_line classList89 psi89_0 h4 (by simpa using hi) ⟨1,by decide⟩ ?_ hv
  obtain ⟨z,hz⟩ := (eigenline89_0 _).mp he
  refine ⟨z,hz.trans ?_⟩
  congr 1
  funext i
  rw [weighted,Int.cast_mul,Int.cast_natCast]
  rfl

end At89

section At113

open TauTrack.TernarySplit.Q113 TauTrack.GrossPrime.Q113 TauTrack.MassFormula.Level113
open TauTrack.Corners.ShaAmplitude.Level113

variable (hi : ¬ IsSquare (113 : ZMod q))

def period113 := period classList113 psi113_0 h4 (by simpa using hi)

def normalized113 := period113 h4 hi / unitIndex q

omit hq in
theorem amplitude113_eq :
    amplitude classList113 psi113_0 (-(q : ℤ)) = amp113 (-(q : ℤ)) := by
  have hs (i : Fin 10) : (classList113.glue i i).S₁ = S113 i := (glueAll113_spec i i).2.1
  unfold amplitude
  simp_rw [hs]
  rfl

theorem period113_eq : period113 h4 hi = unitIndex q * (amp113 (-(q : ℤ)) / 2) := by
  rw [period113,period_eq,amplitude113_eq]

theorem normalized113_eq : normalized113 h4 hi = amp113 (-(q : ℤ)) / 2 := by
  rw [normalized113,period113_eq,Int.mul_ediv_cancel_left _ (by unfold unitIndex; split <;> decide)]

theorem root113 {f : Fin 10 → ℤ} {p k : ℕ} [Fact p.Prime]
    (he : brandt113 2 *ᵥ (fun i => (f i : ℚ)) =
      ((curve113_0.map (Int.castRingHom (ZMod 2))).frobeniusTrace : ℚ) • (fun i => (f i : ℚ)))
    (hv : ∃ i, ¬ (p : ℤ) ∣ f i) :
    let P := classSum classList113 h4 (by simpa using hi) f
    unitIndex q ∣ P ∧ ∃ u : ZMod (p^k), IsUnit u ∧
      ((P / unitIndex q : ℤ) : ZMod (p^k)) = u • ((amp113 (-(q : ℤ)) / 2 : ℤ) : ZMod (p^k)) := by
  rw [← amplitude113_eq]
  refine root_of_line classList113 psi113_0 h4 (by simpa using hi) ⟨1,by decide⟩ ?_ hv
  obtain ⟨z,hz⟩ := (eigenline113_0 _).mp he
  refine ⟨z,hz.trans ?_⟩
  congr 1
  funext i
  rw [weighted,Int.cast_mul,Int.cast_natCast]
  rfl

end At113
end TauTrack.Corners.InertTwists.GrossIntegral
