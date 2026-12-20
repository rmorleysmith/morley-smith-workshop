/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.DiscriminantIdeal
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.OrdinaryReduction
public import TauTrack.S56.EulerCoeffCurve

/-!
# Reduction of rational elliptic curves at a rational prime

We use the same local ring as `WeierstrassCurve.IsSemistable ℤ`. All local tests
are performed on Mathlib's minimal equation. The trace counts points of the
reduced cubic, so at a bad prime it also detects the type of the singularity.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain IsLocalRing

noncomputable section
namespace TauTrack.External

/-- The height-one prime `(p)` of ℤ. -/
def place (p : ℕ) [hp : Fact p.Prime] : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hp.out))

/-- The discrete valuation ring ℤ localized at `(p)`. -/
abbrev localRing (p : ℕ) [Fact p.Prime] := Localization.AtPrime (place p).asIdeal

private def residueEquiv (p : ℕ) [Fact p.Prime] :
    ResidueField (localRing p) ≃+* ZMod p :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal (place p).asIdeal
    (localRing p)).toRingEquiv.symm.trans (Int.quotientSpanNatEquivZMod p)

local instance finiteResidue (p : ℕ) [Fact p.Prime] : Finite (ResidueField (localRing p)) :=
  Finite.of_equiv _ (residueEquiv p).symm.toEquiv

variable (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]

/-- Mathlib's `HasGoodReduction` on `E.minimal` over ℤ localized at p. -/
def GoodAt : Prop := (E.minimal (localRing p)).HasGoodReduction (localRing p)

/-- Tau Ceti's `frobeniusTrace` of the reduction of `E.minimal` at p. -/
def ap : ℤ := ((E.minimal (localRing p)).reduction (localRing p)).frobeniusTrace

/-- `HasGoodReduction` and the reduced `frobeniusTrace` is prime to p. -/
def OrdinaryAt : Prop := GoodAt E p ∧ ¬ (p : ℤ) ∣ ap E p

/-- `HasGoodReduction` and p divides the reduced `frobeniusTrace`. -/
def SupersingularAt : Prop := GoodAt E p ∧ (p : ℤ) ∣ ap E p

/-- Mathlib's `HasMultiplicativeReduction` on `E.minimal` at p. -/
def MultiplicativeAt : Prop :=
  (E.minimal (localRing p)).HasMultiplicativeReduction (localRing p)

/-- Mathlib's `HasSplitMultiplicativeReduction` on `E.minimal` at p. -/
def SplitMultiplicativeAt : Prop :=
  (E.minimal (localRing p)).HasSplitMultiplicativeReduction (localRing p)

/-- Mathlib's `HasAdditiveReduction` on `E.minimal` at p. -/
def AdditiveAt : Prop := (E.minimal (localRing p)).HasAdditiveReduction (localRing p)

/-- Tau Ceti's `localMinimalDiscriminantValuation` over ℤ localized at p. -/
def minimalDiscVal [E.IsElliptic] : ℕ := E.localMinimalDiscriminantValuation (localRing p)

local instance residueChar (p : ℕ) [Fact p.Prime] : CharP (ResidueField (localRing p)) p :=
  charP_of_injective_ringHom (f := (residueEquiv p).symm.toRingHom)
    (residueEquiv p).symm.injective p

/-- The trace test agrees with Tau Ceti's geometric ordinary reduction predicate. -/
theorem ordinaryAt_iff_hasGoodOrdinaryReduction :
    OrdinaryAt E p ↔ (E.minimal (localRing p)).HasGoodOrdinaryReduction (localRing p) p := by
  constructor
  · rintro ⟨hg,h⟩
    have : (E.minimal (localRing p)).HasGoodReduction (localRing p) := hg
    exact hasGoodOrdinaryReduction_iff_not_dvd_frobeniusTrace.mpr h
  · intro h
    have := h.toHasGoodReduction
    exact ⟨this, hasGoodOrdinaryReduction_iff_not_dvd_frobeniusTrace.mp h⟩

/-- The trace test agrees with Tau Ceti's geometric supersingular reduction predicate. -/
theorem supersingularAt_iff_hasGoodSupersingularReduction :
    SupersingularAt E p ↔ (E.minimal (localRing p)).HasGoodSupersingularReduction (localRing p) p := by
  constructor
  · rintro ⟨hg,h⟩
    have : (E.minimal (localRing p)).HasGoodReduction (localRing p) := hg
    exact hasGoodSupersingularReduction_iff_dvd_frobeniusTrace.mpr h
  · intro h
    have := h.toHasGoodReduction
    exact ⟨this, hasGoodSupersingularReduction_iff_dvd_frobeniusTrace.mp h⟩

theorem reduction_trichotomy : GoodAt E p ∨ MultiplicativeAt E p ∨ AdditiveAt E p :=
  hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction (localRing p)

theorem goodAt_iff_ordinary_or_supersingular : GoodAt E p ↔ OrdinaryAt E p ∨ SupersingularAt E p := by
  unfold OrdinaryAt SupersingularAt
  tauto

theorem multiplicativeAt_iff :
    MultiplicativeAt E p ↔ ¬ GoodAt E p ∧ ¬ AdditiveAt E p := by
  constructor
  · intro h
    refine ⟨fun hg => h.badReduction.ne hg.goodReduction, fun ha => ?_⟩
    exact ha.additiveReduction.ne h.multiplicativeReduction
  · rintro ⟨hg, ha⟩
    exact ((reduction_trichotomy E p).resolve_left hg).resolve_right ha

theorem ap_of_split (h : SplitMultiplicativeAt E p) : ap E p = 1 :=
  HasSplitMultiplicativeReduction.frobeniusTrace_reduction_eq_one (localRing p) h

theorem ap_of_additive (h : AdditiveAt E p) : ap E p = 0 :=
  HasAdditiveReduction.frobeniusTrace_reduction_eq_zero (localRing p) h

variable [E.IsElliptic]

theorem minimalDiscVal_eq_zero_iff : minimalDiscVal E p = 0 ↔ GoodAt E p :=
  localMinimalDiscriminantValuation_eq_zero_iff (localRing p) E

variable (C : VariableChange ℚ)

omit [E.IsElliptic] in
@[simp] theorem goodAt_smul : GoodAt (C • E) p ↔ GoodAt E p :=
  hasGoodReduction_minimal_smul_iff (localRing p) C E

@[simp] theorem additiveAt_smul : AdditiveAt (C • E) p ↔ AdditiveAt E p := by
  obtain ⟨D,hD⟩ := exists_smul_minimal_eq_minimal (localRing p) C E
  exact hasAdditiveReduction_iff_of_isMinimal_smul (localRing p) D hD

@[simp] theorem multiplicativeAt_smul :
    MultiplicativeAt (C • E) p ↔ MultiplicativeAt E p := by
  rw [multiplicativeAt_iff, multiplicativeAt_iff, goodAt_smul, additiveAt_smul]

@[simp] theorem splitMultiplicativeAt_smul :
    SplitMultiplicativeAt (C • E) p ↔ SplitMultiplicativeAt E p := by
  obtain ⟨D,hD⟩ := exists_smul_minimal_eq_minimal (localRing p) C E
  exact ⟨HasSplitMultiplicativeReduction.of_isMinimal_smul (localRing p) D⁻¹
    (inv_smul_eq_iff.mpr hD.symm), HasSplitMultiplicativeReduction.of_isMinimal_smul
      (localRing p) D hD⟩

@[simp] theorem minimalDiscVal_smul : minimalDiscVal (C • E) p = minimalDiscVal E p :=
  localMinimalDiscriminantValuation_smul (localRing p) C E

@[simp] theorem ap_smul : ap (C • E) p = ap E p := by
  obtain ⟨D,hD⟩ := exists_smul_minimal_eq_minimal (localRing p) C E
  obtain ⟨U,hU⟩ := exists_smul_reduction_eq_of_isMinimal_smul (localRing p) D hD
  rw [ap, ap, ← hU, variableChange_frobeniusTrace]

@[simp] theorem ordinaryAt_smul : OrdinaryAt (C • E) p ↔ OrdinaryAt E p := by
  rw [OrdinaryAt, OrdinaryAt, goodAt_smul, ap_smul]

@[simp] theorem supersingularAt_smul :
    SupersingularAt (C • E) p ↔ SupersingularAt E p := by
  rw [SupersingularAt, SupersingularAt, goodAt_smul, ap_smul]

variable {E p} {V : WeierstrassCurve ℤ}

/-- Compute the intrinsic trace with any integral equation minimal at p. -/
theorem ap_of_minimal (hV : V.baseChange ℚ = E) (hm : IsMinimal (localRing p) E) :
    ap E p = (V.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  obtain ⟨D,hD⟩ := E.exists_smul_eq_minimal (localRing p)
  obtain ⟨U,hU⟩ := exists_smul_reduction_eq_of_isMinimal_smul (localRing p) D hD
  have hint : E.integralModel (localRing p) = V.map (algebraMap ℤ (localRing p)) := by
    apply integralModel_eq_of_baseChange_eq
    rw [baseChange, map_map, ← hV]
    congr 1
    exact Subsingleton.elim _ _
  rw [ap, ← hU, variableChange_frobeniusTrace,
    ← frobeniusTrace_map_ringEquiv _ (residueEquiv p), reduction, hint, map_map, map_map]
  congr 2
  exact Subsingleton.elim _ _

/-- Read the normalized valuation from any minimal equation with Δ = p^e d, p ∤ d. -/
theorem minimalDiscVal_of_factor (hV : V.baseChange ℚ = E)
    (hm : IsMinimal (localRing p) E) {e : ℕ} {d : ℤ}
    (hΔ : V.Δ = (p : ℤ) ^ e * d) (hd : ¬ (p : ℤ) ∣ d) : minimalDiscVal E p = e := by
  have h := valuation_Δ_eq_exp_neg_localMinimalDiscriminantValuation ℤ E (place p)
    (W' := E) 1 (one_smul _ _)
  have hp : (place p).valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_singleton (place p)
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) rfl]
  have hu : (place p).valuation ℚ (algebraMap ℤ ℚ d) = 1 :=
    (place p).valuation_eq_one_iff_notMem.mpr (fun hx => hd (Ideal.mem_span_singleton.mp hx))
  rw [← algebraMap_Δ_of_baseChange_eq hV, hΔ, map_mul, map_pow, map_mul, map_pow,
    hp, hu, mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one,
    WithZero.exp_inj, neg_inj, Nat.cast_inj] at h
  exact h.symm

/-- A minimal integral equation with p-unit discriminant gives good reduction. -/
theorem goodAt_of_model (hV : V.baseChange ℚ = E) (hm : IsMinimal (localRing p) E)
    (hd : ¬ (p : ℤ) ∣ V.Δ) : GoodAt E p :=
  (minimalDiscVal_eq_zero_iff E p).mp (minimalDiscVal_of_factor hV hm (by simp) hd)

omit [E.IsElliptic] in
/-- At a prime at least five, the Hasse interval contains only one multiple of p. -/
theorem ordinaryAt_of_ap_ne_zero (hg : GoodAt E p) (hp : 5 ≤ p) (hn : ap E p ≠ 0) :
    OrdinaryAt E p := by
  have : ((E.minimal (localRing p)).reduction (localRing p)).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction (localRing p)).mp hg
  have hh : ap E p ^ 2 ≤ 4 * (p : ℤ) := by
    simpa only [ap, Nat.card_congr (residueEquiv p).toEquiv, Nat.card_zmod] using
      ((E.minimal (localRing p)).reduction (localRing p)).frobeniusTrace_sq_le_four_mul_card
  refine ⟨hg,fun hd => ?_⟩
  have h := Int.le_of_dvd (sq_pos_of_ne_zero hn) (pow_dvd_pow_of_dvd hd 2)
  have hp' : 5 ≤ (p : ℤ) := by omega
  nlinarith

end TauTrack.External
